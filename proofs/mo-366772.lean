import OMAStatements.S_mo_366772

-- Problem: MathOverflow 366772. With c the Hofstadter-Conway $10000 sequence (A004001) and c* = A287422,
-- c(n) - n/2 >= |c*(n) - n/2| for all n >= 1, i.e. n - c(n) <= c*(n) <= c(n).
-- Credit: @AngelHS12
-- Proof (following the MathOverflow answer of jvvk, with a shorter contact argument): on each dyadic block
-- [2^K, 2^(K+1)] both sequences are prefix counts of Dyck words w_K, v_K (v_K complemented for odd K), with
-- w_(K+1) = F(w_K) and v_(K+1) = F(v_K) or G(v_K) alternately, where F and G are the first- and last-threshold
-- doubling operators. F and G are monotone and preserve symmetry; F preserves irreducibility. With T the
-- perturbation that deletes the first 1 and last 0 and inserts a complementary pair in the middle, the q75
-- lemma G(F(T u)) <= T(F(F u)) for symmetric irreducible u gives v_K <= T(w_K) <= w_K on odd blocks and
-- v_K <= w_K on even blocks by induction, which is the conjecture.


/-!
Part 1: Dyck prefix functions and the first doubling operator `F` (threshold characterization,
monotonicity, symmetry, irreducibility).
-/

namespace MO366772

/-- `P` is the prefix-count function of a Dyck word of length `L`, extended by a constant after `L`. -/
structure Dyck (L : ℕ) (P : ℕ → ℕ) : Prop where
  zero : P 0 = 0
  mono : ∀ t, P t ≤ P (t + 1)
  step : ∀ t, P (t + 1) ≤ P t + 1
  const : ∀ t, L ≤ t → P t = P L
  above : ∀ t, t ≤ L → t ≤ 2 * P t
  last : 2 * P L = L

/-- Symmetry `u_{L+1-i} = 1 - u_i` of the word, in terms of prefix counts. -/
def q24 (L : ℕ) (P : ℕ → ℕ) : Prop := ∀ i, i ≤ L → P (L - i) + i = P L + P i

/-- Irreducibility: the path does not return to height zero strictly inside. -/
def q71 (L : ℕ) (P : ℕ → ℕ) : Prop := ∀ t, 0 < t → t < L → t < 2 * P t

namespace Dyck

variable {L : ℕ} {P : ℕ → ℕ}

lemma q19 (h : Dyck L P) {s t : ℕ} (hst : s ≤ t) : P s ≤ P t :=
  monotone_nat_of_le_succ h.mono hst

lemma q12 (h : Dyck L P) (t : ℕ) : P t ≤ t := by
  induction t with
  | zero => simp [h.zero]
  | succ t ih => have := h.step t; omega

lemma q55 (h : Dyck L P) (t : ℕ) : P t ≤ P L := by
  rcases le_total t L with ht | ht
  · exact h.q19 ht
  · exact (h.const t ht).le

lemma q65 (h : Dyck L P) (hL : 1 ≤ L) : P 1 = 1 := by
  have h1 := h.above 1 hL
  have h2 := h.step 0
  have h3 := h.zero
  grind

end Dyck

/-! ### The first threshold operator -/

/-- Raw recursion of the first doubling operator: `A(j) = P(A(j-1)) + P(j - A(j-1))`. -/
def Fr (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => P (Fr P j) + P (j + 1 - Fr P j)

/-- The first doubling operator, made constant after `2L`. -/
def q4 (L : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ := Fr P (min j (2 * L))

/-- `a` is the first nonnegative threshold of `d_j(a) = a - P(a) - P(j-a)` on its admissible range. -/
structure FInv (P : ℕ → ℕ) (L j a : ℕ) : Prop where
  le_j : a ≤ j
  le_L : a ≤ L
  ge : j ≤ a + L
  lo : P a + P (j - a) ≤ a
  hi : a ≤ P a + P (j - a) + 1
  min : ∀ b, b < a → j ≤ b + L → b < P b + P (j - b)

variable {L : ℕ} {P Q : ℕ → ℕ}

lemma q52 (hP : Dyck L P) {j : ℕ} (hj : j + 1 ≤ 2 * L) (hI : FInv P L j (Fr P j)) :
    FInv P L (j + 1) (Fr P (j + 1)) ∧ Fr P j ≤ Fr P (j + 1) ∧ Fr P (j + 1) ≤ Fr P j + 1 := by
  have hdef : Fr P (j + 1) = P (Fr P j) + P (j + 1 - Fr P j) := rfl
  rw [hdef]
  generalize Fr P j = a at hI ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have e1 : j + 1 - a = j - a + 1 := by omega
  rw [e1]
  have hx1 := hP.mono (j - a)
  have hx2 := hP.step (j - a)
  have hA := hP.above a h2
  have hlast := hP.last
  rcases (by omega : P a + P (j - a + 1) + 1 = a ∨ P a + P (j - a + 1) = a ∨
      P a + P (j - a + 1) = a + 1) with hc | hc | hc
  · exfalso
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0; omega
    · by_cases hjL : j = a + L
      · have e : j - a = L := by omega
        rw [e] at h4 h5 hc
        omega
      · have hm := h6 (a - 1) (by omega) (by omega)
        have e2 : j - (a - 1) = j - a + 1 := by omega
        rw [e2] at hm
        have hma := hP.mono (a - 1)
        have e3 : a - 1 + 1 = a := by omega
        rw [e3] at hma
        omega
  · rw [hc]
    refine ⟨⟨by omega, h2, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
    · by_contra hcon
      have e : j - a + 1 = L + 1 := by omega
      have hc' := hP.const (j - a + 1) (by omega)
      omega
    · rw [e1]; omega
    · rw [e1]; omega
    · intro b hb hbL
      have hm := h6 b hb (by omega)
      have e4 : j + 1 - b = j - b + 1 := by omega
      rw [e4]
      have := hP.mono (j - b)
      omega
  · rw [hc]
    have hy1 := hP.mono a
    have hy2 := hP.step a
    have e5 : j + 1 - (a + 1) = j - a := by omega
    refine ⟨⟨by omega, ?_, by omega, ?_, ?_, ?_⟩, by omega, by omega⟩
    · by_contra hcon
      have haL : a = L := by omega
      have := hP.q55 (j - a + 1)
      subst haL
      omega
    · rw [e5]; omega
    · rw [e5]; omega
    · intro b hb hbL
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
      · have hm := h6 b hb' (by omega)
        have e4 : j + 1 - b = j - b + 1 := by omega
        rw [e4]
        have := hP.mono (j - b)
        omega
      · grind

lemma q2 (hP : Dyck L P) : ∀ j, j ≤ 2 * L → FInv P L j (Fr P j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨le_refl _, Nat.zero_le _, by omega, ?_, ?_, ?_⟩
    · simp [Fr, hP.zero]
    · simp [Fr, hP.zero]
    · intro b hb; simp [Fr] at hb
  | succ j ih =>
    intro hj
    exact (q52 hP hj (ih (by omega))).1

lemma q53 (hP : Dyck L P) {j : ℕ} (hj : j + 1 ≤ 2 * L) :
    Fr P j ≤ Fr P (j + 1) ∧ Fr P (j + 1) ≤ Fr P j + 1 :=
  (q52 hP hj (q2 hP j (by omega))).2

lemma q63 (hP : Dyck L P) : Fr P (2 * L) = L := by
  have h := q2 hP (2 * L) le_rfl
  have := h.le_L; have := h.ge; omega

lemma q72 (hP : Dyck L P) {j : ℕ} (hj : j < 2 * L) : j < Fr P j + L := by
  have h := q2 hP j hj.le
  have h1 := h.ge; have h2 := h.lo; have h2' := h.le_L
  by_contra hcon
  have e : j - Fr P j = L := by omega
  rw [e] at h2
  have := hP.above (Fr P j) h2'
  have := hP.last
  omega

lemma q36 {j a₁ a₂ : ℕ} (h₁ : FInv P L j a₁) (h₂ : FInv P L j a₂) : a₁ = a₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h₂.min a₁ hlt h₁.ge; have := h₁.lo; omega
  · have := h₁.min a₂ hlt h₂.ge; have := h₂.lo; omega

lemma q69 (hP : Dyck L P) (hQ : Dyck L Q) (hPQ : ∀ t, P t ≤ Q t) {j : ℕ} (hj : j ≤ 2 * L) :
    Fr P j ≤ Fr Q j := by
  have hp := q2 hP j hj
  have hq := q2 hQ j hj
  by_contra hcon
  have hm := hp.min (Fr Q j) (by omega) hq.ge
  have := hq.lo
  have := hPQ (Fr Q j); have := hPQ (j - Fr Q j)
  omega

lemma q1 (hP : Dyck L P) : Dyck (2 * L) (q4 L P) where
  zero := by simp [q4, Fr]
  mono := by
    intro t
    unfold q4
    rcases lt_or_ge t (2 * L) with ht | ht
    · rw [min_eq_left ht.le, min_eq_left ht]; exact (q53 hP ht).1
    · grind
  step := by
    intro t
    unfold q4
    rcases lt_or_ge t (2 * L) with ht | ht
    · rw [min_eq_left ht.le, min_eq_left ht]; exact (q53 hP ht).2
    · grind
  const := by grind [q4, min_self]
  above := by
    intro t ht
    unfold q4
    rw [min_eq_left ht]
    have h := q2 hP t ht
    have h1 := hP.above (Fr P t) h.le_L
    have h2 := hP.above (t - Fr P t) (by have := h.ge; omega)
    have := h.lo; have := h.le_j
    omega
  last := by
    unfold q4
    rw [min_self, q63 hP]

lemma q16 (hP : Dyck L P) (hQ : Dyck L Q) (hPQ : ∀ t, P t ≤ Q t) (j : ℕ) :
    q4 L P j ≤ q4 L Q j :=
  q69 hP hQ hPQ (min_le_right _ _)

lemma q29 (hP : Dyck L P) : q4 L P (2 * L) = L := by
  unfold q4; rw [min_self, q63 hP]

lemma q28 (hP : Dyck L P) (hI : q71 L P) : q71 (2 * L) (q4 L P) := by
  intro t ht0 htL
  unfold q4
  rw [min_eq_left htL.le]
  have h := q2 hP t htL.le
  have h1 := (q1 hP).above t htL.le
  unfold q4 at h1
  rw [min_eq_left htL.le] at h1
  by_contra hcon
  have e : t - Fr P t = Fr P t := by omega
  have hlo := h.lo
  rw [e] at hlo
  have hpos : 0 < Fr P t := by omega
  have hlt : Fr P t < L := by omega
  have := hI (Fr P t) hpos hlt
  omega

/-- Symmetry: the reflected threshold at `2L - j` is `L - j + A(j)`. -/
lemma q42 (hP : Dyck L P) (hS : q24 L P) {j : ℕ} (hj : j ≤ L) :
    FInv P L (2 * L - j) (L - j + Fr P j) := by
  have h := q2 hP j (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize Fr P j = a at *
  have hlast := hP.last
  have s1 := hS (j - a) (by omega)
  have s2 := hS a h2
  have e1 : L - (j - a) = L - j + a := by omega
  have e2 : 2 * L - j - (L - j + a) = L - a := by omega
  rw [e1] at s1
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [e2]; omega
  · rw [e2]; omega
  · intro b hb hbL
    have hm := h6 (b - (L - j)) (by omega) (by omega)
    have s3 := hS (j - (b - (L - j))) (by omega)
    have s4 := hS (b - (L - j)) (by omega)
    have e3 : L - (j - (b - (L - j))) = b := by omega
    have e4 : L - (b - (L - j)) = 2 * L - j - b := by omega
    rw [e3] at s3
    rw [e4] at s4
    omega

lemma q62 (hP : Dyck L P) (hS : q24 L P) {j : ℕ} (hj : j ≤ L) :
    Fr P (2 * L - j) = L - j + Fr P j :=
  q36 (q2 hP _ (by omega)) (q42 hP hS hj)

lemma q14 (hP : Dyck L P) (hS : q24 L P) : q24 (2 * L) (q4 L P) := by
  intro i hi
  rw [q29 hP]
  unfold q4
  rw [min_eq_left hi, min_eq_left (by omega : 2 * L - i ≤ 2 * L)]
  rcases le_total i L with hiL | hiL
  · rw [q62 hP hS hiL]
    have := (q2 hP i (by omega)).le_j
    omega
  · have h := q62 hP hS (j := 2 * L - i) (by omega)
    have e : 2 * L - (2 * L - i) = i := by omega
    rw [e] at h
    have := (q2 hP (2 * L - i) (by omega)).le_j
    omega


/-! ### The last threshold operator -/

/-- Raw recursion of the second doubling operator: `B(j) = P(B(j-1)+1) + P(j-1-B(j-1))`. -/
def Gr (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => P (Gr P j + 1) + P (j - Gr P j)

/-- The second doubling operator, made constant after `2L`. -/
def q9 (L : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ := Gr P (min j (2 * L))

/-- `b` is the last nonpositive threshold of `d_j(b) = b - P(b) - P(j-b)` on its admissible range. -/
structure GInv (P : ℕ → ℕ) (L j b : ℕ) : Prop where
  le_j : b ≤ j
  le_L : b ≤ L
  ge : j ≤ b + L
  lo : b ≤ P b + P (j - b)
  hi : P b + P (j - b) ≤ b + 1
  max : ∀ b', b < b' → b' ≤ j → b' ≤ L → P b' + P (j - b') < b'

lemma q47 (hP : Dyck L P) {j : ℕ} (hj : j + 1 ≤ 2 * L) (hI : GInv P L j (Gr P j)) :
    GInv P L (j + 1) (Gr P (j + 1)) ∧ Gr P j ≤ Gr P (j + 1) ∧ Gr P (j + 1) ≤ Gr P j + 1 := by
  have hdef : Gr P (j + 1) = P (Gr P j + 1) + P (j - Gr P j) := rfl
  rw [hdef]
  generalize Gr P j = b at hI ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  have hy1 := hP.mono b
  have hy2 := hP.step b
  have hlast := hP.last
  have hA := hP.above b h2
  have e1 : j + 1 - b = j - b + 1 := by omega
  have hz1 := hP.mono (j - b)
  have hz2 := hP.step (j - b)
  have hmax' : ∀ b', b + 1 < b' → b' ≤ j + 1 → b' ≤ L → P b' + P (j + 1 - b') < b' := by
    intro b' hb' hbj hbL
    have hm := h6 (b' - 1) (by omega) (by omega) (by omega)
    have e2 : j + 1 - b' = j - (b' - 1) := by omega
    have hs := hP.step (b' - 1)
    have e3 : b' - 1 + 1 = b' := by omega
    grind
  rcases (by omega : P (b + 1) + P (j - b) = b + 2 ∨ P (b + 1) + P (j - b) = b + 1 ∨
      P (b + 1) + P (j - b) = b) with hc | hc | hc
  · exfalso
    by_cases hbj : b = j
    · subst hbj
      have := hP.q12 b
      simp only [Nat.sub_self, hP.zero] at h4 h5 hc
      omega
    · by_cases hbL : b = L
      · subst hbL
        have := hP.const (b + 1) (by omega)
        omega
      · have hm := h6 (b + 1) (by omega) (by omega) (by omega)
        have hs := hP.step (j - (b + 1))
        have e4 : j - (b + 1) + 1 = j - b := by omega
        rw [e4] at hs
        omega
  · rw [hc]
    refine ⟨⟨by omega, ?_, by omega, ?_, ?_, ?_⟩, by omega, by omega⟩
    · by_contra hcon
      have hbL : b = L := by omega
      subst hbL
      have := hP.const (b + 1) (by omega)
      have := hP.q55 (j - b)
      omega
    · grind
    · grind
    · omega
  · rw [hc]
    refine ⟨⟨by omega, h2, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
    · by_contra hcon
      have e : j - b = L := by omega
      rw [e] at h4 h5 hc
      omega
    · rw [e1]; omega
    · rw [e1]; omega
    · intro b' hb' hbj hbL
      rcases (by omega : b' = b + 1 ∨ b + 1 < b') with hb'' | hb''
      · aesop
      · exact hmax' b' hb'' hbj hbL

lemma q6 (hP : Dyck L P) : ∀ j, j ≤ 2 * L → GInv P L j (Gr P j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨le_refl _, Nat.zero_le _, by omega, ?_, ?_, ?_⟩
    · simp [Gr, hP.zero]
    · simp [Gr, hP.zero]
    · omega
  | succ j ih =>
    intro hj
    exact (q47 hP hj (ih (by omega))).1

lemma q48 (hP : Dyck L P) {j : ℕ} (hj : j + 1 ≤ 2 * L) :
    Gr P j ≤ Gr P (j + 1) ∧ Gr P (j + 1) ≤ Gr P j + 1 :=
  (q47 hP hj (q6 hP j (by omega))).2

lemma q60 (hP : Dyck L P) : Gr P (2 * L) = L := by
  have h := q6 hP (2 * L) le_rfl
  have := h.le_L; have := h.ge; omega

lemma q35 {j b₁ b₂ : ℕ} (h₁ : GInv P L j b₁) (h₂ : GInv P L j b₂) : b₁ = b₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h₁.max b₂ hlt h₂.le_j h₂.le_L; have := h₂.lo; omega
  · have := h₂.max b₁ hlt h₁.le_j h₁.le_L; have := h₁.lo; omega

lemma q68 (hP : Dyck L P) (hQ : Dyck L Q) (hPQ : ∀ t, P t ≤ Q t) {j : ℕ} (hj : j ≤ 2 * L) :
    Gr P j ≤ Gr Q j := by
  have hp := q6 hP j hj
  have hq := q6 hQ j hj
  by_contra hcon
  have hm := hq.max (Gr P j) (by omega) hp.le_j hp.le_L
  have := hp.lo
  have := hPQ (Gr P j); have := hPQ (j - Gr P j)
  omega

lemma q34 (hP : Dyck L P) : Dyck (2 * L) (q9 L P) where
  zero := by simp [q9, Gr]
  mono := by
    intro t
    unfold q9
    rcases lt_or_ge t (2 * L) with ht | ht
    · rw [min_eq_left ht.le, min_eq_left ht]; exact (q48 hP ht).1
    · grind
  step := by
    intro t
    unfold q9
    rcases lt_or_ge t (2 * L) with ht | ht
    · rw [min_eq_left ht.le, min_eq_left ht]; exact (q48 hP ht).2
    · grind
  const := by grind [q9, min_self]
  above := by
    intro t ht
    unfold q9
    rw [min_eq_left ht]
    have h := q6 hP t ht
    by_contra hcon
    have hb1 : Gr P t + 1 ≤ L := by omega
    have hm := h.max (Gr P t + 1) (by omega) (by omega) hb1
    have h1 := hP.above (Gr P t + 1) hb1
    have h2 := hP.above (t - (Gr P t + 1)) (by have := h.ge; omega)
    omega
  last := by
    unfold q9
    rw [min_self, q60 hP]

lemma q61 (hP : Dyck L P) (hQ : Dyck L Q) (hPQ : ∀ t, P t ≤ Q t) (j : ℕ) :
    q9 L P j ≤ q9 L Q j :=
  q68 hP hQ hPQ (min_le_right _ _)

lemma q51 (hP : Dyck L P) : q9 L P (2 * L) = L := by
  unfold q9; rw [min_self, q60 hP]

lemma q40 (hP : Dyck L P) (hS : q24 L P) {j : ℕ} (hj : j ≤ L) :
    GInv P L (2 * L - j) (L - j + Gr P j) := by
  have h := q6 hP j (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize Gr P j = b at *
  have hlast := hP.last
  have s1 := hS (j - b) (by omega)
  have s2 := hS b h2
  have e1 : L - (j - b) = L - j + b := by omega
  have e2 : 2 * L - j - (L - j + b) = L - b := by omega
  rw [e1] at s1
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [e2]; omega
  · rw [e2]; omega
  · intro b' hb' hbj hbL
    have hm := h6 (b' - (L - j)) (by omega) (by omega) (by omega)
    have s3 := hS (j - (b' - (L - j))) (by omega)
    have s4 := hS (b' - (L - j)) (by omega)
    have e3 : L - (j - (b' - (L - j))) = b' := by omega
    have e4 : L - (b' - (L - j)) = 2 * L - j - b' := by omega
    rw [e3] at s3
    rw [e4] at s4
    omega

lemma q59 (hP : Dyck L P) (hS : q24 L P) {j : ℕ} (hj : j ≤ L) :
    Gr P (2 * L - j) = L - j + Gr P j :=
  q35 (q6 hP _ (by omega)) (q40 hP hS hj)

lemma q49 (hP : Dyck L P) (hS : q24 L P) : q24 (2 * L) (q9 L P) := by
  intro i hi
  rw [q51 hP]
  unfold q9
  rw [min_eq_left hi, min_eq_left (by omega : 2 * L - i ≤ 2 * L)]
  rcases le_total i L with hiL | hiL
  · rw [q59 hP hS hiL]
    have := (q6 hP i (by omega)).le_j
    omega
  · have h := q59 hP hS (j := 2 * L - i) (by omega)
    have e : 2 * L - (2 * L - i) = i := by omega
    rw [e] at h
    have := (q6 hP (2 * L - i) (by omega)).le_j
    omega

/-! ### The perturbation `T` -/

/-- `T(u)`: delete the first `1` and the last `0` of `u` and insert a complementary pair in the middle.
In prefix counts: `P(i+1) - 1` before the middle `m = P L`, and `P(i-1)` from the middle on. -/
def q13 (L : ℕ) (P : ℕ → ℕ) (i : ℕ) : ℕ := if i < P L then P (i + 1) - 1 else P (i - 1)

section q13

variable (hP : Dyck L P) (hS : q24 L P) (hI : q71 L P) (hL : 4 ≤ L)
include hP hS hL

lemma q11 : P (L - 1) = P L := by
  have := hS 1 (by omega)
  have := hP.q65 (by omega)
  omega

omit hS in
lemma q39 (i : ℕ) : q13 L P i ≤ P i := by
  unfold q13
  split_ifs with h
  · have := hP.step i; omega
  · have := hP.mono (i - 1)
    have hl := hP.last
    have e : i - 1 + 1 = i := by omega
    rw [e] at this; exact this

lemma q46 : q13 L P L = P L := by
  unfold q13
  have hl := hP.last
  rw [if_neg (by omega)]
  exact q11 hP hS hL

include hI in
lemma q10 : Dyck L (q13 L P) where
  zero := by
    unfold q13
    have hl := hP.last
    rw [if_pos (by omega), hP.q65 (by omega)]
  mono := by
    intro t
    have hl := hP.last
    have h1 := hP.q19 (show 1 ≤ t + 1 by omega)
    unfold q13
    split_ifs with ha hb hb
    · have := hP.mono (t + 1); omega
    · have e : t + 1 - 1 = t := by omega
      rw [e]; have := hP.step t; omega
    · omega
    · have e : t + 1 - 1 = t := by omega
      rw [e]
      have := hP.mono (t - 1)
      have e2 : t - 1 + 1 = t := by omega
      rw [e2] at this; exact this
  step := by
    intro t
    have hl := hP.last
    have h1 := hP.q19 (show 1 ≤ t + 1 by omega)
    unfold q13
    split_ifs with ha hb hb
    · have := hP.step (t + 1); omega
    · omega
    · have e : t + 1 - 1 = t := by omega
      rw [e]; have := hP.mono t; omega
    · have e : t + 1 - 1 = t := by omega
      rw [e]
      have := hP.step (t - 1)
      have e2 : t - 1 + 1 = t := by omega
      rw [e2] at this; exact this
  const := by
    intro t ht
    have hl := hP.last
    have hpe := q11 hP hS hL
    unfold q13
    rw [if_neg (by omega), if_neg (by omega)]
    rcases (by omega : t - 1 = L - 1 ∨ L ≤ t - 1) with h | h
    · rw [h]
    · rw [hP.const (t - 1) h, hpe]
  above := by
    intro t ht
    have hl := hP.last
    have hpe := q11 hP hS hL
    unfold q13
    split_ifs with h
    · have := hI (t + 1) (by omega) (by omega); omega
    · rcases (by omega : t = L ∨ t < L) with h' | h'
      · subst h'; omega
      · have := hI (t - 1) (by omega) (by omega); omega
  last := by
    have hl := hP.last
    unfold q13
    rw [if_neg (by omega), q11 hP hS hL, hl]

lemma q45 : q24 L (q13 L P) := by
  intro i hi
  rw [q46 hP hS hL]
  have hl := hP.last
  unfold q13
  rcases lt_trichotomy i (P L) with h | h | h
  · rw [if_neg (by omega), if_pos h]
    have s := hS (i + 1) (by omega)
    have e : L - i - 1 = L - (i + 1) := by omega
    rw [e]
    have := hP.q19 (show 1 ≤ i + 1 by omega)
    have := hP.q65 (by omega)
    omega
  · grind
  · rw [if_pos (by omega), if_neg (by omega)]
    have s := hS (i - 1) (by omega)
    have e : L - (i - 1) = L - i + 1 := by omega
    rw [e] at s
    have := hP.q19 (show 1 ≤ L - i + 1 by omega)
    have := hP.q65 (by omega)
    omega

end q13


/-! ### Helpers -/

lemma Dyck.q74 (hP : Dyck L P) {s t : ℕ} (hst : s ≤ t) : P t ≤ P s + (t - s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hP.step (s + k)
    have h2 := ih (Nat.le_add_right s k)
    have e : s + (k + 1) = s + k + 1 := by omega
    rw [e]
    omega

lemma q22 {j : ℕ} (hj : j ≤ 2 * L) : q4 L P j = Fr P j := by grind [q4]

lemma q41 {j : ℕ} (hj : j ≤ 2 * L) : q9 L P j = Gr P j := by grind [q9]

lemma q17 (hP : Dyck L P) {j : ℕ} (hj : j ≤ 2 * L) : FInv P L j (q4 L P j) := by
  rw [q22 hj]; exact q2 hP j hj

lemma q50 (hP : Dyck L P) {j : ℕ} (hj : j ≤ 2 * L) : GInv P L j (q9 L P j) := by
  rw [q41 hj]; exact q6 hP j hj

lemma q15 {j : ℕ} (hj : j + 1 ≤ 2 * L) :
    q4 L P (j + 1) = P (q4 L P j) + P (j + 1 - q4 L P j) := by
  rw [q22 hj, q22 (by omega)]; rfl

lemma q33 {j : ℕ} (hj : j + 1 ≤ 2 * L) :
    q9 L P (j + 1) = P (q9 L P j + 1) + P (j - q9 L P j) := by
  rw [q41 hj, q41 (by omega)]; rfl

/-! ### The q75 lemma: `G(F(T u)) ≤ T(F(F u))` -/

section Key

variable {u : ℕ → ℕ} (hu : Dyck L u) (hs : q24 L u) (hi : q71 L u) (hL : 4 ≤ L)
include hu hs hi hL

theorem q56 {T H K W Z : ℕ → ℕ} (hTdef : T = q13 L u) (hHdef : H = q4 L u)
    (hKdef : K = q4 L T) (hWdef : W = q4 (2 * L) H) (hZdef : Z = q9 (2 * L) K) (t : ℕ) :
    Z t ≤ q13 (2 * (2 * L)) W t := by
  -- the objects and their properties
  have hT : Dyck L T := by rw [hTdef]; exact q10 hu hs hi hL
  have hTs : q24 L T := by rw [hTdef]; exact q45 hu hs hL
  have hTle : ∀ t, T t ≤ u t := by rw [hTdef]; exact q39 hu hL
  have hH : Dyck (2 * L) H := by rw [hHdef]; exact q1 hu
  have hHs : q24 (2 * L) H := by rw [hHdef]; exact q14 hu hs
  have hHi : q71 (2 * L) H := by rw [hHdef]; exact q28 hu hi
  have hK : Dyck (2 * L) K := by rw [hKdef]; exact q1 hT
  have hKs : q24 (2 * L) K := by rw [hKdef]; exact q14 hT hTs
  have hKH : ∀ t, K t ≤ H t := by rw [hKdef, hHdef]; exact q16 hT hu hTle
  have hW : Dyck (2 * (2 * L)) W := by rw [hWdef]; exact q1 hH
  have hWs : q24 (2 * (2 * L)) W := by rw [hWdef]; exact q14 hH hHs
  have hWi : q71 (2 * (2 * L)) W := by rw [hWdef]; exact q28 hH hHi
  have hZ : Dyck (2 * (2 * L)) Z := by rw [hZdef]; exact q34 hK
  have hZs : q24 (2 * (2 * L)) Z := by rw [hZdef]; exact q49 hK hKs
  have hWend : W (2 * (2 * L)) = 2 * L := by rw [hWdef]; exact q29 hH
  have hZend : Z (2 * (2 * L)) = 2 * L := by rw [hZdef]; exact q51 hK
  have hFW : ∀ j, j ≤ 2 * (2 * L) → FInv H (2 * L) j (W j) := by
    intro j hj; rw [hWdef]; exact q17 hH hj
  have hGZ : ∀ j, j ≤ 2 * (2 * L) → GInv K (2 * L) j (Z j) := by
    intro j hj; rw [hZdef]; exact q50 hK hj
  have hFu : ∀ q, q ≤ 2 * L → FInv u L q (H q) := by
    intro q hq; rw [hHdef]; exact q17 hu hq
  have hFT : ∀ q, q ≤ 2 * L → FInv T L q (K q) := by
    intro q hq; rw [hKdef]; exact q17 hT hq
  have hWsucc : ∀ j, j + 1 ≤ 2 * (2 * L) → W (j + 1) = H (W j) + H (j + 1 - W j) := by
    intro j hj; rw [hWdef]; exact q15 hj
  have hHsucc : ∀ q, q + 1 ≤ 2 * L → H (q + 1) = u (H q) + u (q + 1 - H q) := by
    intro q hq; rw [hHdef]; exact q15 hq
  have hTval : ∀ i, i < u L → T i = u (i + 1) - 1 := by simp_all [q13]
  have hulast := hu.last
  have hu1 := hu.q65 (by omega)
  -- midpoint identity
  have hmid : H (2 * L - W (2 * L)) = u L := by
    have h := hFW (2 * L) (by omega)
    have hs' := hHs (W (2 * L)) (by have := h.le_j; omega)
    have hHend : H (2 * L) = L := by rw [hHdef]; exact q29 hu
    have := h.lo; have := h.hi
    omega
  have hbound : ∀ j, j ≤ 2 * L → H (j - W j) ≤ u L := by
    intro j hj
    have h1 := hW.q74 (show j ≤ 2 * L by omega)
    have h2 := hW.q19 (show j ≤ 2 * L by omega)
    have h3 := hH.q19 (show j - W j ≤ 2 * L - W (2 * L) by omega)
    omega
  -- the contact claim
  have hcontact : ∀ j, j ≤ 2 * L → Z j = W j → W (j + 1) = W j + 1 := by
    intro j hj hzw
    have hF := hFW j (by omega)
    have hG := hGZ j (by omega)
    rw [hzw] at hG
    have hWj := hW.above j (by omega)
    have hlo := hF.lo
    have hWle := hF.le_j
    have hlo' := hG.lo
    have hle1 := hKH (W j)
    have hle2 := hKH (j - W j)
    have hFu' := hFu (j - W j) (by omega)
    have hFT' := hFT (j - W j) (by omega)
    have hWs1 := hWsucc j (by omega)
    have e1 : j + 1 - W j = j - W j + 1 := by omega
    rw [e1] at hWs1
    have hHs1 := hHsucc (j - W j) (by omega)
    have hyle := hFu'.le_j
    have e2 : j - W j + 1 - H (j - W j) = j - W j - H (j - W j) + 1 := by omega
    rw [e2] at hHs1
    have hincr1 := hW.mono j
    have hincr2 := hW.step j
    have hHabove := hH.above (j - W j) (by omega)
    have hb := hbound j hj
    by_contra hne
    have hzero : u (H (j - W j)) + u (j - W j - H (j - W j) + 1) = H (j - W j) := by omega
    rcases Nat.eq_zero_or_pos (H (j - W j)) with hy0 | hy0
    · aesop
    · have hmin := hFT'.min (H (j - W j) - 1) (by omega) (by omega)
      have e3 : j - W j - (H (j - W j) - 1) = j - W j - H (j - W j) + 1 := by omega
      rw [e3] at hmin
      have hTy := hTval (H (j - W j) - 1) (by omega)
      have e4 : H (j - W j) - 1 + 1 = H (j - W j) := by omega
      rw [e4] at hTy
      rw [hTy] at hmin
      have h5 := hTle (j - W j - H (j - W j) + 1)
      have h6 := hu.q19 (show 1 ≤ H (j - W j) by omega)
      omega
  -- domination on the first half
  have hdom : ∀ j, j ≤ 2 * L → Z j ≤ W j := by
    intro j
    induction j with
    | zero => intro _; rw [hZ.zero, hW.zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hZ.step j
      have h3 := hW.mono j
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · omega
      · grind
  have hfirst : ∀ j, j ≤ 2 * L → Z j ≤ q13 (2 * (2 * L)) W j := by
    intro j hj
    unfold q13
    rw [hWend]
    rcases Nat.lt_or_eq_of_le hj with hj' | hj'
    · rw [if_pos hj']
      have h1 := hdom j hj
      rcases Nat.lt_or_eq_of_le h1 with h | h
      · have := hW.mono j; omega
      · grind
    · subst hj'
      rw [if_neg (by omega)]
      have h1 := hdom (2 * L) le_rfl
      have hstep := hW.step (2 * L - 1)
      have e : 2 * L - 1 + 1 = 2 * L := by omega
      rw [e] at hstep
      have hmono := hW.mono (2 * L - 1)
      rw [e] at hmono
      rcases (by omega : W (2 * L) = W (2 * L - 1) ∨ W (2 * L) = W (2 * L - 1) + 1) with h | h
      · omega
      · have hsym := hWs (2 * L - 1) (by omega)
        rw [hWend] at hsym
        have e2 : 2 * (2 * L) - (2 * L - 1) = 2 * L + 1 := by omega
        rw [e2] at hsym
        by_contra hcon
        have hzw : Z (2 * L) = W (2 * L) := by omega
        have := hcontact (2 * L) le_rfl hzw
        omega
  -- transfer to the second half by symmetry, and past the end by constancy
  have hTW : Dyck (2 * (2 * L)) (q13 (2 * (2 * L)) W) := q10 hW hWs hWi (by omega)
  have hTWs : q24 (2 * (2 * L)) (q13 (2 * (2 * L)) W) := q45 hW hWs (by omega)
  have hTWend : q13 (2 * (2 * L)) W (2 * (2 * L)) = 2 * L := by
    rw [q46 hW hWs (by omega), hWend]
  rcases le_or_gt t (2 * L) with ht | ht
  · exact hfirst t ht
  · rcases le_or_gt t (2 * (2 * L)) with ht' | ht'
    · have h1 := hfirst (2 * (2 * L) - t) (by omega)
      have s1 := hZs (2 * (2 * L) - t) (by omega)
      have s2 := hTWs (2 * (2 * L) - t) (by omega)
      have e : 2 * (2 * L) - (2 * (2 * L) - t) = t := by omega
      rw [e] at s1 s2
      rw [hZend] at s1
      rw [hTWend] at s2
      omega
    · rw [hZ.const t ht'.le, hTW.const t ht'.le, hZend, hTWend]

theorem q75 (t : ℕ) :
    q9 (2 * L) (q4 L (q13 L u)) t ≤ q13 (2 * (2 * L)) (q4 (2 * L) (q4 L u)) t :=
  q56 hu hs hi hL rfl rfl rfl rfl rfl t

end Key

end MO366772

/-! ## Part 4: the dyadic blocks of `c` and `c*`, and the conjecture -/

namespace MO366772

open OMA.S_mo_366772

lemma q0 (n : ℕ) : 2 ^ (n + 1) = 2 * 2 ^ n := by ring

/-- The word `10`. -/
def q37 (t : ℕ) : ℕ := min t 1

lemma q30 : Dyck 2 q37 where
  zero := rfl
  mono := by intro t; simp only [q37]; omega
  step := by intro t; simp only [q37]; omega
  const := by intro t ht; simp only [q37]; omega
  above := by decide
  last := rfl

lemma q43 : q24 2 q37 := by
  intro i hi
  interval_cases i <;> decide

lemma q64 : q71 2 q37 := by
  intro t ht0 ht2
  interval_cases t
  decide

/-- Prefix counts of the increments of `c` on the block `[2^(k+1), 2^(k+2)]`. -/
def Wk : ℕ → ℕ → ℕ
  | 0 => q37
  | k + 1 => q4 (2 ^ (k + 1)) (Wk k)

/-- The same for `c*`, complemented on the blocks `[2^K, 2^(K+1)]` with `K` odd. -/
def Vk : ℕ → ℕ → ℕ
  | 0 => q37
  | k + 1 => if k % 2 = 0 then q4 (2 ^ (k + 1)) (Vk k) else q9 (2 ^ (k + 1)) (Vk k)

lemma q7 : ∀ k, Dyck (2 ^ (k + 1)) (Wk k) ∧ q24 (2 ^ (k + 1)) (Wk k) ∧
    q71 (2 ^ (k + 1)) (Wk k)
  | 0 => ⟨q30, q43, q64⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := q7 k
    rw [q0 (k + 1)]
    exact ⟨q1 h1, q14 h1 h2, q28 h1 h3⟩

lemma q3 : ∀ k, Dyck (2 ^ (k + 1)) (Vk k) ∧ q24 (2 ^ (k + 1)) (Vk k)
  | 0 => ⟨q30, q43⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := q3 k
    rw [q0 (k + 1)]
    simp only [Vk]
    split_ifs
    · exact ⟨q1 h1, q14 h1 h2⟩
    · exact ⟨q34 h1, q49 h1 h2⟩

lemma q8 {k : ℕ} (hk : k % 2 = 0) : Vk (k + 1) = q4 (2 ^ (k + 1)) (Vk k) := by grind [Vk]

lemma q21 {k : ℕ} (hk : k % 2 = 1) : Vk (k + 1) = q9 (2 ^ (k + 1)) (Vk k) := by grind [Vk]

/-- On the blocks with odd index `K = k + 1 ≥ 3`, `v_K ≤ T(w_K)`. -/
lemma q32 : ∀ n t, Vk (2 * n + 2) t ≤ q13 (2 ^ (2 * n + 3)) (Wk (2 * n + 2)) t := by
  intro n
  induction n with
  | zero =>
    intro t
    have hV := (q3 2).1
    obtain ⟨hW, hWs, hWi⟩ := q7 2
    have hTW := q10 hW hWs hWi (by norm_num)
    rcases le_or_gt t 8 with ht | ht
    · interval_cases t <;> decide
    · norm_num at hV hTW ⊢
      rw [hV.const t ht.le, hTW.const t ht.le]
      decide
  | succ n ih =>
    intro t
    have hk : (2 * n + 2) % 2 = 0 := by omega
    have hk1 : (2 * n + 2 + 1) % 2 = 1 := by omega
    have hV := (q3 (2 * n + 2)).1
    obtain ⟨hW, hWs, hWi⟩ := q7 (2 * n + 2)
    have hL4 : 4 ≤ 2 ^ (2 * n + 2 + 1) := by grind
    have hTW := q10 hW hWs hWi hL4
    have eV : Vk (2 * (n + 1) + 2) =
        q9 (2 * 2 ^ (2 * n + 2 + 1)) (q4 (2 ^ (2 * n + 2 + 1)) (Vk (2 * n + 2))) := by
      have e : 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 := by omega
      rw [e, q21 hk1, q8 hk, q0 (2 * n + 2 + 1)]
    have eW : Wk (2 * (n + 1) + 2) =
        q4 (2 * 2 ^ (2 * n + 2 + 1)) (q4 (2 ^ (2 * n + 2 + 1)) (Wk (2 * n + 2))) := by
      have e : 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 := by omega
      rw [e]
      simp only [Wk]
      rw [q0 (2 * n + 2 + 1)]
    have eP : 2 ^ (2 * (n + 1) + 3) = 2 * (2 * 2 ^ (2 * n + 2 + 1)) := by ring
    rw [eV, eW, eP]
    calc q9 (2 * 2 ^ (2 * n + 2 + 1)) (q4 (2 ^ (2 * n + 2 + 1)) (Vk (2 * n + 2))) t
        ≤ q9 (2 * 2 ^ (2 * n + 2 + 1)) (q4 (2 ^ (2 * n + 2 + 1))
            (q13 (2 ^ (2 * n + 2 + 1)) (Wk (2 * n + 2)))) t :=
          q61 (q1 hV) (q1 hTW) (q16 hV hTW (ih)) t
      _ ≤ _ := q75 hW hWs hWi hL4 t

/-- `v_K ≤ w_K` on every block. -/
lemma q66 (k t : ℕ) : Vk k t ≤ Wk k t := by
  have hcases : k = 0 ∨ k = 1 ∨ ∃ n, k = 2 * n + 2 ∨ k = 2 * n + 3 := by
    match k with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | k + 2 =>
      right; right
      rcases Nat.even_or_odd' k with ⟨n, hn | hn⟩
      · exact ⟨n, Or.inl (by omega)⟩
      · exact ⟨n, Or.inr (by omega)⟩
  rcases hcases with h | h | ⟨n, h | h⟩
  · subst h; exact le_refl _
  · subst h; exact le_refl _
  · subst h
    obtain ⟨hW, hWs, hWi⟩ := q7 (2 * n + 2)
    have h1 := q32 n t
    have h2 := q39 hW (show 4 ≤ 2 ^ (2 * n + 2 + 1) by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * n + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) t
    have e : 2 * n + 3 = 2 * n + 2 + 1 := by omega
    rw [e] at h1
    omega
  · subst h
    have hk : (2 * n + 2) % 2 = 0 := by omega
    have hV := (q3 (2 * n + 2)).1
    obtain ⟨hW, hWs, hWi⟩ := q7 (2 * n + 2)
    have hL4 : 4 ≤ 2 ^ (2 * n + 2 + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * n + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hTW := q10 hW hWs hWi hL4
    have h1 : ∀ s, Vk (2 * n + 2) s ≤ q13 (2 ^ (2 * n + 2 + 1)) (Wk (2 * n + 2)) s := by
      intro s
      have := q32 n s
      omega
    have e : 2 * n + 3 = 2 * n + 2 + 1 := by omega
    rw [e, q8 hk]
    calc q4 (2 ^ (2 * n + 2 + 1)) (Vk (2 * n + 2)) t
        ≤ q4 (2 ^ (2 * n + 2 + 1)) (q13 (2 ^ (2 * n + 2 + 1)) (Wk (2 * n + 2))) t :=
          q16 hV hTW h1 t
      _ ≤ q4 (2 ^ (2 * n + 2 + 1)) (Wk (2 * n + 2)) t :=
          q16 hTW hW (q39 hW hL4) t
      _ = Wk (2 * n + 2 + 1) t := rfl

/-! ### Values of `c` on the blocks -/

lemma q70 : c 1 = 1 := by rw [c]
lemma q58 : c 2 = 1 := by rw [c]
lemma q26 (n : ℕ) :
    c (n + 3) = c (min (c (n + 2)) (n + 2)) + c (n + 3 - max (c (n + 2)) 1) := by
  rw [c]
lemma q18 : cStar 1 = 1 := by rw [cStar]
lemma q23 : cStar 2 = 1 := by rw [cStar]
lemma q5 (n : ℕ) :
    cStar (n + 3) = n + 3 - cStar (min (cStar (n + 2)) (n + 2))
      - cStar (n + 3 - max (cStar (n + 2)) 1) := by
  rw [cStar]

lemma q44 : c 3 = 2 := by
  have := q26 0
  norm_num [q58, q70] at this
  omega

lemma q73 : c 4 = 2 := by
  have := q26 1
  norm_num [q44, q58] at this
  omega

lemma q20 : cStar 3 = 1 := by
  have := q5 0
  norm_num [q23, q18] at this
  omega

lemma q38 : cStar 4 = 2 := by
  have := q5 1
  norm_num [q20, q18] at this
  omega

lemma q27 (k : ℕ)
    (ih : ∀ t, t ≤ 2 ^ (k + 1) → c (2 ^ (k + 1) + t) = 2 ^ k + Wk k t) :
    ∀ j, j ≤ 2 * 2 ^ (k + 1) →
      c (2 * 2 ^ (k + 1) + j) = 2 ^ (k + 1) + q4 (2 ^ (k + 1)) (Wk k) j := by
  have hW := (q7 k).1
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlast := hW.last
  intro j
  induction j with
  | zero =>
    intro _
    have e : 2 * 2 ^ (k + 1) + 0 = 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
    rw [e, ih _ le_rfl]
    have : q4 (2 ^ (k + 1)) (Wk k) 0 = 0 := by simp [q4, Fr]
    rw [this]
    omega
  | succ j ihj =>
    intro hj
    rw [q15 hj]
    have hA := q17 hW (j := j) (by omega)
    have hlt := q72 hW (j := j) (by omega)
    rw [← q22 (L := 2 ^ (k + 1)) (P := Wk k) (j := j) (by omega)] at hlt
    have hprev := ihj (by omega)
    generalize q4 (2 ^ (k + 1)) (Wk k) j = A at hA hlt hprev ⊢
    have hAj := hA.le_j
    have hAL := hA.le_L
    have e : 2 * 2 ^ (k + 1) + (j + 1) = 2 * 2 ^ (k + 1) + j - 2 + 3 := by omega
    rw [e, q26]
    have e2 : 2 * 2 ^ (k + 1) + j - 2 + 2 = 2 * 2 ^ (k + 1) + j := by omega
    rw [e2, hprev, min_eq_left (by omega), max_eq_left (by omega)]
    have e3 : 2 * 2 ^ (k + 1) + j - 2 + 3 - (2 ^ (k + 1) + A) = 2 ^ (k + 1) + (j + 1 - A) := by
      omega
    rw [e3, ih A hAL, ih (j + 1 - A) (by omega)]
    omega

lemma q67 : ∀ k t, t ≤ 2 ^ (k + 1) → c (2 ^ (k + 1) + t) = 2 ^ k + Wk k t := by
  intro k
  induction k with
  | zero =>
    intro t ht
    norm_num at ht ⊢
    interval_cases t
    · simp [Wk, q37, q58]
    · simp [Wk, q37, q44]
    · simp [Wk, q37, q73]
  | succ k ih =>
    intro t ht
    rw [q0 (k + 1)] at ht ⊢
    exact q27 k ih t ht

/-! ### Values of `c*` on the blocks -/

lemma q25 (k : ℕ)
    (ih : ∀ t, t ≤ 2 ^ (k + 1) → cStar (2 ^ (k + 1) + t) + Vk k t = 2 ^ k + t) :
    ∀ j, j ≤ 2 * 2 ^ (k + 1) →
      cStar (2 * 2 ^ (k + 1) + j) = 2 ^ (k + 1) + q4 (2 ^ (k + 1)) (Vk k) j := by
  have hV := (q3 k).1
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlast := hV.last
  intro j
  induction j with
  | zero =>
    intro _
    have e : 2 * 2 ^ (k + 1) + 0 = 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
    have h0 := ih _ le_rfl
    rw [e]
    have : q4 (2 ^ (k + 1)) (Vk k) 0 = 0 := by simp [q4, Fr]
    rw [this]
    omega
  | succ j ihj =>
    intro hj
    rw [q15 hj]
    have hA := q17 hV (j := j) (by omega)
    have hlt := q72 hV (j := j) (by omega)
    rw [← q22 (L := 2 ^ (k + 1)) (P := Vk k) (j := j) (by omega)] at hlt
    have hprev := ihj (by omega)
    generalize q4 (2 ^ (k + 1)) (Vk k) j = A at hA hlt hprev ⊢
    have hAj := hA.le_j
    have hAL := hA.le_L
    have e : 2 * 2 ^ (k + 1) + (j + 1) = 2 * 2 ^ (k + 1) + j - 2 + 3 := by omega
    rw [e, q5]
    have e2 : 2 * 2 ^ (k + 1) + j - 2 + 2 = 2 * 2 ^ (k + 1) + j := by omega
    rw [e2, hprev, min_eq_left (by omega), max_eq_left (by omega)]
    have e3 : 2 * 2 ^ (k + 1) + j - 2 + 3 - (2 ^ (k + 1) + A) = 2 ^ (k + 1) + (j + 1 - A) := by
      omega
    rw [e3]
    have h1 := ih A hAL
    have h2 := ih (j + 1 - A) (by omega)
    have h3 := hV.q12 A
    have h4 := hV.q12 (j + 1 - A)
    omega

lemma q31 (k : ℕ)
    (ih : ∀ t, t ≤ 2 ^ (k + 1) → cStar (2 ^ (k + 1) + t) = 2 ^ k + Vk k t) :
    ∀ j, j ≤ 2 * 2 ^ (k + 1) →
      cStar (2 * 2 ^ (k + 1) + j) + q9 (2 ^ (k + 1)) (Vk k) j = 2 ^ (k + 1) + j := by
  have hV := (q3 k).1
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlast := hV.last
  have hV1 := hV.q65 (by omega)
  have hV0 := hV.zero
  -- q65 step of the block recursion; the value at `2L+1` may be needed when the threshold is `L`
  have hstep : ∀ j, j + 1 ≤ 2 * 2 ^ (k + 1) →
      cStar (2 * 2 ^ (k + 1) + j) + q9 (2 ^ (k + 1)) (Vk k) j = 2 ^ (k + 1) + j →
      (q9 (2 ^ (k + 1)) (Vk k) j = 2 ^ (k + 1) → cStar (2 * 2 ^ (k + 1) + 1) = 2 ^ (k + 1)) →
      cStar (2 * 2 ^ (k + 1) + (j + 1)) + q9 (2 ^ (k + 1)) (Vk k) (j + 1) =
        2 ^ (k + 1) + (j + 1) := by
    intro j hj hprev hone
    rw [q33 hj]
    have hB := q50 hV (j := j) (by omega)
    generalize q9 (2 ^ (k + 1)) (Vk k) j = B at hB hprev hone ⊢
    have hBj := hB.le_j
    have hBL := hB.le_L
    have hBge := hB.ge
    have e : 2 * 2 ^ (k + 1) + (j + 1) = 2 * 2 ^ (k + 1) + j - 2 + 3 := by omega
    rw [e, q5]
    have e2 : 2 * 2 ^ (k + 1) + j - 2 + 2 = 2 * 2 ^ (k + 1) + j := by omega
    have hcur : cStar (2 * 2 ^ (k + 1) + j) = 2 ^ (k + 1) + (j - B) := by omega
    rw [e2, hcur, min_eq_left (by omega), max_eq_left (by omega)]
    have e3 : 2 * 2 ^ (k + 1) + j - 2 + 3 - (2 ^ (k + 1) + (j - B)) = 2 ^ (k + 1) + (B + 1) := by
      omega
    rw [e3, ih (j - B) (by omega)]
    have hc2 : cStar (2 ^ (k + 1) + (B + 1)) = 2 ^ k + Vk k (B + 1) := by
      rcases Nat.lt_or_ge B (2 ^ (k + 1)) with hBl | hBl
      · exact ih (B + 1) (by omega)
      · have hBe : B = 2 ^ (k + 1) := by omega
        have e4 : 2 ^ (k + 1) + (B + 1) = 2 * 2 ^ (k + 1) + 1 := by omega
        rw [e4, hone hBe, hV.const (B + 1) (by omega)]
        omega
    rw [hc2]
    have h3 := hV.q12 (j - B)
    have h4 := hV.q12 (B + 1)
    omega
  have h0 : cStar (2 * 2 ^ (k + 1) + 0) + q9 (2 ^ (k + 1)) (Vk k) 0 = 2 ^ (k + 1) + 0 := by
    have e : 2 * 2 ^ (k + 1) + 0 = 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
    rw [e, ih _ le_rfl]
    have : q9 (2 ^ (k + 1)) (Vk k) 0 = 0 := by simp [q9, Gr]
    omega
  have h1 := hstep 0 (by omega) h0 (by
    intro hcon
    have : q9 (2 ^ (k + 1)) (Vk k) 0 = 0 := by simp [q9, Gr]
    omega)
  have hG1 : q9 (2 ^ (k + 1)) (Vk k) 1 = 1 := by
    rw [q33 (by omega)]
    grind
  have hone : cStar (2 * 2 ^ (k + 1) + 1) = 2 ^ (k + 1) := by grind
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ihj =>
    intro hj
    exact hstep j hj (ihj (by omega)) (fun _ => hone)

lemma q57 : ∀ k t, t ≤ 2 ^ (k + 1) →
    (k % 2 = 0 → cStar (2 ^ (k + 1) + t) + Vk k t = 2 ^ k + t) ∧
    (k % 2 = 1 → cStar (2 ^ (k + 1) + t) = 2 ^ k + Vk k t) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    refine ⟨fun _ => ?_, fun h => by omega⟩
    norm_num at ht ⊢
    interval_cases t
    · simp [Vk, q37, q23]
    · simp [Vk, q37, q20]
    · simp [Vk, q37, q38]
  | succ k ih =>
    intro t ht
    rw [q0 (k + 1)] at ht ⊢
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · refine ⟨fun h => by omega, fun _ => ?_⟩
      rw [q8 hk]
      exact q25 k (fun s hs => (ih s hs).1 hk) t ht
    · refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [q21 hk]
      exact q31 k (fun s hs => (ih s hs).2 hk) t ht

/-! ### The conjecture -/

theorem q54 (n : ℕ) (hn : 1 ≤ n) : cStar n ≤ c n ∧ n ≤ c n + cStar n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · grind [q70, q18]
  · obtain ⟨K, hK⟩ : ∃ K, K = Nat.log 2 n := ⟨_, rfl⟩
    have hK1 : 0 < K := by simp_all
    have hlo : 2 ^ K ≤ n := by rw [hK]; exact Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 ^ (K + 1) := by rw [hK]; exact Nat.lt_pow_succ_log_self (by norm_num) n
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = 2 ^ (k + 1) + t := ⟨n - 2 ^ (k + 1), by omega⟩
    have ht : t ≤ 2 ^ (k + 1) := by omega
    have hc := q67 k t ht
    have hcs := q57 k t ht
    have hVW := q66 k t
    have hVd := (q3 k).1.above t ht
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · have := hcs.1 hk2; omega
    · have := hcs.2 hk2; omega

theorem main_proof : ∀ n : ℕ, 1 ≤ n → |(cStar n : ℝ) - n / 2| ≤ (c n : ℝ) - n / 2 := by
  intro n hn
  obtain ⟨h1, h2⟩ := q54 n hn
  have h1' : (cStar n : ℝ) ≤ c n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ c n + cStar n := by exact_mod_cast h2
  grind

end MO366772

theorem OMA.solution : type_of% @OMA.S_mo_366772.main := MO366772.main_proof
