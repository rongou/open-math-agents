/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Air-crypto (upstream commit d4ee7919a3b0743913adb63f29f97945340d8647).
Proof from @longvvy (PR #224480, commit f61d730c47f524d6367c985df3b3bb663d12f0ca).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f61d730c47f524d6367c985df3b3bb663d12f0ca/proofs/oeis-a160120.lean
Changes: added source attribution and normalized line endings.
-/

-- Credit: @longvvy
import OMAStatements.S_oeis_a160120
import Mathlib

namespace OMA.A160120Proof

open OMA.S_oeis_a160120
open scoped BigOperators

/-! ### 1. Basic geometry of `rot`, `e₁`, `e₂`, `e₃`, `depth`, and `cross` -/

lemma q0 (p q : Point) : rot (p + q) = rot p + rot q := by
  ext <;> simp [rot] <;> ring

lemma q3 (p q : Point) : rot (p - q) = rot p - rot q := by
  ext <;> simp [rot] <;> ring

lemma q4 : rot (0, 0) = (0, 0) := by
  simp [rot]

lemma q5 : rot e₁ = e₂ := by
  simp [rot, e₁, e₂]

lemma q6 : rot e₂ = e₃ := by
  simp [rot, e₂, e₃]

lemma q7 : rot e₃ = e₁ := by
  simp [rot, e₃, e₁]

lemma q8 (p : Point) : rot (rot (rot p)) = p := by
  ext <;> (simp [rot]; try ring)

lemma q9 : Function.Injective rot := fun p q h => by
  have := congrArg (fun x => rot (rot x)) h
  simpa [q8] using this

lemma q10 (p : Point) : depth (rot p) = depth p := by
  simp only [depth, rot]
  have h1 : -p.2 + (p.1 - p.2) = p.1 - 2 * p.2 := by ring
  have h2 : -p.2 - 2 * (p.1 - p.2) = p.2 - 2 * p.1 := by ring
  have h3 : (p.1 - p.2) - 2 * (-p.2) = p.1 + p.2 := by ring
  rw [h1, h2, h3]
  omega

lemma q11 (p : Point) : 0 ≤ depth p := by
  simp only [depth]
  omega

lemma q12 (p : Point) : depth (p + e₁) ≤ depth p + 1 := by
  simp only [depth, e₁, Prod.fst_add, Prod.snd_add]
  omega

lemma q13 (p : Point) : depth (p + e₂) ≤ depth p + 1 := by
  simp only [depth, e₂, Prod.fst_add, Prod.snd_add]
  omega

lemma q14 (p : Point) : depth (p + e₃) ≤ depth p + 1 := by
  simp only [depth, e₃, Prod.fst_add, Prod.snd_add]
  omega

lemma q15 (p : Point) :
    depth p ≤ depth (p - e₁) + 1 ∧
    depth p ≤ depth (p - e₂) + 1 ∧
    depth p ≤ depth (p - e₃) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using q12 (p - e₁)
  · simpa using q13 (p - e₂)
  · simpa using q14 (p - e₃)

lemma q16 (p q : Point) : cross (rot p) (rot q) = cross p q := by
  simp only [cross, rot]
  ring

lemma q17 (r : Fin 3) (p q : Point) : cross (rotN r p) (rotN r q) = cross p q := by
  fin_cases r <;> simp [rotN, q16]

/-! ### 2. Depth bound and rotational symmetry of `stage` and `edge` -/

lemma q18 (t : ℕ) :
    (∀ p ∈ (stage t).born, depth p ≤ t) ∧ (∀ p ∈ (stage t).seen, depth p ≤ t) := by
  induction t with
  | zero =>
    constructor <;> intro p hp <;> simp only [stage, Set.mem_singleton_iff] at hp <;> subst hp
    · simp [depth]
    · simp [depth]
  | succ t ih =>
    have hstep : ∀ p, (p - e₁ ∈ (stage t).born ∨ p - e₂ ∈ (stage t).born ∨ p - e₃ ∈ (stage t).born) →
        depth p ≤ (t + 1 : ℕ) := by
      intro p hp
      have hge := q15 p
      rcases hp with h | h | h
      · have := ih.1 _ h; push_cast; omega
      · have := ih.1 _ h; push_cast; omega
      · have := ih.1 _ h; push_cast; omega
    constructor
    · intro p hp
      simp only [stage, step, Set.mem_ofPred_eq, oneOf] at hp
      apply hstep p
      rcases hp.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro p hp
      simp only [stage, step, Set.mem_ofPred_eq] at hp
      rcases hp with h | h | h | h
      · have := ih.2 _ h; push_cast; omega
      · exact hstep p (Or.inl h)
      · exact hstep p (Or.inr (Or.inl h))
      · exact hstep p (Or.inr (Or.inr h))

lemma q19 {a b c : Prop} : oneOf c a b ↔ oneOf a b c := by
  simp only [oneOf]
  tauto

lemma q20 (t : ℕ) :
    (∀ p, rot p ∈ (stage t).born ↔ p ∈ (stage t).born) ∧
    (∀ p, rot p ∈ (stage t).seen ↔ p ∈ (stage t).seen) := by
  induction t with
  | zero =>
    constructor <;> intro p <;> simp only [stage, Set.mem_singleton_iff]
    · exact ⟨fun h => q9 (by rw [h, q4]), fun h => by rw [h, q4]⟩
    · exact ⟨fun h => q9 (by rw [h, q4]), fun h => by rw [h, q4]⟩
  | succ t ih =>
    have h1 : ∀ p, rot p - e₁ ∈ (stage t).born ↔ p - e₃ ∈ (stage t).born := fun p => by
      rw [← q7, ← q3, ih.1]
    have h2 : ∀ p, rot p - e₂ ∈ (stage t).born ↔ p - e₁ ∈ (stage t).born := fun p => by
      rw [← q5, ← q3, ih.1]
    have h3 : ∀ p, rot p - e₃ ∈ (stage t).born ↔ p - e₂ ∈ (stage t).born := fun p => by
      rw [← q6, ← q3, ih.1]
    constructor
    · intro p
      simp only [stage, step, Set.mem_ofPred_eq, ih.2, h1, h2, h3]
      rw [q19]
    · intro p
      simp only [stage, step, Set.mem_ofPred_eq, ih.2, h1, h2, h3]
      tauto

lemma q21 {n : ℕ} {p q : Point} : edge n (rot p) (rot q) ↔ edge n p q := by
  simp only [edge]
  have hborn : (∃ t < n, rot p ∈ (stage t).born) ↔ (∃ t < n, p ∈ (stage t).born) := by
    constructor <;> rintro ⟨t, ht, hp⟩
    · exact ⟨t, ht, (q20 t).1 p |>.mp hp⟩
    · exact ⟨t, ht, (q20 t).1 p |>.mpr hp⟩
  have he : (rot q = rot p + e₁ ∨ rot q = rot p + e₂ ∨ rot q = rot p + e₃) ↔
      (q = p + e₁ ∨ q = p + e₂ ∨ q = p + e₃) := by
    rw [← q7, ← q5, ← q6, ← q0, ← q0, ← q0]
    simp only [q9.eq_iff]
    tauto
  rw [hborn, he]

lemma q22 {n : ℕ} (r : Fin 3) {p q : Point} :
    edge n (rotN r p) (rotN r q) ↔ edge n p q := by
  fin_cases r <;> simp [rotN, q21]

/-! ### 3. Pascal's triangle modulo 2 on the outer face `a + b = t` -/

lemma q23 (a b : ℕ) : depth ((a : ℤ), (b : ℤ)) = (a : ℤ) + (b : ℤ) := by
  simp only [depth]
  omega

lemma q24 (t : ℕ) :
    ∀ a b : ℕ, a + b = t → (((a : ℤ), (b : ℤ)) ∈ (stage t).born ↔ Odd (Nat.choose t a)) := by
  induction t with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [stage]
  | succ t ih =>
    intro a b hab
    have hdepth : depth ((a : ℤ), (b : ℤ)) = (t : ℤ) + 1 := by
      rw [q23]; omega
    have hnotseen : ((a : ℤ), (b : ℤ)) ∉ (stage t).seen := by
      intro h
      have := (q18 t).2 _ h
      omega
    have hnot3 : ((a : ℤ), (b : ℤ)) - e₃ ∉ (stage t).born := by
      intro h
      have hle := (q18 t).1 _ h
      have hd : depth (((a : ℤ), (b : ℤ)) - e₃) ≥ (t : ℤ) + 2 := by
        simp only [depth, e₃, Prod.fst_sub, Prod.snd_sub]
        omega
      omega
    simp only [stage, step, Set.mem_ofPred_eq, hnotseen, not_false_eq_true, true_and]
    have hone : ∀ A B : Prop, oneOf A B False ↔ (A ↔ ¬ B) := by
      intro A B; simp only [oneOf]; tauto
    have hrw : oneOf (((a : ℤ), (b : ℤ)) - e₁ ∈ (stage t).born)
        (((a : ℤ), (b : ℤ)) - e₂ ∈ (stage t).born)
        (((a : ℤ), (b : ℤ)) - e₃ ∈ (stage t).born) ↔
        ((((a : ℤ), (b : ℤ)) - e₁ ∈ (stage t).born) ↔
          ¬ (((a : ℤ), (b : ℤ)) - e₂ ∈ (stage t).born)) := by
      simpa [hnot3] using hone (((a : ℤ), (b : ℤ)) - e₁ ∈ (stage t).born)
        (((a : ℤ), (b : ℤ)) - e₂ ∈ (stage t).born)
    rw [hrw]
    cases a with
    | zero =>
      have hb : b = t + 1 := by omega
      subst hb
      have hnot1 : (((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) - e₁ ∉ (stage t).born := by
        intro h
        have hle := (q18 t).1 _ h
        have hd : depth ((((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) - e₁) ≥ (t : ℤ) + 3 := by
          simp only [depth, e₁, Prod.fst_sub, Prod.snd_sub]
          omega
        omega
      have heq2 : (((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) - e₂ = (((0 : ℕ) : ℤ), (t : ℤ)) := by
        ext <;> simp [e₂]
      rw [heq2, ih 0 t (by omega)]
      simp only [Nat.choose_zero_right, odd_one, not_true_eq_false, iff_false, iff_true]
      exact hnot1
    | succ a' =>
      cases b with
      | zero =>
        have ha : a' = t := by omega
        subst a'
        have hnot2 : (((t + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) - e₂ ∉ (stage t).born := by
          intro h
          have hle := (q18 t).1 _ h
          have hd : depth ((((t + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) - e₂) ≥ (t : ℤ) + 3 := by
            simp only [depth, e₂, Prod.fst_sub, Prod.snd_sub]
            omega
          omega
        have heq1 : (((t + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) - e₁ = ((t : ℤ), ((0 : ℕ) : ℤ)) := by
          ext <;> simp [e₁]
        rw [heq1, ih t 0 (by omega)]
        simp only [Nat.choose_self, odd_one, true_iff, iff_true]
        exact hnot2
      | succ b' =>
        have heq1 : (((a' + 1 : ℕ) : ℤ), ((b' + 1 : ℕ) : ℤ)) - e₁ =
            ((a' : ℤ), ((b' + 1 : ℕ) : ℤ)) := by
          ext <;> simp [e₁]
        have heq2 : (((a' + 1 : ℕ) : ℤ), ((b' + 1 : ℕ) : ℤ)) - e₂ =
            (((a' + 1 : ℕ) : ℤ), (b' : ℤ)) := by
          ext <;> simp [e₂]
        rw [heq1, heq2, ih a' (b' + 1) (by omega), ih (a' + 1) b' (by omega)]
        rw [Nat.choose_succ_succ, Nat.odd_add, Nat.not_odd_iff_even]

/-! ### 4. Binomial coefficient parity via `(X + 1) ^ (2 ^ k) = X ^ (2 ^ k) + 1` in `(ZMod 2)[X]` -/

lemma q25 (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [Nat.odd_iff]
  have h2 : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [h2]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases (n % 2) <;> decide

lemma q26 (k : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k)) = Polynomial.X ^ (2 ^ k) + 1 := by
  simpa using add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k

lemma q27 (n m : ℕ) :
    ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n).coeff m = (Nat.choose n m : ZMod 2) := by
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)) = Polynomial.X + Polynomial.C 1 := by simp
  rw [h1, Polynomial.coeff_X_add_C_pow]
  simp

lemma q28 (k j : ℕ) (hj : j < 2 ^ k) :
    Odd (Nat.choose (j + 2 ^ k) (2 ^ k)) := by
  rw [← q25, ← q27]
  rw [pow_add, q26, mul_add, mul_one, Polynomial.coeff_add]
  have h1 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ j * Polynomial.X ^ (2 ^ k)).coeff (2 ^ k) = 1 := by
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    simp [q27]
  have h2 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ j).coeff (2 ^ k) = 0 := by
    rw [q27, Nat.choose_eq_zero_of_lt hj]
    simp
  rw [h1, h2, add_zero]

lemma q29 (r a : ℕ) (ha : a < 2 ^ r) :
    Odd (Nat.choose (2 ^ r - 1) a) := by
  rw [← q25, ← q27]
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hmul : (Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r - 1) =
      (Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (∑ i ∈ Finset.range (2 ^ r), (Polynomial.X : Polynomial (ZMod 2)) ^ i) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos, q26]
    have hgs := geom_sum_mul (Polynomial.X : Polynomial (ZMod 2)) (2 ^ r)
    have hneg : (Polynomial.X - 1 : Polynomial (ZMod 2)) = Polynomial.X + 1 := by
      have : (-1 : Polynomial (ZMod 2)) = 1 := by
        ext n; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
      rw [sub_eq_add_neg, this]
    have hneg2 : (Polynomial.X ^ (2 ^ r) - 1 : Polynomial (ZMod 2)) = Polynomial.X ^ (2 ^ r) + 1 := by
      have : (-1 : Polynomial (ZMod 2)) = 1 := by
        ext n; simp only [Polynomial.coeff_neg, Polynomial.coeff_one]; split_ifs <;> decide
      rw [sub_eq_add_neg, this]
    rw [hneg, hneg2] at hgs
    rw [mul_comm, hgs]
  have hne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r - 1) =
      ∑ i ∈ Finset.range (2 ^ r), (Polynomial.X : Polynomial (ZMod 2)) ^ i :=
    mul_left_cancel₀ hne hmul
  rw [hpoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Polynomial.coeff_X_pow, Ne.symm hba]
  · intro hna
    exact absurd ha (by simpa using hna)

/-! ### 5. The six conjuncts of `dyadicGeometry k` -/

lemma q30 (k : ℕ) : allRhombi (2 ^ (k + 1)) (2 ^ k) := by
  intro r j hj
  rw [q22, q22, q22, q22]
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨j, by omega, ?_⟩, Or.inl (by ext <;> simp [e₁])⟩
    rw [show ((j : ℤ), (0 : ℤ)) = ((j : ℤ), ((0 : ℕ) : ℤ)) by rfl]
    rw [q24 j j 0 (by omega)]
    simp
  · refine ⟨⟨j, by omega, ?_⟩, Or.inr (Or.inl (by ext <;> simp [e₂]))⟩
    rw [show ((0 : ℤ), (j : ℤ)) = (((0 : ℕ) : ℤ), (j : ℤ)) by rfl]
    rw [q24 j 0 j (by omega)]
    simp
  · refine ⟨⟨j + 2 ^ k, by omega, ?_⟩, Or.inl (by ext <;> simp [e₁])⟩
    rw [q24 (j + 2 ^ k) j (2 ^ k) (by omega)]
    have : Nat.choose (j + 2 ^ k) j = Nat.choose (j + 2 ^ k) (2 ^ k) := by
      rw [← Nat.choose_symm_add, add_comm]
    rw [this]
    exact q28 k j hj
  · refine ⟨⟨j + 2 ^ k, by omega, ?_⟩, Or.inr (Or.inl (by ext <;> simp [e₂]))⟩
    rw [q24 (j + 2 ^ k) (2 ^ k) j (by omega)]
    exact q28 k j hj

lemma q31 (k : ℕ) : ¬ allRhombi (2 ^ (k + 1) - 1) (2 ^ k) := by
  intro hall
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h3 := (hall 0 (2 ^ k - 1) (by omega)).2.2.1
  simp only [rotN, Fin.val_zero, ↓reduceIte] at h3
  rcases h3.1 with ⟨s, hs, hborn⟩
  have hle := (q18 s).1 _ hborn
  have hd : depth (((2 ^ k - 1 : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) = (2 ^ (k + 1) - 1 : ℕ) := by
    rw [q23]
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega
  omega

lemma q32 (t : ℕ) (p q : Point) (he : edge t p q) :
    depth p < (t : ℤ) ∧ depth q ≤ (t : ℤ) := by
  rcases he with ⟨⟨s, hs, hp⟩, hq⟩
  have hdp := (q18 s).1 _ hp
  refine ⟨by omega, ?_⟩
  rcases hq with rfl | rfl | rfl
  · have := q12 p; omega
  · have := q13 p; omega
  · have := q14 p; omega

lemma q33 (k : ℕ) {p q : Point}
    (h : basicOuter (2 ^ (k + 1) - 1) p q) : (p, q) ∈ exterior (2 ^ (k + 1)) := by
  set t := 2 ^ (k + 1)
  set m := t - 1
  have htpos : 1 ≤ t := Nat.one_le_two_pow
  rcases h with ⟨a, b, hab, rfl, hq⟩
  have hborn : ((a : ℤ), (b : ℤ)) ∈ (stage m).born := by
    rw [q24 m a b hab]
    exact q29 (k + 1) a (by omega)
  have hedge : edge t ((a : ℤ), (b : ℤ)) q := by
    refine ⟨⟨m, by omega, hborn⟩, ?_⟩
    rcases hq with rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  refine ⟨hedge, ?_⟩
  rcases hq with rfl | ⟨ha, rfl⟩
  · simp only [depth, e₁, Prod.fst_add, Prod.snd_add]
    omega
  · simp only [depth, e₂, Prod.fst_add, Prod.snd_add]
    omega

lemma q34 {n : ℕ} {p q : Point} :
    (rot p, rot q) ∈ exterior n ↔ (p, q) ∈ exterior n := by
  simp only [exterior, Set.mem_ofPred_eq, q21, q10]

lemma q35 {m : ℕ} {p q : Point} :
    outer m (rot p) (rot q) ↔ outer m p q := by
  simp only [outer, q8]
  tauto

lemma q36 {t m : ℕ} (hm : m + 1 = t) {p q : Point}
    (hpq : edge t p q) (hdq : depth q = (t : ℤ)) (hsum : q.1 + q.2 = (t : ℤ)) :
    outer m p q := by
  rcases hpq with ⟨⟨s, hs, hborn⟩, hstep⟩
  have hdp_le : depth p ≤ (m : ℤ) := by
    have := (q18 s).1 _ hborn
    omega
  have hq0 : 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    have : q.1 - 2 * q.2 ≤ (t : ℤ) ∧ q.2 - 2 * q.1 ≤ (t : ℤ) := by
      simp only [depth] at hdq
      omega
    omega
  rcases hstep with rfl | rfl | rfl
  · -- q = p + e₁
    have hp_sum : p.1 + p.2 = (m : ℤ) := by
      simp only [e₁, Prod.fst_add, Prod.snd_add] at hsum; omega
    have hp_nonneg : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      simp only [depth] at hdp_le; omega
    left
    refine ⟨p.1.toNat, p.2.toNat, by omega, ?_, Or.inl rfl⟩
    ext <;> simp [Int.toNat_of_nonneg hp_nonneg.1, Int.toNat_of_nonneg hp_nonneg.2]
  · -- q = p + e₂
    have hp_sum : p.1 + p.2 = (m : ℤ) := by
      simp only [e₂, Prod.fst_add, Prod.snd_add] at hsum; omega
    have hp_nonneg : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      simp only [depth] at hdp_le; omega
    by_cases ha : 0 < p.1
    · left
      refine ⟨p.1.toNat, p.2.toNat, by omega, ?_, Or.inr ⟨by omega, rfl⟩⟩
      ext <;> simp [Int.toNat_of_nonneg hp_nonneg.1, Int.toNat_of_nonneg hp_nonneg.2]
    · have hp1 : p.1 = 0 := by omega
      have hp2 : p.2 = (m : ℤ) := by omega
      right; right
      refine ⟨m, 0, by omega, ?_, Or.inl ?_⟩
      · ext <;> simp [rot, hp1, hp2]
      · ext <;> simp [rot, e₁, e₂, hp1, hp2]
  · -- q = p + e₃: impossible since p.1 + p.2 = t + 2 > m
    have hp_sum : p.1 + p.2 = (t : ℤ) + 2 := by
      simp only [e₃, Prod.fst_add, Prod.snd_add] at hsum; omega
    have : p.1 + p.2 ≤ depth p := by simp only [depth]; omega
    omega

lemma q37 (k : ℕ) :
    exterior (2 ^ (k + 1)) = {pq | outer (2 ^ (k + 1) - 1) pq.1 pq.2} := by
  set t := 2 ^ (k + 1)
  set m := t - 1
  have hm : m + 1 = t := Nat.sub_add_cancel Nat.one_le_two_pow
  ext ⟨p, q⟩
  constructor
  · rintro ⟨hedge, hdq⟩
    have hmax : q.1 + q.2 = (t : ℤ) ∨ (rot q).1 + (rot q).2 = (t : ℤ) ∨
        (rot (rot q)).1 + (rot (rot q)).2 = (t : ℤ) := by
      simp only [depth] at hdq
      simp only [rot]
      omega
    rcases hmax with h0 | h1 | h2
    · exact q36 hm hedge hdq h0
    · change outer m p q
      rw [← q35]
      exact q36 hm (q21.mpr hedge) (by rw [q10]; exact hdq) h1
    · change outer m p q
      rw [← q35, ← q35]
      exact q36 hm (q21.mpr (q21.mpr hedge))
        (by rw [q10, q10]; exact hdq) h2
  · intro h
    rcases h with h0 | h1 | h2
    · exact q33 k h0
    · rw [← q34]
      exact q33 k h1
    · rw [← q34, ← q34]
      exact q33 k h2

/-! ### 6. Cardinality of `exterior` (`6 * m + 3`) -/

def q38 (m : ℕ) : Finset (Point × Point) :=
  (Finset.range (m + 1)).image fun (a : ℕ) =>
    (((a : ℤ), ((m - a : ℕ) : ℤ)), ((a : ℤ), ((m - a : ℕ) : ℤ)) + e₁)

def q39 (m : ℕ) : Finset (Point × Point) :=
  (Finset.Icc 1 m).image fun (a : ℕ) =>
    (((a : ℤ), ((m - a : ℕ) : ℤ)), ((a : ℤ), ((m - a : ℕ) : ℤ)) + e₂)

def q40 (m : ℕ) : Finset (Point × Point) :=
  q38 m ∪ q39 m

lemma q41 (m : ℕ) (pq : Point × Point) :
    pq ∈ q40 m ↔ basicOuter m pq.1 pq.2 := by
  rcases pq with ⟨p, q⟩
  simp only [q40, q38, q39, Finset.mem_union,
    Finset.mem_image, Finset.mem_range, Finset.mem_Icc, basicOuter]
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ⟨ha1, ha2⟩, h⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨a, m - a, by omega, rfl, Or.inl rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨a, m - a, by omega, rfl, Or.inr ⟨by omega, rfl⟩⟩
  · rintro ⟨a, b, hab, rfl, hq⟩
    have hb : b = m - a := by omega
    subst hb
    rcases hq with rfl | ⟨ha, rfl⟩
    · exact Or.inl ⟨a, by omega, rfl⟩
    · exact Or.inr ⟨a, ⟨by omega, by omega⟩, rfl⟩

lemma q42 (m : ℕ) : (q40 m).card = 2 * m + 1 := by
  have hdisj : Disjoint (q38 m) (q39 m) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [q38, q39, Finset.mem_image] at h1 h2
    rcases h1 with ⟨a1, _, rfl⟩
    rcases h2 with ⟨a2, _, h⟩
    have hq := (Prod.mk.inj h).2
    have hp := (Prod.mk.inj h).1
    have h1x := congrArg Prod.fst hp
    have h2x := congrArg Prod.fst hq
    simp only [e₁, e₂, Prod.fst_add] at h1x h2x
    omega
  have hc1 : (q38 m).card = m + 1 := by
    rw [q38, Finset.card_image_of_injective]
    · exact Finset.card_range (m + 1)
    · intro a b h
      have := congrArg (fun x => x.1.1) h
      simp only at this
      exact Int.natCast_inj.mp this
  have hc2 : (q39 m).card = m := by
    rw [q39, Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congrArg (fun x => x.1.1) h
      simp only at this
      exact Int.natCast_inj.mp this
  rw [q40, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

def q43 (pq : Point × Point) : Point × Point := (rot pq.1, rot pq.2)

lemma q44 : Function.Injective q43 := fun ⟨p1, q1⟩ ⟨p2, q2⟩ h => by
  rcases Prod.mk.inj h with ⟨hp, hq⟩
  exact Prod.ext (q9 hp) (q9 hq)

lemma q45 (pq : Point × Point) : q43 (q43 (q43 pq)) = pq := by
  ext <;> simp [q43, q8]

lemma q46 {m : ℕ} (_hm : 1 ≤ m) {p q : Point}
    (h1 : basicOuter m p q) (h2 : basicOuter m (rot p) (rot q)) : False := by
  rcases h1 with ⟨a1, b1, hab1, rfl, hq1⟩
  rcases h2 with ⟨a2, b2, hab2, hp2, hq2⟩
  have h1x : (rot ((a1 : ℤ), (b1 : ℤ))).1 = (a2 : ℤ) := congrArg Prod.fst hp2
  have h1y : (rot ((a1 : ℤ), (b1 : ℤ))).2 = (b2 : ℤ) := congrArg Prod.snd hp2
  simp only [rot] at h1x h1y
  have hb1 : b1 = 0 := by omega
  have ha2 : a2 = 0 := by omega
  have ha1 : a1 = m := by omega
  have hb2 : b2 = m := by omega
  rcases hq2 with hq2 | ⟨ha2pos, _⟩
  · -- rot q = (a2, b2) + e₁ = (1, m)
    have hqx := congrArg Prod.fst hq2
    have hqy := congrArg Prod.snd hq2
    rcases hq1 with rfl | ⟨_, rfl⟩
    · simp only [rot, e₁, Prod.fst_add, Prod.snd_add] at hqx hqy; omega
    · simp only [rot, e₁, e₂, Prod.fst_add, Prod.snd_add] at hqx hqy; omega
  · omega

lemma q47 {m : ℕ} (hm : 1 ≤ m) :
    ({pq : Point × Point | outer m pq.1 pq.2}).encard = ((6 * m + 3 : ℕ) : ℕ∞) := by
  set F0 := q40 m
  set F1 := F0.image (fun pq => q43 (q43 pq))
  set F2 := F0.image q43
  have hset : ({pq : Point × Point | outer m pq.1 pq.2}) = ((F0 ∪ F1 ∪ F2 : Finset (Point × Point)) : Set (Point × Point)) := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, F1, F2,
      Finset.mem_image, F0, q41, outer]
    constructor
    · rintro (h0 | h1 | h2)
      · exact Or.inl (Or.inl h0)
      · refine Or.inl (Or.inr ⟨(rot p, rot q), h1, ?_⟩)
        simp [q43, q8]
      · refine Or.inr ⟨(rot (rot p), rot (rot q)), h2, ?_⟩
        simp [q43, q8]
    · rintro ((h0 | ⟨⟨p', q'⟩, h1, heq⟩) | ⟨⟨p', q'⟩, h2, heq⟩)
      · exact Or.inl h0
      · have : (rot p, rot q) = (p', q') := by
          have := congrArg q43 heq
          simpa [q43, q8] using this.symm
        rcases Prod.mk.inj this with ⟨hp, hq⟩
        exact Or.inr (Or.inl (by rwa [hp, hq]))
      · have : (rot (rot p), rot (rot q)) = (p', q') := by
          have := congrArg (fun x => q43 (q43 x)) heq
          simpa [q43, q8] using this.symm
        rcases Prod.mk.inj this with ⟨hp, hq⟩
        exact Or.inr (Or.inr (by rwa [hp, hq]))
  have hF1_mem : ∀ x, x ∈ F1 ↔ basicOuter m (rot x.1) (rot x.2) := by
    intro ⟨p, q⟩
    simp only [F1, Finset.mem_image, F0, q41]
    constructor
    · rintro ⟨⟨p', q'⟩, h', heq⟩
      have : (rot p, rot q) = (p', q') := by
        have := congrArg q43 heq
        simpa [q43, q8] using this.symm
      rcases Prod.mk.inj this with ⟨hp, hq⟩
      rwa [hp, hq]
    · intro h
      exact ⟨(rot p, rot q), h, by simp [q43, q8]⟩
  have hF2_mem : ∀ x, x ∈ F2 ↔ basicOuter m (rot (rot x.1)) (rot (rot x.2)) := by
    intro ⟨p, q⟩
    simp only [F2, Finset.mem_image, F0, q41]
    constructor
    · rintro ⟨⟨p', q'⟩, h', heq⟩
      have : (rot (rot p), rot (rot q)) = (p', q') := by
        have := congrArg (fun x => q43 (q43 x)) heq
        simpa [q43, q8] using this.symm
      rcases Prod.mk.inj this with ⟨hp, hq⟩
      rwa [hp, hq]
    · intro h
      exact ⟨(rot (rot p), rot (rot q)), h, by simp [q43, q8]⟩
  have hd01 : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    exact q46 hm ((q41 m x).mp h0) ((hF1_mem x).mp h1)
  have hd02 : Disjoint F0 F2 := by
    rw [Finset.disjoint_left]
    intro x h0 h2
    have h0' : basicOuter m (rot (rot (rot x.1))) (rot (rot (rot x.2))) := by
      simpa [q8] using (q41 m x).mp h0
    exact q46 hm ((hF2_mem x).mp h2) h0'
  have hd12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact q46 hm ((hF1_mem x).mp h1) ((hF2_mem x).mp h2)
  have hc0 : F0.card = 2 * m + 1 := q42 m
  have hc1 : F1.card = 2 * m + 1 := by
    have hinj : Function.Injective (fun pq => q43 (q43 pq)) :=
      q44.comp q44
    dsimp only [F1]
    rw [Finset.card_image_of_injective _ hinj, hc0]
  have hc2 : F2.card = 2 * m + 1 := by
    dsimp only [F2]
    rw [Finset.card_image_of_injective _ q44, hc0]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)]
  rw [Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
  have : 2 * m + 1 + (2 * m + 1) + (2 * m + 1) = 6 * m + 3 := by omega
  rw [this]

/-! ### 7. Enclosed area formula -/

lemma q48 (k : ℕ) :
    enclosedArea (2 ^ (k + 1) - 1) = 6 * ((2 ^ k : ℕ) : ℤ) * ((2 ^ (k + 1) - 1 : ℕ) : ℤ) := by
  set m := 2 ^ (k + 1) - 1
  have hm : (m : ℤ) + 1 = 2 * ((2 ^ k : ℕ) : ℤ) := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  simp only [enclosedArea, q17]
  have hinner : ∀ i : ℕ,
      cross (firstVertex m i) (toothVertex m i) +
        cross (toothVertex m i) (firstVertex m (i + 1)) = -((m : ℤ) + 1) := by
    intro i
    simp only [cross, firstVertex, toothVertex, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hm]
  ring

/-! ### 8. Main theorem -/

theorem q49 : ∀ k : ℕ, dyadicGeometry k := by
  intro k
  dsimp only [dyadicGeometry]
  have hpos : 1 ≤ 2 ^ (k + 1) - 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    omega
  refine ⟨q30 k, q31 k, q32 (2 ^ (k + 1)),
    q37 k, ?_, q48 k⟩
  rw [q37 k]
  exact q47 hpos

end OMA.A160120Proof

open OMA.A160120Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a160120.main :=
  q49
