import FormalConjectures.OEIS.«228591»

/-!
# Prime windows in the odd-composite determinant conjecture

H1 concerns affine independence of the columns of a prime-incidence matrix.
H2 concerns extending a nonzero-total weighted relation by one window.
The order of these windows is half the size of Sun's original matrix.

The parity identities are Sun's result in OEIS A228591. Independently of
either hypothesis, unbounded_each_parity proves that for every prime p both
parities have arbitrarily large determinants nonzero modulo p. It uses the
nonperiodicity of the odd-prime indicator and the first failed linear
recurrence. The adjugate and triangular-block proof adapts the Apache-2.0
code in reductions/OeisA24356.conjecture.R1.H2.R1.lean in this repository
to arbitrary finite fields and to this different sequence.
-/

open Matrix Finset

namespace OMA.R_OeisA228591_conjecture_R1

/-- Balanced weights. No nonzero vector of total weight zero has prime
weight zero throughout the first k translated windows. -/
def H1 : Prop := ∀ (s k : ℕ), s ∈ ({1, 2} : Finset ℕ) → 8 ≤ k →
  ∀ b : Fin k → ℤ, (∑ j, b j) = 0 →
  (∀ i < k, (∑ j, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0) = 0) → b = 0

/-- Unbalanced weights. If the primes account for the entire nonzero
weight in each of the first k windows, they do so in the next window. -/
def H2 : Prop := ∀ (s k : ℕ), s ∈ ({1, 2} : Finset ℕ) → 8 ≤ k →
  ∀ b : Fin k → ℤ, (∑ j, b j) ≠ 0 →
  (∀ i < k, (∑ j, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0) = ∑ j, b j) →
  (∑ j, if Nat.Prime (2*(k+j.val+s)+1) then b j else 0) = ∑ j, b j

/-- Sun's two smaller determinants, obtained by permuting rows and columns. -/
lemma parity_minors (k : ℕ) :
  let indicator (s j : ℕ) : ℕ := if Nat.Prime (2*(j+s)+1) then 0 else 1
  let hankel (s : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j => (indicator s (i.val+j.val) : ℤ)
  |OeisA228591.a (2*k)| = (hankel 1).det ^ 2 ∧
  |OeisA228591.a (2*k+1)| = (hankel 2).det ^ 2 := by
  let indicator (s j : ℕ) : ℕ := if Nat.Prime (2*(j+s)+1) then 0 else 1
  let entry (i j : ℕ) : ℤ :=
    if i+j+2 = 2 ∨ ((i+j+2)%2 = 1 ∧ ¬ Nat.Prime (i+j+2)) then 1 else 0

  let mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry i.val j.val

  let hankel (s k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
    fun i j => (indicator s (i.val + j.val) : ℤ)

  let evenOrder (k : ℕ) : (Fin k ⊕ Fin k) ≃ Fin (2*k) :=
    { toFun := Sum.elim (fun i => ⟨2*i.val, by omega⟩) (fun i => ⟨2*i.val+1, by omega⟩)
      invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
      left_inv := by
        rintro (i|i) <;> simp
        apply Fin.ext
        simp
        omega
      right_inv := by
        intro i
        dsimp only
        split <;> apply Fin.ext <;> simp <;> omega }

  let oddOrder (k : ℕ) : (Fin k ⊕ (Fin 1 ⊕ Fin k)) ≃ Fin (2*k+1) :=
    { toFun := Sum.elim (fun i => ⟨2*i.val+1, by omega⟩)
        (Sum.elim (fun _ => ⟨0, by omega⟩) (fun i => ⟨2*i.val+2, by omega⟩))
      invFun i := if h : i.val % 2 = 1 then .inl ⟨i.val/2, by omega⟩
        else if h0 : i.val = 0 then .inr (.inl 0) else .inr (.inr ⟨i.val/2-1, by omega⟩)
      left_inv := by
        rintro (i|i|i) <;> simp
        all_goals (apply Fin.ext; simp <;> omega)
      right_inv := by
        intro i
        dsimp only
        split
        · apply Fin.ext; simp; omega
        · split <;> apply Fin.ext <;> simp <;> omega }

  let reverseGroups (k : ℕ) : Equiv.Perm (Fin k ⊕ (Fin 1 ⊕ Fin k)) :=
    let flip : Fin k ⊕ (Fin 1 ⊕ Fin k) → Fin k ⊕ (Fin 1 ⊕ Fin k) :=
      Sum.elim (fun i => .inr (.inr i)) (Sum.elim (fun i => .inr (.inl i)) Sum.inl)
    { toFun := flip, invFun := flip, left_inv := by rintro (i|i|i) <;> rfl,
      right_inv := by rintro (i|i|i) <;> rfl }

  have mixed_entry (a b t : ℕ) (h : a+b+2 = 2*t+1) :
      entry a b = (if Nat.Prime (2*t+1) then 0 else 1 : ℤ) := by
    unfold entry
    rw [h]
    split <;> split <;> simp_all

  have zero_entry (a b : ℕ) (h : (a+b+2)%2 = 0) (h' : 0 < a+b) :
      entry a b = 0 := by
    unfold entry
    rw [if_neg (by omega)]

  have even_abs (k : ℕ) : |OeisA228591.a (2*k)| = (hankel 1 k).det ^ 2 := by
    let r := evenOrder k
    let c := (Equiv.sumComm (Fin k) (Fin k)).trans r
    let corner : Matrix (Fin k) (Fin k) ℤ := fun i j => entry (2*i.val) (2*j.val)
    have block : (mat (2*k)).submatrix r c =
        Matrix.fromBlocks (hankel 1 k) corner 0 (hankel 1 k) := by
      ext (i|i) (j|j)
      · change entry (2*_) (2*_+1) = hankel 1 k i j
        simpa [hankel, indicator, Nat.cast_ite] using
          mixed_entry (2*i.val) (2*j.val+1) (i.val+j.val+1) (by omega)
      · rfl
      · exact zero_entry _ _ (by change (2*i.val+1+(2*j.val+1)+2)%2 = 0; omega)
          (by change 0 < 2*i.val+1+(2*j.val+1); omega)
      · change entry (2*_+1) (2*_) = hankel 1 k i j
        simpa [hankel, indicator, Nat.cast_ite] using
          mixed_entry (2*i.val+1) (2*j.val) (i.val+j.val+1) (by omega)
    change |(mat (2*k)).det| = _
    rw [← Matrix.abs_det_submatrix_equiv_equiv r c, block, Matrix.det_fromBlocks_zero₂₁,
      ← sq, abs_of_nonneg (sq_nonneg _)]

  have odd_abs (k : ℕ) : |OeisA228591.a (2*k+1)| = (hankel 2 k).det ^ 2 := by
    let r := oddOrder k
    let c := (reverseGroups k).trans r
    let B : Matrix (Fin k) (Fin 1 ⊕ Fin k) ℤ := fun i j =>
      (mat (2*k+1)).submatrix r c (.inl i) (.inr j)
    let C : Matrix (Fin 1) (Fin k) ℤ := fun i j =>
      (mat (2*k+1)).submatrix r c (.inr (.inl i)) (.inr (.inr j))
    have block : (mat (2*k+1)).submatrix r c = Matrix.fromBlocks (hankel 2 k) B 0
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) C 0 (hankel 2 k)) := by
      ext (i|i|i) (j|j|j)
      · change entry (2*_+1) (2*_+2) = hankel 2 k i j
        simpa [hankel, indicator, Nat.cast_ite] using
          mixed_entry (2*i.val+1) (2*j.val+2) (i.val+j.val+2) (by omega)
      · rfl
      · rfl
      · exact zero_entry 0 (2*j.val+2) (by omega) (by omega)
      · fin_cases i; fin_cases j; rfl
      · rfl
      · exact zero_entry (2*i.val+2) (2*j.val+2) (by omega) (by omega)
      · exact zero_entry (2*i.val+2) 0 (by omega) (by omega)
      · change entry (2*_+2) (2*_+1) = hankel 2 k i j
        simpa [hankel, indicator, Nat.cast_ite] using
          mixed_entry (2*i.val+2) (2*j.val+1) (i.val+j.val+2) (by omega)
    change |(mat (2*k+1)).det| = _
    rw [← Matrix.abs_det_submatrix_equiv_equiv r c, block, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, ← sq, abs_of_nonneg (sq_nonneg _)]
  exact ⟨even_abs k, odd_abs k⟩

/-- Over every finite field, each shift of the odd-composite sequence
has leading Hankel minors nonzero at unbounded orders. -/
theorem unbounded_moments (K : Type*) [Field K] [Fintype K] (s bound : ℕ) :
    ∃ n ≥ bound, (Matrix.of fun i j : Fin n =>
      ((if Nat.Prime (2*(i.val+j.val+s)+1) then 0 else 1 : ℕ) : K)).det ≠ 0 := by
  let indicator (s j : ℕ) : ℕ := if Nat.Prime (2*(j+s)+1) then 0 else 1
  have no_eventual_period (s N d : ℕ) (hd : 0 < d) :
      ¬ ∀ k ≥ N, indicator s (k + d) = indicator s k := by
    intro period
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * (N + s + 1) + 1)
    obtain ⟨r, hr⟩ := hprime.odd_of_ne_two (by omega)
    let k := r - s
    have hk : N ≤ k := by dsimp [k]; omega
    have hrep : 2 * (k + s) + 1 = p := by dsimp [k]; omega
    have iter (j : ℕ) : indicator s (k + j * d) = indicator s k := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, period _ (by omega), ih]
    have hcomp : ¬ Nat.Prime (p * (2 * d + 1)) :=
      Nat.not_prime_mul (by omega) (by omega)
    have hrep' : 2 * (k + p * d + s) + 1 = p * (2 * d + 1) := by
      calc
        _ = p * (2 * d) + (2 * (k + s) + 1) := by ring
        _ = _ := by rw [hrep]; ring
    have heq := iter p
    simp [indicator, hrep, hrep', hprime, hcomp] at heq
  have residual_fails (s d : ℕ)
      (c : Fin (d+1) → K) (last : c (Fin.last d) ≠ 0) :
      ∃ i, ∑ j, c j * (indicator s (i+j.val) : K) ≠ 0 := by
    classical
    by_contra! rel
    let f (i : ℕ) : K := indicator s i
    let state (i : ℕ) (j : Fin (d+1)) := f (i+j.val)
    have forward (i j : ℕ) (h : state i = state j) : state (i+1) = state (j+1) := by
      have next (v : Fin d) : f (i+1+v.val) = f (j+1+v.val) := by
        simpa [state, Nat.add_assoc, Nat.add_comm 1] using congrFun h v.succ
      have a := rel (i+1)
      have b := rel (j+1)
      change (∑ t, c t * f (i+1+t.val)) = 0 at a
      change (∑ t, c t * f (j+1+t.val)) = 0 at b
      rw [Fin.sum_univ_castSucc] at a b
      simp only [Fin.val_castSucc, Fin.val_last] at a b
      simp_rw [next] at a
      have tail := mul_left_cancel₀ last (add_left_cancel (a.trans b.symm))
      funext t
      exact Fin.lastCases tail (fun v => next v) t
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite state
    have impossible (i j : ℕ) (lt : i < j) (eq : state i = state j) : False := by
      have all_eq (t : ℕ) : state (i+t) = state (j+t) := by
        induction t with
        | zero => simpa using eq
        | succ t ih => exact forward _ _ ih
      apply no_eventual_period s i (j-i) (by omega)
      intro k hk
      have h := congrFun (all_eq (k-i)) 0
      change f (i+(k-i)+0) = f (j+(k-i)+0) at h
      rw [show i+(k-i)+0 = k by omega, show j+(k-i)+0 = k+(j-i) by omega] at h
      dsimp [f, indicator] at h ⊢
      split_ifs at * <;> simp_all
    rcases lt_or_gt_of_ne ne with h | h
    · exact impossible i j h eq
    · exact impossible j i h eq.symm

  have arbitrarily_large_minor (s : ℕ) :
      ∀ bound : ℕ, ∃ n ≥ bound,
        (Matrix.of fun i j : Fin n => (indicator s (i.val+j.val) : K)).det ≠ 0 := by
    classical
    let hankel (f : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => f (i.val + j.val)
    let residual {d : ℕ} (f : ℕ → K) (c : Fin (d + 1) → K) (i : ℕ) : K :=
      ∑ k, c k * f (i + k.val)
    /- The adjugate fits a recurrence over the field to the first d rows. -/
    have fit (f : ℕ → K) (d : ℕ) :
        ∃ c : Fin (d + 1) → K, c (Fin.last d) = (hankel f d).det ∧
          ∀ i < d, residual f c i = 0 := by
      let A := hankel f d
      let b (i : Fin d) := f (i.val + d)
      let v := A.adjugate *ᵥ b
      let c : Fin (d + 1) → K := Fin.lastCases A.det (fun i => -v i)
      refine ⟨c, by simp [c, A], ?_⟩
      intro i hi
      have h := congrFun (show A *ᵥ v = A.det • b by
        rw [show v = A.adjugate *ᵥ b from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]) (⟨i, hi⟩ : Fin d)
      change (∑ j : Fin d, f (i + j.val) * v j) = A.det * f (i + d) at h
      simp only [residual, Fin.sum_univ_castSucc, c, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_last, Fin.val_castSucc, neg_mul, Finset.sum_neg_distrib]
      rw [← h]
      simp [mul_comm]

    /- If the first failed window starts at d + r−1, order d + r is a
    nonsingular leading Hankel minor. Reverse the transformed final columns
    to expose a triangular block with the discrepancy on its diagonal. -/
    have recover (f : ℕ → K) (d r : ℕ) (c : Fin (d + 1) → K)
        (initial : (hankel f d).det ≠ 0)
        (good : ∀ t < d + r - 1, residual f c t = 0)
        (failure : residual f c (d + r - 1) ≠ 0) : (hankel f (d + r)).det ≠ 0 := by
      classical
      let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
      let A := (hankel f (d + r)).submatrix e e
      let shift (j : Fin r) (k : Fin (d + 1)) : Fin (d + r) := ⟨j.rev.val + k.val, by
        have := j.rev.isLt; have := k.isLt; omega⟩
      let col : Fin d ⊕ Fin r → (Fin d ⊕ Fin r → K) :=
        Sum.elim (fun j => Pi.single (.inl j) 1)
          (fun j => ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : K))
      let T : Matrix (Fin d ⊕ Fin r) (Fin d ⊕ Fin r) K := Matrix.of fun i j => col j i
      have left (i) (j : Fin d) : (A * T) i (.inl j) = A i (.inl j) := by
        change (A *ᵥ Pi.single (.inl j) 1) i = _
        rw [Matrix.mulVec_single_one]; rfl
      have right (i) (j : Fin r) : (A * T) i (.inr j) = residual f c ((e i).val + j.rev.val) := by
        change (A *ᵥ ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : K)) i = _
        rw [Matrix.mulVec_sum]
        rw [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.mulVec_smul A (c k), Matrix.mulVec_single_one]
        change c k * f ((e i).val + (e (e.symm (shift j k))).val) = _
        simp [shift, Nat.add_assoc]
      let D : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => residual f c (d + i.val + j.rev.val)
      let C : Matrix (Fin r) (Fin d) K := Matrix.of fun i j => f (d + i.val + j.val)
      have eq : A * T = Matrix.fromBlocks (hankel f d) 0 C D := by
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl j => simpa [A, e, hankel] using left (.inl i) j
          | inr j =>
            rw [right]
            apply good
            change i.val + j.rev.val < d + r - 1
            have := i.isLt; have := j.rev.isLt; omega
        | inr i =>
          cases j with
          | inl j => simpa [A, C, e, hankel] using left (.inr i) j
          | inr j => exact right (.inr i) j
      have triangular : D.IsLowerTriangular := by
        intro i j h
        apply good
        change d + i.val + (r - (j.val + 1)) < d + r - 1
        change i.val < j.val at h
        have := j.isLt; omega
      have nonzero : D.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular D triangular]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        change residual f c (d + i.val + (r - (i.val + 1))) ≠ 0
        rwa [show d + i.val + (r - (i.val + 1)) = d + r - 1 by have := i.isLt; omega]
      intro zero
      have zz : (A * T).det = 0 := by
        rw [Matrix.det_mul, show A.det = _ from Matrix.det_submatrix_equiv_self e _, zero, zero_mul]
      rw [eq, Matrix.det_fromBlocks_zero₁₂] at zz
      exact (mul_ne_zero initial nonzero) zz
    let f (i : ℕ) : K := indicator s i
    have later (d : ℕ) (hd : (hankel f d).det ≠ 0) : ∃ n > d, (hankel f n).det ≠ 0 := by
      obtain ⟨c, last, first⟩ := fit f d
      have bad : ∃ i : ℕ, residual f c i ≠ 0 :=
        residual_fails s d c (last.symm ▸ hd)

      let i := Nat.find bad
      have fail : residual f c i ≠ 0 := Nat.find_spec bad
      have before (j : ℕ) (lt : j < i) : residual f c j = 0 :=
        not_not.mp (Nat.find_min bad lt)
      have le : d ≤ i := by
        by_contra! h
        exact fail (first i h)
      let r := i + 1 - d
      have total : d + r = i + 1 := by dsimp [r]; omega
      refine ⟨d + r, by omega, recover f d r c hd ?_ ?_⟩
      · simpa only [total, Nat.add_sub_cancel] using before
      · simpa only [total, Nat.add_sub_cancel] using fail
    intro bound
    induction bound with
    | zero => exact ⟨0, by omega, by simp⟩
    | succ b ih =>
      obtain ⟨n, ge, hn⟩ := ih
      obtain ⟨m, lt, hm⟩ := later n hn
      exact ⟨m, by omega, hm⟩

  exact arbitrarily_large_minor s bound

/-- Each parity takes values coprime to p at arbitrarily large sizes. -/
theorem unbounded_each_parity (p : ℕ) (hp : p.Prime) (bound : ℕ) :
    (∃ k ≥ bound, ¬ (p : ℤ) ∣ OeisA228591.a (2*k)) ∧
    (∃ k ≥ bound, ¬ (p : ℤ) ∣ OeisA228591.a (2*k+1)) := by
  let indicator (s j : ℕ) : ℕ := if Nat.Prime (2*(j+s)+1) then 0 else 1
  let hankel (s k : ℕ) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => (indicator s (i.val+j.val) : ℤ)
  let _ : Fact p.Prime := ⟨hp⟩
  have lift_minor (s k : ℕ) (v : ℤ) (hv : |v| = (hankel s k).det ^ 2)
      (hn : (Matrix.of fun i j : Fin k => (indicator s (i.val+j.val) : ZMod p)).det ≠ 0) :
      ¬ (p : ℤ) ∣ v := by
    intro hd
    have div := (dvd_abs _ _).mpr hd
    rw [hv] at div
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
    rw [Int.cast_pow, Int.cast_det] at zero
    apply pow_ne_zero 2 hn
    convert zero using 3
    ext i j
    simp [hankel]
  constructor
  · obtain ⟨k, ge, h⟩ := unbounded_moments (ZMod p) 1 bound
    exact ⟨k, ge, lift_minor 1 k _ (parity_minors k).1 h⟩
  · obtain ⟨k, ge, h⟩ := unbounded_moments (ZMod p) 2 bound
    exact ⟨k, ge, lift_minor 2 k _ (parity_minors k).2 h⟩

/-- A singular matrix supplies a nonzero kernel vector. H1 forces its
total weight to be nonzero. H2 then lets the same weights annihilate
one further row, so padding them with a zero gives a larger kernel vector. -/
lemma window_persistence (balanced : H1) (extend : H2) (s k : ℕ)
    (hs : s ∈ ({1, 2} : Finset ℕ)) (hk : 8 ≤ k) :
    let A (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      ((if Nat.Prime (2*(i.val+j.val+s)+1) then 0 else 1 : ℕ) : ℤ)
    (A k).det = 0 → (A (k+1)).det = 0 := by
  classical
  let bit (i j : ℕ) : ℤ := ((if Nat.Prime (2*(i+j+s)+1) then 0 else 1 : ℕ) : ℤ)
  let A (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => bit i.val j.val
  change (A k).det = 0 → (A (k+1)).det = 0
  intro zero
  obtain ⟨b, nz, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  let P (i : ℕ) := ∑ j, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0
  let C (i : ℕ) := ∑ j, bit i j.val * b j
  have total (i : ℕ) : P i + C i = ∑ j, b j := by
    dsimp only [P, C]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : Nat.Prime (2*(i+j.val+s)+1) <;> simp [bit, h]
  have before (i : ℕ) (hi : i < k) : C i = 0 := congrFun ker (⟨i,hi⟩ : Fin k)
  have p_before (i : ℕ) (hi : i < k) : P i = ∑ j, b j := by
    simpa only [before i hi, add_zero] using total i
  have unbalanced : (∑ j, b j) ≠ 0 := by
    intro z
    exact nz (balanced s k hs hk b z (fun i hi => (p_before i hi).trans z))
  have next : P k = ∑ j, b j := extend s k hs hk b unbalanced p_before
  have all_rows (i : ℕ) (hi : i ≤ k) : C i = 0 := by
    rcases lt_or_eq_of_le hi with lt | eq
    · exact before i lt
    · rw [eq]
      linarith [total k]
  let v : Fin (k+1) → ℤ := Fin.lastCases 0 b
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · intro h
    exact nz (funext fun j => by simpa [v] using congrFun h j.castSucc)
  · funext i
    change (∑ j, bit i.val j.val * v j) = 0
    rw [Fin.sum_univ_castSucc]
    simpa [v, C] using all_rows i.val (by omega)

theorem main : H1 → H2 → type_of% @OeisA228591.conjecture := by
  intro h1 h2 n hn
  let A (s k : ℕ) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    ((if Nat.Prime (2*(i.val+j.val+s)+1) then 0 else 1 : ℕ) : ℤ)
  have lift_nonzero {x v : ℤ} (he : |x| = v^2) (hx : ¬(2:ℤ) ∣ x) : v ≠ 0 := by
    rintro rfl
    simp at he
    simp [he] at hx
  have all_nonzero (s : ℕ) (hs : s ∈ ({1,2} : Finset ℕ)) (k : ℕ) (hk : 8 ≤ k) :
      (A s k).det ≠ 0 := by
    intro zero
    have tail (t : ℕ) : (A s (k+t)).det = 0 := by
      induction t with
      | zero => simpa using zero
      | succ t ih => exact window_persistence h1 h2 s (k+t) hs (by omega) ih
    obtain ⟨ev, od⟩ := unbounded_each_parity 2 (by decide) k
    have return_nonzero : ∃ m ≥ k, (A s m).det ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · obtain ⟨m, ge, hx⟩ := ev
        exact ⟨m, ge, lift_nonzero (parity_minors m).1 hx⟩
      · obtain ⟨m, ge, hx⟩ := od
        exact ⟨m, ge, lift_nonzero (parity_minors m).2 hx⟩
    obtain ⟨m, ge, nonzero⟩ := return_nonzero
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ge
    exact nonzero (tail t)
  let k := n/2
  have hk : 8 ≤ k := by dsimp [k]; omega
  have from_square {x v : ℤ} (he : |x| = v^2) (hv : v ≠ 0) : x ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 hv) (by simpa only [abs_zero] using he.symm)
  rcases (show n = 2*k ∨ n = 2*k+1 by dsimp [k]; omega) with he | ho
  · rw [he]
    exact from_square (parity_minors k).1 (all_nonzero 1 (by decide) k hk)
  · rw [ho]
    exact from_square (parity_minors k).2 (all_nonzero 2 (by decide) k hk)

end OMA.R_OeisA228591_conjecture_R1
