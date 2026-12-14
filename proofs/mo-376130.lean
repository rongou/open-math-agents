import OMAStatements.S_mo_376130
import Mathlib

namespace OMA.W2650

open OMA.S_mo_376130

instance instRing (R : AssocRing) : Ring R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.one_mul R.mul_one
    R.left_distrib R.right_distrib

variable {R : AssocRing}

lemma add_eq (x y : R.Carrier) : R.add x y = x + y := rfl
lemma mul_eq (x y : R.Carrier) : R.mul x y = x * y := rfl
lemma neg_eq (x : R.Carrier) : R.neg x = -x := rfl
lemma zero_eq : R.zero = (0 : R.Carrier) := rfl
lemma one_eq : R.one = (1 : R.Carrier) := rfl
lemma rSub_eq (x y : R.Carrier) : rSub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

lemma finSum_eq : ∀ (n : Nat) (f : Fin n → R.Carrier), finSum n f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]; rfl

abbrev MM (m n : Nat) (R : AssocRing) := Matrix (Fin m) (Fin n) R.Carrier

def toM {m n : Nat} (A : Mat R m n) : MM m n R := Matrix.of A

lemma eq_iff_toM {m n : Nat} (A B : Mat R m n) : A = B ↔ toM A = toM B :=
  Matrix.of.injective.eq_iff.symm

lemma toM_apply {m n : Nat} (A : Mat R m n) (i : Fin m) (j : Fin n) : toM A i j = A i j := rfl

lemma matMul_eq {m k n : Nat} (A : Mat R m k) (B : Mat R k n) :
    toM (matMul A B) = toM A * toM B := by
  funext i j
  simp only [toM, Matrix.of_apply, matMul, finSum_eq, mul_eq, Matrix.mul_apply]

lemma matAdd_eq {m n : Nat} (A B : Mat R m n) : toM (matAdd A B) = toM A + toM B := rfl
lemma matNeg_eq {m n : Nat} (A : Mat R m n) : toM (matNeg A) = - toM A := rfl
lemma matSub_eq {m n : Nat} (A B : Mat R m n) : toM (matSub A B) = toM A - toM B := by
  funext i j
  simp only [toM, Matrix.of_apply, matSub, rSub_eq, Matrix.sub_apply]
lemma matZero_eq (m n : Nat) : toM (matZero R m n) = 0 := rfl
lemma matId_eq (n : Nat) : toM (matId R n) = 1 := by
  funext i j
  simp only [toM, Matrix.of_apply, matId, Matrix.one_apply, Fin.ext_iff]; rfl

lemma partA (R : AssocRing) :
      (∀ (Ea Eb : TwoTermComplex R) (f g p : ChainMap Ea Eb) (h1 h2 : Mat R Eb.r2 Ea.r1),
        IsChainHomotopy f f (matZero R Eb.r2 Ea.r1) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g f (matNeg h1)) ∧
        (IsChainHomotopy f g h1 → IsChainHomotopy g p h2 →
          IsChainHomotopy f p (matAdd h1 h2))) ∧
      (∀ (Ea Eb Ec : TwoTermComplex R)
         (f g p : ChainMap Ea Eb) (f' g' p' : ChainMap Eb Ec)
         (h1 h2 : Mat R Eb.r2 Ea.r1) (k1 k2 : Mat R Ec.r2 Eb.r1),
        IsChainHomotopy f g h1 → IsChainHomotopy f' g' k1 →
        hComp f' g k1 h1 = matAdd (matMul g'.f2 h1) (matMul k1 f.f1) ∧
        IsChainHomotopy (chainMapComp f' f) (chainMapComp g' g) (hComp f' g k1 h1) ∧
        (IsChainHomotopy g p h2 → IsChainHomotopy g' p' k2 →
          hComp f' p (matAdd k1 k2) (matAdd h1 h2) =
            matAdd (hComp f' g k1 h1) (hComp g' p k2 h2))) := by
  constructor
  · intro Ea Eb f g p h1 h2
    simp only [IsChainHomotopy, eq_iff_toM, matMul_eq, matAdd_eq, matNeg_eq, matSub_eq, matZero_eq]
    refine ⟨by simp, ?_, ?_⟩
    · rintro ⟨a, b⟩
      constructor
      · rw [Matrix.neg_mul, ← a]; abel
      · rw [Matrix.mul_neg, ← b]; abel
    · rintro ⟨a, b⟩ ⟨c, d⟩
      constructor
      · rw [Matrix.add_mul, ← a, ← c]; abel
      · rw [Matrix.mul_add, ← b, ← d]; abel
  · intro Ea Eb Ec f g p f' g' p' h1 h2 k1 k2
    have cf := f.comm; have cg := g.comm; have cp := p.comm
    have cf' := f'.comm; have cg' := g'.comm; have cp' := p'.comm
    simp only [IsChainHomotopy, hComp, chainMapComp, eq_iff_toM, matMul_eq, matAdd_eq, matNeg_eq,
      matSub_eq, matZero_eq] at *
    rintro ⟨a, b⟩ ⟨c, d⟩
    rw [sub_eq_iff_eq_add] at a b c d
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [b, c]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    · rw [sub_eq_iff_eq_add, c, a]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [b]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← cf]
      abel
    · rw [sub_eq_iff_eq_add, d, b]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (toM f'.f1) (toM Eb.d), cf', Matrix.mul_assoc]
      abel
    · rintro ⟨a2, b2⟩ ⟨c2, d2⟩
      rw [sub_eq_iff_eq_add] at a2 b2 c2 d2
      rw [b2, c]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel


lemma dsum_right (r1 r2 ρ : Nat) (hρ : ρ ≤ r1) {m : Nat} (h : MM m r1 R) (i : Fin m) (j : Fin r2) :
    ∑ t : Fin r1, h i t * (if t.val = j.val ∧ t.val < ρ then (1 : R.Carrier) else 0) =
      if hj : j.val < ρ then h i ⟨j.val, lt_of_lt_of_le hj hρ⟩ else 0 := by
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val, lt_of_lt_of_le hj hρ⟩]
    · simp [hj]
    · intro t _ ht
      have : t.val ≠ j.val := fun e => ht (Fin.ext e)
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro t _
    have : ¬ (t.val = j.val ∧ t.val < ρ) := fun ⟨e, l⟩ => hj (e ▸ l)
    simp [this]

lemma dsum_left (r1 r2 ρ : Nat) (hρ : ρ ≤ r2) {n : Nat} (h : MM r2 n R) (i : Fin r1) (j : Fin n) :
    ∑ t : Fin r2, (if i.val = t.val ∧ i.val < ρ then (1 : R.Carrier) else 0) * h t j =
      if hi : i.val < ρ then h ⟨i.val, lt_of_lt_of_le hi hρ⟩ j else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le hi hρ⟩]
    · simp [hi]
    · intro t _ ht
      have : i.val ≠ t.val := fun e => ht (Fin.ext e.symm)
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro t _
    have : ¬ (i.val = t.val ∧ i.val < ρ) := fun ⟨_, l⟩ => hi l
    simp [this]

/-- entry formulas for the standard rank complex -/
lemma hd_apply (r1 r2 ρ : Nat) (hρ : ρ ≤ r1) {m : Nat} (h : Mat R m r1) (i : Fin m) (j : Fin r2) :
    matMul h (stdRankDiff R r1 r2 ρ).d i j =
      if hj : j.val < ρ then h i ⟨j.val, lt_of_lt_of_le hj hρ⟩ else R.zero := by
  have := dsum_right (R := R) r1 r2 ρ hρ (toM h) i j
  simpa only [matMul, finSum_eq, stdRankDiff, mul_eq, one_eq, zero_eq, toM_apply] using this

lemma dh_apply (r1 r2 ρ : Nat) (hρ : ρ ≤ r2) {n : Nat} (h : Mat R r2 n) (i : Fin r1) (j : Fin n) :
    matMul (stdRankDiff R r1 r2 ρ).d h i j =
      if hi : i.val < ρ then h ⟨i.val, lt_of_lt_of_le hi hρ⟩ j else R.zero := by
  have := dsum_left (R := R) r1 r2 ρ hρ (toM h) i j
  simpa only [matMul, finSum_eq, stdRankDiff, mul_eq, one_eq, zero_eq, toM_apply] using this


lemma d0_apply (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) (A2 : Mat R r2 r2) (A1 : Mat R r1 r1)
    (i : Fin r1) (j : Fin r2) :
    endDiff0 (stdRankDiff R r1 r2 ρ) (A2, A1) i j =
      (if hj : j.val < ρ then A1 i ⟨j.val, lt_of_lt_of_le hj h1⟩ else 0) -
      (if hi : i.val < ρ then A2 ⟨i.val, lt_of_lt_of_le hi h2⟩ j else 0) := by
  have a := hd_apply r1 r2 ρ h1 A1 i j
  have b := dh_apply r1 r2 ρ h2 A2 i j
  refine Eq.trans (rSub_eq _ _) ?_
  exact congrArg₂ (fun x y => x - y) a b

lemma neg1_eq_iff (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) (h : Mat R r2 r1)
    (A2 : Mat R r2 r2) (A1 : Mat R r1 r1) :
    endDiffNeg1 (stdRankDiff R r1 r2 ρ) h = (A2, A1) ↔
      (∀ (i j : Fin r2), (if hj : j.val < ρ then h i ⟨j.val, lt_of_lt_of_le hj h1⟩ else 0) = A2 i j) ∧
      (∀ (i j : Fin r1), (if hi : i.val < ρ then h ⟨i.val, lt_of_lt_of_le hi h2⟩ j else 0) = A1 i j) := by
  constructor
  · intro hh
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · exact (hd_apply r1 r2 ρ h1 h i j).symm.trans (congrFun (congrFun (congrArg Prod.fst hh) i) j)
    · exact (dh_apply r1 r2 ρ h2 h i j).symm.trans (congrFun (congrFun (congrArg Prod.snd hh) i) j)
  · rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · funext i j
      exact (hd_apply r1 r2 ρ h1 h i j).trans (a i j)
    · funext i j
      exact (dh_apply r1 r2 ρ h2 h i j).trans (b i j)

lemma partB1 (R : AssocRing) :
      (∀ (E : TwoTermComplex R) (h : Mat R E.r2 E.r1),
        endDiff0 E (endDiffNeg1 E h) = matZero R E.r1 E.r2 ∧
        (endDiffNeg1 E h = (matZero R E.r2 E.r2, matZero R E.r1 E.r1) ↔
          IsChainHomotopy (chainMapId E) (chainMapId E) h)) ∧
      (∀ (E : TwoTermComplex R) (A2 : Mat R E.r2 E.r2) (A1 : Mat R E.r1 E.r1),
        endDiff0 E (A2, A1) = matZero R E.r1 E.r2 ↔ matMul A1 E.d = matMul E.d A2) := by
  refine ⟨fun E h => ⟨?_, ?_⟩, fun E A2 A1 => ?_⟩
  · simp only [endDiff0, endDiffNeg1, eq_iff_toM, matMul_eq, matSub_eq, matZero_eq]
    rw [Matrix.mul_assoc, sub_self]
  · simp only [endDiffNeg1, IsChainHomotopy, chainMapId, Prod.mk.injEq, eq_iff_toM, matMul_eq,
      matSub_eq, matZero_eq, sub_self]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a.symm, b.symm⟩
    · rintro ⟨a, b⟩; exact ⟨a.symm, b.symm⟩
  · simp only [endDiff0, eq_iff_toM, matMul_eq, matSub_eq, matZero_eq]
    exact sub_eq_zero

lemma partB2 (R : AssocRing) (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) :
        (∀ h : Mat R r2 r1,
          endDiffNeg1 (stdRankDiff R r1 r2 ρ) h = (matZero R r2 r2, matZero R r1 r1) ↔
            ∀ (i : Fin r2) (j : Fin r1), (i.val < ρ ∨ j.val < ρ) → h i j = R.zero) := by
  intro h
  rw [neg1_eq_iff r1 r2 ρ h1 h2]
  constructor
  · rintro ⟨a, b⟩ i j hij
    rcases hij with hi | hj
    · have := b ⟨i.val, lt_of_lt_of_le hi h1⟩ j
      simp only [hi, ↓reduceDIte] at this
      exact this
    · have := a i ⟨j.val, lt_of_lt_of_le hj h2⟩
      simp only [hj, ↓reduceDIte] at this
      exact this
  · intro H
    constructor
    · intro i j
      split_ifs with hj
      · exact H _ _ (Or.inr hj)
      · rfl
    · intro i j
      split_ifs with hi
      · exact H _ _ (Or.inl hi)
      · rfl

lemma partB3 (R : AssocRing) (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) :
        (∀ (A2 : Mat R r2 r2) (A1 : Mat R r1 r1),
          (∃ h : Mat R r2 r1, endDiffNeg1 (stdRankDiff R r1 r2 ρ) h = (A2, A1)) ↔
            endDiff0 (stdRankDiff R r1 r2 ρ) (A2, A1) = matZero R r1 r2 ∧
            (∀ (i j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → A2 i j = R.zero) ∧
            (∀ (i j : Fin r1), ρ ≤ i.val → ρ ≤ j.val → A1 i j = R.zero)) := by
  intro A2 A1
  constructor
  · rintro ⟨h, hh⟩
    have e0 := ((partB1 R).1 (stdRankDiff R r1 r2 ρ) h).1
    rw [hh] at e0
    rw [neg1_eq_iff r1 r2 ρ h1 h2] at hh
    obtain ⟨a, b⟩ := hh
    refine ⟨e0, ?_, ?_⟩
    · intro i j _ hj
      rw [← a, dif_neg (by omega)]; rfl
    · intro i j hi _
      rw [← b, dif_neg (by omega)]; rfl
  · rintro ⟨e0, b2, b1⟩
    have key : ∀ (i : Fin r1) (j : Fin r2),
        (if hj : j.val < ρ then A1 i ⟨j.val, lt_of_lt_of_le hj h1⟩ else 0) =
        (if hi : i.val < ρ then A2 ⟨i.val, lt_of_lt_of_le hi h2⟩ j else 0) := by
      intro i j
      have := congrFun (congrFun e0 i) j
      rw [d0_apply r1 r2 ρ h1 h2] at this
      exact sub_eq_zero.mp this
    refine ⟨fun i j => if hj : j.val < ρ then A2 i ⟨j.val, lt_of_lt_of_le hj h2⟩
      else if hi : i.val < ρ then A1 ⟨i.val, lt_of_lt_of_le hi h1⟩ j else 0, ?_⟩
    rw [neg1_eq_iff r1 r2 ρ h1 h2]
    constructor
    · intro i j
      by_cases hj : j.val < ρ
      · simp [hj]
      · rw [dif_neg hj]
        by_cases hi : i.val < ρ
        · have := key ⟨i.val, lt_of_lt_of_le hi h1⟩ j
          simp only [hj, hi, dite_false, dite_true, Fin.eta] at this
          exact this
        · exact (b2 i j (by omega) (by omega)).symm
    · intro i j
      by_cases hi : i.val < ρ
      · rw [dif_pos hi]
        by_cases hj : j.val < ρ
        · have := key i ⟨j.val, lt_of_lt_of_le hj h2⟩
          simp only [hj, hi, dite_true, Fin.eta] at this
          simp only [hj, dite_true]
          exact this.symm
        · simp [hj, hi]
      · rw [dif_neg hi]
        by_cases hj : j.val < ρ
        · have := key i ⟨j.val, lt_of_lt_of_le hj h2⟩
          simp only [hj, hi, dite_true, dite_false, Fin.eta] at this
          exact this.symm
        · exact (b1 i j (by omega) (by omega)).symm

lemma partB4 (R : AssocRing) (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) :
        (∀ M : Mat R r1 r2,
          (∃ A : Mat R r2 r2 × Mat R r1 r1, endDiff0 (stdRankDiff R r1 r2 ρ) A = M) ↔
            ∀ (i : Fin r1) (j : Fin r2), ρ ≤ i.val → ρ ≤ j.val → M i j = R.zero) := by
  intro M
  constructor
  · rintro ⟨⟨A2, A1⟩, rfl⟩ i j hi hj
    refine (d0_apply r1 r2 ρ h1 h2 A2 A1 i j).trans ?_
    rw [dif_neg (by omega), dif_neg (by omega), sub_self]
    rfl
  · intro H
    refine ⟨(fun i j => if hi : i.val < ρ ∧ ¬ j.val < ρ then
        - M ⟨i.val, lt_of_lt_of_le hi.1 h1⟩ j else 0,
      fun i j => if hj : j.val < ρ then M i ⟨j.val, lt_of_lt_of_le hj h2⟩ else 0), ?_⟩
    funext i j
    refine (d0_apply r1 r2 ρ h1 h2 _ _ i j).trans ?_
    by_cases hj : j.val < ρ
    · by_cases hi : i.val < ρ
      · simp [hi, hj]; rfl
      · simp [hi, hj]; rfl
    · by_cases hi : i.val < ρ
      · simp [hi, hj]; rfl
      · simp only [hi, hj, dite_false, sub_self]
        exact (H i j (by omega) (by omega)).symm


lemma partC (r1 r2 ρ : Nat) (h1 : ρ ≤ r1) (h2 : ρ ≤ r2) :
      let hNeg1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h0 : Int := ((r1 - ρ : Nat) : Int) * ((r1 - ρ : Nat) : Int) +
                      ((r2 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      let h1 : Int := ((r1 - ρ : Nat) : Int) * ((r2 - ρ : Nat) : Int)
      h1 - h0 + hNeg1 = -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) ∧
      (r1 ≠ r2 → h1 - h0 + hNeg1 < 0 ∧ h1 + h0 + hNeg1 ≥ 0 ∧ h1 - h0 + hNeg1 ≠ h1 + h0 + hNeg1) := by
  intro hNeg1 h0 hh1
  have ea : ((r1 - ρ : Nat) : Int) = (r1 : Int) - ρ := by omega
  have eb : ((r2 - ρ : Nat) : Int) = (r2 : Int) - ρ := by omega
  have key : hh1 - h0 + hNeg1 = -(((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int))) := by
    simp only [hNeg1, h0, hh1, ea, eb]; ring
  refine ⟨key, fun hne => ?_⟩
  have hne' : (r1 : Int) - r2 ≠ 0 := by omega
  have hpos : 0 < ((r1 : Int) - (r2 : Int)) * ((r1 : Int) - (r2 : Int)) := mul_self_pos.mpr hne' 
  have hnn : hh1 + h0 + hNeg1 ≥ 0 := by
    simp only [hNeg1, h0, hh1]; positivity
  refine ⟨by rw [key]; linarith, hnn, fun e => ?_⟩
  rw [key] at e; linarith

lemma finNatSum_eq : ∀ (n : Nat) (f : Fin n → Nat), finNatSum n f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [finNatSum, finNatSum_eq n, Fin.sum_univ_castSucc]

lemma partD2 (R : AssocRing) (k : Nat) (a b : Fin k → R.Carrier) :
        matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) ∧
        ((∀ i : Fin k, R.mul (a i) (b i) = R.one ∧ R.mul (b i) (a i) = R.one) ↔
          matMul (diagMat a) (diagMat b) = matId R k ∧
          matMul (diagMat b) (diagMat a) = matId R k) := by
  have dm : ∀ (a b : Fin k → R.Carrier),
      matMul (diagMat a) (diagMat b) = diagMat (fun i => R.mul (a i) (b i)) := by
    intro a b
    funext i j
    simp only [matMul, diagMat, finSum_eq, mul_eq, zero_eq, ← Fin.ext_iff]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · simp only [hij, if_false]
      apply Finset.sum_eq_zero
      intro t _
      by_cases hit : i = t
      · subst hit; simp [hij]
      · simp [hit]
  have did : ∀ (c : Fin k → R.Carrier), diagMat c = matId R k ↔ ∀ i, c i = R.one := by
    intro c
    constructor
    · intro hc i
      have := congrFun (congrFun hc i) i
      simpa [diagMat, matId] using this
    · intro hc
      funext i j
      simp only [diagMat, matId, hc]
  refine ⟨dm a b, ?_⟩
  rw [dm a b, dm b a, did, did]
  exact forall_and


lemma perm_aux {k : Nat} (M N : NatMat k k)
    (hMN : ∀ i j : Fin k, ∑ t, M i t * N t j = if i = j then 1 else 0)
    (hNM : ∀ i j : Fin k, ∑ t, N i t * M t j = if i = j then 1 else 0) :
    ∃ σ : Fin k → Fin k, (∀ i, M i (σ i) = 1) ∧ (∀ i, N (σ i) i = 1) ∧
      ∀ i j, M i j ≠ 0 → j = σ i := by
  have stepA : ∀ i : Fin k, ∃ t, M i t = 1 ∧ N t i = 1 := by
    intro i
    have hs := hMN i i
    rw [if_pos rfl] at hs
    have hex : ∃ t, M i t * N t i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      rw [Finset.sum_eq_zero (fun t _ => hcon t)] at hs
      exact absurd hs (by norm_num)
    obtain ⟨t, ht⟩ := hex
    have hle : M i t * N t i ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (f := fun t => M i t * N t i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t)
    have h1 : M i t * N t i = 1 := by omega
    exact ⟨t, Nat.dvd_one.mp (Dvd.intro _ h1), Nat.dvd_one.mp (Dvd.intro_left _ h1)⟩
  choose σ hσM hσN using stepA
  have offMN : ∀ i j t : Fin k, i ≠ j → M i t * N t j = 0 := by
    intro i j t hij
    have hs := hMN i j
    rw [if_neg hij] at hs
    exact (Finset.sum_eq_zero_iff.mp hs) t (Finset.mem_univ t)
  have offNM : ∀ i j t : Fin k, i ≠ j → N i t * M t j = 0 := by
    intro i j t hij
    have hs := hNM i j
    rw [if_neg hij] at hs
    exact (Finset.sum_eq_zero_iff.mp hs) t (Finset.mem_univ t)
  refine ⟨σ, hσM, hσN, ?_⟩
  intro i j hM
  by_contra hne
  have hNji : N j i = 0 := by
    have := offNM j (σ i) i hne
    rw [hσM i, mul_one] at this
    exact this
  have hs := hNM j j
  rw [if_pos rfl] at hs
  have hex : ∃ t, N j t * M t j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero (fun t _ => hcon t)] at hs
    exact absurd hs (by norm_num)
  obtain ⟨i', hi'⟩ := hex
  have hNji' : N j i' ≠ 0 := fun h0 => hi' (by rw [h0, zero_mul])
  have hii' : i = i' := by
    by_contra hd
    have := offMN i i' j hd
    rcases Nat.mul_eq_zero.mp this with h0 | h0
    · exact hM h0
    · exact hNji' h0
  rw [← hii'] at hNji'
  exact hNji' hNji

lemma partD1 (k : Nat) (M : NatMat k k) :
    (∃ N : NatMat k k, natMatMul M N = natMatId k ∧ natMatMul N M = natMatId k) ↔
      IsPermMat k M := by
  have conv : ∀ (A B : NatMat k k), natMatMul A B = natMatId k ↔
      ∀ i j : Fin k, ∑ t, A i t * B t j = if i = j then 1 else 0 := by
    intro A B
    simp only [funext_iff, natMatMul, natMatId, finNatSum_eq, Fin.ext_iff]
  constructor
  · rintro ⟨N, h1, h2⟩
    rw [conv] at h1 h2
    obtain ⟨σ, sM, sN, sU⟩ := perm_aux M N h1 h2
    obtain ⟨τ, tN, tM, tU⟩ := perm_aux N M h2 h1
    refine ⟨σ, τ, ?_, ?_, ?_⟩
    · intro i
      exact (tU (σ i) i (by rw [sN i]; norm_num)).symm
    · intro j
      exact (sU (τ j) j (by rw [tM j]; norm_num)).symm
    · funext i j
      simp only [permMat]
      by_cases hj : j = σ i
      · rw [if_pos hj, hj, sM i]
      · rw [if_neg hj]
        by_contra h0
        exact hj (sU i j h0)
  · rintro ⟨σ, τ, hτσ, hστ, rfl⟩
    refine ⟨permMat τ, ?_, ?_⟩
    · rw [conv]
      intro i j
      simp only [permMat]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp [hτσ]
        · have : ¬ j = τ (σ i) := by rw [hτσ]; exact fun e => hij e.symm
          simp [hij, this]
      · intro t _ ht; simp [ht]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [conv]
      intro i j
      simp only [permMat]
      rw [Finset.sum_eq_single (τ i)]
      · by_cases hij : i = j
        · subst hij; simp [hστ]
        · have : ¬ j = σ (τ i) := by rw [hστ]; exact fun e => hij e.symm
          simp [hij, this]
      · intro t _ ht; simp [ht]
      · intro hh; exact absurd (Finset.mem_univ _) hh

end OMA.W2650

theorem OMA.solution : type_of% @OMA.S_mo_376130.main := by
  refine ⟨fun R => OMA.W2650.partA R, fun R => ⟨(OMA.W2650.partB1 R).1, (OMA.W2650.partB1 R).2, ?_⟩,
    fun r1 r2 ρ h1 h2 => OMA.W2650.partC r1 r2 ρ h1 h2,
    fun k M => OMA.W2650.partD1 k M, fun R k a b => OMA.W2650.partD2 R k a b⟩
  intro r1 r2 ρ h1 h2
  exact ⟨OMA.W2650.partB2 R r1 r2 ρ h1 h2, OMA.W2650.partB3 R r1 r2 ρ h1 h2,
    OMA.W2650.partB4 R r1 r2 ρ h1 h2⟩
