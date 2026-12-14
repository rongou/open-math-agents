import OMAStatements.S_mo_308851
import Mathlib

-- Problem: mo-308851
-- Upstream: https://mathoverflow.net/questions/308851
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_308851
open OMA.S_mo_308851

abbrev fieldOf {K : Type} (F : FieldData K) : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : DecidableEq K := F.decEq
  letI : Inv K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm
    F.one_mul (fun x hx => by change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
                              have hx' : x ≠ F.zero := hx; rw [if_neg hx']; exact F.mul_inv_cancel hx')
    (by change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero; simp)
    F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

theorem zeroMul {K : Type} (F : FieldData K) (c : K) : F.mul F.zero c = F.zero := by
  let := fieldOf F
  exact zero_mul c

theorem mulZero {K : Type} (F : FieldData K) (c : K) : F.mul c F.zero = F.zero := by
  let := fieldOf F
  exact mul_zero c

theorem addZero {K : Type} (F : FieldData K) (c : K) : F.add c F.zero = c := by
  let := fieldOf F
  exact add_zero c

theorem polyExt {K : Type} {F : FieldData K} {p q : Poly F}
    (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; congr; exact funext h

theorem laurExt {K : Type} {F : FieldData K} {p q : Laurent F}
    (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; congr; exact funext h

theorem nodeExt {K : Type} {F : FieldData K} {p q : NodeRing F}
    (h0 : p.c0 = q.c0) (hx : ∀ i, p.cs.coeff i = q.cs.coeff i)
    (hy : ∀ i, p.ct.coeff i = q.ct.coeff i) : p = q := by
  cases p; cases q; congr
  exact polyExt hx
  exact polyExt hy

theorem sectionExt {K : Type} {F : FieldData K} {a b m : Int}
    {p q : GlobalSection F a b m} (h : p.fz = q.fz) : p = q := by
  have hx : p.fx = q.fx := by
    apply polyExt
    intro i
    have hp := congrArg (fun f : Laurent F => f.coeff (a + m - (i : Int))) p.glue_x
    have hq := congrArg (fun f : Laurent F => f.coeff (a + m - (i : Int))) q.glue_x
    rw [h] at hp
    change _ = (if a + m - (i : Int) - (a + m) ≤ 0 then
      p.fx.coeff (-(a + m - (i : Int) - (a + m))).toNat else F.zero) at hp
    change _ = (if a + m - (i : Int) - (a + m) ≤ 0 then
      q.fx.coeff (-(a + m - (i : Int) - (a + m))).toNat else F.zero) at hq
    have hh : a + m - (i : Int) - (a + m) = -(i : Int) := by omega
    rw [hh] at hp hq
    simp only [neg_nonpos, Int.natCast_nonneg, if_true, neg_neg, Int.toNat_natCast] at hp hq
    exact hp.symm.trans hq
  have hy : p.fy = q.fy := by
    apply polyExt
    intro i
    have hp := congrArg (fun f : Laurent F => f.coeff (b + m - (i : Int))) p.glue_y
    have hq := congrArg (fun f : Laurent F => f.coeff (b + m - (i : Int))) q.glue_y
    rw [h] at hp
    change _ = (if b + m - (i : Int) - (b + m) ≤ 0 then
      p.fy.coeff (-(b + m - (i : Int) - (b + m))).toNat else F.zero) at hp
    change _ = (if b + m - (i : Int) - (b + m) ≤ 0 then
      q.fy.coeff (-(b + m - (i : Int) - (b + m))).toNat else F.zero) at hq
    have hh : b + m - (i : Int) - (b + m) = -(i : Int) := by omega
    rw [hh] at hp hq
    simp only [neg_nonpos, Int.natCast_nonneg, if_true, neg_neg, Int.toNat_natCast] at hp hq
    exact hp.symm.trans hq
  cases p; cases q; congr


theorem resBoundX {K : Type} {F : FieldData K} {a b m : Int}
    (p : GlobalSection F a b m) (k : Int) (hk : a + m < k) :
    (nodeResX F p.fz).coeff k = F.zero := by
  rw [p.glue_x]
  change (if k - (a + m) ≤ 0 then _ else _) = _
  rw [if_neg (by omega)]

theorem resBoundY {K : Type} {F : FieldData K} {a b m : Int}
    (p : GlobalSection F a b m) (k : Int) (hk : b + m < k) :
    (nodeResY F p.fz).coeff k = F.zero := by
  rw [p.glue_y]
  change (if k - (b + m) ≤ 0 then _ else _) = _
  rw [if_neg (by omega)]

theorem sectionBounds {K : Type} {F : FieldData K} {a b m : Int}
    (p : GlobalSection F a b m) :
    (¬ (0 ≤ a + m ∧ 0 ≤ b + m) → p.fz.c0 = F.zero) ∧
    (∀ i : Nat, (a + m).toNat ≤ i → p.fz.cs.coeff i = F.zero) ∧
    (∀ i : Nat, (b + m).toNat ≤ i → p.fz.ct.coeff i = F.zero) := by
  constructor
  · intro h
    by_cases ha : 0 ≤ a + m
    · have hh := resBoundY p 0 (by omega)
      simpa [nodeResY] using hh
    · have hh := resBoundX p 0 (by omega)
      simpa [nodeResX] using hh
  constructor
  · intro i hi
    have hh := resBoundX p ((i : Int) + 1) (by omega)
    simpa [nodeResX, show ¬ ((i : Int) + 1 < 0) by omega,
      show (i : Int) + 1 ≠ 0 by omega] using hh
  · intro i hi
    have hh := resBoundY p ((i : Int) + 1) (by omega)
    simpa [nodeResY, show ¬ ((i : Int) + 1 < 0) by omega,
      show (i : Int) + 1 ≠ 0 by omega] using hh

def recoverPoly {K : Type} (F : FieldData K) (A : Int) (l : Laurent F)
    (h : ∀ k : Int, k < 0 → l.coeff k = F.zero) : Poly F :=
  ⟨fun i => l.coeff (A - (i : Int)), ⟨A.toNat + 1, fun i hi => h _ (by omega)⟩⟩

theorem recoverGlue {K : Type} (F : FieldData K) (A : Int) (l : Laurent F)
    (h : ∀ k : Int, k < 0 → l.coeff k = F.zero)
    (h' : ∀ k : Int, A < k → l.coeff k = F.zero) :
    l = laurentShift F A (polyToLaurentInv F (recoverPoly F A l h)) := by
  apply laurExt
  intro k
  change l.coeff k = if k - A ≤ 0 then l.coeff (A - ((-(k - A)).toNat : Int)) else F.zero
  split
  · rename_i hk
    congr 1
    omega
  · exact h' _ (by omega)

def sectionFromNode {K : Type} (F : FieldData K) (a b m : Int)
    (n : NodeRing F)
    (hc : ¬ (0 ≤ a + m ∧ 0 ≤ b + m) → n.c0 = F.zero)
    (hx : ∀ i : Nat, (a + m).toNat ≤ i → n.cs.coeff i = F.zero)
    (hy : ∀ i : Nat, (b + m).toNat ≤ i → n.ct.coeff i = F.zero) :
    GlobalSection F a b m := by
  have hxlow : ∀ k : Int, k < 0 → (nodeResX F n).coeff k = F.zero := by
    intro k hk
    simp [nodeResX, hk]
  have hylow : ∀ k : Int, k < 0 → (nodeResY F n).coeff k = F.zero := by
    intro k hk
    simp [nodeResY, hk]
  refine ⟨recoverPoly F (a + m) (nodeResX F n) hxlow,
    recoverPoly F (b + m) (nodeResY F n) hylow, n, ?_, ?_⟩
  · apply recoverGlue
    intro k hk
    by_cases hneg : k < 0
    · exact hxlow k hneg
    by_cases hz : k = 0
    · subst k
      simpa [nodeResX] using hc (by omega)
    · simp only [nodeResX, if_neg hneg, if_neg hz]
      exact hx _ (by omega)
  · apply recoverGlue
    intro k hk
    by_cases hneg : k < 0
    · exact hylow k hneg
    by_cases hz : k = 0
    · subst k
      simpa [nodeResY] using hc (by omega)
    · simp only [nodeResY, if_neg hneg, if_neg hz]
      exact hy _ (by omega)

def coords (A B : Int) :=
  Fin A.toNat ⊕ (Fin B.toNat ⊕ Fin (if 0 ≤ A ∧ 0 ≤ B then 1 else 0))

noncomputable def coordEquiv (a b m : Int) : coords (a+m) (b+m) ≃ Fin (nodalHilb a b m) := by
  unfold coords
  apply Fintype.equivFinOfCardEq
  simp only [Fintype.card_sum, Fintype.card_fin]
  unfold nodalHilb
  by_cases ha : 0 ≤ a+m <;> by_cases hb : 0 ≤ b+m <;> simp [ha, hb] <;> omega

def readCoords {K : Type} {F : FieldData K} {a b m : Int}
    (s : GlobalSection F a b m) : coords (a+m) (b+m) → K
  | Sum.inl i => s.fz.cs.coeff i
  | Sum.inr (Sum.inl i) => s.fz.ct.coeff i
  | Sum.inr (Sum.inr _) => s.fz.c0

def writeCoords {K : Type} (F : FieldData K) (a b m : Int)
    (v : coords (a+m) (b+m) → K) : GlobalSection F a b m :=
  sectionFromNode F a b m
    ⟨if h : 0 ≤ a + m ∧ 0 ≤ b + m then
        v (Sum.inr (Sum.inr ⟨0, by simp [h]⟩)) else F.zero,
      ⟨fun i => if h : i < (a+m).toNat then v (Sum.inl ⟨i,h⟩) else F.zero,
        ⟨(a+m).toNat, fun i hi => dif_neg (by omega)⟩⟩,
      ⟨fun i => if h : i < (b+m).toNat then v (Sum.inr (Sum.inl ⟨i,h⟩)) else F.zero,
        ⟨(b+m).toNat, fun i hi => dif_neg (by omega)⟩⟩⟩
    (fun h => dif_neg h)
    (fun i hi => dif_neg (by omega))
    (fun i hi => dif_neg (by omega))

theorem read_write {K : Type} (F : FieldData K) (a b m : Int)
    (v : coords (a+m) (b+m) → K) : readCoords (writeCoords F a b m v) = v := by
  funext i
  rcases i with i | (i | i)
  · simp only [readCoords, writeCoords, sectionFromNode, dif_pos i.isLt]
  · simp only [readCoords, writeCoords, sectionFromNode, dif_pos i.isLt]
  · by_cases h : 0 ≤ a+m ∧ 0 ≤ b+m
    · simp only [readCoords, writeCoords, sectionFromNode, dif_pos h]
      congr 3
      apply Fin.ext
      have hi := i.isLt
      have hh : (i : Nat) < 1 := by simpa only [if_pos h] using hi
      change 0 = (i : Nat)
      omega
    · have hi := i.isLt
      have hh : (i : Nat) < 0 := by simpa only [if_neg h] using hi
      omega

theorem write_read {K : Type} {F : FieldData K} {a b m : Int}
    (s : GlobalSection F a b m) : writeCoords F a b m (readCoords s) = s := by
  apply sectionExt
  apply nodeExt
  · by_cases h : 0 ≤ a+m ∧ 0 ≤ b+m
    · simp only [writeCoords, sectionFromNode, dif_pos h, readCoords]
    · simp only [writeCoords, sectionFromNode, dif_neg h, (sectionBounds s).1 h]
  · intro i
    by_cases h : i < (a+m).toNat
    · simp only [writeCoords, sectionFromNode, dif_pos h, readCoords]
    · simp only [writeCoords, sectionFromNode, dif_neg h, (sectionBounds s).2.1 i (by omega)]
  · intro i
    by_cases h : i < (b+m).toNat
    · simp only [writeCoords, sectionFromNode, dif_pos h, readCoords]
    · simp only [writeCoords, sectionFromNode, dif_neg h, (sectionBounds s).2.2 i (by omega)]

noncomputable def sectionLinear {K : Type} (F : FieldData K) (a b m : Int) :
    KLinearEquiv F (gsAdd F (a := a) (b := b) (m := m))
      (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := nodalHilb a b m)) (vecSmul F (d := nodalHilb a b m)) := by
  let e : GlobalSection F a b m ≃ (coords (a+m) (b+m) → K) :=
    ⟨readCoords, writeCoords F a b m, write_read, read_write F a b m⟩
  refine ⟨e.trans (Equiv.arrowCongr (coordEquiv a b m) (Equiv.refl K)), ?_, ?_⟩
  · intro x y
    funext i
    change readCoords (gsAdd F x y) ((coordEquiv a b m).symm i) =
      F.add (readCoords x ((coordEquiv a b m).symm i)) (readCoords y ((coordEquiv a b m).symm i))
    generalize (coordEquiv a b m).symm i = j
    rcases j with j | (j | j) <;> rfl
  · intro c x
    funext i
    change readCoords (gsSmul F c x) ((coordEquiv a b m).symm i) =
      F.mul c (readCoords x ((coordEquiv a b m).symm i))
    generalize (coordEquiv a b m).symm i = j
    rcases j with j | (j | j) <;> rfl


theorem unitCoeffs {K : Type} (F : FieldData K) (p : Poly F) (hp : IsPolyUnit F p) :
    p.coeff 0 ≠ F.zero ∧ ∀ i : Nat, i ≠ 0 → p.coeff i = F.zero := by
  let := fieldOf F
  obtain ⟨q, hq⟩ := hp
  obtain ⟨N,hN⟩ := p.supp
  obtain ⟨M,hM⟩ := q.supp
  let P : Polynomial K := ∑ i ∈ Finset.range N, Polynomial.monomial i (p.coeff i)
  let Q : Polynomial K := ∑ i ∈ Finset.range M, Polynomial.monomial i (q.coeff i)
  have hP : ∀ i, P.coeff i = p.coeff i := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i < N
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp [hi]
    · rw [Finset.sum_eq_zero, hN i (by omega)]
      · rfl
      · intro j hj
        have hj' : j ≠ i := by simp at hj; omega
        simp [hj']
  have hQ : ∀ i, Q.coeff i = q.coeff i := by
    intro i
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i < M
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp [hi]
    · rw [Finset.sum_eq_zero, hM i (by omega)]
      · rfl
      · intro j hj
        have hj' : j ≠ i := by simp at hj; omega
        simp [hj']
  have hsum (n : Nat) (g : Nat → K) : natSum F n g = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp [natSum]; rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  have hPQ : P * Q = 1 := by
    apply Polynomial.ext
    intro i
    have hh := congrArg (fun r : Poly F => r.coeff i) hq
    change natSum F (i+1) (fun j => F.mul (p.coeff j) (q.coeff (i-j))) =
      (if i = 0 then F.one else F.zero) at hh
    rw [hsum] at hh
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => P.coeff j * Q.coeff k)]
    simp only [hP,hQ,Polynomial.coeff_one]
    exact hh
  have hunit : IsUnit P := IsUnit.of_mul_eq_one Q hPQ
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hi (i : Nat) (hi : i ≠ 0) : p.coeff i = F.zero := by
    rw [← hP]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, hi⟩
  intro h
  have hpz : P = 0 := by
    apply Polynomial.ext
    intro i
    rw [hP, Polynomial.coeff_zero]
    by_cases he : i = 0
    · subst i; exact h
    · exact hi i he
  rw [hpz, zero_mul] at hPQ
  exact zero_ne_one hPQ

theorem nodeUnitConst {K : Type} (F : FieldData K) (p : NodeRing F) (h : IsNodeUnit F p) :
    p.c0 ≠ F.zero := by
  obtain ⟨q,hq⟩ := h
  have hh := congrArg NodeRing.c0 hq
  change F.mul p.c0 q.c0 = F.one at hh
  intro hz
  rw [hz, zeroMul] at hh
  exact F.zero_ne_one hh

theorem shiftUnit {K : Type} (F : FieldData K) (a a' : Int) (l : Laurent F) (p : Poly F)
    (hl : l.coeff 0 ≠ F.zero) (hp : IsPolyUnit F p)
    (h : laurentShift F a l = laurentShift F a' (polyToLaurentInv F p)) :
    a = a' := by
  have hh := congrArg (fun f : Laurent F => f.coeff a) h
  change l.coeff (a-a) = (if a-a' ≤ 0 then p.coeff (-(a-a')).toNat else F.zero) at hh
  rw [sub_self] at hh
  by_contra hne
  by_cases hle : a-a' ≤ 0
  · rw [if_pos hle, (unitCoeffs F p hp).2 _ (by omega)] at hh
    exact hl hh
  · rw [if_neg hle] at hh
    exact hl hh

theorem natSumZero {K : Type} (F : FieldData K) (n : Nat) (g : Nat → K)
    (h : ∀ i, i < n → g i = F.zero) : natSum F n g = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum, ih (fun i hi => h i (by omega)), h n (by omega), F.zero_add]

theorem polyOneUnit {K : Type} (F : FieldData K) : IsPolyUnit F (polyOne F) := by
  refine ⟨polyOne F, ?_⟩
  apply polyExt
  intro k
  change natSum F (k+1) (fun i => F.mul (if i = 0 then F.one else F.zero)
    (if k-i = 0 then F.one else F.zero)) = if k = 0 then F.one else F.zero
  cases k with
  | zero => simp [natSum, F.one_mul, F.zero_add]
  | succ k =>
    rw [if_neg (by omega), natSum]
    rw [natSumZero]
    · simp [zeroMul, F.zero_add]
    · intro i hi
      by_cases hz : i = 0
      · subst i
        simp [mulZero]
      · simp [hz, zeroMul]

theorem nodeOneUnit {K : Type} (F : FieldData K) : IsNodeUnit F (nodeOne F) := by
  refine ⟨nodeOne F, ?_⟩
  apply nodeExt
  · exact F.one_mul _
  · intro i
    change F.add (F.add (F.mul F.one F.zero) (F.mul F.zero F.one))
      (natSum F i (fun _ => F.mul F.zero F.zero)) = F.zero
    rw [natSumZero F _ _ (fun _ _ => zeroMul F _), mulZero, zeroMul, F.zero_add, F.zero_add]
  · intro i
    change F.add (F.add (F.mul F.one F.zero) (F.mul F.zero F.one))
      (natSum F i (fun _ => F.mul F.zero F.zero)) = F.zero
    rw [natSumZero F _ _ (fun _ _ => zeroMul F _), mulZero, zeroMul, F.zero_add, F.zero_add]

theorem nodeOneGlueX {K : Type} (F : FieldData K) : nodeResX F (nodeOne F) = polyToLaurentInv F (polyOne F) := by
  apply laurExt
  intro k
  change (if k < 0 then F.zero else if k = 0 then F.one else F.zero) =
    if k ≤ 0 then (if (-k).toNat = 0 then F.one else F.zero) else F.zero
  split <;> split <;> simp_all; omega

theorem nodeOneGlueY {K : Type} (F : FieldData K) : nodeResY F (nodeOne F) = polyToLaurentInv F (polyOne F) :=
  nodeOneGlueX F

theorem bundleClass {K : Type} (F : FieldData K) (a b a' b' : Int) :
    Nonempty (LineBundleIso F a b a' b') ↔ a = a' ∧ b = b' := by
  constructor
  · rintro ⟨h⟩
    have hz := nodeUnitConst F h.uz h.uz_unit
    have hx : (nodeResX F h.uz).coeff 0 ≠ F.zero := by simpa [nodeResX] using hz
    have hy : (nodeResY F h.uz).coeff 0 ≠ F.zero := by simpa [nodeResY] using hz
    exact ⟨shiftUnit F a a' _ _ hx h.ux_unit h.cocycle_x,
      shiftUnit F b b' _ _ hy h.uy_unit h.cocycle_y⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨polyOne F,polyOne F,nodeOne F, polyOneUnit F,polyOneUnit F,nodeOneUnit F,
      congrArg (laurentShift F a) (nodeOneGlueX F), congrArg (laurentShift F b) (nodeOneGlueY F)⟩⟩


theorem hilbEventually (a b : Int) :
    (∃ M : Int, ∀ m : Int, M ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔ a+b=0 := by
  constructor
  · rintro ⟨M,h⟩
    let m := max M (max 0 (max (-a) (-b)))
    have hm : M ≤ m := le_max_left _ _
    have hm0 : 0 ≤ m := by dsimp [m]; omega
    have ha : 0 ≤ a+m := by dsimp [m]; omega
    have hb : 0 ≤ b+m := by dsimp [m]; omega
    have hh := h m hm
    simp [nodalHilb, ha, hb, hm0] at hh
    omega
  · intro h
    refine ⟨max 0 (max (-a) (-b)), fun m hm => ?_⟩
    have ha : 0 ≤ a+m := by omega
    have hb : 0 ≤ b+m := by omega
    have hm0 : 0 ≤ m := by omega
    simp [nodalHilb, ha, hb, hm0, h]

theorem hilbPlus (m : Int) : nodalHilb 1 (-1) m = nodalHilb 0 0 m := by
  unfold nodalHilb
  by_cases h : 0 ≤ m+1 <;> by_cases h' : 0 ≤ m-1 <;> by_cases hm : 0 ≤ m <;>
    simp only [show (1 : Int)+m = m+1 by omega, show (-1 : Int)+m = m-1 by omega,
      zero_add, h, h', hm, if_true, if_false] <;> omega

theorem hilbSymm (a b m : Int) : nodalHilb a b m = nodalHilb b a m := by
  unfold nodalHilb
  by_cases ha : 0 ≤ a+m <;> by_cases hb : 0 ≤ b+m <;> simp [ha,hb, add_comm a b]

theorem hilbMinus (m : Int) : nodalHilb (-1) 1 m = nodalHilb 0 0 m :=
  (hilbSymm (-1) 1 m).trans (hilbPlus m)

theorem hilbNonneg (a b : Int) :
    (∀ m : Int, 0 ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  constructor
  · intro h
    have hs := (hilbEventually a b).1 ⟨0,h⟩
    have hh := h 0 (by omega)
    simp [nodalHilb] at hh
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [ha,hb] at hh <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) m _
    · rfl
    · exact hilbPlus m
    · exact hilbMinus m

theorem hilbAll (a b : Int) :
    (∀ m : Int, nodalHilb a b m = nodalHilb 0 0 m) ↔
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  constructor
  · intro h
    exact (hilbNonneg a b).1 (fun m _ => h m)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) m
    · rfl
    · exact hilbPlus m
    · exact hilbMinus m

theorem nodalZeroDiv {K : Type} (F : FieldData K) :
    nodeS F ≠ nodeZero F ∧ nodeT F ≠ nodeZero F ∧ nodeMul F (nodeS F) (nodeT F) = nodeZero F ∧
    ∃ σ : GlobalSection F 1 (-1) 0, σ.fz ≠ nodeZero F ∧ nodeMul F (nodeT F) σ.fz = nodeZero F := by
  have hs : nodeS F ≠ nodeZero F := by
    intro h
    have hh := congrArg (fun n : NodeRing F => n.cs.coeff 0) h
    exact F.zero_ne_one hh.symm
  have ht : nodeT F ≠ nodeZero F := by
    intro h
    have hh := congrArg (fun n : NodeRing F => n.ct.coeff 0) h
    exact F.zero_ne_one hh.symm
  have hst : nodeMul F (nodeS F) (nodeT F) = nodeZero F := by
    apply nodeExt
    · exact zeroMul F _
    · intro i
      change F.add (F.add (F.mul F.zero F.zero) (F.mul _ F.zero))
        (natSum F i (fun j => F.mul _ F.zero)) = F.zero
      rw [natSumZero F _ _ (fun _ _ => mulZero F _), mulZero, mulZero, F.zero_add, F.zero_add]
    · intro i
      change F.add (F.add (F.mul F.zero _) (F.mul F.zero F.zero))
        (natSum F i (fun j => F.mul F.zero _)) = F.zero
      rw [natSumZero F _ _ (fun _ _ => zeroMul F _), zeroMul, zeroMul, F.zero_add, F.zero_add]
  have hts : nodeMul F (nodeT F) (nodeS F) = nodeZero F := by
    apply nodeExt
    · exact zeroMul F _
    · intro i
      change F.add (F.add (F.mul F.zero _) (F.mul F.zero F.zero))
        (natSum F i (fun j => F.mul F.zero _)) = F.zero
      rw [natSumZero F _ _ (fun _ _ => zeroMul F _), zeroMul, zeroMul, F.zero_add, F.zero_add]
    · intro i
      change F.add (F.add (F.mul F.zero F.zero) (F.mul _ F.zero))
        (natSum F i (fun j => F.mul _ F.zero)) = F.zero
      rw [natSumZero F _ _ (fun _ _ => mulZero F _), mulZero, mulZero, F.zero_add, F.zero_add]
  refine ⟨hs,ht,hst,sectionFromNode F 1 (-1) 0 (nodeS F) (fun _ => rfl) ?_ (fun _ _ => rfl), hs,hts⟩
  intro i hi
  change (if i = 0 then F.one else F.zero) = F.zero
  rw [if_neg (by omega)]

theorem fieldBool : Nonempty (FieldData Bool) := by
  refine ⟨⟨false, true, Bool.xor, id, Bool.and, id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance⟩⟩
  all_goals decide


theorem equivZero {K V : Type} (F : FieldData K) (d : Nat)
    (add : V → V → V) (smul : K → V → V) (z : V)
    (hz : add z z = z)
    (e : KLinearEquiv F add smul (vecAdd F (d := d)) (vecSmul F (d := d))) :
    e.toEquiv z = fun _ => F.zero := by
  let := fieldOf F
  funext i
  have hh := congrFun (e.map_add z z) i
  rw [hz] at hh
  change e.toEquiv z i = e.toEquiv z i + e.toEquiv z i at hh
  have h' : e.toEquiv z i + 0 = e.toEquiv z i + e.toEquiv z i := by
    rw [add_zero]; exact hh
  exact (add_left_cancel h').symm

theorem linearBijective {K V W : Type} (F : FieldData K) (d : Nat)
    (addV : V → V → V) (smulV : K → V → V)
    (addW : W → W → W) (smulW : K → W → W)
    (zV : V) (zW : W)
    (hzV : addV zV zV = zV) (hzW : addW zW zW = zW)
    (eV : KLinearEquiv F addV smulV (vecAdd F (d := d)) (vecSmul F (d := d)))
    (eW : KLinearEquiv F addW smulW (vecAdd F (d := d)) (vecSmul F (d := d)))
    (f : V → W)
    (ha : ∀ v w, f (addV v w) = addW (f v) (f w))
    (hs : ∀ c v, f (smulV c v) = smulW c (f v))
    (hk : ∀ v, f v = zW → v = zV) :
    Function.Bijective f := by
  let := fieldOf F
  have ezV : eV.toEquiv zV = 0 := equivZero F d addV smulV zV hzV eV
  have ezW : eW.toEquiv zW = 0 := equivZero F d addW smulW zW hzW eW
  let l : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v => eW.toEquiv (f (eV.toEquiv.symm v))
      map_add' := by
        intro v w
        have hh : eV.toEquiv.symm (v+w) = addV (eV.toEquiv.symm v) (eV.toEquiv.symm w) := by
          apply eV.toEquiv.injective
          rw [Equiv.apply_symm_apply, eV.map_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        rw [hh, ha, eW.map_add]
        rfl
      map_smul' := by
        intro c v
        have hh : eV.toEquiv.symm (c • v) = smulV c (eV.toEquiv.symm v) := by
          apply eV.toEquiv.injective
          rw [Equiv.apply_symm_apply, eV.map_smul, Equiv.apply_symm_apply]
          rfl
        rw [hh, hs, eW.map_smul]
        rfl }
  have hlin : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).2
    intro v hv
    change eW.toEquiv (f (eV.toEquiv.symm v)) = 0 at hv
    rw [← ezW] at hv
    have hh := hk _ (eW.toEquiv.injective hv)
    rw [← eV.toEquiv.apply_symm_apply v, hh, ezV]
  have hsurj := LinearMap.surjective_of_injective hlin
  constructor
  · intro x y hxy
    apply eV.toEquiv.injective
    apply hlin
    change eW.toEquiv (f (eV.toEquiv.symm (eV.toEquiv x))) =
      eW.toEquiv (f (eV.toEquiv.symm (eV.toEquiv y)))
    simp only [Equiv.symm_apply_apply, hxy]
  · intro y
    obtain ⟨v,hv⟩ := hsurj (eW.toEquiv y)
    refine ⟨eV.toEquiv.symm v, eW.toEquiv.injective hv⟩

def actionMap {K : Type} {F : FieldData K} {R : GradedDomain F}
    (M : TorsionFreeGradedModule F R) (x : M.grade 0) (m : Int) (r : R.grade m) : M.grade m :=
  cast (congrArg M.grade (Int.add_zero m)) (M.act r x)

theorem castAdd {G : Int → Type} (add : ∀ {m}, G m → G m → G m)
    {i j : Int} (h : i = j) (u v : G i) :
    cast (congrArg G h) (add u v) =
      add (cast (congrArg G h) u) (cast (congrArg G h) v) := by
  cases h
  rfl

theorem castSmul {K : Type} {G : Int → Type} (smul : ∀ {m}, K → G m → G m)
    {i j : Int} (h : i = j) (c : K) (u : G i) :
    cast (congrArg G h) (smul c u) = smul c (cast (congrArg G h) u) := by
  cases h
  rfl

theorem castZero {G : Int → Type} (zero : ∀ m, G m)
    {i j : Int} (h : i = j) :
    cast (congrArg G h) (zero i) = zero j := by
  cases h
  rfl

theorem castAct {K : Type} {F : FieldData K} {R : GradedDomain F}
    (M : TorsionFreeGradedModule F R) {m i j : Int} (h : i = j) (r : R.grade m) (u : M.grade i) :
    cast (congrArg M.grade (congrArg (fun q => m + q) h)) (M.act r u) =
      M.act r (cast (congrArg M.grade h) u) := by
  cases h
  rfl

theorem actionMapAdd {K : Type} {F : FieldData K} {R : GradedDomain F}
    (M : TorsionFreeGradedModule F R) (x : M.grade 0) (m : Int) (r s : R.grade m) :
    actionMap M x m (R.add r s) = M.add (actionMap M x m r) (actionMap M x m s) := by
  unfold actionMap
  rw [M.act_add_left]
  exact castAdd (fun {i} => @M.add i) (Int.add_zero m) (M.act r x) (M.act s x)

theorem actionMapSmul {K : Type} {F : FieldData K} {R : GradedDomain F}
    (M : TorsionFreeGradedModule F R) (x : M.grade 0) (m : Int) (c : K) (r : R.grade m) :
    actionMap M x m (R.smul c r) = M.smul c (actionMap M x m r) := by
  unfold actionMap
  rw [M.act_smul_left]
  exact castSmul (fun {i} => @M.smul i) (Int.add_zero m) c (M.act r x)

theorem actionMapMul {K : Type} {F : FieldData K} {R : GradedDomain F}
    (M : TorsionFreeGradedModule F R) (x : M.grade 0) (m k : Int) (r : R.grade m) (s : R.grade k) :
    actionMap M x (m+k) (R.mul r s) = M.act r (actionMap M x k s) := by
  unfold actionMap
  rw [M.act_mul, ← castAct M (Int.add_zero k) r (M.act s x)]
  rw [cast_cast]

theorem domainObstruction {K : Type} (F : FieldData K) (R : GradedDomain F)
    (M : TorsionFreeGradedModule F R) (hd : ∀ m, M.dim m = R.dim m) :
    Nonempty (GradedModIso F R M) := by
  classical
  have ew (m : Int) : KLinearEquiv F (@M.add m) (@M.smul m)
      (vecAdd F (d := R.dim m)) (vecSmul F (d := R.dim m)) := by
    rw [← hd m]
    exact M.basisEquiv m
  let e0 := (R.basisEquiv 0).toEquiv.trans (ew 0).toEquiv.symm
  have hne : ∃ x : M.grade 0, x ≠ M.zero 0 := by
    by_cases h : e0 R.one = M.zero 0
    · refine ⟨e0 (R.zero 0), ?_⟩
      intro h'
      exact R.one_ne_zero (e0.injective (h.trans h'.symm))
    · exact ⟨e0 R.one,h⟩
  obtain ⟨x,hx⟩ := hne
  have hbij (m : Int) : Function.Bijective (actionMap M x m) := by
    apply linearBijective F (R.dim m) (@R.add m) (@R.smul m) (@M.add m) (@M.smul m)
      (R.zero m) (M.zero m) (R.zero_add _) (M.zero_add _) (R.basisEquiv m) (ew m)
    · exact actionMapAdd M x m
    · exact actionMapSmul M x m
    · intro r hr
      by_contra hn
      apply M.torsion_free r x hn hx
      unfold actionMap at hr
      rw [← castZero M.zero (Int.add_zero m)] at hr
      exact (Equiv.cast (congrArg M.grade (Int.add_zero m))).injective hr
  exact ⟨⟨fun m => Equiv.ofBijective _ (hbij m), fun {m} => actionMapAdd M x m,
    fun {m} => actionMapSmul M x m, fun {m k} => actionMapMul M x m k⟩⟩


theorem plusIso {K : Type} (F : FieldData K) (m : Int) :
    Nonempty (KLinearEquiv F
      (gsAdd F (a := 1) (b := -1) (m := m)) (gsSmul F (a := 1) (b := -1) (m := m))
      (gsAdd F (a := 0) (b := 0) (m := m)) (gsSmul F (a := 0) (b := 0) (m := m))) := by
  let e := sectionLinear F 1 (-1) m
  have e' : KLinearEquiv F
      (gsAdd F (a := 0) (b := 0) (m := m)) (gsSmul F (a := 0) (b := 0) (m := m))
      (vecAdd F (d := nodalHilb 1 (-1) m)) (vecSmul F (d := nodalHilb 1 (-1) m)) := by
    rw [hilbPlus]
    exact sectionLinear F 0 0 m
  refine ⟨⟨e.toEquiv.trans e'.toEquiv.symm, ?_, ?_⟩⟩
  · intro x y
    apply e'.toEquiv.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, e.map_add, e'.map_add]
  · intro c x
    apply e'.toEquiv.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, e.map_smul, e'.map_smul]

end OMA.Aux_mo_308851

open OMA.S_mo_308851 OMA.Aux_mo_308851 in
theorem OMA.solution : type_of% @OMA.S_mo_308851.main := by
  refine ⟨?_, fieldBool⟩
  intro K F
  refine ⟨fun a b m => ⟨sectionLinear F a b m⟩, bundleClass F, ?_, ?_,
    hilbEventually, hilbAll, hilbNonneg, nodalZeroDiv F, domainObstruction F⟩
  · exact ⟨fun h => by have hh := (bundleClass F 1 (-1) 0 0).1 h; omega, hilbPlus, plusIso F⟩
  · exact ⟨fun h => by have hh := (bundleClass F (-1) 1 0 0).1 h; omega, hilbMinus⟩
