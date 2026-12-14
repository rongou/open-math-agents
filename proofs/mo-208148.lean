import OMAStatements.S_mo_208148

/-!
# Proof of Unique Integral Torus Structure on a Split Torus over a Local Field (MO 208148)

We prove `OMA.S_mo_208148.main` via:
1. Ring/domain helper lemmas and `O` having fraction field `F` via powers of the uniformizer.
2. Coefficient & algebraic identities for `Laurent R r = R[Z^r]`, `laurentComul`, `tensorProd`,
   and `mapTensor`.
3. **Group-like rigidity**: `isGroupLike R x ↔ ∃ m, x = monomial R m` over any integral domain `R`.
4. **Character-lattice anti-equivalence**: `TorusHopfHom R s r` corresponds bijectively to
   `IntVecHom s r`, and every `α : IntVecHom s r` induces a genuine `TorusHopfHom R s r`.
5. **Unique integral extension & uniqueness of `O`-torus structures** (both subalgebra and
   categorical uniqueness) via injectivity of `mapScalar (valRingEmbed D)`.
6. **Maximal bounded subgroup**: `T(O) = (O^×)^r` is bounded and contains every bounded subgroup
   of `T(F) = (F^×)^r`.
-/

namespace OMA.S_mo_208148

/-! ## Section 1: Basic Ring, Integral Domain, and Valuation Lemmas -/

private theorem ring_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
  exact h2.symm

private theorem ring_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_add_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

private theorem ring_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← ring_right_distrib, R.neg_add, ring_zero_mul]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
  rw [R.add_assoc, ring_add_neg, ring_add_zero, R.zero_add] at h2
  exact h2

private theorem ring_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem ring_sub_eq_zero (R : CommRingData) (a b : R.Carrier)
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h2 := congrArg (fun z => R.add z b) h
  rw [R.add_assoc, R.neg_add, ring_add_zero, R.zero_add] at h2
  exact h2

private theorem domain_idempotent (R : IntegralDomainData) (c : R.Carrier)
    (h : R.mul c c = c) : c = R.zero ∨ c = R.one := by
  have h0 : R.mul c (R.add c (R.neg R.one)) = R.zero := by
    rw [R.left_distrib, h, ring_mul_neg, ring_mul_one, ring_add_neg]
  rcases R.mul_eq_zero c (R.add c (R.neg R.one)) h0 with hc | h1
  · exact Or.inl hc
  · exact Or.inr (ring_sub_eq_zero R.toCommRingData c R.one h1)

/-- Natural-number power in a field. -/
private def fieldPow (F : FieldData) (x : F.Carrier) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul x (fieldPow F x n)

private theorem val_fieldPow {F : FieldData} (D : DiscreteValRingData F) (x : F.Carrier)
    (k : Int) (hx : D.val x = some k) :
    ∀ n : Nat, D.val (fieldPow F x n) = some ((n : Int) * k) := by
  intro n
  induction n with
  | zero =>
    dsimp only [fieldPow]
    rw [D.val_one]
    congr 1; omega
  | succ n ih =>
    dsimp only [fieldPow]
    rw [D.val_mul, hx, ih]
    dsimp only [optIntAdd]
    congr 1
    rw [Int.natCast_add, Int.add_mul]; change k + (n : Int) * k = (n : Int) * k + 1 * k; rw [Int.one_mul]; omega

/-- Part (1): The ring of integers `O` of a discrete valuation field `F` has fraction field `F`. -/
private theorem ringOfIntegers_frac_field (F : FieldData) (D : DiscreteValRingData F)
    (x : F.Carrier) :
    ∃ a b : (ringOfIntegers D).Carrier,
      b ≠ (ringOfIntegers D).zero ∧ F.mul b.1 x = a.1 := by
  cases hx : D.val x with
  | none =>
    have hx0 : x = F.zero := (D.val_eq_none_iff x).mp hx
    refine ⟨(ringOfIntegers D).zero, (ringOfIntegers D).one, (ringOfIntegers D).one_ne_zero, ?_⟩
    change F.mul F.one x = F.zero
    rw [F.one_mul, hx0]
  | some k =>
    by_cases hk : 0 ≤ k
    · refine ⟨⟨x, by rw [hx]; exact hk⟩, (ringOfIntegers D).one, (ringOfIntegers D).one_ne_zero, ?_⟩
      exact F.one_mul x
    · let n : Nat := Int.toNat (-k)
      have hn : (n : Int) = -k := by omega
      let bval : F.Carrier := fieldPow F D.uniformizer n
      have hvb : D.val bval = some (n : Int) := by
        have hv := val_fieldPow D D.uniformizer 1 D.val_uniformizer n
        rw [Int.mul_one] at hv; exact hv
      have hb_mem : optIntLe (some 0) (D.val bval) := by
        rw [hvb]; dsimp only [optIntLe]; omega
      let b : (ringOfIntegers D).Carrier := ⟨bval, hb_mem⟩
      have hb_ne : b ≠ (ringOfIntegers D).zero := by
        intro h0
        have h1 : bval = F.zero := congrArg Subtype.val h0
        have h2 : D.val bval = none := (D.val_eq_none_iff bval).mpr h1
        rw [hvb] at h2; cases h2
      have hva : D.val (F.mul bval x) = some 0 := by
        rw [D.val_mul, hvb, hx]; dsimp only [optIntAdd]; congr 1; omega
      have ha_mem : optIntLe (some 0) (D.val (F.mul bval x)) := by
        rw [hva]; exact Int.le_refl 0
      exact ⟨⟨F.mul bval x, ha_mem⟩, b, hb_ne, rfl⟩

/-! ## Section 2: Vector and Laurent Polynomial Coefficient Helpers -/

private theorem vecEqBoolAux_true_iff : ∀ (n : Nat) (u v : Fin n → Int),
    vecEqBoolAux n u v = true ↔ u = v
  | 0, _, _ => ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, u, v => by
    dsimp only [vecEqBoolAux]
    rw [Bool.and_eq_true, decide_eq_true_eq, vecEqBoolAux_true_iff n]
    constructor
    · intro ⟨h0, htl⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun htl j
    · intro heq; subst heq; exact ⟨rfl, rfl⟩

private theorem vecEqBool_true_iff {r : Nat} (u v : IntVec r) :
    vecEqBool u v = true ↔ u = v :=
  vecEqBoolAux_true_iff r u v

private theorem vecEqBool_refl {r : Nat} (u : IntVec r) : vecEqBool u u = true :=
  (vecEqBool_true_iff u u).mpr rfl

private theorem vecEqBool_of_ne {r : Nat} {u v : IntVec r} (h : u ≠ v) :
    vecEqBool u v = false := by
  cases he : vecEqBool u v with
  | false => rfl
  | true => exact False.elim (h ((vecEqBool_true_iff u v).mp he))

private theorem vecFst_vecCat {r : Nat} (u v : IntVec r) : vecFst (vecCat u v) = u := by
  funext i; dsimp only [vecFst, vecCat]; rw [dif_pos i.isLt]

private theorem vecSnd_vecCat {r : Nat} (u v : IntVec r) : vecSnd (vecCat u v) = v := by
  funext i; dsimp only [vecSnd, vecCat]; rw [dif_neg (by omega)]
  congr 1; apply Fin.ext; dsimp; omega

private theorem vecEqBool_vecCat {r : Nat} (u v : IntVec r) (m : IntVec (r + r)) :
    vecEqBool (vecCat u v) m = (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) := by
  cases h1 : vecEqBool (vecCat u v) m with
  | true =>
    have heq := (vecEqBool_true_iff _ _).mp h1
    have hu : u = vecFst m := by rw [← heq, vecFst_vecCat]
    have hv : v = vecSnd m := by rw [← heq, vecSnd_vecCat]
    symm; rw [Bool.and_eq_true, vecEqBool_true_iff, vecEqBool_true_iff]; exact ⟨hu, hv⟩
  | false =>
    cases h2 : (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true, vecEqBool_true_iff, vecEqBool_true_iff] at h2
      have hc : vecEqBool (vecCat u v) m = true := by
        rw [vecEqBool_true_iff]
        funext i; dsimp only [vecCat]
        split
        · next hlt => rw [h2.1]; rfl
        · next hge => rw [h2.2]; dsimp only [vecSnd]; congr 1; apply Fin.ext; dsimp; omega
      rw [h1] at hc; cases hc

private def mkL {R : CommRingData} {r : Nat} (l : List (IntVec r × R.Carrier)) : Laurent R r :=
  Quot.mk _ l

private theorem laurent_eq_of_coeff (R : CommRingData) {r : Nat} (a b : Laurent R r)
    (h : ∀ m, laurentCoeff R a m = laurentCoeff R b m) : a = b := by
  induction a using Quot.ind with | _ la =>
  induction b using Quot.ind with | _ lb =>
  exact Quot.sound h

private theorem laurentCoeff_zero (R : CommRingData) {r : Nat} (m : IntVec r) :
    laurentCoeff R (laurentZero R r) m = R.zero := rfl

private theorem laurentCoeff_monomial (R : CommRingData) {r : Nat} (k m : IntVec r) :
    laurentCoeff R (monomial R k) m = if vecEqBool k m then R.one else R.zero := by
  change evalCoeff R [(k, R.one)] m = _
  dsimp only [evalCoeff]
  cases vecEqBool k m
  · rfl
  · simp only [↓reduceIte]; exact ring_add_zero R R.one

private theorem monomial_injective (R : IntegralDomainData) {r : Nat} {u v : IntVec r}
    (h : monomial R.toCommRingData u = monomial R.toCommRingData v) : u = v := by
  have hc := congrArg (fun z => laurentCoeff R.toCommRingData z u) h
  rw [laurentCoeff_monomial, laurentCoeff_monomial, vecEqBool_refl] at hc
  simp only [↓reduceIte] at hc
  cases he : vecEqBool v u with
  | true => exact ((vecEqBool_true_iff v u).mp he).symm
  | false =>
    rw [he] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
    exact False.elim (R.one_ne_zero hc)

private theorem evalCoeff_append (R : CommRingData) {r : Nat}
    (l₁ l₂ : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R (l₁ ++ l₂) m = R.add (evalCoeff R l₁ m) (evalCoeff R l₂ m) := by
  induction l₁ with
  | nil => exact (R.zero_add _).symm
  | cons hd tl ih =>
    dsimp only [List.cons_append, evalCoeff]
    cases vecEqBool hd.1 m
    · exact ih
    · simp only [↓reduceIte]; rw [ih, R.add_assoc]

private theorem laurentCoeff_add (R : CommRingData) {r : Nat} (a b : Laurent R r) (m : IntVec r) :
    laurentCoeff R (laurentAdd R a b) m = R.add (laurentCoeff R a m) (laurentCoeff R b m) := by
  induction a using Quot.ind with | _ la =>
  induction b using Quot.ind with | _ lb =>
  exact evalCoeff_append R la lb m

private theorem evalCoeff_smulRaw (R : CommRingData) {r : Nat} (c : R.Carrier)
    (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R (laurentSmulRaw R c l) m = R.mul c (evalCoeff R l m) := by
  induction l with
  | nil => exact (ring_mul_zero R c).symm
  | cons hd tl ih =>
    dsimp only [laurentSmulRaw, evalCoeff]
    cases vecEqBool hd.1 m
    · exact ih
    · simp only [↓reduceIte]; rw [ih, R.left_distrib]

private theorem laurentCoeff_smul (R : CommRingData) {r : Nat} (c : R.Carrier)
    (a : Laurent R r) (m : IntVec r) :
    laurentCoeff R (laurentSmul R c a) m = R.mul c (laurentCoeff R a m) := by
  induction a using Quot.ind with | _ la =>
  exact evalCoeff_smulRaw R c la m

private theorem laurent_zero_add (R : CommRingData) {r : Nat} (a : Laurent R r) :
    laurentAdd R (laurentZero R r) a = a := by
  apply laurent_eq_of_coeff; intro m
  rw [laurentCoeff_add, laurentCoeff_zero, R.zero_add]

private theorem laurent_add_zero (R : CommRingData) {r : Nat} (a : Laurent R r) :
    laurentAdd R a (laurentZero R r) = a := by
  apply laurent_eq_of_coeff; intro m
  rw [laurentCoeff_add, laurentCoeff_zero, ring_add_zero]

private theorem laurent_one_smul (R : CommRingData) {r : Nat} (a : Laurent R r) :
    laurentSmul R R.one a = a := by
  apply laurent_eq_of_coeff; intro m
  rw [laurentCoeff_smul, R.one_mul]

private theorem laurent_cons_eq (R : CommRingData) {r : Nat} (k : IntVec r) (c : R.Carrier)
    (tl : List (IntVec r × R.Carrier)) :
    mkL ((k, c) :: tl) =
      laurentAdd R (laurentSmul R c (monomial R k)) (mkL tl) := by
  apply laurent_eq_of_coeff; intro m
  rw [laurentCoeff_add, laurentCoeff_smul, laurentCoeff_monomial]
  change evalCoeff R ((k, c) :: tl) m = _
  dsimp only [evalCoeff]
  cases vecEqBool k m
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ring_mul_zero, R.zero_add]; rfl
  · simp only [↓reduceIte]; rw [ring_mul_one]; rfl

private theorem laurentMul_monomial (R : CommRingData) {r : Nat} (u v : IntVec r) :
    laurentMul R (monomial R u) (monomial R v) = monomial R (vecAdd u v) := by
  apply laurent_eq_of_coeff; intro m
  change evalCoeff R (laurentMulRaw R [(u, R.one)] [(v, R.one)]) m =
    evalCoeff R [(vecAdd u v, R.one)] m
  dsimp only [laurentMulRaw, laurentMulTerm, List.cons_append, List.nil_append, evalCoeff]
  rw [R.one_mul]

private theorem evalCoeff_tensorProdTerm (R : CommRingData) {r : Nat} (k₁ : IntVec r)
    (c₁ : R.Carrier) (l₂ : List (IntVec r × R.Carrier)) (m : IntVec (r + r)) :
    evalCoeff R (tensorProdTerm R k₁ c₁ l₂) m =
      if vecEqBool k₁ (vecFst m) then R.mul c₁ (evalCoeff R l₂ (vecSnd m)) else R.zero := by
  induction l₂ with
  | nil =>
    dsimp only [tensorProdTerm, evalCoeff]
    cases vecEqBool k₁ (vecFst m)
    · rfl
    · exact (ring_mul_zero R c₁).symm
  | cons hd tl ih =>
    dsimp only [tensorProdTerm, evalCoeff]
    rw [vecEqBool_vecCat]
    cases hkf : vecEqBool k₁ (vecFst m)
    · rw [hkf] at ih; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
    · rw [hkf] at ih; simp only [Bool.true_and, ↓reduceIte] at ih ⊢
      cases vecEqBool hd.1 (vecSnd m)
      · exact ih
      · simp only [↓reduceIte]; rw [ih, R.left_distrib]

private theorem evalCoeff_tensorProdRaw (R : CommRingData) {r : Nat}
    (l₁ l₂ : List (IntVec r × R.Carrier)) (m : IntVec (r + r)) :
    evalCoeff R (tensorProdRaw R l₁ l₂) m =
      R.mul (evalCoeff R l₁ (vecFst m)) (evalCoeff R l₂ (vecSnd m)) := by
  induction l₁ with
  | nil =>
    dsimp only [tensorProdRaw, evalCoeff]
    rw [ring_zero_mul]
  | cons hd tl ih =>
    dsimp only [tensorProdRaw, evalCoeff]
    rw [evalCoeff_append, evalCoeff_tensorProdTerm, ih]
    cases vecEqBool hd.1 (vecFst m)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact R.zero_add _
    · simp only [↓reduceIte]; rw [ring_right_distrib]

private theorem laurentCoeff_tensorProd (R : CommRingData) {r : Nat} (a b : Laurent R r)
    (m : IntVec (r + r)) :
    laurentCoeff R (tensorProd R a b) m =
      R.mul (laurentCoeff R a (vecFst m)) (laurentCoeff R b (vecSnd m)) := by
  induction a using Quot.ind with | _ la =>
  induction b using Quot.ind with | _ lb =>
  exact evalCoeff_tensorProdRaw R la lb m

private theorem evalCoeff_comulRaw (R : CommRingData) {r : Nat}
    (l : List (IntVec r × R.Carrier)) (m : IntVec (r + r)) :
    evalCoeff R (mapIntVecRaw (fun k : IntVec r => vecCat k k) l) m =
      if vecEqBool (vecFst m) (vecSnd m) then evalCoeff R l (vecFst m) else R.zero := by
  induction l with
  | nil =>
    dsimp only [mapIntVecRaw, evalCoeff]
    cases vecEqBool (vecFst m) (vecSnd m) <;> rfl
  | cons hd tl ih =>
    dsimp only [mapIntVecRaw, evalCoeff]
    rw [vecEqBool_vecCat]
    cases hfs : vecEqBool (vecFst m) (vecSnd m) with
    | false =>
      have hboth : (vecEqBool hd.1 (vecFst m) && vecEqBool hd.1 (vecSnd m)) = false := by
        cases h1 : vecEqBool hd.1 (vecFst m) with
        | false => rfl
        | true =>
          cases h2 : vecEqBool hd.1 (vecSnd m) with
          | false => rfl
          | true =>
            have e1 := (vecEqBool_true_iff _ _).mp h1
            have e2 := (vecEqBool_true_iff _ _).mp h2
            have e12 : vecEqBool (vecFst m) (vecSnd m) = true :=
              (vecEqBool_true_iff _ _).mpr (e1.symm.trans e2)
            rw [hfs] at e12; cases e12
      rw [hboth]; rw [hfs] at ih; simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
    | true =>
      rw [hfs] at ih; simp only [↓reduceIte] at ih
      have e12 := (vecEqBool_true_iff _ _).mp hfs
      rw [← e12]
      cases h1 : vecEqBool hd.1 (vecFst m) with
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih
      | true => simp only [Bool.true_and, ↓reduceIte]; rw [ih]

private theorem laurentCoeff_comul (R : CommRingData) {r : Nat} (x : Laurent R r)
    (m : IntVec (r + r)) :
    laurentCoeff R (laurentComul R x) m =
      if vecEqBool (vecFst m) (vecSnd m) then laurentCoeff R x (vecFst m) else R.zero := by
  induction x using Quot.ind with | _ l =>
  exact evalCoeff_comulRaw R l m

private theorem laurentCounit_zero (R : CommRingData) (r : Nat) :
    laurentCounit R (laurentZero R r) = R.zero := rfl

private theorem laurentCounit_monomial (R : CommRingData) {r : Nat} (m : IntVec r) :
    laurentCounit R (monomial R m) = R.one := by
  change R.add (R.mul R.one R.one) R.zero = R.one
  rw [R.one_mul, ring_add_zero]

/-! ## Section 3: Part (2) — Group-Like Rigidity over Integral Domains -/

private theorem evalCoeff_zero_of_not_mem (R : CommRingData) {r : Nat}
    (l : List (IntVec r × R.Carrier)) (m : IntVec r) (hnot : m ∉ l.map Prod.fst) :
    evalCoeff R l m = R.zero := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [evalCoeff]
    cases he : vecEqBool hd.1 m with
    | false => exact ih hnot.2
    | true => exact False.elim (hnot.1 ((vecEqBool_true_iff _ _).mp he).symm)

private theorem grouplike_iff_monomial (R : IntegralDomainData) (r : Nat)
    (x : Laurent R.toCommRingData r) :
    isGroupLike R.toCommRingData x ↔ ∃ m : IntVec r, x = monomial R.toCommRingData m := by
  constructor
  · intro ⟨hcomul, hcounit⟩
    induction x using Quot.ind with | _ l =>
    have hcoeff_eq : ∀ u v : IntVec r,
        (if vecEqBool u v then evalCoeff R.toCommRingData l u else R.zero) =
          R.mul (evalCoeff R.toCommRingData l u) (evalCoeff R.toCommRingData l v) := by
      intro u v
      have hc : laurentCoeff R.toCommRingData (laurentComul R.toCommRingData (mkL l)) (vecCat u v) =
          laurentCoeff R.toCommRingData (tensorProd R.toCommRingData (mkL l) (mkL l)) (vecCat u v) :=
        congrArg (fun z => laurentCoeff R.toCommRingData z (vecCat u v)) hcomul
      rw [laurentCoeff_comul, laurentCoeff_tensorProd, vecFst_vecCat, vecSnd_vecCat] at hc
      exact hc
    have hidem : ∀ m : IntVec r,
        evalCoeff R.toCommRingData l m = R.zero ∨ evalCoeff R.toCommRingData l m = R.one := by
      intro m
      have hm := hcoeff_eq m m
      rw [vecEqBool_refl] at hm; simp only [↓reduceIte] at hm
      exact domain_idempotent R (evalCoeff R.toCommRingData l m) hm.symm
    have hsearch : ∀ ks : List (IntVec r),
        (∃ m, m ∈ ks ∧ evalCoeff R.toCommRingData l m = R.one) ∨
        (∀ m, m ∈ ks → evalCoeff R.toCommRingData l m = R.zero) := by
      intro ks
      induction ks with
      | nil => exact Or.inr (fun _ hm => nomatch hm)
      | cons k ks ih =>
        rcases hidem k with hk0 | hk1
        · rcases ih with ⟨m, hm, h1⟩ | hall
          · exact Or.inl ⟨m, List.mem_cons_of_mem _ hm, h1⟩
          · refine Or.inr (fun m hm => ?_)
            rw [List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact hk0
            · exact hall m hm'
        · exact Or.inl ⟨k, List.mem_cons_self .., hk1⟩
    rcases hsearch (l.map Prod.fst) with ⟨m, _, hm1⟩ | hall0
    · refine ⟨m, ?_⟩
      apply laurent_eq_of_coeff
      intro k
      rw [laurentCoeff_monomial]
      change evalCoeff R.toCommRingData l k = _
      cases he : vecEqBool m k with
      | true =>
        have hmk := (vecEqBool_true_iff m k).mp he
        subst hmk; simp only [↓reduceIte]; exact hm1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne := hcoeff_eq m k
        rw [he] at hne; simp only [Bool.false_eq_true, ↓reduceIte] at hne
        rw [hm1, R.one_mul] at hne
        exact hne.symm
    · have hzero : (Quot.mk (laurentRel R.toCommRingData r) l : Laurent R.toCommRingData r) =
          laurentZero R.toCommRingData r := by
        apply laurent_eq_of_coeff; intro k
        change evalCoeff R.toCommRingData l k = R.zero
        cases hmem : listMemVec k (l.map Prod.fst) with
        | true =>
          have hmem' : ∀ (a : IntVec r) (xs : List (IntVec r)), listMemVec a xs = true → a ∈ xs := by
            intro a xs; induction xs with
            | nil => intro h; cases h
            | cons y ys ih =>
              dsimp only [listMemVec]; rw [Bool.or_eq_true, vecEqBool_true_iff, List.mem_cons]
              intro h; exact h.elim Or.inl (fun h2 => Or.inr (ih h2))
          exact hall0 k (hmem' k (l.map Prod.fst) hmem)
        | false =>
          apply evalCoeff_zero_of_not_mem
          intro hin
          have hmem'' : ∀ (a : IntVec r) (xs : List (IntVec r)), a ∈ xs → listMemVec a xs = true := by
            intro a xs; induction xs with
            | nil => intro h; cases h
            | cons y ys ih =>
              rw [List.mem_cons]; dsimp only [listMemVec]; rw [Bool.or_eq_true, vecEqBool_true_iff]
              intro h; exact h.elim Or.inl (fun h2 => Or.inr (ih h2))
          have ht := hmem'' k (l.map Prod.fst) hin
          rw [hmem] at ht; cases ht
      rw [hzero, laurentCounit_zero] at hcounit
      exact False.elim (R.one_ne_zero hcounit.symm)
  · rintro ⟨m, rfl⟩
    refine ⟨?_, laurentCounit_monomial R.toCommRingData m⟩
    apply laurent_eq_of_coeff; intro w
    rw [laurentCoeff_comul, laurentCoeff_tensorProd, laurentCoeff_monomial, laurentCoeff_monomial]
    cases hfs : vecEqBool (vecFst w) (vecSnd w) with
    | true =>
      have heq := (vecEqBool_true_iff _ _).mp hfs
      rw [← heq]; simp only [↓reduceIte]
      cases vecEqBool m (vecFst w)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (ring_mul_zero _ _).symm
      · simp only [↓reduceIte]; exact (R.one_mul R.one).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : vecEqBool m (vecFst w) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (ring_zero_mul _ _).symm
      | true =>
        cases h2 : vecEqBool m (vecSnd w) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (ring_mul_zero _ _).symm
        | true =>
          have e1 := (vecEqBool_true_iff _ _).mp h1
          have e2 := (vecEqBool_true_iff _ _).mp h2
          have e12 : vecEqBool (vecFst w) (vecSnd w) = true :=
            (vecEqBool_true_iff _ _).mpr (e1.symm.trans e2)
          rw [hfs] at e12; cases e12

/-! ## Section 4: Part (3) — Character-Lattice Anti-Equivalence -/

private theorem intVecHom_map_zero {s r : Nat} (α : IntVecHom s r) :
    α.toFun (vecZero s) = vecZero r := by
  have h0 : vecAdd (vecZero s) (vecZero s) = vecZero s := by
    funext i; dsimp only [vecAdd, vecZero]; omega
  have h1 := α.map_add (vecZero s) (vecZero s)
  rw [h0] at h1
  funext i
  have hi := congrFun h1 i
  dsimp only [vecAdd] at hi; dsimp only [vecZero]; omega

private theorem intVecFunToLaurent_monomial (R : CommRingData) {s r : Nat}
    (α : IntVec s → IntVec r) (m : IntVec s) :
    intVecFunToLaurent R α (monomial R m) = monomial R (α m) := rfl

private theorem intVecFunToLaurent_add (R : CommRingData) {s r : Nat}
    (α : IntVec s → IntVec r) (x y : Laurent R s) :
    intVecFunToLaurent R α (laurentAdd R x y) =
      laurentAdd R (intVecFunToLaurent R α x) (intVecFunToLaurent R α y) := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  change Quot.mk _ (mapIntVecRaw α (lx ++ ly)) = Quot.mk _ (mapIntVecRaw α lx ++ mapIntVecRaw α ly)
  have happ : ∀ a b : List (IntVec s × R.Carrier),
      mapIntVecRaw α (a ++ b) = mapIntVecRaw α a ++ mapIntVecRaw α b := by
    intro a b; induction a with
    | nil => rfl
    | cons hd tl ih => dsimp only [List.cons_append, mapIntVecRaw]; rw [ih]
  rw [happ]

private theorem intVecFunToLaurent_smul (R : CommRingData) {s r : Nat}
    (α : IntVec s → IntVec r) (c : R.Carrier) (x : Laurent R s) :
    intVecFunToLaurent R α (laurentSmul R c x) =
      laurentSmul R c (intVecFunToLaurent R α x) := by
  induction x using Quot.ind with | _ lx =>
  change Quot.mk _ (mapIntVecRaw α (laurentSmulRaw R c lx)) =
    Quot.mk _ (laurentSmulRaw R c (mapIntVecRaw α lx))
  have hsm : ∀ a : List (IntVec s × R.Carrier),
      mapIntVecRaw α (laurentSmulRaw R c a) = laurentSmulRaw R c (mapIntVecRaw α a) := by
    intro a; induction a with
    | nil => rfl
    | cons hd tl ih => dsimp only [laurentSmulRaw, mapIntVecRaw]; rw [ih]
  rw [hsm]

private theorem intVecHomToHopf_mul (R : CommRingData) {s r : Nat} (α : IntVecHom s r)
    (x y : Laurent R s) :
    intVecFunToLaurent R α.toFun (laurentMul R x y) =
      laurentMul R (intVecFunToLaurent R α.toFun x) (intVecFunToLaurent R α.toFun y) := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  change Quot.mk _ (mapIntVecRaw α.toFun (laurentMulRaw R lx ly)) =
    Quot.mk _ (laurentMulRaw R (mapIntVecRaw α.toFun lx) (mapIntVecRaw α.toFun ly))
  have happ : ∀ a b : List (IntVec s × R.Carrier),
      mapIntVecRaw α.toFun (a ++ b) = mapIntVecRaw α.toFun a ++ mapIntVecRaw α.toFun b := by
    intro a b; induction a with
    | nil => rfl
    | cons hd tl ih => dsimp only [List.cons_append, mapIntVecRaw]; rw [ih]
  have hterm : ∀ k₁ c₁ (b : List (IntVec s × R.Carrier)),
      mapIntVecRaw α.toFun (laurentMulTerm R k₁ c₁ b) =
        laurentMulTerm R (α.toFun k₁) c₁ (mapIntVecRaw α.toFun b) := by
    intro k₁ c₁ b; induction b with
    | nil => rfl
    | cons hd tl ih =>
      dsimp only [laurentMulTerm, mapIntVecRaw]
      rw [α.map_add, ih]
  have hraw : ∀ a b : List (IntVec s × R.Carrier),
      mapIntVecRaw α.toFun (laurentMulRaw R a b) =
        laurentMulRaw R (mapIntVecRaw α.toFun a) (mapIntVecRaw α.toFun b) := by
    intro a b; induction a with
    | nil => rfl
    | cons hd tl ih =>
      dsimp only [laurentMulRaw, mapIntVecRaw]
      rw [happ, hterm, ih]
  rw [hraw]

private theorem intVecFunToLaurent_counit (R : CommRingData) {s r : Nat}
    (α : IntVec s → IntVec r) (x : Laurent R s) :
    laurentCounit R (intVecFunToLaurent R α x) = laurentCounit R x := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    change R.add (R.mul hd.2 R.one) (laurentCounit R (intVecFunToLaurent R α (Quot.mk _ tl))) =
      R.add (R.mul hd.2 R.one) (laurentCounit R (Quot.mk _ tl))
    rw [ih]

private theorem intVecFunToLaurent_comul (R : CommRingData) {s r : Nat}
    (α : IntVec s → IntVec r) (x : Laurent R s) :
    laurentComul R (intVecFunToLaurent R α x) =
      mapTensor R (intVecFunToLaurent R α) (intVecFunToLaurent R α) (laurentComul R x) := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hstep : laurentComul R (intVecFunToLaurent R α (Quot.mk _ (hd :: tl))) =
        laurentAdd R (laurentSmul R hd.2 (tensorProd R (monomial R (α hd.1)) (monomial R (α hd.1))))
          (laurentComul R (intVecFunToLaurent R α (Quot.mk _ tl))) := by
      apply laurent_eq_of_coeff; intro m
      rw [laurentCoeff_add, laurentCoeff_smul, laurentCoeff_tensorProd,
          laurentCoeff_monomial, laurentCoeff_monomial]
      change evalCoeff R ((vecCat (α hd.1) (α hd.1), hd.2) ::
          mapIntVecRaw (fun k => vecCat k k) (mapIntVecRaw α tl)) m = _
      dsimp only [evalCoeff]
      rw [vecEqBool_vecCat]
      cases h1 : vecEqBool (α hd.1) (vecFst m) with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [ring_zero_mul, ring_mul_zero, R.zero_add]; rfl
      | true =>
        cases h2 : vecEqBool (α hd.1) (vecSnd m) with
        | false =>
          simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [ring_mul_zero, ring_mul_zero, R.zero_add]; rfl
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          rw [R.one_mul, ring_mul_one]; rfl
    rw [hstep, ih]
    change laurentAdd R
        (laurentSmul R hd.2 (tensorProd R (monomial R (α hd.1)) (monomial R (α hd.1))))
        (mapTensorRaw R (intVecFunToLaurent R α) (intVecFunToLaurent R α)
          (mapIntVecRaw (fun k => vecCat k k) tl)) =
      laurentAdd R
        (laurentSmul R hd.2
          (tensorProd R (intVecFunToLaurent R α (monomial R (vecFst (vecCat hd.1 hd.1))))
            (intVecFunToLaurent R α (monomial R (vecSnd (vecCat hd.1 hd.1))))))
        (mapTensorRaw R (intVecFunToLaurent R α) (intVecFunToLaurent R α)
          (mapIntVecRaw (fun k => vecCat k k) tl))
    rw [vecFst_vecCat, vecSnd_vecCat]; rfl

/-- Every character-lattice homomorphism `α : Z^s → Z^r` induces an `R`-Hopf homomorphism
    `R[Z^s] → R[Z^r]`. -/
private def intVecHomToHopf (R : CommRingData) {s r : Nat} (α : IntVecHom s r) :
    TorusHopfHom R s r where
  toFun := intVecFunToLaurent R α.toFun
  map_zero := rfl
  map_one := by
    change monomial R (α.toFun (vecZero s)) = monomial R (vecZero r)
    rw [intVecHom_map_zero]
  map_add := intVecFunToLaurent_add R α.toFun
  map_mul := intVecHomToHopf_mul R α
  map_smul := intVecFunToLaurent_smul R α.toFun
  map_counit := intVecFunToLaurent_counit R α.toFun
  map_comul := intVecFunToLaurent_comul R α.toFun

private theorem hopfHom_preserves_monomial_grouplike (R : CommRingData) {s r : Nat}
    (f : TorusHopfHom R s r) (m : IntVec s) :
    isGroupLike R (f.toFun (monomial R m)) := by
  refine ⟨?_, ?_⟩
  · rw [f.map_comul]
    change mapTensorRaw R f.toFun f.toFun [(vecCat m m, R.one)] =
      tensorProd R (f.toFun (monomial R m)) (f.toFun (monomial R m))
    dsimp only [mapTensorRaw]
    rw [vecFst_vecCat, vecSnd_vecCat, laurent_add_zero, laurent_one_smul]
  · rw [f.map_counit, laurentCounit_monomial]

private theorem intVecHom_ext {s r : Nat} {α β : IntVecHom s r}
    (h : ∀ m, α.toFun m = β.toFun m) : α = β := by
  cases α; cases β; congr; funext m; exact h m

private theorem torusHopfHom_ext {R : CommRingData} {s r : Nat} {f g : TorusHopfHom R s r}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem torusHopfIso_ext {R : CommRingData} {s r : Nat} {f g : TorusHopfIso R s r}
    (h1 : f.toHom = g.toHom) (h2 : f.invHom = g.invHom) : f = g := by
  cases f; cases g; congr

/-- Part (3): Every `R`-Hopf homomorphism `R[Z^s] → R[Z^r]` over an integral domain `R`
    comes from a unique character-lattice homomorphism `α : Z^s → Z^r`. -/
private theorem hopfHom_eq_intVecHom (R : IntegralDomainData) (s r : Nat)
    (f : TorusHopfHom R.toCommRingData s r) :
    ∃ α : IntVecHom s r,
      (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData α.toFun x) ∧
      (∀ β : IntVecHom s r,
        (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData β.toFun x) → β = α) := by
  have hex : ∀ m : IntVec s, ∃ k : IntVec r, f.toFun (monomial R.toCommRingData m) =
      monomial R.toCommRingData k := fun m =>
    (grouplike_iff_monomial R r (f.toFun (monomial R.toCommRingData m))).mp
      (hopfHom_preserves_monomial_grouplike R.toCommRingData f m)
  let αFun : IntVec s → IntVec r := fun m => Classical.choose (hex m)
  have hα_spec : ∀ m : IntVec s, f.toFun (monomial R.toCommRingData m) =
      monomial R.toCommRingData (αFun m) := fun m => Classical.choose_spec (hex m)
  let α : IntVecHom s r :=
    { toFun := αFun
      map_add := fun u v => by
        apply monomial_injective R
        rw [← hα_spec (vecAdd u v), ← laurentMul_monomial, f.map_mul,
            hα_spec u, hα_spec v, laurentMul_monomial] }
  have hfun : ∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData α.toFun x := by
    intro x
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => exact f.map_zero
    | cons hd tl ih =>
      change f.toFun (mkL (hd :: tl)) = intVecFunToLaurent R.toCommRingData α.toFun (mkL (hd :: tl))
      rw [laurent_cons_eq, f.map_add, f.map_smul, hα_spec hd.1,
          intVecFunToLaurent_add, intVecFunToLaurent_smul, intVecFunToLaurent_monomial]
      congr 1
  refine ⟨α, hfun, fun β hβ => ?_⟩
  apply intVecHom_ext; intro m
  apply monomial_injective R
  have h1 := hfun (monomial R.toCommRingData m)
  have h2 := hβ (monomial R.toCommRingData m)
  exact (h2.symm.trans h1)

/-! ## Section 5: Parts (4), (5a), (5b) — Unique Integral Extension and `O`-Torus Uniqueness -/

private theorem evalCoeff_mapScalarRaw {R S : CommRingData} (ι : RingHom R S) {r : Nat}
    (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff S (mapScalarRaw ι l) m = ι.toFun (evalCoeff R l m) := by
  induction l with
  | nil => exact ι.map_zero.symm
  | cons hd tl ih =>
    dsimp only [mapScalarRaw, evalCoeff]
    cases vecEqBool hd.1 m
    · exact ih
    · simp only [↓reduceIte]; rw [ih, ι.map_add]

private theorem mapScalar_injective {R S : CommRingData} (ι : RingHom R S)
    (hinj : ∀ a b, ι.toFun a = ι.toFun b → a = b) {r : Nat}
    {x y : Laurent R r} (h : mapScalar ι x = mapScalar ι y) : x = y := by
  induction x using Quot.ind with | _ lx =>
  induction y using Quot.ind with | _ ly =>
  apply Quot.sound; intro m
  have hc := congrArg (fun z => laurentCoeff S z m) h
  change evalCoeff S (mapScalarRaw ι lx) m = evalCoeff S (mapScalarRaw ι ly) m at hc
  rw [evalCoeff_mapScalarRaw, evalCoeff_mapScalarRaw] at hc
  exact hinj _ _ hc

private theorem mapScalar_intVecFunToLaurent {R S : CommRingData} (ι : RingHom R S)
    {s r : Nat} (α : IntVec s → IntVec r) (x : Laurent R s) :
    intVecFunToLaurent S α (mapScalar ι x) = mapScalar ι (intVecFunToLaurent R α x) := by
  induction x using Quot.ind with | _ l =>
  change Quot.mk _ (mapIntVecRaw α (mapScalarRaw ι l)) =
    Quot.mk _ (mapScalarRaw ι (mapIntVecRaw α l))
  have hcomm : ∀ a : List (IntVec s × R.Carrier),
      mapIntVecRaw α (mapScalarRaw ι a) = mapScalarRaw ι (mapIntVecRaw α a) := by
    intro a; induction a with
    | nil => rfl
    | cons hd tl ih => dsimp only [mapScalarRaw, mapIntVecRaw]; rw [ih]
  rw [hcomm]

/-- Part (4): Unique integral extension of `F`-Hopf homomorphisms to `O`-Hopf homomorphisms. -/
private theorem unique_integral_extension (F : FieldData) (D : DiscreteValRingData F)
    (s r : Nat) (fF : TorusHopfHom F.toCommRingData s r) :
    ∃ fO : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
      isBaseChange (valRingEmbed D) fO fF ∧
      (∀ fO' : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
        isBaseChange (valRingEmbed D) fO' fF → fO' = fO) := by
  rcases hopfHom_eq_intVecHom F.toIntegralDomainData s r fF with ⟨α, hα, _⟩
  let fO := intVecHomToHopf (ringOfIntegers D).toCommRingData α
  have hbc : isBaseChange (valRingEmbed D) fO fF := by
    intro x
    rw [hα (mapScalar (valRingEmbed D) x)]
    exact mapScalar_intVecFunToLaurent (valRingEmbed D) α.toFun x
  refine ⟨fO, hbc, fun fO' hbc' => ?_⟩
  apply torusHopfHom_ext; intro x
  apply mapScalar_injective (valRingEmbed D) (fun _ _ h => Subtype.ext h)
  rw [← hbc' x, hbc x]

/-- Composition of `R`-Hopf homomorphisms. -/
private def torusHopfComp {R : CommRingData} {r₁ r₂ r₃ : Nat}
    (g : TorusHopfHom R r₂ r₃) (f : TorusHopfHom R r₁ r₂) : TorusHopfHom R r₁ r₃ where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_smul a x := by rw [f.map_smul, g.map_smul]
  map_counit x := by rw [g.map_counit, f.map_counit]
  map_comul x := by
    rw [g.map_comul, f.map_comul]
    have hcomp : ∀ w : Laurent R (r₁ + r₁),
        mapTensor R g.toFun g.toFun (mapTensor R f.toFun f.toFun w) =
          mapTensor R (fun z => g.toFun (f.toFun z)) (fun z => g.toFun (f.toFun z)) w := by
      intro w
      induction w using Quot.ind with | _ l =>
      induction l with
      | nil =>
        change mapTensorRaw R g.toFun g.toFun [] = laurentZero R (r₃ + r₃)
        rfl
      | cons hd tl ih =>
        have hmt_add : ∀ a b : Laurent R (r₂ + r₂),
            mapTensor R g.toFun g.toFun (laurentAdd R a b) =
              laurentAdd R (mapTensor R g.toFun g.toFun a) (mapTensor R g.toFun g.toFun b) := by
          intro a b
          induction a using Quot.ind with | _ la =>
          induction b using Quot.ind with | _ lb =>
          change mapTensorRaw R g.toFun g.toFun (la ++ lb) =
            laurentAdd R (mapTensorRaw R g.toFun g.toFun la) (mapTensorRaw R g.toFun g.toFun lb)
          induction la with
          | nil => exact (laurent_zero_add R _).symm
          | cons p ps ihp =>
            dsimp only [List.cons_append, mapTensorRaw]
            rw [ihp]
            apply laurent_eq_of_coeff; intro m
            rw [laurentCoeff_add, laurentCoeff_add, laurentCoeff_add, laurentCoeff_add, R.add_assoc]
        have hmt_smul : ∀ c (a : Laurent R (r₂ + r₂)),
            mapTensor R g.toFun g.toFun (laurentSmul R c a) =
              laurentSmul R c (mapTensor R g.toFun g.toFun a) := by
          intro c a
          induction a using Quot.ind with | _ la =>
          change mapTensorRaw R g.toFun g.toFun (laurentSmulRaw R c la) =
            laurentSmul R c (mapTensorRaw R g.toFun g.toFun la)
          induction la with
          | nil =>
            apply laurent_eq_of_coeff; intro m
            dsimp only [laurentSmulRaw, mapTensorRaw]
            rw [laurentCoeff_smul, laurentCoeff_zero, ring_mul_zero]
          | cons p ps ihp =>
            dsimp only [laurentSmulRaw, mapTensorRaw]
            rw [ihp]
            apply laurent_eq_of_coeff; intro m
            simp only [laurentCoeff_add, laurentCoeff_smul]
            rw [R.left_distrib, R.mul_assoc]
        have hmt_tensor : ∀ a b : Laurent R r₂,
            mapTensor R g.toFun g.toFun (tensorProd R a b) =
              tensorProd R (g.toFun a) (g.toFun b) := by
          intro a b
          induction a using Quot.ind with | _ la =>
          induction b using Quot.ind with | _ lb =>
          have hmt_term : ∀ k₁ c₁ (lb' : List (IntVec r₂ × R.Carrier)),
              mapTensor R g.toFun g.toFun (mkL (tensorProdTerm R k₁ c₁ lb')) =
                tensorProd R (laurentSmul R c₁ (g.toFun (monomial R k₁)))
                  (g.toFun (mkL lb')) := by
            intro k₁ c₁ lb'
            induction lb' with
            | nil =>
              rw [show (mkL ([] : List (IntVec r₂ × R.Carrier))) = laurentZero R r₂ from rfl,
                  g.map_zero]
              apply laurent_eq_of_coeff; intro m
              rw [laurentCoeff_tensorProd, laurentCoeff_zero, ring_mul_zero]; rfl
            | cons p ps ihp =>
              change laurentAdd R
                  (laurentSmul R (R.mul c₁ p.2)
                    (tensorProd R (g.toFun (monomial R (vecFst (vecCat k₁ p.1))))
                      (g.toFun (monomial R (vecSnd (vecCat k₁ p.1))))))
                  (mapTensor R g.toFun g.toFun (mkL (tensorProdTerm R k₁ c₁ ps))) =
                tensorProd R (laurentSmul R c₁ (g.toFun (monomial R k₁))) (g.toFun (mkL (p :: ps)))
              rw [vecFst_vecCat, vecSnd_vecCat, ihp, laurent_cons_eq, g.map_add, g.map_smul]
              apply laurent_eq_of_coeff; intro m
              simp only [laurentCoeff_add, laurentCoeff_smul, laurentCoeff_tensorProd]
              rw [R.left_distrib]
              congr 1
              · let A := laurentCoeff R (g.toFun (monomial R k₁)) (vecFst m)
                let B := laurentCoeff R (g.toFun (monomial R p.1)) (vecSnd m)
                calc R.mul (R.mul c₁ p.2) (R.mul A B)
                    = R.mul c₁ (R.mul p.2 (R.mul A B)) := R.mul_assoc _ _ _
                  _ = R.mul c₁ (R.mul (R.mul p.2 A) B) := by rw [R.mul_assoc]
                  _ = R.mul c₁ (R.mul (R.mul A p.2) B) := by rw [R.mul_comm p.2 A]
                  _ = R.mul c₁ (R.mul A (R.mul p.2 B)) := by rw [R.mul_assoc]
                  _ = R.mul (R.mul c₁ A) (R.mul p.2 B) := (R.mul_assoc _ _ _).symm
          induction la with
          | nil =>
            change mapTensor R g.toFun g.toFun (laurentZero R (r₂ + r₂)) =
              tensorProd R (g.toFun (laurentZero R r₂)) (g.toFun (mkL lb))
            rw [g.map_zero]
            apply laurent_eq_of_coeff; intro m
            rw [laurentCoeff_tensorProd, laurentCoeff_zero, ring_zero_mul]; rfl
          | cons q qs ihq =>
            have htp : mkL (tensorProdRaw R (q :: qs) lb) =
                laurentAdd R (mkL (tensorProdTerm R q.1 q.2 lb))
                  (tensorProd R (mkL qs) (mkL lb)) := rfl
            change mapTensor R g.toFun g.toFun (mkL (tensorProdRaw R (q :: qs) lb)) =
              tensorProd R (g.toFun (mkL (q :: qs))) (g.toFun (mkL lb))
            have ihq' : mapTensor R g.toFun g.toFun (tensorProd R (mkL qs) (mkL lb)) =
                tensorProd R (g.toFun (mkL qs)) (g.toFun (mkL lb)) := ihq
            rw [htp, hmt_add, hmt_term, ihq', laurent_cons_eq, g.map_add, g.map_smul]
            apply laurent_eq_of_coeff; intro m
            simp only [laurentCoeff_add, laurentCoeff_tensorProd, laurentCoeff_smul]
            rw [ring_right_distrib]
        change mapTensor R g.toFun g.toFun
            (laurentAdd R
              (laurentSmul R hd.2 (tensorProd R (f.toFun (monomial R (vecFst hd.1)))
                (f.toFun (monomial R (vecSnd hd.1)))))
              (mapTensor R f.toFun f.toFun (Quot.mk _ tl))) = _
        rw [hmt_add, hmt_smul, hmt_tensor, ih]
        rfl
    exact hcomp (laurentComul R x)

/-- Part (5a): Subalgebra uniqueness of `O[Z^r]` inside `F[Z^r]`. -/
private theorem subalgebra_uniqueness (F : FieldData) (D : DiscreteValRingData F)
    (r' r : Nat) (φ : TorusHopfIso F.toCommRingData r' r) (x : Laurent F.toCommRingData r) :
    (∃ y : Laurent (ringOfIntegers D).toCommRingData r',
      φ.toHom.toFun (mapScalar (valRingEmbed D) y) = x) ↔
    (∃ z : Laurent (ringOfIntegers D).toCommRingData r,
      mapScalar (valRingEmbed D) z = x) := by
  rcases unique_integral_extension F D r' r φ.toHom with ⟨fO, hfO, _⟩
  rcases unique_integral_extension F D r r' φ.invHom with ⟨gO, hgO, _⟩
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fO.toFun y, (hfO y).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨gO.toFun z, ?_⟩
    rw [← hgO z, φ.right_inv]

/-- Part (5b): Categorical uniqueness of `O`-torus structures on `T = (G_m,F)^r`. -/
private theorem categorical_uniqueness (F : FieldData) (D : DiscreteValRingData F)
    (r₁ r₂ r : Nat)
    (φ₁ : TorusHopfIso F.toCommRingData r₁ r)
    (φ₂ : TorusHopfIso F.toCommRingData r₂ r) :
    ∃ ψ : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
      (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
        φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ.toHom.toFun y)) =
          φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) ∧
      (∀ ψ' : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
        (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
          φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ'.toHom.toFun y)) =
            φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) →
        ψ' = ψ) := by
  let comp12 := torusHopfComp φ₂.invHom φ₁.toHom
  let comp21 := torusHopfComp φ₁.invHom φ₂.toHom
  rcases unique_integral_extension F D r₁ r₂ comp12 with ⟨ψTo, hψTo, _⟩
  rcases unique_integral_extension F D r₂ r₁ comp21 with ⟨ψInv, hψInv, _⟩
  have hleft : ∀ x, ψInv.toFun (ψTo.toFun x) = x := by
    intro x
    apply mapScalar_injective (valRingEmbed D) (fun _ _ h => Subtype.ext h)
    rw [← hψInv (ψTo.toFun x), ← hψTo x]
    dsimp only [comp21, comp12, torusHopfComp]
    rw [φ₂.right_inv, φ₁.left_inv]
  have hright : ∀ y, ψTo.toFun (ψInv.toFun y) = y := by
    intro y
    apply mapScalar_injective (valRingEmbed D) (fun _ _ h => Subtype.ext h)
    rw [← hψTo (ψInv.toFun y), ← hψInv y]
    dsimp only [comp12, comp21, torusHopfComp]
    rw [φ₁.right_inv, φ₂.left_inv]
  let ψ : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂ :=
    { toHom := ψTo
      invHom := ψInv
      left_inv := hleft
      right_inv := hright }
  have hcompat : ∀ y, φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ.toHom.toFun y)) =
      φ₁.toHom.toFun (mapScalar (valRingEmbed D) y) := by
    intro y
    dsimp only [ψ]
    rw [← hψTo y]
    dsimp only [comp12, torusHopfComp]
    exact φ₂.right_inv _
  refine ⟨ψ, hcompat, fun ψ' hcompat' => ?_⟩
  have hto : ψ'.toHom = ψ.toHom := by
    apply torusHopfHom_ext; intro y
    apply mapScalar_injective (valRingEmbed D) (fun _ _ h => Subtype.ext h)
    have h1 := congrArg φ₂.invHom.toFun (hcompat' y)
    have h2 := congrArg φ₂.invHom.toFun (hcompat y)
    rw [φ₂.left_inv] at h1 h2
    exact h1.trans h2.symm
  have hinv : ψ'.invHom = ψ.invHom := by
    apply torusHopfHom_ext; intro z
    have h1 : ψ'.invHom.toFun (ψ.toHom.toFun (ψ.invHom.toFun z)) =
        ψ'.invHom.toFun z := by rw [ψ.right_inv]
    rw [← hto, ψ'.left_inv] at h1
    exact h1.symm
  exact torusHopfIso_ext hto hinv

/-! ## Section 6: Part (6) — Unique Maximal Bounded Subgroup `T(O) = (O^×)^r` -/

private def torusPointPow {F : FieldData} {r : Nat} (x : TorusPoints F r) :
    Nat → TorusPoints F r
  | 0 => fun _ => ⟨F.one, F.one_ne_zero⟩
  | n + 1 => fun i =>
    ⟨F.mul (x i).1 ((torusPointPow x n) i).1,
      fun h => (F.mul_eq_zero _ _ h).elim (x i).2 ((torusPointPow x n) i).2⟩

private theorem torusPointPow_mem {F : FieldData} {r : Nat} (H : TorusSubgroup F r)
    (x : TorusPoints F r) (hx : H.mem x) : ∀ n : Nat, H.mem (torusPointPow x n) := by
  intro n
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem x (torusPointPow x n) hx ih

private theorem val_torusPointPow {F : FieldData} (D : DiscreteValRingData F) {r : Nat}
    (x : TorusPoints F r) (i : Fin r) (k : Int) (hxi : D.val (x i).1 = some k) :
    ∀ n : Nat, D.val ((torusPointPow x n) i).1 = some ((n : Int) * k) := by
  intro n
  induction n with
  | zero =>
    dsimp only [torusPointPow]
    rw [D.val_one]; congr 1; omega
  | succ n ih =>
    dsimp only [torusPointPow]
    rw [D.val_mul, hxi, ih]; dsimp only [optIntAdd]; congr 1
    rw [Int.natCast_add, Int.add_mul]; change k + (n : Int) * k = (n : Int) * k + 1 * k; rw [Int.one_mul]; omega

/-- Part (6): `T(O) = (O^×)^r` is the unique maximal bounded subgroup of `T(F) = (F^×)^r`. -/
private theorem maximal_bounded_subgroup (F : FieldData) (D : DiscreteValRingData F) (r : Nat) :
    isBoundedSubgroup D (integralPointsSubgroup D r) ∧
    ∀ H : TorusSubgroup F r, isBoundedSubgroup D H →
      ∀ x : TorusPoints F r, H.mem x → (integralPointsSubgroup D r).mem x := by
  refine ⟨⟨0, fun x hx i => ⟨0, hx i, by omega, by omega⟩⟩, ?_⟩
  intro H ⟨B, hB⟩ x hx i
  cases hxi : D.val (x i).1 with
  | none => exact False.elim ((x i).2 ((D.val_eq_none_iff _).mp hxi))
  | some k =>
    let n : Nat := Int.toNat (max B (-B)) + 1
    have hn_gt : B < (n : Int) ∧ -B < (n : Int) := by omega
    have hpow_mem : H.mem (torusPointPow x n) := torusPointPow_mem H x hx n
    have hpow_val : D.val ((torusPointPow x n) i).1 = some ((n : Int) * k) :=
      val_torusPointPow D x i k hxi n
    rcases hB (torusPointPow x n) hpow_mem i with ⟨k', hk', hge, hle⟩
    rw [hpow_val] at hk'
    injection hk' with hkeq
    have hk0 : k = 0 := by
      by_cases hpos : 1 ≤ k
      · have h1 : (n : Int) ≤ (n : Int) * k := by
          calc (n : Int) = (n : Int) * 1 := (Int.mul_one _).symm
            _ ≤ (n : Int) * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
        omega
      · by_cases hneg : k ≤ -1
        · have h1 : (n : Int) * k ≤ -(n : Int) := by
            have h2 : (n : Int) * (-k) ≥ (n : Int) * 1 :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_neg, Int.mul_one] at h2; omega
          omega
        · omega
    rw [hk0]

/-! ## Section 7: Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_208148.main :=
  ⟨ringOfIntegers_frac_field,
   grouplike_iff_monomial,
   hopfHom_eq_intVecHom,
   unique_integral_extension,
   subalgebra_uniqueness,
   categorical_uniqueness,
   maximal_bounded_subgroup⟩

end OMA.S_mo_208148

theorem OMA.solution : type_of% @OMA.S_mo_208148.main := OMA.S_mo_208148.main_proof
