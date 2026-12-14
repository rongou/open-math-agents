import OMAStatements.S_mo_337751
import Mathlib

open OMA.S_mo_337751 Matrix

namespace OMA.P_mo_337751

variable {n : ℕ}
abbrev SL (n : ℕ) := SpecialLinearGroup (Fin n) ℤ
abbrev first (h : 2 ≤ n) : Fin n := ⟨0, by omega⟩
abbrev last (h : 2 ≤ n) : Fin n := ⟨n-1, by omega⟩
lemma fl (h : 2 ≤ n) : first h < last h := by
  change 0 < n - 1
  omega
lemma nefl (h : 2 ≤ n) : first h ≠ last h := ne_of_lt (fl h)
lemma upperElem (p q : Fin n) (hpq : p < q) (m : ℤ) :
    IsUpperUni (elemSL p q (ne_of_lt hpq) m) := by
  constructor
  · intro i
    change (1 + Matrix.single p q m) i i = 1
    simp [Matrix.add_apply, Matrix.single_apply, hpq.ne]
    aesop
  · intro i j hij
    change (1 + Matrix.single p q m) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne hij.ne.symm, zero_add]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge hpq.le) hij
lemma commuteSingle (A : SL n) (hA : InCenterU A) (p q : Fin n) (h : p < q) :
    Commute (Matrix.single p q (1 : ℤ)) A.1 := by
  have he := congrArg Subtype.val (hA.2 (elemSL p q h.ne 1) (upperElem p q h 1))
  change A.1 * (1 + Matrix.single p q 1) = (1 + Matrix.single p q 1) * A.1 at he
  simp only [mul_add, add_mul, mul_one, one_mul, add_right_inj] at he
  exact he.symm
lemma cornerCenter (h : 2 ≤ n) (m : ℤ) : InCenterU (cornerSL h m) := by
  refine ⟨upperElem (first h) (last h) (fl h) m, ?_⟩
  intro B hB
  apply Subtype.ext
  change (1 + Matrix.single (first h) (last h) m) * B.1 =
    B.1 * (1 + Matrix.single (first h) (last h) m)
  simp only [add_mul, mul_add, one_mul, mul_one, add_right_inj]
  ext i j
  by_cases hi : i = first h <;> by_cases hj : j = last h
  · subst i; subst j; simp [hB.1]
  · subst i
    have hj' : j < last h := by
      change j.val < n-1
      have := j.isLt
      have hh : j.val ≠ n-1 := fun e => hj (Fin.ext e)
      omega
    simp [hj, hB.2 _ _ hj']
  · subst j
    have hi' : first h < i := by
      change 0 < i.val
      have hh : i.val ≠ 0 := fun e => hi (Fin.ext e)
      omega
    simp [hi, hB.2 _ _ hi']
  · simp [hi, hj]
lemma centerIff (h : 2 ≤ n) (A : SL n) :
    InCenterU A ↔ ∃ m : ℤ, A = cornerSL h m := by
  refine ⟨?_, ?_⟩
  · intro hA
    refine ⟨A.1 (first h) (last h), Subtype.ext (Matrix.ext fun i j => ?_)⟩
    change A.1 i j = (1 + Matrix.single (first h) (last h) (A.1 (first h) (last h))) i j
    by_cases hij : i = j
    · subst j
      have hd : A.1 i i = 1 := hA.1.1 i
      have hne : ¬ (first h = i ∧ last h = i) :=
        fun ⟨e,f⟩ => nefl h (e.trans f.symm)
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, if_neg hne, add_zero]
      exact hd
    · rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
      by_cases hi : i = first h
      · by_cases hj : j = last h
        · subst i; subst j; simp
        · have hne : ¬ (first h = i ∧ last h = j) := fun e => hj e.2.symm
          simp only [Matrix.single_apply, if_neg hne]
          have hj' : j < last h := by
            change j.val < n-1
            have hh : j.val ≠ n-1 := fun e => hj (Fin.ext e)
            have := j.isLt
            omega
          exact Matrix.col_eq_zero_of_commute_single (commuteSingle A hA _ _ hj') hij
      · have hne : ¬ (first h = i ∧ last h = j) := fun e => hi e.1.symm
        simp only [Matrix.single_apply, if_neg hne]
        have hi' : first h < i := by
          change 0 < i.val
          have hh : i.val ≠ 0 := fun e => hi (Fin.ext e)
          omega
        exact Matrix.row_eq_zero_of_commute_single (commuteSingle A hA _ _ hi') (Ne.symm hij)
  · rintro ⟨m, rfl⟩
    exact cornerCenter h m

lemma cZero (h : 2 ≤ n) : cornerSL h 0 = 1 :=
  Subtype.ext (by change 1 + Matrix.single (first h) (last h) 0 = 1; simp)
lemma cAdd (h : 2 ≤ n) (m k : ℤ) : cornerSL h m * cornerSL h k = cornerSL h (m + k) := by
  apply Subtype.ext
  change (1 + Matrix.single (first h) (last h) m) * (1 + Matrix.single (first h) (last h) k) =
    1 + Matrix.single (first h) (last h) (m+k)
  simp [mul_add, add_mul, (nefl h).symm, Matrix.single_add, add_assoc]
lemma cInj (h : 2 ≤ n) : Function.Injective (cornerSL h) := by
  intro m k e
  have he := congrArg (fun A : SL n => A.1 (first h) (last h)) e
  change (1 + Matrix.single (first h) (last h) m) (first h) (last h) =
    (1 + Matrix.single (first h) (last h) k) (first h) (last h) at he
  simpa [Matrix.add_apply, Matrix.one_apply, nefl] using he
lemma cPow (h : 2 ≤ n) (m k : ℤ) : (cornerSL h m)^k = cornerSL h (m*k) := by
  let f : Multiplicative ℤ →* SL n :=
    { toFun := fun x => cornerSL h x.toAdd
      map_one' := cZero h
      map_mul' := fun m k => (cAdd h m.toAdd k.toAdd).symm }
  have hf := map_zpow f (Multiplicative.ofAdd m) k
  change cornerSL h ((Multiplicative.ofAdd m ^ k).toAdd) = (cornerSL h m)^k at hf
  rw [Int.toAdd_zpow] at hf
  exact hf.symm

lemma generator (h : 2 ≤ n) (A : SL n) :
    (InCenterU A ∧ ∀ B : SL n, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
    (A = cornerSL h 1 ∨ A = cornerSL h (-1)) := by
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨m, rfl⟩ := (centerIff h A).mp hc
    obtain ⟨k, hk⟩ := hp _ (cornerCenter h 1)
    rw [cPow] at hk
    have hm := Int.eq_one_or_neg_one_of_mul_eq_one (cInj h hk.symm)
    rcases hm with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    all_goals
      refine ⟨cornerCenter h _, fun B hb => ?_⟩
      obtain ⟨m, rfl⟩ := (centerIff h B).mp hb
    · exact ⟨m, by rw [cPow, one_mul]⟩
    · exact ⟨-m, by rw [cPow]; congr 1; ring⟩

lemma commutator (p q r : Fin n) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (m : ℤ) :
    elemSL p q hpq 1 * elemSL q r hqr m * (elemSL p q hpq 1)⁻¹ *
      (elemSL q r hqr m)⁻¹ = elemSL p r hpr m := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (1 + Matrix.single p q 1) * (1 + Matrix.single q r m) =
    (1 + Matrix.single p r m) * (1 + Matrix.single q r m) * (1 + Matrix.single p q 1)
  simp [mul_add, add_mul, hpq, hpq.symm, hqr, hqr.symm, hpr, hpr.symm]
  abel

lemma wMat (h : 2 ≤ n) :
    (weylTheta h).1 = 1 + Matrix.single (first h) (last h) 1 +
      Matrix.single (last h) (first h) (-1) + Matrix.single (first h) (first h) (-1) +
      Matrix.single (last h) (last h) (-1) := by
  change (1 + Matrix.single (first h) (last h) 1) * (1 + Matrix.single (last h) (first h) (-1)) *
    (1 + Matrix.single (first h) (last h) 1) = _
  simp [add_mul, mul_add, nefl h, (nefl h).symm, ← Matrix.single_neg]
  abel
lemma wConj (h : 2 ≤ n) (m : ℤ) :
    weylTheta h * cornerSL h m * (weylTheta h)⁻¹ = oppCornerSL h (-m) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (weylTheta h).1 * (1 + Matrix.single (first h) (last h) m) =
    (1 + Matrix.single (last h) (first h) (-m)) * (weylTheta h).1
  rw [wMat]
  simp [add_mul, mul_add, nefl h, (nefl h).symm, ← Matrix.single_neg]
  abel
lemma wFour (h : 2 ≤ n) : (weylTheta h)^4 = 1 := by
  have hs : (weylTheta h * weylTheta h).1 =
      1 + Matrix.single (first h) (first h) (-2) + Matrix.single (last h) (last h) (-2) := by
    change (weylTheta h).1 * (weylTheta h).1 = _
    rw [wMat]
    simp [add_mul, mul_add, nefl h, (nefl h).symm, ← Matrix.single_neg]
    ext i j
    simp [Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [show (4 : ℕ) = 2+2 by decide, pow_add, pow_two]
  apply Subtype.ext
  change (weylTheta h * weylTheta h).1 * (weylTheta h * weylTheta h).1 = 1
  rw [hs]
  simp [add_mul, mul_add, nefl h, (nefl h).symm]
  ext i j
  simp [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

lemma upperRight (h : 2 ≤ n) (A : SL n) (ha : IsUpperUni A) (m : ℤ) :
    IsUpperUni (A * cornerSL h m) := by
  constructor
  · intro i
    change (A.1 * (1 + Matrix.single (first h) (last h) m)) i i = 1
    rw [mul_add, mul_one, Matrix.add_apply, ha.1]
    by_cases hi : i = last h
    · subst i; simp [ha.2 _ _ (fl h)]
    · simp [hi]
  · intro i j hij
    change (A.1 * (1 + Matrix.single (first h) (last h) m)) i j = 0
    rw [mul_add, mul_one, Matrix.add_apply, ha.2 _ _ hij]
    have hj : j ≠ last h := by
      intro e
      subst j
      have := i.isLt
      change n-1 < i.val at hij
      omega
    simp [hj]
end OMA.P_mo_337751

open OMA.P_mo_337751

theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨fun n h A => centerIff h A, fun n h => ⟨cZero h, cAdd h, cInj h, generator h⟩,
    ?_, fun n h => ⟨wConj h, wFour h⟩, ?_, ?_⟩
  · intro n hn k hk0 hkn m
    have h : 2 ≤ n := by omega
    exact commutator (first h) k (last h)
      (fun e => by have := congrArg Fin.val e; change 0 = k.val at this; omega)
      (fun e => by have := congrArg Fin.val e; change k.val = n-1 at this; omega) (nefl h) m
  · intro n h g m hg
    obtain ⟨L,D,U,hL,hD,hU,rfl⟩ := hg
    exact ⟨L,D,U * cornerSL h m,hL,hD,upperRight h U hU m,mul_assoc _ _ _⟩
  · intro n h i j
    constructor
    · rintro ⟨_, hj, hi⟩
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · have hh := hi (first h)
        change ¬ 0 < i.val at hh
        change i.val = 0
        omega
      · have hh := hj (last h)
        change ¬ j.val < n-1 at hh
        change j.val = n-1
        have := j.isLt
        omega
    · rintro ⟨rfl,rfl⟩
      refine ⟨fl h, fun k hk => ?_, fun k hk => ?_⟩
      · change n-1 < k.val at hk
        have := k.isLt
        omega
      · change k.val < 0 at hk
        omega
