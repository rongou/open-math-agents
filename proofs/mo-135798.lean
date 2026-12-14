import OMAStatements.S_mo_135798

/-!
# Proof of MO 135798 (Zero is effective on smooth complete varieties and Kleiman closure gap)

Self-contained proof (zero extra imports beyond `OMAStatements.S_mo_135798`) of all
five conjuncts of `OMA.S_mo_135798.main`:
- `part1`: Functoriality of list sums along `AbHom`, rational -> algebraic ->
  numerical effectiveness chain, and strict-positivity obstruction.
- `part2`: Constructive `Int`-level Kleiman closure theorem (`IsNef` extends to
  `InClosedCone`) and obstruction of Kleiman ampleness by a nonzero line in the
  closed effective cone.
- `part3a`: Concrete Hironaka witness (`hironakaSystem`) with two distinct
  nonzero irreducible curves in `Z` summing to `0`.
- `part3b`: Concrete Kleiman-gap non-projective witness (`kleimanGapSystem`)
  with curves `(n + 1, 1)` and `(-(n + 1), 1)`: zero is not effective even
  numerically, yet `(1, 0)` and `(-1, 0)` lie in the closed effective cone.
- `part3c`: Concrete projective witness (`projSystem`, modeling `P^1 x P^1`)
  where `(1, 1)` is both Kleiman-ample and strictly positive, and zero is not
  effective.
-/

namespace OMA.S_mo_135798

/-! ## Helper Lemmas for Part 1 -/

private theorem abHom_listSum (G H : AbGroup) (φ : AbHom G H) {α : Type}
    (f : α → G.carrier) :
    ∀ L : List α, φ.fn (listSum G f L) = listSum H (fun x => φ.fn (f x)) L
  | [] => φ.map_zero
  | a :: rest => by
      simp only [listSum]
      rw [φ.map_add, abHom_listSum G H φ f rest]

private theorem interDeg_listSum (S : CycleEquivSystem) (D : S.DivisorClass) :
    ∀ L : List S.IrrSubvar,
      S.interDeg D (listSum S.numGroup (classNum S) L) =
        L.foldr (fun V acc => S.interDeg D (classNum S V) + acc) 0
  | [] => S.interDeg_zero D
  | V :: rest => by
      simp only [listSum, List.foldr]
      rw [S.interDeg_add, interDeg_listSum S D rest]

private theorem foldr_pos (S : CycleEquivSystem) (D : S.DivisorClass)
    (hPos : IsStrictlyPositive S D) :
    ∀ L : List S.IrrSubvar, L ≠ [] →
      0 < L.foldr (fun V acc => S.interDeg D (classNum S V) + acc) 0
  | [], hNe => False.elim (hNe rfl)
  | [V], _ => by
      simp only [List.foldr, Int.add_zero]
      exact hPos V
  | V :: W :: rest, _ => by
      have h1 : 0 < S.interDeg D (classNum S V) := hPos V
      have h2 : 0 < (W :: rest).foldr (fun X acc => S.interDeg D (classNum S X) + acc) 0 :=
        foldr_pos S D hPos (W :: rest) (by intro h; cases h)
      change 0 < S.interDeg D (classNum S V) +
        (W :: rest).foldr (fun X acc => S.interDeg D (classNum S X) + acc) 0
      exact Int.add_pos h1 h2

private theorem part1 (S : CycleEquivSystem) :
    (ZeroRatEffective S → ZeroAlgEffective S) ∧
    (ZeroAlgEffective S → ZeroNumEffective S) ∧
    ((∃ D : S.DivisorClass, IsStrictlyPositive S D) →
      ¬ ZeroNumEffective S ∧ ¬ ZeroAlgEffective S ∧ ¬ ZeroRatEffective S) := by
  have hRatAlg : ZeroRatEffective S → ZeroAlgEffective S := by
    rintro ⟨L, hNe, hSum⟩
    refine ⟨L, hNe, ?_⟩
    have hEq := abHom_listSum S.ratGroup S.algGroup S.ratToAlg S.classRat L
    rw [hSum, S.ratToAlg.map_zero] at hEq
    exact hEq.symm
  have hAlgNum : ZeroAlgEffective S → ZeroNumEffective S := by
    rintro ⟨L, hNe, hSum⟩
    refine ⟨L, hNe, ?_⟩
    have hEq := abHom_listSum S.algGroup S.numGroup S.algToNum (classAlg S) L
    rw [hSum, S.algToNum.map_zero] at hEq
    exact hEq.symm
  refine ⟨hRatAlg, hAlgNum, ?_⟩
  rintro ⟨D, hPos⟩
  have hNotNum : ¬ ZeroNumEffective S := by
    rintro ⟨L, hNe, hSum⟩
    have hDeg := interDeg_listSum S D L
    rw [hSum, S.interDeg_zero D] at hDeg
    have hGt := foldr_pos S D hPos L hNe
    omega
  exact ⟨hNotNum, fun hA => hNotNum (hAlgNum hA), fun hR => hNotNum (hAlgNum (hRatAlg hR))⟩

/-! ## Helper Lemmas for Part 2 (Kleiman Closure Criterion) -/

private theorem nef_listSum (S : Z2CycleSystem) (D : Int × Int) (hNef : IsNef S D) :
    ∀ L : List S.IrrSubvar,
      0 ≤ z2Dot D (listSum z2Group (classNum (toCycleSystem S)) L)
  | [] => by
      change 0 ≤ D.1 * 0 + D.2 * 0
      omega
  | V :: rest => by
      have hV : 0 ≤ z2Dot D (classNum (toCycleSystem S) V) := hNef V
      have hRest := nef_listSum S D hNef rest
      have hAdd : z2Dot D (z2Group.add (classNum (toCycleSystem S) V)
          (listSum z2Group (classNum (toCycleSystem S)) rest)) =
          z2Dot D (classNum (toCycleSystem S) V) +
          z2Dot D (listSum z2Group (classNum (toCycleSystem S)) rest) :=
        (toCycleSystem S).interDeg_add D
          (classNum (toCycleSystem S) V)
          (listSum z2Group (classNum (toCycleSystem S)) rest)
      change 0 ≤ z2Dot D (z2Group.add (classNum (toCycleSystem S) V)
        (listSum z2Group (classNum (toCycleSystem S)) rest))
      rw [hAdd]
      exact Int.add_nonneg hV hRest

private theorem int_le_natAbs (x : Int) : x ≤ (Int.natAbs x : Int) := by
  cases x with
  | ofNat n =>
      change (n : Int) ≤ (n : Int)
      exact Int.le_refl _
  | negSucc n =>
      change Int.negSucc n ≤ ((n + 1 : Nat) : Int)
      omega

private theorem mul_le_natAbs_mul (a d : Int) (m : Nat) (h : Int.natAbs d ≤ m) :
    a * d ≤ ((Int.natAbs a * m : Nat) : Int) := by
  have h1 : a * d ≤ (Int.natAbs (a * d) : Int) := int_le_natAbs (a * d)
  have h2 : Int.natAbs (a * d) = Int.natAbs a * Int.natAbs d := Int.natAbs_mul a d
  have h3 : Int.natAbs a * Int.natAbs d ≤ Int.natAbs a * m := Nat.mul_le_mul_left _ h
  have h4 : (Int.natAbs (a * d) : Int) ≤ ((Int.natAbs a * m : Nat) : Int) := by
    rw [h2]
    exact Int.ofNat_le.mpr h3
  exact Int.le_trans h1 h4

private theorem nef_on_closed_cone (S : Z2CycleSystem) (D u : Int × Int)
    (hNef : IsNef S D) (hClos : InClosedCone S u) :
    0 ≤ z2Dot D u := by
  if hNonNeg : 0 ≤ z2Dot D u then
    exact hNonNeg
  else
    exfalso
    have hNeg : z2Dot D u ≤ -1 := by omega
    let N : Nat := Int.natAbs D.1 + Int.natAbs D.2 + 1
    have hN : 1 ≤ N := by omega
    rcases hClos N hN with ⟨L, m, _, hm, h1, h2⟩
    let c := listSum z2Group (classNum (toCycleSystem S)) L
    have hc : 0 ≤ z2Dot D c := nef_listSum S D hNef L
    let d1 : Int := (N : Int) * c.1 - (N : Int) * (m : Int) * u.1
    let d2 : Int := (N : Int) * c.2 - (N : Int) * (m : Int) * u.2
    have hB1 : D.1 * d1 ≤ ((Int.natAbs D.1 * m : Nat) : Int) :=
      mul_le_natAbs_mul D.1 d1 m h1
    have hB2 : D.2 * d2 ≤ ((Int.natAbs D.2 * m : Nat) : Int) :=
      mul_le_natAbs_mul D.2 d2 m h2
    have hIdent : (N : Int) * z2Dot D c - (N : Int) * (m : Int) * z2Dot D u =
        D.1 * d1 + D.2 * d2 := by
      dsimp only [z2Dot, d1, d2]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have e1 : (N : Int) * (D.1 * c.1) = D.1 * ((N : Int) * c.1) := by
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) D.1, Int.mul_assoc]
      have e2 : (N : Int) * (D.2 * c.2) = D.2 * ((N : Int) * c.2) := by
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) D.2, Int.mul_assoc]
      have e3 : (N : Int) * (m : Int) * (D.1 * u.1) = D.1 * ((N : Int) * (m : Int) * u.1) := by
        rw [← Int.mul_assoc ((N : Int) * (m : Int)), Int.mul_comm ((N : Int) * (m : Int)) D.1, Int.mul_assoc]
      have e4 : (N : Int) * (m : Int) * (D.2 * u.2) = D.2 * ((N : Int) * (m : Int) * u.2) := by
        rw [← Int.mul_assoc ((N : Int) * (m : Int)), Int.mul_comm ((N : Int) * (m : Int)) D.2, Int.mul_assoc]
      omega
    have hUpper : (N : Int) * z2Dot D c - (N : Int) * (m : Int) * z2Dot D u ≤
        ((Int.natAbs D.1 * m : Nat) : Int) + ((Int.natAbs D.2 * m : Nat) : Int) := by
      rw [hIdent]
      exact Int.add_le_add hB1 hB2
    have hNc : 0 ≤ (N : Int) * z2Dot D c :=
      Int.mul_nonneg (Int.natCast_nonneg N) hc
    have hNmPos : (0 : Int) < (N : Int) * (m : Int) := by
      have hN' : (0 : Int) < (N : Int) := by omega
      have hm' : (0 : Int) < (m : Int) := by omega
      exact Int.mul_pos hN' hm'
    have hLower : (N : Int) * (m : Int) ≤ -((N : Int) * (m : Int) * z2Dot D u) := by
      have hStep : (N : Int) * (m : Int) * z2Dot D u ≤ (N : Int) * (m : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hNeg (Int.le_of_lt hNmPos)
      omega
    have hExpand : (N : Int) * (m : Int) =
        ((Int.natAbs D.1 * m : Nat) : Int) + ((Int.natAbs D.2 * m : Nat) : Int) + (m : Int) := by
      have hNat : N * m = Int.natAbs D.1 * m + Int.natAbs D.2 * m + m := by
        dsimp only [N]
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hCast : ((N * m : Nat) : Int) =
          ((Int.natAbs D.1 * m + Int.natAbs D.2 * m + m : Nat) : Int) := by
        rw [hNat]
      simp only [Int.natCast_mul, Int.natCast_add] at hCast
      exact hCast
    omega

private theorem part2 (S : Z2CycleSystem) :
    (∀ D u, IsNef S D → InClosedCone S u → 0 ≤ z2Dot D u) ∧
    (∀ u : Int × Int, u ≠ (0, 0) → InClosedCone S u → InClosedCone S (-u.1, -u.2) →
      (∀ D, IsNef S D → z2Dot D u = 0) ∧ ¬ ∃ D, IsKleimanAmple S D) := by
  refine ⟨fun D u hNef hClos => nef_on_closed_cone S D u hNef hClos, ?_⟩
  intro u huNe huIn hNegIn
  have hZero : ∀ D, IsNef S D → z2Dot D u = 0 := by
    intro D hNef
    have hPos : 0 ≤ z2Dot D u := nef_on_closed_cone S D u hNef huIn
    have hNeg : 0 ≤ z2Dot D (-u.1, -u.2) := nef_on_closed_cone S D (-u.1, -u.2) hNef hNegIn
    have hSym : z2Dot D (-u.1, -u.2) = -(z2Dot D u) := by
      dsimp only [z2Dot]
      rw [Int.mul_neg, Int.mul_neg]
      omega
    omega
  refine ⟨hZero, ?_⟩
  rintro ⟨D, hNef, hAmp⟩
  have hEq0 : z2Dot D u = 0 := hZero D hNef
  have hGt0 : 0 < z2Dot D u := hAmp u huNe huIn
  omega

/-! ## Part 3a: Hironaka Witness (Zero is Rationally Effective) -/

private def zGroup : AbGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

private def idHom (G : AbGroup) : AbHom G G where
  fn x := x
  map_zero := rfl
  map_add _ _ := rfl

private def hironakaSystem : CycleEquivSystem where
  IrrSubvar := Bool
  ratGroup := zGroup
  algGroup := zGroup
  numGroup := zGroup
  classRat b := match b with | false => (1 : Int) | true => (-1 : Int)
  ratToAlg := idHom zGroup
  algToNum := idHom zGroup
  DivisorClass := Int
  interDeg D c := Int.mul D c
  interDeg_zero D := Int.mul_zero D
  interDeg_add D x y := Int.mul_add D x y

private theorem part3a :
    ∃ S : CycleEquivSystem,
      (∃ V1 V2 : S.IrrSubvar,
        V1 ≠ V2 ∧
        S.classRat V1 ≠ S.ratGroup.zero ∧
        S.classRat V2 ≠ S.ratGroup.zero ∧
        S.ratGroup.add (S.classRat V1) (S.classRat V2) = S.ratGroup.zero) ∧
      ZeroRatEffective S ∧ ZeroAlgEffective S ∧ ZeroNumEffective S ∧
      ¬ ∃ D : S.DivisorClass, IsStrictlyPositive S D := by
  have hRat : ZeroRatEffective hironakaSystem := by
    refine ⟨[false, true], (by intro h; cases h), ?_⟩
    change (1 : Int) + ((-1 : Int) + 0) = 0
    omega
  have hP1 := part1 hironakaSystem
  have hAlg : ZeroAlgEffective hironakaSystem := hP1.1 hRat
  have hNum : ZeroNumEffective hironakaSystem := hP1.2.1 hAlg
  have hNoAmp : ¬ ∃ D : hironakaSystem.DivisorClass, IsStrictlyPositive hironakaSystem D :=
    fun hEx => (hP1.2.2 hEx).1 hNum
  refine ⟨hironakaSystem, ?_, hRat, hAlg, hNum, hNoAmp⟩
  refine ⟨false, true, (by intro h; cases h), ?_, ?_, ?_⟩
  · change (1 : Int) ≠ 0; omega
  · change (-1 : Int) ≠ 0; omega
  · change (1 : Int) + (-1 : Int) = 0; omega

/-! ## Part 3b: Kleiman-Gap Non-Projective Witness (Zero is NOT Effective) -/

private def kleimanGapClass : Bool × Nat → Int × Int
  | (false, n) => ((n + 1 : Nat), 1)
  | (true, n) => (-((n + 1 : Nat) : Int), 1)

private def kleimanGapSystem : Z2CycleSystem where
  IrrSubvar := Bool × Nat
  ratGroup := z2Group
  algGroup := z2Group
  classRat := kleimanGapClass
  ratToAlg := idHom z2Group
  algToNum := idHom z2Group

private theorem kleimanGap_listSum_snd :
    ∀ L : List (Bool × Nat),
      (listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) L).2 = (L.length : Int)
  | [] => rfl
  | (b, n) :: rest => by
      have ih := kleimanGap_listSum_snd rest
      cases b <;>
      · change (1 : Int) + (listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) rest).2 =
          ((rest.length + 1 : Nat) : Int)
        rw [ih]
        omega

private theorem part3b :
    ∃ S : Z2CycleSystem,
      ¬ ZeroNumEffective (toCycleSystem S) ∧
      ¬ ZeroAlgEffective (toCycleSystem S) ∧
      ¬ ZeroRatEffective (toCycleSystem S) ∧
      InClosedCone S (1, 0) ∧
      InClosedCone S (-1, 0) ∧
      ¬ ∃ D : Int × Int, IsKleimanAmple S D := by
  have hNotNum : ¬ ZeroNumEffective (toCycleSystem kleimanGapSystem) := by
    rintro ⟨L, hNe, hSum⟩
    have hSnd := kleimanGap_listSum_snd L
    change listSum z2Group (classNum (toCycleSystem kleimanGapSystem)) L = (0, 0) at hSum
    rw [hSum] at hSnd
    cases L with
    | nil => exact hNe rfl
    | cons _ rest =>
        simp only [List.length] at hSnd
        change (0 : Int) = ((rest.length + 1 : Nat) : Int) at hSnd
        omega
  have hP1 := part1 (toCycleSystem kleimanGapSystem)
  have hNotAlg : ¬ ZeroAlgEffective (toCycleSystem kleimanGapSystem) :=
    fun h => hNotNum (hP1.2.1 h)
  have hNotRat : ¬ ZeroRatEffective (toCycleSystem kleimanGapSystem) :=
    fun h => hNotAlg (hP1.1 h)
  have hPosRay : InClosedCone kleimanGapSystem (1, 0) := by
    intro N hN
    refine ⟨[(false, N - 1)], N, (by intro h; cases h), hN, ?_, ?_⟩
    · change Int.natAbs ((N : Int) * (((N - 1 + 1 : Nat) : Int) + 0) - (N : Int) * (N : Int) * 1) ≤ N
      have hEq : ((N - 1 + 1 : Nat) : Int) = (N : Int) := by omega
      rw [hEq]
      have hZero : (N : Int) * ((N : Int) + 0) - (N : Int) * (N : Int) * 1 = 0 := by
        rw [Int.add_zero, Int.mul_one, Int.sub_self]
      rw [hZero]
      exact Nat.zero_le N
    · change Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
      rw [Int.add_zero, Int.mul_one, Int.mul_zero, Int.sub_zero]
      exact Nat.le_refl N
  have hNegRay : InClosedCone kleimanGapSystem (-1, 0) := by
    intro N hN
    refine ⟨[(true, N - 1)], N, (by intro h; cases h), hN, ?_, ?_⟩
    · change Int.natAbs ((N : Int) * (-((N - 1 + 1 : Nat) : Int) + 0) - (N : Int) * (N : Int) * (-1)) ≤ N
      have hEq : ((N - 1 + 1 : Nat) : Int) = (N : Int) := by omega
      rw [hEq]
      have hZero : (N : Int) * (-(N : Int) + 0) - (N : Int) * (N : Int) * (-1) = 0 := by
        rw [Int.add_zero, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.sub_self]
      rw [hZero]
      exact Nat.zero_le N
    · change Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
      rw [Int.add_zero, Int.mul_one, Int.mul_zero, Int.sub_zero]
      exact Nat.le_refl N
  have hNoAmp : ¬ ∃ D : Int × Int, IsKleimanAmple kleimanGapSystem D :=
    ((part2 kleimanGapSystem).2 (1, 0) (by intro h; cases h) hPosRay hNegRay).2
  exact ⟨kleimanGapSystem, hNotNum, hNotAlg, hNotRat, hPosRay, hNegRay, hNoAmp⟩

/-! ## Part 3c: Projective Witness (`P^1 x P^1`, Kleiman-Ample) -/

private def projSystem : Z2CycleSystem where
  IrrSubvar := Bool
  ratGroup := z2Group
  algGroup := z2Group
  classRat b := match b with | false => (1, 0) | true => (0, 1)
  ratToAlg := idHom z2Group
  algToNum := idHom z2Group

private theorem part3c :
    ∃ S : Z2CycleSystem,
      (∃ D : Int × Int, IsKleimanAmple S D ∧ IsStrictlyPositive (toCycleSystem S) D) ∧
      ¬ ZeroNumEffective (toCycleSystem S) := by
  have hNef1 : IsNef projSystem (1, 0) := by
    intro b
    cases b <;> (dsimp only [z2Dot, classNum, classAlg, toCycleSystem, projSystem, idHom]; omega)
  have hNef2 : IsNef projSystem (0, 1) := by
    intro b
    cases b <;> (dsimp only [z2Dot, classNum, classAlg, toCycleSystem, projSystem, idHom]; omega)
  have hStrict : IsStrictlyPositive (toCycleSystem projSystem) (1, 1) := by
    intro b
    cases b <;> (dsimp only [z2Dot, classNum, classAlg, toCycleSystem, projSystem, idHom]; omega)
  have hNef11 : IsNef projSystem (1, 1) :=
    fun b => Int.le_of_lt (hStrict b)
  have hKleiman : IsKleimanAmple projSystem (1, 1) := by
    refine ⟨hNef11, ?_⟩
    intro u huNe huClos
    have hu1 : 0 ≤ z2Dot (1, 0) u := nef_on_closed_cone projSystem (1, 0) u hNef1 huClos
    have hu2 : 0 ≤ z2Dot (0, 1) u := nef_on_closed_cone projSystem (0, 1) u hNef2 huClos
    cases u with
    | mk x y =>
        dsimp only [z2Dot] at hu1 hu2 ⊢
        have hNeXY : ¬ (x = 0 ∧ y = 0) := by
          rintro ⟨rfl, rfl⟩
          exact huNe rfl
        omega
  have hNotNum : ¬ ZeroNumEffective (toCycleSystem projSystem) :=
    ((part1 (toCycleSystem projSystem)).2.2 ⟨(1, 1), hStrict⟩).1
  exact ⟨projSystem, ⟨(1, 1), hKleiman, hStrict⟩, hNotNum⟩

end OMA.S_mo_135798

theorem OMA.solution : type_of% @OMA.S_mo_135798.main :=
  ⟨fun S => OMA.S_mo_135798.part1 S,
   fun S => OMA.S_mo_135798.part2 S,
   OMA.S_mo_135798.part3a,
   OMA.S_mo_135798.part3b,
   OMA.S_mo_135798.part3c⟩
