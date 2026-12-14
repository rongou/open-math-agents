import OMAStatements.S_mo_514150

namespace OMA.P_mo_514150

open OMA.S_mo_514150

-- ============================================================================
-- Section 1: General Preadditive Category Lemmas & Parts 1-3
-- ============================================================================

private lemma cat_add_zero (C : ModCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private lemma cat_neg_add (C : ModCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero X Y := by
  rw [C.add_comm, C.add_neg]

private lemma cat_comp_neg (C : ModCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  have h1 : C.add (C.comp g f) (C.comp g (C.neg f)) = C.zero X Z := by
    rw [← C.comp_add, C.add_neg, C.comp_zero]
  have h2 := congrArg (C.add (C.neg (C.comp g f))) h1
  rw [← C.add_assoc, cat_neg_add, C.zero_add, cat_add_zero] at h2
  exact h2

private lemma cat_neg_comp (C : ModCat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  have h1 : C.add (C.comp g f) (C.comp (C.neg g) f) = C.zero X Z := by
    rw [← C.add_comp, C.add_neg, C.zero_comp]
  have h2 := congrArg (C.add (C.neg (C.comp g f))) h1
  rw [← C.add_assoc, cat_neg_add, C.zero_add, cat_add_zero] at h2
  exact h2

-- Part 1: Equivalence of factorization through injectives, projectives, and P -> I
private lemma factors_equiv (C : ModCat) (X : C.Obj) (pc : ProjCover C X) (ih : InjHull C X)
    (α : C.Hom pc.syz ih.cosyz) :
    (FactorsThroughInj C α ↔ FactorsThroughProj C α) ∧
    (FactorsThroughInj C α ↔ ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι)) := by
  have h_inj_pi : FactorsThroughInj C α ↔
      ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι) := by
    constructor
    · rintro ⟨E, hE, u, v, rfl⟩
      rcases hE pc.ι pc.exact.mono u with ⟨u', hu'⟩
      rcases pc.proj ih.q ih.exact.epi (C.comp v u') with ⟨ψ, hψ⟩
      refine ⟨ψ, ?_⟩
      rw [C.comp_assoc, hψ, ← C.comp_assoc, hu']
    · rintro ⟨ψ, rfl⟩
      exact ⟨ih.I, ih.inj, C.comp ψ pc.ι, ih.q, rfl⟩
  have h_proj_pi : FactorsThroughProj C α ↔
      ∃ ψ : C.Hom pc.P ih.I, α = C.comp ih.q (C.comp ψ pc.ι) := by
    constructor
    · rintro ⟨Q, hQ, u, v, rfl⟩
      rcases hQ ih.q ih.exact.epi v with ⟨v', hv'⟩
      rcases ih.inj pc.ι pc.exact.mono (C.comp v' u) with ⟨ψ, hψ⟩
      refine ⟨ψ, ?_⟩
      rw [hψ, C.comp_assoc, hv']
    · rintro ⟨ψ, rfl⟩
      exact ⟨pc.P, pc.proj, pc.ι, C.comp ih.q ψ, by rw [C.comp_assoc]⟩
  exact ⟨h_inj_pi.trans h_proj_pi.symm, h_inj_pi⟩

-- Part 2: Conceptual characterization of i-rigidity via infinitesimal orbit openness
private lemma irigid_iff_orbit_diff_surj (C : ModCat) (X : C.Obj)
    (pc : ProjCover C X) (ih : InjHull C X) :
    IsIRigid C X pc ih ↔ OrbitDiffSurj C X pc ih := by
  constructor
  · rintro ⟨hext, hfac⟩ ψ
    have hqpi : C.comp ih.q (C.comp ψ pc.ι) = C.zero pc.syz ih.cosyz :=
      hfac _ ⟨ih.I, ih.inj, C.comp ψ pc.ι, ih.q, rfl⟩
    rcases ih.exact.ker_univ (C.comp ψ pc.ι) hqpi with ⟨w, hw⟩
    rcases hext w with ⟨u, hu⟩
    let δ : C.Hom pc.P ih.I := C.add ψ (C.neg (C.comp ih.j u))
    have hδ : C.comp δ pc.ι = C.zero pc.syz ih.I := by
      dsimp only [δ]
      rw [C.add_comp, cat_neg_comp, ← C.comp_assoc, hu, hw, C.add_neg]
    rcases pc.exact.coker_univ δ hδ with ⟨v, hv⟩
    rcases pc.proj pc.π pc.exact.epi u with ⟨a, ha⟩
    rcases ih.inj ih.j ih.exact.mono v with ⟨b, hb⟩
    refine ⟨a, b, ?_⟩
    have hψ : ψ = C.add δ (C.comp ih.j u) := by
      dsimp only [δ]
      rw [C.add_assoc, cat_neg_add, cat_add_zero]
    rw [hψ, ← hv, ← hb, ← ha]
    simp only [canonicalMap, C.comp_assoc]
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro w
      rcases ih.inj pc.ι pc.exact.mono (C.comp ih.j w) with ⟨ψ, hψ⟩
      rcases hsurj ψ with ⟨a, b, hψeq⟩
      refine ⟨C.comp pc.π a, ?_⟩
      apply ih.exact.mono
      have h1 : C.comp ih.j w = C.comp ψ pc.ι := hψ.symm
      rw [hψeq, C.add_comp] at h1
      have h2 : C.comp (C.comp b (canonicalMap C pc ih)) pc.ι = C.zero pc.syz ih.I := by
        simp only [canonicalMap, ← C.comp_assoc, pc.exact.comp_eq_zero, C.comp_zero]
      rw [h2, C.zero_add] at h1
      simp only [canonicalMap, ← C.comp_assoc] at h1 ⊢
      exact h1.symm
    · intro α hα
      rcases (factors_equiv C X pc ih α).2.mp hα with ⟨ψ, rfl⟩
      rcases hsurj ψ with ⟨a, b, rfl⟩
      rw [C.add_comp, C.comp_add]
      have h1 : C.comp ih.q (C.comp (C.comp b (canonicalMap C pc ih)) pc.ι) =
          C.zero pc.syz ih.cosyz := by
        simp only [canonicalMap, ← C.comp_assoc, pc.exact.comp_eq_zero, C.comp_zero]
      have h2 : C.comp ih.q (C.comp (C.comp (canonicalMap C pc ih) a) pc.ι) =
          C.zero pc.syz ih.cosyz := by
        simp only [canonicalMap, C.comp_assoc, ih.exact.comp_eq_zero, C.zero_comp]
      rw [h1, h2, C.zero_add]

-- Part 3: Projectives and injectives are always i-rigid
private lemma proj_and_inj_irigid (C : ModCat) (Z : C.Obj) (hz : IsZeroObj C Z) :
    (∀ (X : C.Obj), IsProj C X → ∀ (ih : InjHull C X),
       ∃ pc : ProjCover C X, pc.syz = Z ∧ pc.P = X ∧ IsIRigid C X pc ih) ∧
    (∀ (X : C.Obj), IsInj C X → ∀ (pc : ProjCover C X),
       ∃ ih : InjHull C X, ih.I = X ∧ ih.cosyz = Z ∧ IsIRigid C X pc ih) := by
  constructor
  · intro X hp ih
    let pc : ProjCover C X := {
      syz := Z
      P := X
      ι := C.zero Z X
      π := C.id X
      proj := hp
      exact := {
        mono := fun W u v _ => by rw [hz.2 W u, hz.2 W v]
        epi := fun W u v h => by rw [C.comp_id, C.comp_id] at h; exact h
        comp_eq_zero := C.id_comp (C.zero Z X)
        ker_univ := fun {W} u hu => by
          rw [C.id_comp] at hu
          exact ⟨C.zero W Z, by rw [C.comp_zero, hu]⟩
        coker_univ := fun {_} v _ => ⟨v, C.comp_id v⟩
      }
    }
    refine ⟨pc, rfl, rfl, ?_, ?_⟩
    · intro w
      refine ⟨C.zero X X, ?_⟩
      rw [C.zero_comp, hz.1 X w]
    · intro α _
      exact hz.1 ih.cosyz α
  · intro X hi pc
    let ih : InjHull C X := {
      I := X
      cosyz := Z
      j := C.id X
      q := C.zero X Z
      inj := hi
      exact := {
        mono := fun W u v h => by rw [C.id_comp, C.id_comp] at h; exact h
        epi := fun W u v _ => by rw [hz.1 W u, hz.1 W v]
        comp_eq_zero := C.comp_id (C.zero X Z)
        ker_univ := fun {_} u _ => ⟨u, C.id_comp u⟩
        coker_univ := fun {W} v hv => by
          rw [C.comp_id] at hv
          exact ⟨C.zero Z W, by rw [C.zero_comp, hv]⟩
      }
    }
    refine ⟨ih, rfl, rfl, ?_, ?_⟩
    · intro w
      exact hi pc.ι pc.exact.mono w
    · intro α _
      exact hz.2 pc.syz α

-- ============================================================================
-- Section 2: Constructive F_2 Linear Algebra (Dot Product & Annihilators)
-- ============================================================================

private lemma f2Lin_map_zero {m n : Nat} (f : F2Lin m n) :
    f.toFun (zeroVec m) = zeroVec n := by
  have h := f.map_add (zeroVec m) (zeroVec m)
  have hz : xorVec (zeroVec m) (zeroVec m) = zeroVec m := by funext i; rfl
  rw [hz] at h
  funext i
  have hi := congrFun h i
  simp only [xorVec] at hi
  cases hv : f.toFun (zeroVec m) i <;> simp [hv, zeroVec] at hi ⊢

private lemma xorVec_assoc {n : Nat} (x y z : Fin n → Bool) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  funext i; simp only [xorVec, Bool.xor_assoc]

private lemma xorVec_comm {n : Nat} (x y : Fin n → Bool) :
    xorVec x y = xorVec y x := by
  funext i; simp only [xorVec, Bool.xor_comm]

private lemma xorVec_self {n : Nat} (x : Fin n → Bool) :
    xorVec x x = zeroVec n := by
  funext i; simp only [xorVec, zeroVec, Bool.xor_self]

private lemma xorVec_zero_left {n : Nat} (x : Fin n → Bool) :
    xorVec (zeroVec n) x = x := by
  funext i; simp only [xorVec, zeroVec, Bool.false_xor]

private lemma xorVec_zero_right {n : Nat} (x : Fin n → Bool) :
    xorVec x (zeroVec n) = x := by
  funext i; simp only [xorVec, zeroVec, Bool.xor_false]

/-- Standard basis vector `e_i` in `F_2^d`. -/
private def basisVec {d : Nat} (i : Fin d) : Fin d → Bool :=
  fun j => decide (j = i)

/-- Dot product over `F_2^d`, computed recursively on `k <= d`. -/
private def dotAux : ∀ (k : Nat), (Fin k → Bool) → (Fin k → Bool) → Bool
  | 0, _, _ => false
  | k + 1, x, y =>
    xor (and (x ⟨k, Nat.lt_succ_self k⟩) (y ⟨k, Nat.lt_succ_self k⟩))
        (dotAux k (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                  (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private def dot {d : Nat} (x y : Fin d → Bool) : Bool := dotAux d x y

private lemma dotAux_zero_right : ∀ (k : Nat) (x : Fin k → Bool),
    dotAux k x (zeroVec k) = false
  | 0, _ => rfl
  | k + 1, x => by
    simp only [dotAux, zeroVec, Bool.and_false, Bool.false_xor]
    exact dotAux_zero_right k _

private lemma dot_zero_right {d : Nat} (x : Fin d → Bool) : dot x (zeroVec d) = false :=
  dotAux_zero_right d x

private lemma dotAux_xor_right : ∀ (k : Nat) (w x y : Fin k → Bool),
    dotAux k w (xorVec x y) = xor (dotAux k w x) (dotAux k w y)
  | 0, _, _, _ => rfl
  | k + 1, w, x, y => by
    simp only [dotAux]
    have ih := dotAux_xor_right k
      (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hsub : (fun i : Fin k => xorVec x y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        xorVec (fun i : Fin k => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
               (fun i : Fin k => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := rfl
    rw [hsub, ih]
    simp only [xorVec]
    cases w ⟨k, Nat.lt_succ_self k⟩ <;> cases x ⟨k, Nat.lt_succ_self k⟩ <;>
      cases y ⟨k, Nat.lt_succ_self k⟩ <;>
      cases dotAux k (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
      cases dotAux k (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;> rfl

private lemma dot_xor_right {d : Nat} (w x y : Fin d → Bool) :
    dot w (xorVec x y) = xor (dot w x) (dot w y) :=
  dotAux_xor_right d w x y

private lemma dotAux_comm : ∀ (k : Nat) (x y : Fin k → Bool),
    dotAux k x y = dotAux k y x
  | 0, _, _ => rfl
  | k + 1, x, y => by
    simp only [dotAux, Bool.and_comm]
    rw [dotAux_comm k]

private lemma dot_comm {d : Nat} (x y : Fin d → Bool) : dot x y = dot y x :=
  dotAux_comm d x y

private lemma dot_xor_left {d : Nat} (w1 w2 x : Fin d → Bool) :
    dot (xorVec w1 w2) x = xor (dot w1 x) (dot w2 x) := by
  rw [dot_comm, dot_xor_right, dot_comm x w1, dot_comm x w2]

private lemma dotAux_basis_right : ∀ (k : Nat) (w : Fin k → Bool) (i : Fin k),
    dotAux k w (basisVec i) = w i
  | 0, _, i => Fin.elim0 i
  | k + 1, w, i => by
    simp only [dotAux]
    rcases Decidable.em (i.val = k) with hi | hi
    · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      subst hieq
      have hsub : (fun j : Fin k => basisVec (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = zeroVec k := by
        funext j
        simp only [basisVec, zeroVec, decide_eq_false_iff_not]
        intro heq
        have hlt := j.isLt
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      rw [hsub, dotAux_zero_right]
      simp only [basisVec, decide_true, Bool.and_true, Bool.xor_false]
    · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := by
        intro heq
        exact hi (congrArg Fin.val heq).symm
      have hsub : (fun j : Fin k => basisVec i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          basisVec (⟨i.val, hlt⟩ : Fin k) := by
        funext j
        simp only [basisVec]
        rcases Decidable.em (j.val = i.val) with hji | hji
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) = i := Fin.ext hji
          have h2 : j = ⟨i.val, hlt⟩ := Fin.ext hji
          rw [h1, h2]
          simp only [decide_true]
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ i :=
            fun h => hji (congrArg Fin.val h)
          have h2 : j ≠ ⟨i.val, hlt⟩ := fun h => hji (congrArg Fin.val h)
          simp only [h1, h2, decide_false]
      rw [hsub, dotAux_basis_right k]
      simp only [basisVec, hne, decide_false, Bool.and_false, Bool.false_xor]

private lemma dot_basis_right {d : Nat} (w : Fin d → Bool) (i : Fin d) :
    dot w (basisVec i) = w i :=
  dotAux_basis_right d w i

/-- Decidable check whether a vector in `F_2^d` is the zero vector. -/
private def isZeroVecAux : ∀ (k : Nat), (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, v =>
    and (not (v ⟨k, Nat.lt_succ_self k⟩))
        (isZeroVecAux k (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private lemma isZeroVecAux_true : ∀ (k : Nat) (v : Fin k → Bool),
    isZeroVecAux k v = true → v = zeroVec k
  | 0, v, _ => by funext i; exact Fin.elim0 i
  | k + 1, v, h => by
    simp only [isZeroVecAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hk, hrest⟩
    have ih := isZeroVecAux_true k _ hrest
    funext i
    rcases Decidable.em (i.val = k) with hi | hi
    · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      rw [hieq]; exact hk
    · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      exact congrFun ih ⟨i.val, hlt⟩

private lemma isZeroVecAux_false : ∀ (k : Nat) (v : Fin k → Bool),
    isZeroVecAux k v = false → ∃ i : Fin k, v i = true
  | 0, _, h => by cases h
  | k + 1, v, h => by
    simp only [isZeroVecAux] at h
    cases hv : v ⟨k, Nat.lt_succ_self k⟩
    · simp only [hv, Bool.not_false, Bool.true_and] at h
      rcases isZeroVecAux_false k _ h with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hv⟩

/-- Decidable span membership in `F_2^d` over a finite list of generators. -/
private def inSpan {d : Nat} : List (Fin d → Bool) → (Fin d → Bool) → Bool
  | [], v => isZeroVecAux d v
  | a :: L, v => or (inSpan L v) (inSpan L (xorVec v a))

private lemma dot_eq_false_of_inSpan {d : Nat} (w : Fin d → Bool) :
    ∀ (L : List (Fin d → Bool)) (v : Fin d → Bool),
      (∀ a ∈ L, dot w a = false) → inSpan L v = true → dot w v = false
  | [], v, _, hv => by
    rw [isZeroVecAux_true d v hv, dot_zero_right]
  | a :: L, v, hw, hv => by
    simp only [inSpan, Bool.or_eq_true] at hv
    have hwL : ∀ b ∈ L, dot w b = false := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have hwa : dot w a = false := hw a (List.mem_cons_self ..)
    rcases hv with h1 | h2
    · exact dot_eq_false_of_inSpan w L v hwL h1
    · have hd := dot_eq_false_of_inSpan w L (xorVec v a) hwL h2
      rw [dot_xor_right, hwa, Bool.xor_false] at hd
      exact hd

/-- Purely constructive annihilator theorem over `F_2^d`. -/
private lemma exists_annihilator_of_not_inSpan {d : Nat} :
    ∀ (L : List (Fin d → Bool)) (v : Fin d → Bool),
      inSpan L v = false →
      ∃ w : Fin d → Bool, (∀ a ∈ L, dot w a = false) ∧ dot w v = true
  | [], v, hv => by
    rcases isZeroVecAux_false d v hv with ⟨i, hi⟩
    refine ⟨basisVec i, ?_, ?_⟩
    · intro _ h; cases h
    · rw [dot_comm, dot_basis_right, hi]
  | a :: L, v, hv => by
    simp only [inSpan, Bool.or_eq_false_iff] at hv
    rcases hv with ⟨hv1, hv2⟩
    cases ha : inSpan L a
    · rcases exists_annihilator_of_not_inSpan L a ha with ⟨w0, hw0L, hw0a⟩
      rcases exists_annihilator_of_not_inSpan L v hv1 with ⟨w1, hw1L, hw1v⟩
      cases h1a : dot w1 a
      · refine ⟨w1, ?_, hw1v⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hbL
        · exact h1a
        · exact hw1L b hbL
      · cases h0v : dot w0 v
        · refine ⟨xorVec w1 w0, ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hbL
            · rw [dot_xor_left, h1a, hw0a]; rfl
            · rw [dot_xor_left, hw1L b hbL, hw0L b hbL]; rfl
          · rw [dot_xor_left, hw1v, h0v]; rfl
        · rcases exists_annihilator_of_not_inSpan L (xorVec v a) hv2 with ⟨w2, hw2L, hw2va⟩
          rw [dot_xor_right] at hw2va
          cases h2a : dot w2 a
          · rw [h2a, Bool.xor_false] at hw2va
            refine ⟨w2, ?_, hw2va⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hbL
            · exact h2a
            · exact hw2L b hbL
          · rw [h2a] at hw2va
            have h2v : dot w2 v = false := by
              cases h : dot w2 v <;> simp [h] at hw2va ⊢
            refine ⟨xorVec w2 w0, ?_, ?_⟩
            · intro b hb
              rcases List.mem_cons.mp hb with rfl | hbL
              · rw [dot_xor_left, h2a, hw0a]; rfl
              · rw [dot_xor_left, hw2L b hbL, hw0L b hbL]; rfl
            · rw [dot_xor_left, h2v, h0v]; rfl
    · rcases exists_annihilator_of_not_inSpan L v hv1 with ⟨w1, hw1L, hw1v⟩
      refine ⟨w1, ?_, hw1v⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbL
      · exact dot_eq_false_of_inSpan w1 L b hw1L ha
      · exact hw1L b hbL

/-- List of basis images `[f(e_0), ..., f(e_{m-1})]` for `f : F2Lin m n`. -/
private def colsAux {m n : Nat} (f : F2Lin m n) : ∀ (k : Nat), k ≤ m → List (Fin n → Bool)
  | 0, _ => []
  | k + 1, hk =>
    f.toFun (basisVec ⟨k, hk⟩) :: colsAux f k (Nat.le_of_succ_le hk)

private def cols {m n : Nat} (f : F2Lin m n) : List (Fin n → Bool) :=
  colsAux f m (Nat.le_refl m)

private lemma mem_colsAux_imp {m n : Nat} (f : F2Lin m n) :
    ∀ (k : Nat) (hk : k ≤ m) (a : Fin n → Bool),
      a ∈ colsAux f k hk → ∃ x : Fin m → Bool, f.toFun x = a
  | 0, _, _, ha => nomatch ha
  | k + 1, hk, a, ha => by
    simp only [colsAux, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact ⟨basisVec ⟨k, hk⟩, rfl⟩
    · exact mem_colsAux_imp f k (Nat.le_of_succ_le hk) a hrest

private lemma inSpan_colsAux_imp_mem_image {m n : Nat} (f : F2Lin m n) :
    ∀ (k : Nat) (hk : k ≤ m) (v : Fin n → Bool),
      inSpan (colsAux f k hk) v = true → ∃ x : Fin m → Bool, f.toFun x = v
  | 0, _, v, hv =>
    ⟨zeroVec m, by rw [f2Lin_map_zero, isZeroVecAux_true n v hv]⟩
  | k + 1, hk, v, hv => by
    simp only [colsAux, inSpan, Bool.or_eq_true] at hv
    rcases hv with h1 | h2
    · exact inSpan_colsAux_imp_mem_image f k (Nat.le_of_succ_le hk) v h1
    · rcases inSpan_colsAux_imp_mem_image f k (Nat.le_of_succ_le hk)
        (xorVec v (f.toFun (basisVec ⟨k, hk⟩))) h2 with ⟨x, hx⟩
      refine ⟨xorVec x (basisVec ⟨k, hk⟩), ?_⟩
      rw [f.map_add, hx, xorVec_assoc, xorVec_self, xorVec_zero_right]

/-- Linear combination of basis vectors up to `k <= m`. -/
private def expandAux {m : Nat} (x : Fin m → Bool) : ∀ (k : Nat), k ≤ m → (Fin m → Bool)
  | 0, _ => zeroVec m
  | k + 1, hk =>
    if x ⟨k, hk⟩ then
      xorVec (basisVec ⟨k, hk⟩) (expandAux x k (Nat.le_of_succ_le hk))
    else
      expandAux x k (Nat.le_of_succ_le hk)

private lemma expandAux_eval {m : Nat} (x : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (j : Fin m),
      expandAux x k hk j = if j.val < k then x j else false
  | 0, _, j => by simp only [expandAux, zeroVec, Nat.not_lt_zero, ↓reduceIte]
  | k + 1, hk, j => by
    simp only [expandAux]
    have ih := expandAux_eval x k (Nat.le_of_succ_le hk) j
    rcases Decidable.em (j.val = k) with hjk | hjk
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
      subst hjeq
      have hlt1 : k < k + 1 := Nat.lt_succ_self k
      have hlt2 : ¬ (k < k) := Nat.lt_irrefl k
      simp only [hlt1, hlt2, ↓reduceIte] at ih ⊢
      cases hx : x ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, xorVec, basisVec, decide_true, ih, Bool.xor_false]
    · have hne : j ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Fin.val h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      cases hx : x ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, hiff]
      · simp only [↓reduceIte, xorVec, basisVec, hne, decide_false, Bool.false_xor, ih, hiff]

private lemma expand_eq {m : Nat} (x : Fin m → Bool) :
    expandAux x m (Nat.le_refl m) = x := by
  funext j
  rw [expandAux_eval x m (Nat.le_refl m) j]
  simp only [j.isLt, ↓reduceIte]

private lemma dot_map_expandAux {m n : Nat} (f : F2Lin m n) (w : Fin n → Bool) (x : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      (∀ a ∈ colsAux f k hk, dot w a = false) →
      dot w (f.toFun (expandAux x k hk)) = false
  | 0, _, _ => by simp only [expandAux, f2Lin_map_zero, dot_zero_right]
  | k + 1, hk, hw => by
    simp only [expandAux]
    have hhead : dot w (f.toFun (basisVec ⟨k, hk⟩)) = false :=
      hw _ (List.mem_cons_self ..)
    have htail : ∀ a ∈ colsAux f k (Nat.le_of_succ_le hk), dot w a = false :=
      fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have ih := dot_map_expandAux f w x k (Nat.le_of_succ_le hk) htail
    cases x ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [↓reduceIte, f.map_add, dot_xor_right, hhead, ih, Bool.false_xor]

/-- Constructive dichotomy for `f : F2Lin m n` and `v : Fin n -> Bool`:
    either `v` lies in the image of `f`, or some functional `w` kills `im(f)` with `dot w v = true`. -/
private lemma f2Lin_image_or_annihilator {m n : Nat} (f : F2Lin m n) (v : Fin n → Bool) :
    (∃ x : Fin m → Bool, f.toFun x = v) ∨
    (∃ w : Fin n → Bool, (∀ x : Fin m → Bool, dot w (f.toFun x) = false) ∧ dot w v = true) := by
  cases h : inSpan (cols f) v
  · right
    rcases exists_annihilator_of_not_inSpan (cols f) v h with ⟨w, hwL, hwv⟩
    refine ⟨w, ?_, hwv⟩
    intro x
    rw [← expand_eq x]
    exact dot_map_expandAux f w x m (Nat.le_refl m) hwL
  · left
    exact inSpan_colsAux_imp_mem_image f m (Nat.le_refl m) v h

/-- Transpose of `f : F2Lin m n` is `f^T : F2Lin n m` sending `w |-> (i |-> dot w (f e_i))`. -/
private def f2LinTranspose {m n : Nat} (f : F2Lin m n) : F2Lin n m where
  toFun := fun w i => dot w (f.toFun (basisVec i))
  map_add := fun w1 w2 => by
    funext i
    simp only [xorVec, dot_xor_left]

private lemma dot_transpose_aux {m n : Nat} (f : F2Lin m n) (w : Fin n → Bool) (x : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      dot w (f.toFun (expandAux x k hk)) =
      dotAux k (fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
               (fun i => dot w (f.toFun (basisVec ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
  | 0, _ => by simp only [expandAux, f2Lin_map_zero, dot_zero_right, dotAux]
  | k + 1, hk => by
    simp only [expandAux, dotAux]
    have ih := dot_transpose_aux f w x k (Nat.le_of_succ_le hk)
    cases hx : x ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
      exact ih
    · simp only [↓reduceIte, f.map_add, dot_xor_right, Bool.true_and]
      rw [ih]

private lemma dot_transpose {m n : Nat} (f : F2Lin m n) (w : Fin n → Bool) (x : Fin m → Bool) :
    dot w (f.toFun x) = dot x ((f2LinTranspose f).toFun w) := by
  have h := dot_transpose_aux f w x m (Nat.le_refl m)
  rw [expand_eq x] at h
  exact h

/-- Constructive linear functional extension along any injective `f : F2Lin m n`. -/
private lemma f2Lin_extend_functional {m n : Nat} (f : F2Lin m n)
    (hinj : ∀ x, f.toFun x = zeroVec n → x = zeroVec m) (ell : Fin m → Bool) :
    ∃ w : Fin n → Bool, ∀ x : Fin m → Bool, dot w (f.toFun x) = dot ell x := by
  rcases f2Lin_image_or_annihilator (f2LinTranspose f) ell with ⟨w, hw⟩ | ⟨a, ha0, haell⟩
  · refine ⟨w, fun x => ?_⟩
    rw [dot_transpose, hw, dot_comm]
  · exfalso
    have hfa : f.toFun a = zeroVec n := by
      funext i
      have h1 := ha0 (basisVec i)
      rw [← dot_transpose, dot_comm, dot_basis_right] at h1
      exact h1
    have ha_zero : a = zeroVec m := hinj a hfa
    rw [ha_zero, dot_comm, dot_zero_right] at haell
    cases haell

-- ============================================================================
-- Section 3: Representability, Mono/Epi, Projectives & Injectives in `repA3Cat`
-- ============================================================================

private lemma repA3Hom_ext {M N : RepA3} {f g : RepA3Hom M N}
    (h1 : ∀ x, f.f1.toFun x = g.f1.toFun x)
    (h2 : ∀ x, f.f2.toFun x = g.f2.toFun x)
    (h3 : ∀ x, f.f3.toFun x = g.f3.toFun x) : f = g := by
  cases f with | mk f1 f2 f3 _ _ =>
  cases g with | mk g1 g2 g3 _ _ =>
  cases f1; cases f2; cases f3; cases g1; cases g2; cases g3
  simp only [RepA3Hom.mk.injEq, F2Lin.mk.injEq]
  exact ⟨funext h1, funext h2, funext h3⟩

/-- Linear map `F_2^1 -> F_2^d` sending `c |-> c(0) * v`. -/
private def scaleVec {d : Nat} (v : Fin d → Bool) : F2Lin 1 d where
  toFun := fun c i => and (c ⟨0, Nat.zero_lt_one⟩) (v i)
  map_add := fun c1 c2 => by
    funext i
    simp only [xorVec]
    cases c1 ⟨0, Nat.zero_lt_one⟩ <;> cases c2 ⟨0, Nat.zero_lt_one⟩ <;> cases v i <;> rfl

/-- Linear functional `F_2^d -> F_2^1` sending `x |-> (0 |-> dot w x)`. -/
private def dotLin {d : Nat} (w : Fin d → Bool) : F2Lin d 1 where
  toFun := fun x _ => dot w x
  map_add := fun x y => by
    funext _
    simp only [xorVec, dot_xor_right]

private def vec1 : Fin 1 → Bool := fun _ => true

private lemma scaleVec_apply_vec1 {d : Nat} (v : Fin d → Bool) :
    (scaleVec v).toFun vec1 = v := by
  funext i
  simp only [scaleVec, vec1, Bool.true_and]

private lemma scaleVec_comp {m n : Nat} (g : F2Lin m n) (v : Fin m → Bool) (c : Fin 1 → Bool) :
    g.toFun ((scaleVec v).toFun c) = (scaleVec (g.toFun v)).toFun c := by
  cases hc : c ⟨0, Nat.zero_lt_one⟩
  · have hcz : (scaleVec v).toFun c = zeroVec m := by
      funext i; simp only [scaleVec, hc, Bool.false_and, zeroVec]
    have hcz2 : (scaleVec (g.toFun v)).toFun c = zeroVec n := by
      funext i; simp only [scaleVec, hc, Bool.false_and, zeroVec]
    rw [hcz, hcz2, f2Lin_map_zero]
  · have hcv : (scaleVec v).toFun c = v := by
      funext i; simp only [scaleVec, hc, Bool.true_and]
    have hcv2 : (scaleVec (g.toFun v)).toFun c = g.toFun v := by
      funext i; simp only [scaleVec, hc, Bool.true_and]
    rw [hcv, hcv2]

private lemma f2Lin_from1_eq_scaleVec {d : Nat} (f : F2Lin 1 d) (c : Fin 1 → Bool) :
    f.toFun c = (scaleVec (f.toFun vec1)).toFun c := by
  cases hc : c ⟨0, Nat.zero_lt_one⟩
  · have hcz : c = zeroVec 1 := by
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, hc]; rfl
    rw [hcz, f2Lin_map_zero]
    funext i; simp only [scaleVec, zeroVec, Bool.false_and]
  · have hcv : c = vec1 := by
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, hc]; rfl
    rw [hcv, scaleVec_apply_vec1]

/-- Canonical morphisms from `P_3 = S_3`, `P_2`, `P_1` to any `M : RepA3`. -/
private def homFromP3 (M : RepA3) (v : Fin M.d3 → Bool) : RepA3Hom repS3 M where
  f1 := f2LinZero 0 M.d1
  f2 := f2LinZero 0 M.d2
  f3 := scaleVec v
  comm1 := fun _ => (f2Lin_map_zero M.a1).symm
  comm2 := fun x => by
    have hx : x = zeroVec 0 := by funext i; exact Fin.elim0 i
    have h1 : (scaleVec v).toFun (zeroVec 1) = zeroVec M.d3 := f2Lin_map_zero (scaleVec v)
    show (scaleVec v).toFun (zeroVec 1) = M.a2.toFun (zeroVec M.d2)
    rw [h1, f2Lin_map_zero]

private def homFromP2 (M : RepA3) (v : Fin M.d2 → Bool) : RepA3Hom repP2 M where
  f1 := f2LinZero 0 M.d1
  f2 := scaleVec v
  f3 := scaleVec (M.a2.toFun v)
  comm1 := fun _ => by
    show (scaleVec v).toFun (zeroVec 1) = M.a1.toFun (zeroVec M.d1)
    rw [f2Lin_map_zero, f2Lin_map_zero]
  comm2 := fun c => (scaleVec_comp M.a2 v c).symm

private def homFromP1 (M : RepA3) (v : Fin M.d1 → Bool) : RepA3Hom repP1 M where
  f1 := scaleVec v
  f2 := scaleVec (M.a1.toFun v)
  f3 := scaleVec (M.a2.toFun (M.a1.toFun v))
  comm1 := fun c => (scaleVec_comp M.a1 v c).symm
  comm2 := fun c => (scaleVec_comp M.a2 (M.a1.toFun v) c).symm

/-- Canonical morphisms from any `M : RepA3` to `I_1 = S_1`, `I_2`, `I_3 = P_1`. -/
private def homToI1 (M : RepA3) (w : Fin M.d1 → Bool) : RepA3Hom M repS1 where
  f1 := dotLin w
  f2 := f2LinZero M.d2 0
  f3 := f2LinZero M.d3 0
  comm1 := fun _ => by funext i; exact Fin.elim0 i
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private def homToI2 (M : RepA3) (w : Fin M.d2 → Bool) : RepA3Hom M repI2 where
  f1 := f2LinComp (dotLin w) M.a1
  f2 := dotLin w
  f3 := f2LinZero M.d3 0
  comm1 := fun _ => rfl
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private def homToI3 (M : RepA3) (w : Fin M.d3 → Bool) : RepA3Hom M repP1 where
  f1 := f2LinComp (dotLin w) (f2LinComp M.a2 M.a1)
  f2 := f2LinComp (dotLin w) M.a2
  f3 := dotLin w
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

/-- Monomorphisms in `repA3Cat` are componentwise injective. -/
private lemma repA3_mono_inj1 {M N : RepA3} (f : RepA3Hom M N) (hf : IsMono repA3Cat f) :
    ∀ v, f.f1.toFun v = zeroVec N.d1 → v = zeroVec M.d1 := by
  intro v hv
  have h0 : repA3Cat.comp f (homFromP1 M v) = repA3Cat.comp f (repA3Cat.zero repP1 M) := by
    apply repA3Hom_ext <;> intro c
    · let c1 : Fin 1 → Bool := c
      show f.f1.toFun ((scaleVec v).toFun c1) = f.f1.toFun (zeroVec M.d1)
      rw [scaleVec_comp f.f1 v c1, hv, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
    · let c1 : Fin 1 → Bool := c
      show f.f2.toFun ((scaleVec (M.a1.toFun v)).toFun c1) = f.f2.toFun (zeroVec M.d2)
      rw [scaleVec_comp f.f2 (M.a1.toFun v) c1, f.comm1, hv, f2Lin_map_zero, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
    · let c1 : Fin 1 → Bool := c
      show f.f3.toFun ((scaleVec (M.a2.toFun (M.a1.toFun v))).toFun c1) = f.f3.toFun (zeroVec M.d3)
      rw [scaleVec_comp f.f3 (M.a2.toFun (M.a1.toFun v)) c1, f.comm2, f.comm1, hv, f2Lin_map_zero, f2Lin_map_zero, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
  have heq := hf repP1 (homFromP1 M v) (repA3Cat.zero repP1 M) h0
  have h1 := congrArg (fun h => h.f1.toFun vec1) heq
  rw [show (homFromP1 M v).f1.toFun vec1 = v from scaleVec_apply_vec1 v] at h1
  exact h1

private lemma repA3_mono_inj2 {M N : RepA3} (f : RepA3Hom M N) (hf : IsMono repA3Cat f) :
    ∀ v, f.f2.toFun v = zeroVec N.d2 → v = zeroVec M.d2 := by
  intro v hv
  have h0 : repA3Cat.comp f (homFromP2 M v) = repA3Cat.comp f (repA3Cat.zero repP2 M) := by
    apply repA3Hom_ext <;> intro c
    · rfl
    · let c1 : Fin 1 → Bool := c
      show f.f2.toFun ((scaleVec v).toFun c1) = f.f2.toFun (zeroVec M.d2)
      rw [scaleVec_comp f.f2 v c1, hv, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
    · let c1 : Fin 1 → Bool := c
      show f.f3.toFun ((scaleVec (M.a2.toFun v)).toFun c1) = f.f3.toFun (zeroVec M.d3)
      rw [scaleVec_comp f.f3 (M.a2.toFun v) c1, f.comm2, hv, f2Lin_map_zero, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
  have heq := hf repP2 (homFromP2 M v) (repA3Cat.zero repP2 M) h0
  have h1 := congrArg (fun h => h.f2.toFun vec1) heq
  rw [show (homFromP2 M v).f2.toFun vec1 = v from scaleVec_apply_vec1 v] at h1
  exact h1

private lemma repA3_mono_inj3 {M N : RepA3} (f : RepA3Hom M N) (hf : IsMono repA3Cat f) :
    ∀ v, f.f3.toFun v = zeroVec N.d3 → v = zeroVec M.d3 := by
  intro v hv
  have h0 : repA3Cat.comp f (homFromP3 M v) = repA3Cat.comp f (repA3Cat.zero repS3 M) := by
    apply repA3Hom_ext <;> intro c
    · rfl
    · rfl
    · let c1 : Fin 1 → Bool := c
      show f.f3.toFun ((scaleVec v).toFun c1) = f.f3.toFun (zeroVec M.d3)
      rw [scaleVec_comp f.f3 v c1, hv, f2Lin_map_zero]
      funext i; simp only [scaleVec, zeroVec, Bool.and_false]
  have heq := hf repS3 (homFromP3 M v) (repA3Cat.zero repS3 M) h0
  have h1 := congrArg (fun h => h.f3.toFun vec1) heq
  rw [show (homFromP3 M v).f3.toFun vec1 = v from scaleVec_apply_vec1 v] at h1
  exact h1

/-- Epimorphisms in `repA3Cat` are componentwise surjective. -/
private lemma repA3_epi_surj1 {M N : RepA3} (g : RepA3Hom M N) (hg : IsEpi repA3Cat g) :
    ∀ v, ∃ x, g.f1.toFun x = v := by
  intro v
  rcases f2Lin_image_or_annihilator g.f1 v with h | ⟨w, hw0, hwv⟩
  · exact h
  · exfalso
    have h0 : repA3Cat.comp (homToI1 N w) g = repA3Cat.comp (repA3Cat.zero N repS1) g := by
      apply repA3Hom_ext <;> intro x
      · funext _
        exact hw0 x
      · funext i; exact Fin.elim0 i
      · funext i; exact Fin.elim0 i
    have heq := hg repS1 (homToI1 N w) (repA3Cat.zero N repS1) h0
    have h1 := congrArg (fun h => h.f1.toFun v ⟨0, Nat.zero_lt_one⟩) heq
    change dot w v = false at h1
    rw [hwv] at h1
    cases h1

private lemma repA3_epi_surj2 {M N : RepA3} (g : RepA3Hom M N) (hg : IsEpi repA3Cat g) :
    ∀ v, ∃ x, g.f2.toFun x = v := by
  intro v
  rcases f2Lin_image_or_annihilator g.f2 v with h | ⟨w, hw0, hwv⟩
  · exact h
  · exfalso
    have h0 : repA3Cat.comp (homToI2 N w) g = repA3Cat.comp (repA3Cat.zero N repI2) g := by
      apply repA3Hom_ext <;> intro x
      · funext _
        show dot w (N.a1.toFun (g.f1.toFun x)) = false
        rw [← g.comm1]
        exact hw0 (M.a1.toFun x)
      · funext _
        exact hw0 x
      · funext i; exact Fin.elim0 i
    have heq := hg repI2 (homToI2 N w) (repA3Cat.zero N repI2) h0
    have h1 := congrArg (fun h => h.f2.toFun v ⟨0, Nat.zero_lt_one⟩) heq
    change dot w v = false at h1
    rw [hwv] at h1
    cases h1

private lemma repA3_epi_surj3 {M N : RepA3} (g : RepA3Hom M N) (hg : IsEpi repA3Cat g) :
    ∀ v, ∃ x, g.f3.toFun x = v := by
  intro v
  rcases f2Lin_image_or_annihilator g.f3 v with h | ⟨w, hw0, hwv⟩
  · exact h
  · exfalso
    have h0 : repA3Cat.comp (homToI3 N w) g = repA3Cat.comp (repA3Cat.zero N repP1) g := by
      apply repA3Hom_ext <;> intro x
      · funext _
        show dot w (N.a2.toFun (N.a1.toFun (g.f1.toFun x))) = false
        rw [← g.comm1, ← g.comm2]
        exact hw0 (M.a2.toFun (M.a1.toFun x))
      · funext _
        show dot w (N.a2.toFun (g.f2.toFun x)) = false
        rw [← g.comm2]
        exact hw0 (M.a2.toFun x)
      · funext _
        exact hw0 x
    have heq := hg repP1 (homToI3 N w) (repA3Cat.zero N repP1) h0
    have h1 := congrArg (fun h => h.f3.toFun v ⟨0, Nat.zero_lt_one⟩) heq
    change dot w v = false at h1
    rw [hwv] at h1
    cases h1

/-- `P_3 = S_3`, `P_2`, `P_1` are projective in `repA3Cat`. -/
private lemma isProj_repS3 : IsProj repA3Cat repS3 := by
  intro A B g hg f
  let A' : RepA3 := A
  let B' : RepA3 := B
  let g' : RepA3Hom A' B' := g
  let f' : RepA3Hom repS3 B' := f
  rcases repA3_epi_surj3 g' hg (f'.f3.toFun vec1) with ⟨v, hv⟩
  refine ⟨homFromP3 A' v, ?_⟩
  apply repA3Hom_ext <;> intro c
  · funext i
    have hc : c = zeroVec repS3.d1 := by funext j; exact Fin.elim0 j
    show g'.f1.toFun (zeroVec A'.d1) i = f'.f1.toFun c i
    rw [hc, f2Lin_map_zero, f2Lin_map_zero]
  · funext i
    have hc : c = zeroVec repS3.d2 := by funext j; exact Fin.elim0 j
    show g'.f2.toFun (zeroVec A'.d2) i = f'.f2.toFun c i
    rw [hc, f2Lin_map_zero, f2Lin_map_zero]
  · let c1 : Fin 1 → Bool := c
    show g'.f3.toFun ((scaleVec v).toFun c1) = f'.f3.toFun c1
    rw [scaleVec_comp g'.f3 v c1, hv]
    exact (f2Lin_from1_eq_scaleVec f'.f3 c1).symm

private lemma isProj_repP2 : IsProj repA3Cat repP2 := by
  intro A B g hg f
  let A' : RepA3 := A
  let B' : RepA3 := B
  let g' : RepA3Hom A' B' := g
  let f' : RepA3Hom repP2 B' := f
  rcases repA3_epi_surj2 g' hg (f'.f2.toFun vec1) with ⟨v, hv⟩
  refine ⟨homFromP2 A' v, ?_⟩
  apply repA3Hom_ext <;> intro c
  · funext i
    have hc : c = zeroVec repP2.d1 := by funext j; exact Fin.elim0 j
    show g'.f1.toFun (zeroVec A'.d1) i = f'.f1.toFun c i
    rw [hc, f2Lin_map_zero, f2Lin_map_zero]
  · let c1 : Fin 1 → Bool := c
    show g'.f2.toFun ((scaleVec v).toFun c1) = f'.f2.toFun c1
    rw [scaleVec_comp g'.f2 v c1, hv]
    exact (f2Lin_from1_eq_scaleVec f'.f2 c1).symm
  · let c1 : Fin 1 → Bool := c
    have hf3 : B'.a2.toFun (f'.f2.toFun vec1) = f'.f3.toFun vec1 := (f'.comm2 vec1).symm
    show g'.f3.toFun ((scaleVec (A'.a2.toFun v)).toFun c1) = f'.f3.toFun c1
    rw [scaleVec_comp g'.f3 (A'.a2.toFun v) c1, g'.comm2, hv, hf3]
    exact (f2Lin_from1_eq_scaleVec f'.f3 c1).symm

private lemma isProj_repP1 : IsProj repA3Cat repP1 := by
  intro A B g hg f
  let A' : RepA3 := A
  let B' : RepA3 := B
  let g' : RepA3Hom A' B' := g
  let f' : RepA3Hom repP1 B' := f
  rcases repA3_epi_surj1 g' hg (f'.f1.toFun vec1) with ⟨v, hv⟩
  refine ⟨homFromP1 A' v, ?_⟩
  apply repA3Hom_ext <;> intro c
  · let c1 : Fin 1 → Bool := c
    show g'.f1.toFun ((scaleVec v).toFun c1) = f'.f1.toFun c1
    rw [scaleVec_comp g'.f1 v c1, hv]
    exact (f2Lin_from1_eq_scaleVec f'.f1 c1).symm
  · let c1 : Fin 1 → Bool := c
    have hf2 : B'.a1.toFun (f'.f1.toFun vec1) = f'.f2.toFun vec1 := (f'.comm1 vec1).symm
    show g'.f2.toFun ((scaleVec (A'.a1.toFun v)).toFun c1) = f'.f2.toFun c1
    rw [scaleVec_comp g'.f2 (A'.a1.toFun v) c1, g'.comm1, hv, hf2]
    exact (f2Lin_from1_eq_scaleVec f'.f2 c1).symm
  · let c1 : Fin 1 → Bool := c
    have hf2 : B'.a1.toFun (f'.f1.toFun vec1) = f'.f2.toFun vec1 := (f'.comm1 vec1).symm
    have hf3 : B'.a2.toFun (f'.f2.toFun vec1) = f'.f3.toFun vec1 := (f'.comm2 vec1).symm
    show g'.f3.toFun ((scaleVec (A'.a2.toFun (A'.a1.toFun v))).toFun c1) = f'.f3.toFun c1
    rw [scaleVec_comp g'.f3 (A'.a2.toFun (A'.a1.toFun v)) c1, g'.comm2, g'.comm1, hv, hf2, hf3]
    exact (f2Lin_from1_eq_scaleVec f'.f3 c1).symm

/-- Every `F2Lin d 1` is `dotLin (fun i => f (basisVec i) 0)`. -/
private lemma f2Lin_to1_eq_dot {d : Nat} (f : F2Lin d 1) (x : Fin d → Bool) :
    f.toFun x ⟨0, Nat.zero_lt_one⟩ = dot (fun i => f.toFun (basisVec i) ⟨0, Nat.zero_lt_one⟩) x := by
  have h := dot_transpose f vec1 x
  have h1 : dot vec1 (f.toFun x) = f.toFun x ⟨0, Nat.zero_lt_one⟩ := by
    simp only [dot, dotAux, vec1, Bool.true_and, Bool.xor_false]
  rw [h1] at h
  rw [h, dot_comm]
  congr 1
  funext i
  simp only [f2LinTranspose, dot, dotAux, vec1, Bool.true_and, Bool.xor_false]

/-- `I_1 = S_1`, `I_2`, `I_3 = P_1` are injective in `repA3Cat`. -/
private lemma isInj_repS1 : IsInj repA3Cat repS1 := by
  intro A B f hf g
  let A' : RepA3 := A
  let B' : RepA3 := B
  let f' : RepA3Hom A' B' := f
  let g' : RepA3Hom A' repS1 := g
  let ell : Fin A'.d1 → Bool := fun i => g'.f1.toFun (basisVec i) ⟨0, Nat.zero_lt_one⟩
  rcases f2Lin_extend_functional f'.f1 (repA3_mono_inj1 f' hf) ell with ⟨w, hw⟩
  refine ⟨homToI1 B' w, ?_⟩
  apply repA3Hom_ext <;> intro x
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (f'.f1.toFun x) = g'.f1.toFun x ⟨0, Nat.zero_lt_one⟩
    rw [hw x]
    exact (f2Lin_to1_eq_dot g'.f1 x).symm
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

private lemma isInj_repI2 : IsInj repA3Cat repI2 := by
  intro A B f hf g
  let A' : RepA3 := A
  let B' : RepA3 := B
  let f' : RepA3Hom A' B' := f
  let g' : RepA3Hom A' repI2 := g
  let ell : Fin A'.d2 → Bool := fun i => g'.f2.toFun (basisVec i) ⟨0, Nat.zero_lt_one⟩
  rcases f2Lin_extend_functional f'.f2 (repA3_mono_inj2 f' hf) ell with ⟨w, hw⟩
  refine ⟨homToI2 B' w, ?_⟩
  apply repA3Hom_ext <;> intro x
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (B'.a1.toFun (f'.f1.toFun x)) = g'.f1.toFun x ⟨0, Nat.zero_lt_one⟩
    calc dot w (B'.a1.toFun (f'.f1.toFun x))
        = dot w (f'.f2.toFun (A'.a1.toFun x)) := by rw [← f'.comm1]
      _ = dot ell (A'.a1.toFun x) := hw (A'.a1.toFun x)
      _ = g'.f2.toFun (A'.a1.toFun x) ⟨0, Nat.zero_lt_one⟩ := (f2Lin_to1_eq_dot g'.f2 (A'.a1.toFun x)).symm
      _ = g'.f1.toFun x ⟨0, Nat.zero_lt_one⟩ := by rw [g'.comm1]; rfl
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (f'.f2.toFun x) = g'.f2.toFun x ⟨0, Nat.zero_lt_one⟩
    rw [hw x]
    exact (f2Lin_to1_eq_dot g'.f2 x).symm
  · funext i; exact Fin.elim0 i

private lemma isInj_repP1 : IsInj repA3Cat repP1 := by
  intro A B f hf g
  let A' : RepA3 := A
  let B' : RepA3 := B
  let f' : RepA3Hom A' B' := f
  let g' : RepA3Hom A' repP1 := g
  let ell : Fin A'.d3 → Bool := fun i => g'.f3.toFun (basisVec i) ⟨0, Nat.zero_lt_one⟩
  rcases f2Lin_extend_functional f'.f3 (repA3_mono_inj3 f' hf) ell with ⟨w, hw⟩
  refine ⟨homToI3 B' w, ?_⟩
  apply repA3Hom_ext <;> intro x
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (B'.a2.toFun (B'.a1.toFun (f'.f1.toFun x))) = g'.f1.toFun x ⟨0, Nat.zero_lt_one⟩
    calc dot w (B'.a2.toFun (B'.a1.toFun (f'.f1.toFun x)))
        = dot w (f'.f3.toFun (A'.a2.toFun (A'.a1.toFun x))) := by rw [← f'.comm1, ← f'.comm2]
      _ = dot ell (A'.a2.toFun (A'.a1.toFun x)) := hw (A'.a2.toFun (A'.a1.toFun x))
      _ = g'.f3.toFun (A'.a2.toFun (A'.a1.toFun x)) ⟨0, Nat.zero_lt_one⟩ :=
            (f2Lin_to1_eq_dot g'.f3 (A'.a2.toFun (A'.a1.toFun x))).symm
      _ = g'.f1.toFun x ⟨0, Nat.zero_lt_one⟩ := by rw [g'.comm2, g'.comm1]; rfl
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (B'.a2.toFun (f'.f2.toFun x)) = g'.f2.toFun x ⟨0, Nat.zero_lt_one⟩
    calc dot w (B'.a2.toFun (f'.f2.toFun x))
        = dot w (f'.f3.toFun (A'.a2.toFun x)) := by rw [← f'.comm2]
      _ = dot ell (A'.a2.toFun x) := hw (A'.a2.toFun x)
      _ = g'.f3.toFun (A'.a2.toFun x) ⟨0, Nat.zero_lt_one⟩ :=
            (f2Lin_to1_eq_dot g'.f3 (A'.a2.toFun x)).symm
      _ = g'.f2.toFun x ⟨0, Nat.zero_lt_one⟩ := by rw [g'.comm2]; rfl
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    show dot w (f'.f3.toFun x) = g'.f3.toFun x ⟨0, Nat.zero_lt_one⟩
    rw [hw x]
    exact (f2Lin_to1_eq_dot g'.f3 x).symm

-- ============================================================================
-- Section 4: Abstract Biproducts in `ModCat` & Concrete `repBiprod`
-- ============================================================================

private structure Biproduct (C : ModCat) (M N : C.Obj) where
  obj : C.Obj
  inl : C.Hom M obj
  inr : C.Hom N obj
  fst : C.Hom obj M
  snd : C.Hom obj N
  fst_inl : C.comp fst inl = C.id M
  snd_inr : C.comp snd inr = C.id N
  fst_inr : C.comp fst inr = C.zero N M
  snd_inl : C.comp snd inl = C.zero M N
  id_decomp : C.add (C.comp inl fst) (C.comp inr snd) = C.id obj

private lemma isProj_biproduct {C : ModCat} {M N : C.Obj} (bp : Biproduct C M N)
    (hM : IsProj C M) (hN : IsProj C N) : IsProj C bp.obj := by
  intro A B g hg f
  rcases hM g hg (C.comp f bp.inl) with ⟨h1, hh1⟩
  rcases hN g hg (C.comp f bp.inr) with ⟨h2, hh2⟩
  refine ⟨C.add (C.comp h1 bp.fst) (C.comp h2 bp.snd), ?_⟩
  rw [C.comp_add, C.comp_assoc, hh1, C.comp_assoc, hh2,
      ← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bp.id_decomp, C.comp_id]

private lemma isInj_biproduct {C : ModCat} {M N : C.Obj} (bp : Biproduct C M N)
    (hM : IsInj C M) (hN : IsInj C N) : IsInj C bp.obj := by
  intro A B f hf g
  rcases hM f hf (C.comp bp.fst g) with ⟨h1, hh1⟩
  rcases hN f hf (C.comp bp.snd g) with ⟨h2, hh2⟩
  refine ⟨C.add (C.comp bp.inl h1) (C.comp bp.inr h2), ?_⟩
  rw [C.add_comp, ← C.comp_assoc, hh1, ← C.comp_assoc, hh2,
      C.comp_assoc, C.comp_assoc, ← C.add_comp, bp.id_decomp, C.id_comp]

private lemma shortExact_biprod_add_right {C : ModCat} {A B D M : C.Obj}
    (bpB : Biproduct C B M) (bpD : Biproduct C D M)
    {f : C.Hom A B} {g : C.Hom B D} (hex : ShortExact C f g) :
    ShortExact C
      (C.comp bpB.inl f)
      (C.add (C.comp bpD.inl (C.comp g bpB.fst)) (C.comp bpD.inr bpB.snd)) := by
  let f' := C.comp bpB.inl f
  let g' := C.add (C.comp bpD.inl (C.comp g bpB.fst)) (C.comp bpD.inr bpB.snd)
  have hg'_fst : C.comp bpD.fst g' = C.comp g bpB.fst := by
    dsimp only [g']
    rw [C.comp_add, C.comp_assoc, bpD.fst_inl, C.id_comp,
        C.comp_assoc, bpD.fst_inr, C.zero_comp, cat_add_zero]
  have hg'_snd : C.comp bpD.snd g' = bpB.snd := by
    dsimp only [g']
    rw [C.comp_add, C.comp_assoc, bpD.snd_inl, C.zero_comp,
        C.comp_assoc, bpD.snd_inr, C.id_comp, C.zero_add]
  have hg'_inl : C.comp g' bpB.inl = C.comp bpD.inl g := by
    dsimp only [g']
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, bpB.fst_inl, C.comp_id,
        ← C.comp_assoc, bpB.snd_inl, C.comp_zero, cat_add_zero]
  have hg'_inr : C.comp g' bpB.inr = bpD.inr := by
    dsimp only [g']
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, bpB.fst_inr,
        C.comp_zero, C.comp_zero, ← C.comp_assoc, bpB.snd_inr, C.comp_id, C.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    have h1 := congrArg (C.comp bpB.fst) h
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        bpB.fst_inl, C.id_comp] at h1
    exact hex.mono W u v h1
  · intro W u v h
    have h1 := congrArg (fun t => C.comp t bpB.inl) h
    rw [← C.comp_assoc, ← C.comp_assoc, hg'_inl, C.comp_assoc, C.comp_assoc] at h1
    have h1' := hex.epi W (C.comp u bpD.inl) (C.comp v bpD.inl) h1
    have h2 := congrArg (fun t => C.comp t bpB.inr) h
    rw [← C.comp_assoc, ← C.comp_assoc, hg'_inr] at h2
    calc u = C.comp u (C.id bpD.obj) := (C.comp_id u).symm
      _ = C.add (C.comp (C.comp u bpD.inl) bpD.fst) (C.comp (C.comp u bpD.inr) bpD.snd) := by
          rw [← bpD.id_decomp, C.comp_add, C.comp_assoc, C.comp_assoc]
      _ = C.add (C.comp (C.comp v bpD.inl) bpD.fst) (C.comp (C.comp v bpD.inr) bpD.snd) := by rw [h1', h2]
      _ = v := by
          rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bpD.id_decomp, C.comp_id]
  · change C.comp g' (C.comp bpB.inl f) = C.zero A bpD.obj
    rw [C.comp_assoc, hg'_inl, ← C.comp_assoc, hex.comp_eq_zero, C.comp_zero]
  · intro W u hu
    have hu1 : C.comp g (C.comp bpB.fst u) = C.zero W D := by
      rw [C.comp_assoc, ← hg'_fst, ← C.comp_assoc, hu, C.comp_zero]
    have hu2 : C.comp bpB.snd u = C.zero W M := by
      rw [← hg'_snd, ← C.comp_assoc, hu, C.comp_zero]
    rcases hex.ker_univ (C.comp bpB.fst u) hu1 with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    calc C.comp (C.comp bpB.inl f) v
        = C.comp bpB.inl (C.comp bpB.fst u) := by rw [← C.comp_assoc, hv]
      _ = C.add (C.comp bpB.inl (C.comp bpB.fst u)) (C.comp bpB.inr (C.comp bpB.snd u)) := by
          rw [hu2, C.comp_zero, cat_add_zero]
      _ = u := by
          rw [C.comp_assoc, C.comp_assoc, ← C.add_comp, bpB.id_decomp, C.id_comp]
  · intro W v hv
    have hv1 : C.comp (C.comp v bpB.inl) f = C.zero A W := by
      rw [← C.comp_assoc]; exact hv
    rcases hex.coker_univ (C.comp v bpB.inl) hv1 with ⟨u1, hu1⟩
    refine ⟨C.add (C.comp u1 bpD.fst) (C.comp (C.comp v bpB.inr) bpD.snd), ?_⟩
    change C.comp (C.add (C.comp u1 bpD.fst) (C.comp (C.comp v bpB.inr) bpD.snd)) g' = v
    rw [C.add_comp, ← C.comp_assoc u1 bpD.fst g', hg'_fst, C.comp_assoc, hu1,
        ← C.comp_assoc (C.comp v bpB.inr) bpD.snd g', hg'_snd,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_add,
        bpB.id_decomp, C.comp_id]

private lemma shortExact_biprod_add_left {C : ModCat} {M A B D : C.Obj}
    (bpB : Biproduct C M B) (bpD : Biproduct C M D)
    {f : C.Hom A B} {g : C.Hom B D} (hex : ShortExact C f g) :
    ShortExact C
      (C.comp bpB.inr f)
      (C.add (C.comp bpD.inl bpB.fst) (C.comp bpD.inr (C.comp g bpB.snd))) := by
  let f' := C.comp bpB.inr f
  let g' := C.add (C.comp bpD.inl bpB.fst) (C.comp bpD.inr (C.comp g bpB.snd))
  have hg'_fst : C.comp bpD.fst g' = bpB.fst := by
    dsimp only [g']
    rw [C.comp_add, C.comp_assoc, bpD.fst_inl, C.id_comp,
        C.comp_assoc, bpD.fst_inr, C.zero_comp, cat_add_zero]
  have hg'_snd : C.comp bpD.snd g' = C.comp g bpB.snd := by
    dsimp only [g']
    rw [C.comp_add, C.comp_assoc, bpD.snd_inl, C.zero_comp,
        C.comp_assoc, bpD.snd_inr, C.id_comp, C.zero_add]
  have hg'_inl : C.comp g' bpB.inl = bpD.inl := by
    dsimp only [g']
    rw [C.add_comp, ← C.comp_assoc, bpB.fst_inl, C.comp_id,
        ← C.comp_assoc, ← C.comp_assoc, bpB.snd_inl, C.comp_zero, C.comp_zero, cat_add_zero]
  have hg'_inr : C.comp g' bpB.inr = C.comp bpD.inr g := by
    dsimp only [g']
    rw [C.add_comp, ← C.comp_assoc, bpB.fst_inr, C.comp_zero,
        ← C.comp_assoc, ← C.comp_assoc, bpB.snd_inr, C.comp_id, C.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    have h1 := congrArg (C.comp bpB.snd) h
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        bpB.snd_inr, C.id_comp] at h1
    exact hex.mono W u v h1
  · intro W u v h
    have h1 := congrArg (fun t => C.comp t bpB.inl) h
    rw [← C.comp_assoc, ← C.comp_assoc, hg'_inl] at h1
    have h2 := congrArg (fun t => C.comp t bpB.inr) h
    rw [← C.comp_assoc, ← C.comp_assoc, hg'_inr, C.comp_assoc, C.comp_assoc] at h2
    have h2' := hex.epi W (C.comp u bpD.inr) (C.comp v bpD.inr) h2
    calc u = C.comp u (C.id bpD.obj) := (C.comp_id u).symm
      _ = C.add (C.comp (C.comp u bpD.inl) bpD.fst) (C.comp (C.comp u bpD.inr) bpD.snd) := by
          rw [← bpD.id_decomp, C.comp_add, C.comp_assoc, C.comp_assoc]
      _ = C.add (C.comp (C.comp v bpD.inl) bpD.fst) (C.comp (C.comp v bpD.inr) bpD.snd) := by rw [h1, h2']
      _ = v := by
          rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bpD.id_decomp, C.comp_id]
  · change C.comp g' (C.comp bpB.inr f) = C.zero A bpD.obj
    rw [C.comp_assoc, hg'_inr, ← C.comp_assoc, hex.comp_eq_zero, C.comp_zero]
  · intro W u hu
    have hu1 : C.comp bpB.fst u = C.zero W M := by
      rw [← hg'_fst, ← C.comp_assoc, hu, C.comp_zero]
    have hu2 : C.comp g (C.comp bpB.snd u) = C.zero W D := by
      rw [C.comp_assoc, ← hg'_snd, ← C.comp_assoc, hu, C.comp_zero]
    rcases hex.ker_univ (C.comp bpB.snd u) hu2 with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    calc C.comp (C.comp bpB.inr f) v
        = C.comp bpB.inr (C.comp bpB.snd u) := by rw [← C.comp_assoc, hv]
      _ = C.add (C.comp bpB.inl (C.comp bpB.fst u)) (C.comp bpB.inr (C.comp bpB.snd u)) := by
          rw [hu1, C.comp_zero, C.zero_add]
      _ = u := by
          rw [C.comp_assoc, C.comp_assoc, ← C.add_comp, bpB.id_decomp, C.id_comp]
  · intro W v hv
    have hv2 : C.comp (C.comp v bpB.inr) f = C.zero A W := by
      rw [← C.comp_assoc]; exact hv
    rcases hex.coker_univ (C.comp v bpB.inr) hv2 with ⟨u2, hu2⟩
    refine ⟨C.add (C.comp (C.comp v bpB.inl) bpD.fst) (C.comp u2 bpD.snd), ?_⟩
    change C.comp (C.add (C.comp (C.comp v bpB.inl) bpD.fst) (C.comp u2 bpD.snd)) g' = v
    rw [C.add_comp, ← C.comp_assoc (C.comp v bpB.inl) bpD.fst g', hg'_fst,
        ← C.comp_assoc u2 bpD.snd g', hg'_snd, C.comp_assoc, hu2,
        ← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bpB.id_decomp, C.comp_id]

private lemma shortExact_biprod_inj_left {C : ModCat} {M A B D : C.Obj}
    (bpA : Biproduct C M A) (bpB : Biproduct C M B)
    {j : C.Hom A B} {q : C.Hom B D} (hex : ShortExact C j q) :
    ShortExact C
      (C.add (C.comp bpB.inl bpA.fst) (C.comp bpB.inr (C.comp j bpA.snd)))
      (C.comp q bpB.snd) := by
  let j' := C.add (C.comp bpB.inl bpA.fst) (C.comp bpB.inr (C.comp j bpA.snd))
  let q' := C.comp q bpB.snd
  have hj'_fst : C.comp bpB.fst j' = bpA.fst := by
    dsimp only [j']
    rw [C.comp_add, C.comp_assoc, bpB.fst_inl, C.id_comp,
        C.comp_assoc, bpB.fst_inr, C.zero_comp, cat_add_zero]
  have hj'_snd : C.comp bpB.snd j' = C.comp j bpA.snd := by
    dsimp only [j']
    rw [C.comp_add, C.comp_assoc, bpB.snd_inl, C.zero_comp,
        C.comp_assoc, bpB.snd_inr, C.id_comp, C.zero_add]
  have hj'_inl : C.comp j' bpA.inl = bpB.inl := by
    dsimp only [j']
    rw [C.add_comp, ← C.comp_assoc, bpA.fst_inl, C.comp_id,
        ← C.comp_assoc, ← C.comp_assoc, bpA.snd_inl, C.comp_zero, C.comp_zero, cat_add_zero]
  have hj'_inr : C.comp j' bpA.inr = C.comp bpB.inr j := by
    dsimp only [j']
    rw [C.add_comp, ← C.comp_assoc, bpA.fst_inr, C.comp_zero,
        ← C.comp_assoc, ← C.comp_assoc, bpA.snd_inr, C.comp_id, C.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    have h1 : C.comp bpA.fst u = C.comp bpA.fst v := by
      have hh := congrArg (C.comp bpB.fst) h
      change C.comp bpB.fst (C.comp j' u) = C.comp bpB.fst (C.comp j' v) at hh
      rw [C.comp_assoc bpB.fst j' u, C.comp_assoc bpB.fst j' v, hj'_fst] at hh
      exact hh
    have h2 : C.comp j (C.comp bpA.snd u) = C.comp j (C.comp bpA.snd v) := by
      have hh := congrArg (C.comp bpB.snd) h
      change C.comp bpB.snd (C.comp j' u) = C.comp bpB.snd (C.comp j' v) at hh
      rw [C.comp_assoc bpB.snd j' u, C.comp_assoc bpB.snd j' v, hj'_snd,
          ← C.comp_assoc j bpA.snd u, ← C.comp_assoc j bpA.snd v] at hh
      exact hh
    have h2' := hex.mono W (C.comp bpA.snd u) (C.comp bpA.snd v) h2
    calc u = C.comp (C.id bpA.obj) u := (C.id_comp u).symm
      _ = C.add (C.comp bpA.inl (C.comp bpA.fst u)) (C.comp bpA.inr (C.comp bpA.snd u)) := by
          rw [← bpA.id_decomp, C.add_comp, ← C.comp_assoc, ← C.comp_assoc]
      _ = C.add (C.comp bpA.inl (C.comp bpA.fst v)) (C.comp bpA.inr (C.comp bpA.snd v)) := by rw [h1, h2']
      _ = v := by
          rw [C.comp_assoc, C.comp_assoc, ← C.add_comp, bpA.id_decomp, C.id_comp]
  · intro W u v h
    have h1 := congrArg (fun t => C.comp t bpB.inr) h
    rw [← C.comp_assoc u (C.comp q bpB.snd) bpB.inr, ← C.comp_assoc v (C.comp q bpB.snd) bpB.inr,
        ← C.comp_assoc q bpB.snd bpB.inr, bpB.snd_inr, C.comp_id] at h1
    exact hex.epi W u v h1
  · change C.comp (C.comp q bpB.snd) j' = C.zero bpA.obj D
    rw [← C.comp_assoc q bpB.snd j', hj'_snd, C.comp_assoc, hex.comp_eq_zero, C.zero_comp]
  · intro W u hu
    have hu2 : C.comp q (C.comp bpB.snd u) = C.zero W D := by rw [C.comp_assoc]; exact hu
    rcases hex.ker_univ (C.comp bpB.snd u) hu2 with ⟨v2, hv2⟩
    refine ⟨C.add (C.comp bpA.inl (C.comp bpB.fst u)) (C.comp bpA.inr v2), ?_⟩
    change C.comp j' (C.add (C.comp bpA.inl (C.comp bpB.fst u)) (C.comp bpA.inr v2)) = u
    rw [C.comp_add, C.comp_assoc j' bpA.inl, hj'_inl, C.comp_assoc j' bpA.inr, hj'_inr,
        ← C.comp_assoc bpB.inr j v2, hv2,
        C.comp_assoc, C.comp_assoc, ← C.add_comp, bpB.id_decomp, C.id_comp]
  · intro W v hv
    have hv1 : C.comp v bpB.inl = C.zero M W := by
      have hh := congrArg (fun t => C.comp t bpA.inl) hv
      change C.comp (C.comp v j') bpA.inl = C.comp (C.zero bpA.obj W) bpA.inl at hh
      rw [← C.comp_assoc v j' bpA.inl, hj'_inl, C.zero_comp] at hh
      exact hh
    have hv2 : C.comp (C.comp v bpB.inr) j = C.zero A W := by
      have hh := congrArg (fun t => C.comp t bpA.inr) hv
      change C.comp (C.comp v j') bpA.inr = C.comp (C.zero bpA.obj W) bpA.inr at hh
      rw [← C.comp_assoc v j' bpA.inr, hj'_inr, C.comp_assoc, C.zero_comp] at hh
      exact hh
    rcases hex.coker_univ (C.comp v bpB.inr) hv2 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc C.comp u (C.comp q bpB.snd)
        = C.comp (C.comp v bpB.inr) bpB.snd := by rw [C.comp_assoc, hu]
      _ = C.add (C.comp (C.comp v bpB.inl) bpB.fst) (C.comp (C.comp v bpB.inr) bpB.snd) := by
          rw [hv1, C.zero_comp, C.zero_add]
      _ = v := by
          rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bpB.id_decomp, C.comp_id]

private lemma shortExact_biprod_inj_right {C : ModCat} {A B D M : C.Obj}
    (bpA : Biproduct C A M) (bpB : Biproduct C B M)
    {j : C.Hom A B} {q : C.Hom B D} (hex : ShortExact C j q) :
    ShortExact C
      (C.add (C.comp bpB.inl (C.comp j bpA.fst)) (C.comp bpB.inr bpA.snd))
      (C.comp q bpB.fst) := by
  let j' := C.add (C.comp bpB.inl (C.comp j bpA.fst)) (C.comp bpB.inr bpA.snd)
  let q' := C.comp q bpB.fst
  have hj'_fst : C.comp bpB.fst j' = C.comp j bpA.fst := by
    dsimp only [j']
    rw [C.comp_add, C.comp_assoc, bpB.fst_inl, C.id_comp,
        C.comp_assoc, bpB.fst_inr, C.zero_comp, cat_add_zero]
  have hj'_snd : C.comp bpB.snd j' = bpA.snd := by
    dsimp only [j']
    rw [C.comp_add, C.comp_assoc, bpB.snd_inl, C.zero_comp,
        C.comp_assoc, bpB.snd_inr, C.id_comp, C.zero_add]
  have hj'_inl : C.comp j' bpA.inl = C.comp bpB.inl j := by
    dsimp only [j']
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, bpA.fst_inl, C.comp_id,
        ← C.comp_assoc, bpA.snd_inl, C.comp_zero, cat_add_zero]
  have hj'_inr : C.comp j' bpA.inr = bpB.inr := by
    dsimp only [j']
    rw [C.add_comp, ← C.comp_assoc, ← C.comp_assoc, bpA.fst_inr, C.comp_zero, C.comp_zero,
        ← C.comp_assoc, bpA.snd_inr, C.comp_id, C.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    have h1 : C.comp j (C.comp bpA.fst u) = C.comp j (C.comp bpA.fst v) := by
      have hh := congrArg (C.comp bpB.fst) h
      change C.comp bpB.fst (C.comp j' u) = C.comp bpB.fst (C.comp j' v) at hh
      rw [C.comp_assoc bpB.fst j' u, C.comp_assoc bpB.fst j' v, hj'_fst,
          ← C.comp_assoc j bpA.fst u, ← C.comp_assoc j bpA.fst v] at hh
      exact hh
    have h1' := hex.mono W (C.comp bpA.fst u) (C.comp bpA.fst v) h1
    have h2 : C.comp bpA.snd u = C.comp bpA.snd v := by
      have hh := congrArg (C.comp bpB.snd) h
      change C.comp bpB.snd (C.comp j' u) = C.comp bpB.snd (C.comp j' v) at hh
      rw [C.comp_assoc bpB.snd j' u, C.comp_assoc bpB.snd j' v, hj'_snd] at hh
      exact hh
    calc u = C.comp (C.id bpA.obj) u := (C.id_comp u).symm
      _ = C.add (C.comp bpA.inl (C.comp bpA.fst u)) (C.comp bpA.inr (C.comp bpA.snd u)) := by
          rw [← bpA.id_decomp, C.add_comp, ← C.comp_assoc, ← C.comp_assoc]
      _ = C.add (C.comp bpA.inl (C.comp bpA.fst v)) (C.comp bpA.inr (C.comp bpA.snd v)) := by rw [h1', h2]
      _ = v := by
          rw [C.comp_assoc, C.comp_assoc, ← C.add_comp, bpA.id_decomp, C.id_comp]
  · intro W u v h
    have h1 := congrArg (fun t => C.comp t bpB.inl) h
    rw [← C.comp_assoc u (C.comp q bpB.fst) bpB.inl, ← C.comp_assoc v (C.comp q bpB.fst) bpB.inl,
        ← C.comp_assoc q bpB.fst bpB.inl, bpB.fst_inl, C.comp_id] at h1
    exact hex.epi W u v h1
  · change C.comp (C.comp q bpB.fst) j' = C.zero bpA.obj D
    rw [← C.comp_assoc q bpB.fst j', hj'_fst, C.comp_assoc, hex.comp_eq_zero, C.zero_comp]
  · intro W u hu
    have hu1 : C.comp q (C.comp bpB.fst u) = C.zero W D := by rw [C.comp_assoc]; exact hu
    rcases hex.ker_univ (C.comp bpB.fst u) hu1 with ⟨v1, hv1⟩
    refine ⟨C.add (C.comp bpA.inl v1) (C.comp bpA.inr (C.comp bpB.snd u)), ?_⟩
    change C.comp j' (C.add (C.comp bpA.inl v1) (C.comp bpA.inr (C.comp bpB.snd u))) = u
    rw [C.comp_add, C.comp_assoc j' bpA.inl, hj'_inl, ← C.comp_assoc bpB.inl j v1, hv1,
        C.comp_assoc j' bpA.inr, hj'_inr,
        C.comp_assoc, C.comp_assoc, ← C.add_comp, bpB.id_decomp, C.id_comp]
  · intro W v hv
    have hv1 : C.comp (C.comp v bpB.inl) j = C.zero A W := by
      have hh := congrArg (fun t => C.comp t bpA.inl) hv
      change C.comp (C.comp v j') bpA.inl = C.comp (C.zero bpA.obj W) bpA.inl at hh
      rw [← C.comp_assoc v j' bpA.inl, hj'_inl, C.comp_assoc, C.zero_comp] at hh
      exact hh
    have hv2 : C.comp v bpB.inr = C.zero M W := by
      have hh := congrArg (fun t => C.comp t bpA.inr) hv
      change C.comp (C.comp v j') bpA.inr = C.comp (C.zero bpA.obj W) bpA.inr at hh
      rw [← C.comp_assoc v j' bpA.inr, hj'_inr, C.zero_comp] at hh
      exact hh
    rcases hex.coker_univ (C.comp v bpB.inl) hv1 with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc C.comp u (C.comp q bpB.fst)
        = C.comp (C.comp v bpB.inl) bpB.fst := by rw [C.comp_assoc, hu]
      _ = C.add (C.comp (C.comp v bpB.inl) bpB.fst) (C.comp (C.comp v bpB.inr) bpB.snd) := by
          rw [hv2, C.zero_comp, cat_add_zero]
      _ = v := by
          rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_add, bpB.id_decomp, C.comp_id]

private def biprodSwap {C : ModCat} {M N : C.Obj}
    (bpMN : Biproduct C M N) (bpNM : Biproduct C N M) : C.Hom bpMN.obj bpNM.obj :=
  C.add (C.comp bpNM.inr bpMN.fst) (C.comp bpNM.inl bpMN.snd)

private lemma biprodSwap_inv {C : ModCat} {M N : C.Obj}
    (bpMN : Biproduct C M N) (bpNM : Biproduct C N M) :
    C.comp (biprodSwap bpNM bpMN) (biprodSwap bpMN bpNM) = C.id bpMN.obj := by
  dsimp only [biprodSwap]
  rw [C.add_comp, C.comp_add, C.comp_add]
  have t1 : C.comp (C.comp bpMN.inr bpNM.fst) (C.comp bpNM.inr bpMN.fst) = C.zero bpMN.obj bpMN.obj := by
    rw [C.comp_assoc, ← C.comp_assoc bpMN.inr bpNM.fst bpNM.inr, bpNM.fst_inr, C.comp_zero, C.zero_comp]
  have t2 : C.comp (C.comp bpMN.inr bpNM.fst) (C.comp bpNM.inl bpMN.snd) = C.comp bpMN.inr bpMN.snd := by
    rw [C.comp_assoc, ← C.comp_assoc bpMN.inr bpNM.fst bpNM.inl, bpNM.fst_inl, C.comp_id]
  have t3 : C.comp (C.comp bpMN.inl bpNM.snd) (C.comp bpNM.inr bpMN.fst) = C.comp bpMN.inl bpMN.fst := by
    rw [C.comp_assoc, ← C.comp_assoc bpMN.inl bpNM.snd bpNM.inr, bpNM.snd_inr, C.comp_id]
  have t4 : C.comp (C.comp bpMN.inl bpNM.snd) (C.comp bpNM.inl bpMN.snd) = C.zero bpMN.obj bpMN.obj := by
    rw [C.comp_assoc, ← C.comp_assoc bpMN.inl bpNM.snd bpNM.inl, bpNM.snd_inl, C.comp_zero, C.zero_comp]
  rw [t1, t2, t3, t4, C.zero_add, cat_add_zero, C.add_comm]
  exact bpMN.id_decomp

private lemma shortExact_postcomp_iso {C : ModCat} {A B D E : C.Obj}
    {f : C.Hom A B} {g : C.Hom B D} (hex : ShortExact C f g)
    (e : C.Hom D E) (eInv : C.Hom E D)
    (h1 : C.comp eInv e = C.id D) (h2 : C.comp e eInv = C.id E) :
    ShortExact C f (C.comp e g) := by
  refine ⟨hex.mono, ?_, ?_, ?_, ?_⟩
  · intro W u v huv
    have h' : C.comp (C.comp u e) g = C.comp (C.comp v e) g := by
      rw [← C.comp_assoc, ← C.comp_assoc]; exact huv
    have hue := hex.epi W (C.comp u e) (C.comp v e) h'
    calc u = C.comp (C.comp u e) eInv := by rw [← C.comp_assoc, h2, C.comp_id]
      _ = C.comp (C.comp v e) eInv := by rw [hue]
      _ = v := by rw [← C.comp_assoc, h2, C.comp_id]
  · rw [← C.comp_assoc, hex.comp_eq_zero, C.comp_zero]
  · intro W u hu
    have hu' : C.comp g u = C.zero W D := by
      have h3 := congrArg (C.comp eInv) hu
      rw [C.comp_assoc, C.comp_assoc, h1, C.id_comp, C.comp_zero] at h3
      exact h3
    exact hex.ker_univ u hu'
  · intro W v hv
    rcases hex.coker_univ v hv with ⟨u, hu⟩
    refine ⟨C.comp u eInv, ?_⟩
    rw [← C.comp_assoc, C.comp_assoc eInv e g, h1, C.id_comp, hu]

private lemma ext1Zero_biprod_of_inj_and_homZero {C : ModCat} {X M N : C.Obj}
    (bp : Biproduct C M N) (pc : ProjCover C X)
    (hM : IsInj C M) (hN : ∀ α : C.Hom pc.syz N, α = C.zero pc.syz N)
    (hX : X = bp.obj) : Ext1Zero C X pc X := by
  subst hX
  intro w
  rcases hM pc.ι pc.exact.mono (C.comp bp.fst w) with ⟨u1, hu1⟩
  have hw2 : C.comp bp.snd w = C.zero pc.syz N := hN _
  refine ⟨C.comp bp.inl u1, ?_⟩
  rw [← C.comp_assoc, hu1]
  calc C.comp bp.inl (C.comp bp.fst w)
      = C.add (C.comp bp.inl (C.comp bp.fst w)) (C.comp bp.inr (C.comp bp.snd w)) := by
        rw [hw2, C.comp_zero, cat_add_zero]
    _ = w := by
        rw [C.comp_assoc, C.comp_assoc, ← C.add_comp, bp.id_decomp, C.id_comp]

-- Concrete biproduct instance on `repA3Cat`
private def f2Inl (m n : Nat) : F2Lin m (m + n) where
  toFun := fun x i => if h : i.val < m then x ⟨i.val, h⟩ else false
  map_add := fun x y => by
    funext i
    rcases Decidable.em (i.val < m) with h | h <;> simp only [h, ↓reduceDIte, xorVec, Bool.xor_false]

private def f2Inr (m n : Nat) : F2Lin n (m + n) where
  toFun := fun x i =>
    if h : i.val < m then false
    else x ⟨i.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
  map_add := fun x y => by
    funext i
    rcases Decidable.em (i.val < m) with h | h <;> simp only [h, ↓reduceDIte, xorVec, Bool.xor_false]

private def f2Fst (m n : Nat) : F2Lin (m + n) m where
  toFun := fun x i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩
  map_add := fun _ _ => rfl

private def f2Snd (m n : Nat) : F2Lin (m + n) n where
  toFun := fun x i => x ⟨m + i.val, Nat.add_lt_add_left i.isLt m⟩
  map_add := fun _ _ => rfl

private def dsInl (M N : RepA3) : RepA3Hom M (repDirectSum M N) where
  f1 := f2Inl M.d1 N.d1
  f2 := f2Inl M.d2 N.d2
  f3 := f2Inl M.d3 N.d3
  comm1 := fun x => by
    funext i
    rcases Decidable.em (i.val < M.d2) with h | h
    · simp only [repDirectSum, f2Inl, h, ↓reduceDIte]
      congr 1; funext j; simp only [j.isLt, ↓reduceDIte]
    · simp only [repDirectSum, f2Inl, h, ↓reduceDIte]
      have hz' : (fun j : Fin N.d1 => if h' : M.d1 + j.val < M.d1 then x ⟨M.d1 + j.val, h'⟩ else false) =
          zeroVec N.d1 := by
        funext j; have hnot : ¬ (M.d1 + j.val < M.d1) := by omega
        simp only [hnot, ↓reduceDIte, zeroVec]
      show false = N.a1.toFun _ _
      rw [hz', f2Lin_map_zero]; rfl
  comm2 := fun x => by
    funext i
    rcases Decidable.em (i.val < M.d3) with h | h
    · simp only [repDirectSum, f2Inl, h, ↓reduceDIte]
      congr 1; funext j; simp only [j.isLt, ↓reduceDIte]
    · simp only [repDirectSum, f2Inl, h, ↓reduceDIte]
      have hz' : (fun j : Fin N.d2 => if h' : M.d2 + j.val < M.d2 then x ⟨M.d2 + j.val, h'⟩ else false) =
          zeroVec N.d2 := by
        funext j; have hnot : ¬ (M.d2 + j.val < M.d2) := by omega
        simp only [hnot, ↓reduceDIte, zeroVec]
      show false = N.a2.toFun _ _
      rw [hz', f2Lin_map_zero]; rfl

private def dsInr (M N : RepA3) : RepA3Hom N (repDirectSum M N) where
  f1 := f2Inr M.d1 N.d1
  f2 := f2Inr M.d2 N.d2
  f3 := f2Inr M.d3 N.d3
  comm1 := fun x => by
    funext i
    rcases Decidable.em (i.val < M.d2) with h | h
    · simp only [repDirectSum, f2Inr, h, ↓reduceDIte]
      have hz' : (fun j : Fin M.d1 => if h' : j.val < M.d1 then false else x ⟨j.val - M.d1, by omega⟩) =
          zeroVec M.d1 := by
        funext j; simp only [j.isLt, ↓reduceDIte, zeroVec]
      show false = M.a1.toFun _ _
      rw [hz', f2Lin_map_zero]; rfl
    · simp only [repDirectSum, f2Inr, h, ↓reduceDIte]
      congr 1; funext j; have hnot : ¬ (M.d1 + j.val < M.d1) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d1 j.val).symm
  comm2 := fun x => by
    funext i
    rcases Decidable.em (i.val < M.d3) with h | h
    · simp only [repDirectSum, f2Inr, h, ↓reduceDIte]
      have hz' : (fun j : Fin M.d2 => if h' : j.val < M.d2 then false else x ⟨j.val - M.d2, by omega⟩) =
          zeroVec M.d2 := by
        funext j; simp only [j.isLt, ↓reduceDIte, zeroVec]
      show false = M.a2.toFun _ _
      rw [hz', f2Lin_map_zero]; rfl
    · simp only [repDirectSum, f2Inr, h, ↓reduceDIte]
      congr 1; funext j; have hnot : ¬ (M.d2 + j.val < M.d2) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d2 j.val).symm

private def dsFst (M N : RepA3) : RepA3Hom (repDirectSum M N) M where
  f1 := f2Fst M.d1 N.d1
  f2 := f2Fst M.d2 N.d2
  f3 := f2Fst M.d3 N.d3
  comm1 := fun x => by funext i; simp only [repDirectSum, f2Fst, i.isLt, ↓reduceDIte]
  comm2 := fun x => by funext i; simp only [repDirectSum, f2Fst, i.isLt, ↓reduceDIte]

private def dsSnd (M N : RepA3) : RepA3Hom (repDirectSum M N) N where
  f1 := f2Snd M.d1 N.d1
  f2 := f2Snd M.d2 N.d2
  f3 := f2Snd M.d3 N.d3
  comm1 := fun x => by
    funext i; have hnot : ¬ (M.d2 + i.val < M.d2) := by omega
    simp only [repDirectSum, f2Snd, hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d2 i.val)
  comm2 := fun x => by
    funext i; have hnot : ¬ (M.d3 + i.val < M.d3) := by omega
    simp only [repDirectSum, f2Snd, hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d3 i.val)

private def repBiprod (M N : RepA3) : Biproduct repA3Cat M N where
  obj := repDirectSum M N
  inl := dsInl M N
  inr := dsInr M N
  fst := dsFst M N
  snd := dsSnd M N
  fst_inl := by
    apply repA3Hom_ext <;> (intro x; funext i; simp only [repA3Cat, f2LinComp, dsFst, dsInl, f2Fst, f2Inl, f2LinId, i.isLt, ↓reduceDIte])
  snd_inr := by
    apply repA3Hom_ext
    · intro x; funext i; have hnot : ¬ (M.d1 + i.val < M.d1) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInr, f2Snd, f2Inr, f2LinId, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d1 i.val)
    · intro x; funext i; have hnot : ¬ (M.d2 + i.val < M.d2) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInr, f2Snd, f2Inr, f2LinId, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d2 i.val)
    · intro x; funext i; have hnot : ¬ (M.d3 + i.val < M.d3) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInr, f2Snd, f2Inr, f2LinId, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left M.d3 i.val)
  fst_inr := by
    apply repA3Hom_ext <;> (intro x; funext i; simp only [repA3Cat, f2LinComp, dsFst, dsInr, f2Fst, f2Inr, f2LinZero, zeroVec, i.isLt, ↓reduceDIte])
  snd_inl := by
    apply repA3Hom_ext
    · intro x; funext i; have hnot : ¬ (M.d1 + i.val < M.d1) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInl, f2Snd, f2Inl, f2LinZero, zeroVec, hnot, ↓reduceDIte]
    · intro x; funext i; have hnot : ¬ (M.d2 + i.val < M.d2) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInl, f2Snd, f2Inl, f2LinZero, zeroVec, hnot, ↓reduceDIte]
    · intro x; funext i; have hnot : ¬ (M.d3 + i.val < M.d3) := by omega
      simp only [repA3Cat, f2LinComp, dsSnd, dsInl, f2Snd, f2Inl, f2LinZero, zeroVec, hnot, ↓reduceDIte]
  id_decomp := by
    apply repA3Hom_ext
    · intro x; funext i; rcases Decidable.em (i.val < M.d1) with h | h
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.xor_false]
        rfl
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.false_xor]
        congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
    · intro x; funext i; rcases Decidable.em (i.val < M.d2) with h | h
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.xor_false]
        rfl
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.false_xor]
        congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
    · intro x; funext i; rcases Decidable.em (i.val < M.d3) with h | h
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.xor_false]
        rfl
      · simp only [repA3Cat, f2LinAdd, f2LinComp, dsInl, dsFst, dsInr, dsSnd,
          f2Inl, f2Fst, f2Inr, f2Snd, f2LinId, xorVec, h, ↓reduceDIte, Bool.false_xor]
        congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))

-- ============================================================================
-- Section 5: Four Atomic Short Exact Sequences on `A_3`
-- ============================================================================

-- (1) 0 -> S_3 -> P_2 -> S_2 -> 0
private def iota_S3_P2 : RepA3Hom repS3 repP2 where
  f1 := f2LinZero 0 0
  f2 := f2LinZero 0 1
  f3 := f2LinId 1
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

private def pi_P2_S2 : RepA3Hom repP2 repS2 where
  f1 := f2LinZero 0 0
  f2 := f2LinId 1
  f3 := f2LinZero 1 0
  comm1 := fun _ => rfl
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private lemma exact_S3_P2_S2 : ShortExact repA3Cat iota_S3_P2 pi_P2_S2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    apply repA3Hom_ext <;> intro x
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · exact congrArg (fun t => t.f3.toFun x) h
  · intro W u v h
    let u' : RepA3Hom repS2 W := u
    let v' : RepA3Hom repS2 W := v
    apply repA3Hom_ext <;> intro x
    · funext i
      have hx : x = zeroVec repS2.d1 := by funext j; exact Fin.elim0 j
      show u'.f1.toFun x i = v'.f1.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
    · exact congrArg (fun t => t.f2.toFun x) h
    · funext i
      have hx : x = zeroVec repS2.d3 := by funext j; exact Fin.elim0 j
      show u'.f3.toFun x i = v'.f3.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
  · apply repA3Hom_ext <;> intro _
    · funext i; exact Fin.elim0 i
    · rfl
    · funext i; exact Fin.elim0 i
  · intro W u hu
    have hu2 : ∀ x, u.f2.toFun x = zeroVec 1 := fun x => congrArg (fun t => t.f2.toFun x) hu
    refine ⟨{ f1 := f2LinZero W.d1 0, f2 := f2LinZero W.d2 0, f3 := u.f3,
              comm1 := fun _ => by funext i; exact Fin.elim0 i,
              comm2 := fun x => by
                show u.f3.toFun (W.a2.toFun x) = zeroVec 1
                rw [u.comm2]; exact hu2 x }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · funext i; exact Fin.elim0 i
    · exact (hu2 x).symm
    · rfl
  · intro W v hv
    let v' : RepA3Hom repP2 W := v
    have hv3 : ∀ x, v'.f3.toFun x = zeroVec W.d3 := fun x => congrArg (fun t => t.f3.toFun x) hv
    refine ⟨{ f1 := f2LinZero 0 W.d1, f2 := v'.f2, f3 := f2LinZero 0 W.d3,
              comm1 := fun _ => by
                show v'.f2.toFun (zeroVec repP2.d2) = W.a1.toFun (zeroVec W.d1)
                rw [f2Lin_map_zero, f2Lin_map_zero],
              comm2 := fun x => by
                have h2 := v'.comm2 x
                rw [hv3 (repP2.a2.toFun x)] at h2
                exact h2 }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · funext i
      have hx : x = zeroVec repP2.d1 := by funext j; exact Fin.elim0 j
      show zeroVec W.d1 i = v'.f1.toFun x i
      rw [hx, f2Lin_map_zero]
    · rfl
    · exact (hv3 x).symm

-- (2) 0 -> S_2 -> I_2 -> S_1 -> 0
private def j_S2_I2 : RepA3Hom repS2 repI2 where
  f1 := f2LinZero 0 1
  f2 := f2LinId 1
  f3 := f2LinZero 0 0
  comm1 := fun _ => rfl
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private def q_I2_S1 : RepA3Hom repI2 repS1 where
  f1 := f2LinId 1
  f2 := f2LinZero 1 0
  f3 := f2LinZero 0 0
  comm1 := fun _ => by funext i; exact Fin.elim0 i
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private lemma exact_S2_I2_S1 : ShortExact repA3Cat j_S2_I2 q_I2_S1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    apply repA3Hom_ext <;> intro x
    · funext i; exact Fin.elim0 i
    · exact congrArg (fun t => t.f2.toFun x) h
    · funext i; exact Fin.elim0 i
  · intro W u v h
    let u' : RepA3Hom repS1 W := u
    let v' : RepA3Hom repS1 W := v
    apply repA3Hom_ext <;> intro x
    · exact congrArg (fun t => t.f1.toFun x) h
    · funext i
      have hx : x = zeroVec repS1.d2 := by funext j; exact Fin.elim0 j
      show u'.f2.toFun x i = v'.f2.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
    · funext i
      have hx : x = zeroVec repS1.d3 := by funext j; exact Fin.elim0 j
      show u'.f3.toFun x i = v'.f3.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
  · apply repA3Hom_ext <;> intro _
    · rfl
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  · intro W u hu
    have hu1 : ∀ x, u.f1.toFun x = zeroVec 1 := fun x => congrArg (fun t => t.f1.toFun x) hu
    refine ⟨{ f1 := f2LinZero W.d1 0, f2 := u.f2, f3 := f2LinZero W.d3 0,
              comm1 := fun x => by
                show u.f2.toFun (W.a1.toFun x) = zeroVec 1
                rw [u.comm1]; exact hu1 x,
              comm2 := fun _ => by funext i; exact Fin.elim0 i }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · exact (hu1 x).symm
    · rfl
    · funext i; exact Fin.elim0 i
  · intro W v hv
    let v' : RepA3Hom repI2 W := v
    have hv2 : ∀ x, v'.f2.toFun x = zeroVec W.d2 := fun x => congrArg (fun t => t.f2.toFun x) hv
    refine ⟨{ f1 := v'.f1, f2 := f2LinZero 0 W.d2, f3 := f2LinZero 0 W.d3,
              comm1 := fun x => by
                have h1 := v'.comm1 x
                rw [hv2 (repI2.a1.toFun x)] at h1
                exact h1,
              comm2 := fun _ => (f2Lin_map_zero W.a2).symm }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · rfl
    · exact (hv2 x).symm
    · funext i
      have hx : x = zeroVec repI2.d3 := by funext j; exact Fin.elim0 j
      show zeroVec W.d3 i = v'.f3.toFun x i
      rw [hx, f2Lin_map_zero]

-- (3) 0 -> P_2 -> P_1 -> S_1 -> 0
private def iota_P2_P1 : RepA3Hom repP2 repP1 where
  f1 := f2LinZero 0 1
  f2 := f2LinId 1
  f3 := f2LinId 1
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

private def pi_P1_S1 : RepA3Hom repP1 repS1 where
  f1 := f2LinId 1
  f2 := f2LinZero 1 0
  f3 := f2LinZero 1 0
  comm1 := fun _ => by funext i; exact Fin.elim0 i
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private lemma exact_P2_P1_S1 : ShortExact repA3Cat iota_P2_P1 pi_P1_S1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    apply repA3Hom_ext <;> intro x
    · funext i; exact Fin.elim0 i
    · exact congrArg (fun t => t.f2.toFun x) h
    · exact congrArg (fun t => t.f3.toFun x) h
  · intro W u v h
    let u' : RepA3Hom repS1 W := u
    let v' : RepA3Hom repS1 W := v
    apply repA3Hom_ext <;> intro x
    · exact congrArg (fun t => t.f1.toFun x) h
    · funext i
      have hx : x = zeroVec repS1.d2 := by funext j; exact Fin.elim0 j
      show u'.f2.toFun x i = v'.f2.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
    · funext i
      have hx : x = zeroVec repS1.d3 := by funext j; exact Fin.elim0 j
      show u'.f3.toFun x i = v'.f3.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
  · apply repA3Hom_ext <;> intro _
    · rfl
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  · intro W u hu
    have hu1 : ∀ x, u.f1.toFun x = zeroVec 1 := fun x => congrArg (fun t => t.f1.toFun x) hu
    refine ⟨{ f1 := f2LinZero W.d1 0, f2 := u.f2, f3 := u.f3,
              comm1 := fun x => by
                show u.f2.toFun (W.a1.toFun x) = zeroVec 1
                rw [u.comm1]; exact hu1 x,
              comm2 := u.comm2 }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · exact (hu1 x).symm
    · rfl
    · rfl
  · intro W v hv
    let v' : RepA3Hom repP1 W := v
    have hv2 : ∀ x, v'.f2.toFun x = zeroVec W.d2 := fun x => congrArg (fun t => t.f2.toFun x) hv
    have hv3 : ∀ x, v'.f3.toFun x = zeroVec W.d3 := fun x => congrArg (fun t => t.f3.toFun x) hv
    refine ⟨{ f1 := v'.f1, f2 := f2LinZero 0 W.d2, f3 := f2LinZero 0 W.d3,
              comm1 := fun x => by
                have h1 := v'.comm1 x
                rw [hv2 (repP1.a1.toFun x)] at h1
                exact h1,
              comm2 := fun _ => (f2Lin_map_zero W.a2).symm }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · rfl
    · exact (hv2 x).symm
    · exact (hv3 x).symm

-- (4) 0 -> S_3 -> P_1 -> I_2 -> 0
private def iota_S3_P1 : RepA3Hom repS3 repP1 where
  f1 := f2LinZero 0 1
  f2 := f2LinZero 0 1
  f3 := f2LinId 1
  comm1 := fun _ => rfl
  comm2 := fun _ => rfl

private def pi_P1_I2 : RepA3Hom repP1 repI2 where
  f1 := f2LinId 1
  f2 := f2LinId 1
  f3 := f2LinZero 1 0
  comm1 := fun _ => rfl
  comm2 := fun _ => by funext i; exact Fin.elim0 i

private lemma exact_S3_P1_I2 : ShortExact repA3Cat iota_S3_P1 pi_P1_I2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W u v h
    apply repA3Hom_ext <;> intro x
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · exact congrArg (fun t => t.f3.toFun x) h
  · intro W u v h
    let u' : RepA3Hom repI2 W := u
    let v' : RepA3Hom repI2 W := v
    apply repA3Hom_ext <;> intro x
    · exact congrArg (fun t => t.f1.toFun x) h
    · exact congrArg (fun t => t.f2.toFun x) h
    · funext i
      have hx : x = zeroVec repI2.d3 := by funext j; exact Fin.elim0 j
      show u'.f3.toFun x i = v'.f3.toFun x i
      rw [hx, f2Lin_map_zero, f2Lin_map_zero]
  · apply repA3Hom_ext <;> intro _
    · rfl
    · rfl
    · funext i; exact Fin.elim0 i
  · intro W u hu
    have hu1 : ∀ x, u.f1.toFun x = zeroVec 1 := fun x => congrArg (fun t => t.f1.toFun x) hu
    have hu2 : ∀ x, u.f2.toFun x = zeroVec 1 := fun x => congrArg (fun t => t.f2.toFun x) hu
    refine ⟨{ f1 := f2LinZero W.d1 0, f2 := f2LinZero W.d2 0, f3 := u.f3,
              comm1 := fun _ => by funext i; exact Fin.elim0 i,
              comm2 := fun x => by
                show u.f3.toFun (W.a2.toFun x) = zeroVec 1
                rw [u.comm2]; exact hu2 x }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · exact (hu1 x).symm
    · exact (hu2 x).symm
    · rfl
  · intro W v hv
    let v' : RepA3Hom repP1 W := v
    have hv3 : ∀ x, v'.f3.toFun x = zeroVec W.d3 := fun x => congrArg (fun t => t.f3.toFun x) hv
    refine ⟨{ f1 := v'.f1, f2 := v'.f2, f3 := f2LinZero 0 W.d3,
              comm1 := v'.comm1,
              comm2 := fun x => by
                have h2 := v'.comm2 x
                rw [hv3 (repP1.a2.toFun x)] at h2
                exact h2 }, ?_⟩
    apply repA3Hom_ext <;> intro x
    · rfl
    · rfl
    · exact (hv3 x).symm

-- ============================================================================
-- Section 6: Concrete Witnesses (Parts 4, 5, 6)
-- ============================================================================

private lemma hom_S3_S1_zero (α : RepA3Hom repS3 repS1) : α = repA3Cat.zero repS3 repS1 := by
  apply repA3Hom_ext <;> intro x
  · funext i
    have hx : x = zeroVec repS3.d1 := by funext j; exact Fin.elim0 j
    rw [hx, f2Lin_map_zero]; rfl
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

private lemma hom_S3_S2_zero (α : RepA3Hom repS3 repS2) : α = repA3Cat.zero repS3 repS2 := by
  apply repA3Hom_ext <;> intro x
  · funext i; exact Fin.elim0 i
  · funext i
    have hx : x = zeroVec repS3.d2 := by funext j; exact Fin.elim0 j
    rw [hx, f2Lin_map_zero]; rfl
  · funext i; exact Fin.elim0 i

private lemma part4_witness_S2 :
    ∃ (pc : ProjCover repA3Cat repS2) (ih : InjHull repA3Cat repS2),
      pc.syz = repS3 ∧ pc.P = repP2 ∧ ih.I = repI2 ∧ ih.cosyz = repS1 ∧
      ¬ IsProj repA3Cat repS2 ∧ ¬ IsInj repA3Cat repS2 ∧ IsIRigid repA3Cat repS2 pc ih := by
  let pc : ProjCover repA3Cat repS2 := ⟨repS3, repP2, iota_S3_P2, pi_P2_S2, isProj_repP2, exact_S3_P2_S2⟩
  let ih : InjHull repA3Cat repS2 := ⟨repI2, repS1, j_S2_I2, q_I2_S1, isInj_repI2, exact_S2_I2_S1⟩
  refine ⟨pc, ih, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hp
    rcases hp pi_P2_S2 exact_S3_P2_S2.epi (repA3Cat.id repS2) with ⟨s, hs⟩
    let s' : RepA3Hom repS2 repP2 := s
    have h1 := congrArg (fun t => t.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩) hs
    have h2 := congrFun (s'.comm2 vec1) ⟨0, Nat.zero_lt_one⟩
    change s'.f3.toFun (zeroVec repS2.d3) ⟨0, Nat.zero_lt_one⟩ = s'.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩ at h2
    rw [f2Lin_map_zero] at h2
    change s'.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩ = true at h1
    rw [h1] at h2
    cases h2
  · intro hi
    rcases hi j_S2_I2 exact_S2_I2_S1.mono (repA3Cat.id repS2) with ⟨r, hr⟩
    have h1 := congrArg (fun t => t.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩) hr
    have h2 := congrFun (r.comm1 vec1) ⟨0, Nat.zero_lt_one⟩
    change r.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩ = zeroVec 1 ⟨0, Nat.zero_lt_one⟩ at h2
    change r.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩ = true at h1
    rw [h1] at h2
    cases h2
  · intro w
    refine ⟨repA3Cat.zero repP2 repS2, ?_⟩
    have hz : repA3Cat.comp (repA3Cat.zero repP2 repS2) iota_S3_P2 = repA3Cat.zero repS3 repS2 :=
      repA3Cat.zero_comp iota_S3_P2
    exact hz.trans (hom_S3_S2_zero w).symm
  · intro α _
    exact hom_S3_S1_zero α

private lemma part5_witness_S1S3 :
    ∃ (pc : ProjCover repA3Cat repS1S3) (ih : InjHull repA3Cat repS1S3),
      pc.syz = repP2 ∧ pc.P = repP1S3 ∧ ih.I = repS1P1 ∧ ih.cosyz = repI2 ∧
      Ext1Zero repA3Cat repS1S3 pc repS1S3 ∧ ¬ IsIRigid repA3Cat repS1S3 pc ih := by
  let bpP := repBiprod repP1 repS3
  let bpX := repBiprod repS1 repS3
  let bpI := repBiprod repS1 repP1
  let pc : ProjCover repA3Cat repS1S3 := {
    syz := repP2
    P := repP1S3
    ι := repA3Cat.comp bpP.inl iota_P2_P1
    π := repA3Cat.add (repA3Cat.comp bpX.inl (repA3Cat.comp pi_P1_S1 bpP.fst))
                      (repA3Cat.comp bpX.inr bpP.snd)
    proj := isProj_biproduct bpP isProj_repP1 isProj_repS3
    exact := shortExact_biprod_add_right bpP bpX exact_P2_P1_S1
  }
  let ih : InjHull repA3Cat repS1S3 := {
    I := repS1P1
    cosyz := repI2
    j := repA3Cat.add (repA3Cat.comp bpI.inl bpX.fst)
                      (repA3Cat.comp bpI.inr (repA3Cat.comp iota_S3_P1 bpX.snd))
    q := repA3Cat.comp pi_P1_I2 bpI.snd
    inj := isInj_biproduct bpI isInj_repS1 isInj_repP1
    exact := shortExact_biprod_inj_left bpX bpI exact_S3_P1_I2
  }
  refine ⟨pc, ih, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro w
    let w' : RepA3Hom repP2 repS1S3 := w
    have hw0 : w' = repA3Cat.zero repP2 repS1S3 := by
      apply repA3Hom_ext <;> intro x
      · funext i
        have hx : x = zeroVec repP2.d1 := by funext j; exact Fin.elim0 j
        rw [hx, f2Lin_map_zero]; rfl
      · funext i; exact Fin.elim0 i
      · have h2 := w'.comm2 x
        show w'.f3.toFun x = zeroVec 1
        rw [show x = repP2.a2.toFun x from rfl, h2]
        funext i
        have hwf : w'.f2.toFun x = zeroVec repS1S3.d2 := by funext j; exact Fin.elim0 j
        rw [hwf, f2Lin_map_zero]; rfl
    refine ⟨repA3Cat.zero repP1S3 repS1S3, ?_⟩
    have hz : repA3Cat.comp (repA3Cat.zero repP1S3 repS1S3) pc.ι = repA3Cat.zero repP2 repS1S3 :=
      repA3Cat.zero_comp pc.ι
    exact hz.trans hw0.symm
  · rintro ⟨_, hfac⟩
    let α : RepA3Hom repP2 repI2 := repA3Cat.comp pi_P1_I2 iota_P2_P1
    have hα0 : α = repA3Cat.zero repP2 repI2 :=
      hfac α ⟨repP1, isInj_repP1, iota_P2_P1, pi_P1_I2, rfl⟩
    have hval := congrArg (fun t => t.f2.toFun vec1 ⟨0, Nat.zero_lt_one⟩) hα0
    cases hval

private lemma part6_witness_top_soc :
    ∃ (pcY : ProjCover repA3Cat repP1S2) (ihY : InjHull repA3Cat repP1S2)
      (pcZ : ProjCover repA3Cat repP2I2) (ihZ : InjHull repA3Cat repP2I2),
      pcY.P = repP1P2 ∧ pcZ.P = repP1P2 ∧ ihY.I = repP1I2 ∧ ihZ.I = repP1I2 ∧
      IsIRigid repA3Cat repP1S2 pcY ihY ∧ ¬ IsIRigid repA3Cat repP2I2 pcZ ihZ ∧
      (∀ (f : repA3Cat.Hom repP1S2 repP2I2) (g : repA3Cat.Hom repP2I2 repP1S2),
         repA3Cat.comp g f ≠ repA3Cat.id repP1S2) := by
  let bpP := repBiprod repP1 repP2
  let bpY := repBiprod repP1 repS2
  let bpI := repBiprod repP1 repI2
  let bpZ := repBiprod repP2 repI2
  let bpI2P2 := repBiprod repI2 repP2
  let pcY : ProjCover repA3Cat repP1S2 := {
    syz := repS3
    P := repP1P2
    ι := repA3Cat.comp bpP.inr iota_S3_P2
    π := repA3Cat.add (repA3Cat.comp bpY.inl bpP.fst)
                      (repA3Cat.comp bpY.inr (repA3Cat.comp pi_P2_S2 bpP.snd))
    proj := isProj_biproduct bpP isProj_repP1 isProj_repP2
    exact := shortExact_biprod_add_left bpP bpY exact_S3_P2_S2
  }
  let ihY : InjHull repA3Cat repP1S2 := {
    I := repP1I2
    cosyz := repS1
    j := repA3Cat.add (repA3Cat.comp bpI.inl bpY.fst)
                      (repA3Cat.comp bpI.inr (repA3Cat.comp j_S2_I2 bpY.snd))
    q := repA3Cat.comp q_I2_S1 bpI.snd
    inj := isInj_biproduct bpI isInj_repP1 isInj_repI2
    exact := shortExact_biprod_inj_left bpY bpI exact_S2_I2_S1
  }
  let pcZ : ProjCover repA3Cat repP2I2 := {
    syz := repS3
    P := repP1P2
    ι := repA3Cat.comp bpP.inl iota_S3_P1
    π := repA3Cat.comp (biprodSwap bpI2P2 bpZ)
          (repA3Cat.add (repA3Cat.comp bpI2P2.inl (repA3Cat.comp pi_P1_I2 bpP.fst))
                        (repA3Cat.comp bpI2P2.inr bpP.snd))
    proj := isProj_biproduct bpP isProj_repP1 isProj_repP2
    exact := shortExact_postcomp_iso (shortExact_biprod_add_right bpP bpI2P2 exact_S3_P1_I2)
      (biprodSwap bpI2P2 bpZ) (biprodSwap bpZ bpI2P2)
      (biprodSwap_inv bpI2P2 bpZ) (biprodSwap_inv bpZ bpI2P2)
  }
  let ihZ : InjHull repA3Cat repP2I2 := {
    I := repP1I2
    cosyz := repS1
    j := repA3Cat.add (repA3Cat.comp bpI.inl (repA3Cat.comp iota_P2_P1 bpZ.fst))
                      (repA3Cat.comp bpI.inr bpZ.snd)
    q := repA3Cat.comp pi_P1_S1 bpI.fst
    inj := isInj_biproduct bpI isInj_repP1 isInj_repI2
    exact := shortExact_biprod_inj_right bpZ bpI exact_P2_P1_S1
  }
  refine ⟨pcY, ihY, pcZ, ihZ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨ext1Zero_biprod_of_inj_and_homZero bpY pcY isInj_repP1 hom_S3_S2_zero rfl, ?_⟩
    intro α _
    exact hom_S3_S1_zero α
  · rintro ⟨hext, _⟩
    let w : RepA3Hom repS3 repP2I2 := repA3Cat.comp bpZ.inl iota_S3_P2
    rcases hext w with ⟨u, hu⟩
    let u' : RepA3Hom repP1P2 repP2I2 := u
    have h1 := congrArg (fun t => t.f3.toFun vec1 ⟨0, Nat.zero_lt_one⟩) hu
    have hcomp_zero : ∀ x, repP2I2.a2.toFun (repP2I2.a1.toFun x) = zeroVec repP2I2.d3 := by
      intro x
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]; rfl
    let v1 : Fin repP1P2.d1 → Bool := fun _ => true
    have he1_img : repP1P2.a2.toFun (repP1P2.a1.toFun v1) = pcZ.ι.f3.toFun vec1 := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have hlhs : (repA3Cat.comp u pcZ.ι).f3.toFun vec1 ⟨0, Nat.zero_lt_one⟩ = false := by
      show u'.f3.toFun (pcZ.ι.f3.toFun vec1) ⟨0, Nat.zero_lt_one⟩ = false
      rw [← he1_img, u'.comm2, u'.comm1, hcomp_zero]
      rfl
    have hrhs : w.f3.toFun vec1 ⟨0, Nat.zero_lt_one⟩ = true := rfl
    rw [hlhs, hrhs] at h1
    cases h1
  · intro f g hgf
    let f' : RepA3Hom repP1S2 repP2I2 := f
    let g' : RepA3Hom repP2I2 repP1S2 := g
    let v1 : Fin repP1S2.d1 → Bool := fun _ => true
    have hcomp_zero : ∀ x, repP2I2.a2.toFun (repP2I2.a1.toFun x) = zeroVec repP2I2.d3 := by
      intro x
      funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]; rfl
    have hgf3 := congrArg (fun t => t.f3.toFun (repP1S2.a2.toFun (repP1S2.a1.toFun v1)) ⟨0, Nat.zero_lt_one⟩) hgf
    have hlhs : (repA3Cat.comp g f).f3.toFun (repP1S2.a2.toFun (repP1S2.a1.toFun v1)) ⟨0, Nat.zero_lt_one⟩ = false := by
      show g'.f3.toFun (f'.f3.toFun (repP1S2.a2.toFun (repP1S2.a1.toFun v1))) ⟨0, Nat.zero_lt_one⟩ = false
      rw [f'.comm2, f'.comm1, hcomp_zero, f2Lin_map_zero]
      rfl
    have hrhs : (repA3Cat.id repP1S2).f3.toFun (repP1S2.a2.toFun (repP1S2.a1.toFun v1)) ⟨0, Nat.zero_lt_one⟩ = true := rfl
    rw [hlhs, hrhs] at hgf3
    cases hgf3

end OMA.P_mo_514150

theorem OMA.solution : type_of% @OMA.S_mo_514150.main := by
  open OMA.S_mo_514150 in
  open OMA.P_mo_514150 in
  exact ⟨factors_equiv, irigid_iff_orbit_diff_surj, proj_and_inj_irigid,
         part4_witness_S2, part5_witness_S1S3, part6_witness_top_soc⟩
