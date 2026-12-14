import OMAStatements.S_mo_354692

open OMA.S_mo_354692

namespace OMA.P_mo_354692

-- Section 1: Abelian group and sign helpers

lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

lemma ab_add_right_neg (A : AbGrp) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [A.add_left_neg, A.add_zero]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h
  exact h.symm

lemma ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) :=
  (abNeg (abId A)).map_add a b

lemma ab_eq_of_add_neg_eq_zero (A : AbGrp) (a b : A.carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun w => A.add w b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

lemma ab_add_assoc4 (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

lemma ab_add_cancel_mid (A : AbGrp) (a b c d : A.carrier)
    (h : A.add b c = A.zero) :
    A.add (A.add a b) (A.add c d) = A.add a d := by
  rw [A.add_assoc a b (A.add c d), ← A.add_assoc b c d, h, A.zero_add]

lemma abHom_map_zero {A B : AbGrp} (g : AbHom A B) : g.toFun A.zero = B.zero := by
  have h0 := g.map_add A.zero A.zero
  rw [A.add_zero] at h0
  have h1 := congrArg (B.add (B.neg (g.toFun A.zero))) h0
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1.symm

lemma abHom_map_neg {A B : AbGrp} (g : AbHom A B) (a : A.carrier) :
    g.toFun (A.neg a) = B.neg (g.toFun a) := by
  have h0 : B.add (g.toFun (A.neg a)) (g.toFun a) = B.zero := by
    rw [← g.map_add, A.add_left_neg, abHom_map_zero]
  have h1 := congrArg (fun w => B.add w (B.neg (g.toFun a))) h0
  rw [B.add_assoc, ab_add_right_neg, B.add_zero, B.zero_add] at h1
  exact h1

def abSignVal (A : AbGrp) (n : Nat) (x : A.carrier) : A.carrier :=
  if n % 2 = 0 then x else A.neg x

lemma signHom_toFun {A B : AbGrp} (n : Nat) (f : AbHom A B) (x : A.carrier) :
    (signHom n f).toFun x = abSignVal B n (f.toFun x) := by
  unfold signHom abSignVal
  by_cases h : n % 2 = 0 <;> simp [h, abNeg]

lemma abSignVal_zero (A : AbGrp) (x : A.carrier) : abSignVal A 0 x = x := rfl

lemma abSignVal_succ (A : AbGrp) (n : Nat) (x : A.carrier) :
    abSignVal A (n + 1) x = A.neg (abSignVal A n x) := by
  unfold abSignVal
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, ab_neg_neg]

lemma abSignVal_add (A : AbGrp) (m n : Nat) (x : A.carrier) :
    abSignVal A (m + n) x = abSignVal A m (abSignVal A n x) := by
  unfold abSignVal
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h, ab_neg_neg]

lemma abSignVal_add_comm (A : AbGrp) (m n : Nat) (x : A.carrier) :
    abSignVal A m (abSignVal A n x) = abSignVal A n (abSignVal A m x) := by
  rw [← abSignVal_add, ← abSignVal_add, Nat.add_comm]

lemma abSignVal_twice (A : AbGrp) (n : Nat) (x : A.carrier) :
    abSignVal A n (abSignVal A n x) = x := by
  rw [← abSignVal_add]
  unfold abSignVal
  have h : (n + n) % 2 = 0 := by omega
  simp [h]

lemma abSignVal_double_add (A : AbGrp) (m n : Nat) (x : A.carrier) :
    abSignVal A (m + (n + n)) x = abSignVal A m x := by
  rw [abSignVal_add, abSignVal_add, abSignVal_twice]

lemma abSignVal_neg (A : AbGrp) (n : Nat) (x : A.carrier) :
    abSignVal A n (A.neg x) = A.neg (abSignVal A n x) := by
  unfold abSignVal
  by_cases h : n % 2 = 0 <;> simp [h]

lemma abSignVal_ab_zero (A : AbGrp) (n : Nat) :
    abSignVal A n A.zero = A.zero := by
  unfold abSignVal
  by_cases h : n % 2 = 0 <;> simp [h, ab_neg_zero]

lemma abSignVal_ab_add (A : AbGrp) (n : Nat) (x y : A.carrier) :
    abSignVal A n (A.add x y) = A.add (abSignVal A n x) (abSignVal A n y) := by
  unfold abSignVal
  by_cases h : n % 2 = 0 <;> simp [h, ab_neg_add]

lemma abHom_map_signVal {A B : AbGrp} (g : AbHom A B) (n : Nat) (x : A.carrier) :
    g.toFun (abSignVal A n x) = abSignVal B n (g.toFun x) := by
  unfold abSignVal
  by_cases h : n % 2 = 0 <;> simp [h, abHom_map_neg]

lemma abSignVal_cancel_succ (A : AbGrp) (n : Nat) (x : A.carrier) :
    A.add (abSignVal A n x) (abSignVal A (n + 1) x) = A.zero := by
  rw [abSignVal_succ, ab_add_right_neg]

lemma abSignVal_cancel_succ' (A : AbGrp) (n : Nat) (x : A.carrier) :
    A.add (abSignVal A (n + 1) x) (abSignVal A n x) = A.zero := by
  rw [abSignVal_succ, A.add_left_neg]

-- Section 2: Cast transport lemmas

lemma abHom_cast_cod {A : AbGrp} {B : Nat → AbGrp} {a b : Nat} (h : a = b)
    (g : AbHom A (B a)) (x : A.carrier) :
    ((h ▸ g : AbHom A (B b))).toFun x = h ▸ (g.toFun x) := by
  cases h; rfl

lemma abCast_add {B : Nat → AbGrp} {a b : Nat} (h : a = b) (x y : (B a).carrier) :
    (h ▸ ((B a).add x y) : (B b).carrier) = (B b).add (h ▸ x) (h ▸ y) := by
  cases h; rfl

lemma abCast_neg {B : Nat → AbGrp} {a b : Nat} (h : a = b) (x : (B a).carrier) :
    (h ▸ ((B a).neg x) : (B b).carrier) = (B b).neg (h ▸ x) := by
  cases h; rfl

lemma abCast_zero {B : Nat → AbGrp} {a b : Nat} (h : a = b) :
    (h ▸ (B a).zero : (B b).carrier) = (B b).zero := by
  cases h; rfl

lemma abCast_signVal {B : Nat → AbGrp} {a b : Nat} (h : a = b) (n : Nat) (x : (B a).carrier) :
    (h ▸ abSignVal (B a) n x : (B b).carrier) = abSignVal (B b) n (h ▸ x) := by
  cases h; rfl

lemma abCast_trans {B : Nat → Type} {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : B a) :
    (h2 ▸ (h1 ▸ x) : B c) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

lemma abCast_irrel {B : Nat → Type} {a b : Nat} (h1 h2 : a = b) (x : B a) :
    (h1 ▸ x : B b) = h2 ▸ x := rfl

lemma cochain_d_cast (F : CochainComplex) {a b : Nat} (h : a = b) (x : (F.obj a).carrier) :
    (F.d b).toFun (h ▸ x) = (congrArg (· + 1) h) ▸ ((F.d a).toFun x) := by
  cases h; rfl

lemma homCochain_comp_cast {F G : CochainComplex} {q : Nat} (g : HomCochain F G q)
    {a b : Nat} (h : a = b) (x : (F.obj a).carrier) :
    (g.comp b).toFun (h ▸ x) = (congrArg (· + q) h) ▸ ((g.comp a).toFun x) := by
  cases h; rfl

lemma homCochain_cast_toFun {E G : CochainComplex} {d1 d2 : Nat} (hd : d1 = d2)
    (c : HomCochain E G d1) (m : Nat) (x : (E.obj m).carrier) :
    (((hd ▸ c : HomCochain E G d2).comp m).toFun x) =
      (congrArg (m + ·) hd) ▸ ((c.comp m).toFun x) := by
  cases hd; rfl

lemma coverSubset_cast {I : Type} {k1 k2 : Nat} (hk : k1 = k2)
    (σ : Fin (k2 + 1) → I) (V : List I) (hV : CoverSubset (simplexList k2 σ) V) :
    CoverSubset (simplexList k1 (fun j => σ ⟨j.val, hk ▸ j.isLt⟩)) V := by
  subst hk; exact hV

lemma cechHom_cast_k_toFun {I : Type} {E F : PresheafComplex I} {k1 k2 l : Nat}
    (hk : k1 = k2) (c : CechHom E F k1 l) (σ : Fin (k2 + 1) → I)
    (V : List I) (hV : CoverSubset (simplexList k2 σ) V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((hk ▸ c : CechHom E F k2 l) σ).app V hV).comp m).toFun x =
      (((c (fun j => σ ⟨j.val, hk ▸ j.isLt⟩)).app V (coverSubset_cast hk σ V hV)).comp m).toFun x := by
  subst hk; rfl

lemma cechHom_cast_kl_toFun {I : Type} {E F : PresheafComplex I} {k1 k2 l1 l2 : Nat}
    (hk : k1 = k2) (hl : l2 = l1) (c : CechHom E F k1 l1) (σ : Fin (k2 + 1) → I)
    (V : List I) (hV : CoverSubset (simplexList k2 σ) V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((hk ▸ (hl ▸ c : CechHom E F k1 l2)) σ).app V hV).comp m).toFun x =
      (congrArg (m + ·) hl.symm) ▸
        (((c (fun j => σ ⟨j.val, hk ▸ j.isLt⟩)).app V (coverSubset_cast hk σ V hV)).comp m).toFun x := by
  subst hk; subst hl; rfl

-- Section 3: HomCochain operations and Part 1

lemma homZero_toFun (E F : CochainComplex) (p m : Nat) (x : (E.obj m).carrier) :
    ((homZero E F p).comp m).toFun x = (F.obj (m + p)).zero := rfl

lemma homAdd_toFun {E F : CochainComplex} {p : Nat} (f g : HomCochain E F p)
    (m : Nat) (x : (E.obj m).carrier) :
    ((homAdd f g).comp m).toFun x =
      (F.obj (m + p)).add ((f.comp m).toFun x) ((g.comp m).toFun x) := rfl

lemma homSign_toFun {E F : CochainComplex} {p : Nat} (n : Nat) (f : HomCochain E F p)
    (m : Nat) (x : (E.obj m).carrier) :
    ((homSign n f).comp m).toFun x = abSignVal (F.obj (m + p)) n ((f.comp m).toFun x) :=
  signHom_toFun n (f.comp m) x

lemma homDiff_toFun {E F : CochainComplex} {p : Nat} (f : HomCochain E F p)
    (m : Nat) (x : (E.obj m).carrier) :
    ((homDiff f).comp m).toFun x =
      (F.obj (m + (p + 1))).add
        ((F.d (m + p)).toFun ((f.comp m).toFun x))
        (abSignVal (F.obj (m + (p + 1))) (p + 1)
          ((Nat.add_right_comm m 1 p ▸ ((f.comp (m + 1)).toFun ((E.d m).toFun x)) :
            (F.obj (m + (p + 1))).carrier))) := by
  dsimp [homDiff, abAdd, abComp, abNeg]
  rw [signHom_toFun, abHom_cast_cod, ← abSignVal_succ]

lemma homComp_toFun {E F G : CochainComplex} {p q : Nat}
    (g : HomCochain F G q) (f : HomCochain E F p) (m : Nat) (x : (E.obj m).carrier) :
    ((homComp g f).comp m).toFun x =
      (Nat.add_assoc m p q) ▸ ((g.comp (m + p)).toFun ((f.comp m).toFun x)) := by
  dsimp [homComp]
  rw [abHom_cast_cod]
  rfl

lemma homDiff_homDiff (E F : CochainComplex) (p : Nat) (f : HomCochain E F p) :
    HomCochainEq (homDiff (homDiff f)) (homZero E F (p + 2)) := by
  intro m x
  rw [homDiff_toFun, homDiff_toFun, homDiff_toFun, homZero_toFun]
  erw [(F.d (m + (p + 1))).map_add, F.d_comp_d (m + p)]
  erw [(F.obj (m + (p + 2))).zero_add]
  rw [abHom_map_signVal, cochain_d_cast]
  erw [abCast_add, abCast_signVal, abSignVal_ab_add]
  rw [E.d_comp_d m, abHom_map_zero]
  erw [abCast_zero, abCast_zero, abSignVal_ab_zero, abSignVal_ab_zero, (F.obj (m + (p + 2))).add_zero]
  erw [abSignVal_cancel_succ]

lemma homDiff_homComp (E F G : CochainComplex) (p q : Nat)
    (f : HomCochain E F p) (g : HomCochain F G q) :
    HomCochainEq (homDiff (homComp g f))
      (homAdd (homComp (p := p) (q := q + 1) (homDiff g) f)
        (homSign q (Nat.add_right_comm p 1 q ▸ homComp (p := p + 1) (q := q) g (homDiff f)))) := by
  intro m x
  rw [homDiff_toFun, homAdd_toFun, homSign_toFun, homCochain_cast_toFun]
  rw [homComp_toFun, homComp_toFun, homComp_toFun, homComp_toFun]
  rw [homDiff_toFun, homDiff_toFun]
  have hL : (G.obj (m + (p + q + 1))).add
      ((G.d (m + (p + q))).toFun (Nat.add_assoc m p q ▸ (g.comp (m + p)).toFun ((f.comp m).toFun x)))
      (abSignVal (G.obj (m + (p + q + 1))) (p + q + 1)
        (Nat.add_right_comm m 1 (p + q) ▸
          Nat.add_assoc (m + 1) p q ▸ (g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x)))) =
      (G.obj (m + (p + q + 1))).add
        ((Nat.add_assoc m p (q + 1)) ▸ (G.d (m + p + q)).toFun ((g.comp (m + p)).toFun ((f.comp m).toFun x)))
        (abSignVal (G.obj (m + (p + q + 1))) (p + q + 1)
          ((by omega : m + 1 + p + q = m + (p + q + 1)) ▸
            (g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x)))) := by
    rw [cochain_d_cast, abCast_trans (B := fun d => (G.obj d).carrier)]
  have hR1 : Nat.add_assoc m p (q + 1) ▸
      ((G.obj (m + p + (q + 1))).add
        ((G.d (m + p + q)).toFun ((g.comp (m + p)).toFun ((f.comp m).toFun x)))
        (abSignVal (G.obj (m + p + (q + 1))) (q + 1)
          (Nat.add_right_comm (m + p) 1 q ▸ (g.comp (m + p + 1)).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x))))) =
      (G.obj (m + (p + q + 1))).add
        (Nat.add_assoc m p (q + 1) ▸ (G.d (m + p + q)).toFun ((g.comp (m + p)).toFun ((f.comp m).toFun x)))
        (abSignVal (G.obj (m + (p + q + 1))) (q + 1)
          ((by omega : m + p + 1 + q = m + (p + q + 1)) ▸
            (g.comp (m + p + 1)).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x)))) := by
    rw [abCast_add, abCast_signVal, abCast_trans (B := fun d => (G.obj d).carrier)]
    rfl
  have hR2 : abSignVal (G.obj (m + (p + q + 1))) q
      (congrArg (m + ·) (Nat.add_right_comm p 1 q) ▸
        Nat.add_assoc m (p + 1) q ▸
          (g.comp (m + (p + 1))).toFun
            ((F.obj (m + (p + 1))).add
              ((F.d (m + p)).toFun ((f.comp m).toFun x))
              (abSignVal (F.obj (m + (p + 1))) (p + 1)
                (Nat.add_right_comm m 1 p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x))))) =
      (G.obj (m + (p + q + 1))).add
        (abSignVal (G.obj (m + (p + q + 1))) q
          ((by omega : m + p + 1 + q = m + (p + q + 1)) ▸
            (g.comp (m + p + 1)).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x))))
        (abSignVal (G.obj (m + (p + q + 1))) (p + q + 1)
          ((by omega : m + 1 + p + q = m + (p + q + 1)) ▸
            (g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x)))) := by
    rw [(g.comp (m + (p + 1))).map_add, abHom_map_signVal]
    rw [abCast_trans (B := fun d => (G.obj d).carrier), abCast_add, abCast_signVal, abSignVal_ab_add, ← abSignVal_add]
    have ht1 : abSignVal (G.obj (m + (p + q + 1))) q
        (((Nat.add_assoc m (p + 1) q).trans (congrArg (m + ·) (Nat.add_right_comm p 1 q))) ▸
          (g.comp (m + (p + 1))).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x))) =
        abSignVal (G.obj (m + (p + q + 1))) q
          ((by omega : m + p + 1 + q = m + (p + q + 1)) ▸
            (g.comp (m + p + 1)).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x))) := by
      congr 1
    have ht2 : abSignVal (G.obj (m + (p + q + 1))) (q + (p + 1))
        (((Nat.add_assoc m (p + 1) q).trans (congrArg (m + ·) (Nat.add_right_comm p 1 q))) ▸
          (g.comp (m + (p + 1))).toFun
            (Nat.add_right_comm m 1 p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x))) =
        abSignVal (G.obj (m + (p + q + 1))) (p + q + 1)
          ((by omega : m + 1 + p + q = m + (p + q + 1)) ▸
            (g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x))) := by
      rw [homCochain_comp_cast, abCast_trans (B := fun d => (G.obj d).carrier)]
      have hsign : q + (p + 1) = p + q + 1 := by omega
      rw [hsign]
    rw [ht1, ht2]
  rw [hL, hR1, hR2]
  exact (ab_add_cancel_mid (G.obj (m + (p + q + 1))) _ _ _ _ (abSignVal_cancel_succ' _ q _)).symm

lemma abGrp_cast2_eq_cast3 {B : Nat → AbGrp} {a b1 b2 b3 c : Nat}
    (p1 : a = b1) (p2 : b1 = c) (q1 : a = b2) (q2 : b2 = b3) (q3 : b3 = c)
    (y : (B a).carrier) :
    (p2 ▸ (p1 ▸ y : (B b1).carrier) : (B c).carrier) =
      (q3 ▸ (q2 ▸ (q1 ▸ y : (B b2).carrier) : (B b3).carrier) : (B c).carrier) := by
  cases p1; cases p2; cases q1; cases q2; rfl

lemma homComp_assoc (E F G H : CochainComplex) (p q r : Nat)
    (f : HomCochain E F p) (g : HomCochain F G q) (h : HomCochain G H r)
    (m : Nat) (x : (E.obj m).carrier) :
    (((homComp (homComp h g) f).comp m).toFun x) =
      ((Nat.add_assoc p q r ▸ homComp h (homComp g f)).comp m).toFun x := by
  rw [homComp_toFun, homComp_toFun, homCochain_cast_toFun, homComp_toFun, homComp_toFun]
  rw [homCochain_comp_cast]
  exact abGrp_cast2_eq_cast3 (B := H.obj) _ _ _ _ _ _

lemma homDiff_eq_zero_iff_shift (E F : CochainComplex) (p : Nat) (f : HomCochain E F p) :
    HomCochainEq (homDiff f) (homZero E F (p + 1)) ↔
      ∀ m x, ((shiftComplex F p).d m).toFun ((Nat.add_comm m p ▸ (f.comp m).toFun x : (F.obj (p + m)).carrier)) =
        (Nat.add_comm (m + 1) p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x) : (F.obj (p + (m + 1))).carrier) := by
  constructor
  · intro hdiff m x
    have h0 := hdiff m x
    rw [homDiff_toFun, homZero_toFun] at h0
    have h1 : (F.d (m + p)).toFun ((f.comp m).toFun x) =
        abSignVal (F.obj (m + (p + 1))) p
          (Nat.add_right_comm m 1 p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x)) := by
      apply ab_eq_of_add_neg_eq_zero
      erw [← abSignVal_succ]
      exact h0
    have h2 : abSignVal (F.obj (m + (p + 1))) p ((F.d (m + p)).toFun ((f.comp m).toFun x)) =
        Nat.add_right_comm m 1 p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x) := by
      rw [h1, abSignVal_twice]
    have hcomm : m + (p + 1) = p + (m + 1) := by omega
    have h3 := congrArg (fun w => hcomm ▸ w) h2
    rw [abCast_signVal, abCast_trans (B := fun d => (F.obj d).carrier)] at h3
    have hLHS : hcomm ▸ (F.d (m + p)).toFun ((f.comp m).toFun x) =
        (F.d (p + m)).toFun (Nat.add_comm m p ▸ (f.comp m).toFun x) := by
      rw [cochain_d_cast]
    dsimp [shiftComplex]
    rw [signHom_toFun, ← hLHS, h3]
  · intro hshift m x
    rw [homDiff_toFun, homZero_toFun]
    have hs := hshift m x
    dsimp [shiftComplex] at hs
    rw [signHom_toFun] at hs
    have hcomm : p + (m + 1) = m + (p + 1) := by omega
    have h1 := congrArg (fun w => hcomm ▸ w) hs
    rw [abCast_signVal, abCast_trans (B := fun d => (F.obj d).carrier)] at h1
    have hLHS : hcomm ▸ (F.d (p + m)).toFun (Nat.add_comm m p ▸ (f.comp m).toFun x) =
        (F.d (m + p)).toFun ((f.comp m).toFun x) := by
      rw [cochain_d_cast, abCast_trans (B := fun d => (F.obj d).carrier)]
    rw [hLHS] at h1
    have h2 := congrArg (abSignVal (F.obj (m + (p + 1))) p) h1
    rw [abSignVal_twice] at h2
    rw [h2]
    exact abSignVal_cancel_succ _ p _

-- Section 4: Finite sums and LocalHom/CechHom unfolding

def abFinSum (A : AbGrp) : (N : Nat) → (Nat → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, F => A.add (abFinSum A n F) (F n)

lemma abFinSum_zero (A : AbGrp) (N : Nat) :
    abFinSum A N (fun _ => A.zero) = A.zero := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp [abFinSum]; rw [ih, A.add_zero]

lemma abFinSum_congr (A : AbGrp) (N : Nat) (F G : Nat → A.carrier)
    (h : ∀ r, r < N → F r = G r) :
    abFinSum A N F = abFinSum A N G := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp [abFinSum]
    rw [ih (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

lemma abFinSum_add (A : AbGrp) (N : Nat) (F G : Nat → A.carrier) :
    A.add (abFinSum A N F) (abFinSum A N G) =
      abFinSum A N (fun r => A.add (F r) (G r)) := by
  induction N with
  | zero => exact A.add_zero A.zero
  | succ n ih =>
    dsimp [abFinSum]
    rw [ab_add_assoc4, ih]

lemma abFinSum_signVal (A : AbGrp) (s N : Nat) (F : Nat → A.carrier) :
    abSignVal A s (abFinSum A N F) = abFinSum A N (fun r => abSignVal A s (F r)) := by
  induction N with
  | zero => exact abSignVal_ab_zero A s
  | succ n ih =>
    dsimp [abFinSum]
    rw [abSignVal_ab_add, ih]

lemma abHom_map_finSum {A B : AbGrp} (g : AbHom A B) (N : Nat) (F : Nat → A.carrier) :
    g.toFun (abFinSum A N F) = abFinSum B N (fun r => g.toFun (F r)) := by
  induction N with
  | zero => exact abHom_map_zero g
  | succ n ih =>
    dsimp [abFinSum]
    rw [g.map_add, ih]

lemma abCast_finSum {B : Nat → AbGrp} {a b : Nat} (h : a = b) (N : Nat) (F : Nat → (B a).carrier) :
    (h ▸ abFinSum (B a) N F : (B b).carrier) = abFinSum (B b) N (fun r => h ▸ F r) := by
  cases h; rfl

lemma abFinSum_succ_first (A : AbGrp) (N : Nat) (F : Nat → A.carrier) :
    abFinSum A (N + 1) F = A.add (F 0) (abFinSum A N (fun r => F (r + 1))) := by
  induction N with
  | zero =>
    dsimp [abFinSum]
    rw [A.zero_add, A.add_zero]
  | succ n ih =>
    change A.add (abFinSum A (n + 1) F) (F (n + 1)) =
      A.add (F 0) (A.add (abFinSum A n (fun r => F (r + 1))) (F (n + 1)))
    rw [ih, A.add_assoc]

lemma abFinSum_split (A : AbGrp) (a b : Nat) (F : Nat → A.carrier) :
    abFinSum A (a + b) F = A.add (abFinSum A a F) (abFinSum A b (fun t => F (a + t))) := by
  induction b with
  | zero =>
    dsimp [abFinSum]
    rw [A.add_zero]
  | succ b ih =>
    change A.add (abFinSum A (a + b) F) (F (a + b)) =
      A.add (abFinSum A a F) (A.add (abFinSum A b (fun t => F (a + t))) (F (a + b)))
    rw [ih, A.add_assoc]

lemma abFinSum_one (A : AbGrp) (F : Nat → A.carrier) :
    abFinSum A 1 F = F 0 := by
  dsimp [abFinSum]
  exact A.zero_add (F 0)

lemma abFinSum_succ (A : AbGrp) (n : Nat) (F : Nat → A.carrier) :
    abFinSum A (n + 1) F = A.add (abFinSum A n F) (F n) := rfl

lemma abFinSum_double_cancel (A : AbGrp) (N : Nat) (F : Nat → Nat → A.carrier)
    (hF : ∀ i j, i ≤ j → j < N → F (j + 1) i = F i j) :
    abFinSum A (N + 1) (fun r1 => abFinSum A N (fun r2 => abSignVal A (r1 + r2) (F r1 r2))) = A.zero := by
  induction N with
  | zero =>
    dsimp [abFinSum]
    exact A.add_zero A.zero
  | succ n ih =>
    rw [abFinSum_succ A (n + 1)]
    have hsplit : abFinSum A (n + 1) (fun r1 => abFinSum A (n + 1) (fun r2 => abSignVal A (r1 + r2) (F r1 r2))) =
        A.add
          (abFinSum A (n + 1) (fun r1 => abFinSum A n (fun r2 => abSignVal A (r1 + r2) (F r1 r2))))
          (abFinSum A (n + 1) (fun r1 => abSignVal A (r1 + n) (F r1 n))) := by
      rw [abFinSum_congr A (n + 1) _ _ (fun r1 _ => abFinSum_succ A n (fun r2 => abSignVal A (r1 + r2) (F r1 r2)))]
      rw [← abFinSum_add]
    rw [hsplit]
    rw [ih (fun i j hij hj => hF i j hij (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    rw [A.zero_add, abFinSum_add]
    have hzero : abFinSum A (n + 1) (fun i =>
        A.add (abSignVal A (i + n) (F i n)) (abSignVal A (n + 1 + i) (F (n + 1) i))) =
        abFinSum A (n + 1) (fun _ => A.zero) := by
      apply abFinSum_congr
      intro i hi
      rw [hF i n (Nat.le_of_lt_succ hi) (Nat.lt_succ_self n)]
      have hidx : n + 1 + i = (i + n) + 1 := by omega
      rw [hidx, abSignVal_cancel_succ]
    rw [hzero, abFinSum_zero]

lemma localZero_toFun {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (V : List I) (hV : CoverSubset U V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((localZero E F U l).app V hV).comp m).toFun x = ((F.sec V).obj (m + l)).zero := rfl

lemma localAdd_toFun {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (f g : LocalHom E F U l) (V : List I) (hV : CoverSubset U V) (m : Nat)
    (x : ((E.sec V).obj m).carrier) :
    (((localAdd f g).app V hV).comp m).toFun x =
      ((F.sec V).obj (m + l)).add (((f.app V hV).comp m).toFun x) (((g.app V hV).comp m).toFun x) := rfl

lemma localSign_toFun {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (n : Nat) (f : LocalHom E F U l) (V : List I) (hV : CoverSubset U V) (m : Nat)
    (x : ((E.sec V).obj m).carrier) :
    (((localSign n f).app V hV).comp m).toFun x =
      abSignVal ((F.sec V).obj (m + l)) n (((f.app V hV).comp m).toFun x) := by
  unfold localSign abSignVal
  by_cases h : n % 2 = 0 <;> simp [h, localNeg, homNeg, abNeg]

lemma localFinSum_toFun {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (N : Nat) (G : Nat → LocalHom E F U l)
    (V : List I) (hV : CoverSubset U V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((localFinSum N G).app V hV).comp m).toFun x =
      abFinSum ((F.sec V).obj (m + l)) N (fun r => (((G r).app V hV).comp m).toFun x) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change ((F.sec V).obj (m + l)).add
      ((((localFinSum n G).app V hV).comp m).toFun x)
      ((((G n).app V hV).comp m).toFun x) = _
    rw [ih]
    rfl

lemma cechZero_toFun {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (σ : Fin (k + 1) → I) (V : List I) (hV : CoverSubset (simplexList k σ) V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((cechZero E F k l σ).app V hV).comp m).toFun x) = ((F.sec V).obj (m + l)).zero := rfl

lemma cechAdd_toFun {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f g : CechHom E F k l) (σ : Fin (k + 1) → I) (V : List I)
    (hV : CoverSubset (simplexList k σ) V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((cechAdd f g σ).app V hV).comp m).toFun x) =
      ((F.sec V).obj (m + l)).add
        ((((f σ).app V hV).comp m).toFun x)
        ((((g σ).app V hV).comp m).toFun x) := rfl

lemma cechSign_toFun {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (n : Nat) (f : CechHom E F k l) (σ : Fin (k + 1) → I) (V : List I)
    (hV : CoverSubset (simplexList k σ) V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((cechSign n f σ).app V hV).comp m).toFun x) =
      abSignVal ((F.sec V).obj (m + l)) n ((((f σ).app V hV).comp m).toFun x) :=
  localSign_toFun n (f σ) V hV m x

lemma cechHom_app_congr {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f : CechHom E F k l) {τ1 τ2 : Fin (k + 1) → I} (hτ : τ1 = τ2)
    (V : List I) (h1 : CoverSubset (simplexList k τ1) V) (h2 : CoverSubset (simplexList k τ2) V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((f τ1).app V h1).comp m).toFun x = (((f τ2).app V h2).comp m).toFun x := by
  subst hτ; rfl

lemma cechDiff_eval {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (f : CechHom E F k l) (σ : Fin (k + 2) → I)
    (V : List I) (hV : CoverSubset (simplexList (k + 1) σ) V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((cechDiff f σ).app V hV).comp m).toFun x) =
      abFinSum ((F.sec V).obj (m + l)) (k + 2) (fun r =>
        abSignVal ((F.sec V).obj (m + l)) r
          ((((f (faceSimplex k r σ)).app V
            (fun i hi => hV i ((reindexSubset σ (faceIdx k r)).sub i hi))).comp m).toFun x)) := by
  dsimp [cechDiff]
  rw [localFinSum_toFun]
  apply abFinSum_congr
  intro r _
  rw [localSign_toFun]
  rfl

lemma cechCup_eval {I : Type} {E F G : PresheafComplex I} {k1 l1 k2 l2 : Nat}
    (g : CechHom F G k1 l1) (f : CechHom E F k2 l2)
    (σ : Fin (k1 + k2 + 1) → I) (V : List I) (hV : CoverSubset (simplexList (k1 + k2) σ) V)
    (hF : CoverSubset (simplexList k1 (frontSimplex k1 k2 σ)) V)
    (hB : CoverSubset (simplexList k2 (backSimplex k1 k2 σ)) V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((cechCup g f σ).app V hV).comp m).toFun x) =
      abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * k2)
        (Nat.add_assoc m l2 l1 ▸
          ((((g (frontSimplex k1 k2 σ)).app V hF).comp (m + l2)).toFun
            ((((f (backSimplex k1 k2 σ)).app V hB).comp m).toFun x))) := by
  dsimp [cechCup]
  rw [localSign_toFun]
  dsimp [localComp, localRes]
  rw [homComp_toFun]

-- Section 5: Part 2 (Cech-Hom double complex & total differential)

lemma faceSimplex_faceSimplex {I : Type} (k i j : Nat) (σ : Fin (k + 3) → I)
    (hij : i ≤ j) (hj : j < k + 2) :
    faceSimplex k i (faceSimplex (k + 1) (j + 1) σ) =
      faceSimplex k j (faceSimplex (k + 1) i σ) := by
  funext q
  dsimp [faceSimplex, faceIdx]
  by_cases hqi : q.val < i <;> by_cases hqj : q.val < j
  · have h1 : q.val < j + 1 := by omega
    simp [hqi, hqj, h1]
  · omega
  · have h1 : q.val + 1 < j + 1 := by omega
    have h2 : ¬ (q.val < i) := hqi
    simp [hqi, hqj, h1]
  · have h1 : ¬ (q.val + 1 < j + 1) := by omega
    have h2 : ¬ (q.val + 1 < i) := by omega
    simp [hqi, hqj, h1, h2]

lemma cechDiff_cechDiff {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechDiff (cechDiff f)) (cechZero E F (k + 2) l) := by
  intro σ V hV m x
  rw [cechDiff_eval, cechZero_toFun]
  have hterm : ∀ r1 : Nat,
      abSignVal ((F.sec V).obj (m + l)) r1
        ((((cechDiff f (faceSimplex (k + 1) r1 σ)).app V
          (fun i hi => hV i ((reindexSubset σ (faceIdx (k + 1) r1)).sub i hi))).comp m).toFun x) =
      abFinSum ((F.sec V).obj (m + l)) (k + 2) (fun r2 =>
        abSignVal ((F.sec V).obj (m + l)) (r1 + r2)
          ((((f (faceSimplex k r2 (faceSimplex (k + 1) r1 σ))).app V
            (fun i hi => hV i ((reindexSubset σ (faceIdx (k + 1) r1)).sub i
              ((reindexSubset (faceSimplex (k + 1) r1 σ) (faceIdx k r2)).sub i hi)))).comp m).toFun x)) := by
    intro r1
    rw [cechDiff_eval f (faceSimplex (k + 1) r1 σ) V
      (fun i hi => hV i ((reindexSubset σ (faceIdx (k + 1) r1)).sub i hi)) m x, abFinSum_signVal]
    apply abFinSum_congr
    intro r2 _
    rw [← abSignVal_add]
  rw [abFinSum_congr ((F.sec V).obj (m + l)) (k + 3) _ _ (fun r1 _ => hterm r1)]
  apply abFinSum_double_cancel ((F.sec V).obj (m + l)) (k + 2)
  intro i j hij hj
  have hface := faceSimplex_faceSimplex k i j σ hij hj
  exact cechHom_app_congr f hface V _ _ m x

lemma cechHomDiff_cechHomDiff {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechHomDiff f)) (cechZero E F k (l + 2)) := by
  intro σ V hV m x
  exact homDiff_homDiff (E.sec V) (F.sec V) l ((f σ).app V hV) m x

lemma cechDiff_cechHomDiff {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechDiff (cechHomDiff f)) (cechHomDiff (cechDiff f)) := by
  intro σ V hV m x
  rw [cechDiff_eval]
  change _ = ((homDiff ((cechDiff f σ).app V hV)).comp m).toFun x
  rw [homDiff_toFun, cechDiff_eval, cechDiff_eval]
  erw [abHom_map_finSum, abCast_finSum, abFinSum_signVal]
  let hV_r : ∀ r, CoverSubset (simplexList k (faceSimplex k r σ)) V :=
    fun r i hi => hV i ((reindexSubset σ (faceIdx k r)).sub i hi)
  have hsplit : abFinSum ((F.sec V).obj (m + (l + 1))) (k + 2) (fun r =>
      abSignVal ((F.sec V).obj (m + (l + 1))) r
        ((((cechHomDiff f (faceSimplex k r σ)).app V (hV_r r)).comp m).toFun x)) =
      abFinSum ((F.sec V).obj (m + (l + 1))) (k + 2) (fun r =>
        ((F.sec V).obj (m + (l + 1))).add
          (abSignVal ((F.sec V).obj (m + (l + 1))) r (((F.sec V).d (m + l)).toFun
            ((((f (faceSimplex k r σ)).app V (hV_r r)).comp m).toFun x)))
          (abSignVal ((F.sec V).obj (m + (l + 1))) r (abSignVal ((F.sec V).obj (m + (l + 1))) (l + 1)
            (Nat.add_right_comm m 1 l ▸
              ((((f (faceSimplex k r σ)).app V (hV_r r)).comp (m + 1)).toFun (((E.sec V).d m).toFun x)))))) := by
    apply abFinSum_congr
    intro r _
    change abSignVal ((F.sec V).obj (m + (l + 1))) r
      ((homDiff ((f (faceSimplex k r σ)).app V (hV_r r))).comp m |>.toFun x) = _
    rw [homDiff_toFun, abSignVal_ab_add]
  rw [hsplit]
  erw [← abFinSum_add]
  congr 1
  · apply abFinSum_congr
    intro r _
    erw [abHom_map_signVal]
    rfl
  · apply abFinSum_congr
    intro r _
    erw [abCast_signVal, abSignVal_add_comm]
    rfl

lemma cechHomEq_refl {I : Type} {E F : PresheafComplex I} {k l : Nat} (a : CechHom E F k l) :
    CechHomEq a a := fun _ _ _ _ _ => rfl

lemma cechHomEq_symm {I : Type} {E F : PresheafComplex I} {k l : Nat} {a b : CechHom E F k l}
    (h : CechHomEq a b) : CechHomEq b a := fun σ V hV m x => (h σ V hV m x).symm

lemma cechHomEq_trans {I : Type} {E F : PresheafComplex I} {k l : Nat} {a b c : CechHom E F k l}
    (h1 : CechHomEq a b) (h2 : CechHomEq b c) : CechHomEq a c :=
  fun σ V hV m x => (h1 σ V hV m x).trans (h2 σ V hV m x)

lemma cechAdd_congr {I : Type} {E F : PresheafComplex I} {k l : Nat}
    {a1 a2 b1 b2 : CechHom E F k l} (ha : CechHomEq a1 a2) (hb : CechHomEq b1 b2) :
    CechHomEq (cechAdd a1 b1) (cechAdd a2 b2) := by
  intro σ V hV m x
  rw [cechAdd_toFun, cechAdd_toFun, ha σ V hV m x, hb σ V hV m x]

lemma cechSign_congr {I : Type} {E F : PresheafComplex I} {k l : Nat} (n : Nat)
    {a b : CechHom E F k l} (h : CechHomEq a b) :
    CechHomEq (cechSign n a) (cechSign n b) := by
  intro σ V hV m x
  rw [cechSign_toFun, cechSign_toFun, h σ V hV m x]

lemma cechDiff_congr {I : Type} {E F : PresheafComplex I} {k l : Nat}
    {a b : CechHom E F k l} (h : CechHomEq a b) :
    CechHomEq (cechDiff a) (cechDiff b) := by
  intro σ V hV m x
  rw [cechDiff_eval, cechDiff_eval]
  apply abFinSum_congr
  intro r _
  rw [h (faceSimplex k r σ) V (fun i hi => hV i ((reindexSubset σ (faceIdx k r)).sub i hi)) m x]

lemma cechHomDiff_congr {I : Type} {E F : PresheafComplex I} {k l : Nat}
    {a b : CechHom E F k l} (h : CechHomEq a b) :
    CechHomEq (cechHomDiff a) (cechHomDiff b) := by
  intro σ V hV m x
  change ((homDiff ((a σ).app V hV)).comp m).toFun x = ((homDiff ((b σ).app V hV)).comp m).toFun x
  rw [homDiff_toFun, homDiff_toFun, h σ V hV m x, h σ V hV (m + 1) (((E.sec V).d m).toFun x)]

lemma cechDiff_add {I : Type} {E F : PresheafComplex I} {k l : Nat} (a b : CechHom E F k l) :
    CechHomEq (cechDiff (cechAdd a b)) (cechAdd (cechDiff a) (cechDiff b)) := by
  intro σ V hV m x
  rw [cechDiff_eval, cechAdd_toFun, cechDiff_eval, cechDiff_eval, abFinSum_add]
  apply abFinSum_congr
  intro r _
  let hV_r : CoverSubset (simplexList k (faceSimplex k r σ)) V :=
    fun i hi => hV i ((reindexSubset σ (faceIdx k r)).sub i hi)
  rw [cechAdd_toFun a b (faceSimplex k r σ) V hV_r m x, abSignVal_ab_add]

lemma cechDiff_sign {I : Type} {E F : PresheafComplex I} {k l : Nat} (n : Nat) (a : CechHom E F k l) :
    CechHomEq (cechDiff (cechSign n a)) (cechSign n (cechDiff a)) := by
  intro σ V hV m x
  rw [cechDiff_eval, cechSign_toFun, cechDiff_eval, abFinSum_signVal]
  apply abFinSum_congr
  intro r _
  let hV_r : CoverSubset (simplexList k (faceSimplex k r σ)) V :=
    fun i hi => hV i ((reindexSubset σ (faceIdx k r)).sub i hi)
  rw [cechSign_toFun n a (faceSimplex k r σ) V hV_r m x, abSignVal_add_comm]

lemma cechHomDiff_add {I : Type} {E F : PresheafComplex I} {k l : Nat} (a b : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechAdd a b)) (cechAdd (cechHomDiff a) (cechHomDiff b)) := by
  intro σ V hV m x
  rw [cechAdd_toFun]
  change ((homDiff ((cechAdd a b σ).app V hV)).comp m).toFun x =
    ((F.sec V).obj (m + (l + 1))).add
      (((homDiff ((a σ).app V hV)).comp m).toFun x)
      (((homDiff ((b σ).app V hV)).comp m).toFun x)
  rw [homDiff_toFun, homDiff_toFun, homDiff_toFun]
  rw [cechAdd_toFun, cechAdd_toFun, ((F.sec V).d (m + l)).map_add, abCast_add]
  erw [abSignVal_ab_add, ab_add_assoc4]

lemma cechHomDiff_sign {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (n : Nat) (a : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechSign n a)) (cechSign n (cechHomDiff a)) := by
  intro σ V hV m x
  rw [cechSign_toFun]
  change ((homDiff ((cechSign n a σ).app V hV)).comp m).toFun x =
    abSignVal ((F.sec V).obj (m + (l + 1))) n (((homDiff ((a σ).app V hV)).comp m).toFun x)
  rw [homDiff_toFun, homDiff_toFun, cechSign_toFun, cechSign_toFun]
  rw [abHom_map_signVal, abCast_signVal]
  erw [abSignVal_add_comm]
  rw [abSignVal_ab_add]
  rfl

lemma totDiff_totDiff {I : Type} (E F : PresheafComplex I) (n : Nat) (x : TotCochain E F n) :
    TotEq (totDiff (totDiff x)) (totZero E F (n + 2)) := by
  intro k l h
  cases k with
  | zero =>
    cases l with
    | zero => omega
    | succ l' =>
      cases l' with
      | zero => omega
      | succ l'' =>
        dsimp [totDiff, totZero]
        exact cechHomDiff_cechHomDiff E F 0 l'' (x 0 l'' (by omega))
  | succ k' =>
    cases l with
    | zero =>
      cases k' with
      | zero => omega
      | succ k'' =>
        dsimp [totDiff, totZero]
        exact cechDiff_cechDiff E F k'' 0 (x k'' 0 (by omega))
    | succ l' =>
      cases k' with
      | zero =>
        cases l' with
        | zero =>
          dsimp [totDiff, totZero]
          intro σ V hV m y
          rw [cechAdd_toFun, cechSign_toFun, cechZero_toFun]
          rw [cechDiff_cechHomDiff E F 0 0 (x 0 0 (by omega)) σ V hV m y]
          exact abSignVal_cancel_succ _ 0 _
        | succ l'' =>
          dsimp [totDiff, totZero]
          intro σ V hV m y
          have h1 := cechHomDiff_add (cechDiff (x 0 (l'' + 1) (by omega)))
            (cechSign 1 (cechHomDiff (x 1 l'' (by omega)))) σ V hV m y
          have h2 := cechHomDiff_sign 1 (cechHomDiff (x 1 l'' (by omega))) σ V hV m y
          have h3 := cechHomDiff_cechHomDiff E F 1 l'' (x 1 l'' (by omega)) σ V hV m y
          have h4 := cechDiff_cechHomDiff E F 0 (l'' + 1) (x 0 (l'' + 1) (by omega)) σ V hV m y
          rw [cechAdd_toFun, cechSign_toFun, cechZero_toFun]
          rw [h1, cechAdd_toFun, h2, cechSign_toFun, h3, cechZero_toFun]
          rw [abSignVal_ab_zero, ((F.sec V).obj (m + (l'' + 2))).add_zero]
          rw [h4]
          exact abSignVal_cancel_succ _ 0 _
      | succ k'' =>
        cases l' with
        | zero =>
          dsimp [totDiff, totZero]
          intro σ V hV m y
          have h1 := cechDiff_add (cechDiff (x k'' 1 (by omega)))
            (cechSign (k'' + 1) (cechHomDiff (x (k'' + 1) 0 (by omega)))) σ V hV m y
          have h2 := cechDiff_sign (k'' + 1) (cechHomDiff (x (k'' + 1) 0 (by omega))) σ V hV m y
          have h3 := cechDiff_cechDiff E F k'' 1 (x k'' 1 (by omega)) σ V hV m y
          have h4 := cechDiff_cechHomDiff E F (k'' + 1) 0 (x (k'' + 1) 0 (by omega)) σ V hV m y
          rw [cechAdd_toFun, cechSign_toFun, cechZero_toFun]
          rw [h1, cechAdd_toFun, h2, cechSign_toFun, h3, cechZero_toFun]
          rw [((F.sec V).obj (m + 1)).zero_add, ← h4]
          exact abSignVal_cancel_succ _ (k'' + 1) _
        | succ l'' =>
          dsimp [totDiff, totZero]
          intro σ V hV m y
          have h1 := cechDiff_add (cechDiff (x k'' (l'' + 2) (by omega)))
            (cechSign (k'' + 1) (cechHomDiff (x (k'' + 1) (l'' + 1) (by omega)))) σ V hV m y
          have h2 := cechDiff_sign (k'' + 1) (cechHomDiff (x (k'' + 1) (l'' + 1) (by omega))) σ V hV m y
          have h3 := cechDiff_cechDiff E F k'' (l'' + 2) (x k'' (l'' + 2) (by omega)) σ V hV m y
          have h4 := cechHomDiff_add (cechDiff (x (k'' + 1) (l'' + 1) (by omega)))
            (cechSign (k'' + 2) (cechHomDiff (x (k'' + 2) l'' (by omega)))) σ V hV m y
          have h5 := cechHomDiff_sign (k'' + 2) (cechHomDiff (x (k'' + 2) l'' (by omega))) σ V hV m y
          have h6 := cechHomDiff_cechHomDiff E F (k'' + 2) l'' (x (k'' + 2) l'' (by omega)) σ V hV m y
          have h7 := cechDiff_cechHomDiff E F (k'' + 1) (l'' + 1) (x (k'' + 1) (l'' + 1) (by omega)) σ V hV m y
          rw [cechAdd_toFun, cechSign_toFun, cechZero_toFun]
          rw [h1, cechAdd_toFun, h2, cechSign_toFun, h3, cechZero_toFun, ((F.sec V).obj _).zero_add]
          rw [h4, cechAdd_toFun, h5, cechSign_toFun, h6, cechZero_toFun]
          rw [abSignVal_ab_zero, ((F.sec V).obj _).add_zero]
          rw [h7]
          exact abSignVal_cancel_succ _ (k'' + 1) _

-- Section 6: Part 3 (cup product Leibniz rules and associativity)

lemma face_front_le {I : Type} (k1 k2 r : Nat) (σ : Fin (k1 + k2 + 2) → I)
    (σ' : Fin (k1 + 1 + k2 + 1) → I) (hσ : ∀ q : Fin (k1 + 1 + k2 + 1), σ' q = σ ⟨q.val, by omega⟩)
    (hr : r < k1 + 1) :
    faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ') =
      frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ) := by
  funext q
  dsimp [faceSimplex, frontSimplex, faceIdx]
  rw [hσ]
  congr 1
  apply Fin.ext
  by_cases hq : q.val < r <;> simp [hq]

lemma back_cast_face_le {I : Type} (k1 k2 r : Nat) (σ : Fin (k1 + k2 + 2) → I)
    (σ' : Fin (k1 + 1 + k2 + 1) → I) (hσ : ∀ q : Fin (k1 + 1 + k2 + 1), σ' q = σ ⟨q.val, by omega⟩)
    (hr : r < k1 + 1) :
    backSimplex (k1 + 1) k2 σ' =
      backSimplex k1 k2 (faceSimplex (k1 + k2) r σ) := by
  funext q
  dsimp [backSimplex, faceSimplex, faceIdx]
  rw [hσ]
  congr 1
  apply Fin.ext
  have hq : ¬ (k1 + q.val < r) := by omega
  simp [hq]
  omega

lemma face_front_last {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 2) → I)
    (σ' : Fin (k1 + 1 + k2 + 1) → I) (hσ : ∀ q : Fin (k1 + 1 + k2 + 1), σ' q = σ ⟨q.val, by omega⟩) :
    faceSimplex k1 (k1 + 1) (frontSimplex (k1 + 1) k2 σ') =
      frontSimplex k1 (k2 + 1) σ := by
  funext q
  dsimp [faceSimplex, frontSimplex, faceIdx]
  rw [hσ]
  congr 1
  apply Fin.ext
  have hq : q.val < k1 + 1 := q.isLt
  simp [hq]

lemma back_cast_face_zero {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 2) → I)
    (σ' : Fin (k1 + 1 + k2 + 1) → I) (hσ : ∀ q : Fin (k1 + 1 + k2 + 1), σ' q = σ ⟨q.val, by omega⟩) :
    backSimplex (k1 + 1) k2 σ' =
      faceSimplex k2 0 (backSimplex k1 (k2 + 1) σ) := by
  funext q
  dsimp [backSimplex, faceSimplex, faceIdx]
  rw [hσ]
  congr 1
  apply Fin.ext
  have hq : ¬ (q.val < 0) := Nat.not_lt_zero _
  simp [hq]
  omega

lemma front_face_gt {I : Type} (k1 k2 t : Nat) (σ : Fin (k1 + k2 + 2) → I) :
    frontSimplex k1 (k2 + 1) σ =
      frontSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + t) σ) := by
  funext q
  dsimp [frontSimplex, faceSimplex, faceIdx]
  congr 1
  apply Fin.ext
  have hq : q.val < k1 + 1 + t := by omega
  simp [hq]

lemma face_back_succ {I : Type} (k1 k2 t : Nat) (σ : Fin (k1 + k2 + 2) → I) :
    faceSimplex k2 (t + 1) (backSimplex k1 (k2 + 1) σ) =
      backSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + t) σ) := by
  funext q
  dsimp [faceSimplex, backSimplex, faceIdx]
  congr 1
  apply Fin.ext
  by_cases hq : q.val < t + 1
  · have hq' : k1 + q.val < k1 + 1 + t := by omega
    simp [hq, hq']
  · have hq' : ¬ (k1 + q.val < k1 + 1 + t) := by omega
    simp [hq, hq']
    omega

lemma cechDiff_cechCup {I : Type} (E F G : PresheafComplex I) (k1 l1 k2 l2 : Nat)
    (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechDiff (cechCup g f))
      (cechAdd
        ((Nat.add_right_comm k1 1 k2) ▸ cechCup (cechDiff g) f)
        (cechSign (k1 + l1) (cechCup (k1 := k1) (k2 := k2 + 1) g (cechDiff f)))) := by
  intro σ V hV m x
  have hk : k1 + 1 + k2 = k1 + k2 + 1 := Nat.add_right_comm k1 1 k2
  let σ' : Fin (k1 + 1 + k2 + 1) → I := fun j => σ ⟨j.val, hk ▸ j.isLt⟩
  have hσ' : ∀ q : Fin (k1 + 1 + k2 + 1), σ' q = σ ⟨q.val, by omega⟩ := fun _ => rfl
  have hV' : CoverSubset (simplexList (k1 + 1 + k2) σ') V :=
    coverSubset_cast hk σ V hV
  -- Expand LHS
  rw [cechDiff_eval]
  have hL : abFinSum ((G.sec V).obj (m + (l2 + l1))) (k1 + k2 + 2) (fun r =>
      abSignVal ((G.sec V).obj (m + (l2 + l1))) r
        ((((cechCup g f (faceSimplex (k1 + k2) r σ)).app V
          (fun i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i hi))).comp m).toFun x)) =
      abFinSum ((G.sec V).obj (m + (l2 + l1))) (k1 + k2 + 2) (fun r =>
        abSignVal ((G.sec V).obj (m + (l2 + l1))) (r + l1 * k2)
          (Nat.add_assoc m l2 l1 ▸
            ((((g (frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ))).app V
              (fun i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i
                ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi)))).comp (m + l2)).toFun
              ((((f (backSimplex k1 k2 (faceSimplex (k1 + k2) r σ))).app V
                (fun i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i
                  ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi)))).comp m).toFun x)))) := by
    apply abFinSum_congr
    intro r _
    let hV_r : CoverSubset (simplexList (k1 + k2) (faceSimplex (k1 + k2) r σ)) V :=
      fun i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i hi)
    have hF_r : CoverSubset (simplexList k1 (frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ))) V :=
      fun i hi => hV_r i ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi)
    have hB_r : CoverSubset (simplexList k2 (backSimplex k1 k2 (faceSimplex (k1 + k2) r σ))) V :=
      fun i hi => hV_r i ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi)
    rw [cechCup_eval g f (faceSimplex (k1 + k2) r σ) V hV_r hF_r hB_r m x, ← abSignVal_add]
  rw [hL]
  have hLsplit : k1 + k2 + 2 = (k1 + 1) + (k2 + 1) := by omega
  rw [hLsplit, abFinSum_split]
  -- Expand RHS
  rw [cechAdd_toFun, cechHom_cast_k_toFun hk, cechSign_toFun]
  have hF' : CoverSubset (simplexList (k1 + 1) (frontSimplex (k1 + 1) k2 σ')) V :=
    fun i hi => hV' i ((reindexSubset σ' _).sub i hi)
  have hB' : CoverSubset (simplexList k2 (backSimplex (k1 + 1) k2 σ')) V :=
    fun i hi => hV' i ((reindexSubset σ' _).sub i hi)
  rw [cechCup_eval (cechDiff g) f σ' V hV' hF' hB' m x]
  rw [cechDiff_eval g (frontSimplex (k1 + 1) k2 σ') V hF' (m + l2)]
  rw [abCast_finSum, abFinSum_signVal]
  have hR1split := abFinSum_split ((G.sec V).obj (m + (l2 + l1))) (k1 + 1) 1 (fun r =>
    abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * k2)
      (Nat.add_assoc m l2 l1 ▸
        abSignVal ((G.sec V).obj (m + l2 + l1)) r
          ((((g (faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ'))).app V
            (fun i hi => hF' i ((reindexSubset (frontSimplex (k1 + 1) k2 σ') (faceIdx k1 r)).sub i hi))).comp (m + l2)).toFun
            ((((f (backSimplex (k1 + 1) k2 σ')).app V hB').comp m).toFun x))))
  change _ = ((G.sec V).obj (m + (l2 + l1))).add _ (abSignVal ((G.sec V).obj (m + (l2 + l1))) (k1 + l1) _)
  rw [show k1 + 2 = (k1 + 1) + 1 from rfl, hR1split]
  have hF2 : CoverSubset (simplexList k1 (frontSimplex k1 (k2 + 1) σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  have hB2 : CoverSubset (simplexList (k2 + 1) (backSimplex k1 (k2 + 1) σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  rw [cechCup_eval g (cechDiff f) σ V hV hF2 hB2 m x]
  rw [cechDiff_eval f (backSimplex k1 (k2 + 1) σ) V hB2 m x]
  rw [abHom_map_finSum, abCast_finSum, abFinSum_signVal, abFinSum_signVal]
  have hR2split := abFinSum_succ_first ((G.sec V).obj (m + (l2 + l1))) (k2 + 1) (fun r =>
    abSignVal ((G.sec V).obj (m + (l2 + l1))) (k1 + l1)
      (abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * (k2 + 1))
        (Nat.add_assoc m l2 l1 ▸
          (((g (frontSimplex k1 (k2 + 1) σ)).app V hF2).comp (m + l2)).toFun
            (abSignVal ((F.sec V).obj (m + l2)) r
              ((((f (faceSimplex k2 r (backSimplex k1 (k2 + 1) σ))).app V
                (fun i hi => hB2 i ((reindexSubset (backSimplex k1 (k2 + 1) σ) (faceIdx k2 r)).sub i hi))).comp m).toFun x)))))
  rw [hR2split, abFinSum_one]
  -- Match S1, S2 and cancel boundary B1 + B2 = 0
  let hF_face : ∀ r, CoverSubset (simplexList k1 (frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ))) V :=
    fun r i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i
      ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi))
  let hB_face : ∀ r, CoverSubset (simplexList k2 (backSimplex k1 k2 (faceSimplex (k1 + k2) r σ))) V :=
    fun r i hi => hV i ((reindexSubset σ (faceIdx (k1 + k2) r)).sub i
      ((reindexSubset (faceSimplex (k1 + k2) r σ) _).sub i hi))
  let hFg_face : ∀ r, CoverSubset (simplexList k1 (faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ'))) V :=
    fun r i hi => hF' i ((reindexSubset (frontSimplex (k1 + 1) k2 σ') (faceIdx k1 r)).sub i hi)
  let hBf_face : ∀ r, CoverSubset (simplexList k2 (faceSimplex k2 r (backSimplex k1 (k2 + 1) σ))) V :=
    fun r i hi => hB2 i ((reindexSubset (backSimplex k1 (k2 + 1) σ) (faceIdx k2 r)).sub i hi)
  have hS1 : abFinSum ((G.sec V).obj (m + (l2 + l1))) (k1 + 1) (fun r =>
      abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * k2)
        (Nat.add_assoc m l2 l1 ▸
          abSignVal ((G.sec V).obj (m + l2 + l1)) r
            ((((g (faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ'))).app V (hFg_face r)).comp (m + l2)).toFun
              ((((f (backSimplex (k1 + 1) k2 σ')).app V hB').comp m).toFun x)))) =
      abFinSum ((G.sec V).obj (m + (l2 + l1))) (k1 + 1) (fun r =>
        abSignVal ((G.sec V).obj (m + (l2 + l1))) (r + l1 * k2)
          (Nat.add_assoc m l2 l1 ▸
            ((((g (frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ))).app V (hF_face r)).comp (m + l2)).toFun
              ((((f (backSimplex k1 k2 (faceSimplex (k1 + k2) r σ))).app V (hB_face r)).comp m).toFun x)))) := by
    apply abFinSum_congr
    intro r hr
    rw [abCast_signVal, ← abSignVal_add, Nat.add_comm (l1 * k2) r]
    congr 2
    rw [cechHom_app_congr f (back_cast_face_le k1 k2 r σ σ' hσ' hr) V hB' (hB_face r) m x]
    rw [cechHom_app_congr g (face_front_le k1 k2 r σ σ' hσ' hr) V (hFg_face r) (hF_face r) (m + l2)]
  have hS2 : abFinSum ((G.sec V).obj (m + (l2 + l1))) (k2 + 1) (fun t =>
      abSignVal ((G.sec V).obj (m + (l2 + l1))) (k1 + l1)
        (abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * (k2 + 1))
          (Nat.add_assoc m l2 l1 ▸
            (((g (frontSimplex k1 (k2 + 1) σ)).app V hF2).comp (m + l2)).toFun
              (abSignVal ((F.sec V).obj (m + l2)) (t + 1)
                ((((f (faceSimplex k2 (t + 1) (backSimplex k1 (k2 + 1) σ))).app V (hBf_face (t + 1))).comp m).toFun x))))) =
      abFinSum ((G.sec V).obj (m + (l2 + l1))) (k2 + 1) (fun t =>
        abSignVal ((G.sec V).obj (m + (l2 + l1))) (k1 + 1 + t + l1 * k2)
          (Nat.add_assoc m l2 l1 ▸
            ((((g (frontSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + t) σ))).app V (hF_face (k1 + 1 + t))).comp (m + l2)).toFun
              ((((f (backSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + t) σ))).app V (hB_face (k1 + 1 + t))).comp m).toFun x)))) := by
    apply abFinSum_congr
    intro t _
    rw [abHom_map_signVal, abCast_signVal, ← abSignVal_add, ← abSignVal_add]
    have hpow : k1 + l1 + l1 * (k2 + 1) + (t + 1) = (k1 + 1 + t + l1 * k2) + (l1 + l1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hpow, abSignVal_double_add]
    congr 2
    rw [cechHom_app_congr f (face_back_succ k1 k2 t σ) V (hBf_face (t + 1)) (hB_face (k1 + 1 + t)) m x]
    rw [cechHom_app_congr g (front_face_gt k1 k2 t σ) V hF2 (hF_face (k1 + 1 + t)) (m + l2)]
  have hBcancel : ((G.sec V).obj (m + (l2 + l1))).add
      (abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * k2)
        (Nat.add_assoc m l2 l1 ▸
          abSignVal ((G.sec V).obj (m + l2 + l1)) (k1 + 1)
            ((((g (faceSimplex k1 (k1 + 1) (frontSimplex (k1 + 1) k2 σ'))).app V (hFg_face (k1 + 1))).comp (m + l2)).toFun
              ((((f (backSimplex (k1 + 1) k2 σ')).app V hB').comp m).toFun x))))
      (abSignVal ((G.sec V).obj (m + (l2 + l1))) (k1 + l1)
        (abSignVal ((G.sec V).obj (m + (l2 + l1))) (l1 * (k2 + 1))
          (Nat.add_assoc m l2 l1 ▸
            (((g (frontSimplex k1 (k2 + 1) σ)).app V hF2).comp (m + l2)).toFun
              (abSignVal ((F.sec V).obj (m + l2)) 0
                ((((f (faceSimplex k2 0 (backSimplex k1 (k2 + 1) σ))).app V (hBf_face 0)).comp m).toFun x))))) =
      ((G.sec V).obj (m + (l2 + l1))).zero := by
    rw [abCast_signVal, ← abSignVal_add]
    rw [abSignVal_zero, ← abSignVal_add]
    have hpow : k1 + l1 + l1 * (k2 + 1) = (l1 * k2 + k1) + (l1 + l1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hpow, abSignVal_double_add]
    rw [cechHom_app_congr f (back_cast_face_zero k1 k2 σ σ' hσ') V hB' (hBf_face 0) m x]
    rw [cechHom_app_congr g (face_front_last k1 k2 σ σ' hσ') V (hFg_face (k1 + 1)) hF2 (m + l2)]
    rw [show l1 * k2 + (k1 + 1) = (l1 * k2 + k1) + 1 by omega]
    exact abSignVal_cancel_succ' ((G.sec V).obj (m + (l2 + l1))) (l1 * k2 + k1) _
  rw [hS1, hS2]
  exact (ab_add_cancel_mid ((G.sec V).obj (m + (l2 + l1))) _ _ _ _ hBcancel).symm

lemma cechHom_cast_l_toFun {I : Type} {E F : PresheafComplex I} {k l1 l2 : Nat}
    (hl : l1 = l2) (c : CechHom E F k l1) (σ : Fin (k + 1) → I)
    (V : List I) (hV : CoverSubset (simplexList k σ) V) (m : Nat) (x : ((E.sec V).obj m).carrier) :
    ((((hl ▸ c : CechHom E F k l2) σ).app V hV).comp m).toFun x =
      (congrArg (m + ·) hl) ▸ ((((c σ).app V hV).comp m).toFun x) := by
  subst hl; rfl

lemma cechSign_cechHomDiff_cechCup {I : Type} (E F G : PresheafComplex I) (k1 l1 k2 l2 : Nat)
    (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechSign (k1 + k2) (cechHomDiff (cechCup g f)))
      (cechAdd
        (cechCup (l1 := l1 + 1) (l2 := l2) (cechSign k1 (cechHomDiff g)) f)
        (cechSign (k1 + l1) ((Nat.add_right_comm l2 1 l1) ▸ cechCup g (cechSign k2 (cechHomDiff f))))) := by
  intro σ V hV m x
  have hF : CoverSubset (simplexList k1 (frontSimplex k1 k2 σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  have hB : CoverSubset (simplexList k2 (backSimplex k1 k2 σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  let Gf : HomCochain (F.sec V) (G.sec V) l1 := (g (frontSimplex k1 k2 σ)).app V hF
  let Fb : HomCochain (E.sec V) (F.sec V) l2 := (f (backSimplex k1 k2 σ)).app V hB
  have hL : ((((cechSign (k1 + k2) (cechHomDiff (cechCup g f)) σ).app V hV).comp m).toFun x) =
      abSignVal ((G.sec V).obj (m + (l2 + l1 + 1))) (k1 + k2 + l1 * k2)
        (((homDiff (homComp Gf Fb)).comp m).toFun x) := by
    rw [cechSign_toFun]
    change abSignVal _ (k1 + k2) (((homDiff ((cechCup g f σ).app V hV)).comp m).toFun x) = _
    have hcup : (cechCup g f σ).app V hV = homSign (l1 * k2) (homComp Gf Fb) := by
      dsimp [cechCup, localSign, localComp, localRes]
      by_cases hp : (l1 * k2) % 2 = 0
      · simp [hp, homSign, signHom, Gf, Fb]
      · simp [hp, localNeg, homSign, signHom, homNeg, Gf, Fb]
    rw [hcup, homDiff_toFun, homDiff_toFun]
    rw [homSign_toFun, homSign_toFun, abHom_map_signVal, abCast_signVal]
    erw [abSignVal_ab_add, abSignVal_ab_add]
    congr 1
    · erw [← abSignVal_add]
    · erw [← abSignVal_add, ← abSignVal_add]
      have hs : k1 + k2 + (l2 + l1 + 1) + l1 * k2 = k1 + k2 + l1 * k2 + (l2 + l1 + 1) := by omega
      rw [hs, abSignVal_add]
  have hMain := homDiff_homComp (E.sec V) (F.sec V) (G.sec V) l2 l1 Fb Gf m x
  rw [hL, hMain]
  rw [homAdd_toFun, homSign_toFun, homCochain_cast_toFun]
  rw [cechAdd_toFun, cechSign_toFun, cechHom_cast_l_toFun (Nat.add_right_comm l2 1 l1)]
  rw [cechCup_eval (cechSign k1 (cechHomDiff g)) f σ V hV hF hB m x]
  rw [cechCup_eval g (cechSign k2 (cechHomDiff f)) σ V hV hF hB m x]
  rw [abSignVal_ab_add]
  congr 1
  · -- Term 1
    rw [cechSign_toFun, abCast_signVal, ← abSignVal_add]
    rw [homComp_toFun]
    have hpow : k1 + k2 + l1 * k2 = (l1 + 1) * k2 + k1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hpow]
    rfl
  · -- Term 2
    rw [cechSign_toFun, abHom_map_signVal]
    simp only [abCast_signVal, ← abSignVal_add]
    have hpow : k1 + k2 + l1 * k2 + l1 = k1 + l1 + (l1 * k2 + k2) := by omega
    rw [hpow, homComp_toFun]
    rfl

lemma front_front_assoc {I : Type} (k3 k1 k2 : Nat) (σ : Fin (k3 + k1 + k2 + 1) → I)
    (hk : k3 + (k1 + k2) = k3 + k1 + k2) :
    frontSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ) =
      frontSimplex k3 (k1 + k2) (fun j => σ ⟨j.val, hk ▸ j.isLt⟩) := by
  funext q
  dsimp [frontSimplex]

lemma back_front_assoc {I : Type} (k3 k1 k2 : Nat) (σ : Fin (k3 + k1 + k2 + 1) → I)
    (hk : k3 + (k1 + k2) = k3 + k1 + k2) :
    backSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ) =
      frontSimplex k1 k2 (backSimplex k3 (k1 + k2) (fun j => σ ⟨j.val, hk ▸ j.isLt⟩)) := by
  funext q
  dsimp [backSimplex, frontSimplex]

lemma back_back_assoc {I : Type} (k3 k1 k2 : Nat) (σ : Fin (k3 + k1 + k2 + 1) → I)
    (hk : k3 + (k1 + k2) = k3 + k1 + k2) :
    backSimplex (k3 + k1) k2 σ =
      backSimplex k1 k2 (backSimplex k3 (k1 + k2) (fun j => σ ⟨j.val, hk ▸ j.isLt⟩)) := by
  funext q
  dsimp [backSimplex]
  congr 1
  exact Fin.ext (Nat.add_assoc k3 k1 q.val)

lemma cechCup_assoc {I : Type} (E F G H : PresheafComplex I)
    (k1 l1 k2 l2 k3 l3 : Nat)
    (h : CechHom G H k3 l3) (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechCup (cechCup h g) f)
      ((Nat.add_assoc k3 k1 k2).symm ▸
        ((Nat.add_assoc l2 l1 l3).symm ▸ cechCup h (cechCup g f) :
          CechHom E H (k3 + (k1 + k2)) (l2 + (l1 + l3)))) := by
  intro σ V hV m x
  have hk : k3 + (k1 + k2) = k3 + k1 + k2 := (Nat.add_assoc k3 k1 k2).symm
  have hl : l2 + (l1 + l3) = l2 + l1 + l3 := (Nat.add_assoc l2 l1 l3).symm
  let σ' : Fin (k3 + (k1 + k2) + 1) → I := fun j => σ ⟨j.val, hk ▸ j.isLt⟩
  have hV' : CoverSubset (simplexList (k3 + (k1 + k2)) σ') V :=
    coverSubset_cast hk σ V hV
  rw [cechHom_cast_kl_toFun hk hl]
  have hF1 : CoverSubset (simplexList (k3 + k1) (frontSimplex (k3 + k1) k2 σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  have hB1 : CoverSubset (simplexList k2 (backSimplex (k3 + k1) k2 σ)) V :=
    fun i hi => hV i ((reindexSubset σ _).sub i hi)
  have hFF1 : CoverSubset (simplexList k3 (frontSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ))) V :=
    fun i hi => hF1 i ((reindexSubset _ _).sub i hi)
  have hBF1 : CoverSubset (simplexList k1 (backSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ))) V :=
    fun i hi => hF1 i ((reindexSubset _ _).sub i hi)
  have hF2 : CoverSubset (simplexList k3 (frontSimplex k3 (k1 + k2) σ')) V :=
    fun i hi => hV' i ((reindexSubset σ' _).sub i hi)
  have hB2 : CoverSubset (simplexList (k1 + k2) (backSimplex k3 (k1 + k2) σ')) V :=
    fun i hi => hV' i ((reindexSubset σ' _).sub i hi)
  have hFB2 : CoverSubset (simplexList k1 (frontSimplex k1 k2 (backSimplex k3 (k1 + k2) σ'))) V :=
    fun i hi => hB2 i ((reindexSubset _ _).sub i hi)
  have hBB2 : CoverSubset (simplexList k2 (backSimplex k1 k2 (backSimplex k3 (k1 + k2) σ'))) V :=
    fun i hi => hB2 i ((reindexSubset _ _).sub i hi)
  rw [cechCup_eval (cechCup h g) f σ V hV hF1 hB1 m x]
  rw [cechCup_eval h g (frontSimplex (k3 + k1) k2 σ) V hF1 hFF1 hBF1 (m + l2)]
  rw [cechCup_eval h (cechCup g f) σ' V hV' hF2 hB2 m x]
  rw [cechCup_eval g f (backSimplex k3 (k1 + k2) σ') V hB2 hFB2 hBB2 m x]
  rw [abHom_map_signVal]
  simp only [abCast_signVal, ← abSignVal_add]
  have hpow : (l1 + l3) * k2 + l3 * k1 = l3 * (k1 + k2) + l1 * k2 := by
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [hpow]
  congr 1
  rw [cechHom_app_congr f (back_back_assoc k3 k1 k2 σ hk) V hB1 hBB2 m x]
  rw [cechHom_app_congr g (back_front_assoc k3 k1 k2 σ hk) V hBF1 hFB2 (m + l2)]
  rw [cechHom_app_congr h (front_front_assoc k3 k1 k2 σ hk) V hFF1 hF2 (m + l2 + l1)]
  rw [homCochain_comp_cast]
  have hcast_eq : ∀ {B : Nat → AbGrp} {a b1 b2 b3 c : Nat}
      (p1 : a = b1) (p2 : b1 = c) (q1 : a = b2) (q2 : b2 = b3) (q3 : b3 = c)
      (y : (B a).carrier),
      (p2 ▸ (p1 ▸ y : (B b1).carrier) : (B c).carrier) =
        (q3 ▸ (q2 ▸ (q1 ▸ y : (B b2).carrier) : (B b3).carrier) : (B c).carrier) := by
    intro B a b1 b2 b3 c p1 p2 q1 q2 q3 y
    cases p1; cases p2; cases q1; cases q2; rfl
  exact hcast_eq (B := (H.sec V).obj) _ _ _ _ _ _

end OMA.P_mo_354692

theorem OMA.solution : type_of% @OMA.S_mo_354692.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F G p q f g
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_354692.homDiff_homDiff E F p f
    · exact OMA.P_mo_354692.homDiff_homComp E F G p q f g
    · intro H r h m x
      exact OMA.P_mo_354692.homComp_assoc E F G H p q r f g h m x
    · exact OMA.P_mo_354692.homDiff_eq_zero_iff_shift E F p f
  · intro I E F k l n f x
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_354692.cechDiff_cechDiff E F k l f
    · exact OMA.P_mo_354692.cechHomDiff_cechHomDiff E F k l f
    · exact OMA.P_mo_354692.cechDiff_cechHomDiff E F k l f
    · exact OMA.P_mo_354692.totDiff_totDiff E F n x
  · intro I E F G k1 l1 k2 l2 g f
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.P_mo_354692.cechDiff_cechCup E F G k1 l1 k2 l2 g f
    · exact OMA.P_mo_354692.cechSign_cechHomDiff_cechCup E F G k1 l1 k2 l2 g f
    · intro H k3 l3 h
      exact OMA.P_mo_354692.cechCup_assoc E F G H k1 l1 k2 l2 k3 l3 h g f
  · refine ⟨?_, ?_, ?_⟩
    · intro I E F G l1 l2 g f σ V hV m x
      dsimp [cechCup, edgeIncl, localSign, localComp, localRes, homComp, abComp]
    · rfl
    · decide
