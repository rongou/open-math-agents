import OMAStatements.S_mo_275856

/-!
# Proof of MathOverflow 275856: Ext^2(O, omega) as a higher extension on P^1 x P^1

We prove `OMA.S_mo_275856.main` over an arbitrary field `K` using:
1. Explicit construction and affine-local exactness of the Koszul sequences `K_x`, `K_y`
   and their spliced 2-extensions `E1`, `E2`, `-E1`, and the middle extension `Emid`.
2. Direct morphisms of 2-extensions `phi1 : Emid -> E1neg` and `phi2 : Emid -> E2`
   establishing `[E2] = -[E1]` in Yoneda `Ext^2(O_X, O_X(-2, -2))`.
3. Vanishing of `Hom_{O_X}(O(a, b), O(c, d))` whenever `c < a` or `d < b`, implying
   no direct morphism `E1 -> E2` or `E2 -> E1` exists.
4. The cubical Cech connecting homomorphism relation `HasCechVal E c`, proved to be
   uniquely determined and invariant under Yoneda equivalence, taking values `+1` on `E1`,
   `-1` on `E2`, and `0` on any 2-extension with `beta = 0`.
-/

namespace OMA.P_mo_275856

open OMA.S_mo_275856

section Helpers

variable {K : Type} [Field K]

private lemma field_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

private lemma field_add_neg_cancel (a : K) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private lemma field_neg_add (a b : K) : -(a + b) = -a + -b := by
  apply field_add_left_cancel (a := a + b)
  rw [field_add_neg_cancel, add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a),
    field_add_neg_cancel, add_zero, field_add_neg_cancel]

private lemma field_neg_neg (a : K) : - -a = a := by
  apply field_add_left_cancel (a := -a)
  rw [field_add_neg_cancel, neg_add_cancel]

private lemma field_mul_neg (r a : K) : r * (-a) = -(r * a) := by
  apply field_add_left_cancel (a := r * a)
  rw [← mul_add, field_add_neg_cancel, mul_zero, field_add_neg_cancel]

/-! ## Section 1: Basic Vector Space, Sheaf, and Laurent Polynomial Lemmas -/

private lemma qcoh_add_zero (F : QcohSheaf K) (U : OpenX) (x : F.sec U) :
    F.add U x (F.zero U) = x := by
  rw [F.add_comm, F.zero_add]

private lemma qcoh_add_right_neg (F : QcohSheaf K) (U : OpenX) (x : F.sec U) :
    F.add U x (F.neg U x) = F.zero U := by
  rw [F.add_comm, F.add_left_neg]

private lemma qcoh_add_left_cancel (F : QcohSheaf K) (U : OpenX) {a x y : F.sec U}
    (h : F.add U a x = F.add U a y) : x = y := by
  have h1 := congrArg (F.add U (F.neg U a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private lemma qcoh_neg_zero (F : QcohSheaf K) (U : OpenX) :
    F.neg U (F.zero U) = F.zero U :=
  qcoh_add_left_cancel F U (a := F.zero U) (by rw [qcoh_add_right_neg, F.zero_add])

private lemma qcoh_neg_neg (F : QcohSheaf K) (U : OpenX) (x : F.sec U) :
    F.neg U (F.neg U x) = x :=
  qcoh_add_left_cancel F U (a := F.neg U x) (by rw [qcoh_add_right_neg, F.add_left_neg])

private lemma qcoh_neg_add (F : QcohSheaf K) (U : OpenX) (x y : F.sec U) :
    F.neg U (F.add U x y) = F.add U (F.neg U x) (F.neg U y) := by
  apply qcoh_add_left_cancel F U (a := F.add U x y)
  rw [qcoh_add_right_neg, F.add_assoc U, ← F.add_assoc U y, F.add_comm U y (F.neg U x),
    F.add_assoc U (F.neg U x), qcoh_add_right_neg, qcoh_add_zero, qcoh_add_right_neg]

private lemma qcoh_sub_eq_zero (F : QcohSheaf K) (U : OpenX) {x y : F.sec U}
    (h : F.add U x (F.neg U y) = F.zero U) : x = y := by
  have h1 := congrArg (fun z => F.add U z y) h
  rw [F.add_assoc, F.add_left_neg, qcoh_add_zero, F.zero_add] at h1
  exact h1

private lemma qcoh_neg_eq_smul (F : QcohSheaf K) (U : OpenX) (x : F.sec U) :
    F.neg U x = F.smul U (-1 : K) x := by
  apply qcoh_add_left_cancel F U (a := x)
  rw [qcoh_add_right_neg]
  symm
  have h0 : F.smul U (0 : K) x = F.zero U := by
    apply qcoh_add_left_cancel F U (a := F.smul U (0 : K) x)
    rw [← F.add_smul, add_zero, qcoh_add_zero]
  calc F.add U x (F.smul U (-1 : K) x)
      = F.add U (F.smul U 1 x) (F.smul U (-1 : K) x) := by rw [F.one_smul]
    _ = F.smul U (1 + -1 : K) x := (F.add_smul U 1 (-1) x).symm
    _ = F.smul U (0 : K) x := by rw [field_add_neg_cancel]
    _ = F.zero U := h0

private lemma qcoh_hom_zero {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) :
    φ.app U (F.zero U) = G.zero U := by
  apply qcoh_add_left_cancel G U (a := φ.app U (F.zero U))
  rw [← φ.app_add, F.zero_add, qcoh_add_zero]

private lemma qcoh_hom_neg {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX) (x : F.sec U) :
    φ.app U (F.neg U x) = G.neg U (φ.app U x) := by
  apply qcoh_add_left_cancel G U (a := φ.app U x)
  rw [← φ.app_add, qcoh_add_right_neg, qcoh_hom_zero, qcoh_add_right_neg]

private lemma qcoh_res_zero (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) :
    F.res h (F.zero U) = F.zero V := by
  apply qcoh_add_left_cancel F V (a := F.res h (F.zero U))
  rw [← F.res_add, F.zero_add, qcoh_add_zero]

private lemma qcoh_res_neg (F : QcohSheaf K) {U V : OpenX} (h : SubOpen U V) (x : F.sec U) :
    F.res h (F.neg U x) = F.neg V (F.res h x) := by
  apply qcoh_add_left_cancel F V (a := F.res h x)
  rw [← F.res_add, qcoh_add_right_neg, qcoh_res_zero, qcoh_add_right_neg]

private lemma qcoh_add_four (F : QcohSheaf K) (U : OpenX) (a b c d : F.sec U) :
    F.add U (F.add U a b) (F.add U c d) = F.add U (F.add U a c) (F.add U b d) := by
  rw [F.add_assoc U, ← F.add_assoc U b c d, F.add_comm U b c, F.add_assoc U c b d, ← F.add_assoc U]

private lemma qcoh_sub_add_cancel (F : QcohSheaf K) (U : OpenX) (x y : F.sec U) :
    F.add U (F.add U x (F.neg U y)) y = x := by
  rw [F.add_assoc, F.add_left_neg, qcoh_add_zero]

private lemma qcoh_neg_eq_self_of_two_eq_zero (F : QcohSheaf K) (h2 : (2 : K) = 0)
    (U : OpenX) (x : F.sec U) : F.neg U x = x := by
  have hm1 : (-1 : K) = 1 := by
    have h11 : (1 : K) + 1 = 0 := by rw [← two_eq_one_add_one]; exact h2
    calc (-1 : K) = -1 + 0 := (add_zero _).symm
      _ = -1 + (1 + 1) := by rw [h11]
      _ = (-1 + 1) + 1 := (add_assoc _ _ _).symm
      _ = 0 + 1 := by rw [neg_add_cancel]
      _ = 1 := zero_add _
  rw [qcoh_neg_eq_smul, hm1, F.one_smul]
  where
    two_eq_one_add_one : (2 : K) = 1 + 1 := one_add_one_eq_two.symm

private lemma laurent_ext {f g : LaurentPoly K} (h : ∀ p q, f.coeff p q = g.coeff p q) :
    f = g := by
  cases f; cases g; congr; funext p q; exact h p q

private lemma lb_ext {a b : Int} {U : OpenX} {x y : (lineBundle (K := K) a b).sec U}
    (h : ∀ p q, x.1.coeff p q = y.1.coeff p q) : x = y :=
  Subtype.ext (laurent_ext h)

private lemma subOpen_refl (U : OpenX) : SubOpen U U :=
  ⟨Or.inl rfl, Or.inl rfl⟩

private lemma subOpen_u01_l (U : Open1) : SubOpen1 U .u01 := Or.inr rfl

private lemma subOpen_to_face (U : OpenX) : SubOpen U (.u01, .u01) :=
  ⟨Or.inr rfl, Or.inr rfl⟩

private lemma subOpen_00_e0 : SubOpen (.u0, .u0) (.u01, .u0) := ⟨Or.inr rfl, Or.inl rfl⟩
private lemma subOpen_10_e0 : SubOpen (.u1, .u0) (.u01, .u0) := ⟨Or.inr rfl, Or.inl rfl⟩
private lemma subOpen_01_e1 : SubOpen (.u0, .u1) (.u01, .u1) := ⟨Or.inr rfl, Or.inl rfl⟩
private lemma subOpen_11_e1 : SubOpen (.u1, .u1) (.u01, .u1) := ⟨Or.inr rfl, Or.inl rfl⟩
private lemma subOpen_00_0e : SubOpen (.u0, .u0) (.u0, .u01) := ⟨Or.inl rfl, Or.inr rfl⟩
private lemma subOpen_01_0e : SubOpen (.u0, .u1) (.u0, .u01) := ⟨Or.inl rfl, Or.inr rfl⟩
private lemma subOpen_10_1e : SubOpen (.u1, .u0) (.u1, .u01) := ⟨Or.inl rfl, Or.inr rfl⟩
private lemma subOpen_11_1e : SubOpen (.u1, .u1) (.u1, .u01) := ⟨Or.inl rfl, Or.inr rfl⟩

private def monomialLP (m n : Int) : LaurentPoly K where
  coeff p q := if p = m ∧ q = n then 1 else 0
  has_bound := ⟨Int.natAbs m + Int.natAbs n, fun p q hpq => by
    have hne : ¬ (p = m ∧ q = n) := by intro ⟨hp, hq⟩; subst hp; subst hq; omega
    simp [hne]⟩

private def monomialFace (a b m n : Int) : (lineBundle (K := K) a b).sec (.u01, .u01) :=
  ⟨monomialLP m n, fun _ _ _ => ⟨trivial, trivial⟩⟩

private def oneSec (a b : Int) : (lineBundle (K := K) a b).sec (.u0, .u0) :=
  ⟨monomialLP 0 0, fun p q hne => by
    dsimp only [monomialLP] at hne
    by_cases h : p = 0 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    · simp [h] at hne⟩

/-! ## Section 2: Koszul Sheaf Morphisms and Exactness of K_x and K_y -/

private def kxIn (a a1 b : Int) (ha : a + 1 = a1) :
    SheafHom (lineBundle (K := K) a b)
      (directSum (lineBundle a1 b) (lineBundle a1 b)) where
  app U x :=
    (⟨⟨fun p q => -x.1.coeff (p - 1) q, by
        rcases x.1.has_bound with ⟨B, hB⟩
        refine ⟨B + 1, fun p q hpq => ?_⟩
        rw [hB (p - 1) q (by rcases hpq with h | h <;> [left; right] <;> omega), neg_zero]⟩,
      fun p q hne => by
        dsimp only at hne
        have hne' : x.1.coeff (p - 1) q ≠ 0 := fun h0 => hne (by rw [h0, neg_zero])
        have ⟨h1, h2⟩ := x.2 (p - 1) q hne'
        refine ⟨?_, h2⟩
        cases hU1 : U.1 with
        | u0 => rw [hU1] at h1; dsimp only [inOpen1] at h1 ⊢; omega
        | u1 => rw [hU1] at h1; dsimp only [inOpen1] at h1 ⊢; omega
        | u01 => trivial⟩,
     ⟨x.1, fun p q hne => by
        have ⟨h1, h2⟩ := x.2 p q hne
        refine ⟨?_, h2⟩
        cases hU1 : U.1 with
        | u0 => rw [hU1] at h1; exact h1
        | u1 => rw [hU1] at h1; dsimp only [inOpen1] at h1 ⊢; omega
        | u01 => trivial⟩)
  app_add U x y := Prod.ext (lb_ext fun p q => field_neg_add _ _) (lb_ext fun _ _ => rfl)
  app_smul U r x := Prod.ext (lb_ext fun p q => (field_mul_neg r _).symm) (lb_ext fun _ _ => rfl)
  app_actU _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_actUInv _ _ := Prod.ext (lb_ext fun p q => by
    dsimp only [directSum, lineBundle, shiftUInvCoeff]; rw [Int.sub_add_cancel, Int.add_sub_cancel])
    (lb_ext fun _ _ => rfl)
  app_actV _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_actVInv _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_res _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)

private def kxOut (a1 a2 b : Int) (ha : a1 + 1 = a2) :
    SheafHom (directSum (lineBundle (K := K) a1 b) (lineBundle a1 b))
      (lineBundle a2 b) where
  app U p :=
    ⟨⟨fun i j => p.1.1.coeff i j + p.2.1.coeff (i - 1) j, by
        rcases p.1.1.has_bound with ⟨B1, hB1⟩
        rcases p.2.1.has_bound with ⟨B2, hB2⟩
        refine ⟨B1 + B2 + 1, fun i j hij => ?_⟩
        rw [hB1 i j (by omega), hB2 (i - 1) j (by rcases hij with h | h <;> [left; right] <;> omega),
          add_zero]⟩,
      fun i j hne => by
        dsimp only at hne
        by_cases h1 : p.1.1.coeff i j = 0
        · rw [h1, zero_add] at hne
          have ⟨hx, hy⟩ := p.2.2 (i - 1) j hne
          refine ⟨?_, hy⟩
          cases hU1 : U.1 with
          | u0 => rw [hU1] at hx; dsimp only [inOpen1] at hx ⊢; omega
          | u1 => rw [hU1] at hx; dsimp only [inOpen1] at hx ⊢; omega
          | u01 => trivial
        · have ⟨hx, hy⟩ := p.1.2 i j h1
          refine ⟨?_, hy⟩
          cases hU1 : U.1 with
          | u0 => rw [hU1] at hx; exact hx
          | u1 => rw [hU1] at hx; dsimp only [inOpen1] at hx ⊢; omega
          | u01 => trivial⟩
  app_add U x y := lb_ext fun i j => by
    dsimp only [directSum, lineBundle]
    rw [add_assoc, ← add_assoc (y.1.1.coeff i j), add_comm (y.1.1.coeff i j),
      add_assoc (x.2.1.coeff (i - 1) j), ← add_assoc]
  app_smul U r x := lb_ext fun i j => by dsimp only [directSum, lineBundle]; rw [mul_add]
  app_actU _ _ := lb_ext fun _ _ => rfl
  app_actUInv _ x := lb_ext fun i j => by
    dsimp only [directSum, lineBundle, shiftUInvCoeff]
    rw [Int.sub_add_cancel, Int.add_sub_cancel]
  app_actV _ _ := lb_ext fun _ _ => rfl
  app_actVInv _ _ := lb_ext fun _ _ => rfl
  app_res _ _ := lb_ext fun _ _ => rfl

private def kyIn (a b b1 : Int) (hb : b + 1 = b1) :
    SheafHom (lineBundle (K := K) a b)
      (directSum (lineBundle a b1) (lineBundle a b1)) where
  app U x :=
    (⟨⟨fun p q => -x.1.coeff p (q - 1), by
        rcases x.1.has_bound with ⟨B, hB⟩
        refine ⟨B + 1, fun p q hpq => ?_⟩
        rw [hB p (q - 1) (by rcases hpq with h | h <;> [left; right] <;> omega), neg_zero]⟩,
      fun p q hne => by
        dsimp only at hne
        have hne' : x.1.coeff p (q - 1) ≠ 0 := fun h0 => hne (by rw [h0, neg_zero])
        have ⟨h1, h2⟩ := x.2 p (q - 1) hne'
        refine ⟨h1, ?_⟩
        cases hU2 : U.2 with
        | u0 => rw [hU2] at h2; dsimp only [inOpen1] at h2 ⊢; omega
        | u1 => rw [hU2] at h2; dsimp only [inOpen1] at h2 ⊢; omega
        | u01 => trivial⟩,
     ⟨x.1, fun p q hne => by
        have ⟨h1, h2⟩ := x.2 p q hne
        refine ⟨h1, ?_⟩
        cases hU2 : U.2 with
        | u0 => rw [hU2] at h2; exact h2
        | u1 => rw [hU2] at h2; dsimp only [inOpen1] at h2 ⊢; omega
        | u01 => trivial⟩)
  app_add U x y := Prod.ext (lb_ext fun p q => field_neg_add _ _) (lb_ext fun _ _ => rfl)
  app_smul U r x := Prod.ext (lb_ext fun p q => (field_mul_neg r _).symm) (lb_ext fun _ _ => rfl)
  app_actU _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_actUInv _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_actV _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)
  app_actVInv _ _ := Prod.ext (lb_ext fun p q => by
    dsimp only [directSum, lineBundle, shiftVInvCoeff]; rw [Int.sub_add_cancel, Int.add_sub_cancel])
    (lb_ext fun _ _ => rfl)
  app_res _ _ := Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl)

private def kyOut (a b1 b2 : Int) (hb : b1 + 1 = b2) :
    SheafHom (directSum (lineBundle (K := K) a b1) (lineBundle a b1))
      (lineBundle a b2) where
  app U p :=
    ⟨⟨fun i j => p.1.1.coeff i j + p.2.1.coeff i (j - 1), by
        rcases p.1.1.has_bound with ⟨B1, hB1⟩
        rcases p.2.1.has_bound with ⟨B2, hB2⟩
        refine ⟨B1 + B2 + 1, fun i j hij => ?_⟩
        rw [hB1 i j (by omega), hB2 i (j - 1) (by rcases hij with h | h <;> [left; right] <;> omega),
          add_zero]⟩,
      fun i j hne => by
        dsimp only at hne
        by_cases h1 : p.1.1.coeff i j = 0
        · rw [h1, zero_add] at hne
          have ⟨hx, hy⟩ := p.2.2 i (j - 1) hne
          refine ⟨hx, ?_⟩
          cases hU2 : U.2 with
          | u0 => rw [hU2] at hy; dsimp only [inOpen1] at hy ⊢; omega
          | u1 => rw [hU2] at hy; dsimp only [inOpen1] at hy ⊢; omega
          | u01 => trivial
        · have ⟨hx, hy⟩ := p.1.2 i j h1
          refine ⟨hx, ?_⟩
          cases hU2 : U.2 with
          | u0 => rw [hU2] at hy; exact hy
          | u1 => rw [hU2] at hy; dsimp only [inOpen1] at hy ⊢; omega
          | u01 => trivial⟩
  app_add U x y := lb_ext fun i j => by
    dsimp only [directSum, lineBundle]
    rw [add_assoc, ← add_assoc (y.1.1.coeff i j), add_comm (y.1.1.coeff i j),
      add_assoc (x.2.1.coeff i (j - 1)), ← add_assoc]
  app_smul U r x := lb_ext fun i j => by dsimp only [directSum, lineBundle]; rw [mul_add]
  app_actU _ _ := lb_ext fun _ _ => rfl
  app_actUInv _ _ := lb_ext fun _ _ => rfl
  app_actV _ _ := lb_ext fun _ _ => rfl
  app_actVInv _ x := lb_ext fun i j => by
    dsimp only [directSum, lineBundle, shiftVInvCoeff]
    rw [Int.sub_add_cancel, Int.add_sub_cancel]
  app_res _ _ := lb_ext fun _ _ => rfl

private lemma kxIn_inj (a a1 b : Int) (ha : a + 1 = a1) (U : OpenX) {x y : (lineBundle (K := K) a b).sec U}
    (h : (kxIn a a1 b ha).app U x = (kxIn a a1 b ha).app U y) : x = y :=
  lb_ext fun p q => by
    have h2 := congrArg (fun z => z.2.1.coeff p q) h
    exact h2

private lemma kxOut_kxIn (a a1 a2 b : Int) (ha1 : a + 1 = a1) (ha2 : a1 + 1 = a2) (U : OpenX) (x : (lineBundle (K := K) a b).sec U) :
    (kxOut a1 a2 b ha2).app U ((kxIn a a1 b ha1).app U x) = (lineBundle a2 b).zero U :=
  lb_ext fun i j => neg_add_cancel (x.1.coeff (i - 1) j)

private lemma kx_exact (a a1 a2 b : Int) (ha1 : a + 1 = a1) (ha2 : a1 + 1 = a2) (U : OpenX)
    (p : (directSum (lineBundle (K := K) a1 b) (lineBundle a1 b)).sec U)
    (h : (kxOut a1 a2 b ha2).app U p = (lineBundle a2 b).zero U) :
    ∃ x : (lineBundle (K := K) a b).sec U, (kxIn a a1 b ha1).app U x = p := by
  have hcoeff : ∀ i j, p.1.1.coeff i j = -p.2.1.coeff (i - 1) j := fun i j => by
    have hi := congrArg (fun z => z.1.coeff i j) h
    dsimp only [kxOut, lineBundle] at hi
    calc p.1.1.coeff i j = p.1.1.coeff i j + 0 := (add_zero _).symm
      _ = p.1.1.coeff i j + (p.2.1.coeff (i - 1) j + -p.2.1.coeff (i - 1) j) := by rw [field_add_neg_cancel]
      _ = (p.1.1.coeff i j + p.2.1.coeff (i - 1) j) + -p.2.1.coeff (i - 1) j := (add_assoc _ _ _).symm
      _ = 0 + -p.2.1.coeff (i - 1) j := by rw [hi]
      _ = -p.2.1.coeff (i - 1) j := zero_add _
  refine ⟨⟨p.2.1, fun i j hne => ?_⟩, Prod.ext (lb_ext fun i j => (hcoeff i j).symm) (lb_ext fun _ _ => rfl)⟩
  have ⟨hx, hy⟩ := p.2.2 i j hne
  refine ⟨?_, hy⟩
  cases hU1 : U.1 with
  | u0 => rw [hU1] at hx; exact hx
  | u1 =>
    have hne1 : p.1.1.coeff (i + 1) j ≠ 0 := by
      rw [hcoeff (i + 1) j, Int.add_sub_cancel]
      intro h0
      exact hne (by rw [← field_neg_neg (p.2.1.coeff i j), h0, neg_zero])
    have ⟨hx1, _⟩ := p.1.2 (i + 1) j hne1
    rw [hU1] at hx1; dsimp only [inOpen1] at hx1 ⊢; omega
  | u01 => trivial

private lemma kxOut_surj (a1 a2 b : Int) (ha2 : a1 + 1 = a2) (U : OpenX) (z : (lineBundle (K := K) a2 b).sec U) :
    ∃ p : (directSum (lineBundle (K := K) a1 b) (lineBundle a1 b)).sec U,
      (kxOut a1 a2 b ha2).app U p = z := by
  cases hU1 : U.1 with
  | u0 =>
    refine ⟨(⟨z.1, fun i j hne => by
      have ⟨hx, hy⟩ := z.2 i j hne; rw [hU1] at hx ⊢; exact ⟨hx, hy⟩⟩,
      (lineBundle a1 b).zero U), lb_ext fun i j => add_zero _⟩
  | u01 =>
    refine ⟨(⟨z.1, fun i j hne => by
      have ⟨_, hy⟩ := z.2 i j hne; rw [hU1]; exact ⟨trivial, hy⟩⟩,
      (lineBundle a1 b).zero U), lb_ext fun i j => add_zero _⟩
  | u1 =>
    refine ⟨((lineBundle a1 b).zero U,
      ⟨shiftUInvCoeff z.1, fun i j hne => by
        have ⟨hx, hy⟩ := z.2 (i + 1) j hne
        rw [hU1] at hx ⊢; dsimp only [inOpen1] at hx ⊢; exact ⟨by omega, hy⟩⟩),
      lb_ext fun i j => by
        dsimp only [kxOut, lineBundle, shiftUInvCoeff]
        rw [zero_add, Int.sub_add_cancel]⟩

private lemma kyIn_inj (a b b1 : Int) (hb : b + 1 = b1) (U : OpenX) {x y : (lineBundle (K := K) a b).sec U}
    (h : (kyIn a b b1 hb).app U x = (kyIn a b b1 hb).app U y) : x = y :=
  lb_ext fun p q => by
    have h2 := congrArg (fun z => z.2.1.coeff p q) h
    exact h2

private lemma kyOut_kyIn (a b b1 b2 : Int) (hb1 : b + 1 = b1) (hb2 : b1 + 1 = b2) (U : OpenX) (x : (lineBundle (K := K) a b).sec U) :
    (kyOut a b1 b2 hb2).app U ((kyIn a b b1 hb1).app U x) = (lineBundle a b2).zero U :=
  lb_ext fun i j => neg_add_cancel (x.1.coeff i (j - 1))

private lemma ky_exact (a b b1 b2 : Int) (hb1 : b + 1 = b1) (hb2 : b1 + 1 = b2) (U : OpenX)
    (p : (directSum (lineBundle (K := K) a b1) (lineBundle a b1)).sec U)
    (h : (kyOut a b1 b2 hb2).app U p = (lineBundle a b2).zero U) :
    ∃ x : (lineBundle (K := K) a b).sec U, (kyIn a b b1 hb1).app U x = p := by
  have hcoeff : ∀ i j, p.1.1.coeff i j = -p.2.1.coeff i (j - 1) := fun i j => by
    have hi := congrArg (fun z => z.1.coeff i j) h
    dsimp only [kyOut, lineBundle] at hi
    calc p.1.1.coeff i j = p.1.1.coeff i j + 0 := (add_zero _).symm
      _ = p.1.1.coeff i j + (p.2.1.coeff i (j - 1) + -p.2.1.coeff i (j - 1)) := by rw [field_add_neg_cancel]
      _ = (p.1.1.coeff i j + p.2.1.coeff i (j - 1)) + -p.2.1.coeff i (j - 1) := (add_assoc _ _ _).symm
      _ = 0 + -p.2.1.coeff i (j - 1) := by rw [hi]
      _ = -p.2.1.coeff i (j - 1) := zero_add _
  refine ⟨⟨p.2.1, fun i j hne => ?_⟩, Prod.ext (lb_ext fun i j => (hcoeff i j).symm) (lb_ext fun _ _ => rfl)⟩
  have ⟨hx, hy⟩ := p.2.2 i j hne
  refine ⟨hx, ?_⟩
  cases hU2 : U.2 with
  | u0 => rw [hU2] at hy; exact hy
  | u1 =>
    have hne1 : p.1.1.coeff i (j + 1) ≠ 0 := by
      rw [hcoeff i (j + 1), Int.add_sub_cancel]
      intro h0
      exact hne (by rw [← field_neg_neg (p.2.1.coeff i j), h0, neg_zero])
    have ⟨_, hy1⟩ := p.1.2 i (j + 1) hne1
    rw [hU2] at hy1; dsimp only [inOpen1] at hy1 ⊢; omega
  | u01 => trivial

private lemma kyOut_surj (a b1 b2 : Int) (hb2 : b1 + 1 = b2) (U : OpenX) (z : (lineBundle (K := K) a b2).sec U) :
    ∃ p : (directSum (lineBundle (K := K) a b1) (lineBundle a b1)).sec U,
      (kyOut a b1 b2 hb2).app U p = z := by
  cases hU2 : U.2 with
  | u0 =>
    refine ⟨(⟨z.1, fun i j hne => by
      have ⟨hx, hy⟩ := z.2 i j hne; rw [hU2] at hy ⊢; exact ⟨hx, hy⟩⟩,
      (lineBundle a b1).zero U), lb_ext fun i j => add_zero _⟩
  | u01 =>
    refine ⟨(⟨z.1, fun i j hne => by
      have ⟨hx, _⟩ := z.2 i j hne; rw [hU2]; exact ⟨hx, trivial⟩⟩,
      (lineBundle a b1).zero U), lb_ext fun i j => add_zero _⟩
  | u1 =>
    refine ⟨((lineBundle a b1).zero U,
      ⟨shiftVInvCoeff z.1, fun i j hne => by
        have ⟨hx, hy⟩ := z.2 i (j + 1) hne
        rw [hU2] at hy ⊢; dsimp only [inOpen1] at hy ⊢; exact ⟨hx, by omega⟩⟩),
      lb_ext fun i j => by
        dsimp only [kyOut, lineBundle, shiftVInvCoeff]
        rw [zero_add, Int.sub_add_cancel]⟩

/-! ## Section 3: Composition, E1, E2, E1neg, Emid, and Zig-Zag Morphisms -/

private def compHom {F G H : QcohSheaf K} (ψ : SheafHom G H) (φ : SheafHom F G) :
    SheafHom F H where
  app U x := ψ.app U (φ.app U x)
  app_add U x y := by rw [φ.app_add, ψ.app_add]
  app_smul U r x := by rw [φ.app_smul, ψ.app_smul]
  app_actU h x := by rw [φ.app_actU, ψ.app_actU]
  app_actUInv h x := by rw [φ.app_actUInv, ψ.app_actUInv]
  app_actV h x := by rw [φ.app_actV, ψ.app_actV]
  app_actVInv h x := by rw [φ.app_actVInv, ψ.app_actVInv]
  app_res h x := by rw [φ.app_res, ψ.app_res]

private def negHom {F G : QcohSheaf K} (φ : SheafHom F G) : SheafHom F G where
  app U x := G.neg U (φ.app U x)
  app_add U x y := by rw [φ.app_add, qcoh_neg_add]
  app_smul U r x := by
    rw [φ.app_smul, qcoh_neg_eq_smul, qcoh_neg_eq_smul, ← G.mul_smul, ← G.mul_smul, mul_comm]
  app_actU h x := by
    rw [φ.app_actU, qcoh_neg_eq_smul, qcoh_neg_eq_smul, G.actU_smul]
  app_actUInv h x := by
    rw [φ.app_actUInv, qcoh_neg_eq_smul, qcoh_neg_eq_smul, G.actUInv_smul]
  app_actV h x := by
    rw [φ.app_actV, qcoh_neg_eq_smul, qcoh_neg_eq_smul, G.actV_smul]
  app_actVInv h x := by
    rw [φ.app_actVInv, qcoh_neg_eq_smul, qcoh_neg_eq_smul, G.actVInv_smul]
  app_res h x := by rw [φ.app_res, qcoh_res_neg]

private def ext1 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1))
  N := directSum (lineBundle (-1) 0) (lineBundle (-1) 0)
  alpha := kyIn (-2) (-2) (-1) rfl
  beta := compHom (kxIn (-2) (-1) 0 rfl) (kyOut (-2) (-1) 0 rfl)
  gamma := kxOut (-1) 0 0 rfl
  alpha_inj U _ _ h := kyIn_inj (-2) (-2) (-1) rfl U h
  beta_alpha U x := by
    dsimp only [compHom]; rw [kyOut_kyIn, qcoh_hom_zero]
  exact_M U m hm := by
    dsimp only [compHom] at hm
    have h0 : (kyOut (-2) (-1) 0 rfl).app U m = (lineBundle (-2) 0).zero U :=
      kxIn_inj (-2) (-1) 0 rfl U (hm.trans (qcoh_hom_zero (kxIn (-2) (-1) 0 rfl) U).symm)
    exact ky_exact (-2) (-2) (-1) 0 rfl rfl U m h0
  gamma_beta U m := kxOut_kxIn (-2) (-1) 0 0 rfl rfl U ((kyOut (-2) (-1) 0 rfl).app U m)
  exact_N U n hn := by
    obtain ⟨w, hw⟩ := kx_exact (-2) (-1) 0 0 rfl rfl U n hn
    obtain ⟨m, hm⟩ := kyOut_surj (-2) (-1) 0 rfl U w
    exact ⟨m, by dsimp only [compHom]; rw [hm, hw]⟩
  gamma_surj U d := kxOut_surj (-1) 0 0 rfl U d

private def ext2 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2))
  N := directSum (lineBundle 0 (-1)) (lineBundle 0 (-1))
  alpha := kxIn (-2) (-1) (-2) rfl
  beta := compHom (kyIn 0 (-2) (-1) rfl) (kxOut (-1) 0 (-2) rfl)
  gamma := kyOut 0 (-1) 0 rfl
  alpha_inj U _ _ h := kxIn_inj (-2) (-1) (-2) rfl U h
  beta_alpha U x := by
    dsimp only [compHom]; rw [kxOut_kxIn, qcoh_hom_zero]
  exact_M U m hm := by
    dsimp only [compHom] at hm
    have h0 : (kxOut (-1) 0 (-2) rfl).app U m = (lineBundle 0 (-2)).zero U :=
      kyIn_inj 0 (-2) (-1) rfl U (hm.trans (qcoh_hom_zero (kyIn 0 (-2) (-1) rfl) U).symm)
    exact kx_exact (-2) (-1) 0 (-2) rfl rfl U m h0
  gamma_beta U m := kyOut_kyIn 0 (-2) (-1) 0 rfl rfl U ((kxOut (-1) 0 (-2) rfl).app U m)
  exact_N U n hn := by
    obtain ⟨w, hw⟩ := ky_exact 0 (-2) (-1) 0 rfl rfl U n hn
    obtain ⟨m, hm⟩ := kxOut_surj (-1) 0 (-2) rfl U w
    exact ⟨m, by dsimp only [compHom]; rw [hm, hw]⟩
  gamma_surj U d := kyOut_surj 0 (-1) 0 rfl U d

private def ext1Neg : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := ext1.M
  N := ext1.N
  alpha := ext1.alpha
  beta := ext1.beta
  gamma := negHom ext1.gamma
  alpha_inj := ext1.alpha_inj
  beta_alpha := ext1.beta_alpha
  exact_M := ext1.exact_M
  gamma_beta U m := by dsimp only [negHom]; rw [ext1.gamma_beta, qcoh_neg_zero]
  exact_N U n hn := by
    dsimp only [negHom] at hn
    apply ext1.exact_N U n
    have h0 := congrArg ((lineBundle 0 0).neg U) hn
    rw [qcoh_neg_neg, qcoh_neg_zero] at h0
    exact h0
  gamma_surj U d := by
    obtain ⟨n, hn⟩ := ext1.gamma_surj U ((lineBundle 0 0).neg U d)
    exact ⟨n, by dsimp only [negHom]; rw [hn, qcoh_neg_neg]⟩

private abbrev EmidM (K : Type) [Field K] : QcohSheaf K :=
  directSum
    (directSum (lineBundle (-1) (-2)) (lineBundle (-1) (-2)))
    (directSum (lineBundle (-2) (-1)) (lineBundle (-2) (-1)))

private abbrev EmidN (K : Type) [Field K] : QcohSheaf K :=
  directSum
    (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))
    (directSum (lineBundle (-1) (-1)) (lineBundle (-1) (-1)))

private def emidAlpha : SheafHom (lineBundle (K := K) (-2) (-2)) (EmidM K) where
  app U a := ((kxIn (-2) (-1) (-2) rfl).app U a, (kyIn (-2) (-2) (-1) rfl).app U a)
  app_add U x y := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_add U x y) ((kyIn (-2) (-2) (-1) rfl).app_add U x y)
  app_smul U r x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_smul U r x) ((kyIn (-2) (-2) (-1) rfl).app_smul U r x)
  app_actU h x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_actU h x) ((kyIn (-2) (-2) (-1) rfl).app_actU h x)
  app_actUInv h x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_actUInv h x) ((kyIn (-2) (-2) (-1) rfl).app_actUInv h x)
  app_actV h x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_actV h x) ((kyIn (-2) (-2) (-1) rfl).app_actV h x)
  app_actVInv h x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_actVInv h x) ((kyIn (-2) (-2) (-1) rfl).app_actVInv h x)
  app_res h x := Prod.ext ((kxIn (-2) (-1) (-2) rfl).app_res h x) ((kyIn (-2) (-2) (-1) rfl).app_res h x)

private def kyIn2 :
    SheafHom (directSum (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))) (EmidN K) where
  app U m := ((kyIn (-1) (-2) (-1) rfl).app U m.1, (kyIn (-1) (-2) (-1) rfl).app U m.2)
  app_add U x y := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_add U x.1 y.1) ((kyIn (-1) (-2) (-1) rfl).app_add U x.2 y.2)
  app_smul U r x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_smul U r x.1) ((kyIn (-1) (-2) (-1) rfl).app_smul U r x.2)
  app_actU h x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_actU h x.1) ((kyIn (-1) (-2) (-1) rfl).app_actU h x.2)
  app_actUInv h x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_actUInv h x.1) ((kyIn (-1) (-2) (-1) rfl).app_actUInv h x.2)
  app_actV h x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_actV h x.1) ((kyIn (-1) (-2) (-1) rfl).app_actV h x.2)
  app_actVInv h x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_actVInv h x.1) ((kyIn (-1) (-2) (-1) rfl).app_actVInv h x.2)
  app_res h x := Prod.ext ((kyIn (-1) (-2) (-1) rfl).app_res h x.1) ((kyIn (-1) (-2) (-1) rfl).app_res h x.2)

private def kxIn2 :
    SheafHom (directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))) (EmidN K) where
  app U m :=
    ((((kxIn (-2) (-1) (-1) rfl).app U m.1).1, ((kxIn (-2) (-1) (-1) rfl).app U m.2).1),
     (((kxIn (-2) (-1) (-1) rfl).app U m.1).2, ((kxIn (-2) (-1) (-1) rfl).app U m.2).2))
  app_add U x y := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_add U x.1 y.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_add U x.2 y.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_smul U r x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_smul U r x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_smul U r x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_actU h x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_actU h x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_actU h x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_actUInv h x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_actUInv h x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_actUInv h x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_actV h x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_actV h x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_actV h x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_actVInv h x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_actVInv h x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_actVInv h x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl
  app_res h x := by
    have h1 := (kxIn (-2) (-1) (-1) rfl).app_res h x.1
    have h2 := (kxIn (-2) (-1) (-1) rfl).app_res h x.2
    dsimp only [EmidN, directSum]
    rw [h1, h2]; rfl

private def subFromSum {F G H : QcohSheaf K} (φ : SheafHom F H) (ψ : SheafHom G H) :
    SheafHom (directSum F G) H where
  app U m := H.add U (φ.app U m.1) (H.neg U (ψ.app U m.2))
  app_add U x y := by
    dsimp only [directSum]
    rw [φ.app_add, ψ.app_add, qcoh_neg_add, qcoh_add_four]
  app_smul U r x := by
    dsimp only [directSum]
    rw [φ.app_smul, ψ.app_smul, H.smul_add,
      qcoh_neg_eq_smul, qcoh_neg_eq_smul, ← H.mul_smul, ← H.mul_smul, mul_comm]
  app_actU h x := by
    dsimp only [directSum]
    rw [φ.app_actU, ψ.app_actU, H.actU_add,
      qcoh_neg_eq_smul, qcoh_neg_eq_smul, H.actU_smul]
  app_actUInv h x := by
    dsimp only [directSum]
    rw [φ.app_actUInv, ψ.app_actUInv, H.actUInv_add,
      qcoh_neg_eq_smul, qcoh_neg_eq_smul, H.actUInv_smul]
  app_actV h x := by
    dsimp only [directSum]
    rw [φ.app_actV, ψ.app_actV, H.actV_add,
      qcoh_neg_eq_smul, qcoh_neg_eq_smul, H.actV_smul]
  app_actVInv h x := by
    dsimp only [directSum]
    rw [φ.app_actVInv, ψ.app_actVInv, H.actVInv_add,
      qcoh_neg_eq_smul, qcoh_neg_eq_smul, H.actVInv_smul]
  app_res h x := by
    dsimp only [directSum]
    rw [φ.app_res, ψ.app_res, H.res_add, qcoh_res_neg]

private def emidBeta : SheafHom (EmidM K) (EmidN K) := subFromSum kyIn2 kxIn2

private def kyOut2 :
    SheafHom (EmidN K) (directSum (lineBundle (K := K) (-1) 0) (lineBundle (-1) 0)) where
  app U n := ((kyOut (-1) (-1) 0 rfl).app U n.1, (kyOut (-1) (-1) 0 rfl).app U n.2)
  app_add U x y := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_add U x.1 y.1) ((kyOut (-1) (-1) 0 rfl).app_add U x.2 y.2)
  app_smul U r x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_smul U r x.1) ((kyOut (-1) (-1) 0 rfl).app_smul U r x.2)
  app_actU h x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_actU h x.1) ((kyOut (-1) (-1) 0 rfl).app_actU h x.2)
  app_actUInv h x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_actUInv h x.1) ((kyOut (-1) (-1) 0 rfl).app_actUInv h x.2)
  app_actV h x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_actV h x.1) ((kyOut (-1) (-1) 0 rfl).app_actV h x.2)
  app_actVInv h x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_actVInv h x.1) ((kyOut (-1) (-1) 0 rfl).app_actVInv h x.2)
  app_res h x := Prod.ext ((kyOut (-1) (-1) 0 rfl).app_res h x.1) ((kyOut (-1) (-1) 0 rfl).app_res h x.2)

private def kxOut2 :
    SheafHom (EmidN K) (directSum (lineBundle (K := K) 0 (-1)) (lineBundle 0 (-1))) where
  app U n := ((kxOut (-1) 0 (-1) rfl).app U (n.1.1, n.2.1), (kxOut (-1) 0 (-1) rfl).app U (n.1.2, n.2.2))
  app_add U x y := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_add U (x.1.1, x.2.1) (y.1.1, y.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_add U (x.1.2, x.2.2) (y.1.2, y.2.2))
  app_smul U r x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_smul U r (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_smul U r (x.1.2, x.2.2))
  app_actU h x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_actU h (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_actU h (x.1.2, x.2.2))
  app_actUInv h x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_actUInv h (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_actUInv h (x.1.2, x.2.2))
  app_actV h x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_actV h (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_actV h (x.1.2, x.2.2))
  app_actVInv h x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_actVInv h (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_actVInv h (x.1.2, x.2.2))
  app_res h x := Prod.ext
    ((kxOut (-1) 0 (-1) rfl).app_res h (x.1.1, x.2.1))
    ((kxOut (-1) 0 (-1) rfl).app_res h (x.1.2, x.2.2))

private def emidGamma : SheafHom (EmidN K) (lineBundle 0 0) :=
  compHom (kxOut (-1) 0 0 rfl) kyOut2

private lemma kyIn2_kxIn (U : OpenX) (a : (lineBundle (K := K) (-2) (-2)).sec U) :
    kyIn2.app U ((kxIn (-2) (-1) (-2) rfl).app U a) = kxIn2.app U ((kyIn (-2) (-2) (-1) rfl).app U a) :=
  Prod.ext
    (Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl))
    (Prod.ext (lb_ext fun _ _ => rfl) (lb_ext fun _ _ => rfl))

private lemma kyOut2_kyIn2 (U : OpenX)
    (m1 : (directSum (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).sec U) :
    kyOut2.app U (kyIn2.app U m1) =
      (directSum (lineBundle (-1) 0) (lineBundle (-1) 0)).zero U :=
  Prod.ext (kyOut_kyIn (-1) (-2) (-1) 0 rfl rfl U m1.1) (kyOut_kyIn (-1) (-2) (-1) 0 rfl rfl U m1.2)

private lemma kyOut2_kxIn2 (U : OpenX)
    (m2 : (directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).sec U) :
    kyOut2.app U (kxIn2.app U m2) =
      (kxIn (-2) (-1) 0 rfl).app U ((kyOut (-2) (-1) 0 rfl).app U m2) :=
  Prod.ext
    (lb_ext fun p q => by dsimp only [kyOut2, kxIn2, kyOut, kxIn]; rw [field_neg_add])
    (lb_ext fun _ _ => rfl)

private lemma kxOut2_kxIn2 (U : OpenX)
    (m2 : (directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).sec U) :
    kxOut2.app U (kxIn2.app U m2) =
      (directSum (lineBundle 0 (-1)) (lineBundle 0 (-1))).zero U :=
  Prod.ext (kxOut_kxIn (-2) (-1) 0 (-1) rfl rfl U m2.1) (kxOut_kxIn (-2) (-1) 0 (-1) rfl rfl U m2.2)

private lemma kxOut2_kyIn2 (U : OpenX)
    (m1 : (directSum (lineBundle (K := K) (-1) (-2)) (lineBundle (-1) (-2))).sec U) :
    kxOut2.app U (kyIn2.app U m1) =
      (kyIn 0 (-2) (-1) rfl).app U ((kxOut (-1) 0 (-2) rfl).app U m1) :=
  Prod.ext
    (lb_ext fun p q => by dsimp only [kxOut2, kyIn2, kxOut, kyIn]; rw [field_neg_add])
    (lb_ext fun _ _ => rfl)

private lemma kyOut_kxOut2 (U : OpenX) (n : (EmidN K).sec U) :
    (kyOut 0 (-1) 0 rfl).app U (kxOut2.app U n) = emidGamma.app U n :=
  lb_ext fun p q => by
    dsimp only [emidGamma, compHom, kxOut, kyOut, kxOut2, kyOut2]
    rw [add_assoc, ← add_assoc (n.2.1.1.coeff (p - 1) q), add_comm (n.2.1.1.coeff (p - 1) q),
      add_assoc (n.1.2.1.coeff p (q - 1)), ← add_assoc]

private def extMid : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0) where
  M := EmidM K
  N := EmidN K
  alpha := emidAlpha
  beta := emidBeta
  gamma := emidGamma
  alpha_inj U _ _ h := kxIn_inj (-2) (-1) (-2) rfl U (congrArg Prod.fst h)
  beta_alpha U a := by
    dsimp only [emidBeta, subFromSum, emidAlpha]
    rw [kyIn2_kxIn, qcoh_add_right_neg]
  exact_M U m hm := by
    have heq : kyIn2.app U m.1 = kxIn2.app U m.2 := qcoh_sub_eq_zero (EmidN K) U hm
    have hky : (kxIn (-2) (-1) 0 rfl).app U ((kyOut (-2) (-1) 0 rfl).app U m.2) =
        (directSum (lineBundle (-1) 0) (lineBundle (-1) 0)).zero U := by
      rw [← kyOut2_kxIn2, ← heq, kyOut2_kyIn2]
    have hky0 : (kyOut (-2) (-1) 0 rfl).app U m.2 = (lineBundle (-2) 0).zero U :=
      kxIn_inj (-2) (-1) 0 rfl U (hky.trans (qcoh_hom_zero (kxIn (-2) (-1) 0 rfl) U).symm)
    obtain ⟨a, ha⟩ := ky_exact (-2) (-2) (-1) 0 rfl rfl U m.2 hky0
    have hm1 : kyIn2.app U m.1 = kyIn2.app U ((kxIn (-2) (-1) (-2) rfl).app U a) := by
      rw [heq, ← ha, kyIn2_kxIn]
    have hm1' : m.1 = (kxIn (-2) (-1) (-2) rfl).app U a :=
      Prod.ext
        (kyIn_inj (-1) (-2) (-1) rfl U (congrArg Prod.fst hm1))
        (kyIn_inj (-1) (-2) (-1) rfl U (congrArg Prod.snd hm1))
    exact ⟨a, Prod.ext hm1'.symm ha⟩
  gamma_beta U m := by
    dsimp only [emidGamma, compHom, emidBeta, subFromSum]
    rw [kyOut2.app_add, qcoh_hom_neg, kyOut2_kyIn2, kyOut2_kxIn2,
      (directSum (lineBundle (-1) 0) (lineBundle (-1) 0)).zero_add,
      qcoh_hom_neg, kxOut_kxIn, qcoh_neg_zero]
  exact_N U n hn := by
    dsimp only [emidGamma, compHom] at hn
    obtain ⟨w, hw⟩ := kx_exact (-2) (-1) 0 0 rfl rfl U (kyOut2.app U n) hn
    obtain ⟨m2, hm2⟩ := kyOut_surj (-2) (-1) 0 rfl U w
    let m2' := (directSum (lineBundle (K := K) (-2) (-1)) (lineBundle (-2) (-1))).neg U m2
    let n' := (EmidN K).add U n (kxIn2.app U m2')
    have hn' : kyOut2.app U n' = (directSum (lineBundle (-1) 0) (lineBundle (-1) 0)).zero U := by
      dsimp only [n', m2']
      rw [kyOut2.app_add, qcoh_hom_neg kxIn2, qcoh_hom_neg kyOut2, kyOut2_kxIn2, hm2, hw,
        qcoh_add_right_neg]
    obtain ⟨m1_1, hm1_1⟩ := ky_exact (-1) (-2) (-1) 0 rfl rfl U n'.1 (congrArg Prod.fst hn')
    obtain ⟨m1_2, hm1_2⟩ := ky_exact (-1) (-2) (-1) 0 rfl rfl U n'.2 (congrArg Prod.snd hn')
    refine ⟨((m1_1, m1_2), m2'), ?_⟩
    dsimp only [emidBeta, subFromSum]
    have hky : kyIn2.app U (m1_1, m1_2) = n' := Prod.ext hm1_1 hm1_2
    rw [hky]
    dsimp only [n']
    rw [(EmidN K).add_assoc, qcoh_add_right_neg, qcoh_add_zero]
  gamma_surj U d := by
    obtain ⟨⟨p1, p2⟩, hp⟩ := kxOut_surj (-1) 0 0 rfl U d
    obtain ⟨n1, hn1⟩ := kyOut_surj (-1) (-1) 0 rfl U p1
    obtain ⟨n2, hn2⟩ := kyOut_surj (-1) (-1) 0 rfl U p2
    exact ⟨(n1, n2), by dsimp only [emidGamma, compHom, kyOut2]; rw [hn1, hn2, hp]⟩

private def projFstHom {F G : QcohSheaf K} : SheafHom (directSum F G) F where
  app _ p := p.1
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

private def projSndHom {F G : QcohSheaf K} : SheafHom (directSum F G) G where
  app _ p := p.2
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

private def inlHom {F G : QcohSheaf K} : SheafHom F (directSum F G) where
  app U x := (x, G.zero U)
  app_add U _ _ := Prod.ext rfl (G.zero_add U _).symm
  app_smul U r _ := Prod.ext rfl (by
    have h0 : G.smul U r (G.zero U) = G.zero U := by
      apply qcoh_add_left_cancel G U (a := G.smul U r (G.zero U))
      rw [← G.smul_add, G.zero_add, qcoh_add_zero]
    exact h0.symm)
  app_actU h _ := Prod.ext rfl (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel G _ (a := G.actU h (G.zero _))
    rw [← G.actU_add, G.zero_add, qcoh_add_zero])
  app_actUInv h _ := Prod.ext rfl (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel G _ (a := G.actUInv h (G.zero _))
    rw [← G.actUInv_add, G.zero_add, qcoh_add_zero])
  app_actV h _ := Prod.ext rfl (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel G _ (a := G.actV h (G.zero _))
    rw [← G.actV_add, G.zero_add, qcoh_add_zero])
  app_actVInv h _ := Prod.ext rfl (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel G _ (a := G.actVInv h (G.zero _))
    rw [← G.actVInv_add, G.zero_add, qcoh_add_zero])
  app_res h _ := Prod.ext rfl (qcoh_res_zero G h).symm

private def inrHom {F G : QcohSheaf K} : SheafHom G (directSum F G) where
  app U x := (F.zero U, x)
  app_add U _ _ := Prod.ext (F.zero_add U _).symm rfl
  app_smul U r _ := Prod.ext (by
    have h0 : F.smul U r (F.zero U) = F.zero U := by
      apply qcoh_add_left_cancel F U (a := F.smul U r (F.zero U))
      rw [← F.smul_add, F.zero_add, qcoh_add_zero]
    exact h0.symm) rfl
  app_actU h _ := Prod.ext (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel F _ (a := F.actU h (F.zero _))
    rw [← F.actU_add, F.zero_add, qcoh_add_zero]) rfl
  app_actUInv h _ := Prod.ext (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel F _ (a := F.actUInv h (F.zero _))
    rw [← F.actUInv_add, F.zero_add, qcoh_add_zero]) rfl
  app_actV h _ := Prod.ext (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel F _ (a := F.actV h (F.zero _))
    rw [← F.actV_add, F.zero_add, qcoh_add_zero]) rfl
  app_actVInv h _ := Prod.ext (by
    dsimp only [directSum]; symm; apply qcoh_add_left_cancel F _ (a := F.actVInv h (F.zero _))
    rw [← F.actVInv_add, F.zero_add, qcoh_add_zero]) rfl
  app_res h _ := Prod.ext (qcoh_res_zero F h).symm rfl

private def phiMidToE1Neg : TwoExtHom (extMid (K := K)) ext1Neg where
  phiM := projSndHom
  phiN := negHom kyOut2
  sq1 _ _ := rfl
  sq2 U m := by
    dsimp only [extMid, ext1Neg, ext1, emidBeta, subFromSum, projSndHom, negHom, compHom]
    rw [kyOut2.app_add, qcoh_hom_neg kyOut2, kyOut2_kyIn2, kyOut2_kxIn2,
      (directSum (lineBundle (-1) 0) (lineBundle (-1) 0)).zero_add, qcoh_neg_neg]
  sq3 U n := by
    dsimp only [extMid, ext1Neg, ext1, emidGamma, negHom, compHom]
    rw [qcoh_hom_neg (kxOut (-1) 0 0 rfl), qcoh_neg_neg]

private def phiMidToE2 : TwoExtHom (extMid (K := K)) ext2 where
  phiM := projFstHom
  phiN := kxOut2
  sq1 _ _ := rfl
  sq2 U m := by
    dsimp only [extMid, ext2, emidBeta, subFromSum, projFstHom, compHom]
    rw [kxOut2.app_add, qcoh_hom_neg kxOut2, kxOut2_kyIn2, kxOut2_kxIn2,
      qcoh_neg_zero, qcoh_add_zero]
  sq3 U n := kyOut_kxOut2 U n

private def idHom (F : QcohSheaf K) : SheafHom F F where
  app _ x := x
  app_add _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_actU _ _ := rfl
  app_actUInv _ _ := rfl
  app_actV _ _ := rfl
  app_actVInv _ _ := rfl
  app_res _ _ := rfl

private lemma yoneda_ext1_ext2_of_two_eq_zero (h2 : (2 : K) = 0) :
    YonedaEquiv (ext1 (K := K)) ext2 := by
  have h1neg : TwoExtHom (ext1 (K := K)) ext1Neg :=
    { phiM := idHom ext1.M
      phiN := idHom ext1.N
      sq1 := fun _ _ => rfl
      sq2 := fun _ _ => rfl
      sq3 := fun U n => by
        dsimp only [ext1Neg, idHom, negHom]
        exact qcoh_neg_eq_self_of_two_eq_zero (lineBundle 0 0) h2 U _ }
  exact YonedaEquiv.trans (YonedaEquiv.step h1neg)
    (YonedaEquiv.trans (YonedaEquiv.symm (YonedaEquiv.step phiMidToE1Neg))
      (YonedaEquiv.step phiMidToE2))

/-! ## Section 4: Vanishing of Hom(O(a, b), O(c, d)) and No Direct Morphisms -/

private lemma ne_u1_face : (Open1.u01 : Open1) ≠ Open1.u1 := by decide
private lemma ne_u0_face : (Open1.u01 : Open1) ≠ Open1.u0 := by decide

private def iterActU (F : QcohSheaf K) : Nat → F.sec (.u01, .u01) → F.sec (.u01, .u01)
  | 0, x => x
  | k + 1, x => F.actU ne_u1_face (iterActU F k x)

private def iterActUInv (F : QcohSheaf K) : Nat → F.sec (.u01, .u01) → F.sec (.u01, .u01)
  | 0, x => x
  | k + 1, x => F.actUInv ne_u0_face (iterActUInv F k x)

private def iterActV (F : QcohSheaf K) : Nat → F.sec (.u01, .u01) → F.sec (.u01, .u01)
  | 0, x => x
  | k + 1, x => F.actV ne_u1_face (iterActV F k x)

private def iterActVInv (F : QcohSheaf K) : Nat → F.sec (.u01, .u01) → F.sec (.u01, .u01)
  | 0, x => x
  | k + 1, x => F.actVInv ne_u0_face (iterActVInv F k x)

private def actUPow (F : QcohSheaf K) (m : Int) (x : F.sec (.u01, .u01)) : F.sec (.u01, .u01) :=
  match m with
  | Int.ofNat k => iterActU F k x
  | Int.negSucc k => iterActUInv F (k + 1) x

private def actVPow (F : QcohSheaf K) (n : Int) (x : F.sec (.u01, .u01)) : F.sec (.u01, .u01) :=
  match n with
  | Int.ofNat k => iterActV F k x
  | Int.negSucc k => iterActVInv F (k + 1) x

private lemma hom_iterActU {F G : QcohSheaf K} (φ : SheafHom F G) (k : Nat) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (iterActU F k x) = iterActU G k (φ.app (.u01, .u01) x) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [iterActU]; rw [φ.app_actU, ih]

private lemma hom_iterActUInv {F G : QcohSheaf K} (φ : SheafHom F G) (k : Nat) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (iterActUInv F k x) = iterActUInv G k (φ.app (.u01, .u01) x) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [iterActUInv]; rw [φ.app_actUInv, ih]

private lemma hom_iterActV {F G : QcohSheaf K} (φ : SheafHom F G) (k : Nat) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (iterActV F k x) = iterActV G k (φ.app (.u01, .u01) x) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [iterActV]; rw [φ.app_actV, ih]

private lemma hom_iterActVInv {F G : QcohSheaf K} (φ : SheafHom F G) (k : Nat) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (iterActVInv F k x) = iterActVInv G k (φ.app (.u01, .u01) x) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [iterActVInv]; rw [φ.app_actVInv, ih]

private lemma hom_actUPow {F G : QcohSheaf K} (φ : SheafHom F G) (m : Int) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (actUPow F m x) = actUPow G m (φ.app (.u01, .u01) x) := by
  cases m with
  | ofNat k => exact hom_iterActU φ k x
  | negSucc k => exact hom_iterActUInv φ (k + 1) x

private lemma hom_actVPow {F G : QcohSheaf K} (φ : SheafHom F G) (n : Int) (x : F.sec (.u01, .u01)) :
    φ.app (.u01, .u01) (actVPow F n x) = actVPow G n (φ.app (.u01, .u01) x) := by
  cases n with
  | ofNat k => exact hom_iterActV φ k x
  | negSucc k => exact hom_iterActVInv φ (k + 1) x

private lemma lb_iterActU_coeff (a b : Int) (k : Nat)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (iterActU (lineBundle a b) k x).1.coeff p q = x.1.coeff (p - k) q := by
  induction k generalizing p with
  | zero => simp [iterActU]
  | succ k ih =>
    change (iterActU (lineBundle a b) k x).1.coeff (p - 1) q = _
    rw [ih (p - 1)]
    congr 1; omega

private lemma lb_iterActUInv_coeff (a b : Int) (k : Nat)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (iterActUInv (lineBundle a b) k x).1.coeff p q = x.1.coeff (p + k) q := by
  induction k generalizing p with
  | zero => simp [iterActUInv]
  | succ k ih =>
    change (iterActUInv (lineBundle a b) k x).1.coeff (p + 1) q = _
    rw [ih (p + 1)]
    congr 1; omega

private lemma lb_iterActV_coeff (a b : Int) (k : Nat)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (iterActV (lineBundle a b) k x).1.coeff p q = x.1.coeff p (q - k) := by
  induction k generalizing q with
  | zero => simp [iterActV]
  | succ k ih =>
    change (iterActV (lineBundle a b) k x).1.coeff p (q - 1) = _
    rw [ih (q - 1)]
    congr 1; omega

private lemma lb_iterActVInv_coeff (a b : Int) (k : Nat)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (iterActVInv (lineBundle a b) k x).1.coeff p q = x.1.coeff p (q + k) := by
  induction k generalizing q with
  | zero => simp [iterActVInv]
  | succ k ih =>
    change (iterActVInv (lineBundle a b) k x).1.coeff p (q + 1) = _
    rw [ih (q + 1)]
    congr 1; omega

private lemma lb_actUPow_coeff (a b m : Int)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (actUPow (lineBundle a b) m x).1.coeff p q = x.1.coeff (p - m) q := by
  cases m with
  | ofNat k => exact lb_iterActU_coeff a b k x p q
  | negSucc k =>
    dsimp only [actUPow]
    rw [lb_iterActUInv_coeff a b (k + 1) x p q]
    have heq : p + ↑(k + 1) = p - Int.negSucc k := by omega
    rw [heq]

private lemma lb_actVPow_coeff (a b n : Int)
    (x : (lineBundle (K := K) a b).sec (.u01, .u01)) (p q : Int) :
    (actVPow (lineBundle a b) n x).1.coeff p q = x.1.coeff p (q - n) := by
  cases n with
  | ofNat k => exact lb_iterActV_coeff a b k x p q
  | negSucc k =>
    dsimp only [actVPow]
    rw [lb_iterActVInv_coeff a b (k + 1) x p q]
    have heq : q + ↑(k + 1) = q - Int.negSucc k := by omega
    rw [heq]

private lemma lb_monomial_eq_act (a b m n : Int) :
    monomialFace (K := K) a b m n =
      actUPow (lineBundle a b) m (actVPow (lineBundle a b) n (monomialFace a b 0 0)) := by
  apply lb_ext; intro p q
  rw [lb_actUPow_coeff, lb_actVPow_coeff]
  dsimp only [monomialFace, monomialLP]
  have hiff : (p = m ∧ q = n) ↔ (p - m = 0 ∧ q - n = 0) := by omega
  by_cases h : p = m ∧ q = n
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- Constructive finite sum of sections over `[-B, B]` along one integer coordinate. -/
private def sumIntRange (F : QcohSheaf K) (U : OpenX) (f : Int → F.sec U) : Nat → F.sec U
  | 0 => f 0
  | k + 1 => F.add U (F.add U (sumIntRange F U f k) (f (((k + 1 : Nat) : Int)))) (f (-(((k + 1 : Nat) : Int))))

private lemma hom_sumIntRange {F G : QcohSheaf K} (φ : SheafHom F G) (U : OpenX)
    (f : Int → F.sec U) (B : Nat) :
    φ.app U (sumIntRange F U f B) = sumIntRange G U (fun i => φ.app U (f i)) B := by
  induction B with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumIntRange]
    rw [φ.app_add, φ.app_add, ih]

private lemma sumIntRange_zero (F : QcohSheaf K) (U : OpenX) (f : Int → F.sec U)
    (h : ∀ i, f i = F.zero U) (B : Nat) :
    sumIntRange F U f B = F.zero U := by
  induction B with
  | zero => exact h 0
  | succ k ih =>
    dsimp only [sumIntRange]
    rw [ih, h, h, F.zero_add, F.zero_add]

private lemma field_one_ne_zero : (1 : K) ≠ 0 := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  exact hxy (by
    calc x = 1 * x := (one_mul x).symm
      _ = 0 * x := by rw [h]
      _ = 0 := zero_mul x
      _ = 0 * y := (zero_mul y).symm
      _ = 1 * y := by rw [h]
      _ = y := one_mul y)

private lemma field_zero_ne_one : (0 : K) ≠ 1 := field_one_ne_zero.symm

private lemma sumIntRange_lb_coeff_zero (a b : Int)
    (f : Int → (lineBundle (K := K) a b).sec (.u01, .u01)) (B : Nat) (p q : Int)
    (h0 : ∀ i, Int.natAbs i ≤ B → (f i).1.coeff p q = 0) :
    (sumIntRange (lineBundle a b) (.u01, .u01) f B).1.coeff p q = 0 := by
  induction B with
  | zero => exact h0 0 (by omega)
  | succ k ih =>
    change (sumIntRange (lineBundle a b) (.u01, .u01) f k).1.coeff p q +
      (f (((k + 1 : Nat) : Int))).1.coeff p q + (f (-(((k + 1 : Nat) : Int)))).1.coeff p q = 0
    rw [ih (fun i hi => h0 i (by omega)),
      h0 ((k + 1 : Nat) : Int) (by omega),
      h0 (-((k + 1 : Nat) : Int)) (by omega),
      add_zero, add_zero]

private lemma sumIntRange_lb_coeff (a b : Int)
    (f : Int → (lineBundle (K := K) a b).sec (.u01, .u01)) (B : Nat) (p q idx : Int)
    (hsupp : ∀ i, i ≠ idx → (f i).1.coeff p q = 0)
    (hidx : Int.natAbs idx ≤ B) :
    (sumIntRange (lineBundle a b) (.u01, .u01) f B).1.coeff p q = (f idx).1.coeff p q := by
  induction B with
  | zero =>
    have h0 : idx = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    change (sumIntRange (lineBundle a b) (.u01, .u01) f k).1.coeff p q +
      (f (((k + 1 : Nat) : Int))).1.coeff p q + (f (-(((k + 1 : Nat) : Int)))).1.coeff p q = _
    by_cases hle : Int.natAbs idx ≤ k
    · rw [ih hle,
        hsupp ((k + 1 : Nat) : Int) (by omega),
        hsupp (-((k + 1 : Nat) : Int)) (by omega),
        add_zero, add_zero]
    · have hzero : (sumIntRange (lineBundle a b) (.u01, .u01) f k).1.coeff p q = 0 :=
        sumIntRange_lb_coeff_zero a b f k p q (fun i hi => hsupp i (by omega))
      rw [hzero, zero_add]
      by_cases hpos : idx = ((k + 1 : Nat) : Int)
      · rw [hpos, hsupp (-((k + 1 : Nat) : Int)) (by omega), add_zero]
      · have hneg : idx = -((k + 1 : Nat) : Int) := by omega
        rw [hneg, hsupp ((k + 1 : Nat) : Int) (by omega), zero_add]

private lemma lb_face_eq_sumBox (a b : Int) (x : (lineBundle (K := K) a b).sec (.u01, .u01))
    (B : Nat) (hB : ∀ p q, (Int.natAbs p > B ∨ Int.natAbs q > B) → x.1.coeff p q = 0) :
    x = sumIntRange (lineBundle a b) (.u01, .u01)
          (fun m => sumIntRange (lineBundle a b) (.u01, .u01)
            (fun n => (lineBundle a b).smul (.u01, .u01) (x.1.coeff m n) (monomialFace a b m n)) B) B := by
  apply lb_ext; intro p q
  by_cases hbox : Int.natAbs p ≤ B ∧ Int.natAbs q ≤ B
  · rw [sumIntRange_lb_coeff a b _ B p q p]
    · rw [sumIntRange_lb_coeff a b _ B p q q]
      · dsimp only [lineBundle, monomialFace, monomialLP]; simp
      · intro j hj; dsimp only [lineBundle, monomialFace, monomialLP]
        have hne : ¬ (p = p ∧ q = j) := fun ⟨_, h⟩ => hj h.symm
        rw [if_neg hne, mul_zero]
      · exact hbox.2
    · intro i hi
      exact sumIntRange_lb_coeff_zero a b _ B p q fun n _ => by
        dsimp only [lineBundle, monomialFace, monomialLP]
        have hne : ¬ (p = i ∧ q = n) := fun ⟨h, _⟩ => hi h.symm
        simp [hne]
    · exact hbox.1
  · have hx0 : x.1.coeff p q = 0 := hB p q (by omega)
    rw [hx0]
    symm
    exact sumIntRange_lb_coeff_zero a b _ B p q fun i _ =>
      sumIntRange_lb_coeff_zero a b _ B p q fun n _ => by
        dsimp only [lineBundle, monomialFace, monomialLP]
        by_cases h : p = i ∧ q = n
        · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩, hx0, mul_one]
        · rw [if_neg h, mul_zero]

private lemma hom_lineBundle_zero_of_lt {a b c d : Int} (hlt : c < a ∨ d < b)
    (φ : SheafHom (lineBundle (K := K) a b) (lineBundle c d)) :
    ∀ U x, φ.app U x = (lineBundle c d).zero U := by
  let g00 : (lineBundle (K := K) c d).sec (.u0, .u0) := φ.app (.u0, .u0) (oneSec a b)
  have hface1 : φ.app (.u01, .u01) (monomialFace a b 0 0) =
      (lineBundle c d).res (subOpen_to_face (.u0, .u0)) g00 := by
    have hr := φ.app_res (subOpen_to_face (.u0, .u0)) (oneSec a b)
    exact hr
  have hg_zero : g00.1 = ((lineBundle (K := K) c d).zero (.u0, .u0)).1 := by
    apply laurent_ext; intro p q
    apply Classical.byContradiction; intro hne
    have ⟨hp0, hq0⟩ := g00.2 p q hne
    dsimp only [inOpen1] at hp0 hq0
    rcases hlt with hca | hdb
    · let ua : (lineBundle (K := K) a b).sec (.u1, .u0) :=
        ⟨monomialLP a 0, fun i j hij => by
          dsimp only [monomialLP] at hij
          by_cases h : i = a ∧ j = 0
          · rcases h with ⟨rfl, rfl⟩; exact ⟨Int.le_refl _, Int.le_refl _⟩
          · simp [h] at hij⟩
      let ga : (lineBundle (K := K) c d).sec (.u1, .u0) := φ.app (.u1, .u0) ua
      have hres_eq : (lineBundle c d).res (subOpen_to_face (.u1, .u0)) ga =
          actUPow (lineBundle c d) a ((lineBundle c d).res (subOpen_to_face (.u0, .u0)) g00) := by
        have hr1 := (φ.app_res (subOpen_to_face (.u1, .u0)) ua).symm
        have hua : (lineBundle (K := K) a b).res (subOpen_to_face (.u1, .u0)) ua =
            actUPow (lineBundle a b) a (monomialFace a b 0 0) := by
          apply lb_ext; intro i j
          rw [lb_actUPow_coeff]
          dsimp only [lineBundle, ua, monomialFace, monomialLP]
          have hiff : (i = a ∧ j = 0) ↔ (i - a = 0 ∧ j = 0) := by omega
          by_cases h : i = a ∧ j = 0
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        rw [hr1, hua, hom_actUPow, hface1]
      have hcoeff := congrArg (fun z => z.1.coeff (p + a) q) hres_eq
      rw [lb_actUPow_coeff] at hcoeff
      dsimp only [lineBundle] at hcoeff
      rw [Int.add_sub_cancel] at hcoeff
      have hne' : ga.1.coeff (p + a) q ≠ 0 := by rw [hcoeff]; exact hne
      have ⟨hle, _⟩ := ga.2 (p + a) q hne'
      dsimp only [inOpen1] at hle
      omega
    · let vb : (lineBundle (K := K) a b).sec (.u0, .u1) :=
        ⟨monomialLP 0 b, fun i j hij => by
          dsimp only [monomialLP] at hij
          by_cases h : i = 0 ∧ j = b
          · rcases h with ⟨rfl, rfl⟩; exact ⟨Int.le_refl _, Int.le_refl _⟩
          · simp [h] at hij⟩
      let gb : (lineBundle (K := K) c d).sec (.u0, .u1) := φ.app (.u0, .u1) vb
      have hres_eq : (lineBundle c d).res (subOpen_to_face (.u0, .u1)) gb =
          actVPow (lineBundle c d) b ((lineBundle c d).res (subOpen_to_face (.u0, .u0)) g00) := by
        have hr1 := (φ.app_res (subOpen_to_face (.u0, .u1)) vb).symm
        have hvb : (lineBundle (K := K) a b).res (subOpen_to_face (.u0, .u1)) vb =
            actVPow (lineBundle a b) b (monomialFace a b 0 0) := by
          apply lb_ext; intro i j
          rw [lb_actVPow_coeff]
          dsimp only [lineBundle, vb, monomialFace, monomialLP]
          have hiff : (i = 0 ∧ j = b) ↔ (i = 0 ∧ j - b = 0) := by omega
          by_cases h : i = 0 ∧ j = b
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        rw [hr1, hvb, hom_actVPow, hface1]
      have hcoeff := congrArg (fun z => z.1.coeff p (q + b)) hres_eq
      rw [lb_actVPow_coeff] at hcoeff
      dsimp only [lineBundle] at hcoeff
      rw [Int.add_sub_cancel] at hcoeff
      have hne' : gb.1.coeff p (q + b) ≠ 0 := by rw [hcoeff]; exact hne
      have ⟨_, hle⟩ := gb.2 p (q + b) hne'
      dsimp only [inOpen1] at hle
      omega
  have hface0 : φ.app (.u01, .u01) (monomialFace a b 0 0) = (lineBundle c d).zero (.u01, .u01) := by
    rw [hface1]
    exact Subtype.ext hg_zero
  have hmono0 : ∀ m n, φ.app (.u01, .u01) (monomialFace a b m n) = (lineBundle c d).zero (.u01, .u01) := by
    intro m n
    rw [lb_monomial_eq_act, hom_actUPow, hom_actVPow, hface0]
    apply lb_ext; intro p q
    rw [lb_actUPow_coeff, lb_actVPow_coeff]; rfl
  have hface_all : ∀ x, φ.app (.u01, .u01) x = (lineBundle c d).zero (.u01, .u01) := by
    intro x
    rcases x.1.has_bound with ⟨B, hB⟩
    rw [lb_face_eq_sumBox a b x B hB, hom_sumIntRange]
    apply sumIntRange_zero
    intro m
    rw [hom_sumIntRange]
    apply sumIntRange_zero
    intro n
    rw [φ.app_smul, hmono0]
    exact lb_ext fun _ _ => mul_zero _
  intro U x
  have hres := φ.app_res (subOpen_to_face U) x
  rw [hface_all] at hres
  exact lb_ext fun p q => (congrArg (fun z => z.1.coeff p q) hres).symm

private lemma no_direct_E1_to_E2 : ¬ Nonempty (TwoExtHom (ext1 (K := K)) ext2) := by
  rintro ⟨φ⟩
  have h11 := hom_lineBundle_zero_of_lt (Or.inr (by omega : (-2 : Int) < -1))
    (compHom projFstHom (compHom φ.phiM inlHom))
  have h12 := hom_lineBundle_zero_of_lt (Or.inr (by omega : (-2 : Int) < -1))
    (compHom projFstHom (compHom φ.phiM inrHom))
  have h21 := hom_lineBundle_zero_of_lt (Or.inr (by omega : (-2 : Int) < -1))
    (compHom projSndHom (compHom φ.phiM inlHom))
  have h22 := hom_lineBundle_zero_of_lt (Or.inr (by omega : (-2 : Int) < -1))
    (compHom projSndHom (compHom φ.phiM inrHom))
  have hphiM_zero : ∀ U m, φ.phiM.app U m = ext2.M.zero U := by
    intro U m
    have hm : m = ext1.M.add U (inlHom.app U m.1) (inrHom.app U m.2) :=
      Prod.ext (qcoh_add_zero _ U m.1).symm ((lineBundle (-2) (-1)).zero_add U m.2).symm
    have hadd : φ.phiM.app U m =
        ext2.M.add U (φ.phiM.app U (inlHom.app U m.1)) (φ.phiM.app U (inrHom.app U m.2)) :=
      (congrArg (φ.phiM.app U) hm).trans (φ.phiM.app_add U _ _)
    rw [hadd]
    refine Prod.ext ?_ ?_
    · have a1 := h11 U m.1; have a2 := h12 U m.2
      dsimp only [compHom, projFstHom] at a1 a2
      dsimp only [ext2, directSum]; rw [a1, a2, (lineBundle (-1) (-2)).zero_add]
    · have b1 := h21 U m.1; have b2 := h22 U m.2
      dsimp only [compHom, projSndHom] at b1 b2
      dsimp only [ext2, directSum]; rw [b1, b2, (lineBundle (-1) (-2)).zero_add]
  have hsq := φ.sq1 (.u0, .u0) (oneSec (-2) (-2))
  rw [hphiM_zero] at hsq
  have hcoeff := congrArg (fun z => z.2.1.coeff 0 0) hsq
  dsimp only [ext2, directSum, kxIn, lineBundle, oneSec, monomialLP] at hcoeff
  exact field_zero_ne_one hcoeff

private lemma no_direct_E2_to_E1 : ¬ Nonempty (TwoExtHom (ext2 (K := K)) ext1) := by
  rintro ⟨φ⟩
  have h11 := hom_lineBundle_zero_of_lt (Or.inl (by omega : (-2 : Int) < -1))
    (compHom projFstHom (compHom φ.phiM inlHom))
  have h12 := hom_lineBundle_zero_of_lt (Or.inl (by omega : (-2 : Int) < -1))
    (compHom projFstHom (compHom φ.phiM inrHom))
  have h21 := hom_lineBundle_zero_of_lt (Or.inl (by omega : (-2 : Int) < -1))
    (compHom projSndHom (compHom φ.phiM inlHom))
  have h22 := hom_lineBundle_zero_of_lt (Or.inl (by omega : (-2 : Int) < -1))
    (compHom projSndHom (compHom φ.phiM inrHom))
  have hphiM_zero : ∀ U m, φ.phiM.app U m = ext1.M.zero U := by
    intro U m
    have hm : m = ext2.M.add U (inlHom.app U m.1) (inrHom.app U m.2) :=
      Prod.ext (qcoh_add_zero _ U m.1).symm ((lineBundle (-1) (-2)).zero_add U m.2).symm
    have hadd : φ.phiM.app U m =
        ext1.M.add U (φ.phiM.app U (inlHom.app U m.1)) (φ.phiM.app U (inrHom.app U m.2)) :=
      (congrArg (φ.phiM.app U) hm).trans (φ.phiM.app_add U _ _)
    rw [hadd]
    refine Prod.ext ?_ ?_
    · have a1 := h11 U m.1; have a2 := h12 U m.2
      dsimp only [compHom, projFstHom] at a1 a2
      dsimp only [ext1, directSum]; rw [a1, a2, (lineBundle (-2) (-1)).zero_add]
    · have b1 := h21 U m.1; have b2 := h22 U m.2
      dsimp only [compHom, projSndHom] at b1 b2
      dsimp only [ext1, directSum]; rw [b1, b2, (lineBundle (-2) (-1)).zero_add]
  have hsq := φ.sq1 (.u0, .u0) (oneSec (-2) (-2))
  rw [hphiM_zero] at hsq
  have hcoeff := congrArg (fun z => z.2.1.coeff 0 0) hsq
  dsimp only [ext1, directSum, kyIn, lineBundle, oneSec, monomialLP] at hcoeff
  exact field_zero_ne_one hcoeff

/-! ## Section 5: Cubical Cech Connecting Homomorphism Invariant -/

private def oneO00 (U : OpenX) : (lineBundle (K := K) 0 0).sec U :=
  ⟨monomialLP 0 0, fun p q hne => by
    dsimp only [monomialLP] at hne
    by_cases h : p = 0 ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by cases U.1 <;> simp [inOpen1], by cases U.2 <;> simp [inOpen1]⟩
    · simp [h] at hne⟩

/-- Cubical Cech differential `d^1 : C^1(F) -> C^2(F)` on the 4-chart cover of `P^1 x P^1`. -/
private def cechD1 (F : QcohSheaf K)
    (me0 : F.sec (.u01, .u0)) (me1 : F.sec (.u01, .u1))
    (m0e : F.sec (.u0, .u01)) (m1e : F.sec (.u1, .u01)) : F.sec (.u01, .u01) :=
  let r_e0 := F.res (subOpen_to_face (.u01, .u0)) me0
  let r_e1 := F.res (subOpen_to_face (.u01, .u1)) me1
  let r_0e := F.res (subOpen_to_face (.u0, .u01)) m0e
  let r_1e := F.res (subOpen_to_face (.u1, .u01)) m1e
  F.add (.u01, .u01)
    (F.add (.u01, .u01) r_e1 (F.neg (.u01, .u01) r_e0))
    (F.neg (.u01, .u01) (F.add (.u01, .u01) r_1e (F.neg (.u01, .u01) r_0e)))

private lemma cechD1_d0 (F : QcohSheaf K)
    (w00 : F.sec (.u0, .u0)) (w10 : F.sec (.u1, .u0))
    (w01 : F.sec (.u0, .u1)) (w11 : F.sec (.u1, .u1)) :
    cechD1 F
      (F.add (.u01, .u0) (F.res subOpen_10_e0 w10) (F.neg (.u01, .u0) (F.res subOpen_00_e0 w00)))
      (F.add (.u01, .u1) (F.res subOpen_11_e1 w11) (F.neg (.u01, .u1) (F.res subOpen_01_e1 w01)))
      (F.add (.u0, .u01) (F.res subOpen_01_0e w01) (F.neg (.u0, .u01) (F.res subOpen_00_0e w00)))
      (F.add (.u1, .u01) (F.res subOpen_11_1e w11) (F.neg (.u1, .u01) (F.res subOpen_10_1e w10))) =
    F.zero (.u01, .u01) := by
  dsimp only [cechD1]
  rw [F.res_add, F.res_add, F.res_add, F.res_add,
    qcoh_res_neg, qcoh_res_neg, qcoh_res_neg, qcoh_res_neg,
    F.res_comp _ _ (subOpen_to_face (.u1, .u1)),
    F.res_comp _ _ (subOpen_to_face (.u0, .u1)),
    F.res_comp _ _ (subOpen_to_face (.u1, .u0)),
    F.res_comp _ _ (subOpen_to_face (.u0, .u0)),
    F.res_comp _ _ (subOpen_to_face (.u1, .u1)),
    F.res_comp _ _ (subOpen_to_face (.u1, .u0)),
    F.res_comp _ _ (subOpen_to_face (.u0, .u1)),
    F.res_comp _ _ (subOpen_to_face (.u0, .u0))]
  let a := F.res (subOpen_to_face (.u1, .u1)) w11
  let b := F.res (subOpen_to_face (.u0, .u1)) w01
  let c := F.res (subOpen_to_face (.u1, .u0)) w10
  let d := F.res (subOpen_to_face (.u0, .u0)) w00
  change F.add (.u01, .u01)
      (F.add (.u01, .u01) (F.add (.u01, .u01) a (F.neg (.u01, .u01) b))
        (F.neg (.u01, .u01) (F.add (.u01, .u01) c (F.neg (.u01, .u01) d))))
      (F.neg (.u01, .u01) (F.add (.u01, .u01) (F.add (.u01, .u01) a (F.neg (.u01, .u01) c))
        (F.neg (.u01, .u01) (F.add (.u01, .u01) b (F.neg (.u01, .u01) d))))) =
    F.zero (.u01, .u01)
  have hsame : F.add (.u01, .u01) (F.add (.u01, .u01) a (F.neg (.u01, .u01) b))
        (F.neg (.u01, .u01) (F.add (.u01, .u01) c (F.neg (.u01, .u01) d))) =
      F.add (.u01, .u01) (F.add (.u01, .u01) a (F.neg (.u01, .u01) c))
        (F.neg (.u01, .u01) (F.add (.u01, .u01) b (F.neg (.u01, .u01) d))) := by
    rw [qcoh_neg_add, qcoh_neg_add, qcoh_add_four]
  rw [hsame, qcoh_add_right_neg]

private lemma cechD1_add (F : QcohSheaf K)
    (e0 e0' : F.sec (.u01, .u0)) (e1 e1' : F.sec (.u01, .u1))
    (z0 z0' : F.sec (.u0, .u01)) (z1 z1' : F.sec (.u1, .u01)) :
    cechD1 F (F.add _ e0 e0') (F.add _ e1 e1') (F.add _ z0 z0') (F.add _ z1 z1') =
    F.add (.u01, .u01) (cechD1 F e0 e1 z0 z1) (cechD1 F e0' e1' z0' z1') := by
  dsimp only [cechD1]
  rw [F.res_add, F.res_add, F.res_add, F.res_add]
  rw [qcoh_neg_add F _ (F.res _ e0), qcoh_neg_add F _ (F.res _ z0)]
  rw [qcoh_add_four F _ (F.res _ e1), qcoh_add_four F _ (F.res _ z1)]
  rw [qcoh_neg_add, qcoh_add_four]

private lemma cechD1_neg (F : QcohSheaf K)
    (e0 : F.sec (.u01, .u0)) (e1 : F.sec (.u01, .u1))
    (z0 : F.sec (.u0, .u01)) (z1 : F.sec (.u1, .u01)) :
    cechD1 F (F.neg _ e0) (F.neg _ e1) (F.neg _ z0) (F.neg _ z1) =
    F.neg (.u01, .u01) (cechD1 F e0 e1 z0 z1) := by
  dsimp only [cechD1]
  rw [qcoh_res_neg, qcoh_res_neg, qcoh_res_neg, qcoh_res_neg,
    qcoh_neg_add, qcoh_neg_add, qcoh_neg_add, qcoh_neg_add, qcoh_neg_add]

private lemma hom_cechD1 {F G : QcohSheaf K} (φ : SheafHom F G)
    (e0 : F.sec (.u01, .u0)) (e1 : F.sec (.u01, .u1))
    (z0 : F.sec (.u0, .u01)) (z1 : F.sec (.u1, .u01)) :
    φ.app (.u01, .u01) (cechD1 F e0 e1 z0 z1) =
    cechD1 G (φ.app _ e0) (φ.app _ e1) (φ.app _ z0) (φ.app _ z1) := by
  dsimp only [cechD1]
  rw [φ.app_add, φ.app_add, qcoh_hom_neg, qcoh_hom_neg, φ.app_add, qcoh_hom_neg,
    φ.app_res, φ.app_res, φ.app_res, φ.app_res]

private lemma coeff_neg1_cechD1_zero
    (c_e0 : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u0))
    (c_e1 : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u1))
    (c_0e : (lineBundle (K := K) (-2) (-2)).sec (.u0, .u01))
    (c_1e : (lineBundle (K := K) (-2) (-2)).sec (.u1, .u01)) :
    (cechD1 (lineBundle (-2) (-2)) c_e0 c_e1 c_0e c_1e).1.coeff (-1) (-1) = 0 := by
  have h1 : c_e0.1.coeff (-1) (-1) = 0 := by
    apply Classical.byContradiction; intro hne; have ⟨_, hq⟩ := c_e0.2 (-1) (-1) hne; dsimp only [inOpen1] at hq; omega
  have h2 : c_e1.1.coeff (-1) (-1) = 0 := by
    apply Classical.byContradiction; intro hne; have ⟨_, hq⟩ := c_e1.2 (-1) (-1) hne; dsimp only [inOpen1] at hq; omega
  have h3 : c_0e.1.coeff (-1) (-1) = 0 := by
    apply Classical.byContradiction; intro hne; have ⟨hp, _⟩ := c_0e.2 (-1) (-1) hne; dsimp only [inOpen1] at hp; omega
  have h4 : c_1e.1.coeff (-1) (-1) = 0 := by
    apply Classical.byContradiction; intro hne; have ⟨hp, _⟩ := c_1e.2 (-1) (-1) hne; dsimp only [inOpen1] at hp; omega
  dsimp only [cechD1, lineBundle]
  rw [h1, h2, h3, h4, neg_zero, add_zero, neg_zero, add_zero]

/-- Relation stating that the cubical Cech boundary `d^2(1) in H^2(O(-2,-2)) = K` of `E` is `c`. -/
private def HasCechVal (E : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)) (c : K) : Prop :=
  ∃ (n00 : E.N.sec (.u0, .u0)) (n10 : E.N.sec (.u1, .u0))
    (n01 : E.N.sec (.u0, .u1)) (n11 : E.N.sec (.u1, .u1))
    (me0 : E.M.sec (.u01, .u0)) (me1 : E.M.sec (.u01, .u1))
    (m0e : E.M.sec (.u0, .u01)) (m1e : E.M.sec (.u1, .u01))
    (a : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u01)),
    E.gamma.app (.u0, .u0) n00 = oneO00 (.u0, .u0) ∧
    E.gamma.app (.u1, .u0) n10 = oneO00 (.u1, .u0) ∧
    E.gamma.app (.u0, .u1) n01 = oneO00 (.u0, .u1) ∧
    E.gamma.app (.u1, .u1) n11 = oneO00 (.u1, .u1) ∧
    E.beta.app (.u01, .u0) me0 =
      E.N.add (.u01, .u0) (E.N.res subOpen_10_e0 n10) (E.N.neg (.u01, .u0) (E.N.res subOpen_00_e0 n00)) ∧
    E.beta.app (.u01, .u1) me1 =
      E.N.add (.u01, .u1) (E.N.res subOpen_11_e1 n11) (E.N.neg (.u01, .u1) (E.N.res subOpen_01_e1 n01)) ∧
    E.beta.app (.u0, .u01) m0e =
      E.N.add (.u0, .u01) (E.N.res subOpen_01_0e n01) (E.N.neg (.u0, .u01) (E.N.res subOpen_00_0e n00)) ∧
    E.beta.app (.u1, .u01) m1e =
      E.N.add (.u1, .u01) (E.N.res subOpen_11_1e n11) (E.N.neg (.u1, .u01) (E.N.res subOpen_10_1e n10)) ∧
    E.alpha.app (.u01, .u01) a = cechD1 E.M me0 me1 m0e m1e ∧
    a.1.coeff (-1) (-1) = c

private lemma hasCechVal_exists (E : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)) :
    ∃ c : K, HasCechVal E c := by
  obtain ⟨n00, hn00⟩ := E.gamma_surj (.u0, .u0) (oneO00 (.u0, .u0))
  obtain ⟨n10, hn10⟩ := E.gamma_surj (.u1, .u0) (oneO00 (.u1, .u0))
  obtain ⟨n01, hn01⟩ := E.gamma_surj (.u0, .u1) (oneO00 (.u0, .u1))
  obtain ⟨n11, hn11⟩ := E.gamma_surj (.u1, .u1) (oneO00 (.u1, .u1))
  have hge0 : E.gamma.app (.u01, .u0)
      (E.N.add _ (E.N.res subOpen_10_e0 n10) (E.N.neg _ (E.N.res subOpen_00_e0 n00))) =
      (lineBundle 0 0).zero (.u01, .u0) := by
    rw [E.gamma.app_add, qcoh_hom_neg, E.gamma.app_res, E.gamma.app_res, hn10, hn00]
    exact qcoh_add_right_neg (lineBundle 0 0) (.u01, .u0) (oneO00 (.u01, .u0))
  have hge1 : E.gamma.app (.u01, .u1)
      (E.N.add _ (E.N.res subOpen_11_e1 n11) (E.N.neg _ (E.N.res subOpen_01_e1 n01))) =
      (lineBundle 0 0).zero (.u01, .u1) := by
    rw [E.gamma.app_add, qcoh_hom_neg, E.gamma.app_res, E.gamma.app_res, hn11, hn01]
    exact qcoh_add_right_neg (lineBundle 0 0) (.u01, .u1) (oneO00 (.u01, .u1))
  have hg0e : E.gamma.app (.u0, .u01)
      (E.N.add _ (E.N.res subOpen_01_0e n01) (E.N.neg _ (E.N.res subOpen_00_0e n00))) =
      (lineBundle 0 0).zero (.u0, .u01) := by
    rw [E.gamma.app_add, qcoh_hom_neg, E.gamma.app_res, E.gamma.app_res, hn01, hn00]
    exact qcoh_add_right_neg (lineBundle 0 0) (.u0, .u01) (oneO00 (.u0, .u01))
  have hg1e : E.gamma.app (.u1, .u01)
      (E.N.add _ (E.N.res subOpen_11_1e n11) (E.N.neg _ (E.N.res subOpen_10_1e n10))) =
      (lineBundle 0 0).zero (.u1, .u01) := by
    rw [E.gamma.app_add, qcoh_hom_neg, E.gamma.app_res, E.gamma.app_res, hn11, hn10]
    exact qcoh_add_right_neg (lineBundle 0 0) (.u1, .u01) (oneO00 (.u1, .u01))
  obtain ⟨me0, hme0⟩ := E.exact_N (.u01, .u0) _ hge0
  obtain ⟨me1, hme1⟩ := E.exact_N (.u01, .u1) _ hge1
  obtain ⟨m0e, hm0e⟩ := E.exact_N (.u0, .u01) _ hg0e
  obtain ⟨m1e, hm1e⟩ := E.exact_N (.u1, .u01) _ hg1e
  have hbd : E.beta.app (.u01, .u01) (cechD1 E.M me0 me1 m0e m1e) = E.N.zero (.u01, .u01) := by
    rw [hom_cechD1, hme0, hme1, hm0e, hm1e]
    exact cechD1_d0 E.N n00 n10 n01 n11
  obtain ⟨a, ha⟩ := E.exact_M (.u01, .u01) _ hbd
  exact ⟨a.1.coeff (-1) (-1), n00, n10, n01, n11, me0, me1, m0e, m1e, a,
    hn00, hn10, hn01, hn11, hme0, hme1, hm0e, hm1e, ha, rfl⟩

private lemma hasCechVal_unique {E : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)}
    {c1 c2 : K} (h1 : HasCechVal E c1) (h2 : HasCechVal E c2) : c1 = c2 := by
  rcases h1 with ⟨n00, n10, n01, n11, me0, me1, m0e, m1e, a1,
    hn00, hn10, hn01, hn11, hme0, hme1, hm0e, hm1e, ha1, hc1⟩
  rcases h2 with ⟨n00', n10', n01', n11', me0', me1', m0e', m1e', a2,
    hn00', hn10', hn01', hn11', hme0', hme1', hm0e', hm1e', ha2, hc2⟩
  obtain ⟨w00, hw00⟩ := E.exact_N (.u0, .u0) (E.N.add _ n00' (E.N.neg _ n00)) (by
    rw [E.gamma.app_add, qcoh_hom_neg, hn00', hn00, qcoh_add_right_neg])
  obtain ⟨w10, hw10⟩ := E.exact_N (.u1, .u0) (E.N.add _ n10' (E.N.neg _ n10)) (by
    rw [E.gamma.app_add, qcoh_hom_neg, hn10', hn10, qcoh_add_right_neg])
  obtain ⟨w01, hw01⟩ := E.exact_N (.u0, .u1) (E.N.add _ n01' (E.N.neg _ n01)) (by
    rw [E.gamma.app_add, qcoh_hom_neg, hn01', hn01, qcoh_add_right_neg])
  obtain ⟨w11, hw11⟩ := E.exact_N (.u1, .u1) (E.N.add _ n11' (E.N.neg _ n11)) (by
    rw [E.gamma.app_add, qcoh_hom_neg, hn11', hn11, qcoh_add_right_neg])
  let dw_e0 := E.M.add (.u01, .u0) (E.M.res subOpen_10_e0 w10) (E.M.neg _ (E.M.res subOpen_00_e0 w00))
  let dw_e1 := E.M.add (.u01, .u1) (E.M.res subOpen_11_e1 w11) (E.M.neg _ (E.M.res subOpen_01_e1 w01))
  let dw_0e := E.M.add (.u0, .u01) (E.M.res subOpen_01_0e w01) (E.M.neg _ (E.M.res subOpen_00_0e w00))
  let dw_1e := E.M.add (.u1, .u01) (E.M.res subOpen_11_1e w11) (E.M.neg _ (E.M.res subOpen_10_1e w10))
  have hdiff_cancel : ∀ {U : OpenX} (x' x y' y : E.N.sec U),
      E.N.add U (E.N.add U (E.N.add U x' (E.N.neg U y')) (E.N.neg U (E.N.add U x (E.N.neg U y))))
        (E.N.neg U (E.N.add U (E.N.add U x' (E.N.neg U x)) (E.N.neg U (E.N.add U y' (E.N.neg U y))))) =
      E.N.zero U := by
    intro U x' x y' y
    have hsame : E.N.add U (E.N.add U x' (E.N.neg U y')) (E.N.neg U (E.N.add U x (E.N.neg U y))) =
        E.N.add U (E.N.add U x' (E.N.neg U x)) (E.N.neg U (E.N.add U y' (E.N.neg U y))) := by
      rw [qcoh_neg_add, qcoh_neg_add, qcoh_add_four]
    rw [hsame, qcoh_add_right_neg]
  obtain ⟨ce0, hce0⟩ := E.exact_M (.u01, .u0)
      (E.M.add _ (E.M.add _ me0' (E.M.neg _ me0)) (E.M.neg _ dw_e0)) (by
    dsimp only [dw_e0]
    rw [E.beta.app_add, E.beta.app_add, qcoh_hom_neg, qcoh_hom_neg, E.beta.app_add, qcoh_hom_neg,
      E.beta.app_res, E.beta.app_res, hme0', hme0, hw10, hw00, E.N.res_add, E.N.res_add,
      qcoh_res_neg, qcoh_res_neg]
    exact hdiff_cancel _ _ _ _)
  obtain ⟨ce1, hce1⟩ := E.exact_M (.u01, .u1)
      (E.M.add _ (E.M.add _ me1' (E.M.neg _ me1)) (E.M.neg _ dw_e1)) (by
    dsimp only [dw_e1]
    rw [E.beta.app_add, E.beta.app_add, qcoh_hom_neg, qcoh_hom_neg, E.beta.app_add, qcoh_hom_neg,
      E.beta.app_res, E.beta.app_res, hme1', hme1, hw11, hw01, E.N.res_add, E.N.res_add,
      qcoh_res_neg, qcoh_res_neg]
    exact hdiff_cancel _ _ _ _)
  obtain ⟨c0e, hc0e⟩ := E.exact_M (.u0, .u01)
      (E.M.add _ (E.M.add _ m0e' (E.M.neg _ m0e)) (E.M.neg _ dw_0e)) (by
    dsimp only [dw_0e]
    rw [E.beta.app_add, E.beta.app_add, qcoh_hom_neg, qcoh_hom_neg, E.beta.app_add, qcoh_hom_neg,
      E.beta.app_res, E.beta.app_res, hm0e', hm0e, hw01, hw00, E.N.res_add, E.N.res_add,
      qcoh_res_neg, qcoh_res_neg]
    exact hdiff_cancel _ _ _ _)
  obtain ⟨c1e, hc1e⟩ := E.exact_M (.u1, .u01)
      (E.M.add _ (E.M.add _ m1e' (E.M.neg _ m1e)) (E.M.neg _ dw_1e)) (by
    dsimp only [dw_1e]
    rw [E.beta.app_add, E.beta.app_add, qcoh_hom_neg, qcoh_hom_neg, E.beta.app_add, qcoh_hom_neg,
      E.beta.app_res, E.beta.app_res, hm1e', hm1e, hw11, hw10, E.N.res_add, E.N.res_add,
      qcoh_res_neg, qcoh_res_neg]
    exact hdiff_cancel _ _ _ _)
  have halpha_eq : E.alpha.app (.u01, .u01) ((lineBundle (-2) (-2)).add _ a2 ((lineBundle (-2) (-2)).neg _ a1)) =
      E.alpha.app (.u01, .u01) (cechD1 (lineBundle (-2) (-2)) ce0 ce1 c0e c1e) := by
    rw [E.alpha.app_add, qcoh_hom_neg, ha2, ha1, hom_cechD1, hce0, hce1, hc0e, hc1e,
      cechD1_add, cechD1_add, cechD1_neg, cechD1_neg,
      cechD1_d0 E.M w00 w10 w01 w11, qcoh_neg_zero, qcoh_add_zero]
  have ha_diff : (lineBundle (-2) (-2)).add (.u01, .u01) a2 ((lineBundle (-2) (-2)).neg (.u01, .u01) a1) =
      cechD1 (lineBundle (-2) (-2)) ce0 ce1 c0e c1e :=
    E.alpha_inj (.u01, .u01) _ _ halpha_eq
  have hcoeff := congrArg (fun z => z.1.coeff (-1) (-1)) ha_diff
  rw [coeff_neg1_cechD1_zero] at hcoeff
  dsimp only [lineBundle] at hcoeff
  rw [← hc1, ← hc2]
  symm
  calc a2.1.coeff (-1) (-1)
      = a2.1.coeff (-1) (-1) + 0 := (add_zero _).symm
    _ = a2.1.coeff (-1) (-1) + (-a1.1.coeff (-1) (-1) + a1.1.coeff (-1) (-1)) := by rw [neg_add_cancel]
    _ = (a2.1.coeff (-1) (-1) + -a1.1.coeff (-1) (-1)) + a1.1.coeff (-1) (-1) := (add_assoc _ _ _).symm
    _ = 0 + a1.1.coeff (-1) (-1) := by rw [hcoeff]
    _ = a1.1.coeff (-1) (-1) := zero_add _

private lemma hasCechVal_of_hom {E E' : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)}
    (φ : TwoExtHom E E') {c : K} (h : HasCechVal E c) : HasCechVal E' c := by
  rcases h with ⟨n00, n10, n01, n11, me0, me1, m0e, m1e, a,
    hn00, hn10, hn01, hn11, hme0, hme1, hm0e, hm1e, ha, hc⟩
  refine ⟨φ.phiN.app _ n00, φ.phiN.app _ n10, φ.phiN.app _ n01, φ.phiN.app _ n11,
    φ.phiM.app _ me0, φ.phiM.app _ me1, φ.phiM.app _ m0e, φ.phiM.app _ m1e, a,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc⟩
  · rw [φ.sq3, hn00]
  · rw [φ.sq3, hn10]
  · rw [φ.sq3, hn01]
  · rw [φ.sq3, hn11]
  · rw [← φ.sq2, hme0, φ.phiN.app_add, qcoh_hom_neg, φ.phiN.app_res, φ.phiN.app_res]
  · rw [← φ.sq2, hme1, φ.phiN.app_add, qcoh_hom_neg, φ.phiN.app_res, φ.phiN.app_res]
  · rw [← φ.sq2, hm0e, φ.phiN.app_add, qcoh_hom_neg, φ.phiN.app_res, φ.phiN.app_res]
  · rw [← φ.sq2, hm1e, φ.phiN.app_add, qcoh_hom_neg, φ.phiN.app_res, φ.phiN.app_res]
  · rw [← φ.sq1, ha, hom_cechD1]

private lemma hasCechVal_of_yoneda {E E' : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0)}
    (heq : YonedaEquiv E E') : ∀ {c1 c2 : K}, HasCechVal E c1 → HasCechVal E' c2 → c1 = c2 := by
  induction heq with
  | refl _ => intro c1 c2 h1 h2; exact hasCechVal_unique h1 h2
  | step φ => intro c1 c2 h1 h2; exact hasCechVal_unique (hasCechVal_of_hom φ h1) h2
  | symm _ ih => intro c1 c2 h1 h2; exact (ih h2 h1).symm
  | trans _ _ ih1 ih2 =>
    intro c1 c2 h1 h2
    obtain ⟨cm, hm⟩ := hasCechVal_exists (K := K) _
    exact (ih1 h1 hm).trans (ih2 hm h2)

private def monoSec (a b m n : Int) (U : OpenX)
    (hm : inOpen1 a U.1 m) (hn : inOpen1 b U.2 n) : (lineBundle (K := K) a b).sec U :=
  ⟨monomialLP m n, fun p q hne => by
    dsimp only [monomialLP] at hne
    by_cases h : p = m ∧ q = n
    · rcases h with ⟨rfl, rfl⟩; exact ⟨hm, hn⟩
    · simp [h] at hne⟩

private lemma hasCechVal_E1 : HasCechVal (ext1 (K := K)) (1 : K) := by
  let n00 : (ext1 (K := K)).N.sec (.u0, .u0) := (monoSec (-1) 0 0 0 (.u0, .u0) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega), (lineBundle (-1) 0).zero _)
  let n10 : (ext1 (K := K)).N.sec (.u1, .u0) := ((lineBundle (-1) 0).zero _, monoSec (-1) 0 (-1) 0 (.u1, .u0) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega))
  let n01 : (ext1 (K := K)).N.sec (.u0, .u1) := (monoSec (-1) 0 0 0 (.u0, .u1) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega), (lineBundle (-1) 0).zero _)
  let n11 : (ext1 (K := K)).N.sec (.u1, .u1) := ((lineBundle (-1) 0).zero _, monoSec (-1) 0 (-1) 0 (.u1, .u1) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega))
  let me0 : (ext1 (K := K)).M.sec (.u01, .u0) := (monoSec (-2) (-1) (-1) 0 (.u01, .u0) trivial (by dsimp only [inOpen1]; omega), (lineBundle (-2) (-1)).zero _)
  let me1 : (ext1 (K := K)).M.sec (.u01, .u1) := ((lineBundle (-2) (-1)).zero _, monoSec (-2) (-1) (-1) (-1) (.u01, .u1) trivial (by dsimp only [inOpen1]; omega))
  let m0e : (ext1 (K := K)).M.sec (.u0, .u01) := ext1.M.zero (.u0, .u01)
  let m1e : (ext1 (K := K)).M.sec (.u1, .u01) := ext1.M.zero (.u1, .u01)
  let a : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u01) := monomialFace (-2) (-2) (-1) (-1)
  refine ⟨n00, n10, n01, n11, me0, me1, m0e, m1e, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lb_ext fun p q => by dsimp only [ext1, kxOut, n00, monoSec, lineBundle, oneO00, monomialLP]; rw [add_zero]
  · exact lb_ext fun p q => by
      dsimp only [ext1, kxOut, n10, monoSec, lineBundle, oneO00, monomialLP]
      rw [zero_add]
      have hiff : (p - 1 = -1 ∧ q = 0) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · exact lb_ext fun p q => by dsimp only [ext1, kxOut, n01, monoSec, lineBundle, oneO00, monomialLP]; rw [add_zero]
  · exact lb_ext fun p q => by
      dsimp only [ext1, kxOut, n11, monoSec, lineBundle, oneO00, monomialLP]
      rw [zero_add]
      have hiff : (p - 1 = -1 ∧ q = 0) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, me0, n10, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, zero_add]
      have hiff : (p - 1 = -1 ∧ q = 0) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, me0, n10, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, me1, n11, n01, monoSec, lineBundle, monomialLP]
      rw [zero_add, zero_add]
      have hiff : (p - 1 = -1 ∧ q - 1 = -1) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, me1, n11, n01, monoSec, lineBundle, monomialLP]
      rw [zero_add, neg_zero, add_zero]
      have hiff : (p = -1 ∧ q - 1 = -1) ↔ (p = -1 ∧ q = 0) := by omega
      by_cases h : p = -1 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, m0e, n01, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, field_add_neg_cancel]
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, m0e, n01, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, m1e, n11, n10, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
    · dsimp only [ext1, compHom, kxIn, kyOut, directSum, m1e, n11, n10, monoSec, lineBundle, monomialLP]
      rw [add_zero, field_add_neg_cancel]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext1, kyIn, cechD1, directSum, me1, me0, m1e, m0e, a, monoSec, monomialFace, lineBundle, monomialLP]
      rw [zero_add, neg_zero, add_zero, neg_zero, add_zero]
      have hiff : (p = -1 ∧ q - 1 = -1) ↔ (p = -1 ∧ q = 0) := by omega
      by_cases h : p = -1 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · dsimp only [ext1, kyIn, cechD1, directSum, me1, me0, m1e, m0e, a, monoSec, monomialFace, lineBundle, monomialLP]
      rw [neg_zero, add_zero, add_zero, neg_zero, add_zero]
  · dsimp only [a, monomialFace, monomialLP]; simp

private lemma hasCechVal_E2 : HasCechVal (ext2 (K := K)) (-1 : K) := by
  let n00 : (ext2 (K := K)).N.sec (.u0, .u0) := (monoSec 0 (-1) 0 0 (.u0, .u0) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega), (lineBundle 0 (-1)).zero _)
  let n10 : (ext2 (K := K)).N.sec (.u1, .u0) := (monoSec 0 (-1) 0 0 (.u1, .u0) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega), (lineBundle 0 (-1)).zero _)
  let n01 : (ext2 (K := K)).N.sec (.u0, .u1) := ((lineBundle 0 (-1)).zero _, monoSec 0 (-1) 0 (-1) (.u0, .u1) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega))
  let n11 : (ext2 (K := K)).N.sec (.u1, .u1) := ((lineBundle 0 (-1)).zero _, monoSec 0 (-1) 0 (-1) (.u1, .u1) (by dsimp only [inOpen1]; omega) (by dsimp only [inOpen1]; omega))
  let me0 : (ext2 (K := K)).M.sec (.u01, .u0) := ext2.M.zero (.u01, .u0)
  let me1 : (ext2 (K := K)).M.sec (.u01, .u1) := ext2.M.zero (.u01, .u1)
  let m0e : (ext2 (K := K)).M.sec (.u0, .u01) := (monoSec (-1) (-2) 0 (-1) (.u0, .u01) (by dsimp only [inOpen1]; omega) trivial, (lineBundle (-1) (-2)).zero _)
  let m1e : (ext2 (K := K)).M.sec (.u1, .u01) := ((lineBundle (-1) (-2)).zero _, monoSec (-1) (-2) (-1) (-1) (.u1, .u01) (by dsimp only [inOpen1]; omega) trivial)
  let a : (lineBundle (K := K) (-2) (-2)).sec (.u01, .u01) :=
    (lineBundle (-2) (-2)).neg (.u01, .u01) (monomialFace (-2) (-2) (-1) (-1))
  refine ⟨n00, n10, n01, n11, me0, me1, m0e, m1e, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lb_ext fun p q => by dsimp only [ext2, kyOut, n00, monoSec, lineBundle, oneO00, monomialLP]; rw [add_zero]
  · exact lb_ext fun p q => by dsimp only [ext2, kyOut, n10, monoSec, lineBundle, oneO00, monomialLP]; rw [add_zero]
  · exact lb_ext fun p q => by
      dsimp only [ext2, kyOut, n01, monoSec, lineBundle, oneO00, monomialLP]
      rw [zero_add]
      have hiff : (p = 0 ∧ q - 1 = -1) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · exact lb_ext fun p q => by
      dsimp only [ext2, kyOut, n11, monoSec, lineBundle, oneO00, monomialLP]
      rw [zero_add]
      have hiff : (p = 0 ∧ q - 1 = -1) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, me0, n10, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, field_add_neg_cancel]
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, me0, n10, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, me1, n11, n01, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, me1, n11, n01, monoSec, lineBundle, monomialLP]
      rw [add_zero, field_add_neg_cancel]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, m0e, n01, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, zero_add]
      have hiff : (p = 0 ∧ q - 1 = -1) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, m0e, n01, n00, monoSec, lineBundle, monomialLP]
      rw [add_zero, neg_zero, add_zero]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, m1e, n11, n10, monoSec, lineBundle, monomialLP]
      rw [zero_add, zero_add]
      have hiff : (p - 1 = -1 ∧ q - 1 = -1) ↔ (p = 0 ∧ q = 0) := by omega
      by_cases h : p = 0 ∧ q = 0
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    · dsimp only [ext2, compHom, kyIn, kxOut, directSum, m1e, n11, n10, monoSec, lineBundle, monomialLP]
      rw [zero_add, neg_zero, add_zero]
      have hiff : (p - 1 = -1 ∧ q = -1) ↔ (p = 0 ∧ q = -1) := by omega
      by_cases h : p = 0 ∧ q = -1
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · refine Prod.ext (lb_ext fun p q => ?_) (lb_ext fun p q => ?_)
    · dsimp only [ext2, kxIn, cechD1, directSum, me1, me0, m1e, m0e, a, monoSec, monomialFace, lineBundle, monomialLP]
      rw [neg_zero, add_zero, zero_add, zero_add, field_neg_neg]
      have hiff : (p - 1 = -1 ∧ q = -1) ↔ (p = 0 ∧ q = -1) := by omega
      by_cases h : p = 0 ∧ q = -1
      · rw [if_pos (hiff.mpr h), if_pos h, field_neg_neg]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, neg_zero, neg_zero]
    · dsimp only [ext2, kxIn, cechD1, directSum, me1, me0, m1e, m0e, a, monoSec, monomialFace, lineBundle, monomialLP]
      rw [neg_zero, add_zero, add_zero, zero_add]
  · dsimp only [a, monomialFace, lineBundle, monomialLP]; simp

private lemma hasCechVal_beta_zero
    (E0 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0))
    (hβ : ∀ U m, E0.beta.app U m = E0.N.zero U) :
    HasCechVal E0 (0 : K) := by
  obtain ⟨n00, hn00⟩ := E0.gamma_surj (.u0, .u0) (oneO00 (.u0, .u0))
  obtain ⟨n10, hn10⟩ := E0.gamma_surj (.u1, .u0) (oneO00 (.u1, .u0))
  obtain ⟨n01, hn01⟩ := E0.gamma_surj (.u0, .u1) (oneO00 (.u0, .u1))
  obtain ⟨n11, hn11⟩ := E0.gamma_surj (.u1, .u1) (oneO00 (.u1, .u1))
  have hzero_edge : ∀ {U : OpenX} (x : E0.N.sec U),
      E0.gamma.app U x = (lineBundle 0 0).zero U → E0.beta.app U (E0.M.zero U) = x := by
    intro U x hx
    obtain ⟨m, hm⟩ := E0.exact_N U x hx
    rw [hβ U (E0.M.zero U), ← hβ U m, hm]
  refine ⟨n00, n10, n01, n11,
    E0.M.zero (.u01, .u0), E0.M.zero (.u01, .u1), E0.M.zero (.u0, .u01), E0.M.zero (.u1, .u01),
    (lineBundle (-2) (-2)).zero (.u01, .u01),
    hn00, hn10, hn01, hn11, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact hzero_edge _ (by
      rw [E0.gamma.app_add, qcoh_hom_neg, E0.gamma.app_res, E0.gamma.app_res, hn10, hn00]
      exact qcoh_add_right_neg (lineBundle 0 0) (.u01, .u0) (oneO00 (.u01, .u0)))
  · exact hzero_edge _ (by
      rw [E0.gamma.app_add, qcoh_hom_neg, E0.gamma.app_res, E0.gamma.app_res, hn11, hn01]
      exact qcoh_add_right_neg (lineBundle 0 0) (.u01, .u1) (oneO00 (.u01, .u1)))
  · exact hzero_edge _ (by
      rw [E0.gamma.app_add, qcoh_hom_neg, E0.gamma.app_res, E0.gamma.app_res, hn01, hn00]
      exact qcoh_add_right_neg (lineBundle 0 0) (.u0, .u01) (oneO00 (.u0, .u01)))
  · exact hzero_edge _ (by
      rw [E0.gamma.app_add, qcoh_hom_neg, E0.gamma.app_res, E0.gamma.app_res, hn11, hn10]
      exact qcoh_add_right_neg (lineBundle 0 0) (.u1, .u01) (oneO00 (.u1, .u01)))
  · dsimp only [cechD1]
    rw [qcoh_hom_zero, qcoh_res_zero, qcoh_res_zero, qcoh_res_zero, qcoh_res_zero,
      qcoh_neg_zero, E0.M.zero_add, qcoh_neg_zero, E0.M.zero_add]

private lemma two_eq_zero_of_yoneda_E1_E2 (h : YonedaEquiv (ext1 (K := K)) ext2) :
    (2 : K) = 0 := by
  have heq : (1 : K) = -1 := hasCechVal_of_yoneda h hasCechVal_E1 hasCechVal_E2
  calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by rw [← heq]
    _ = 0 := field_add_neg_cancel 1

private lemma not_yoneda_E1_E0 (E0 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0))
    (hβ : ∀ U m, E0.beta.app U m = E0.N.zero U) : ¬ YonedaEquiv ext1 E0 := fun h =>
  field_one_ne_zero (hasCechVal_of_yoneda h hasCechVal_E1 (hasCechVal_beta_zero E0 hβ))

private lemma not_yoneda_E2_E0 (E0 : TwoExt (lineBundle (K := K) (-2) (-2)) (lineBundle 0 0))
    (hβ : ∀ U m, E0.beta.app U m = E0.N.zero U) : ¬ YonedaEquiv ext2 E0 := fun h => by
  have hneg : (-1 : K) = 0 := hasCechVal_of_yoneda h hasCechVal_E2 (hasCechVal_beta_zero E0 hβ)
  exact field_one_ne_zero (by rw [← field_neg_neg (1 : K), hneg, neg_zero])

end Helpers

end OMA.P_mo_275856

/-! ## Section 6: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_275856.main := fun K _ =>
  ⟨OMA.P_mo_275856.ext1, OMA.P_mo_275856.ext2, OMA.P_mo_275856.ext1Neg, OMA.P_mo_275856.extMid,
    rfl, rfl,
    fun hM hN => by
      cases hM; cases hN
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    rfl, rfl,
    fun hM hN => by
      cases hM; cases hN
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun φ => OMA.P_mo_275856.hom_lineBundle_zero_of_lt (Or.inr (by omega : (-2 : Int) < -1)) φ,
    fun φ => OMA.P_mo_275856.hom_lineBundle_zero_of_lt (Or.inl (by omega : (-2 : Int) < -1)) φ,
    ⟨OMA.P_mo_275856.no_direct_E1_to_E2, OMA.P_mo_275856.no_direct_E2_to_E1⟩,
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    rfl, rfl,
    ⟨OMA.P_mo_275856.phiMidToE1Neg⟩,
    ⟨OMA.P_mo_275856.phiMidToE2⟩,
    OMA.S_mo_275856.YonedaEquiv.trans
      (OMA.S_mo_275856.YonedaEquiv.symm (OMA.S_mo_275856.YonedaEquiv.step OMA.P_mo_275856.phiMidToE2))
      (OMA.S_mo_275856.YonedaEquiv.step OMA.P_mo_275856.phiMidToE1Neg),
    ⟨OMA.P_mo_275856.two_eq_zero_of_yoneda_E1_E2, OMA.P_mo_275856.yoneda_ext1_ext2_of_two_eq_zero⟩,
    fun E0 hβ => ⟨OMA.P_mo_275856.not_yoneda_E1_E0 E0 hβ, OMA.P_mo_275856.not_yoneda_E2_E0 E0 hβ⟩⟩
