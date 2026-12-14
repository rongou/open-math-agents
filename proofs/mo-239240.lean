import OMAStatements.S_mo_239240

/-!
# Proof of `mo-239240`: Explicit Homotopy Limits, Inductive Reedy Replacement, and Verification

Constructive proof (zero `Classical.choice`, zero extra imports) of all three parts:
1. Explicit homotopy pullback `hoPullback f g` and mapping-path factorization
   `A → hoPullback f id_C ↠ C` with explicit contracting homotopy and cohomology isomorphism.
2. Two-stage inductive Reedy fibrant replacement for `D₁, D₂ ⇉ (A → C ← B)` via the
   intermediate strict pullback `P = strictPullback f' g'`.
3. Direct diagram-chase proof that `strictPullback f g → hoPullback f g` is a
   quasi-isomorphism whenever `f : A → C` is degreewise surjective.
-/

namespace OMA.P_mo_239240

open OMA.S_mo_239240

universe u

/-! ### Abelian group and cochain map helper lemmas -/

private lemma add_zero (A : CochainComplex.{u}) (n : Nat) (x : A.X n) :
    A.add n x (A.zero n) = x := by
  rw [A.add_comm, A.zero_add]

private lemma add_neg_cancel (A : CochainComplex.{u}) (n : Nat) (x : A.X n) :
    A.add n x (A.neg n x) = A.zero n := by
  rw [A.add_comm, A.neg_add_cancel]

private lemma add_left_comm (A : CochainComplex.{u}) (n : Nat) (a b c : A.X n) :
    A.add n a (A.add n b c) = A.add n b (A.add n a c) := by
  rw [← A.add_assoc, A.add_comm n a b, A.add_assoc]

private lemma add_add_add_comm (A : CochainComplex.{u}) (n : Nat) (a b c d : A.X n) :
    A.add n (A.add n a b) (A.add n c d) = A.add n (A.add n a c) (A.add n b d) := by
  rw [A.add_assoc, ← A.add_assoc n b c d, A.add_comm n b c, A.add_assoc n c b d, ← A.add_assoc]

private lemma neg_unique (A : CochainComplex.{u}) (n : Nat) {a b : A.X n}
    (h : A.add n a b = A.zero n) : a = A.neg n b := by
  have h1 := congrArg (fun z => A.add n z (A.neg n b)) h
  rw [A.add_assoc, add_neg_cancel, add_zero, A.zero_add] at h1
  exact h1

private lemma neg_zero (A : CochainComplex.{u}) (n : Nat) :
    A.neg n (A.zero n) = A.zero n :=
  (neg_unique A n (A.zero_add n (A.zero n))).symm

private lemma neg_neg (A : CochainComplex.{u}) (n : Nat) (x : A.X n) :
    A.neg n (A.neg n x) = x :=
  (neg_unique A n (add_neg_cancel A n x)).symm

private lemma neg_add (A : CochainComplex.{u}) (n : Nat) (a b : A.X n) :
    A.neg n (A.add n a b) = A.add n (A.neg n a) (A.neg n b) := by
  symm
  apply neg_unique
  rw [add_add_add_comm, A.neg_add_cancel, A.neg_add_cancel, A.zero_add]

private lemma sub_eq_zero_iff (A : CochainComplex.{u}) (n : Nat) (a b : A.X n) :
    A.add n a (A.neg n b) = A.zero n ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => A.add n z b) h
    rw [A.add_assoc, A.neg_add_cancel, add_zero, A.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact add_neg_cancel A n a

private lemma d_zero (A : CochainComplex.{u}) (n : Nat) :
    A.d n (A.zero n) = A.zero (n + 1) := by
  have h := A.d_add n (A.zero n) (A.zero n)
  rw [A.zero_add] at h
  have h1 := congrArg (A.add (n + 1) (A.neg (n + 1) (A.d n (A.zero n)))) h
  rw [A.neg_add_cancel, ← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
  exact h1.symm

private lemma d_neg (A : CochainComplex.{u}) (n : Nat) (x : A.X n) :
    A.d n (A.neg n x) = A.neg (n + 1) (A.d n x) := by
  apply neg_unique
  rw [← A.d_add, A.neg_add_cancel, d_zero]

private lemma map_zero {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) :
    f.toFun n (A.zero n) = B.zero n := by
  have h := f.map_add n (A.zero n) (A.zero n)
  rw [A.zero_add] at h
  have h1 := congrArg (B.add n (B.neg n (f.toFun n (A.zero n)))) h
  rw [B.neg_add_cancel, ← B.add_assoc, B.neg_add_cancel, B.zero_add] at h1
  exact h1.symm

private lemma map_neg {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) (x : A.X n) :
    f.toFun n (A.neg n x) = B.neg n (f.toFun n x) := by
  apply neg_unique
  rw [← f.map_add, A.neg_add_cancel, map_zero]

/-! ### Explicit homotopy pullback `hoPullback f g` -/

private def hoPullbackX {A B C : CochainComplex.{u}} : Nat → Type u
  | 0 => A.X 0 × B.X 0
  | n + 1 => A.X (n + 1) × B.X (n + 1) × C.X n

private def hoPullbackZero {A B C : CochainComplex.{u}} : (n : Nat) → hoPullbackX (A := A) (B := B) (C := C) n
  | 0 => (A.zero 0, B.zero 0)
  | n + 1 => (A.zero (n + 1), B.zero (n + 1), C.zero n)

private def hoPullbackAdd {A B C : CochainComplex.{u}} :
    (n : Nat) → hoPullbackX (A := A) (B := B) (C := C) n →
      hoPullbackX (A := A) (B := B) (C := C) n → hoPullbackX (A := A) (B := B) (C := C) n
  | 0, p, q => (A.add 0 p.1 q.1, B.add 0 p.2 q.2)
  | n + 1, p, q => (A.add (n + 1) p.1 q.1, B.add (n + 1) p.2.1 q.2.1, C.add n p.2.2 q.2.2)

private def hoPullbackNeg {A B C : CochainComplex.{u}} :
    (n : Nat) → hoPullbackX (A := A) (B := B) (C := C) n → hoPullbackX (A := A) (B := B) (C := C) n
  | 0, p => (A.neg 0 p.1, B.neg 0 p.2)
  | n + 1, p => (A.neg (n + 1) p.1, B.neg (n + 1) p.2.1, C.neg n p.2.2)

private def hoPullbackD {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) :
    (n : Nat) → hoPullbackX (A := A) (B := B) (C := C) n →
      hoPullbackX (A := A) (B := B) (C := C) (n + 1)
  | 0, p => (A.d 0 p.1, B.d 0 p.2, C.add 0 (g.toFun 0 p.2) (C.neg 0 (f.toFun 0 p.1)))
  | n + 1, p =>
      (A.d (n + 1) p.1, B.d (n + 1) p.2.1,
        C.add (n + 1) (C.add (n + 1) (g.toFun (n + 1) p.2.1) (C.neg (n + 1) (f.toFun (n + 1) p.1)))
          (C.neg (n + 1) (C.d n p.2.2)))

private def hoPullback {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainComplex.{u} where
  X := hoPullbackX (A := A) (B := B) (C := C)
  zero := hoPullbackZero
  add := hoPullbackAdd
  neg := hoPullbackNeg
  add_assoc n a b c := by
    cases n with
    | zero => exact Prod.ext (A.add_assoc 0 _ _ _) (B.add_assoc 0 _ _ _)
    | succ n => exact Prod.ext (A.add_assoc _ _ _ _) (Prod.ext (B.add_assoc _ _ _ _) (C.add_assoc _ _ _ _))
  zero_add n a := by
    cases n with
    | zero => exact Prod.ext (A.zero_add 0 _) (B.zero_add 0 _)
    | succ n => exact Prod.ext (A.zero_add _ _) (Prod.ext (B.zero_add _ _) (C.zero_add _ _))
  add_comm n a b := by
    cases n with
    | zero => exact Prod.ext (A.add_comm 0 _ _) (B.add_comm 0 _ _)
    | succ n => exact Prod.ext (A.add_comm _ _ _) (Prod.ext (B.add_comm _ _ _) (C.add_comm _ _ _))
  neg_add_cancel n a := by
    cases n with
    | zero => exact Prod.ext (A.neg_add_cancel 0 _) (B.neg_add_cancel 0 _)
    | succ n => exact Prod.ext (A.neg_add_cancel _ _) (Prod.ext (B.neg_add_cancel _ _) (C.neg_add_cancel _ _))
  d := hoPullbackD f g
  d_add n p q := by
    cases n with
    | zero =>
      refine Prod.ext (A.d_add 0 _ _) (Prod.ext (B.d_add 0 _ _) ?_)
      change C.add 0 (g.toFun 0 (B.add 0 p.2 q.2)) (C.neg 0 (f.toFun 0 (A.add 0 p.1 q.1))) =
        C.add 0 (C.add 0 (g.toFun 0 p.2) (C.neg 0 (f.toFun 0 p.1)))
          (C.add 0 (g.toFun 0 q.2) (C.neg 0 (f.toFun 0 q.1)))
      rw [g.map_add, f.map_add, neg_add, add_add_add_comm]
    | succ n =>
      refine Prod.ext (A.d_add _ _ _) (Prod.ext (B.d_add _ _ _) ?_)
      change C.add (n + 1)
          (C.add (n + 1) (g.toFun (n + 1) (B.add (n + 1) p.2.1 q.2.1))
            (C.neg (n + 1) (f.toFun (n + 1) (A.add (n + 1) p.1 q.1))))
          (C.neg (n + 1) (C.d n (C.add n p.2.2 q.2.2))) =
        C.add (n + 1)
          (C.add (n + 1)
            (C.add (n + 1) (g.toFun (n + 1) p.2.1) (C.neg (n + 1) (f.toFun (n + 1) p.1)))
            (C.neg (n + 1) (C.d n p.2.2)))
          (C.add (n + 1)
            (C.add (n + 1) (g.toFun (n + 1) q.2.1) (C.neg (n + 1) (f.toFun (n + 1) q.1)))
            (C.neg (n + 1) (C.d n q.2.2)))
      rw [g.map_add, f.map_add, C.d_add, neg_add, neg_add,
        add_add_add_comm C (n + 1) (g.toFun (n + 1) p.2.1), add_add_add_comm]
  d_sq n p := by
    cases n with
    | zero =>
      refine Prod.ext (A.d_sq 0 _) (Prod.ext (B.d_sq 0 _) ?_)
      change C.add 1
          (C.add 1 (g.toFun 1 (B.d 0 p.2)) (C.neg 1 (f.toFun 1 (A.d 0 p.1))))
          (C.neg 1 (C.d 0 (C.add 0 (g.toFun 0 p.2) (C.neg 0 (f.toFun 0 p.1))))) = C.zero 1
      rw [← g.comm_d, ← f.comm_d, C.d_add, d_neg, add_neg_cancel]
    | succ n =>
      refine Prod.ext (A.d_sq _ _) (Prod.ext (B.d_sq _ _) ?_)
      change C.add (n + 2)
          (C.add (n + 2) (g.toFun (n + 2) (B.d (n + 1) p.2.1))
            (C.neg (n + 2) (f.toFun (n + 2) (A.d (n + 1) p.1))))
          (C.neg (n + 2) (C.d (n + 1)
            (C.add (n + 1)
              (C.add (n + 1) (g.toFun (n + 1) p.2.1) (C.neg (n + 1) (f.toFun (n + 1) p.1)))
              (C.neg (n + 1) (C.d n p.2.2))))) = C.zero (n + 2)
      rw [← g.comm_d, ← f.comm_d, C.d_add, C.d_add, d_neg, d_neg, C.d_sq, neg_zero, add_zero,
        add_neg_cancel]

private def hoPullbackFst {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainMap (hoPullback f g) A where
  toFun n := match n with
    | 0 => fun p => p.1
    | _ + 1 => fun p => p.1
  map_add n p q := by cases n <;> rfl
  comm_d n p := by cases n <;> rfl

private def hoPullbackSnd {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) : CochainMap (hoPullback f g) B where
  toFun n := match n with
    | 0 => fun p => p.2
    | _ + 1 => fun p => p.2.1
  map_add n p q := by cases n <;> rfl
  comm_d n p := by cases n <;> rfl

/-! ### Chain homotopy equivalences induce quasi-isomorphisms -/

private lemma isQuasiIso_of_chainHomotopyEquiv {A B : CochainComplex.{u}}
    {f : CochainMap A B} (hf : IsChainHomotopyEquiv f) : IsQuasiIso f := by
  rcases hf with ⟨g, ⟨H₁, hH₁0, hH₁s⟩, ⟨H₂, hH₂0, hH₂s⟩⟩
  intro n
  constructor
  · intro x hx hcob
    cases n with
    | zero =>
      have h0 := hH₁0 x
      rw [hx] at h0
      have hgz : g.toFun 0 (f.toFun 0 x) = A.zero 0 := by
        rw [hcob, map_zero]
      have hH0 : H₁ 0 (A.zero 1) = A.zero 0 := by
        have hz : H₁ 0 (A.d 0 (A.zero 0)) = A.add 0 (g.toFun 0 (f.toFun 0 (A.zero 0))) (A.neg 0 (A.zero 0)) := hH₁0 (A.zero 0)
        rw [d_zero, map_zero, map_zero, neg_zero, A.zero_add] at hz
        exact hz
      rw [hH0] at h0
      change A.zero 0 = A.add 0 (g.toFun 0 (f.toFun 0 x)) (A.neg 0 x) at h0
      rw [hgz, A.zero_add] at h0
      have hnx := congrArg (A.neg 0) h0
      rw [neg_zero, neg_neg] at hnx
      exact hnx.symm
    | succ m =>
      rcases hcob with ⟨y, hy⟩
      have hs := hH₁s m x
      rw [hx] at hs
      have hH0 : H₁ (m + 1) (A.zero (m + 2)) = A.zero (m + 1) := by
        have hHz : ∀ k : Nat, H₁ k (A.zero (k + 1)) = A.zero k := by
          intro k
          induction k with
          | zero =>
            have h0 : H₁ 0 (A.d 0 (A.zero 0)) = A.add 0 (g.toFun 0 (f.toFun 0 (A.zero 0))) (A.neg 0 (A.zero 0)) := hH₁0 (A.zero 0)
            rw [d_zero, map_zero, map_zero, neg_zero, A.zero_add] at h0
            exact h0
          | succ k ih =>
            have hk : A.add (k + 1) (A.d k (H₁ k (A.zero (k + 1)))) (H₁ (k + 1) (A.d (k + 1) (A.zero (k + 1)))) =
                A.add (k + 1) (g.toFun (k + 1) (f.toFun (k + 1) (A.zero (k + 1)))) (A.neg (k + 1) (A.zero (k + 1))) :=
              hH₁s k (A.zero (k + 1))
            rw [d_zero, ih, d_zero, A.zero_add, map_zero, map_zero, neg_zero, A.zero_add] at hk
            exact hk
        exact hHz (m + 1)
      rw [hH0, add_zero] at hs
      change A.d m (H₁ m x) = A.add (m + 1) (g.toFun (m + 1) (f.toFun (m + 1) x)) (A.neg (m + 1) x) at hs
      refine ⟨A.add m (g.toFun m y) (A.neg m (H₁ m x)), ?_⟩
      rw [A.d_add, d_neg, g.comm_d, hy, hs, neg_add, neg_neg, ← A.add_assoc,
        add_neg_cancel, A.zero_add]
  · intro y hy
    refine ⟨g.toFun n y, ?_, ?_⟩
    · unfold IsCocycle at hy ⊢
      rw [g.comm_d, hy, map_zero]
    · cases n with
      | zero =>
        have h0 := hH₂0 y
        rw [hy] at h0
        have hH0 : H₂ 0 (B.zero 1) = B.zero 0 := by
          have hz : H₂ 0 (B.d 0 (B.zero 0)) = B.add 0 (f.toFun 0 (g.toFun 0 (B.zero 0))) (B.neg 0 (B.zero 0)) := hH₂0 (B.zero 0)
          rw [d_zero, map_zero, map_zero, neg_zero, B.zero_add] at hz
          exact hz
        rw [hH0] at h0
        exact h0.symm
      | succ m =>
        have hs := hH₂s m y
        rw [hy] at hs
        have hH0 : H₂ (m + 1) (B.zero (m + 2)) = B.zero (m + 1) := by
          have hHz : ∀ k : Nat, H₂ k (B.zero (k + 1)) = B.zero k := by
            intro k
            induction k with
            | zero =>
              have h0 : H₂ 0 (B.d 0 (B.zero 0)) = B.add 0 (f.toFun 0 (g.toFun 0 (B.zero 0))) (B.neg 0 (B.zero 0)) := hH₂0 (B.zero 0)
              rw [d_zero, map_zero, map_zero, neg_zero, B.zero_add] at h0
              exact h0
            | succ k ih =>
              have hk : B.add (k + 1) (B.d k (H₂ k (B.zero (k + 1)))) (H₂ (k + 1) (B.d (k + 1) (B.zero (k + 1)))) =
                  B.add (k + 1) (f.toFun (k + 1) (g.toFun (k + 1) (B.zero (k + 1)))) (B.neg (k + 1) (B.zero (k + 1))) :=
                hH₂s k (B.zero (k + 1))
              rw [d_zero, ih, d_zero, B.zero_add, map_zero, map_zero, neg_zero, B.zero_add] at hk
              exact hk
          exact hHz (m + 1)
        rw [hH0, add_zero] at hs
        exact ⟨H₂ m y, hs⟩

/-! ### Part 1: Mapping-path factorization `A → hoPullback f id_C ↠ C` -/

private def mapPathIncl {A C : CochainComplex.{u}} (f : CochainMap A C) :
    CochainMap A (hoPullback f (CochainMap.id C)) where
  toFun n := match n with
    | 0 => fun a => (a, f.toFun 0 a)
    | m + 1 => fun a => (a, f.toFun (m + 1) a, C.zero m)
  map_add n x y := by
    cases n with
    | zero => exact Prod.ext rfl (f.map_add 0 x y)
    | succ m => exact Prod.ext rfl (Prod.ext (f.map_add (m + 1) x y) (C.zero_add m _).symm)
  comm_d n x := by
    cases n with
    | zero =>
      refine Prod.ext rfl (Prod.ext (f.comm_d 0 x) ?_)
      change C.add 0 (f.toFun 0 x) (C.neg 0 (f.toFun 0 x)) = C.zero 0
      exact add_neg_cancel C 0 _
    | succ m =>
      refine Prod.ext rfl (Prod.ext (f.comm_d (m + 1) x) ?_)
      change C.add (m + 1) (C.add (m + 1) (f.toFun (m + 1) x) (C.neg (m + 1) (f.toFun (m + 1) x)))
        (C.neg (m + 1) (C.d m (C.zero m))) = C.zero (m + 1)
      rw [add_neg_cancel, d_zero, neg_zero, C.zero_add]

private lemma mapPath_factorization (A C : CochainComplex.{u}) (f : CochainMap A C) :
    ∃ (P : CochainComplex.{u}) (ι : CochainMap A P) (π : CochainMap P C),
      MapEq (CochainMap.comp π ι) f ∧
      IsChainHomotopyEquiv ι ∧
      IsQuasiIso ι ∧
      IsDegreewiseSurj π := by
  let P := hoPullback f (CochainMap.id C)
  let ι : CochainMap A P := mapPathIncl f
  let π : CochainMap P C := hoPullbackSnd f (CochainMap.id C)
  let r : CochainMap P A := hoPullbackFst f (CochainMap.id C)
  have hche : IsChainHomotopyEquiv ι := by
    refine ⟨r, ?_, ?_⟩
    · refine ⟨fun n _ => A.zero n, ?_, ?_⟩
      · intro x
        change A.zero 0 = A.add 0 x (A.neg 0 x)
        exact (add_neg_cancel A 0 x).symm
      · intro n x
        change A.add (n + 1) (A.d n (A.zero n)) (A.zero (n + 1)) = A.add (n + 1) x (A.neg (n + 1) x)
        rw [d_zero, A.zero_add, add_neg_cancel]
    · let H : ∀ n : Nat, P.X (n + 1) → P.X n := fun n => match n with
        | 0 => fun p => (A.zero 0, C.neg 0 p.2.2)
        | m + 1 => fun p => (A.zero (m + 1), C.neg (m + 1) p.2.2, C.zero m)
      refine ⟨H, ?_, ?_⟩
      · intro p
        refine Prod.ext ?_ ?_
        · change A.zero 0 = A.add 0 p.1 (A.neg 0 p.1)
          exact (add_neg_cancel A 0 p.1).symm
        · change C.neg 0 (C.add 0 p.2 (C.neg 0 (f.toFun 0 p.1))) = C.add 0 (f.toFun 0 p.1) (C.neg 0 p.2)
          rw [neg_add, neg_neg, C.add_comm]
      · intro n p
        cases n with
        | zero =>
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · change A.add 1 (A.d 0 (A.zero 0)) (A.zero 1) = A.add 1 p.1 (A.neg 1 p.1)
            rw [d_zero, A.zero_add, add_neg_cancel]
          · change C.add 1 (C.d 0 (C.neg 0 p.2.2))
                (C.neg 1 (C.add 1 (C.add 1 p.2.1 (C.neg 1 (f.toFun 1 p.1))) (C.neg 1 (C.d 0 p.2.2)))) =
              C.add 1 (f.toFun 1 p.1) (C.neg 1 p.2.1)
            rw [d_neg, neg_add, neg_neg, neg_add, neg_neg, ← C.add_assoc,
              C.add_comm 1 (C.neg 1 (C.d 0 p.2.2)), C.add_assoc, C.add_comm 1 (C.neg 1 (C.d 0 p.2.2)),
              C.add_assoc, add_neg_cancel, add_zero, C.add_comm]
          · change C.add 0 (C.add 0 (C.neg 0 p.2.2) (C.neg 0 (f.toFun 0 (A.zero 0)))) (C.zero 0) =
              C.add 0 (C.zero 0) (C.neg 0 p.2.2)
            rw [map_zero, neg_zero, add_zero, add_zero, C.zero_add]
        | succ m =>
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · change A.add (m + 2) (A.d (m + 1) (A.zero (m + 1))) (A.zero (m + 2)) =
              A.add (m + 2) p.1 (A.neg (m + 2) p.1)
            rw [d_zero, A.zero_add, add_neg_cancel]
          · change C.add (m + 2) (C.d (m + 1) (C.neg (m + 1) p.2.2))
                (C.neg (m + 2) (C.add (m + 2)
                  (C.add (m + 2) p.2.1 (C.neg (m + 2) (f.toFun (m + 2) p.1)))
                  (C.neg (m + 2) (C.d (m + 1) p.2.2)))) =
              C.add (m + 2) (f.toFun (m + 2) p.1) (C.neg (m + 2) p.2.1)
            rw [d_neg, neg_add, neg_neg, neg_add, neg_neg, ← C.add_assoc,
              C.add_comm (m + 2) (C.neg (m + 2) (C.d (m + 1) p.2.2)), C.add_assoc,
              C.add_comm (m + 2) (C.neg (m + 2) (C.d (m + 1) p.2.2)), C.add_assoc,
              add_neg_cancel, add_zero, C.add_comm]
          · change C.add (m + 1)
                (C.add (m + 1)
                  (C.add (m + 1) (C.neg (m + 1) p.2.2) (C.neg (m + 1) (f.toFun (m + 1) (A.zero (m + 1)))))
                  (C.neg (m + 1) (C.d m (C.zero m))))
                (C.zero (m + 1)) =
              C.add (m + 1) (C.zero (m + 1)) (C.neg (m + 1) p.2.2)
            rw [map_zero, neg_zero, add_zero, d_zero, neg_zero, add_zero, add_zero, C.zero_add]
  refine ⟨P, ι, π, ?_, hche, isQuasiIso_of_chainHomotopyEquiv hche, ?_⟩
  · intro n x
    cases n <;> rfl
  · intro n y
    cases n with
    | zero => exact ⟨(A.zero 0, y), rfl⟩
    | succ m => exact ⟨(A.zero (m + 1), y, C.zero m), rfl⟩

/-! ### Part 2: Inductive Reedy fibrant replacement & splitting into subcalculations -/

private def strictPullbackLift {D A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C)
    (u : CochainMap D A) (v : CochainMap D B)
    (hcomm : MapEq (CochainMap.comp f u) (CochainMap.comp g v)) :
    CochainMap D (strictPullback f g) where
  toFun n x := ⟨(u.toFun n x, v.toFun n x), hcomm n x⟩
  map_add n x y := Subtype.ext (Prod.ext (u.map_add n x y) (v.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (u.comm_d n x) (v.comm_d n x))

private lemma part2_reedy_replacement
    (A B C D₁ D₂ : CochainComplex.{u})
    (f : CochainMap A C) (g : CochainMap B C)
    (u₁ : CochainMap D₁ A) (v₁ : CochainMap D₁ B)
    (u₂ : CochainMap D₂ A) (v₂ : CochainMap D₂ B)
    (h1 : MapEq (CochainMap.comp f u₁) (CochainMap.comp g v₁))
    (h2 : MapEq (CochainMap.comp f u₂) (CochainMap.comp g v₂)) :
    ∃ (A' B' : CochainComplex.{u})
      (ιA : CochainMap A A') (f' : CochainMap A' C)
      (ιB : CochainMap B B') (g' : CochainMap B' C)
      (D₁' D₂' : CochainComplex.{u})
      (ιD₁ : CochainMap D₁ D₁') (w₁' : CochainMap D₁' (strictPullback f' g'))
      (ιD₂ : CochainMap D₂ D₂') (w₂' : CochainMap D₂' (strictPullback f' g')),
      MapEq (CochainMap.comp f' ιA) f ∧
      MapEq (CochainMap.comp g' ιB) g ∧
      IsChainHomotopyEquiv ιA ∧ IsChainHomotopyEquiv ιB ∧
      IsDegreewiseSurj f' ∧ IsDegreewiseSurj g' ∧
      IsChainHomotopyEquiv ιD₁ ∧ IsChainHomotopyEquiv ιD₂ ∧
      IsDegreewiseSurj w₁' ∧ IsDegreewiseSurj w₂' ∧
      MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₁' ιD₁))
        (CochainMap.comp ιA u₁) ∧
      MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₁' ιD₁))
        (CochainMap.comp ιB v₁) ∧
      MapEq (CochainMap.comp (strictPullbackFst f' g') (CochainMap.comp w₂' ιD₂))
        (CochainMap.comp ιA u₂) ∧
      MapEq (CochainMap.comp (strictPullbackSnd f' g') (CochainMap.comp w₂' ιD₂))
        (CochainMap.comp ιB v₂) := by
  rcases mapPath_factorization A C f with ⟨A', ιA, f', hf', hcheA, _, hsurjA⟩
  rcases mapPath_factorization B C g with ⟨B', ιB, g', hg', hcheB, _, hsurjB⟩
  have hcomm1 : MapEq (CochainMap.comp f' (CochainMap.comp ιA u₁))
      (CochainMap.comp g' (CochainMap.comp ιB v₁)) :=
    fun n x => (hf' n (u₁.toFun n x)).trans ((h1 n x).trans (hg' n (v₁.toFun n x)).symm)
  have hcomm2 : MapEq (CochainMap.comp f' (CochainMap.comp ιA u₂))
      (CochainMap.comp g' (CochainMap.comp ιB v₂)) :=
    fun n x => (hf' n (u₂.toFun n x)).trans ((h2 n x).trans (hg' n (v₂.toFun n x)).symm)
  let w₁ := strictPullbackLift f' g' (CochainMap.comp ιA u₁) (CochainMap.comp ιB v₁) hcomm1
  let w₂ := strictPullbackLift f' g' (CochainMap.comp ιA u₂) (CochainMap.comp ιB v₂) hcomm2
  rcases mapPath_factorization D₁ (strictPullback f' g') w₁ with
    ⟨D₁', ιD₁, w₁', hw₁', hcheD₁, _, hsurjD₁⟩
  rcases mapPath_factorization D₂ (strictPullback f' g') w₂ with
    ⟨D₂', ιD₂, w₂', hw₂', hcheD₂, _, hsurjD₂⟩
  refine ⟨A', B', ιA, f', ιB, g', D₁', D₂', ιD₁, w₁', ιD₂, w₂',
    hf', hg', hcheA, hcheB, hsurjA, hsurjB, hcheD₁, hcheD₂, hsurjD₁, hsurjD₂,
    ?_, ?_, ?_, ?_⟩
  · intro n x
    exact congrArg (fun z => (strictPullbackFst f' g').toFun n z) (hw₁' n x)
  · intro n x
    exact congrArg (fun z => (strictPullbackSnd f' g').toFun n z) (hw₁' n x)
  · intro n x
    exact congrArg (fun z => (strictPullbackFst f' g').toFun n z) (hw₂' n x)
  · intro n x
    exact congrArg (fun z => (strictPullbackSnd f' g').toFun n z) (hw₂' n x)

/-! ### Part 3: Verification criterion (`strictPullback f g → hoPullback f g` is a quasi-iso) -/

private def strictToHoPullback {A B C : CochainComplex.{u}}
    (f : CochainMap A C) (g : CochainMap B C) :
    CochainMap (strictPullback f g) (hoPullback f g) where
  toFun n := match n with
    | 0 => fun p => p.1
    | m + 1 => fun p => (p.1.1, p.1.2, C.zero m)
  map_add n p q := by
    cases n with
    | zero => rfl
    | succ m => exact Prod.ext rfl (Prod.ext rfl (C.zero_add m _).symm)
  comm_d n p := by
    cases n with
    | zero =>
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change C.add 0 (g.toFun 0 p.1.2) (C.neg 0 (f.toFun 0 p.1.1)) = C.zero 0
      rw [← p.2, add_neg_cancel]
    | succ m =>
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change C.add (m + 1) (C.add (m + 1) (g.toFun (m + 1) p.1.2) (C.neg (m + 1) (f.toFun (m + 1) p.1.1)))
        (C.neg (m + 1) (C.d m (C.zero m))) = C.zero (m + 1)
      rw [← p.2, add_neg_cancel, d_zero, neg_zero, C.zero_add]

private lemma part3_verification_criterion (A B C : CochainComplex.{u})
    (f : CochainMap A C) (g : CochainMap B C) (hsurj : IsDegreewiseSurj f) :
    ∃ (H : CochainComplex.{u}) (pA : CochainMap H A) (pB : CochainMap H B)
      (incl : CochainMap (strictPullback f g) H),
      ChainHomotopic (CochainMap.comp f pA) (CochainMap.comp g pB) ∧
      MapEq (CochainMap.comp pA incl) (strictPullbackFst f g) ∧
      MapEq (CochainMap.comp pB incl) (strictPullbackSnd f g) ∧
      IsQuasiIso incl := by
  let H := hoPullback f g
  let pA := hoPullbackFst f g
  let pB := hoPullbackSnd f g
  let incl := strictToHoPullback f g
  refine ⟨H, pA, pB, incl, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun n p => C.neg n p.2.2, ?_, ?_⟩
    · intro p
      change C.neg 0 (C.add 0 (g.toFun 0 p.2) (C.neg 0 (f.toFun 0 p.1))) =
        C.add 0 (f.toFun 0 p.1) (C.neg 0 (g.toFun 0 p.2))
      rw [neg_add, neg_neg, C.add_comm]
    · intro n p
      change C.add (n + 1) (C.d n (C.neg n p.2.2))
          (C.neg (n + 1) (C.add (n + 1)
            (C.add (n + 1) (g.toFun (n + 1) p.2.1) (C.neg (n + 1) (f.toFun (n + 1) p.1)))
            (C.neg (n + 1) (C.d n p.2.2)))) =
        C.add (n + 1) (f.toFun (n + 1) p.1) (C.neg (n + 1) (g.toFun (n + 1) p.2.1))
      rw [d_neg, neg_add, neg_neg, neg_add, neg_neg, ← C.add_assoc,
        C.add_comm (n + 1) (C.neg (n + 1) (C.d n p.2.2)), C.add_assoc,
        C.add_comm (n + 1) (C.neg (n + 1) (C.d n p.2.2)), C.add_assoc,
        add_neg_cancel, add_zero, C.add_comm]
  · intro n p; cases n <;> rfl
  · intro n p; cases n <;> rfl
  · intro n
    constructor
    · -- Cohomology injectivity
      intro p _ hcob
      cases n with
      | zero =>
        exact Subtype.ext hcob
      | succ m =>
        rcases hcob with ⟨q, hq⟩
        cases m with
        | zero =>
          have h1 : A.d 0 q.1 = p.1.1 := congrArg Prod.fst hq
          have h2 : B.d 0 q.2 = p.1.2 := congrArg (fun z => z.2.1) hq
          have h3 : C.add 0 (g.toFun 0 q.2) (C.neg 0 (f.toFun 0 q.1)) = C.zero 0 :=
            congrArg (fun z => z.2.2) hq
          have hfg : f.toFun 0 q.1 = g.toFun 0 q.2 := ((sub_eq_zero_iff C 0 _ _).mp h3).symm
          exact ⟨⟨q, hfg⟩, Subtype.ext (Prod.ext h1 h2)⟩
        | succ k =>
          have h1 : A.d (k + 1) q.1 = p.1.1 := congrArg Prod.fst hq
          have h2 : B.d (k + 1) q.2.1 = p.1.2 := congrArg (fun z => z.2.1) hq
          have h3 : C.add (k + 1)
              (C.add (k + 1) (g.toFun (k + 1) q.2.1) (C.neg (k + 1) (f.toFun (k + 1) q.1)))
              (C.neg (k + 1) (C.d k q.2.2)) = C.zero (k + 1) :=
            congrArg (fun z => z.2.2) hq
          rcases hsurj k q.2.2 with ⟨u, hu⟩
          have hfg : f.toFun (k + 1) (A.add (k + 1) q.1 (A.d k u)) = g.toFun (k + 1) q.2.1 := by
            rw [f.map_add, ← f.comm_d, hu]
            have h3' := (sub_eq_zero_iff C (k + 1) _ _).mp h3
            have h4 := congrArg (fun z => C.add (k + 1) (f.toFun (k + 1) q.1) z) h3'
            rw [C.add_comm (k + 1) (g.toFun (k + 1) q.2.1), ← C.add_assoc, add_neg_cancel,
              C.zero_add] at h4
            exact h4.symm
          refine ⟨⟨(A.add (k + 1) q.1 (A.d k u), q.2.1), hfg⟩, Subtype.ext (Prod.ext ?_ h2)⟩
          change A.d (k + 1) (A.add (k + 1) q.1 (A.d k u)) = p.1.1
          rw [A.d_add, A.d_sq, add_zero, h1]
    · -- Cohomology surjectivity
      intro y hy
      cases n with
      | zero =>
        have h1 : A.d 0 y.1 = A.zero 1 := congrArg Prod.fst hy
        have h2 : B.d 0 y.2 = B.zero 1 := congrArg (fun z => z.2.1) hy
        have h3 : C.add 0 (g.toFun 0 y.2) (C.neg 0 (f.toFun 0 y.1)) = C.zero 0 :=
          congrArg (fun z => z.2.2) hy
        have hfg : f.toFun 0 y.1 = g.toFun 0 y.2 := ((sub_eq_zero_iff C 0 _ _).mp h3).symm
        refine ⟨⟨y, hfg⟩, Subtype.ext (Prod.ext h1 h2), ?_⟩
        exact Prod.ext (add_neg_cancel A 0 y.1) (add_neg_cancel B 0 y.2)
      | succ m =>
        have h1 : A.d (m + 1) y.1 = A.zero (m + 2) := congrArg Prod.fst hy
        have h2 : B.d (m + 1) y.2.1 = B.zero (m + 2) := congrArg (fun z => z.2.1) hy
        have h3 : C.add (m + 1)
            (C.add (m + 1) (g.toFun (m + 1) y.2.1) (C.neg (m + 1) (f.toFun (m + 1) y.1)))
            (C.neg (m + 1) (C.d m y.2.2)) = C.zero (m + 1) :=
          congrArg (fun z => z.2.2) hy
        rcases hsurj m y.2.2 with ⟨u, hu⟩
        have hfg : f.toFun (m + 1) (A.add (m + 1) y.1 (A.d m u)) = g.toFun (m + 1) y.2.1 := by
          rw [f.map_add, ← f.comm_d, hu]
          have h3' := (sub_eq_zero_iff C (m + 1) _ _).mp h3
          have h4 := congrArg (fun z => C.add (m + 1) (f.toFun (m + 1) y.1) z) h3'
          rw [C.add_comm (m + 1) (g.toFun (m + 1) y.2.1), ← C.add_assoc, add_neg_cancel,
            C.zero_add] at h4
          exact h4.symm
        refine ⟨⟨(A.add (m + 1) y.1 (A.d m u), y.2.1), hfg⟩, ?_, ?_⟩
        · apply Subtype.ext
          refine Prod.ext ?_ h2
          change A.d (m + 1) (A.add (m + 1) y.1 (A.d m u)) = A.zero (m + 2)
          rw [A.d_add, A.d_sq, add_zero, h1]
        · cases m with
          | zero =>
            refine ⟨(u, B.zero 0), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
            · change A.d 0 u = A.add 1 (A.add 1 y.1 (A.d 0 u)) (A.neg 1 y.1)
              rw [A.add_comm 1 y.1, A.add_assoc, add_neg_cancel, add_zero]
            · change B.d 0 (B.zero 0) = B.add 1 y.2.1 (B.neg 1 y.2.1)
              rw [d_zero, add_neg_cancel]
            · change C.add 0 (g.toFun 0 (B.zero 0)) (C.neg 0 (f.toFun 0 u)) =
                C.add 0 (C.zero 0) (C.neg 0 y.2.2)
              rw [map_zero, C.zero_add, C.zero_add, hu]
          | succ k =>
            refine ⟨(u, B.zero (k + 1), C.zero k), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
            · change A.d (k + 1) u = A.add (k + 2) (A.add (k + 2) y.1 (A.d (k + 1) u)) (A.neg (k + 2) y.1)
              rw [A.add_comm (k + 2) y.1, A.add_assoc, add_neg_cancel, add_zero]
            · change B.d (k + 1) (B.zero (k + 1)) = B.add (k + 2) y.2.1 (B.neg (k + 2) y.2.1)
              rw [d_zero, add_neg_cancel]
            · change C.add (k + 1)
                  (C.add (k + 1) (g.toFun (k + 1) (B.zero (k + 1))) (C.neg (k + 1) (f.toFun (k + 1) u)))
                  (C.neg (k + 1) (C.d k (C.zero k))) =
                C.add (k + 1) (C.zero (k + 1)) (C.neg (k + 1) y.2.2)
              rw [map_zero, C.zero_add, d_zero, neg_zero, add_zero, C.zero_add, hu]

end OMA.P_mo_239240

theorem OMA.solution : type_of% @OMA.S_mo_239240.main :=
  ⟨OMA.P_mo_239240.mapPath_factorization,
   OMA.P_mo_239240.part2_reedy_replacement,
   OMA.P_mo_239240.part3_verification_criterion⟩
