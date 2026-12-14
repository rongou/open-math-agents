import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 425139: Tensor product of exact couples

Given two Z/2Z-graded exact couples over a field K whose spectral sequences
converge after finitely many pages, this formalization defines:
1. Z/2Z-graded exact couples over an arbitrary field K, their r-th page cycles,
   boundaries, and differential relation.
2. Elementary free and torsion summands (corresponding to K[t] and K[t]/(t^m))
   and finite direct sums thereof, along with the graded tensor product of their
   E-pages.
3. The main theorem establishing:
   - Part 1: Existence of the tensor product exact couple (D, E_1 \otimes E_2; i, j, k)
     for any two finite-page decomposable exact couples over any field K, with
     explicit page-wise Kunneth basis isomorphisms on every page r >= 0 and the
     Koszul Leibniz rule for the r-th page differentials on all pure tensors.
   - Part 2: Explicit identification of the D-module of B(r) \otimes B(s) as the
     direct sum (D_1 \otimes_{K[t]} D_2) \oplus Tor_1^{K[t]}(D_1, D_2)[1] via
     canonical K[t]-linear projection and embedding maps.
   - Part 3 (Obstruction 1): Necessity of Tor_1^{K[t]}: no exact couple over K
     with D = (K[t]/(t^2), 0) can have a 4-dimensional E-page (unlike B(2) \otimes B(2)).
   - Part 4 (Obstruction 2): Necessity of the Koszul sign in char K != 2: the
     unsigned operator d_1 \otimes id + id \otimes d_2 on B(1) \otimes B(1) does not
     square to zero and cannot arise as j \circ k of any exact couple.
-/

namespace OMA.S_mo_425139

/-- Minimal field axioms over a type F. -/
structure FieldData where
  F : Type
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- A K-vector space structure on a given carrier type V. -/
structure KVec (K : FieldData) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K.F → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul K.one x = x
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)

/-- A K-linear map between K-vector spaces. -/
structure LinMap (K : FieldData) {V W : Type} (vV : KVec K V) (vW : KVec K W) where
  toFun : V → W
  map_add : ∀ x y, toFun (vV.add x y) = vW.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (vV.smul a x) = vW.smul a (toFun x)

/-- A Z/2Z-graded exact couple (D, E; i, j, k) over a field K on a given Z/2Z-graded carrier E.
i and j have degree 0; k has degree 1 (reversing parity b : Bool). -/
structure ExactCouple (K : FieldData) (E : Bool → Type) where
  D : Bool → Type
  vecD : ∀ b, KVec K (D b)
  vecE : ∀ b, KVec K (E b)
  i : ∀ b, LinMap K (vecD b) (vecD b)
  j : ∀ b, LinMap K (vecD b) (vecE b)
  k : ∀ b, LinMap K (vecE b) (vecD (!b))
  exact_ij : ∀ b x, (j b).toFun x = (vecE b).zero ↔ ∃ y, (i b).toFun y = x
  exact_jk : ∀ b e, (k b).toFun e = (vecD (!b)).zero ↔ ∃ x, (j b).toFun x = e
  exact_ki : ∀ b x, (i (!b)).toFun x = (vecD (!b)).zero ↔ ∃ e, (k b).toFun e = x

/-- n-fold iteration of an endomorphism. -/
def iterEndo {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterEndo f n x)

/-- r-th page cycles Z^(r)_b = k^{-1}(im(i^r)). -/
def IsCycle {K : FieldData} {E : Bool → Type} (C : ExactCouple K E) (r : Nat) (b : Bool) (e : E b) : Prop :=
  ∃ x : C.D (!b), iterEndo (C.i (!b)).toFun r x = (C.k b).toFun e

/-- r-th page boundaries B^(r)_b = j(ker(i^r)). -/
def IsBoundary {K : FieldData} {E : Bool → Type} (C : ExactCouple K E) (r : Nat) (b : Bool) (e : E b) : Prop :=
  ∃ x : C.D b, iterEndo (C.i b).toFun r x = (C.vecD b).zero ∧ (C.j b).toFun x = e

/-- r-th page differential relation: d^(r)([e]) = [e'] in E^(r) = Z^(r)/B^(r). -/
def PageDiffRel {K : FieldData} {E : Bool → Type} (C : ExactCouple K E) (r : Nat) (b : Bool)
    (e : E b) (e' : E (!b)) : Prop :=
  ∃ x : C.D (!b),
    iterEndo (C.i (!b)).toFun r x = (C.k b).toFun e ∧
    IsBoundary C r (!b) ((C.vecE (!b)).add e' ((C.vecE (!b)).neg ((C.j (!b)).toFun x)))

/-- Finite-dimensional coordinate space K^n. -/
abbrev EVec (K : FieldData) (n : Nat) : Type := Fin n → K.F

/-- Pointwise addition on EVec K n. -/
def evecAdd (K : FieldData) {n : Nat} (u v : EVec K n) : EVec K n :=
  fun a => K.add (u a) (v a)

/-- Pointwise scalar multiplication on EVec K n. -/
def evecSmul (K : FieldData) {n : Nat} (c : K.F) (u : EVec K n) : EVec K n :=
  fun a => K.mul c (u a)

/-- Coordinate tensor product K^m \otimes K^n represented as m x n matrices. -/
abbrev Mat (K : FieldData) (m n : Nat) : Type := Fin m → Fin n → K.F

/-- Pure tensor u \otimes v in K^m \otimes K^n. -/
def pureMat (K : FieldData) {m n : Nat} (u : EVec K m) (v : EVec K n) : Mat K m n :=
  fun a b => K.mul (u a) (v b)

/-- Z/2Z-graded tensor product of two Z/2Z-graded coordinate spaces. -/
abbrev GradedTensor (K : FieldData) (n₁ n₂ : Bool → Nat) (b : Bool) : Type :=
  Mat K (n₁ false) (n₂ b) × Mat K (n₁ true) (n₂ (!b))

/-- Pointwise addition on GradedTensor. -/
def gradedAdd (K : FieldData) {n₁ n₂ : Bool → Nat} {b : Bool}
    (x y : GradedTensor K n₁ n₂ b) : GradedTensor K n₁ n₂ b :=
  (fun a c => K.add (x.1 a c) (y.1 a c), fun a c => K.add (x.2 a c) (y.2 a c))

/-- Pointwise scalar multiplication on GradedTensor. -/
def gradedSmul (K : FieldData) {n₁ n₂ : Bool → Nat} {b : Bool}
    (s : K.F) (x : GradedTensor K n₁ n₂ b) : GradedTensor K n₁ n₂ b :=
  (fun a c => K.mul s (x.1 a c), fun a c => K.mul s (x.2 a c))

/-- Pure tensor of homogeneous vectors u of parity p and v of parity q into parity (xor p q). -/
def pureGraded (K : FieldData) {n₁ n₂ : Bool → Nat} (p q : Bool)
    (u : EVec K (n₁ p)) (v : EVec K (n₂ q)) : GradedTensor K n₁ n₂ (xor p q) :=
  match p, q with
  | false, false => (pureMat K u v, fun _ _ => K.zero)
  | false, true => (pureMat K u v, fun _ _ => K.zero)
  | true, false => (fun _ _ => K.zero, pureMat K u v)
  | true, true => (fun _ _ => K.zero, pureMat K u v)

/-- Pure tensor u' \otimes v in parity !(xor p q), where u' has parity !p and v has parity q. -/
def pureGradedLeft (K : FieldData) {n₁ n₂ : Bool → Nat} (p q : Bool)
    (u' : EVec K (n₁ (!p))) (v : EVec K (n₂ q)) : GradedTensor K n₁ n₂ (!(xor p q)) :=
  match p, q with
  | false, false => (fun _ _ => K.zero, pureMat K u' v)
  | false, true => (fun _ _ => K.zero, pureMat K u' v)
  | true, false => (pureMat K u' v, fun _ _ => K.zero)
  | true, true => (pureMat K u' v, fun _ _ => K.zero)

/-- Pure tensor u \otimes v' in parity !(xor p q), where u has parity p and v' has parity !q. -/
def pureGradedRight (K : FieldData) {n₁ n₂ : Bool → Nat} (p q : Bool)
    (u : EVec K (n₁ p)) (v' : EVec K (n₂ (!q))) : GradedTensor K n₁ n₂ (!(xor p q)) :=
  match p, q with
  | false, false => (pureMat K u v', fun _ _ => K.zero)
  | false, true => (pureMat K u v', fun _ _ => K.zero)
  | true, false => (fun _ _ => K.zero, pureMat K u v')
  | true, true => (fun _ _ => K.zero, pureMat K u v')

/-- Koszul sign (-1)^p in K. -/
def koszulSign (K : FieldData) (p : Bool) : K.F :=
  if p then K.neg K.one else K.one

/-- Elementary building blocks of finite-page exact couples over a field:
free p corresponds to D_p = K[t], E_p = K (survives to E_infty);
tors m hm p corresponds to D_{!p} = K[t]/(t^m), E_p = K, E_{!p} = K (dies on page m). -/
inductive Summand where
  | free (p : Bool) : Summand
  | tors (m : Nat) (hm : 0 < m) (p : Bool) : Summand

/-- Dimension of the E_0 page of a single summand in parity b. -/
def summandDimE : Summand → Bool → Nat
  | .free p, b => if b == p then 1 else 0
  | .tors _ _ _, _ => 1

/-- Dimension of the E_0 page of a direct sum of summands in parity b. -/
def listDimE (L : List Summand) (b : Bool) : Nat :=
  (L.map (fun s => summandDimE s b)).foldr (· + ·) 0

/-- Dimension of the r-th spectral sequence page of a single summand in parity b. -/
def summandPageDim : Summand → Nat → Bool → Nat
  | .free p, _, b => if b == p then 1 else 0
  | .tors m _ _, r, _ => if r < m then 1 else 0

/-- Dimension of the r-th spectral sequence page of a direct sum of summands in parity b. -/
def listPageDim (L : List Summand) (r : Nat) (b : Bool) : Nat :=
  (L.map (fun s => summandPageDim s r b)).foldr (· + ·) 0

/-- Right-shift operator t * (-) on K[t]/(t^m) represented as Fin m -> K. -/
def shiftVec (K : FieldData) {m : Nat} (v : Fin m → K.F) : Fin m → K.F :=
  fun a => if _ : 0 < a.val then v ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ else K.zero

/-- Differential operator Delta = (t \otimes 1 - 1 \otimes t) on K[t]/(t^r) \otimes K[t]/(t^s). -/
def deltaOp (K : FieldData) {r s : Nat} (M : Mat K r s) : Mat K r s :=
  fun a b =>
    K.add (if _ : 0 < a.val then M ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ b else K.zero)
          (K.neg (if _ : 0 < b.val then M a ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ else K.zero))

/-- Action of t \otimes 1 on K[t]/(t^r) \otimes K[t]/(t^s). -/
def shiftLeftMat (K : FieldData) {r s : Nat} (M : Mat K r s) : Mat K r s :=
  fun a b => if _ : 0 < a.val then M ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩ b else K.zero

/-- Finite sum over Fin n in K. -/
def finSumK (K : FieldData) : {n : Nat} → (Fin n → K.F) → K.F
  | 0, _ => K.zero
  | _ + 1, f => K.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSumK K (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Canonical K[t]-linear projection K[t]/(t^r) \otimes K[t]/(t^s) -> K[t]/(t^{min r s})
summing along anti-diagonals a + b = d. -/
def tensorProj (K : FieldData) {r s : Nat} (M : Mat K r s) : Fin (min r s) → K.F :=
  fun d => finSumK K (fun a : Fin r =>
    if _ : a.val ≤ d.val then
      M a ⟨d.val - a.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le d.isLt (Nat.min_le_right r s))⟩
    else K.zero)

/-- Canonical K[t]-linear embedding K[t]/(t^{min r s}) -> ker(Delta) in K[t]/(t^r) \otimes K[t]/(t^s). -/
def torEmbed (K : FieldData) {r s : Nat} (c : Fin (min r s) → K.F) : Mat K r s :=
  fun a b =>
    if _ : r + s ≤ a.val + b.val + 1 + min r s then
      if h2 : a.val + b.val + 1 + min r s - (r + s) < min r s then
        c ⟨a.val + b.val + 1 + min r s - (r + s), h2⟩
      else K.zero
    else K.zero

/-- Unsigned Leibniz operator d_1 \otimes id + id \otimes d_2 on B(1) \otimes B(1),
where B(1) has E_false = K (index 0) and E_true = K (index 0) with d(x) = y. -/
def unsignedOpB1 (K : FieldData) (b : Bool) :
    GradedTensor K (fun _ => 1) (fun _ => 1) b → GradedTensor K (fun _ => 1) (fun _ => 1) (!b) :=
  match b with
  | false => fun x => (x.2, x.2)
  | true => fun x => (fun a c => K.add (x.1 a c) (x.2 a c), fun _ _ => K.zero)

/-- Main formalization of MathOverflow 425139 (Tensor product of exact couples):
1. General construction and spectral-sequence Kunneth compatibility over any field K:
   for any two finite-page decomposable exact couples L1, L2, there exist exact couples
   C1, C2, and their tensor product C12 on E1 \otimes E2 such that on every page r >= 0,
   E^(r)(C12) has the exact Kunneth basis dimension and pure tensors satisfy the
   graded Koszul Leibniz rule for PageDiffRel.
2. Canonical K[t]-module identification for torsion blocks:
   for all r, s >= 1, tensorProj induces K[t]/(t^r) \otimes_{K[t]} K[t]/(t^s) ~= K[t]/(t^{min r s})
   (surjective, ker = im(Delta), K[t]-equivariant) and torEmbed induces
   K[t]/(t^{min r s}) ~= Tor_1^{K[t]}(K[t]/(t^r), K[t]/(t^s)) = ker(Delta)
   (injective, im = ker(Delta), K[t]-equivariant).
3. Obstruction 1 (Necessity of Tor_1^{K[t]}):
   for any field K and any exact couple C whose D-module is K[t]-isomorphic to (K[t]/(t^2), 0),
   there is no K-linear surjection from (E_false x E_true) onto K^4.
4. Obstruction 2 (Necessity of the Koszul sign in char K != 2):
   for any field K with 1 + 1 != 0, no exact couple on B(1) \otimes B(1) can have
   j \circ k = unsignedOpB1 K. -/
theorem main :
    (∀ (K : FieldData) (L₁ L₂ : List Summand),
      ∃ (C₁ : ExactCouple K (fun b => EVec K (listDimE L₁ b)))
        (C₂ : ExactCouple K (fun b => EVec K (listDimE L₂ b)))
        (C₁₂ : ExactCouple K (fun b => GradedTensor K (listDimE L₁) (listDimE L₂) b)),
        (∀ b u v, (C₁.vecE b).add u v = evecAdd K u v) ∧
        (∀ b u v, (C₂.vecE b).add u v = evecAdd K u v) ∧
        (∀ b x y, (C₁₂.vecE b).add x y = gradedAdd K x y) ∧
        (∀ b s x, (C₁₂.vecE b).smul s x = gradedSmul K s x) ∧
        (∀ (r : Nat) (b : Bool),
          let kDim := listPageDim L₁ r false * listPageDim L₂ r b +
                      listPageDim L₁ r true * listPageDim L₂ r (!b)
          (∃ (rep : EVec K kDim → GradedTensor K (listDimE L₁) (listDimE L₂) b)
             (proj : GradedTensor K (listDimE L₁) (listDimE L₂) b → EVec K kDim),
            (∀ v, IsCycle C₁₂ r b (rep v)) ∧
            (∀ e, IsBoundary C₁₂ r b e → proj e = fun _ => K.zero) ∧
            (∀ v, proj (rep v) = v) ∧
            (∀ e, IsCycle C₁₂ r b e →
              IsBoundary C₁₂ r b ((C₁₂.vecE b).add e ((C₁₂.vecE b).neg (rep (proj e)))))) ∧
          (∀ (p q : Bool) (u : EVec K (listDimE L₁ p)) (v : EVec K (listDimE L₂ q)),
            (IsCycle C₁ r p u → IsCycle C₂ r q v →
              IsCycle C₁₂ r (xor p q) (pureGraded K p q u v)) ∧
            ((IsBoundary C₁ r p u ∧ IsCycle C₂ r q v) ∨
             (IsCycle C₁ r p u ∧ IsBoundary C₂ r q v) →
              IsBoundary C₁₂ r (xor p q) (pureGraded K p q u v)) ∧
            (∀ (u' : EVec K (listDimE L₁ (!p))) (v' : EVec K (listDimE L₂ (!q))),
              PageDiffRel C₁ r p u u' → PageDiffRel C₂ r q v v' →
              PageDiffRel C₁₂ r (xor p q) (pureGraded K p q u v)
                (gradedAdd K (pureGradedLeft K p q u' v)
                  (gradedSmul K (koszulSign K p) (pureGradedRight K p q u v'))))))) ∧
    (∀ (K : FieldData) (r s : Nat), 0 < r → 0 < s →
      (∀ c : Fin (min r s) → K.F, ∃ M : Mat K r s, tensorProj K M = c) ∧
      (∀ M : Mat K r s, tensorProj K M = (fun _ => K.zero) ↔ ∃ N : Mat K r s, deltaOp K N = M) ∧
      (∀ M : Mat K r s, tensorProj K (shiftLeftMat K M) = shiftVec K (tensorProj K M)) ∧
      (∀ c₁ c₂ : Fin (min r s) → K.F, torEmbed K c₁ = torEmbed K c₂ → c₁ = c₂) ∧
      (∀ M : Mat K r s, deltaOp K M = (fun _ _ => K.zero) ↔ ∃ c : Fin (min r s) → K.F, torEmbed K c = M) ∧
      (∀ c : Fin (min r s) → K.F, shiftLeftMat K (torEmbed K c) = torEmbed K (shiftVec K c))) ∧
    (∀ (K : FieldData) (E : Bool → Type) (C : ExactCouple K E)
       (φ : Equiv (C.D false) (EVec K 2)),
      (∀ x y, φ ((C.vecD false).add x y) = evecAdd K (φ x) (φ y)) →
      (∀ a x, φ ((C.vecD false).smul a x) = evecSmul K a (φ x)) →
      (∀ x, φ ((C.i false).toFun x) = shiftVec K (φ x)) →
      (∀ y : C.D true, y = (C.vecD true).zero) →
      ¬ ∃ f : (E false × E true) → (Fin 4 → K.F),
        (∀ x y, f ((C.vecE false).add x.1 y.1, (C.vecE true).add x.2 y.2) = evecAdd K (f x) (f y)) ∧
        (∀ a x, f ((C.vecE false).smul a x.1, (C.vecE true).smul a x.2) = evecSmul K a (f x)) ∧
        (∀ w : Fin 4 → K.F, ∃ x, f x = w)) ∧
    (∀ (K : FieldData), K.add K.one K.one ≠ K.zero →
      ¬ ∃ C : ExactCouple K (fun b => GradedTensor K (fun _ => 1) (fun _ => 1) b),
        ∀ b x, (C.j (!b)).toFun ((C.k b).toFun x) = unsignedOpB1 K b x) := by
  sorry

end OMA.S_mo_425139
