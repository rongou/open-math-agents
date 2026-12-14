import Mathlib.Init

/-!
# Wedge product on cohomology groups and Čech–Dolbeault compatibility (MO 345056)

Given a complex smooth projective variety `X` with holomorphic `p`-forms `Ω^p` and Dolbeault
resolution `Ω^p → (A^{p,•}, ∂̄)`, the wedge product
  `H^{q₁}(X, Ω^{p₁}) × H^{q₂}(X, Ω^{p₂}) → H^{q₁+q₂}(X, Ω^{p₁+p₂})`
is defined categorically on cohomology via any cochain pairing `A^{•} × B^{•} → C^{•}` on
acyclic resolutions (satisfying the graded Leibniz rule), and compatibility between the Čech
wedge product and the Dolbeault wedge product follows from the Čech–Dolbeault double complex
`K_p^{r,s} = Č^r(U, A^{p,s})` equipped with its total differential `d_Tot = δ + (-1)^r ∂̄`
and Koszul-signed total product `(-1)^{s₁ r₂} (a ∪ b)`.

We formalize and state:
1. **Categorical / resolution wedge product & zig-zag compatibility**: Any cochain pairing
   `μ : A × B → C` induces a well-defined cohomology pairing `H^{q₁}(A) × H^{q₂}(B) → H^{q₁+q₂}(C)`
   agreeing with `μ` on cocycles, natural with respect to triples of cochain maps intertwining
   pairings; in particular, for any zig-zag of multiplicative cochain maps
   `A_p —ι₁→ T_p ←ι₂— D_p`, matching cohomology classes have matching wedge products.
2. **Čech–Dolbeault double complex**: For any bigraded differential algebra `B` (modeling
   `Č^r(U, A^{p,s})` with commuting differentials `δ`, `∂̄` and bigraded wedge product `∪`),
   `totD B p` satisfies additivity, zero, negation, and `d_Tot² = 0`; the Koszul-signed total
   product `totCup B` satisfies bilinearity and the graded Leibniz rule for `totD B`; and
   both edge inclusions—from the horizontal Čech edge `Č^•(U, Ω^p)` (`ker ∂̄` at `s = 0`) and
   from the vertical Dolbeault edge `A^{p,•}(X)` (`ker δ` at `r = 0`)—are additive cochain
   maps intertwining the Čech and Dolbeault wedge products with `totCup B`.
-/

namespace OMA.S_mo_345056

universe u

/-- An abelian group `(A, 0, +, -)`. -/
structure AbGrp where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Sign action `(-1)^k • x` in an abelian group. -/
def signAct {A : AbGrp.{u}} (k : Nat) (x : A.Carrier) : A.Carrier :=
  match k % 2 with
  | 0 => x
  | _ => A.neg x

/-- A cochain complex `(C^•, d)` of abelian groups concentrated in degrees `Nat`. -/
structure CochainComplex where
  obj : Nat → AbGrp.{u}
  d : (n : Nat) → (obj n).Carrier → (obj (n + 1)).Carrier
  d_add : ∀ n x y, d n ((obj n).add x y) = (obj (n + 1)).add (d n x) (d n y)
  d_zero : ∀ n, d n (obj n).zero = (obj (n + 1)).zero
  d_neg : ∀ n x, d n ((obj n).neg x) = (obj (n + 1)).neg (d n x)
  d_sq : ∀ n x, d (n + 1) (d n x) = (obj (n + 2)).zero

/-- A morphism of cochain complexes `f : A → B`. -/
structure CochainMap (A B : CochainComplex.{u}) where
  map : (n : Nat) → (A.obj n).Carrier → (B.obj n).Carrier
  map_add : ∀ n x y, map n ((A.obj n).add x y) = (B.obj n).add (map n x) (map n y)
  map_zero : ∀ n, map n (A.obj n).zero = (B.obj n).zero
  map_neg : ∀ n x, map n ((A.obj n).neg x) = (B.obj n).neg (map n x)
  comm_d : ∀ n x, map (n + 1) (A.d n x) = B.d n (map n x)

/-- A bilinear cochain pairing `μ : A^p × B^q → C^{p+q}` satisfying the graded Leibniz rule
    `d(μ(a, b)) = μ(da, b) + (-1)^p μ(a, db)`. -/
structure CochainPairing (A B C : CochainComplex.{u}) where
  cup : {p q : Nat} → (A.obj p).Carrier → (B.obj q).Carrier → (C.obj (p + q)).Carrier
  cup_add_left : ∀ {p q} a₁ a₂ (b : (B.obj q).Carrier),
    cup ((A.obj p).add a₁ a₂) b = (C.obj (p + q)).add (cup a₁ b) (cup a₂ b)
  cup_add_right : ∀ {p q} (a : (A.obj p).Carrier) b₁ b₂,
    cup a ((B.obj q).add b₁ b₂) = (C.obj (p + q)).add (cup a b₁) (cup a b₂)
  cup_zero_left : ∀ {p q} (b : (B.obj q).Carrier),
    cup (A.obj p).zero b = (C.obj (p + q)).zero
  cup_zero_right : ∀ {p q} (a : (A.obj p).Carrier),
    cup a (B.obj q).zero = (C.obj (p + q)).zero
  cup_neg_left : ∀ {p q} (a : (A.obj p).Carrier) (b : (B.obj q).Carrier),
    cup ((A.obj p).neg a) b = (C.obj (p + q)).neg (cup a b)
  cup_neg_right : ∀ {p q} (a : (A.obj p).Carrier) (b : (B.obj q).Carrier),
    cup a ((B.obj q).neg b) = (C.obj (p + q)).neg (cup a b)
  leibniz : ∀ {p q} (a : (A.obj p).Carrier) (b : (B.obj q).Carrier),
    C.d (p + q) (cup a b) =
      (C.obj (p + q + 1)).add
        (Nat.add_right_comm p 1 q ▸ cup (p := p + 1) (q := q) (A.d p a) b)
        (signAct p (cup (p := p) (q := q + 1) a (B.d q b)))

/-- The subtype of `n`-cocycles `Z^n(A) = ker(d^n)`. -/
def Cocycle (A : CochainComplex.{u}) (n : Nat) : Type u :=
  { x : (A.obj n).Carrier // A.d n x = (A.obj (n + 1)).zero }

/-- Two `n`-cocycles are cohomologous if their difference is a coboundary
    (trivially equal in degree `0`). -/
def CohomRel (A : CochainComplex.{u}) : (n : Nat) → Cocycle A n → Cocycle A n → Prop
  | 0, x, y => x.val = y.val
  | n + 1, x, y => ∃ z : (A.obj n).Carrier,
      (A.obj (n + 1)).add x.val ((A.obj (n + 1)).neg y.val) = A.d n z

/-- The `n`-th cohomology group `H^n(A)` as the quotient of `n`-cocycles by coboundaries. -/
def Cohom (A : CochainComplex.{u}) (n : Nat) : Type u :=
  Quot (CohomRel A n)

/-- The cohomology class `[x] ∈ H^n(A)` of a cocycle `x ∈ Z^n(A)`. -/
def cohomMk {A : CochainComplex.{u}} {n : Nat} (x : Cocycle A n) : Cohom A n :=
  Quot.mk (CohomRel A n) x

/-- Map on cocycles induced by a cochain map `f : A → B`. -/
def cocycleMap {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat)
    (x : Cocycle A n) : Cocycle B n :=
  ⟨f.map n x.val,
   Eq.trans (f.comm_d n x.val).symm
     (Eq.trans (congrArg (f.map (n + 1)) x.property) (f.map_zero (n + 1)))⟩

/-- Map on cohomology `H^n(f) : H^n(A) → H^n(B)` induced by a cochain map `f : A → B`. -/
def cohomMap {A B : CochainComplex.{u}} (f : CochainMap A B) (n : Nat) :
    Cohom A n → Cohom B n :=
  Quot.lift (fun x => cohomMk (cocycleMap f n x)) (fun x y h => by
    apply Quot.sound
    cases n with
    | zero => exact congrArg (f.map 0) h
    | succ m =>
      rcases h with ⟨z, hz⟩
      refine ⟨f.map m z, ?_⟩
      show (B.obj (m + 1)).add (f.map (m + 1) x.val) ((B.obj (m + 1)).neg (f.map (m + 1) y.val)) =
        B.d m (f.map m z)
      rw [← f.map_neg, ← f.map_add, hz, f.comm_d])

/-- A graded family of commuting double complexes with a bigraded wedge product,
    modeling the Čech–Dolbeault bicomplex `K_p^{r,s} = Č^r(U, A^{p,s})`. -/
structure BigradedDGA where
  obj : Nat → Nat → Nat → AbGrp.{u}
  dh : {p r s : Nat} → (obj p r s).Carrier → (obj p (r + 1) s).Carrier
  dv : {p r s : Nat} → (obj p r s).Carrier → (obj p r (s + 1)).Carrier
  dh_add : ∀ {p r s} x y, dh (p := p) (r := r) (s := s) ((obj p r s).add x y) =
    (obj p (r + 1) s).add (dh x) (dh y)
  dh_zero : ∀ {p r s}, dh (p := p) (r := r) (s := s) (obj p r s).zero = (obj p (r + 1) s).zero
  dh_neg : ∀ {p r s} x, dh (p := p) (r := r) (s := s) ((obj p r s).neg x) =
    (obj p (r + 1) s).neg (dh x)
  dh_sq : ∀ {p r s} x, dh (p := p) (r := r + 1) (s := s) (dh x) = (obj p (r + 2) s).zero
  dv_add : ∀ {p r s} x y, dv (p := p) (r := r) (s := s) ((obj p r s).add x y) =
    (obj p r (s + 1)).add (dv x) (dv y)
  dv_zero : ∀ {p r s}, dv (p := p) (r := r) (s := s) (obj p r s).zero = (obj p r (s + 1)).zero
  dv_neg : ∀ {p r s} x, dv (p := p) (r := r) (s := s) ((obj p r s).neg x) =
    (obj p r (s + 1)).neg (dv x)
  dv_sq : ∀ {p r s} x, dv (p := p) (r := r) (s := s + 1) (dv x) = (obj p r (s + 2)).zero
  dh_dv : ∀ {p r s} (x : (obj p r s).Carrier), dv (dh x) = dh (dv x)
  cup : {p₁ p₂ r₁ r₂ s₁ s₂ : Nat} →
    (obj p₁ r₁ s₁).Carrier → (obj p₂ r₂ s₂).Carrier →
    (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).Carrier
  cup_add_left : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} a₁ a₂ (b : (obj p₂ r₂ s₂).Carrier),
    cup ((obj p₁ r₁ s₁).add a₁ a₂) b =
      (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).add (cup a₁ b) (cup a₂ b)
  cup_add_right : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier) b₁ b₂,
    cup a ((obj p₂ r₂ s₂).add b₁ b₂) =
      (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).add (cup a b₁) (cup a b₂)
  cup_zero_left : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (b : (obj p₂ r₂ s₂).Carrier),
    cup (obj p₁ r₁ s₁).zero b = (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).zero
  cup_zero_right : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier),
    cup a (obj p₂ r₂ s₂).zero = (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).zero
  cup_neg_left : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier) (b : (obj p₂ r₂ s₂).Carrier),
    cup ((obj p₁ r₁ s₁).neg a) b = (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).neg (cup a b)
  cup_neg_right : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier) (b : (obj p₂ r₂ s₂).Carrier),
    cup a ((obj p₂ r₂ s₂).neg b) = (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂)).neg (cup a b)
  dh_cup : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier) (b : (obj p₂ r₂ s₂).Carrier),
    dh (cup a b) =
      (obj (p₁ + p₂) (r₁ + r₂ + 1) (s₁ + s₂)).add
        (Nat.add_right_comm r₁ 1 r₂ ▸ cup (r₁ := r₁ + 1) (r₂ := r₂) (dh a) b)
        (signAct r₁ (cup (r₁ := r₁) (r₂ := r₂ + 1) a (dh b)))
  dv_cup : ∀ {p₁ p₂ r₁ r₂ s₁ s₂} (a : (obj p₁ r₁ s₁).Carrier) (b : (obj p₂ r₂ s₂).Carrier),
    dv (cup a b) =
      (obj (p₁ + p₂) (r₁ + r₂) (s₁ + s₂ + 1)).add
        (Nat.add_right_comm s₁ 1 s₂ ▸ cup (s₁ := s₁ + 1) (s₂ := s₂) (dv a) b)
        (signAct s₁ (cup (s₁ := s₁) (s₂ := s₂ + 1) a (dv b)))

/-- Finite sum `f 0 + f 1 + ... + f m` in an abelian group. -/
def abSum {A : AbGrp.{u}} : (m : Nat) → (Nat → A.Carrier) → A.Carrier
  | 0, f => f 0
  | m + 1, f => A.add (abSum m f) (f (m + 1))

/-- Transport along bidegree equalities in a `BigradedDGA`. -/
def castB (B : BigradedDGA.{u}) {p r₁ r₂ s₁ s₂ : Nat}
    (hr : r₁ = r₂) (hs : s₁ = s₂) (x : (B.obj p r₁ s₁).Carrier) :
    (B.obj p r₂ s₂).Carrier :=
  hr ▸ hs ▸ x

/-- Degree-`n` total cochains `Tot^n(B_p) = ∏_{r+s=n} B_p^{r,s}`. -/
def TotObj (B : BigradedDGA.{u}) (p n : Nat) : Type u :=
  (r s : Nat) → r + s = n → (B.obj p r s).Carrier

/-- Abelian group structure on `Tot^n(B_p)`. -/
def totAbGrp (B : BigradedDGA.{u}) (p n : Nat) : AbGrp.{u} where
  Carrier := TotObj B p n
  zero := fun r s _ => (B.obj p r s).zero
  add x y := fun r s h => (B.obj p r s).add (x r s h) (y r s h)
  neg x := fun r s h => (B.obj p r s).neg (x r s h)
  add_assoc x y z := funext fun r => funext fun s => funext fun h =>
    (B.obj p r s).add_assoc (x r s h) (y r s h) (z r s h)
  zero_add x := funext fun r => funext fun s => funext fun h =>
    (B.obj p r s).zero_add (x r s h)
  add_zero x := funext fun r => funext fun s => funext fun h =>
    (B.obj p r s).add_zero (x r s h)
  add_comm x y := funext fun r => funext fun s => funext fun h =>
    (B.obj p r s).add_comm (x r s h) (y r s h)
  add_left_neg x := funext fun r => funext fun s => funext fun h =>
    (B.obj p r s).add_left_neg (x r s h)

/-- The total differential `d_Tot(x)_{r,s} = δ(x_{r-1,s}) + (-1)^r ∂̄(x_{r,s-1})`. -/
def totD (B : BigradedDGA.{u}) (p n : Nat) (x : TotObj B p n) : TotObj B p (n + 1) :=
  fun r s h =>
    let hPart : (B.obj p r s).Carrier :=
      match r with
      | 0 => (B.obj p 0 s).zero
      | r' + 1 =>
        have h' : r' + s = n := Nat.succ.inj (by omega)
        B.dh (x r' s h')
    let vPart : (B.obj p r s).Carrier :=
      match s with
      | 0 => (B.obj p r 0).zero
      | s' + 1 =>
        have h' : r + s' = n := Nat.succ.inj (by omega)
        signAct r (B.dv (x r s' h'))
    (B.obj p r s).add hPart vPart

/-- The Koszul-signed total cup-wedge product on `Tot(B)`. -/
def totCup (B : BigradedDGA.{u}) {p₁ p₂ n₁ n₂ : Nat}
    (x : TotObj B p₁ n₁) (y : TotObj B p₂ n₂) : TotObj B (p₁ + p₂) (n₁ + n₂) :=
  fun r s h =>
    abSum (A := B.obj (p₁ + p₂) r s) r (fun r₁ =>
      if hcond : r₁ ≤ r ∧ r₁ ≤ n₁ ∧ n₁ - r₁ ≤ s then
        let r₂ := r - r₁
        let s₁ := n₁ - r₁
        let s₂ := s - s₁
        have h1 : r₁ + s₁ = n₁ := by omega
        have h2 : r₂ + s₂ = n₂ := by omega
        have hr : r₁ + r₂ = r := by omega
        have hs : s₁ + s₂ = s := by omega
        signAct (s₁ * r₂) (castB B hr hs (B.cup (x r₁ s₁ h1) (y r₂ s₂ h2)))
      else
        (B.obj (p₁ + p₂) r s).zero)

/-- Horizontal Čech edge `ker(∂̄) ⊆ B_p^{r, 0}` (modeling `Č^r(U, Ω^p)`). -/
def CechEdgeObj (B : BigradedDGA.{u}) (p r : Nat) : Type u :=
  { x : (B.obj p r 0).Carrier // B.dv x = (B.obj p r 1).zero }

/-- Abelian group structure on `CechEdgeObj B p r`. -/
def cechEdgeAbGrp (B : BigradedDGA.{u}) (p r : Nat) : AbGrp.{u} where
  Carrier := CechEdgeObj B p r
  zero := ⟨(B.obj p r 0).zero, B.dv_zero⟩
  add x y := ⟨(B.obj p r 0).add x.val y.val, by
    rw [B.dv_add, x.property, y.property, (B.obj p r 1).add_zero]⟩
  neg x := ⟨(B.obj p r 0).neg x.val, by
    rw [B.dv_neg, x.property]
    have h := (B.obj p r 1).add_left_neg (B.obj p r 1).zero
    rw [(B.obj p r 1).add_zero] at h
    exact h⟩
  add_assoc x y z := Subtype.ext ((B.obj p r 0).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((B.obj p r 0).zero_add x.val)
  add_zero x := Subtype.ext ((B.obj p r 0).add_zero x.val)
  add_comm x y := Subtype.ext ((B.obj p r 0).add_comm x.val y.val)
  add_left_neg x := Subtype.ext ((B.obj p r 0).add_left_neg x.val)

/-- Horizontal Čech edge cochain complex `Č^•(U, Ω^p)`. -/
def cechEdgeComplex (B : BigradedDGA.{u}) (p : Nat) : CochainComplex.{u} where
  obj := cechEdgeAbGrp B p
  d r x := ⟨B.dh x.val, by rw [B.dh_dv, x.property, B.dh_zero]⟩
  d_add r x y := Subtype.ext (B.dh_add x.val y.val)
  d_zero r := Subtype.ext B.dh_zero
  d_neg r x := Subtype.ext (B.dh_neg x.val)
  d_sq r x := Subtype.ext (B.dh_sq x.val)

/-- Čech wedge pairing on `cechEdgeComplex B`. -/
def cechEdgePairing (B : BigradedDGA.{u}) (p₁ p₂ : Nat) :
    CochainPairing (cechEdgeComplex B p₁) (cechEdgeComplex B p₂)
      (cechEdgeComplex B (p₁ + p₂)) where
  cup {r₁ r₂} a b := ⟨B.cup a.val b.val, by
    rw [B.dv_cup, a.property, b.property, B.cup_zero_left, B.cup_zero_right]
    have h0 : signAct (A := B.obj (p₁ + p₂) (r₁ + r₂) 1) 0
        (B.obj (p₁ + p₂) (r₁ + r₂) 1).zero = (B.obj (p₁ + p₂) (r₁ + r₂) 1).zero := rfl
    rw [h0, (B.obj (p₁ + p₂) (r₁ + r₂) 1).add_zero]⟩
  cup_add_left a₁ a₂ b := Subtype.ext (B.cup_add_left a₁.val a₂.val b.val)
  cup_add_right a b₁ b₂ := Subtype.ext (B.cup_add_right a.val b₁.val b₂.val)
  cup_zero_left b := Subtype.ext (B.cup_zero_left b.val)
  cup_zero_right a := Subtype.ext (B.cup_zero_right a.val)
  cup_neg_left a b := Subtype.ext (B.cup_neg_left a.val b.val)
  cup_neg_right a b := Subtype.ext (B.cup_neg_right a.val b.val)
  leibniz {r₁ r₂} a b := by
    apply Subtype.ext
    have h := B.dh_cup a.val b.val
    have hcast : ∀ (n m : Nat) (e : n = m) (x : CechEdgeObj B (p₁ + p₂) n),
        (e ▸ x).val = e ▸ x.val := by
      intro n m e x; cases e; rfl
    have hsign : ∀ (k : Nat) (x : CechEdgeObj B (p₁ + p₂) (r₁ + r₂ + 1)),
        (signAct (A := cechEdgeAbGrp B (p₁ + p₂) (r₁ + r₂ + 1)) k x).val =
          signAct (A := B.obj (p₁ + p₂) (r₁ + r₂ + 1) 0) k x.val := by
      intro k x
      unfold signAct
      cases k % 2 <;> rfl
    exact Eq.trans h
      (congr (congrArg (B.obj (p₁ + p₂) (r₁ + r₂ + 1) 0).add
        (hcast _ _ (Nat.add_right_comm r₁ 1 r₂) ⟨B.cup (B.dh a.val) b.val, _⟩).symm)
        (hsign r₁ ⟨B.cup a.val (B.dh b.val), _⟩).symm)

/-- Vertical Dolbeault edge `ker(δ) ⊆ B_p^{0, s}` (modeling global Dolbeault forms `A^{p, s}(X)`). -/
def DolbEdgeObj (B : BigradedDGA.{u}) (p s : Nat) : Type u :=
  { x : (B.obj p 0 s).Carrier // B.dh x = (B.obj p 1 s).zero }

/-- Abelian group structure on `DolbEdgeObj B p s`. -/
def dolbEdgeAbGrp (B : BigradedDGA.{u}) (p s : Nat) : AbGrp.{u} where
  Carrier := DolbEdgeObj B p s
  zero := ⟨(B.obj p 0 s).zero, B.dh_zero⟩
  add x y := ⟨(B.obj p 0 s).add x.val y.val, by
    rw [B.dh_add, x.property, y.property, (B.obj p 1 s).add_zero]⟩
  neg x := ⟨(B.obj p 0 s).neg x.val, by
    rw [B.dh_neg, x.property]
    have h := (B.obj p 1 s).add_left_neg (B.obj p 1 s).zero
    rw [(B.obj p 1 s).add_zero] at h
    exact h⟩
  add_assoc x y z := Subtype.ext ((B.obj p 0 s).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((B.obj p 0 s).zero_add x.val)
  add_zero x := Subtype.ext ((B.obj p 0 s).add_zero x.val)
  add_comm x y := Subtype.ext ((B.obj p 0 s).add_comm x.val y.val)
  add_left_neg x := Subtype.ext ((B.obj p 0 s).add_left_neg x.val)

/-- Vertical Dolbeault edge cochain complex `A^{p, •}(X)`. -/
def dolbEdgeComplex (B : BigradedDGA.{u}) (p : Nat) : CochainComplex.{u} where
  obj := dolbEdgeAbGrp B p
  d s x := ⟨B.dv x.val, by rw [← B.dh_dv, x.property, B.dv_zero]⟩
  d_add s x y := Subtype.ext (B.dv_add x.val y.val)
  d_zero s := Subtype.ext B.dv_zero
  d_neg s x := Subtype.ext (B.dv_neg x.val)
  d_sq s x := Subtype.ext (B.dv_sq x.val)

/-- Dolbeault wedge pairing on `dolbEdgeComplex B`. -/
def dolbEdgePairing (B : BigradedDGA.{u}) (p₁ p₂ : Nat) :
    CochainPairing (dolbEdgeComplex B p₁) (dolbEdgeComplex B p₂)
      (dolbEdgeComplex B (p₁ + p₂)) where
  cup {s₁ s₂} a b := ⟨B.cup a.val b.val, by
    rw [B.dh_cup, a.property, b.property, B.cup_zero_left, B.cup_zero_right]
    have h0 : signAct (A := B.obj (p₁ + p₂) 1 (s₁ + s₂)) 0
        (B.obj (p₁ + p₂) 1 (s₁ + s₂)).zero = (B.obj (p₁ + p₂) 1 (s₁ + s₂)).zero := rfl
    rw [h0, (B.obj (p₁ + p₂) 1 (s₁ + s₂)).add_zero]⟩
  cup_add_left a₁ a₂ b := Subtype.ext (B.cup_add_left a₁.val a₂.val b.val)
  cup_add_right a b₁ b₂ := Subtype.ext (B.cup_add_right a.val b₁.val b₂.val)
  cup_zero_left b := Subtype.ext (B.cup_zero_left b.val)
  cup_zero_right a := Subtype.ext (B.cup_zero_right a.val)
  cup_neg_left a b := Subtype.ext (B.cup_neg_left a.val b.val)
  cup_neg_right a b := Subtype.ext (B.cup_neg_right a.val b.val)
  leibniz {s₁ s₂} a b := by
    apply Subtype.ext
    have h := B.dv_cup a.val b.val
    have hcast : ∀ (n m : Nat) (e : n = m) (x : DolbEdgeObj B (p₁ + p₂) n),
        (e ▸ x).val = e ▸ x.val := by
      intro n m e x; cases e; rfl
    have hsign : ∀ (k : Nat) (x : DolbEdgeObj B (p₁ + p₂) (s₁ + s₂ + 1)),
        (signAct (A := dolbEdgeAbGrp B (p₁ + p₂) (s₁ + s₂ + 1)) k x).val =
          signAct (A := B.obj (p₁ + p₂) 0 (s₁ + s₂ + 1)) k x.val := by
      intro k x
      unfold signAct
      cases k % 2 <;> rfl
    exact Eq.trans h
      (congr (congrArg (B.obj (p₁ + p₂) 0 (s₁ + s₂ + 1)).add
        (hcast _ _ (Nat.add_right_comm s₁ 1 s₂) ⟨B.cup (B.dv a.val) b.val, _⟩).symm)
        (hsign s₁ ⟨B.cup a.val (B.dv b.val), _⟩).symm)

/-- Underlying degreewise inclusion `CechEdgeObj B p n → TotObj B p n` into `(n, 0)`. -/
def cechInclFn (B : BigradedDGA.{u}) (p n : Nat) (x : CechEdgeObj B p n) : TotObj B p n :=
  fun r s h =>
    if hs : s = 0 then
      have hr : n = r := by omega
      castB B hr hs.symm x.val
    else
      (B.obj p r s).zero

/-- Underlying degreewise inclusion `DolbEdgeObj B p n → TotObj B p n` into `(0, n)`. -/
def dolbInclFn (B : BigradedDGA.{u}) (p n : Nat) (x : DolbEdgeObj B p n) : TotObj B p n :=
  fun r s h =>
    if hr : r = 0 then
      have hs : n = s := by omega
      castB B hr.symm hs x.val
    else
      (B.obj p r s).zero

/-- Main theorem (MO 345056):
    1. **Categorical / resolution wedge product & naturality**: Every cochain pairing
       `μ : A × B → C` induces a well-defined cohomology pairing
       `cupH : H^{q₁}(A) × H^{q₂}(B) → H^{q₁+q₂}(C)` agreeing with `μ` on cocycles, and any
       triple of cochain maps intertwining `μ` and `μ'` commutes with the induced cohomology
       pairings (yielding zig-zag compatibility between Čech and Dolbeault wedge products).
    2. **Čech–Dolbeault double complex & multiplicative edge inclusions**: For any
       `BigradedDGA B`:
       - `totD B p` is an additive differential with `d_Tot² = 0`;
       - `totCup B` is bilinear and satisfies the graded Leibniz rule for `totD B`;
       - `cechInclFn B p` and `dolbInclFn B p` are additive cochain maps into `(totAbGrp B p, totD B p)`
         intertwining `cechEdgePairing B` and `dolbEdgePairing B` with `totCup B`. -/
theorem main :
    (∀ (A B C : CochainComplex.{u}) (μ : CochainPairing A B C),
      ∃ cupH : ∀ {q₁ q₂ : Nat}, Cohom A q₁ → Cohom B q₂ → Cohom C (q₁ + q₂),
        (∀ {q₁ q₂} (a : Cocycle A q₁) (b : Cocycle B q₂),
          ∃ hc : C.d (q₁ + q₂) (μ.cup a.val b.val) = (C.obj (q₁ + q₂ + 1)).zero,
            cupH (cohomMk a) (cohomMk b) = cohomMk ⟨μ.cup a.val b.val, hc⟩) ∧
        (∀ (A' B' C' : CochainComplex.{u}) (μ' : CochainPairing A' B' C')
          (cupH' : ∀ {q₁ q₂ : Nat}, Cohom A' q₁ → Cohom B' q₂ → Cohom C' (q₁ + q₂)),
          (∀ {q₁ q₂} (a' : Cocycle A' q₁) (b' : Cocycle B' q₂),
            ∃ hc' : C'.d (q₁ + q₂) (μ'.cup a'.val b'.val) = (C'.obj (q₁ + q₂ + 1)).zero,
              cupH' (cohomMk a') (cohomMk b') = cohomMk ⟨μ'.cup a'.val b'.val, hc'⟩) →
          ∀ (f : CochainMap A A') (g : CochainMap B B') (h : CochainMap C C'),
            (∀ {q₁ q₂} a b, h.map (q₁ + q₂) (μ.cup a b) = μ'.cup (f.map q₁ a) (g.map q₂ b)) →
            ∀ {q₁ q₂} (α : Cohom A q₁) (β : Cohom B q₂),
              cohomMap h (q₁ + q₂) (cupH α β) =
                cupH' (cohomMap f q₁ α) (cohomMap g q₂ β))) ∧
    (∀ (B : BigradedDGA.{u}),
      (∀ p n x y, totD B p n ((totAbGrp B p n).add x y) =
          (totAbGrp B p (n + 1)).add (totD B p n x) (totD B p n y)) ∧
      (∀ p n, totD B p n (totAbGrp B p n).zero = (totAbGrp B p (n + 1)).zero) ∧
      (∀ p n x, totD B p n ((totAbGrp B p n).neg x) =
          (totAbGrp B p (n + 1)).neg (totD B p n x)) ∧
      (∀ p n x, totD B p (n + 1) (totD B p n x) = (totAbGrp B p (n + 2)).zero) ∧
      (∀ p₁ p₂ n₁ n₂ (a : TotObj B p₁ n₁) (b : TotObj B p₂ n₂),
        totD B (p₁ + p₂) (n₁ + n₂) (totCup B a b) =
          (totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)).add
            (Nat.add_right_comm n₁ 1 n₂ ▸ totCup B (n₁ := n₁ + 1) (n₂ := n₂) (totD B p₁ n₁ a) b)
            (signAct (A := totAbGrp B (p₁ + p₂) (n₁ + n₂ + 1)) n₁
              (totCup B (n₁ := n₁) (n₂ := n₂ + 1) a (totD B p₂ n₂ b)))) ∧
      (∀ p n (x : CechEdgeObj B p n),
        cechInclFn B p (n + 1) ((cechEdgeComplex B p).d n x) =
          totD B p n (cechInclFn B p n x)) ∧
      (∀ p₁ p₂ q₁ q₂ (a : CechEdgeObj B p₁ q₁) (b : CechEdgeObj B p₂ q₂),
        cechInclFn B (p₁ + p₂) (q₁ + q₂) ((cechEdgePairing B p₁ p₂).cup a b) =
          totCup B (cechInclFn B p₁ q₁ a) (cechInclFn B p₂ q₂ b)) ∧
      (∀ p n (x : DolbEdgeObj B p n),
        dolbInclFn B p (n + 1) ((dolbEdgeComplex B p).d n x) =
          totD B p n (dolbInclFn B p n x)) ∧
      (∀ p₁ p₂ q₁ q₂ (a : DolbEdgeObj B p₁ q₁) (b : DolbEdgeObj B p₂ q₂),
        dolbInclFn B (p₁ + p₂) (q₁ + q₂) ((dolbEdgePairing B p₁ p₂).cup a b) =
          totCup B (dolbInclFn B p₁ q₁ a) (dolbInclFn B p₂ q₂ b))) := by
  sorry

end OMA.S_mo_345056
