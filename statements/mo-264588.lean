import Mathlib.Logic.Basic

/-!
# From 2-Cocycle to Classifying Map (MathOverflow 264588)

Formalization of the canonical constructions relating group 2-cocycles,
central extensions of simplicial groups, Barratt pseudo-cross-sections,
twisting functions, classifying maps to `Wbar A` and `K(A, 2)`,
principal bundle pullback isomorphisms, and the universal central extension
pairing with the Schur multiplier (Hopf formula).
-/

namespace OMA.S_mo_264588

/-- Abstract group structure on a type `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- Abstract abelian group structure on a type `A` (written additively). -/
structure AbGroupData (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_zero : ∀ a : A, add a zero = a
  neg_add : ∀ a : A, add (neg a) a = zero
  add_neg : ∀ a : A, add a (neg a) = zero
  add_comm : ∀ a b : A, add a b = add b a

/-- A group homomorphism `f : G -> H`. -/
def IsGroupHom {G H : Type} (gG : GroupData G) (gH : GroupData H) (f : G → H) : Prop :=
  f gG.one = gH.one ∧ ∀ x y : G, f (gG.mul x y) = gH.mul (f x) (f y)

/-- An abelian group homomorphism `f : A -> B`. -/
def IsAbHom {A B : Type} (gA : AbGroupData A) (gB : AbGroupData B) (f : A → B) : Prop :=
  f gA.zero = gB.zero ∧ ∀ x y : A, f (gA.add x y) = gB.add (f x) (f y)

/-- A simplicial set structure on a graded type family `Obj : Nat -> Type`. -/
structure SimplicialSetOn (Obj : Nat → Type) where
  face : (n : Nat) → Nat → Obj (n + 1) → Obj n
  deg : (n : Nat) → Nat → Obj n → Obj (n + 1)
  face_face : ∀ (n i j : Nat) (x : Obj (n + 2)),
    i ≤ j → j ≤ n + 1 →
    face n i (face (n + 1) (j + 1) x) = face n j (face (n + 1) i x)
  deg_deg : ∀ (n i j : Nat) (x : Obj n),
    i ≤ j → j ≤ n →
    deg (n + 1) (j + 1) (deg n i x) = deg (n + 1) i (deg n j x)
  face_deg_lt : ∀ (n i j : Nat) (x : Obj (n + 1)),
    i < j → j ≤ n + 1 →
    face (n + 1) i (deg (n + 1) j x) = deg n (j - 1) (face n i x)
  face_deg_eq : ∀ (n j : Nat) (x : Obj n),
    j ≤ n →
    face n j (deg n j x) = x
  face_deg_succ : ∀ (n j : Nat) (x : Obj n),
    j ≤ n →
    face n (j + 1) (deg n j x) = x
  face_deg_gt : ∀ (n i j : Nat) (x : Obj (n + 1)),
    j + 1 < i → i ≤ n + 2 →
    face (n + 1) i (deg (n + 1) j x) = deg n j (face n (i - 1) x)

/-- A simplicial map between two simplicial sets. -/
structure SimplicialMap {ObjX ObjY : Nat → Type}
    (X : SimplicialSetOn ObjX) (Y : SimplicialSetOn ObjY) where
  app : (n : Nat) → ObjX n → ObjY n
  comm_face : ∀ (n i : Nat) (x : ObjX (n + 1)),
    i ≤ n + 1 → app n (X.face n i x) = Y.face n i (app (n + 1) x)
  comm_deg : ∀ (n j : Nat) (x : ObjX n),
    j ≤ n → app (n + 1) (X.deg n j x) = Y.deg n j (app n x)

/-- A simplicial group: a simplicial set whose n-simplices carry group structures
    and whose face/degeneracy maps are group homomorphisms. -/
structure SimplicialGroup where
  Obj : Nat → Type
  sset : SimplicialSetOn Obj
  grp : (n : Nat) → GroupData (Obj n)
  face_hom : ∀ (n i : Nat), i ≤ n + 1 →
    IsGroupHom (grp (n + 1)) (grp n) (sset.face n i)
  deg_hom : ∀ (n j : Nat), j ≤ n →
    IsGroupHom (grp n) (grp (n + 1)) (sset.deg n j)

/-- A simplicial abelian group. -/
structure SimplicialAbGroup where
  Obj : Nat → Type
  sset : SimplicialSetOn Obj
  ab : (n : Nat) → AbGroupData (Obj n)
  face_hom : ∀ (n i : Nat), i ≤ n + 1 →
    IsAbHom (ab (n + 1)) (ab n) (sset.face n i)
  deg_hom : ∀ (n j : Nat), j ≤ n →
    IsAbHom (ab n) (ab (n + 1)) (sset.deg n j)

/-- An n-simplex of the bar construction `Wbar A` for a simplicial abelian group `A`:
    a finite tower `(a_{n-1}, ..., a_0)` with `a_k ∈ A.Obj k`. -/
def WbarTuple (A : SimplicialAbGroup) : Nat → Type
  | 0 => Unit
  | n + 1 => A.Obj n × WbarTuple A n

/-- Face maps on `WbarTuple A` (May, Simplicial Objects in Algebraic Topology, §21). -/
def wbarFace (A : SimplicialAbGroup) : (n : Nat) → Nat → WbarTuple A (n + 1) → WbarTuple A n
  | 0, _, _ => ()
  | _ + 1, 0, (_, rest) => rest
  | n + 1, 1, (a, (b, rest)) => ((A.ab n).add (A.sset.face n 0 a) b, rest)
  | n + 1, i + 2, (a, rest) => (A.sset.face n (i + 1) a, wbarFace A n (i + 1) rest)

/-- Degeneracy maps on `WbarTuple A`. -/
def wbarDeg (A : SimplicialAbGroup) : (n : Nat) → Nat → WbarTuple A n → WbarTuple A (n + 1)
  | 0, _, _ => ((A.ab 0).zero, ())
  | n + 1, 0, t => ((A.ab (n + 1)).zero, t)
  | n + 1, j + 1, (a, rest) => (A.sset.deg n j a, wbarDeg A n j rest)

/-- Central extension of simplicial groups `0 -> A -> E -> G -> 1`. -/
structure SimplicialCentralExt (A : SimplicialAbGroup) (E G : SimplicialGroup) where
  incl : (n : Nat) → A.Obj n → E.Obj n
  proj : (n : Nat) → E.Obj n → G.Obj n
  incl_hom : ∀ n, IsGroupHom ⟨(A.ab n).zero, (A.ab n).add, (A.ab n).neg,
    (A.ab n).add_assoc, (A.ab n).zero_add, (A.ab n).add_zero,
    (A.ab n).neg_add, (A.ab n).add_neg⟩ (E.grp n) (incl n)
  proj_hom : ∀ n, IsGroupHom (E.grp n) (G.grp n) (proj n)
  incl_inj : ∀ n a1 a2, incl n a1 = incl n a2 → a1 = a2
  incl_central : ∀ n a e,
    (E.grp n).mul (incl n a) e = (E.grp n).mul e (incl n a)
  exact_ker : ∀ n e, proj n e = (G.grp n).one ↔ ∃ a, incl n a = e
  proj_surj : ∀ n g, ∃ e, proj n e = g
  incl_face : ∀ n i, i ≤ n + 1 → ∀ a, E.sset.face n i (incl (n + 1) a) = incl n (A.sset.face n i a)
  incl_deg : ∀ n j, j ≤ n → ∀ a, E.sset.deg n j (incl n a) = incl (n + 1) (A.sset.deg n j a)
  proj_face : ∀ n i, i ≤ n + 1 → ∀ e, G.sset.face n i (proj (n + 1) e) = proj n (E.sset.face n i e)
  proj_deg : ∀ n j, j ≤ n → ∀ e, G.sset.deg n j (proj n e) = proj (n + 1) (E.sset.deg n j e)

/-- A Barratt pseudo-cross-section of `p : E -> G`: a normalized section commuting with
    all degeneracies and all face maps `d_i` for `i >= 1`. -/
structure PseudoCrossSection {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) where
  sec : (n : Nat) → G.Obj n → E.Obj n
  sec_proj : ∀ n g, ext.proj n (sec n g) = g
  sec_one : ∀ n, sec n (G.grp n).one = (E.grp n).one
  sec_face_succ : ∀ n i, i ≤ n → ∀ g,
    E.sset.face n (i + 1) (sec (n + 1) g) = sec n (G.sset.face n (i + 1) g)
  sec_deg : ∀ n j, j ≤ n → ∀ g,
    E.sset.deg n j (sec n g) = sec (n + 1) (G.sset.deg n j g)

/-- Twisting function condition for `tau : (n : Nat) -> G.Obj (n + 1) -> A.Obj n`. -/
def IsTwistingFunction (A : SimplicialAbGroup) (G : SimplicialGroup)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n) : Prop :=
  (∀ n (g : G.Obj (n + 2)),
    (A.ab n).add (A.sset.face n 0 (tau (n + 1) g)) (tau n (G.sset.face (n + 1) 0 g)) =
      tau n (G.sset.face (n + 1) 1 g)) ∧
  (∀ n i, i ≤ n → ∀ (g : G.Obj (n + 2)),
    A.sset.face n (i + 1) (tau (n + 1) g) = tau n (G.sset.face (n + 1) (i + 2) g)) ∧
  (∀ n (g : G.Obj (n + 1)),
    tau (n + 1) (G.sset.deg (n + 1) 0 g) = (A.ab (n + 1)).zero) ∧
  (∀ n j, j ≤ n → ∀ (g : G.Obj (n + 1)),
    tau (n + 1) (G.sset.deg (n + 1) (j + 1) g) = A.sset.deg n j (tau n g))

/-- Classifying map tower induced by a twisting function `tau`. -/
def twistingToWbar (A : SimplicialAbGroup) (G : SimplicialGroup)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n) :
    (n : Nat) → G.Obj n → WbarTuple A n
  | 0, _ => ()
  | n + 1, g => (tau n g, twistingToWbar A G tau n (G.sset.face n 0 g))

/-- Normalized group 2-cocycle `c : Pi -> Pi -> A`. -/
def IsNorm2Cocycle {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)
    (c : Pi → Pi → A) : Prop :=
  (∀ x : Pi, c gPi.one x = gA.zero ∧ c x gPi.one = gA.zero) ∧
  (∀ x y z : Pi,
    gA.add (c x y) (c (gPi.mul x y) z) = gA.add (c y z) (c x (gPi.mul y z)))

/-- Standard coboundary `delta b` of a normalized 1-cochain `b : Pi -> A`. -/
def groupCoboundary2 {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)
    (b : Pi → A) (x y : Pi) : A :=
  gA.add (b x) (gA.add (b y) (gA.neg (b (gPi.mul x y))))

/-- Carrier of the nerve `Wbar Pi` for a discrete group `Pi`: list of length `n`
    (represented as a tuple `(g_{n-1}, ..., g_0)`). -/
def NerveTuple (Pi : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => Pi × NerveTuple Pi n

/-- Face maps on the nerve `Wbar Pi`. -/
def nerveFace {Pi : Type} (gPi : GroupData Pi) : (n : Nat) → Nat → NerveTuple Pi (n + 1) → NerveTuple Pi n
  | 0, _, _ => ()
  | _ + 1, 0, (_, rest) => rest
  | _ + 1, 1, (g, (h, rest)) => (gPi.mul g h, rest)
  | n + 1, i + 2, (g, rest) => (g, nerveFace gPi n (i + 1) rest)

/-- Degeneracy maps on the nerve `Wbar Pi`. -/
def nerveDeg {Pi : Type} (gPi : GroupData Pi) : (n : Nat) → Nat → NerveTuple Pi n → NerveTuple Pi (n + 1)
  | _, 0, t => (gPi.one, t)
  | 0, _ + 1, _ => (gPi.one, ())
  | n + 1, j + 1, (g, rest) => (g, nerveDeg gPi n j rest)

/-- The `n`-simplices of `K(A, 2) = Z^2(Delta^n, A)`: functions on ordered triples
    `(i, j, k)` with `i < j < k <= n` satisfying the 2-cocycle condition. -/
structure KA2Simplex (A : Type) (gA : AbGroupData A) (n : Nat) where
  val : Nat → Nat → Nat → A
  norm_left : ∀ i j : Nat, val i i j = gA.zero
  norm_right : ∀ i j : Nat, val i j j = gA.zero
  cocycle : ∀ i j k l : Nat, i ≤ j → j ≤ k → k ≤ l → l ≤ n →
    gA.add (val j k l) (val i j l) = gA.add (val i k l) (val i j k)

/-- Ordered vertex map `deltaFaceMap i v` for face `d_i : Delta^{n-1} -> Delta^n`. -/
def deltaFaceMap (i v : Nat) : Nat :=
  if v < i then v else v + 1

/-- Ordered vertex map `deltaDegMap j v` for degeneracy `s_j : Delta^{n+1} -> Delta^n`. -/
def deltaDegMap (j v : Nat) : Nat :=
  if v ≤ j then v else v - 1

/-- Ordered cumulative group product along `NerveTuple Pi n` between indices `a < b <= n`,
    where `t = (g_0, ..., g_{n-1})` with `g_r` at 0-based position `r`. -/
def nerveSegment {Pi : Type} (gPi : GroupData Pi) :
    (n : Nat) → NerveTuple Pi n → Nat → Nat → Pi
  | 0, _, _, _ => gPi.one
  | n + 1, (g, rest), a, b =>
    if a == 0 then
      if b == 0 then gPi.one
      else gPi.mul g (nerveSegment gPi n rest 0 (b - 1))
    else
      nerveSegment gPi n rest (a - 1) (b - 1)

/-- Explicit classifying map `w_c : Wbar Pi -> K(A, 2)` associated to a normalized 2-cocycle `c`. -/
def cocycleToKA2Val {Pi A : Type} (gPi : GroupData Pi)
    (c : Pi → Pi → A) (n : Nat) (t : NerveTuple Pi n) (i j k : Nat) : A :=
  c (nerveSegment gPi n t i j) (nerveSegment gPi n t j k)

/-- Explicit 1-cochain `C^1(Delta^n, A)` induced by `b : Pi -> A` on `NerveTuple Pi n`. -/
def cochain1OnNerve {Pi A : Type} (gPi : GroupData Pi)
    (b : Pi → A) (n : Nat) (t : NerveTuple Pi n) (i j : Nat) : A :=
  b (nerveSegment gPi n t i j)

/-- Hopf Schur multiplier relation: for a presentation `1 -> R -> F -> G -> 1` (with `[F, F]`
    generated by commutators of `F`), any normalized 2-cocycle `c` on `G` pulled back along
    a section `s : G -> F` vanishes on `[F, R]` and depends only on `[c]` on `R ∩ [F, F]`. -/
structure GroupPresentation (F G : Type) (gF : GroupData F) (gG : GroupData G) where
  pi : F → G
  pi_hom : IsGroupHom gF gG pi
  pi_surj : ∀ g : G, ∃ f : F, pi f = g

/-- Section-induced evaluation of a 2-cocycle `c : G -> G -> A` on an element of `F`
    written as a product of commutators `[x_k, y_k]` in `F` lying in `ker(pi) = R`:
    on a single commutator `[x, y]`, the cocycle pairing is `c(pi x, pi y) - c(pi y, pi x)`
    when `pi x` and `pi y` commute in `G`, and more generally measures the defect of lifting. -/
def commutatorCocycleEval {F G A : Type} (gF : GroupData F) (gG : GroupData G) (gA : AbGroupData A)
    (pres : GroupPresentation F G gF gG) (c : G → G → A) (s : G → F)
    (hs : ∀ g, pres.pi (s g) = g) (x y : F) : A :=
  let gx := pres.pi x
  let gy := pres.pi y
  let _ := s
  let _ := hs
  gA.add (c gx gy) (gA.neg (c gy gx))

/-- Concrete finite non-trivial central extension witness: `Z/2 -> Z/4 -> Z/2`
    with `Z/2 = Bool` (additive mod 2) and `Z/4 = Fin 4`, classified by `c(true, true) = true`. -/
def z2Ab : AbGroupData Bool where
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add := by decide
  add_neg := by decide
  add_comm := by decide

def z2Grp : GroupData Bool where
  one := false
  mul := xor
  inv := fun b => b
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def z2Cocycle (x y : Bool) : Bool := x && y

/-- Main theorem: complete constructive correspondence from 2-cocycles and Barratt
    pseudo-cross-sections to classifying maps into `Wbar A` and `K(A, 2)`. -/
theorem main :
    -- Part 1: Every simplicial abelian group `A` yields a simplicial set `Wbar A`
    (∀ (A : SimplicialAbGroup),
      ∃ (WbarA : SimplicialSetOn (WbarTuple A)),
        (∀ n i, i ≤ n + 1 → ∀ t : WbarTuple A (n + 1),
          WbarA.face n i t = wbarFace A n i t) ∧
        (∀ n j, j ≤ n → ∀ t : WbarTuple A n,
          WbarA.deg n j t = wbarDeg A n j t)) ∧
    -- Part 2: Every Barratt pseudo-cross-section on `0 -> A -> E -> G -> 1` produces
    -- a twisting function `tau` and a genuine simplicial classifying map `w : G -> Wbar A`
    -- such that changing the pseudo-cross-section shifts `tau` by a coboundary
    (∀ (A : SimplicialAbGroup) (E G : SimplicialGroup)
        (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
        (WbarA : SimplicialSetOn (WbarTuple A))
        (hWbar : (∀ n i, i ≤ n + 1 → ∀ t : WbarTuple A (n + 1),
            WbarA.face n i t = wbarFace A n i t) ∧
          (∀ n j, j ≤ n → ∀ t : WbarTuple A n,
            WbarA.deg n j t = wbarDeg A n j t)),
      ∃ (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
        (w : SimplicialMap G.sset WbarA),
        IsTwistingFunction A G tau ∧
        (∀ n (g : G.Obj (n + 1)),
          ext.incl n (tau n g) =
            (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
              ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))) ∧
        (∀ n (g : G.Obj n),
          w.app n g = twistingToWbar A G tau n g)) ∧
    -- Part 3: The 2-cocycle `c_n(g, h) = s_n(g) s_n(h) s_n(gh)^{-1}` of a pseudo-cross-section
    -- satisfies `d_0(c_n(g, h)) = c_{n-1}(d_0 g, d_0 h) + tau_n(g) + tau_n(h) - tau_n(gh)`,
    -- and changing `pcs` to `pcs'` with `pcs'_n(g) = i_n(u_n(g)) * pcs_n(g)` shifts `tau` by
    -- `u_{n-1}(d_0 g) - d_0(u_n g)`
    (∀ (A : SimplicialAbGroup) (E G : SimplicialGroup)
        (ext : SimplicialCentralExt A E G) (pcs pcs' : PseudoCrossSection ext)
        (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
        (htau : ∀ n g, ext.incl n (tau n g) =
          (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
        (htau' : ∀ n g, ext.incl n (tau' n g) =
          (E.grp n).mul (pcs'.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs'.sec (n + 1) g)))),
      ∃ (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
        (u : (n : Nat) → G.Obj n → A.Obj n),
        (∀ n, IsNorm2Cocycle (G.grp n) (A.ab n) (c n)) ∧
        (∀ n g h,
          A.sset.face n 0 (c (n + 1) g h) =
            (A.ab n).add (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
              ((A.ab n).add (tau n ((G.grp (n + 1)).mul g h))
                ((A.ab n).add ((A.ab n).neg (tau n g)) ((A.ab n).neg (tau n h))))) ∧
        (∀ n g,
          ext.incl n (u n g) =
            (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g))) ∧
        (∀ n (g : G.Obj (n + 1)),
          (A.ab n).add (tau' n g) ((A.ab n).neg (tau n g)) =
            (A.ab n).add (u n (G.sset.face n 0 g))
              ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g))))) ∧
    -- Part 4: For any discrete group `Pi`, abelian group `A`, and normalized 2-cocycle `c`,
    -- `w_c : Wbar Pi -> K(A, 2)` is a genuine simplicial classifying map whose cohomology
    -- class `[w_c]` is invariant under shifting `c` by a 2-coboundary `delta b`
    (∀ (Pi A : Type) (gPi : GroupData Pi) (gA : AbGroupData A)
        (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c),
      ∃ (BPi : SimplicialSetOn (NerveTuple Pi))
        (KA2 : SimplicialSetOn (KA2Simplex A gA))
        (wc : SimplicialMap BPi KA2),
        (∀ n i, i ≤ n + 1 → ∀ t : NerveTuple Pi (n + 1),
          BPi.face n i t = nerveFace gPi n i t) ∧
        (∀ n j, j ≤ n → ∀ t : NerveTuple Pi n,
          BPi.deg n j t = nerveDeg gPi n j t) ∧
        (∀ n m (spx : KA2Simplex A gA (n + 1)) (i j k : Nat),
          m ≤ n + 1 → i < j → j < k → k ≤ n →
          (KA2.face n m spx).val i j k =
            spx.val (deltaFaceMap m i) (deltaFaceMap m j) (deltaFaceMap m k)) ∧
        (∀ n m (spx : KA2Simplex A gA n) (i j k : Nat),
          m ≤ n → i < j → j < k → k ≤ n + 1 →
          (KA2.deg n m spx).val i j k =
            spx.val (deltaDegMap m i) (deltaDegMap m j) (deltaDegMap m k)) ∧
        (∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
          (wc.app n t).val i j k = cocycleToKA2Val gPi c n t i j k) ∧
        (∀ (b : Pi → A), b gPi.one = gA.zero →
          ∃ wc' : SimplicialMap BPi KA2,
            ∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
              (wc'.app n t).val i j k =
                gA.add ((wc.app n t).val i j k)
                  (gA.add (cochain1OnNerve gPi b n t j k)
                    (gA.add (gA.neg (cochain1OnNerve gPi b n t i k))
                      (cochain1OnNerve gPi b n t i j))))) ∧
    -- Part 5: Universal central extension / Hopf pairing invariance and non-trivial `Z/2` witness
    ((∀ (F G A : Type) (gF : GroupData F) (gG : GroupData G) (gA : AbGroupData A)
        (pres : GroupPresentation F G gF gG) (s : G → F) (hs : ∀ g, pres.pi (s g) = g)
        (c : G → G → A) (b : G → A) (x y : F),
        gG.mul (pres.pi x) (pres.pi y) = gG.mul (pres.pi y) (pres.pi x) →
        commutatorCocycleEval gF gG gA pres
          (fun u v => gA.add (c u v) (groupCoboundary2 gG gA b u v)) s hs x y =
          commutatorCocycleEval gF gG gA pres c s hs x y) ∧
     (IsNorm2Cocycle z2Grp z2Ab z2Cocycle ∧
       ∀ b : Bool → Bool,
         (fun x y => xor (z2Cocycle x y) (groupCoboundary2 z2Grp z2Ab b x y)) ≠
           (fun _ _ => false))) := by
  sorry

end OMA.S_mo_264588
