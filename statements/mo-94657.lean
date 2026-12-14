import Mathlib.Logic.Basic

/-!
# MathOverflow 94657: Weil-Kostant Integrality Result as Stated by Brylinski

We formalize Brylinski's Theorem 2.2.15 (Weil-Kostant integrality) via the Deligne
complex `K^• = (C* --dlog--> A^1)` and the Čech-de Rham / exponential diagram on a good
open cover `cov`:

1. **Čech-de Rham Factorization & Well-Definedness**:
   For any closed 2-form `K` on a good cover, choosing local 1-form primitives `alpha_i`
   (`d1 alpha_i = K`) and local 0-form primitives `f_{ij}` (`d0 f_{ij} = alpha_j - alpha_i`)
   produces a locally constant Čech 2-cocycle `c_{ijk}` representing `[K] in H^2(cov, C)`.
   Its class is independent of `(alpha, f)` up to a `C`-coboundary, and the connecting
   cocycle `g_{ij} g_{jk} g_{ik}^{-1}` (with `g_{ij} = exp(f_{ij})`) equals `exp(c_{ijk})`.
2. **Exactness of `0 -> Z(1) -> C --exp--> C* -> 1` on `H^2`**:
   A `C`-valued Čech 2-cocycle `c` is cohomologous to a `Z(1)`-valued 2-cocycle **iff**
   `exp ∘ c` is a multiplicative `C*`-valued 2-coboundary.
3. **Weil-Kostant Integrality Equivalence (Brylinski Theorem 2.2.15)**:
   A closed 2-form `K` is the curvature of a line bundle with connection `(g_{ij}, alpha_i)`
   (`g_{ij} g_{jk} = g_{ik}`, `dlog g_{ij} = alpha_j - alpha_i`, `d1 alpha_i = K`)
   **iff** its Čech-de Rham class `[K]` lies in `im(H^2(cov, Z(1)) -> H^2(cov, C))`
   **iff** its exponential image `exp_*([K])` is trivial in `H^2(cov, C*)`.
4. **Gauge / Flat Line Bundle Classification by `H^1(cov, C*)`**:
   Any two line bundles with connection having the same curvature `K` differ (after a local
   gauge transformation) by a locally constant `C*`-valued Čech 1-cocycle.
5. **Concrete Integral vs. Non-Integral Witnesses on `S^2` (`∂Δ^3`)**:
   Under `0 -> Z --(·2)--> Z --(mod 2)--> Z/2 -> 0` on the 4-face triangulation of `S^2`,
   the period-2 cocycle is integral and trivial in `H^2(S^2, Z/2)`, whereas the period-1
   cocycle is neither cohomologous to any `2Z`-cocycle nor a `Z/2`-coboundary.
-/

namespace OMA.S_mo_94657

/-- Elementary abelian group structure (written additively). -/
structure AbGrp (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_neg : ∀ a : A, add a (neg a) = zero

/-- Subtraction `a - b = a + (-b)` in an abelian group. -/
def sub {A : Type} (gA : AbGrp A) (a b : A) : A :=
  gA.add a (gA.neg b)

/-- A Čech nerve / simplicial 2-skeleton specifying triple overlaps `ov3` and quadruple
overlaps `ov4`. -/
structure CechCover (I : Type) where
  ov3 : I → I → I → Prop
  ov4 : I → I → I → I → Prop
  ov4_faces : ∀ i j k l : I, ov4 i j k l →
    ov3 j k l ∧ ov3 i k l ∧ ov3 i j l ∧ ov3 i j k

/-- An `A`-valued Čech 1-cocycle on `cov`. -/
def IsCech1Cocycle {A : Type} (gA : AbGrp A) {I : Type} (cov : CechCover I)
    (z : I → I → A) : Prop :=
  ∀ i j k : I, cov.ov3 i j k → gA.add (z i j) (z j k) = z i k

/-- An `A`-valued Čech 2-cocycle on `cov`:
`c j k l + c i j l = c i k l + c i j k` on all quadruple overlaps. -/
def IsCech2Cocycle {A : Type} (gA : AbGrp A) {I : Type} (cov : CechCover I)
    (c : I → I → I → A) : Prop :=
  ∀ i j k l : I, cov.ov4 i j k l →
    gA.add (c j k l) (c i j l) = gA.add (c i k l) (c i j k)

/-- `c` is an `A`-valued Čech 2-coboundary on `cov`:
`c i j k = b i j + b j k - b i k` on all triple overlaps. -/
def IsCech2Coboundary {A : Type} (gA : AbGrp A) {I : Type} (cov : CechCover I)
    (c : I → I → I → A) : Prop :=
  ∃ b : I → I → A, ∀ i j k : I, cov.ov3 i j k →
    c i j k = sub gA (gA.add (b i j) (b j k)) (b i k)

/-- Two `A`-valued Čech 2-cocycles are cohomologous iff their difference is a 2-coboundary. -/
def Cohomologous2 {A : Type} (gA : AbGrp A) {I : Type} (cov : CechCover I)
    (c1 c2 : I → I → I → A) : Prop :=
  IsCech2Coboundary gA cov (fun i j k => sub gA (c1 i j k) (c2 i j k))

/-- Short exact sequence `0 -> Z1 --incl--> C --exp--> CStar -> 0` of abelian groups
(modeling `0 -> Z(1) -> C --exp--> C* -> 1`, with `CStar` written additively via `AbGrp`). -/
structure ExpExactSeq (Z1 C CStar : Type) (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar) where
  incl : Z1 → C
  incl_add : ∀ a b : Z1, incl (gZ.add a b) = gC.add (incl a) (incl b)
  incl_inj : ∀ a b : Z1, incl a = incl b → a = b
  exp : C → CStar
  exp_zero : exp gC.zero = gCS.zero
  exp_add : ∀ a b : C, exp (gC.add a b) = gCS.add (exp a) (exp b)
  exp_surj : ∀ u : CStar, ∃ x : C, exp x = u
  ker_exact : ∀ x : C, exp x = gCS.zero ↔ ∃ n : Z1, x = incl n

/-- Good-cover Čech-de Rham & Deligne complex setup modeling `0 -> C* -> (C* --dlog--> A^1) -> A^2_cl[-1] -> 0`. -/
structure WeilKostantSetup (Z1 C CStar A0 A1 A2 FuncStar : Type)
    (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar) where
  seq : ExpExactSeq Z1 C CStar gZ gC gCS
  -- de Rham differentials and Poincaré lemma on contractible opens
  d0 : A0 → A1
  d0_add : ∀ f g : A0, d0 (gA0.add f g) = gA1.add (d0 f) (d0 g)
  d1 : A1 → A2
  d1_add : ∀ α β : A1, d1 (gA1.add α β) = gA2.add (d1 α) (d1 β)
  d1_d0 : ∀ f : A0, d1 (d0 f) = gA2.zero
  poincare1 : ∀ α : A1, d1 α = gA2.zero → ∃ f : A0, d0 f = α
  -- Locally constant functions `C -> A0` and `CStar -> FuncStar`
  constA0 : C → A0
  constA0_add : ∀ a b : C, constA0 (gC.add a b) = gA0.add (constA0 a) (constA0 b)
  constA0_inj : ∀ a b : C, constA0 a = constA0 b → a = b
  ker_d0 : ∀ f : A0, d0 f = gA1.zero ↔ ∃ c : C, f = constA0 c
  constStar : CStar → FuncStar
  constStar_add : ∀ u v : CStar, constStar (gCS.add u v) = gFS.add (constStar u) (constStar v)
  constStar_inj : ∀ u v : CStar, constStar u = constStar v → u = v
  -- Exponential and logarithmic derivative on local functions
  expFunc : A0 → FuncStar
  expFunc_add : ∀ f g : A0, expFunc (gA0.add f g) = gFS.add (expFunc f) (expFunc g)
  expFunc_const : ∀ c : C, expFunc (constA0 c) = constStar (seq.exp c)
  expFunc_surj : ∀ g : FuncStar, ∃ f : A0, expFunc f = g
  dlog : FuncStar → A1
  dlog_add : ∀ g h : FuncStar, dlog (gFS.add g h) = gA1.add (dlog g) (dlog h)
  dlog_expFunc : ∀ f : A0, dlog (expFunc f) = d0 f
  ker_dlog : ∀ g : FuncStar, dlog g = gA1.zero ↔ ∃ u : CStar, g = constStar u

/-- Čech-de Rham primitive data `(alpha_i, f_{ij}, c_{ijk})` for a closed 2-form `K` on `cov`. -/
structure CechDeRhamDatum {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) where
  alpha : I → A1
  d_alpha : ∀ i : I, S.d1 (alpha i) = K
  f : I → I → A0
  d_f : ∀ i j : I, S.d0 (f i j) = sub gA1 (alpha j) (alpha i)
  c : I → I → I → C
  const_c : ∀ i j k : I, cov.ov3 i j k →
    S.constA0 (c i j k) = sub gA0 (gA0.add (f i j) (f j k)) (f i k)

/-- A line bundle with connection `(g_{ij}, alpha_i)` (Deligne 1-cocycle in `H^1(cov, K^•)`)
whose curvature is `K`. -/
structure LineBundleWithConnection {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) where
  g : I → I → FuncStar
  alpha : I → A1
  cocycle : ∀ i j k : I, cov.ov3 i j k → gFS.add (g i j) (g j k) = g i k
  conn_compat : ∀ i j : I, S.dlog (g i j) = sub gA1 (alpha j) (alpha i)
  curv_eq : ∀ i : I, S.d1 (alpha i) = K

/-- Additive abelian group on `Int`. -/
def intAbGrp : AbGrp Int where
  zero := 0
  add a b := a + b
  neg a := -a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg

/-- `Z/2` abelian group on `Bool`. -/
def boolAbGrp : AbGrp Bool where
  zero := false
  add := xor
  neg a := a
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl

/-- Concrete short exact sequence `0 -> Z --(·2)--> Z --(mod 2)--> Z/2 -> 0`
modeling `0 -> Z(1) -> C --exp--> C* -> 1`. -/
def mod2ExpSeq : ExpExactSeq Int Int Bool intAbGrp intAbGrp boolAbGrp where
  incl n := 2 * n
  incl_add a b := by dsimp [intAbGrp]; omega
  incl_inj a b h := by omega
  exp x := decide (x % 2 ≠ 0)
  exp_zero := rfl
  exp_add a b := by
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hab : (a + b) % 2 = 0 := by omega
      simp [intAbGrp, boolAbGrp, ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [intAbGrp, boolAbGrp, ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [intAbGrp, boolAbGrp, ha, hb, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [intAbGrp, boolAbGrp, ha, hb, hab]
  exp_surj u := by
    cases u
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  ker_exact x := by
    constructor
    · intro h
      have h0 : x % 2 = 0 := by
        by_cases hm : x % 2 = 0
        · exact hm
        · simp [boolAbGrp, hm] at h
      exact ⟨x / 2, by omega⟩
    · rintro ⟨n, rfl⟩
      have hm : (2 * n) % 2 = 0 := by omega
      simp [boolAbGrp, hm]

/-- The 4 ordered triangles of the boundary of a tetrahedron `∂Δ^3 ≅ S^2`. -/
def s2FaceBool (i j k : Fin 4) : Bool :=
  (i.1 == 0 && j.1 == 1 && k.1 == 2) ||
  (i.1 == 0 && j.1 == 1 && k.1 == 3) ||
  (i.1 == 0 && j.1 == 2 && k.1 == 3) ||
  (i.1 == 1 && j.1 == 2 && k.1 == 3)

/-- Čech cover of `S^2 = ∂Δ^3` with 4 open stars (no quadruple overlap). -/
def s2Cover : CechCover (Fin 4) where
  ov3 i j k := s2FaceBool i j k = true
  ov4 _ _ _ _ := False
  ov4_faces _ _ _ _ h := False.elim h

/-- Period-2 (integral) 2-cocycle on `S^2`: `2` on `(0, 1, 2)`, `0` elsewhere. -/
def s2IntegralCocycle (i j k : Fin 4) : Int :=
  if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 2 else 0

/-- Period-1 (non-integral) 2-cocycle on `S^2`: `1` on `(0, 1, 2)`, `0` elsewhere. -/
def s2NonIntegralCocycle (i j k : Fin 4) : Int :=
  if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 1 else 0

/--
**Main Theorem (MO 94657 — Weil-Kostant / Brylinski Theorem 2.2.15)**:
1. **Čech-de Rham Factorization & Independence of Primitives**:
   For any `CechDeRhamDatum` `D` of `K`:
   - `D.c` is a `C`-valued Čech 2-cocycle on `cov`.
   - Any two `CechDeRhamDatum`s `D1, D2` for the same closed 2-form `K` have cohomologous
     Čech-de Rham 2-cocycles (`Cohomologous2 gC cov D1.c D2.c`).
   - Setting `g i j = S.expFunc (D.f i j)`, the connecting failure
     `g i j + g j k - g i k` equals `S.constStar (S.seq.exp (D.c i j k))` on every `ov3 i j k`.
2. **Exactness of `Z(1) -> C --exp--> C*` on `H^2`**:
   For any `ExpExactSeq` and any `C`-valued Čech 2-cocycle `c`:
   `(∃ n : I -> I -> I -> Z1, IsCech2Cocycle gZ cov n ∧ Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k)))
     ↔ IsCech2Coboundary gCS cov (fun i j k => seq.exp (c i j k))`.
3. **Weil-Kostant Integrality Equivalence**:
   For any closed 2-form `K` with `CechDeRhamDatum` `D`:
   `Nonempty (LineBundleWithConnection S cov K)`
   `↔ (∃ n : I -> I -> I -> Z1, IsCech2Cocycle gZ cov n ∧ Cohomologous2 gC cov D.c (fun i j k => S.seq.incl (n i j k)))`
   `↔ IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k))`.
4. **Flat Line Bundle Classification (`H^1(cov, C*)`)**:
   For any two `LineBundleWithConnection`s `L1, L2` with the same curvature `K`, there exist
   local gauge 0-forms `h : I -> A0` and a locally constant `C*`-valued Čech 1-cocycle
   `z : I -> I -> CStar` such that `L2.alpha i = L1.alpha i + d0 (h i)` and
   `L2.g i j = L1.g i j + expFunc (h j - h i) + constStar (z i j)`.
5. **Concrete `S^2` (`∂Δ^3`) Witnesses**:
   Under `mod2ExpSeq` on `s2Cover`, `s2IntegralCocycle` is integral and its `exp`-image is
   a `Z/2`-coboundary, whereas `s2NonIntegralCocycle` is neither cohomologous to any
   `2Z`-valued cocycle nor a `Z/2`-coboundary after `exp`.
-/
theorem main :
    -- Part 1: Čech-de Rham cocycle property, independence of primitives, and exponential factorization
    (∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2)
        (D1 D2 : CechDeRhamDatum S cov K),
      IsCech2Cocycle gC cov D1.c ∧
      Cohomologous2 gC cov D1.c D2.c ∧
      (∀ i j k : I, cov.ov3 i j k →
        sub gFS (gFS.add (S.expFunc (D1.f i j)) (S.expFunc (D1.f j k))) (S.expFunc (D1.f i k)) =
          S.constStar (S.seq.exp (D1.c i j k)))) ∧
    -- Part 2: Exactness of 0 -> Z(1) -> C --exp--> C* -> 0 on H^2
    (∀ (Z1 C CStar : Type) (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (seq : ExpExactSeq Z1 C CStar gZ gC gCS)
        (I : Type) (cov : CechCover I) (c : I → I → I → C),
      IsCech2Cocycle gC cov c →
      ((∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k))) ↔
        IsCech2Coboundary gCS cov (fun i j k => seq.exp (c i j k)))) ∧
    -- Part 3: Weil-Kostant Integrality Equivalence (Brylinski Theorem 2.2.15)
    (∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K),
      (Nonempty (LineBundleWithConnection S cov K) ↔
        (∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov D.c (fun i j k => S.seq.incl (n i j k)))) ∧
      (Nonempty (LineBundleWithConnection S cov K) ↔
        IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k)))) ∧
    -- Part 4: Flat line bundle classification by H^1(cov, C*)
    (∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2)
        (L1 L2 : LineBundleWithConnection S cov K),
      ∃ (h : I → A0) (z : I → I → CStar),
        IsCech1Cocycle gCS cov z ∧
        (∀ i : I, L2.alpha i = gA1.add (L1.alpha i) (S.d0 (h i))) ∧
        (∀ i j : I, L2.g i j =
          gFS.add (L1.g i j) (gFS.add (S.expFunc (sub gA0 (h j) (h i))) (S.constStar (z i j))))) ∧
    -- Part 5: Concrete integral vs. non-integral witnesses on S^2 = ∂Δ^3
    ((∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
        IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) ∧
      IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) ∧
      ¬ IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) ∧
      ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
        IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k)))) := by
  sorry

end OMA.S_mo_94657
