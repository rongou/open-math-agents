import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Field.Basic

/-!
# MathOverflow 485321: Orbifold Structure of $\overline{\mathcal{M}}_{0,n} / S_n$

We formalize the orbifold structure of the symmetric-group quotient
$\overline{\mathcal{M}}_{0,n} / S_n$ over an arbitrary field $K$:

1. **Projective line, $\mathrm{PGL}_2(K)$, and faithfulness of $\operatorname{Aut}(C) \hookrightarrow S_n$**:
   Sharp 3-transitivity and rigidity of $\mathrm{PGL}_2(K)$ on $\mathbb{P}^1(K)$;
   for every stable $n$-pointed genus-$0$ nodal curve $C \in \overline{\mathcal{M}}_{0,n}(K)$,
   the permutation representation $\operatorname{Aut}(C) \to S_n$ is injective,
   identifying the orbifold isotropy group $G_C \subset S_n$ with $\operatorname{Aut}(C)$
   as a subgroup of the dual-tree automorphism group; moreover, on the smooth stratum
   $\mathcal{M}_{0,n}(K)$, no nontrivial $\sigma \in G_p$ fixes $\ge 3$ markings
   (so for $n \ge 5$, no transposition lies in $G_p$, witnessing the non-combinatorial
   obstruction to realizing arbitrary subgroups of $S_n$).

2. **Ineffective orbifold at $n = 4$ vs. effective orbifold for $n \ge 5$**:
   For $n = 4$, the Klein four-group $V_4 \triangleleft S_4$ lies in $G_p$ for every
   smooth $4$-pointed curve $p \in \mathcal{M}_{0,4}(K)$ and acts trivially on both
   the cross-ratio and the $1$-dimensional orbifold tangent space $T_{[p]}\mathcal{M}_{0,4}(K)$;
   for every $n \ge 5$ over any field of characteristic $0$, there exists a smooth
   $n$-pointed curve with trivial isotropy $G_p = \{1\}$.

3. **Smooth stratum orbit-size constraints & octahedral realization**:
   Every finite subgroup $H \le G_p$ on $\mathcal{M}_{0,n}(K)$ satisfies the fixed-point
   bound $\sum_{h \in H \setminus \{1\}} |\mathrm{Fix}(h)| \le 2(|H| - 1)$, and
   over any field $K$ with $\operatorname{char}(K) \ne 2$ and $\sqrt{-1} \in K$,
   the octahedral group of order $24$ is realized as a smooth isotropy subgroup on
   $\mathcal{M}_{0,6}(K)$.

4. **Boundary strata, Euler dimension formula, tree-center dichotomy, and wreath isotropy**:
   Every stable $n$-pointed dual tree satisfies $\sum_v (\deg(v) - 3) + |E| = n - 3$
   and admits a canonical automorphism-invariant center (a single vertex or a single edge);
   on the boundary $\overline{\mathcal{M}}_{0,n} \setminus \mathcal{M}_{0,n}$, every
   transposition $(i\, j)$ ($n \ge 4$) IS realized as an isotropy element, and for
   every $k \ge 2$ there exists a boundary curve in $\overline{\mathcal{M}}_{0,2k}$ whose
   isotropy group contains $C_2^k$ of order $2^k$.

5. **Exact local orbifold tangent representation $T_{[C]}\overline{\mathcal{M}}_{0,n}(K)$**:
   The Knudsen–Schlessinger deformation space (smooth component variations modulo
   $\mathfrak{pgl}_2(K)$ direct sum node-smoothing lines $T_{q'}C_{v'} \otimes T_{q''}C_{v''}$)
   carries a well-defined $K$-linear functorial action of $\operatorname{Aut}(C)$ of
   dimension $n - 3$, exhibiting both:
   - a **complex reflection** (eigenvalue $-1$ of multiplicity $1$ on the node-smoothing
     line, $+1$ on the codimension-$1$ complement) for the transposition $(0\,1)$ on a
     $3$-pointed boundary bubble ($n \ge 5$), and
   - a **genuine non-reflection quotient singularity** (a $2$-dimensional $(-1)$-eigenspace)
     for the involution $(2\,3)(4\,5)$ on $\mathcal{M}_{0,6}(K)$ ($\operatorname{char}(K) \ne 2, 3$).
-/

namespace OMA.S_mo_485321

universe u

/-- Characteristic-zero condition on a field `K`. -/
def HasCharZero (K : Type u) [Field K] : Prop :=
  ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0

/-- The projective line `ℙ¹(K) = K ∪ {∞}`, where `some z` is `[z : 1]` and `none` is `∞`. -/
abbrev ProjLine (K : Type u) := Option K

/-- An invertible `2 × 2` matrix representing an element of `PGL₂(K)`. -/
structure Mobius (K : Type u) [Field K] where
  a : K
  b : K
  c : K
  d : K
  det_ne : a * d - b * c ≠ 0

/-- The identity Möbius transformation. -/
def mobiusId {K : Type u} [Field K] : Mobius K where
  a := 1
  b := 0
  c := 0
  d := 1
  det_ne := by simp

/-- Composition (matrix multiplication) of Möbius transformations. -/
def mobiusMul {K : Type u} [Field K] (g h : Mobius K) : Mobius K where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_ne := by
    have hdet :
        (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
        (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
        (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by
      have p1 : (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) =
          g.a * g.c * h.a * h.b + g.a * g.d * h.a * h.d +
          g.b * g.c * h.b * h.c + g.b * g.d * h.c * h.d := by
        simp only [add_mul, mul_add, mul_assoc]
        have s1 : g.a * (h.a * (g.c * h.b)) = g.a * (g.c * (h.a * h.b)) := by
          rw [mul_left_comm h.a g.c h.b]
        have s2 : g.b * (h.c * (g.c * h.b)) = g.b * (g.c * (h.b * h.c)) := by
          rw [mul_left_comm h.c g.c h.b, mul_comm h.c h.b]
        have s3 : g.a * (h.a * (g.d * h.d)) = g.a * (g.d * (h.a * h.d)) := by
          rw [mul_left_comm h.a g.d h.d]
        have s4 : g.b * (h.c * (g.d * h.d)) = g.b * (g.d * (h.c * h.d)) := by
          rw [mul_left_comm h.c g.d h.d]
        rw [s1, s2, s3, s4]
        simp only [add_assoc, add_left_comm]
      have p2 : (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
          g.a * g.c * h.a * h.b + g.a * g.d * h.b * h.c +
          g.b * g.c * h.a * h.d + g.b * g.d * h.c * h.d := by
        simp only [add_mul, mul_add, mul_assoc]
        have s1 : g.a * (h.b * (g.c * h.a)) = g.a * (g.c * (h.a * h.b)) := by
          rw [mul_left_comm h.b g.c h.a, mul_comm h.b h.a]
        have s2 : g.b * (h.d * (g.c * h.a)) = g.b * (g.c * (h.a * h.d)) := by
          rw [mul_left_comm h.d g.c h.a, mul_comm h.d h.a]
        have s3 : g.a * (h.b * (g.d * h.c)) = g.a * (g.d * (h.b * h.c)) := by
          rw [mul_left_comm h.b g.d h.c]
        have s4 : g.b * (h.d * (g.d * h.c)) = g.b * (g.d * (h.c * h.d)) := by
          rw [mul_left_comm h.d g.d h.c, mul_comm h.d h.c]
        rw [s1, s2, s3, s4]
        simp only [add_assoc, add_left_comm]
      have p3 : (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) =
          g.a * g.d * h.a * h.d + -(g.a * g.d * h.b * h.c) +
          (-(g.b * g.c * h.a * h.d) + g.b * g.c * h.b * h.c) := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            neg_add, neg_neg]
        simp only [mul_assoc]
      rw [p1, p2, p3]
      have hcancel : ∀ x1 x2 x3 x4 x5 x6 : K,
          (x1 + x2 + x3 + x4) - (x1 + x5 + x6 + x4) = x2 + -x5 + (-x6 + x3) := by
        intro x1 x2 x3 x4 x5 x6
        simp only [sub_eq_add_neg, neg_add, add_assoc]
        rw [add_left_comm x1 x2, add_left_comm x1 x3, add_left_comm x1 x4, add_neg_cancel_left]
        rw [add_left_comm x4 (-x5), add_left_comm x4 (-x6), add_neg_cancel, add_zero]
        simp only [add_left_comm, add_comm]
      exact hcancel _ _ _ _ _ _
    rw [hdet]
    exact mul_ne_zero g.det_ne h.det_ne

/-- Projective equivalence in `PGL₂(K) = GL₂(K) / Kˣ`. -/
def MobiusEquiv {K : Type u} [Field K] (g h : Mobius K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ h.a = t * g.a ∧ h.b = t * g.b ∧ h.c = t * g.c ∧ h.d = t * g.d

/-- Action of a Möbius transformation on `ℙ¹(K)`. -/
def mobiusAct {K : Type u} [Field K] [DecidableEq K] (g : Mobius K) :
    ProjLine K → ProjLine K
  | some z =>
      if g.c * z + g.d = 0 then none
      else some ((g.a * z + g.b) / (g.c * z + g.d))
  | none =>
      if g.c = 0 then none
      else some (g.a / g.c)

/-- Exact differential `dg_p : T_p ℙ¹(K) → T_{g(p)} ℙ¹(K)` in the standard affine atlas
`{U₀ = 𝔸¹_z, U_∞ = 𝔸¹_w}` with transition `w = 1/z`. -/
def mobiusDeriv {K : Type u} [Field K] [DecidableEq K] (g : Mobius K) :
    ProjLine K → K
  | some z =>
      if g.c * z + g.d = 0 then -(g.c * g.c) / (g.a * g.d - g.b * g.c)
      else (g.a * g.d - g.b * g.c) / ((g.c * z + g.d) * (g.c * z + g.d))
  | none =>
      if g.c = 0 then (g.a * g.d - g.b * g.c) / (g.a * g.a)
      else -(g.a * g.d - g.b * g.c) / (g.c * g.c)

/-- A smooth `n`-pointed genus-0 curve over `K`: an `n`-tuple of pairwise distinct
points on `ℙ¹(K)`. -/
structure SmoothConfig (K : Type u) (n : ℕ) where
  pts : Fin n → ProjLine K
  inj : Function.Injective pts

/-- The isotropy subgroup `G_p ⊂ S_n` of `[p] ∈ ℳ_{0,n}(K)`: permutations realized
by an element of `PGL₂(K)`. -/
def InSmoothIsotropy {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ g : Mobius K, ∀ i : Fin n, mobiusAct g (p.pts i) = p.pts (σ i)

/-- The cross-ratio `λ(p₀, p₁, p₂, p₃) ∈ K \ {0, 1}` of a smooth `4`-pointed curve,
defined as the image of `p₃` under the unique Möbius map sending `(p₀, p₁, p₂) ↦ (0, 1, ∞)`. -/
def crossRatio {K : Type u} [Field K] [DecidableEq K] (p : SmoothConfig K 4) : K :=
  match p.pts 0, p.pts 1, p.pts 2, p.pts 3 with
  | some z0, some z1, some z2, some z3 => ((z3 - z0) * (z1 - z2)) / ((z3 - z2) * (z1 - z0))
  | none,    some z1, some z2, some z3 => (z1 - z2) / (z3 - z2)
  | some z0, none,    some z2, some z3 => (z3 - z0) / (z3 - z2)
  | some z0, some z1, none,    some z3 => (z3 - z0) / (z1 - z0)
  | some z0, some z1, some z2, none    => (z1 - z2) / (z1 - z0)
  | _,       _,       _,       _       => 0

/-- Graph adjacency on the dual graph of a nodal curve. -/
def DualAdj {m : ℕ} (end0 end1 : Fin m → Fin (m + 1)) (u v : Fin (m + 1)) : Prop :=
  ∃ e : Fin m, (end0 e = u ∧ end1 e = v) ∨ (end0 e = v ∧ end1 e = u)

/-- Reachability (connectedness relation) in a finite dual graph. -/
inductive DualReach {m : ℕ} (end0 end1 : Fin m → Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → Prop
  | refl (u : Fin (m + 1)) : DualReach end0 end1 u u
  | step {u v w : Fin (m + 1)} :
      DualReach end0 end1 u v → DualAdj end0 end1 v w → DualReach end0 end1 u w

/-- A stable `n`-pointed genus-0 nodal curve over `K` (a point of `M̄_{0,n}(K)`),
presented via its dual tree (`numEdges + 1` smooth `ℙ¹` components, `numEdges` nodes,
`n` marked points) and the distinct positions of all special points on each component. -/
structure StableCurve (K : Type u) (n : ℕ) where
  numEdges : ℕ
  end0 : Fin numEdges → Fin (numEdges + 1)
  end1 : Fin numEdges → Fin (numEdges + 1)
  no_loop : ∀ e : Fin numEdges, end0 e ≠ end1 e
  connected : ∀ u v : Fin (numEdges + 1), DualReach end0 end1 u v
  markVert : Fin n → Fin (numEdges + 1)
  markPos : Fin n → ProjLine K
  nodePos0 : Fin numEdges → ProjLine K
  nodePos1 : Fin numEdges → ProjLine K
  mark_disj : ∀ i j : Fin n, markVert i = markVert j → markPos i = markPos j → i = j
  node0_disj : ∀ e1 e2 : Fin numEdges, end0 e1 = end0 e2 → nodePos0 e1 = nodePos0 e2 → e1 = e2
  node1_disj : ∀ e1 e2 : Fin numEdges, end1 e1 = end1 e2 → nodePos1 e1 = nodePos1 e2 → e1 = e2
  node01_disj : ∀ e1 e2 : Fin numEdges, end0 e1 = end1 e2 → nodePos0 e1 ≠ nodePos1 e2
  mark_node0_disj : ∀ i : Fin n, ∀ e : Fin numEdges, markVert i = end0 e → markPos i ≠ nodePos0 e
  mark_node1_disj : ∀ i : Fin n, ∀ e : Fin numEdges, markVert i = end1 e → markPos i ≠ nodePos1 e
  stable : ∀ v : Fin (numEdges + 1),
    ((List.finRange n).countP (fun i => decide (markVert i = v)) +
     (List.finRange numEdges).countP (fun e => decide (end0 e = v)) +
     (List.finRange numEdges).countP (fun e => decide (end1 e = v))) ≥ 3

/-- Valence (number of special points: markings + incident half-edges) of component `v`. -/
def compValence {K : Type u} {n : ℕ} (C : StableCurve K n) (v : Fin (C.numEdges + 1)) : ℕ :=
  (List.finRange n).countP (fun i => decide (C.markVert i = v)) +
  (List.finRange C.numEdges).countP (fun e => decide (C.end0 e = v)) +
  (List.finRange C.numEdges).countP (fun e => decide (C.end1 e = v))

/-- An automorphism of a stable `n`-pointed genus-0 curve `C ∈ M̄_{0,n}(K)`,
consisting of a dual-tree automorphism and compatible Möbius maps on every component. -/
structure StableCurveAut {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) where
  perm : Equiv.Perm (Fin n)
  vertPerm : Equiv.Perm (Fin (C.numEdges + 1))
  edgePerm : Equiv.Perm (Fin C.numEdges)
  edgeFlip : Fin C.numEdges → Bool
  compMap : Fin (C.numEdges + 1) → Mobius K
  mark_vert_compat : ∀ i : Fin n, C.markVert (perm i) = vertPerm (C.markVert i)
  mark_pos_compat : ∀ i : Fin n,
    mobiusAct (compMap (C.markVert i)) (C.markPos i) = C.markPos (perm i)
  edge_compat : ∀ e : Fin C.numEdges,
    match edgeFlip e with
    | false =>
        C.end0 (edgePerm e) = vertPerm (C.end0 e) ∧
        C.end1 (edgePerm e) = vertPerm (C.end1 e) ∧
        mobiusAct (compMap (C.end0 e)) (C.nodePos0 e) = C.nodePos0 (edgePerm e) ∧
        mobiusAct (compMap (C.end1 e)) (C.nodePos1 e) = C.nodePos1 (edgePerm e)
    | true =>
        C.end0 (edgePerm e) = vertPerm (C.end1 e) ∧
        C.end1 (edgePerm e) = vertPerm (C.end0 e) ∧
        mobiusAct (compMap (C.end0 e)) (C.nodePos0 e) = C.nodePos1 (edgePerm e) ∧
        mobiusAct (compMap (C.end1 e)) (C.nodePos1 e) = C.nodePos0 (edgePerm e)

/-- Equivalence of two automorphisms of `C` (equality in `Aut(C)`). -/
def StableCurveAutEquiv {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {C : StableCurve K n} (φ ψ : StableCurveAut C) : Prop :=
  φ.perm = ψ.perm ∧ φ.vertPerm = ψ.vertPerm ∧ φ.edgePerm = ψ.edgePerm ∧
  φ.edgeFlip = ψ.edgeFlip ∧ ∀ v : Fin (C.numEdges + 1), MobiusEquiv (φ.compMap v) (ψ.compMap v)

/-- The identity automorphism of `C`. -/
def stableCurveAutId {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) : StableCurveAut C where
  perm := Equiv.refl _
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := fun _ => mobiusId
  mark_vert_compat := fun _ => rfl
  mark_pos_compat := fun i => by
    cases h : C.markPos i <;> simp [mobiusAct, mobiusId, h]
  edge_compat := fun e => by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · cases h : C.nodePos0 e <;> simp [mobiusAct, mobiusId, h]
    · cases h : C.nodePos1 e <;> simp [mobiusAct, mobiusId, h]

/-- Composition of automorphisms of `C`. -/
def stableCurveAutComp {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {C : StableCurve K n} (ψ φ : StableCurveAut C) : StableCurveAut C :=
  let hcomp : ∀ (g h : Mobius K) (p : ProjLine K),
      mobiusAct (mobiusMul g h) p = mobiusAct g (mobiusAct h p) := fun g h p => by
    cases p with
    | none =>
      simp only [mobiusAct, mobiusMul]
      by_cases hc : h.c = 0
      · have hha : h.a ≠ 0 := by intro ha; apply h.det_ne; rw [ha, hc]; simp
        simp only [hc, ↓reduceIte, mul_zero, add_zero]
        by_cases hgc0 : g.c = 0
        · simp [hgc0]
        · simp [hgc0, hha, mul_div_mul_right _ _ hha]
      · simp only [hc, ↓reduceIte]
        have h1 : g.c * (h.a / h.c) + g.d = (g.c * h.a + g.d * h.c) / h.c := by
          rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
        have h2 : g.a * (h.a / h.c) + g.b = (g.a * h.a + g.b * h.c) / h.c := by
          rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
        simp only [h1, h2]
        by_cases hnum : g.c * h.a + g.d * h.c = 0
        · simp [hnum]
        · simp [hnum, hc, div_div_div_cancel_right₀ hc]
    | some z =>
      simp only [mobiusAct, mobiusMul]
      have hden : (g.c * h.a + g.d * h.c) * z + (g.c * h.b + g.d * h.d) =
          g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) := by
        simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
      have hnum : (g.a * h.a + g.b * h.c) * z + (g.a * h.b + g.b * h.d) =
          g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d) := by
        simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
      simp only [hden, hnum]
      by_cases hhz : h.c * z + h.d = 0
      · have hha : h.a * z + h.b ≠ 0 := by
          intro hab; apply h.det_ne
          have e1 : h.a * h.d - h.b * h.c =
              h.a * (h.c * z + h.d) - h.c * (h.a * z + h.b) := by
            rw [mul_add, mul_add, mul_left_comm h.c h.a z, mul_comm h.c h.b,
                sub_eq_add_neg, sub_eq_add_neg, neg_add,
                add_comm (h.a * (h.c * z)), add_assoc, add_neg_cancel_left]
          rw [e1, hhz, hab]; simp
        simp only [hhz, ↓reduceIte, mul_zero, add_zero]
        by_cases hgc : g.c = 0
        · simp [hgc]
        · simp [hgc, hha, mul_div_mul_right _ _ hha]
      · simp only [hhz, ↓reduceIte]
        have h1 : g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d =
            (g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d)) / (h.c * z + h.d) := by
          rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
        have h2 : g.a * ((h.a * z + h.b) / (h.c * z + h.d)) + g.b =
            (g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d)) / (h.c * z + h.d) := by
          rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
        simp only [h1, h2]
        by_cases hgd : g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) = 0
        · simp [hgd]
        · simp [hgd, hhz, div_div_div_cancel_right₀ hhz]
  { perm := φ.perm.trans ψ.perm
    vertPerm := φ.vertPerm.trans ψ.vertPerm
    edgePerm := φ.edgePerm.trans ψ.edgePerm
    edgeFlip := fun e => xor (φ.edgeFlip e) (ψ.edgeFlip (φ.edgePerm e))
    compMap := fun v => mobiusMul (ψ.compMap (φ.vertPerm v)) (φ.compMap v)
    mark_vert_compat := fun i => by
      show C.markVert (ψ.perm (φ.perm i)) = ψ.vertPerm (φ.vertPerm (C.markVert i))
      rw [ψ.mark_vert_compat, φ.mark_vert_compat]
    mark_pos_compat := fun i => by
      rw [hcomp, φ.mark_pos_compat i, ← φ.mark_vert_compat i, ψ.mark_pos_compat (φ.perm i)]
      rfl
    edge_compat := fun e => by
      have hφ := φ.edge_compat e
      have hψ := ψ.edge_compat (φ.edgePerm e)
      cases hfe : φ.edgeFlip e <;> cases hge : ψ.edgeFlip (φ.edgePerm e) <;>
        simp only [hfe, hge, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] at hφ hψ ⊢
      · rcases hφ with ⟨h1, h2, h3, h4⟩
        rcases hψ with ⟨k1, k2, k3, k4⟩
        refine ⟨by show C.end0 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end0 e)); rw [k1, h1],
                by show C.end1 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end1 e)); rw [k2, h2],
                ?_, ?_⟩
        · rw [hcomp, h3, ← h1, k3]; rfl
        · rw [hcomp, h4, ← h2, k4]; rfl
      · rcases hφ with ⟨h1, h2, h3, h4⟩
        rcases hψ with ⟨k1, k2, k3, k4⟩
        refine ⟨by show C.end0 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end1 e)); rw [k1, h2],
                by show C.end1 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end0 e)); rw [k2, h1],
                ?_, ?_⟩
        · rw [hcomp, h3, ← h1, k3]; rfl
        · rw [hcomp, h4, ← h2, k4]; rfl
      · rcases hφ with ⟨h1, h2, h3, h4⟩
        rcases hψ with ⟨k1, k2, k3, k4⟩
        refine ⟨by show C.end0 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end1 e)); rw [k1, h1],
                by show C.end1 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end0 e)); rw [k2, h2],
                ?_, ?_⟩
        · rw [hcomp, h3, ← h2, k4]; rfl
        · rw [hcomp, h4, ← h1, k3]; rfl
      · rcases hφ with ⟨h1, h2, h3, h4⟩
        rcases hψ with ⟨k1, k2, k3, k4⟩
        refine ⟨by show C.end0 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end0 e)); rw [k1, h2],
                by show C.end1 (ψ.edgePerm (φ.edgePerm e)) = ψ.vertPerm (φ.vertPerm (C.end1 e)); rw [k2, h1],
                ?_, ?_⟩
        · rw [hcomp, h3, ← h2, k4]; rfl
        · rw [hcomp, h4, ← h1, k3]; rfl }

/-- The orbifold isotropy subgroup `G_C ⊂ S_n` of `[C] ∈ M̄_{0,n}(K)`. -/
def InCurveIsotropy {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ φ : StableCurveAut C, φ.perm = σ

/-- Evaluation of an infinitesimal Möbius vector field `(α, β, γ) ∈ 𝔭𝔤𝔩₂(K)` at `p ∈ ℙ¹(K)`
in the standard affine atlas `{U₀, U_∞}`. -/
def pgl2Eval {K : Type u} [Field K] (α β γ : K) : ProjLine K → K
  | some z => α + β * z + γ * (z * z)
  | none   => -γ

/-- Pre-tangent vector of a stable curve `C`: first-order variations of all markings
and node endpoints on every component, plus node-smoothing parameters `t_e ∈ K`. -/
structure PreTangent (K : Type u) {n : ℕ} (C : StableCurve K n) where
  dMark : Fin n → K
  dNode0 : Fin C.numEdges → K
  dNode1 : Fin C.numEdges → K
  smooth : Fin C.numEdges → K

/-- Pointwise addition of pre-tangent vectors. -/
def preTangentAdd {K : Type u} [Field K] {n : ℕ} {C : StableCurve K n}
    (u v : PreTangent K C) : PreTangent K C where
  dMark := fun i => u.dMark i + v.dMark i
  dNode0 := fun e => u.dNode0 e + v.dNode0 e
  dNode1 := fun e => u.dNode1 e + v.dNode1 e
  smooth := fun e => u.smooth e + v.smooth e

/-- Pointwise scalar multiplication of pre-tangent vectors. -/
def preTangentSmul {K : Type u} [Field K] {n : ℕ} {C : StableCurve K n}
    (c : K) (u : PreTangent K C) : PreTangent K C where
  dMark := fun i => c * u.dMark i
  dNode0 := fun e => c * u.dNode0 e
  dNode1 := fun e => c * u.dNode1 e
  smooth := fun e => c * u.smooth e

/-- Gauge equivalence modulo the `3(numEdges + 1)`-dimensional subspace of
componentwise infinitesimal Möbius vector fields `⊕_v 𝔭𝔤𝔩₂(K)`. -/
def GaugeEquiv {K : Type u} [Field K] {n : ℕ} (C : StableCurve K n)
    (u v : PreTangent K C) : Prop :=
  ∃ X : Fin (C.numEdges + 1) → K × K × K,
    (∀ i : Fin n,
      u.dMark i - v.dMark i =
        let t := X (C.markVert i); pgl2Eval t.1 t.2.1 t.2.2 (C.markPos i)) ∧
    (∀ e : Fin C.numEdges,
      u.dNode0 e - v.dNode0 e =
        let t := X (C.end0 e); pgl2Eval t.1 t.2.1 t.2.2 (C.nodePos0 e)) ∧
    (∀ e : Fin C.numEdges,
      u.dNode1 e - v.dNode1 e =
        let t := X (C.end1 e); pgl2Eval t.1 t.2.1 t.2.2 (C.nodePos1 e)) ∧
    (∀ e : Fin C.numEdges, u.smooth e = v.smooth e)

/-- The exact Knudsen–Schlessinger differential pushforward of a pre-tangent vector
under an automorphism `φ ∈ Aut(C)`. -/
def preTangentPush {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {C : StableCurve K n} (φ : StableCurveAut C) (u : PreTangent K C) : PreTangent K C where
  dMark := fun i =>
    let j := φ.perm.symm i
    mobiusDeriv (φ.compMap (C.markVert j)) (C.markPos j) * u.dMark j
  dNode0 := fun e =>
    let e' := φ.edgePerm.symm e
    if φ.edgeFlip e' then
      mobiusDeriv (φ.compMap (C.end1 e')) (C.nodePos1 e') * u.dNode1 e'
    else
      mobiusDeriv (φ.compMap (C.end0 e')) (C.nodePos0 e') * u.dNode0 e'
  dNode1 := fun e =>
    let e' := φ.edgePerm.symm e
    if φ.edgeFlip e' then
      mobiusDeriv (φ.compMap (C.end0 e')) (C.nodePos0 e') * u.dNode0 e'
    else
      mobiusDeriv (φ.compMap (C.end1 e')) (C.nodePos1 e') * u.dNode1 e'
  smooth := fun e =>
    let e' := φ.edgePerm.symm e
    mobiusDeriv (φ.compMap (C.end0 e')) (C.nodePos0 e') *
    mobiusDeriv (φ.compMap (C.end1 e')) (C.nodePos1 e') * u.smooth e'

/-- Embed a smooth `n`-pointed configuration (`n ≥ 3`) as a `0`-edge stable curve. -/
def smoothAsStable {K : Type u} {n : ℕ} (hn : 3 ≤ n) (p : SmoothConfig K n) :
    StableCurve K n where
  numEdges := 0
  end0 := fun e => Fin.elim0 e
  end1 := fun e => Fin.elim0 e
  no_loop := fun e => Fin.elim0 e
  connected := fun u v => by
    have hu : u = 0 := Fin.ext (by omega)
    have hv : v = 0 := Fin.ext (by omega)
    rw [hu, hv]; exact DualReach.refl 0
  markVert := fun _ => 0
  markPos := p.pts
  nodePos0 := fun e => Fin.elim0 e
  nodePos1 := fun e => Fin.elim0 e
  mark_disj := fun _ _ _ h => p.inj h
  node0_disj := fun e => Fin.elim0 e
  node1_disj := fun e => Fin.elim0 e
  node01_disj := fun e => Fin.elim0 e
  mark_node0_disj := fun _ e => Fin.elim0 e
  mark_node1_disj := fun _ e => Fin.elim0 e
  stable := fun v => by
    have hv : v = 0 := Fin.ext (by omega)
    subst hv
    have hcount : (List.finRange n).countP (fun _ : Fin n => decide ((0 : Fin 1) = 0)) = n := by
      simp
    simpa [hcount] using hn

/-- The Klein four-group `V₄ ◁ S₄` as an explicit list of `4` permutations in `S₄`. -/
def kleinV4 : List (Equiv.Perm (Fin 4)) :=
  [Equiv.refl (Fin 4),
   (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3),
   (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3),
   (Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap 1 2)]

/--
**Main Theorem (`OMA.S_mo_485321.main`)**: Complete structural classification of the
orbifold $\overline{\mathcal{M}}_{0,n} / S_n$, its isotropy subgroups $G \subset S_n$,
and its local orbifold tangent representations $T_{[C]} \overline{\mathcal{M}}_{0,n}$.
-/
theorem main :
    -- Part 1: Rigidity of PGL₂(K), faithfulness Aut(C) ↪ S_n, and non-combinatorial obstruction
    (∀ (K : Type u) [Field K] [DecidableEq K],
      -- (1a) Sharp 3-transitivity & rigidity of PGL₂(K) on ℙ¹(K)
      (∀ (p0 p1 p2 q0 q1 q2 : ProjLine K),
        p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
        q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
        ∃ g : Mobius K,
          mobiusAct g p0 = q0 ∧ mobiusAct g p1 = q1 ∧ mobiusAct g p2 = q2 ∧
          ∀ h : Mobius K,
            mobiusAct h p0 = q0 → mobiusAct h p1 = q1 → mobiusAct h p2 = q2 →
            MobiusEquiv g h) ∧
      -- (1b) Faithfulness: Aut(C) → S_n is injective for every stable genus-0 curve C
      (∀ (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C),
        φ.perm = ψ.perm → StableCurveAutEquiv φ ψ) ∧
      -- (1c) Smooth-stratum obstruction: no nontrivial σ ∈ G_p fixes ≥ 3 points;
      -- in particular, for n ≥ 5 no transposition lies in G_p
      (∀ (n : ℕ) (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n)),
        InSmoothIsotropy p σ →
        (∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = i ∧ σ j = j ∧ σ k = k) →
        σ = Equiv.refl (Fin n)) ∧
      (∀ (n : ℕ), 5 ≤ n → ∀ (p : SmoothConfig K n) (i j : Fin n), i ≠ j →
        ¬ InSmoothIsotropy p (Equiv.swap i j))) ∧
    -- Part 2: Ineffective orbifold at n = 4 (generic stabilizer V₄) vs. effective for n ≥ 5
    (∀ (K : Type u) [Field K] [DecidableEq K],
      (∀ (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)), σ ∈ kleinV4 →
        InSmoothIsotropy p σ ∧
        crossRatio ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩ = crossRatio p ∧
        ∃ φ : StableCurveAut (smoothAsStable (le_refl 3 |>.trans (by decide : 3 ≤ 4)) p),
          φ.perm = σ ∧
          ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
            GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u) ∧
      (HasCharZero K → ∀ n : ℕ, 5 ≤ n →
        ∃ p : SmoothConfig K n, ∀ σ : Equiv.Perm (Fin n),
          InSmoothIsotropy p σ → σ = Equiv.refl (Fin n))) ∧
    -- Part 3: Smooth-stratum fixed-point bound & octahedral S₄ realization on ℳ_{0,6}
    (∀ (K : Type u) [Field K] [DecidableEq K],
      (∀ (n : ℕ) (p : SmoothConfig K n) (H : List (Equiv.Perm (Fin n))),
        H.Nodup → (∀ σ ∈ H, InSmoothIsotropy p σ) →
        (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).foldr
          (fun σ acc => (List.finRange n).countP (fun i => decide (σ i = i)) + acc) 0 ≤
        2 * (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).length) ∧
      ((2 : K) ≠ 0 → ∀ iK : K, iK * iK = -1 →
        ∃ (p : SmoothConfig K 6) (G : List (Equiv.Perm (Fin 6))),
          G.Nodup ∧ G.length = 24 ∧ ∀ σ ∈ G, InSmoothIsotropy p σ)) ∧
    -- Part 4: Boundary strata — Euler dimension formula, tree-center dichotomy,
    -- boundary transpositions, and exponential C₂^k wreath isotropy
    (∀ (K : Type u) [Field K] [DecidableEq K],
      -- (4a) Euler / dimension formula: ∑_v (deg(v) - 3) + numEdges = n - 3
      (∀ (n : ℕ) (C : StableCurve K n), 3 ≤ n →
        (List.finRange (C.numEdges + 1)).foldr (fun v acc => (compValence C v - 3) + acc) 0 +
          C.numEdges = n - 3) ∧
      -- (4b) Tree-center dichotomy: every automorphism fixes a vertex or preserves an edge
      (∀ (n : ℕ) (C : StableCurve K n) (φ : StableCurveAut C),
        (∃ v : Fin (C.numEdges + 1), φ.vertPerm v = v) ∨
        (∃ e : Fin C.numEdges, φ.edgePerm e = e)) ∧
      -- (4c) Every transposition IS realized on the boundary for n ≥ 4
      (HasCharZero K → ∀ (n : ℕ), 4 ≤ n → ∀ (i j : Fin n), i ≠ j →
        ∃ C : StableCurve K n, C.numEdges = 1 ∧ InCurveIsotropy C (Equiv.swap i j)) ∧
      -- (4d) Exponential boundary isotropy: C₂^k of order 2^k on M̄_{0,2k} for k ≥ 2
      (HasCharZero K → ∀ (k : ℕ), 2 ≤ k →
        ∃ (C : StableCurve K (2 * k)) (G : List (Equiv.Perm (Fin (2 * k)))),
          G.Nodup ∧ G.length = 2 ^ k ∧ ∀ σ ∈ G, InCurveIsotropy C σ)) ∧
    -- Part 5: Exact local orbifold tangent representation, reflection vs. genuine singularity
    (∀ (K : Type u) [Field K] [DecidableEq K],
      -- (5a) GaugeEquiv is preserved by preTangentPush, and preTangentPush is K-linear & functorial
      (∀ (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C)
          (u v : PreTangent K C) (c : K),
        (GaugeEquiv C u v → GaugeEquiv C (preTangentPush φ u) (preTangentPush φ v)) ∧
        GaugeEquiv C (preTangentPush φ (preTangentAdd u v))
          (preTangentAdd (preTangentPush φ u) (preTangentPush φ v)) ∧
        GaugeEquiv C (preTangentPush φ (preTangentSmul c u))
          (preTangentSmul c (preTangentPush φ u)) ∧
        GaugeEquiv C (preTangentPush (stableCurveAutId C) u) u ∧
        GaugeEquiv C (preTangentPush (stableCurveAutComp ψ φ) u)
          (preTangentPush ψ (preTangentPush φ u))) ∧
      -- (5b) Boundary transposition acts as a reflection: 1D (-1)-eigenspace + (n-4)D (+1)-eigenspace
      (HasCharZero K → ∀ (n : ℕ) (_ : 5 ≤ n),
        ∃ (C : StableCurve K n) (φ : StableCurveAut C) (uNeg : PreTangent K C),
          C.numEdges = 1 ∧
          φ.perm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
          ¬ GaugeEquiv C uNeg ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ∧
          GaugeEquiv C (preTangentPush φ uNeg) (preTangentSmul (-1 : K) uNeg) ∧
          ∀ w : PreTangent K C,
            ∃ α : K, ∃ wPos : PreTangent K C,
              GaugeEquiv C (preTangentPush φ wPos) wPos ∧
              GaugeEquiv C w (preTangentAdd (preTangentSmul α uNeg) wPos)) ∧
      -- (5c) Smooth involution (2 3)(4 5) on ℳ_{0,6}(K) has a 2D (-1)-eigenspace (not a reflection!)
      ((2 : K) ≠ 0 → (3 : K) ≠ 0 →
        ∃ (p : SmoothConfig K 6) (φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 6) p))
          (u1 u2 : PreTangent K (smoothAsStable (by decide : 3 ≤ 6) p)),
          φ.perm = (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5) ∧
          GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
            (preTangentPush φ u1) (preTangentSmul (-1 : K) u1) ∧
          GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
            (preTangentPush φ u2) (preTangentSmul (-1 : K) u2) ∧
          ∀ c1 c2 : K,
            GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
              (preTangentAdd (preTangentSmul c1 u1) (preTangentSmul c2 u2))
              ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ →
            c1 = 0 ∧ c2 = 0)) := by
  sorry

end OMA.S_mo_485321
