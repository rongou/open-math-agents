import Mathlib.Algebra.Group.Defs

/-!
# Abelian Ramified Covers of Elliptic Curves and Generalized Jacobian Extensions (MathOverflow 263147)

Formalization of the Galois-module splitting question for the abelianized
fundamental group exact sequence
`0 -> K -> Pi_D -> pi_1(E_{Kbar}) -> 0`
of a punctured elliptic curve `E \ D` over a field `K` (MathOverflow 263147),
modeled via the `n`-torsion of the Rosenlicht-Serre generalized Jacobian
`0 -> T_D[n] -> J_D[n] -> E[n] -> 0`, the `G_K`-equivariant Weil pairing
`e_n : E[n] x E[n] -> mu_n`, and Kummer theory:

1. **General Galois Extension Splitting Criterion**: For any abelian-split short
   exact sequence `0 -> K -> E -> Q -> 0` of `G`-modules, the section defect
   defines a 1-cocycle in `Z^1(G, Hom(Q, K))`, and the sequence splits as
   `G`-modules if and only if this cocycle is a 1-coboundary.
2. **Generalized Jacobian Splitting Criterion**: For any `G`-equivariant
   non-degenerate bilinear Weil pairing `e : E x E -> mu` and any family of
   `r - 1` Kummer 1-cocycles `kappa : Fin (r - 1) -> G -> E` (corresponding to
   the differences `x_j - x_1` of a branch divisor `D = {x_1, ..., x_r}`),
   the generalized Jacobian extension `0 -> mu^{r-1} -> J_D[n] -> E -> 0`
   splits as `G`-modules if and only if every `kappa_j` is a 1-coboundary
   (equivalently, `x_j - x_1 in n E(K)` for all `j`); in particular, it always
   splits when `r = 1`.
3. **Mordell-Weil Divisibility Obstruction**: In any finitely generated abelian
   group `Z^s x T` (with `T` of finite exponent `M >= 1`), the only element
   divisible by every positive integer `n >= 1` is `0`; hence over a number
   field `K`, the profinite sequence splits at all levels `n >= 1` iff all
   branch points coincide (`r = 1`).
4. **Explicit Non-Split Witness and Split Control Group**: Concrete `n = 2`,
   `r = 2` construction over `G = Z/2Z` with `E[2] = (Z/2Z)^2`, `mu_2 = Z/2Z`,
   and the standard symplectic Weil pairing, proving that a non-trivial Kummer
   cocycle yields an abelian-split `G`-extension that does NOT split as
   `G`-modules, while the trivial cocycle yields a `G`-split extension.
-/

namespace OMA.S_mo_263147

/-- A left `G`-module structure on an additive abelian group `M`. -/
structure GaloisModule (G : Type) [Group G] (M : Type) [AddCommGroup M] where
  act : G → M → M
  act_one : ∀ m, act 1 m = m
  act_mul : ∀ g h m, act (g * h) m = act g (act h m)
  act_add : ∀ g m₁ m₂, act g (m₁ + m₂) = act g m₁ + act g m₂

/-- A `G`-equivariant homomorphism of `G`-modules. -/
structure GaloisHom {G : Type} [Group G]
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (GM : GaloisModule G M) (GN : GaloisModule G N) where
  toFun : M → N
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_act : ∀ g x, toFun (GM.act g x) = GN.act g (toFun x)

/-- A short exact sequence `0 -> K -> E -> Q -> 0` of `G`-modules. -/
structure GaloisSES {G : Type} [Group G]
    {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (GK : GaloisModule G K) (GE : GaloisModule G E) (GQ : GaloisModule G Q) where
  inj : GaloisHom GK GE
  proj : GaloisHom GE GQ
  inj_injective : ∀ k₁ k₂, inj.toFun k₁ = inj.toFun k₂ → k₁ = k₂
  proj_surjective : ∀ q, ∃ e, proj.toFun e = q
  exact_im_ker : ∀ e, proj.toFun e = 0 ↔ ∃ k, inj.toFun k = e

/-- A `G`-module splitting (equivariant additive section) of a `GaloisSES`. -/
def IsGaloisSplit {G : Type} [Group G]
    {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) : Prop :=
  ∃ s : GaloisHom GQ GE, ∀ q, S.proj.toFun (s.toFun q) = q

/-- An underlying additive (non-equivariant) section of a `GaloisSES`. -/
structure AbelianSection {G : Type} [Group G]
    {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) where
  sec : Q → E
  sec_add : ∀ q₁ q₂, sec (q₁ + q₂) = sec q₁ + sec q₂
  proj_sec : ∀ q, S.proj.toFun (sec q) = q

/-- 1-cocycle condition `c(g * h) = g . c(h) + c(g)` in `Z^1(G, M)`. -/
def IsCocycle {G : Type} [Group G] {M : Type} [AddCommGroup M]
    (GM : GaloisModule G M) (c : G → M) : Prop :=
  ∀ g h, c (g * h) = GM.act g (c h) + c g

/-- 1-coboundary condition `c(g) = g . m - m` in `B^1(G, M)`. -/
def IsCoboundary {G : Type} [Group G] {M : Type} [AddCommGroup M]
    (GM : GaloisModule G M) (c : G → M) : Prop :=
  ∃ m : M, ∀ g, c g = GM.act g m - m

/-- Additive homomorphisms `Q -> K` (with pointwise addition). -/
structure AddMap (Q K : Type) [AddCommGroup Q] [AddCommGroup K] where
  toFun : Q → K
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y

/-- Pointwise additive abelian group structure on `AddMap Q K`. -/
instance addMapGroup {Q K : Type} [AddCommGroup Q] [AddCommGroup K] :
    AddCommGroup (AddMap Q K) where
  add f g := ⟨fun q => f.toFun q + g.toFun q, fun x y => by
    rw [f.map_add, g.map_add, add_assoc, ← add_assoc (f.toFun y),
      add_comm (f.toFun y) (g.toFun x), add_assoc (g.toFun x), ← add_assoc]⟩
  add_assoc f g h := by cases f; cases g; cases h; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact add_assoc _ _ _
  zero := ⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩
  zero_add f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact zero_add _
  add_zero f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact add_zero _
  nsmul n f := ⟨fun q => n • f.toFun q, fun x y => by
    induction n with
    | zero => rw [AddMonoid.nsmul_zero, AddMonoid.nsmul_zero, AddMonoid.nsmul_zero, add_zero]
    | succ k ih =>
      rw [AddMonoid.nsmul_succ, AddMonoid.nsmul_succ, AddMonoid.nsmul_succ, ih, f.map_add,
        add_assoc, ← add_assoc (k • f.toFun y), add_comm (k • f.toFun y) (f.toFun x),
        add_assoc (f.toFun x), ← add_assoc]⟩
  nsmul_zero f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact AddMonoid.nsmul_zero _
  nsmul_succ n f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact AddMonoid.nsmul_succ n _
  neg f := ⟨fun q => -f.toFun q, fun x y => by
    rw [f.map_add]
    have h : (f.toFun x + f.toFun y) + (-f.toFun x + -f.toFun y) = 0 := by
      rw [add_assoc, ← add_assoc (f.toFun y), add_comm (f.toFun y) (-f.toFun x),
        add_assoc (-f.toFun x), add_neg_cancel, add_zero, add_neg_cancel]
    have h2 := congrArg (-(f.toFun x + f.toFun y) + ·) h
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm⟩
  zsmul z f := ⟨fun q => z • f.toFun q, fun x y => by
    have hofNat : ∀ (n : Nat),
        (n : Int) • f.toFun (x + y) = (n : Int) • f.toFun x + (n : Int) • f.toFun y := by
      intro n
      induction n with
      | zero =>
        change (0 : Int) • f.toFun (x + y) = (0 : Int) • f.toFun x + (0 : Int) • f.toFun y
        rw [SubNegMonoid.zsmul_zero', SubNegMonoid.zsmul_zero', SubNegMonoid.zsmul_zero', add_zero]
      | succ k ih =>
        rw [SubNegMonoid.zsmul_succ', SubNegMonoid.zsmul_succ', SubNegMonoid.zsmul_succ',
          ih, f.map_add, add_assoc, ← add_assoc ((k : Int) • f.toFun y),
          add_comm ((k : Int) • f.toFun y) (f.toFun x), add_assoc (f.toFun x), ← add_assoc]
    cases z with
    | ofNat n => exact hofNat n
    | negSucc n =>
      rw [SubNegMonoid.zsmul_neg', SubNegMonoid.zsmul_neg', SubNegMonoid.zsmul_neg', hofNat n.succ]
      let u := (n.succ : Int) • f.toFun x
      let v := (n.succ : Int) • f.toFun y
      have h : (u + v) + (-u + -v) = 0 := by
        rw [add_assoc, ← add_assoc v, add_comm v (-u), add_assoc (-u),
          add_neg_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(u + v) + ·) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm⟩
  zsmul_zero' f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel f := by cases f; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact neg_add_cancel _
  add_comm f g := by cases f; cases g; change AddMap.mk _ _ = AddMap.mk _ _; congr 1; funext q; exact add_comm _ _

/-- `G`-module action `(g . f)(q) = g . f(g^{-1} . q)` on `AddMap Q K`. -/
def homGaloisModule {G : Type} [Group G]
    {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
    (GQ : GaloisModule G Q) (GK : GaloisModule G K) :
    GaloisModule G (AddMap Q K) where
  act g f :=
    ⟨fun q => GK.act g (f.toFun (GQ.act g⁻¹ q)),
     fun x y => by rw [GQ.act_add, f.map_add, GK.act_add]⟩
  act_one f := by
    cases f
    congr 1
    funext q
    have h1 : (1 : G)⁻¹ = 1 := by have h := mul_inv_cancel (1 : G); rw [one_mul] at h; exact h
    rw [h1, GQ.act_one, GK.act_one]
  act_mul g h f := by
    cases f
    congr 1
    funext q
    have hinv : (g * h)⁻¹ = h⁻¹ * g⁻¹ := by
      have h1 : (g * h) * (h⁻¹ * g⁻¹) = 1 := by
        rw [mul_assoc, ← mul_assoc h h⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
      have h2 := congrArg ((g * h)⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
      exact h2.symm
    rw [hinv, GQ.act_mul, GK.act_mul]
  act_add g f₁ f₂ := by
    cases f₁; cases f₂
    congr 1
    funext q
    exact GK.act_add g _ _

/-- A `G`-equivariant, bilinear, alternating, non-degenerate Weil pairing
    `e : E x E -> mu` (modeling `e_n : E[n] x E[n] -> mu_n`). -/
structure WeilPairingSystem {G : Type} [Group G]
    {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
    (GE : GaloisModule G E) (Gμ : GaloisModule G μ) where
  pair : E → E → μ
  pair_add_left : ∀ x₁ x₂ y, pair (x₁ + x₂) y = pair x₁ y + pair x₂ y
  pair_add_right : ∀ x y₁ y₂, pair x (y₁ + y₂) = pair x y₁ + pair x y₂
  pair_alt : ∀ x, pair x x = 0
  pair_equiv : ∀ g x y, Gμ.act g (pair x y) = pair (GE.act g x) (GE.act g y)
  nondeg_inj : ∀ y₁ y₂, (∀ x, pair x y₁ = pair x y₂) → y₁ = y₂
  nondeg_surj : ∀ f : AddMap E μ, ∃ y : E, ∀ x, pair x y = f.toFun x

/-- Pointwise `AddCommGroup` on `Fin k -> M`. -/
instance finFunGroup (k : Nat) (M : Type) [AddCommGroup M] : AddCommGroup (Fin k → M) where
  add f g i := f i + g i
  add_assoc f g h := funext (fun i => add_assoc (f i) (g i) (h i))
  zero _ := 0
  zero_add f := funext (fun i => zero_add (f i))
  add_zero f := funext (fun i => add_zero (f i))
  nsmul n f i := n • f i
  nsmul_zero f := funext (fun i => AddMonoid.nsmul_zero (f i))
  nsmul_succ n f := funext (fun i => AddMonoid.nsmul_succ n (f i))
  neg f i := -f i
  zsmul z f i := z • f i
  zsmul_zero' f := funext (fun i => SubNegMonoid.zsmul_zero' (f i))
  zsmul_succ' n f := funext (fun i => SubNegMonoid.zsmul_succ' n (f i))
  zsmul_neg' n f := funext (fun i => SubNegMonoid.zsmul_neg' n (f i))
  neg_add_cancel f := funext (fun i => neg_add_cancel (f i))
  add_comm f g := funext (fun i => add_comm (f i) (g i))

/-- Componentwise `G`-module structure on `Fin k -> M`. -/
def finFunGaloisModule {G : Type} [Group G] (k : Nat)
    {M : Type} [AddCommGroup M] (GM : GaloisModule G M) :
    GaloisModule G (Fin k → M) where
  act g f i := GM.act g (f i)
  act_one f := funext (fun i => GM.act_one (f i))
  act_mul g h f := funext (fun i => GM.act_mul g h (f i))
  act_add g f₁ f₂ := funext (fun i => GM.act_add g (f₁ i) (f₂ i))

/-- Product `AddCommGroup` on `A x B`. -/
instance prodGroup (A B : Type) [AddCommGroup A] [AddCommGroup B] : AddCommGroup (A × B) where
  add x y := (x.1 + y.1, x.2 + y.2)
  add_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  zero := (0, 0)
  zero_add x := Prod.ext (zero_add x.1) (zero_add x.2)
  add_zero x := Prod.ext (add_zero x.1) (add_zero x.2)
  nsmul n x := (n • x.1, n • x.2)
  nsmul_zero x := Prod.ext (AddMonoid.nsmul_zero x.1) (AddMonoid.nsmul_zero x.2)
  nsmul_succ n x := Prod.ext (AddMonoid.nsmul_succ n x.1) (AddMonoid.nsmul_succ n x.2)
  neg x := (-x.1, -x.2)
  zsmul z x := (z • x.1, z • x.2)
  zsmul_zero' x := Prod.ext (SubNegMonoid.zsmul_zero' x.1) (SubNegMonoid.zsmul_zero' x.2)
  zsmul_succ' n x := Prod.ext (SubNegMonoid.zsmul_succ' n x.1) (SubNegMonoid.zsmul_succ' n x.2)
  zsmul_neg' n x := Prod.ext (SubNegMonoid.zsmul_neg' n x.1) (SubNegMonoid.zsmul_neg' n x.2)
  neg_add_cancel x := Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  add_comm x y := Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2)

/-- Underlying additive group of the generalized Jacobian `n`-torsion
    `J_D[n] = (Fin (r - 1) -> mu) x E`. -/
abbrev GenJacTotal (μ E : Type) (k : Nat) : Type := (Fin k → μ) × E

/-- Twisted `G`-module structure on `J_D[n]` determined by a Weil pairing `W`
    and a family of `k` Kummer 1-cocycles `kappa : Fin k -> G -> E`. -/
def genJacModule {G : Type} [Group G]
    {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat)
    (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    GaloisModule G (GenJacTotal μ E k) where
  act g p := (fun j => Gμ.act g (p.1 j) + W.pair (GE.act g p.2) (κ j g), GE.act g p.2)
  act_one p := by
    apply Prod.ext
    · funext j
      have h1 : κ j 1 = 0 := by
        have hc := hκ j 1 1
        rw [mul_one, GE.act_one] at hc
        have h2 := congrArg (· + -(κ j 1)) hc
        rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
        exact h2.symm
      have hp0 : W.pair p.2 0 = 0 := by
        have h := W.pair_add_right p.2 0 0
        rw [add_zero] at h
        have h2 := congrArg (· + -(W.pair p.2 0)) h
        rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
        exact h2.symm
      dsimp only
      rw [Gμ.act_one, GE.act_one, h1, hp0, add_zero]
    · exact GE.act_one p.2
  act_mul g h p := by
    apply Prod.ext
    · funext j
      dsimp only
      rw [Gμ.act_mul, GE.act_mul, hκ j g h, W.pair_add_right, Gμ.act_add,
        W.pair_equiv g, ← GE.act_mul, add_assoc]
    · exact GE.act_mul g h p.2
  act_add g p₁ p₂ := by
    apply Prod.ext
    · funext j
      change Gμ.act g (p₁.1 j + p₂.1 j) + W.pair (GE.act g (p₁.2 + p₂.2)) (κ j g) =
        (Gμ.act g (p₁.1 j) + W.pair (GE.act g p₁.2) (κ j g)) +
        (Gμ.act g (p₂.1 j) + W.pair (GE.act g p₂.2) (κ j g))
      rw [Gμ.act_add, GE.act_add, W.pair_add_left, add_assoc,
        ← add_assoc (Gμ.act g (p₂.1 j)), add_comm (Gμ.act g (p₂.1 j)) (W.pair _ _),
        add_assoc (W.pair _ _), ← add_assoc]
    · exact GE.act_add g p₁.2 p₂.2

/-- Exact sequence `0 -> (Fin k -> mu) -> J_D[n] -> E -> 0` of `G`-modules. -/
def genJacSES {G : Type} [Group G]
    {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat)
    (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    GaloisSES (finFunGaloisModule k Gμ) (genJacModule W k κ hκ) GE where
  inj :=
    { toFun := fun v => (v, 0)
      map_add := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_act := fun g v => by
        apply Prod.ext
        · funext j
          have hzE : GE.act g 0 = 0 := by
            have h := GE.act_add g 0 0
            rw [add_zero] at h
            have h2 := congrArg (· + -(GE.act g 0)) h
            rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
            exact h2.symm
          have hp0 : W.pair 0 (κ j g) = 0 := by
            have h := W.pair_add_left 0 0 (κ j g)
            rw [add_zero] at h
            have h2 := congrArg (· + -(W.pair 0 (κ j g))) h
            rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
            exact h2.symm
          change Gμ.act g (v j) = Gμ.act g (v j) + W.pair (GE.act g 0) (κ j g)
          rw [hzE, hp0, add_zero]
        · have hzE : GE.act g 0 = 0 := by
            have h := GE.act_add g 0 0
            rw [add_zero] at h
            have h2 := congrArg (· + -(GE.act g 0)) h
            rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
            exact h2.symm
          exact hzE.symm }
  proj :=
    { toFun := fun p => p.2
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  inj_injective := fun _ _ h => congrArg Prod.fst h
  proj_surjective := fun e => ⟨(fun _ => 0, e), rfl⟩
  exact_im_ker := fun p =>
    ⟨fun hp => ⟨p.1, Prod.ext rfl hp.symm⟩,
     fun ⟨_, hk⟩ => (congrArg Prod.snd hk).symm⟩

/-- Repeated addition `n * x` in an `AddCommGroup`. -/
def natMul {A : Type} [AddCommGroup A] : Nat → A → A
  | 0, _ => 0
  | n + 1, x => natMul n x + x

/-- Main theorem (MathOverflow 263147): Galois-module splitting criterion for
    the abelianized fundamental group / generalized Jacobian exact sequence
    `0 -> T_D[n] -> J_D[n] -> E[n] -> 0`, Mordell-Weil divisibility obstruction,
    and explicit non-split vs split witnesses at `n = 2, r = 2`. -/
theorem main :
    -- Part 1: General Galois extension splitting criterion via 1-cocycles
    (∀ {G : Type} [Group G]
      {K E Q : Type} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
      {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
      (S : GaloisSES GK GE GQ) (_ : AbelianSection S),
      ∃ c : G → AddMap Q K,
        IsCocycle (homGaloisModule GQ GK) c ∧
        (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c)) ∧
    -- Part 2: Generalized Jacobian J_D[n] exact splitting criterion via Weil pairing
    (∀ {G : Type} [Group G]
      {E μ : Type} [AddCommGroup E] [AddCommGroup μ]
      {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
      (W : WeilPairingSystem GE Gμ) (k : Nat)
      (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)),
      (Nonempty (AbelianSection (genJacSES W k κ hκ))) ∧
      (k = 0 → IsGaloisSplit (genJacSES W k κ hκ)) ∧
      (IsGaloisSplit (genJacSES W k κ hκ) ↔ ∀ j : Fin k, IsCoboundary GE (κ j))) ∧
    -- Part 3: Mordell-Weil divisibility obstruction (no non-zero infinitely divisible element)
    (∀ (s : Nat) (T : Type) [AddCommGroup T] (M : Nat), 0 < M →
      (∀ t : T, natMul M t = 0) →
      ∀ p : (Fin s → Int) × T,
        (∀ n : Nat, 0 < n → ∃ q : (Fin s → Int) × T,
          (∀ i, p.1 i = (n : Int) * q.1 i) ∧ p.2 = natMul n q.2) ↔
        (∀ i, p.1 i = 0) ∧ p.2 = 0) ∧
    -- Part 4: Explicit n = 2, r = 2 non-split witness and split control group
    (∃ (G : Type) (_ : Group G)
      (E : Type) (_ : AddCommGroup E)
      (μ : Type) (_ : AddCommGroup μ)
      (GE : GaloisModule G E) (Gμ : GaloisModule G μ)
      (W : WeilPairingSystem GE Gμ)
      (κ_nonsplit κ_split : Fin 1 → G → E)
      (h_ns : ∀ j, IsCocycle GE (κ_nonsplit j))
      (h_sp : ∀ j, IsCocycle GE (κ_split j)),
      ¬ IsGaloisSplit (genJacSES W 1 κ_nonsplit h_ns) ∧
      IsGaloisSplit (genJacSES W 1 κ_split h_sp)) := by
  sorry

end OMA.S_mo_263147
