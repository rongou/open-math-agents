import Mathlib.Init

/-!
# Non-Abelian Group Cohomology and Additional Information (MathOverflow 421357)

Formalization of the structural theory of non-abelian group cohomology $H^0(G, M)$,
$H^1(G, M)$, and the central-extension $H^2(G, A)$ obstruction (Serre, *Galois Cohomology*,
Ch. I, §5):

1. **Twisting Bijection (Serre Prop. 35 bis)**: For any $G$-group $M$ and any $1$-cocycle
   $a \in Z^1(G, M)$, twisting the $G$-action by $g \cdot_a m = a(g)(g \cdot m)a(g)^{-1}$
   yields a $G$-group $M_a$ together with a canonical bijection $H^1(G, M_a) \xrightarrow{\sim} H^1(G, M)$
   sending the trivial class $[1]$ to $[a]$.
2. **6-Term Exact Sequence of Pointed Sets & Orbit Fibers (Serre Prop. 38)**: For any
   short exact sequence $1 \to A \xrightarrow{\iota} B \xrightarrow{\pi} C \to 1$ of
   (possibly non-abelian) $G$-groups, there is a canonical connecting map
   $\delta^0 : H^0(G, C) \to H^1(G, A)$ fitting into an exact sequence of pointed sets
   $$1 \to H^0(G, A) \to H^0(G, B) \to H^0(G, C) \xrightarrow{\delta^0} H^1(G, A) \xrightarrow{\iota_*} H^1(G, B) \xrightarrow{\pi_*} H^1(G, C),$$
   with the fibers of $\delta^0$ precisely equal to the left $H^0(G, B)$-orbits on $H^0(G, C)$.
3. **Central Extension $H^2$ Obstruction Map (Serre Prop. 43)**: When $A$ is central in $B$,
   there is a canonical connecting map $\delta^1 : H^1(G, C) \to H^2(G, A)$ extending the
   sequence to $7$ terms, whose kernel $(\delta^1)^{-1}([1])$ is precisely
   $\mathrm{im}(\pi_* : H^1(G, B) \to H^1(G, C))$.
4. **Non-Abelian Separation ($H^1$ Fails to be a Group via Pointwise Multiplication)**:
   For $G = \mathbb{Z}/2\mathbb{Z}$ acting trivially on the non-abelian group $S_3$,
   there exist explicit $1$-cocycles $a, b \in Z^1(G, S_3)$ whose pointwise product is
   not a $1$-cocycle.
-/

namespace OMA.S_mo_421357

/-- Constructive bijection between two types. -/
structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b

/-- Self-contained group structure. -/
structure Grp where
  G : Type
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- A (possibly non-abelian) group `M` equipped with a left action of a group `G` by
group automorphisms. -/
structure GGroup (G : Grp) where
  M : Grp
  act : G.G → M.G → M.G
  act_one : ∀ m, act G.one m = m
  act_mul : ∀ g h m, act (G.mul g h) m = act g (act h m)
  act_op : ∀ g m1 m2, act g (M.mul m1 m2) = M.mul (act g m1) (act g m2)
  act_id : ∀ g, act g M.one = M.one
  act_inv : ∀ g m, act g (M.inv m) = M.inv (act g m)

/-- Equivariant homomorphism of $G$-groups. -/
structure GGroupHom {G : Grp} (A B : GGroup G) where
  toFun : A.M.G → B.M.G
  map_mul : ∀ x y, toFun (A.M.mul x y) = B.M.mul (toFun x) (toFun y)
  map_one : toFun A.M.one = B.M.one
  map_inv : ∀ x, toFun (A.M.inv x) = B.M.inv (toFun x)
  map_act : ∀ g x, toFun (A.act g x) = B.act g (toFun x)

/-- A short exact sequence $1 \to A \xrightarrow{\iota} B \xrightarrow{\pi} C \to 1$ of $G$-groups. -/
structure ShortExactGGroup {G : Grp} (A B C : GGroup G) where
  ι : GGroupHom A B
  π : GGroupHom B C
  ι_inj : ∀ x y, ι.toFun x = ι.toFun y → x = y
  π_surj : ∀ c, ∃ b, π.toFun b = c
  exact : ∀ b, π.toFun b = C.M.one ↔ ∃ a, ι.toFun a = b

/-- Centrality condition: $\iota(A)$ lies in the center of $B$. -/
def IsCentralExt {G : Grp} {A B C : GGroup G} (S : ShortExactGGroup A B C) : Prop :=
  ∀ (a : A.M.G) (b : B.M.G), B.M.mul (S.ι.toFun a) b = B.M.mul b (S.ι.toFun a)

/-- $0$-th group cohomology $H^0(G, M) = M^G$. -/
def H0 {G : Grp} (M : GGroup G) : Type :=
  { m : M.M.G // ∀ g : G.G, M.act g m = m }

/-- Non-abelian $1$-cocycles (crossed homomorphisms) $Z^1(G, M)$. -/
def Z1 {G : Grp} (M : GGroup G) : Type :=
  { a : G.G → M.M.G // ∀ g h : G.G, a (G.mul g h) = M.M.mul (a g) (M.act g (a h)) }

/-- Trivial $1$-cocycle $g \mapsto 1$. -/
def trivZ1 {G : Grp} (M : GGroup G) : Z1 M :=
  ⟨fun _ => M.M.one, fun g _ => ((M.M.one_mul M.M.one).symm.trans
    (congrArg (M.M.mul M.M.one) (M.act_id g).symm))⟩

/-- Cohomologous relation on $Z^1(G, M)$:
$b(g) = m^{-1} \cdot a(g) \cdot (g \cdot m)$. -/
def Cohom1 {G : Grp} (M : GGroup G) (a b : Z1 M) : Prop :=
  ∃ m : M.M.G, ∀ g : G.G, b.1 g = M.M.mul (M.M.inv m) (M.M.mul (a.1 g) (M.act g m))

/-- First non-abelian cohomology pointed set $H^1(G, M) = Z^1(G, M) / {\sim}$. -/
def H1 {G : Grp} (M : GGroup G) : Type :=
  Quot (Cohom1 M)

/-- Distinguished basepoint $[1] \in H^1(G, M)$. -/
def baseH1 {G : Grp} (M : GGroup G) : H1 M :=
  Quot.mk (Cohom1 M) (trivZ1 M)

/-- Pushforward of $1$-cocycles along a $G$-group homomorphism. -/
def mapZ1 {G : Grp} {A B : GGroup G} (f : GGroupHom A B) (a : Z1 A) : Z1 B :=
  ⟨fun g => f.toFun (a.1 g), fun g h =>
    ((congrArg f.toFun (a.2 g h)).trans (f.map_mul (a.1 g) (A.act g (a.1 h)))).trans
      (congrArg (B.M.mul (f.toFun (a.1 g))) (f.map_act g (a.1 h)))⟩

/-- Pushforward of $1$-cohomology classes $f_* : H^1(G, A) \to H^1(G, B)$. -/
def mapH1 {G : Grp} {A B : GGroup G} (f : GGroupHom A B) : H1 A → H1 B :=
  Quot.lift (fun a => Quot.mk (Cohom1 B) (mapZ1 f a))
    (fun a _ hab =>
      match hab with
      | ⟨m, hm⟩ =>
        Quot.sound ⟨f.toFun m, fun g =>
          ((congrArg f.toFun (hm g)).trans
            (f.map_mul (A.M.inv m) (A.M.mul (a.1 g) (A.act g m)))).trans
            ((congrArg (fun u => B.M.mul u (f.toFun (A.M.mul (a.1 g) (A.act g m)))) (f.map_inv m)).trans
              (congrArg (B.M.mul (B.M.inv (f.toFun m)))
                ((f.map_mul (a.1 g) (A.act g m)).trans
                  (congrArg (B.M.mul (f.toFun (a.1 g))) (f.map_act g m)))))⟩)

/-- $2$-cocycles $Z^2(G, A)$ with coefficients in a $G$-group $A$ (used when $A$ is abelian). -/
def Z2 {G : Grp} (A : GGroup G) : Type :=
  { f : G.G → G.G → A.M.G //
    ∀ g h k : G.G,
      A.M.mul (A.act g (f h k)) (f g (G.mul h k)) =
        A.M.mul (f (G.mul g h) k) (f g h) }

/-- Trivial $2$-cocycle $(g, h) \mapsto 1$. -/
def trivZ2 {G : Grp} (A : GGroup G) : Z2 A :=
  ⟨fun _ _ => A.M.one, fun g _ _ =>
    ((congrArg (fun u => A.M.mul u A.M.one) (A.act_id g)).trans (A.M.one_mul A.M.one)).trans
      (A.M.one_mul A.M.one).symm⟩

/-- Cohomologous relation on $Z^2(G, A)$ via $1$-cochains $u : G \to A$. -/
def Cohom2 {G : Grp} (A : GGroup G) (f1 f2 : Z2 A) : Prop :=
  ∃ u : G.G → A.M.G, ∀ g h : G.G,
    f2.1 g h =
      A.M.mul
        (A.M.mul (u g) (A.M.mul (A.act g (u h)) (A.M.inv (u (G.mul g h)))))
        (f1.1 g h)

/-- Second group cohomology $H^2(G, A) = Z^2(G, A) / {\sim}$. -/
def H2 {G : Grp} (A : GGroup G) : Type :=
  Quot (Cohom2 A)

/-- Distinguished identity class $[1] \in H^2(G, A)$. -/
def baseH2 {G : Grp} (A : GGroup G) : H2 A :=
  Quot.mk (Cohom2 A) (trivZ2 A)

/-- Main theorem establishing the structural theory of non-abelian group cohomology:
1. Twisting bijection $H^1(G, M_a) \xrightarrow{\sim} H^1(G, M)$ sending $[1] \mapsto [a]$.
2. Serre's 6-term exact sequence of pointed sets and left $H^0(G, B)$-orbit description
   of the fibers of $\delta^0 : H^0(G, C) \to H^1(G, A)$.
3. For any central extension $1 \to A \to B \to C \to 1$, the connecting obstruction map
   $\delta^1 : H^1(G, C) \to H^2(G, A)$ whose kernel is precisely $\mathrm{im}(\pi_*)$.
4. Concrete non-abelian separation: a $G$-group $(G = \mathbb{Z}/2\mathbb{Z}, M = S_3)$
   and two $1$-cocycles whose pointwise product is not a $1$-cocycle. -/
theorem main :
    -- Pillar 1: Twisting bijection H^1(G, M_a) ≃ H^1(G, M) sending [1] to [a]
    (∀ (G : Grp) (M : GGroup G) (a : Z1 M),
      ∃ (Ma : GGroup G) (hM : Ma.M = M.M),
        (∀ g (m : M.M.G),
          (congrArg Grp.G hM) ▸ Ma.act g ((congrArg Grp.G hM.symm) ▸ m) =
            M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))) ∧
        ∃ τ : Bijection (H1 Ma) (H1 M),
          τ.toFun (baseH1 Ma) = Quot.mk (Cohom1 M) a) ∧
    -- Pillar 2: 6-term exact sequence of pointed sets + orbit fibers of δ^0
    (∀ (G : Grp) (A B C : GGroup G) (S : ShortExactGGroup A B C),
      ∃ δ0 : H0 C → H1 A,
        (∀ b : H0 B, S.π.toFun b.1 = C.M.one ↔ ∃ a : H0 A, S.ι.toFun a.1 = b.1) ∧
        (∀ c1 c2 : H0 C, δ0 c1 = δ0 c2 ↔ ∃ b : H0 B, c2.1 = C.M.mul (S.π.toFun b.1) c1.1) ∧
        (∀ c : H0 C, δ0 c = baseH1 A ↔ ∃ b : H0 B, S.π.toFun b.1 = c.1) ∧
        (∀ x : H1 A, mapH1 S.ι x = baseH1 B ↔ ∃ c : H0 C, δ0 c = x) ∧
        (∀ y : H1 B, mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y)) ∧
    -- Pillar 3: Central extension 7th term δ^1 : H^1(G, C) → H^2(G, A)
    (∀ (G : Grp) (A B C : GGroup G) (S : ShortExactGGroup A B C),
      IsCentralExt S →
      ∃ δ1 : H1 C → H2 A,
        ∀ z : H1 C, δ1 z = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = z) ∧
    -- Pillar 4: Concrete non-abelian obstruction (pointwise product of 1-cocycles fails)
    (∃ (G : Grp) (M : GGroup G) (a b : Z1 M),
      ¬ ∀ g h : G.G,
        M.M.mul (a.1 (G.mul g h)) (b.1 (G.mul g h)) =
          M.M.mul (M.M.mul (a.1 g) (b.1 g)) (M.act g (M.M.mul (a.1 h) (b.1 h)))) := by
  sorry

end OMA.S_mo_421357
