import Mathlib.Data.Int.Basic

/-!
# Classification of Real Reductive Groups Admitting a Shimura Datum (MO-303125)

Let `S = Res_{C/R}(G_m)` be the Deligne torus. Given a real reductive algebraic group `G`
with adjoint quotient `pi : G -> G^ad`, Deligne's axioms for a homomorphism `h : S -> G`
depend only on the induced adjoint homomorphism `h^ad = pi o h : S -> G^ad`:
1. The weights of `S` acting on `Lie(G)` via `Ad o h` lie in `{z/z_bar, 1, z_bar/z}`.
2. `inn(h(i))` is a Cartan involution of `G^ad`.
3. `G^ad` has no compact simple factor.

Passing from Deligne's classification for real simple adjoint groups `G^ad` to a general
real reductive group `G` (including simple groups not of adjoint type) is governed by the
Gal(C/R)-equivariant cocharacter lattice map `pi_* : X_*(T) -> X_*(T^ad)` for a compact
(anisotropic) maximal torus `T^ad` of `G^ad` containing `h^ad(S)` and its preimage torus `T`
in `G`:

1. Exact Lifting Criterion: `h^ad : S -> T^ad` lifts to a real homomorphism `h : S -> T`
   if and only if its Hodge cocharacter `mu^ad = h^ad_*(1, 0)` lies in `im(pi_*)`. Every
   lift automatically has central weight cocharacter `w_h in ker(pi_*)` and preserves the
   adjoint root weights.
2. Adjoint Realization and Compact Obstruction: `PGL_2(R)` satisfies Deligne's axioms
   (1)-(3) on `sl_2` with Cartan involution `theta(h, e, f) = (-h, -f, -e)`, while the
   compact real form `so(3)` has negative-definite Killing form and fails Axiom (3).
3. Simple Non-Adjoint Obstruction: `SL_2(R)` admits no lift of `h^ad` and in fact no
   non-trivial `h : S -> T_{SL_2}` satisfying Deligne's weight axiom.
4. Reductive Realization with Center: `GL_2(R)` lifts `h^ad` with a non-trivial central
   weight cocharacter.
5. Universal Enlargement: for any rank `m` and any adjoint homomorphism
   `h^ad : S -> T^ad`, the Weil-restriction torus `Res_{C/R}(T^ad_C)` admits a lift of `h^ad`.
-/

namespace OMA.S_mo_303125

/-- A real algebraic torus of rank `n`, represented via its cocharacter lattice `Z^n`
equipped with the `Z`-linear complex-conjugation involution `sigma`. -/
structure RealTorus (n : Nat) where
  sigma : (Fin n → Int) → (Fin n → Int)
  sigma_add : ∀ (x y : Fin n → Int) (i : Fin n),
    sigma (fun j => x j + y j) i = sigma x i + sigma y i
  sigma_smul : ∀ (c : Int) (x : Fin n → Int) (i : Fin n),
    sigma (fun j => c * x j) i = c * sigma x i
  sigma_invol : ∀ (x : Fin n → Int) (i : Fin n),
    sigma (sigma x) i = x i

/-- A real algebraic homomorphism `T1 -> T2` between real tori, represented by its
`Gal(C/R)`-equivariant `Z`-linear map on cocharacter lattices. -/
structure RealTorusHom {n m : Nat} (T₁ : RealTorus n) (T₂ : RealTorus m) where
  map : (Fin n → Int) → (Fin m → Int)
  map_add : ∀ (x y : Fin n → Int) (i : Fin m),
    map (fun j => x j + y j) i = map x i + map y i
  map_smul : ∀ (c : Int) (x : Fin n → Int) (i : Fin m),
    map (fun j => c * x j) i = c * map x i
  map_sigma : ∀ (x : Fin n → Int) (i : Fin m),
    map (T₁.sigma x) i = T₂.sigma (map x) i

/-- Composition of real torus homomorphisms. -/
def compHom {n m k : Nat} {T₁ : RealTorus n} {T₂ : RealTorus m} {T₃ : RealTorus k}
    (g : RealTorusHom T₂ T₃) (f : RealTorusHom T₁ T₂) : RealTorusHom T₁ T₃ where
  map x := g.map (f.map x)
  map_add x y i := by
    have hf : f.map (fun j => x j + y j) = fun j => f.map x j + f.map y j := by
      funext j
      exact f.map_add x y j
    rw [hf]
    exact g.map_add (f.map x) (f.map y) i
  map_smul c x i := by
    have hf : f.map (fun j => c * x j) = fun j => c * f.map x j := by
      funext j
      exact f.map_smul c x j
    rw [hf]
    exact g.map_smul c (f.map x) i
  map_sigma x i := by
    have hf : f.map (T₁.sigma x) = T₂.sigma (f.map x) := by
      funext j
      exact f.map_sigma x j
    rw [hf]
    exact g.map_sigma (f.map x) i

/-- The Deligne torus `S = Res_{C/R}(G_m)`, with cocharacter lattice `Z^2` and
conjugation involution swapping the two coordinates. -/
def deligneTorus : RealTorus 2 where
  sigma x i := x ⟨1 - i.val, by omega⟩
  sigma_add _ _ _ := rfl
  sigma_smul _ _ _ := rfl
  sigma_invol x i := by
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- A real algebraic homomorphism `h : S -> T` from the Deligne torus to `T`. -/
abbrev DeligneHom {n : Nat} (T : RealTorus n) := RealTorusHom deligneTorus T

/-- The Hodge cocharacter `mu_h = h_*(1, 0) in X_*(T)` of a Deligne homomorphism `h`. -/
def hodgeCochar {n : Nat} {T : RealTorus n} (h : DeligneHom T) : Fin n → Int :=
  h.map (fun i => if i.val = 0 then 1 else 0)

/-- The weight cocharacter `w_h = h_*(1, 1) in X_*(T)` of a Deligne homomorphism `h`. -/
def weightCochar {n : Nat} {T : RealTorus n} (h : DeligneHom T) : Fin n → Int :=
  h.map (fun _ => 1)

/-- The anisotropic (compact over `R`) torus of rank `m`, where complex conjugation acts
by inversion (`-1` on the cocharacter lattice). -/
def anisotropicTorus (m : Nat) : RealTorus m where
  sigma x i := -(x i)
  sigma_add x y i := by
    dsimp only
    omega
  sigma_smul c x i := by
    exact Int.neg_mul_eq_mul_neg c (x i)
  sigma_invol x i := by
    dsimp only
    omega

/-- `h : S -> T` lifts `hAd : S -> TAd` along `pi : T -> TAd`. -/
def LiftsHom {n m : Nat} {T : RealTorus n} {TAd : RealTorus m}
    (pi : RealTorusHom T TAd) (hAd : DeligneHom TAd) (h : DeligneHom T) : Prop :=
  ∀ (x : Fin 2 → Int) (i : Fin m), pi.map (h.map x) i = hAd.map x i

/-- Deligne's Axiom (1): on an anisotropic adjoint maximal torus `T^ad`, the weights of
`Ad o h^ad` on the root spaces lie in `{z/z_bar, 1, z_bar/z}`, equivalently
`alpha(mu^ad) in {-1, 0, 1}` for every root `alpha`. -/
def DeligneWeightAxiom {m : Nat} (roots : List ((Fin m → Int) → Int))
    (hAd : DeligneHom (anisotropicTorus m)) : Prop :=
  ∀ α ∈ roots,
    α (hodgeCochar hAd) = -1 ∨ α (hodgeCochar hAd) = 0 ∨ α (hodgeCochar hAd) = 1

/-- The Weil-restriction torus `Res_{C/R}(T^ad_C)` of rank `2m`, whose cocharacter lattice
is `Z^m + Z^m` with conjugation swapping the two halves. -/
def resWeilTorus (m : Nat) : RealTorus (m + m) where
  sigma x i :=
    if h : i.val < m then
      x ⟨i.val + m, by omega⟩
    else
      x ⟨i.val - m, by omega⟩
  sigma_add x y i := by
    by_cases h : i.val < m <;> simp [h]
  sigma_smul c x i := by
    by_cases h : i.val < m <;> simp [h]
  sigma_invol x i := by
    by_cases h : i.val < m
    · have h2 : ¬ (i.val + m < m) := by omega
      simp [h, h2]
    · have h2 : i.val - m < m := by omega
      simp [h, h2]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Canonical `Gal(C/R)`-equivariant projection `Res_{C/R}(T^ad_C) -> T^ad` sending
`(u, v)` to `u - v`. -/
def resWeilProj (m : Nat) : RealTorusHom (resWeilTorus m) (anisotropicTorus m) where
  map x i := x ⟨i.val, by omega⟩ - x ⟨i.val + m, by omega⟩
  map_add x y i := by
    dsimp only
    omega
  map_smul c x i := by
    exact (Int.mul_sub c (x ⟨i.val, by omega⟩) (x ⟨i.val + m, by omega⟩)).symm
  map_sigma x i := by
    have h1 : i.val < m := i.isLt
    have h2 : ¬ (i.val + m < m) := by omega
    simp [resWeilTorus, anisotropicTorus, h1, h2]
    omega

/-- Standard basis vector `e_k` in `Z^3`. -/
def basis3 (k : Fin 3) : Fin 3 → Int :=
  fun i => if i = k then 1 else 0

/-- The Killing form `B(X, Y) = tr(ad_X o ad_Y)` of a 3-dimensional Lie algebra bracket. -/
def killingForm (br : (Fin 3 → Int) → (Fin 3 → Int) → (Fin 3 → Int))
    (X Y : Fin 3 → Int) : Int :=
  br X (br Y (basis3 ⟨0, by omega⟩)) ⟨0, by omega⟩ +
  br X (br Y (basis3 ⟨1, by omega⟩)) ⟨1, by omega⟩ +
  br X (br Y (basis3 ⟨2, by omega⟩)) ⟨2, by omega⟩

/-- A Cartan involution of a 3-dimensional real Lie algebra: an additive Lie-algebra
automorphism `theta` of order 2 such that `-B(X, theta(X)) > 0` for all `X != 0`. -/
def IsCartanInvolution3 (br : (Fin 3 → Int) → (Fin 3 → Int) → (Fin 3 → Int))
    (θ : (Fin 3 → Int) → (Fin 3 → Int)) : Prop :=
  (∀ (X Y : Fin 3 → Int) (i : Fin 3), θ (fun j => X j + Y j) i = θ X i + θ Y i) ∧
  (∀ (X Y : Fin 3 → Int) (i : Fin 3), θ (br X Y) i = br (θ X) (θ Y) i) ∧
  (∀ (X : Fin 3 → Int) (i : Fin 3), θ (θ X) i = X i) ∧
  (∀ (X : Fin 3 → Int), (∃ i : Fin 3, X i ≠ 0) → -(killingForm br X (θ X)) > 0)

/-- Compactness of a 3-dimensional real Lie algebra via negative-definiteness of its
Killing form. -/
def IsCompactLieAlg3 (br : (Fin 3 → Int) → (Fin 3 → Int) → (Fin 3 → Int)) : Prop :=
  ∀ (X : Fin 3 → Int), (∃ i : Fin 3, X i ≠ 0) → killingForm br X X < 0

/-- The Lie bracket of `sl_2` in the Chevalley basis `(H, E, F)`. -/
def sl2Bracket (X Y : Fin 3 → Int) : Fin 3 → Int :=
  fun i =>
    match i.val with
    | 0 => X ⟨1, by omega⟩ * Y ⟨2, by omega⟩ - X ⟨2, by omega⟩ * Y ⟨1, by omega⟩
    | 1 => 2 * (X ⟨0, by omega⟩ * Y ⟨1, by omega⟩ - X ⟨1, by omega⟩ * Y ⟨0, by omega⟩)
    | _ => 2 * (X ⟨2, by omega⟩ * Y ⟨0, by omega⟩ - X ⟨0, by omega⟩ * Y ⟨2, by omega⟩)

/-- The Cartan involution `inn(h^ad(i))` on `sl_2`, acting by `(h, e, f) |-> (-h, -f, -e)`. -/
def sl2CartanInv (X : Fin 3 → Int) : Fin 3 → Int :=
  fun i =>
    match i.val with
    | 0 => -(X ⟨0, by omega⟩)
    | 1 => -(X ⟨2, by omega⟩)
    | _ => -(X ⟨1, by omega⟩)

/-- The Lie bracket of the compact real form `so(3)` (the 3D cross product). -/
def so3Bracket (X Y : Fin 3 → Int) : Fin 3 → Int :=
  fun i =>
    match i.val with
    | 0 => X ⟨1, by omega⟩ * Y ⟨2, by omega⟩ - X ⟨2, by omega⟩ * Y ⟨1, by omega⟩
    | 1 => X ⟨2, by omega⟩ * Y ⟨0, by omega⟩ - X ⟨0, by omega⟩ * Y ⟨2, by omega⟩
    | _ => X ⟨0, by omega⟩ * Y ⟨1, by omega⟩ - X ⟨1, by omega⟩ * Y ⟨0, by omega⟩

/-- The anisotropic maximal torus of `PGL_2(R)` (adjoint type `A_1`). -/
def pgl2Torus : RealTorus 1 := anisotropicTorus 1

/-- The anisotropic maximal torus of `SL_2(R)` (simply connected type `A_1`). -/
def sl2Torus : RealTorus 1 := anisotropicTorus 1

/-- The adjoint quotient map `X_*(T_{SL_2}) -> X_*(T_{PGL_2})`, given by multiplication by 2. -/
def sl2AdjointProj : RealTorusHom sl2Torus pgl2Torus where
  map x i := 2 * x i
  map_add x y i := by
    dsimp only
    omega
  map_smul c x i := by
    calc
      2 * (c * x i) = (2 * c) * x i := (Int.mul_assoc 2 c (x i)).symm
      _ = (c * 2) * x i := by rw [Int.mul_comm 2 c]
      _ = c * (2 * x i) := Int.mul_assoc c 2 (x i)
  map_sigma x i := by
    dsimp only [sl2Torus, pgl2Torus, anisotropicTorus]
    omega

/-- The maximal torus `C^*` inside `GL_2(R)` (reductive with 1-dimensional center). -/
def gl2Torus : RealTorus 2 := resWeilTorus 1

/-- The adjoint quotient map `X_*(T_{GL_2}) -> X_*(T_{PGL_2})`, sending `(a, b)` to `a - b`. -/
def gl2AdjointProj : RealTorusHom gl2Torus pgl2Torus := resWeilProj 1

/-- The root system `Phi(A_1) = {+alpha, -alpha}` on `X_*(T_{PGL_2}) = Z`. -/
def a1Roots : List ((Fin 1 → Int) → Int) :=
  [fun x => x ⟨0, by omega⟩, fun x => -(x ⟨0, by omega⟩)]

/-- The standard adjoint Shimura homomorphism `h^ad : S -> PGL_2(R)` with Hodge
cocharacter `mu^ad = 1`. -/
def pgl2ShimuraHom : DeligneHom pgl2Torus where
  map x _ := x ⟨0, by omega⟩ - x ⟨1, by omega⟩
  map_add x y _ := by
    dsimp only
    omega
  map_smul c x _ := by
    exact (Int.mul_sub c (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)).symm
  map_sigma x _ := by
    simp [deligneTorus, pgl2Torus, anisotropicTorus]
    omega

/--
Main theorem (MO-303125): Classification and cocharacter-lifting criterion for real
reductive algebraic groups admitting a Shimura homomorphism `h : S -> G` satisfying
Deligne's axioms (1)-(3).

1. **Exact Cocharacter Lifting Criterion**: For any real torus `T` mapping via `pi` to an
   anisotropic adjoint torus `T^ad`, an adjoint Deligne homomorphism `h^ad : S -> T^ad`
   lifts to `h : S -> T` iff its Hodge cocharacter `mu^ad` lies in `im(pi_*)`. Every lift
   has central weight cocharacter (`w_h in ker(pi_*)`) and induces the same adjoint root
   weights as `h^ad`.
2. **Adjoint Realization and Compact Obstruction**: `PGL_2(R)` satisfies Deligne's axioms
   (1)-(3) on `sl_2` (weights in `{-1, 0, 1}`, Cartan involution `sl2CartanInv`,
   non-compactness of `sl_2`), whereas the compact form `so(3)` fails Axiom (3).
3. **Simple Non-Adjoint Obstruction**: `SL_2(R)` admits no lift of `pgl2ShimuraHom` and
   in fact no non-trivial `h : S -> T_{SL_2}` satisfying Deligne's weight axiom.
4. **Reductive Central-Torus Realization**: `GL_2(R)` lifts `pgl2ShimuraHom` with a
   non-trivial central weight cocharacter.
5. **Universal Weil-Restriction Enlargement**: Every adjoint Deligne homomorphism
   `h^ad : S -> T^ad` of any rank `m` lifts to the reductive enlargement
   `Res_{C/R}(T^ad_C)`.
-/
theorem main :
    (∀ (n m : Nat) (T : RealTorus n) (pi : RealTorusHom T (anisotropicTorus m))
      (hAd : DeligneHom (anisotropicTorus m)) (roots : List ((Fin m → Int) → Int)),
      ((∃ h : DeligneHom T, LiftsHom pi hAd h) ↔
        (∃ μ : Fin n → Int, ∀ i : Fin m, pi.map μ i = hodgeCochar hAd i)) ∧
      (∀ h : DeligneHom T, LiftsHom pi hAd h →
        (∀ i : Fin m, pi.map (weightCochar h) i = 0) ∧
        (∀ α ∈ roots, α (pi.map (hodgeCochar h)) = α (hodgeCochar hAd)))) ∧
    (DeligneWeightAxiom a1Roots pgl2ShimuraHom ∧
      IsCartanInvolution3 sl2Bracket sl2CartanInv ∧
      ¬ IsCompactLieAlg3 sl2Bracket ∧
      IsCompactLieAlg3 so3Bracket) ∧
    ((¬ ∃ h : DeligneHom sl2Torus, LiftsHom sl2AdjointProj pgl2ShimuraHom h) ∧
      (∀ h : DeligneHom sl2Torus,
        DeligneWeightAxiom a1Roots (compHom sl2AdjointProj h) →
        ∀ (x : Fin 2 → Int) (i : Fin 1), h.map x i = 0)) ∧
    (∃ h : DeligneHom gl2Torus,
      LiftsHom gl2AdjointProj pgl2ShimuraHom h ∧
      (∀ i : Fin 1, gl2AdjointProj.map (weightCochar h) i = 0) ∧
      (∃ j : Fin 2, weightCochar h j ≠ 0)) ∧
    (∀ (m : Nat) (hAd : DeligneHom (anisotropicTorus m)),
      ∃ h : DeligneHom (resWeilTorus m), LiftsHom (resWeilProj m) hAd h) := by
  sorry

end OMA.S_mo_303125
