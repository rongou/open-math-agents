import Mathlib.Tactic.Ring

/-!
# Descent of Coherent Sheaves to a Finite Field Extension (mo-279384)

Let `k` be a field and `X` a projective (or finite-type) `k`-variety, with algebraic
closure `k̄`. Given a coherent sheaf `E_{k̄}` on `X_{k̄}`, there exists a finite field
extension `L / k` inside `k̄` and a coherent sheaf `E_L` on `X_L` whose pullback along
`X_{k̄} → X_L` is isomorphic to `E_{k̄}`.

We formalize this spreading-out / finite-extension descent theorem across four parts
(valid over an arbitrary field `k`, not only characteristic zero):

1. **Finite-dimensional algebraic subalgebras and subfields (`Part1`)**:
   Every finite tuple of elements of `K` algebraic over `k` is contained in a single
   finite-dimensional `k`-subalgebra `L ⊆ K` (via single-element generation and finite
   composita); when `k, K` are fields, every nonzero element of `L` satisfying a monic
   polynomial relation with nonzero constant term has its inverse in `L` (so `L` is a
   finite field extension of `k`).

2. **Descent of finite presentation matrices (`Part2`)**:
   Any finite presentation matrix `M` over `S_{k̄}` (represented by finitely many entries
   expanded in a finite basis of homogeneous polynomials or local generators with
   coefficients in `k̄`) descends entrywise to a finite-dimensional `k`-subalgebra `L ⊆ k̄`.

3. **Right-exactness of base change on cokernels (`Part3`)**:
   For any ring homomorphism `φ : R_L → R_K` and presentation matrix `M_L` over `R_L`
   with base change `M_K = φ(M_L)`, the concrete cokernel `Coker R_K r m M_K` satisfies
   the exact universal property of the base change `Coker R_L r m M_L ⊗_{R_L} R_K`:
   `R_K`-linear maps out of `Coker R_K r m M_K` are in canonical bijection with
   `R_L`-linear maps out of `Coker R_L r m M_L` via precomposition with the base-change map.

4. **Affine-cover gluing and cocycle descent (`Part4`)**:
   Given finitely many affine charts with local presentation matrices `M_α` and overlap
   transition matrices `g_{αβ}` satisfying the identity and cocycle conditions over `k̄`,
   all presentations and transition matrices simultaneously descend to a single finite
   extension `L / k` inside `k̄`, preserving the identity and cocycle conditions over `L`.
-/

namespace OMA.S_mo_279384

/-! ## Finite Sums over `Fin n` -/

def finSum {R : Type} [Add R] [Zero R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-! ## Part 1: Finite Algebraic Subalgebras and Subfields -/

structure RingMap (A B : Type) [CommRing A] [CommRing B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y

def IsAlgOver {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) (α : K) : Prop :=
  ∃ (d : Nat) (c : Fin d → k), 1 ≤ d ∧
    α ^ d = finSum d (fun i => ι.toFun (c i) * α ^ i.1)

def IsSubalg {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) (S : K → Prop) : Prop :=
  (∀ a : k, S (ι.toFun a)) ∧
  (∀ x y : K, S x → S y → S (x + y)) ∧
  (∀ x : K, S x → S (-x)) ∧
  (∀ x y : K, S x → S y → S (x * y))

def FinSpanSubalg {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) (S : K → Prop) : Prop :=
  IsSubalg ι S ∧
  ∃ (n : Nat) (b : Fin n → K),
    (∀ i : Fin n, S (b i)) ∧
    (∀ x : K, S x → ∃ c : Fin n → k, x = finSum n (fun i => ι.toFun (c i) * b i))

def HasNonzeroConstPoly {k K : Type} [CommRing k] [CommRing K] (ι : RingMap k K) (x : K) : Prop :=
  ∃ (d : Nat) (c : Fin (d + 1) → k),
    ι.toFun (c ⟨0, Nat.zero_lt_succ d⟩) ≠ 0 ∧
    x ^ (d + 1) + finSum (d + 1) (fun i => ι.toFun (c i) * x ^ i.1) = 0

def Part1 : Prop :=
  (∀ (k K : Type) [CommRing k] [CommRing K] (ι : RingMap k K) (s : Nat) (f : Fin s → K),
    (∀ i : Fin s, IsAlgOver ι (f i)) →
    ∃ S : K → Prop, FinSpanSubalg ι S ∧ ∀ i : Fin s, S (f i)) ∧
  (∀ (k K : Type) [Field k] [Field K] (ι : RingMap k K) (S : K → Prop) (x : K),
    IsSubalg ι S → S x → HasNonzeroConstPoly ι x → S x⁻¹)

/-! ## Part 2: Descent of Finite Presentation Matrices -/

def Part2 : Prop :=
  ∀ (k K : Type) [CommRing k] [CommRing K] (ι : RingMap k K)
    (r m p : Nat) (M : Fin r → Fin m → Fin p → K),
    (∀ i j l, IsAlgOver ι (M i j l)) →
    ∃ (L : K → Prop) (M_L : Fin r → Fin m → Fin p → Subtype L),
      FinSpanSubalg ι L ∧ ∀ i j l, (M_L i j l).val = M i j l

/-! ## Part 3: Right-Exactness of Base Change on Cokernels -/

def CokerRel {R : Type} [CommRing R] {r m : Nat} (M : Fin r → Fin m → R)
    (v w : Fin r → R) : Prop :=
  ∃ u : Fin m → R, ∀ i : Fin r, v i - w i = finSum m (fun j => M i j * u j)

def cokerSetoid {R : Type} [CommRing R] {r m : Nat} (M : Fin r → Fin m → R) :
    Setoid (Fin r → R) where
  r := CokerRel M
  iseqv :=
    { refl := fun v => ⟨fun _ => 0, fun i => by
        have hz : ∀ (n : Nat) (g : Fin n → R), (∀ j, g j = 0) → finSum n g = 0 := by
          intro n
          induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
            intro g hg
            dsimp only [finSum]
            rw [ih _ (fun j => hg _), hg _, add_zero]
        rw [hz m _ (fun j => mul_zero _), sub_self]⟩
      symm := fun {v w} ⟨u, hu⟩ => ⟨fun j => -u j, fun i => by
        have hneg : ∀ (n : Nat) (g : Fin n → R), finSum n (fun j => -(g j)) = -finSum n g := by
          intro n
          induction n with
          | zero => intro _; dsimp only [finSum]; ring
          | succ n ih =>
            intro g
            dsimp only [finSum]
            rw [ih]
            ring
        have hmul : (fun j => M i j * -u j) = (fun j => -(M i j * u j)) := by
          funext j; ring
        rw [hmul, hneg, ← hu i]
        ring⟩
      trans := fun {v w z} ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ => ⟨fun j => u₁ j + u₂ j, fun i => by
        have hadd : ∀ (n : Nat) (g₁ g₂ : Fin n → R),
            finSum n (fun j => g₁ j + g₂ j) = finSum n g₁ + finSum n g₂ := by
          intro n
          induction n with
          | zero => intro _ _; dsimp only [finSum]; ring
          | succ n ih =>
            intro g₁ g₂
            dsimp only [finSum]
            rw [ih]
            ring
        have hmul : (fun j => M i j * (u₁ j + u₂ j)) = (fun j => M i j * u₁ j + M i j * u₂ j) := by
          funext j; ring
        rw [hmul, hadd, ← h₁ i, ← h₂ i]
        ring⟩ }

def Coker (R : Type) [CommRing R] (r m : Nat) (M : Fin r → Fin m → R) : Type :=
  Quotient (cokerSetoid M)

def cokerMk {R : Type} [CommRing R] {r m : Nat} (M : Fin r → Fin m → R)
    (v : Fin r → R) : Coker R r m M :=
  Quotient.mk (cokerSetoid M) v

def cokerAdd {R : Type} [CommRing R] {r m : Nat} {M : Fin r → Fin m → R} :
    Coker R r m M → Coker R r m M → Coker R r m M :=
  Quotient.lift₂ (fun v w => cokerMk M (fun i => v i + w i)) (by
    intro v₁ w₁ v₂ w₂ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
    apply Quotient.sound
    refine ⟨fun j => u₁ j + u₂ j, fun i => ?_⟩
    have hadd : ∀ (n : Nat) (g₁ g₂ : Fin n → R),
        finSum n (fun j => g₁ j + g₂ j) = finSum n g₁ + finSum n g₂ := by
      intro n
      induction n with
      | zero => intro _ _; dsimp only [finSum]; ring
      | succ n ih => intro g₁ g₂; dsimp only [finSum]; rw [ih]; ring
    have hmul : (fun j => M i j * (u₁ j + u₂ j)) = (fun j => M i j * u₁ j + M i j * u₂ j) := by
      funext j; ring
    rw [hmul, hadd, ← h₁ i, ← h₂ i]
    ring)

def cokerSmul {R : Type} [CommRing R] {r m : Nat} {M : Fin r → Fin m → R} (a : R) :
    Coker R r m M → Coker R r m M :=
  Quotient.lift (fun v => cokerMk M (fun i => a * v i)) (by
    intro v₁ v₂ ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨fun j => a * u j, fun i => ?_⟩
    have hsmul : ∀ (n : Nat) (g : Fin n → R),
        finSum n (fun j => a * g j) = a * finSum n g := by
      intro n
      induction n with
      | zero => intro _; dsimp only [finSum]; ring
      | succ n ih => intro g; dsimp only [finSum]; rw [ih]; ring
    have hmul : (fun j => M i j * (a * u j)) = (fun j => a * (M i j * u j)) := by
      funext j; ring
    rw [hmul, hsmul, ← hu i]
    ring)

structure ModAction (R N : Type) [CommRing R] [AddCommGroup N] where
  smul : R → N → N
  smul_zero : ∀ a : R, smul a 0 = 0
  zero_smul : ∀ y : N, smul 0 y = 0
  one_smul : ∀ y : N, smul 1 y = y
  smul_add : ∀ (a : R) (y₁ y₂ : N), smul a (y₁ + y₂) = smul a y₁ + smul a y₂
  add_smul : ∀ (a₁ a₂ : R) (y : N), smul (a₁ + a₂) y = smul a₁ y + smul a₂ y
  mul_smul : ∀ (a₁ a₂ : R) (y : N), smul (a₁ * a₂) y = smul a₁ (smul a₂ y)

structure CokerHom {R N : Type} [CommRing R] [AddCommGroup N]
    (act : ModAction R N) {r m : Nat} (M : Fin r → Fin m → R) where
  toFun : Coker R r m M → N
  map_add : ∀ x y, toFun (cokerAdd x y) = toFun x + toFun y
  map_smul : ∀ (a : R) (x : Coker R r m M), toFun (cokerSmul a x) = act.smul a (toFun x)

def restrictAction {R_L R_K N : Type} [CommRing R_L] [CommRing R_K] [AddCommGroup N]
    (φ : RingMap R_L R_K) (act : ModAction R_K N) : ModAction R_L N where
  smul a y := act.smul (φ.toFun a) y
  smul_zero a := act.smul_zero (φ.toFun a)
  zero_smul y := by rw [φ.map_zero, act.zero_smul]
  one_smul y := by rw [φ.map_one, act.one_smul]
  smul_add a y₁ y₂ := act.smul_add (φ.toFun a) y₁ y₂
  add_smul a₁ a₂ y := by rw [φ.map_add, act.add_smul]
  mul_smul a₁ a₂ y := by rw [φ.map_mul, act.mul_smul]

def baseChangeMap {R_L R_K : Type} [CommRing R_L] [CommRing R_K]
    (φ : RingMap R_L R_K) {r m : Nat} (M_L : Fin r → Fin m → R_L) :
    Coker R_L r m M_L → Coker R_K r m (fun i j => φ.toFun (M_L i j)) :=
  Quotient.lift (fun v => cokerMk (fun i j => φ.toFun (M_L i j)) (fun i => φ.toFun (v i))) (by
    intro v w ⟨u, hu⟩
    apply Quotient.sound
    refine ⟨fun j => φ.toFun (u j), fun i => ?_⟩
    have hsum : ∀ (n : Nat) (g : Fin n → R_L),
        φ.toFun (finSum n g) = finSum n (fun j => φ.toFun (g j)) := by
      intro n
      induction n with
      | zero => intro _; exact φ.map_zero
      | succ n ih =>
        intro g
        dsimp only [finSum]
        rw [φ.map_add, ih]
    have hsub : ∀ a b : R_L, φ.toFun (a - b) = φ.toFun a - φ.toFun b := by
      intro a b
      have h := φ.map_add (a - b) b
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    rw [← hsub, hu i, hsum]
    have hmul : (fun j => φ.toFun (M_L i j * u j)) = (fun j => φ.toFun (M_L i j) * φ.toFun (u j)) := by
      funext j; exact φ.map_mul _ _
    rw [hmul])

def Part3 : Prop :=
  ∀ (R_L R_K N : Type) [CommRing R_L] [CommRing R_K] [AddCommGroup N]
    (φ : RingMap R_L R_K) (act : ModAction R_K N)
    (r m : Nat) (M_L : Fin r → Fin m → R_L),
    let M_K : Fin r → Fin m → R_K := fun i j => φ.toFun (M_L i j)
    ∀ (f : CokerHom (restrictAction φ act) M_L),
      ∃! g : CokerHom act M_K,
        ∀ x : Coker R_L r m M_L, g.toFun (baseChangeMap φ M_L x) = f.toFun x

/-! ## Part 4: Affine-Cover Gluing and Cocycle Descent -/

def matMul {R : Type} [CommRing R] {r : Nat} (A B : Fin r → Fin r → R) : Fin r → Fin r → R :=
  fun i j => finSum r (fun k => A i k * B k j)

def matId {R : Type} [CommRing R] (r : Nat) : Fin r → Fin r → R :=
  fun i j => if i = j then 1 else 0

def Part4 : Prop :=
  ∀ (k K : Type) [CommRing k] [CommRing K] (ι : RingMap k K)
    (N r m : Nat)
    (M : Fin N → Fin r → Fin m → K)
    (g : Fin N → Fin N → Fin r → Fin r → K),
    (∀ α i j, IsAlgOver ι (M α i j)) →
    (∀ α β i j, IsAlgOver ι (g α β i j)) →
    (∀ α, g α α = matId r) →
    (∀ α β γ, matMul (g α β) (g β γ) = g α γ) →
    ∃ (L : K → Prop)
      (M_L : Fin N → Fin r → Fin m → Subtype L)
      (g_L : Fin N → Fin N → Fin r → Fin r → Subtype L),
      FinSpanSubalg ι L ∧
      (∀ α i j, (M_L α i j).val = M α i j) ∧
      (∀ α β i j, (g_L α β i j).val = g α β i j) ∧
      (∀ α i j, (g_L α α i j).val = matId r i j) ∧
      (∀ α β γ i j,
        finSum r (fun t => (g_L α β i t).val * (g_L β γ t j).val) = (g_L α γ i j).val)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_279384
