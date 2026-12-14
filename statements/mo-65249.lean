import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# MathOverflow 65249: Sheaf Cohomology and Inverse Limits (EGA $0_{\text{III}}$ 13.3.1 / Milnor $\varprojlim^1$ Exact Sequence)

Grothendieck's lemma in EGA $0_{\text{III}}$ 13.3.1 compares the cohomology of an inverse limit of
sheaves $\mathcal{F} = \varprojlim_n \mathcal{F}_n$ with the inverse limit of their cohomologies
$\varprojlim_n H^q(X, \mathcal{F}_n)$ under Mittag-Leffler (ML) conditions. As noted in the
question, replacing the ad hoc Godement/flasque manipulation by the derived functor
$\varprojlim^1$ of the inverse limit yields a completely conceptual proof via the Milnor
$\varprojlim^1$ exact sequence for inverse systems of cochain complexes:

1. **Mittag-Leffler vanishing**: For any inverse system $(A_n, t_n)_{n \in \mathbb{N}}$ of abelian
   groups, surjective transition maps imply the Mittag-Leffler condition, and the Mittag-Leffler
   condition implies $\varprojlim^1_n A_n = 0$ (where $\varprojlim_n A_n = \ker \Delta$ and
   $\varprojlim^1_n A_n = \operatorname{coker} \Delta$ for the Roos shift
   $\Delta((a_n)_n) = (a_n - t_n(a_{n+1}))_n$).
2. **Degree-0 isomorphism**: For any inverse system of cochain complexes $(C_n^\bullet, d_n, t_n)$,
   the canonical map $H^0(\varprojlim_n C_n^\bullet) \to \varprojlim_n H^0(C_n^\bullet)$ is always
   an isomorphism (bijective `AddMonoidHom`).
3. **Milnor $\varprojlim^1$ exact sequence**: Whenever each degree $(C_n^p)_n$ satisfies the
   Mittag-Leffler condition (in particular, when the transition maps $C_{n+1}^p \to C_n^p$ are
   surjective), for every $q \in \mathbb{N}$ there is a short exact sequence
   $$0 \longrightarrow \varprojlim\nolimits^1_n H^q(C_n^\bullet)
     \xrightarrow{\;\iota\;} H^{q+1}(\varprojlim\nolimits_n C_n^\bullet)
     \xrightarrow{\;\pi\;} \varprojlim\nolimits_n H^{q+1}(C_n^\bullet) \longrightarrow 0$$
   where $\pi$ is the canonical comparison homomorphism.
4. **EGA $0_{\text{III}}$ 13.3.1 isomorphism**: Under the same degree-wise Mittag-Leffler
   assumption on $(C_n^\bullet)$, if $(H^q(C_n^\bullet))_n$ also satisfies the Mittag-Leffler
   condition, then the canonical map
   $H^{q+1}(\varprojlim_n C_n^\bullet) \xrightarrow{\sim} \varprojlim_n H^{q+1}(C_n^\bullet)$
   is an isomorphism (bijective `AddMonoidHom`).
-/

namespace OMA.S_mo_65249

/-- An inverse system of abelian groups indexed by `ℕ`, with transition homomorphisms
`t n : A (n + 1) →+ A n`. -/
structure InvSystem : Type 1 where
  A : ℕ → Type
  [inst : ∀ n, AddCommGroup (A n)]
  t : ∀ n, A (n + 1) →+ A n

instance (S : InvSystem) (n : ℕ) : AddCommGroup (S.A n) := S.inst n

/-- The iterated transition homomorphism `A (m + k) →+ A m` obtained by composing `k` steps. -/
def InvSystem.transStep (S : InvSystem) : ∀ (m k : ℕ), S.A (m + k) →+ S.A m
  | _, 0 => AddMonoidHom.id _
  | m, k + 1 => (S.transStep m k).comp (S.t (m + k))

/-- The Mittag-Leffler condition for an inverse system `(A_n, t_n)`: for every `m`, the images of
`A (m + j) → A m` stabilize for all sufficiently large `j ≥ k`. -/
def InvSystem.IsMittagLeffler (S : InvSystem) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ j : ℕ, k ≤ j →
    (S.transStep m j).range = (S.transStep m k).range

/-- The Roos shift homomorphism `Δ : (∀ n, A n) →+ (∀ n, A n)` sending
`a ↦ fun n => a n - t n (a (n + 1))`. -/
def InvSystem.roosShift (S : InvSystem) : (∀ n, S.A n) →+ (∀ n, S.A n) where
  toFun a n := a n - S.t n (a (n + 1))
  map_zero' := by
    funext n
    simp
  map_add' a b := by
    funext n
    simp only [Pi.add_apply, map_add]
    exact add_sub_add_comm (a n) (b n) (S.t n (a (n + 1))) (S.t n (b (n + 1)))

/-- The inverse limit `lim_n A_n`, realized as `ker Δ` inside `∀ n, A n`. -/
abbrev InvSystem.InvLim (S : InvSystem) : Type :=
  S.roosShift.ker

/-- The first derived inverse limit `lim¹_n A_n`, realized as `coker Δ = (∀ n, A n) ⧸ range Δ`. -/
abbrev InvSystem.LimOne (S : InvSystem) : Type :=
  (∀ n, S.A n) ⧸ S.roosShift.range

/-- An inverse system of cochain complexes `(C_n^q, d_n^q, t_n^q)` indexed by `n, q : ℕ`. -/
structure InvCochainSystem : Type 1 where
  C : ℕ → ℕ → Type
  [inst : ∀ n q, AddCommGroup (C n q)]
  d : ∀ n q, C n q →+ C n (q + 1)
  d_comp_d : ∀ n q x, d n (q + 1) (d n q x) = 0
  t : ∀ n q, C (n + 1) q →+ C n q
  t_comm_d : ∀ n q x, t n (q + 1) (d (n + 1) q x) = d n q (t n q x)

instance (K : InvCochainSystem) (n q : ℕ) : AddCommGroup (K.C n q) := K.inst n q

/-- The degree-`q` inverse system `(C_n^q, t_n^q)_{n ∈ ℕ}` of an inverse system of cochain complexes. -/
abbrev InvCochainSystem.degSys (K : InvCochainSystem) (q : ℕ) : InvSystem where
  A n := K.C n q
  t n := K.t n q

/-- The cocycle subgroup `Z^q(C_n) = ker(d_n^q)` at level `n` and degree `q`. -/
abbrev InvCochainSystem.Z (K : InvCochainSystem) (n q : ℕ) : AddSubgroup (K.C n q) :=
  (K.d n q).ker

/-- The coboundary subgroup `B^q(C_n) ≤ Z^q(C_n)` (trivial at `q = 0`, image of `d_n^{q-1}` at `q ≥ 1`). -/
def InvCochainSystem.B (K : InvCochainSystem) (n : ℕ) :
    (q : ℕ) → AddSubgroup (K.Z n q)
  | 0 => ⊥
  | q + 1 => (K.d n q).range.comap (K.Z n (q + 1)).subtype

/-- The degree-`q` cohomology group `H^q(C_n) = Z^q(C_n) ⧸ B^q(C_n)`. -/
abbrev InvCochainSystem.H (K : InvCochainSystem) (n q : ℕ) : Type :=
  K.Z n q ⧸ K.B n q

/-- The transition homomorphism `H^q(C_{n+1}) →+ H^q(C_n)` induced by `t_n^q`. -/
def InvCochainSystem.HMap (K : InvCochainSystem) (n q : ℕ) :
    K.H (n + 1) q →+ K.H n q :=
  QuotientAddGroup.map (K.B (n + 1) q) (K.B n q)
    { toFun := fun z => ⟨K.t n q z.1, by
        change K.d n q (K.t n q z.1) = 0
        rw [← K.t_comm_d, z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
    (by
      cases q with
      | zero => simp [InvCochainSystem.B]
      | succ q =>
        rintro z ⟨x, hx⟩
        exact ⟨K.t n q x, by
          change K.d n q (K.t n q x) = K.t n (q + 1) z.1
          rw [← K.t_comm_d, hx]; rfl⟩)

/-- The inverse system `(H^q(C_n), HMap_n^q)_{n ∈ ℕ}` of degree-`q` cohomologies. -/
def InvCochainSystem.cohomSys (K : InvCochainSystem) (q : ℕ) : InvSystem where
  A n := K.H n q
  t n := K.HMap n q

/-- The differential `d_lim^q : (lim_n C_n^q) →+ (lim_n C_n^{q+1})` on the inverse limit complex. -/
def InvCochainSystem.limD (K : InvCochainSystem) (q : ℕ) :
    (K.degSys q).InvLim →+ (K.degSys (q + 1)).InvLim where
  toFun x := ⟨fun n => K.d n q (x.1 n), by
    funext n
    change K.d n q (x.1 n) - K.t n (q + 1) (K.d (n + 1) q (x.1 (n + 1))) = 0
    rw [K.t_comm_d, ← map_sub]
    have hx : x.1 n - K.t n q (x.1 (n + 1)) = 0 := congrFun x.2 n
    rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (K.d n q))
  map_add' x y := Subtype.ext (funext fun n => map_add (K.d n q) (x.1 n) (y.1 n))

/-- The cocycle subgroup `Z^q(lim_n C_n) = ker(d_lim^q)`. -/
abbrev InvCochainSystem.limZ (K : InvCochainSystem) (q : ℕ) :
    AddSubgroup (K.degSys q).InvLim :=
  (K.limD q).ker

/-- The coboundary subgroup `B^q(lim_n C_n) ≤ Z^q(lim_n C_n)`. -/
def InvCochainSystem.limB (K : InvCochainSystem) :
    (q : ℕ) → AddSubgroup (K.limZ q)
  | 0 => ⊥
  | q + 1 => (K.limD q).range.comap (K.limZ (q + 1)).subtype

/-- The degree-`q` cohomology group `H^q(lim_n C_n) = Z^q(lim_n C_n) ⧸ B^q(lim_n C_n)`. -/
abbrev InvCochainSystem.limH (K : InvCochainSystem) (q : ℕ) : Type :=
  K.limZ q ⧸ K.limB q

/-- The canonical comparison homomorphism `H^q(lim_n C_n) →+ lim_n H^q(C_n)`. -/
def InvCochainSystem.compareH (K : InvCochainSystem) (q : ℕ) :
    K.limH q →+ (K.cohomSys q).InvLim :=
  QuotientAddGroup.lift (K.limB q)
    { toFun := fun z =>
        ⟨fun n => QuotientAddGroup.mk ⟨z.1.1 n, by
            have hz : K.limD q z.1 = 0 := z.2
            exact congrFun (congrArg Subtype.val hz) n⟩, by
          funext n
          change (QuotientAddGroup.mk _ : K.H n q) - QuotientAddGroup.mk _ = 0
          rw [sub_eq_zero]
          apply congrArg QuotientAddGroup.mk
          apply Subtype.ext
          have hx : z.1.1 n - K.t n q (z.1.1 (n + 1)) = 0 := congrFun z.1.2 n
          exact sub_eq_zero.mp hx⟩
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
    (by
      cases q with
      | zero =>
        intro z hz
        have hz0 : z = 0 := AddSubgroup.mem_bot.mp hz
        subst hz0
        exact Subtype.ext (funext fun _ => rfl)
      | succ q =>
        rintro z ⟨x, hx⟩
        apply Subtype.ext
        funext n
        change QuotientAddGroup.mk _ = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨x.1 n, congrFun (congrArg Subtype.val hx) n⟩)

theorem main :
    (∀ S : InvSystem,
      ((∀ n, Function.Surjective (S.t n)) → S.IsMittagLeffler) ∧
      (S.IsMittagLeffler → Subsingleton S.LimOne)) ∧
    (∀ K : InvCochainSystem, Function.Bijective (K.compareH 0)) ∧
    (∀ K : InvCochainSystem, (∀ p : ℕ, (K.degSys p).IsMittagLeffler) →
      ∀ q : ℕ,
        ∃ ι : (K.cohomSys q).LimOne →+ K.limH (q + 1),
          Function.Injective ι ∧
          Function.Surjective (K.compareH (q + 1)) ∧
          ι.range = (K.compareH (q + 1)).ker) ∧
    (∀ K : InvCochainSystem, (∀ p : ℕ, (K.degSys p).IsMittagLeffler) →
      ∀ q : ℕ, (K.cohomSys q).IsMittagLeffler →
        Function.Bijective (K.compareH (q + 1))) := by
  sorry

end OMA.S_mo_65249
