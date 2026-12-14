import Mathlib.Order.Zorn

/-!
# MathOverflow 415783: Every Tannakian Category Over an Algebraically Closed Field Is Neutral

Ref: https://mathoverflow.net/questions/415783

Deligne's letter of November 30, 2011 (appended to Deligne-Milne, *Tannakian Categories*)
explains how to pass from Deligne's Corollaire 6.20 — which gives neutrality and
uniqueness up to isomorphism of fibre functors for finitely tensor-generated Tannakian
subcategories over an algebraically closed field — to the neutrality of an arbitrary
Tannakian category over an algebraically closed field.

The proof rests on two pillars formalized here:
1. **Deligne's Noetherian T1 Inverse Limit Theorem**: Any directed inverse system of
   nonempty Noetherian T1 spaces with continuous closed transition maps admits a minimal
   nonempty closed subsystem whose transition maps are surjective and whose fibers are
   singletons, yielding a nonempty inverse limit.
2. **Zorn's Lemma Extension to the Whole Category**: Given a Tannakian category over an
   algebraically closed field where finitely tensor-generated subcategories are neutral
   and one-step extension spaces form directed Noetherian T1 inverse systems with
   continuous closed restriction maps, every fibre functor on a Tannakian subcategory
   extends by one object and therefore extends to a global fibre functor on the entire
   Tannakian category.
3. **Sharpness of Noetherianity**: Without the Noetherian hypothesis, a directed inverse
   system of nonempty T1 spaces with continuous closed transition maps can have empty
   inverse limit.
-/

namespace OMA.S_mo_415783

/-- A nonempty T1 Noetherian topological space specified by its family of closed sets. -/
structure NoethT1Space where
  Carrier : Type
  nonempty : Nonempty Carrier
  IsClosed : (Carrier → Prop) → Prop
  closed_univ : IsClosed (fun _ => True)
  closed_sInter : ∀ (F : (Carrier → Prop) → Prop),
    (∀ S, F S → IsClosed S) → IsClosed (fun x => ∀ S, F S → S x)
  closed_singleton : ∀ x : Carrier, IsClosed (fun y => y = x)
  noetherian : ∀ (F : (Carrier → Prop) → Prop),
    (∃ S, F S) → (∀ S, F S → IsClosed S) →
    ∃ M, F M ∧ ∀ S, F S → (∀ x, S x → M x) → (∀ x, M x → S x)

/-- A nonempty directed preorder indexing an inverse system. -/
structure DirectedPreorder where
  Idx : Type
  nonempty : Nonempty Idx
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

/-- A directed inverse system of nonempty Noetherian T1 spaces with continuous closed maps. -/
structure ClosedContInvSystem (I : DirectedPreorder) where
  space : I.Idx → NoethT1Space
  map : ∀ {i j : I.Idx}, I.le i j → (space j).Carrier → (space i).Carrier
  map_refl : ∀ (i : I.Idx) (x : (space i).Carrier), map (I.le_refl i) x = x
  map_comp : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k)
    (x : (space k).Carrier), map hij (map hjk x) = map (I.le_trans hij hjk) x
  map_continuous : ∀ {i j : I.Idx} (hij : I.le i j) (S : (space i).Carrier → Prop),
    (space i).IsClosed S → (space j).IsClosed (fun x => S (map hij x))
  map_closed : ∀ {i j : I.Idx} (hij : I.le i j) (S : (space j).Carrier → Prop),
    (space j).IsClosed S → (space i).IsClosed (fun y => ∃ x, S x ∧ map hij x = y)

/-- A compatible element of the inverse limit of a directed inverse system. -/
def IsCompatibleSection {I : DirectedPreorder} (S : ClosedContInvSystem I)
    (x : ∀ i : I.Idx, (S.space i).Carrier) : Prop :=
  ∀ {i j : I.Idx} (hij : I.le i j), S.map hij (x j) = x i

/-- The directed preorder of finitely generated Tannakian subcategories contained in `α`. -/
def finGenPreorder (Obj : Type) (IsFinGen : (Obj → Prop) → Prop)
    (base : Obj → Prop) (hbase : IsFinGen base)
    (α : Obj → Prop) (hble : ∀ x, base x → α x)
    (hdir : ∀ β₁ β₂, IsFinGen β₁ → (∀ x, β₁ x → α x) →
      IsFinGen β₂ → (∀ x, β₂ x → α x) →
      ∃ β₃, IsFinGen β₃ ∧ (∀ x, β₃ x → α x) ∧ (∀ x, β₁ x → β₃ x) ∧ (∀ x, β₂ x → β₃ x)) :
    DirectedPreorder :=
  { Idx := { β : Obj → Prop // IsFinGen β ∧ ∀ x, β x → α x }
    nonempty := ⟨⟨base, hbase, hble⟩⟩
    le := fun i j => ∀ x, i.1 x → j.1 x
    le_refl := fun _ _ hx => hx
    le_trans := fun hij hjk _ hx => hjk _ (hij _ hx)
    directed := fun i j =>
      Exists.elim (hdir i.1 j.1 i.2.1 i.2.2 j.2.1 j.2.2)
        (fun β₃ h => ⟨⟨β₃, h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩) }

/--
Axiomatic data of a Tannakian category over an algebraically closed field as in
Deligne's November 30, 2011 letter:
- Tannakian subcategories (`IsTannSubcat`) and finitely tensor-generated ones (`IsFinGen`);
- Fibre functors (`Fib`) with functorial restriction (`res`) and gluing along chains;
- Neutrality of finitely generated subcategories (Corollaire 6.20);
- For every partial fibre functor `(α, ω)` and object `X`, a directed inverse system of
  Noetherian T1 extension spaces over finitely generated `β ⊆ α` whose compatible sections
  glue to an extension of `ω` to `⟨α, X⟩`.
-/
structure TannakianNeutralityData where
  Obj : Type
  IsTannSubcat : (Obj → Prop) → Prop
  IsFinGen : (Obj → Prop) → Prop
  fingen_subcat : ∀ α, IsFinGen α → IsTannSubcat α
  univ_subcat : IsTannSubcat (fun _ => True)
  base : Obj → Prop
  base_fingen : IsFinGen base
  base_le : ∀ α, IsTannSubcat α → ∀ x, base x → α x
  fingen_directed : ∀ α, IsTannSubcat α →
    ∀ β₁ β₂, IsFinGen β₁ → (∀ x, β₁ x → α x) →
      IsFinGen β₂ → (∀ x, β₂ x → α x) →
      ∃ β₃, IsFinGen β₃ ∧ (∀ x, β₃ x → α x) ∧ (∀ x, β₁ x → β₃ x) ∧ (∀ x, β₂ x → β₃ x)
  adjoin : (Obj → Prop) → Obj → (Obj → Prop)
  adjoin_subcat : ∀ α X, IsTannSubcat α → IsTannSubcat (adjoin α X)
  le_adjoin : ∀ α X x, α x → adjoin α X x
  mem_adjoin : ∀ α X, adjoin α X X
  Fib : (α : Obj → Prop) → IsTannSubcat α → Type
  res : ∀ {α β : Obj → Prop} (hα : IsTannSubcat α) (hβ : IsTannSubcat β),
    (∀ x, α x → β x) → Fib β hβ → Fib α hα
  res_refl : ∀ {α : Obj → Prop} (hα : IsTannSubcat α) (ω : Fib α hα),
    res hα hα (fun _ hx => hx) ω = ω
  res_comp : ∀ {α β γ : Obj → Prop} (hα : IsTannSubcat α) (hβ : IsTannSubcat β)
    (hγ : IsTannSubcat γ) (h1 : ∀ x, α x → β x) (h2 : ∀ x, β x → γ x) (ω : Fib γ hγ),
    res hα hβ h1 (res hβ hγ h2 ω) = res hα hγ (fun x hx => h2 x (h1 x hx)) ω
  chain_glue : ∀ (J : Type) (_ : Nonempty J)
    (sub : J → Obj → Prop) (hsub : ∀ j, IsTannSubcat (sub j))
    (fib : ∀ j, Fib (sub j) (hsub j)),
    (∀ j₁ j₂, (∀ x, sub j₁ x → sub j₂ x) ∨ (∀ x, sub j₂ x → sub j₁ x)) →
    (∀ j₁ j₂ (h : ∀ x, sub j₁ x → sub j₂ x), res (hsub j₁) (hsub j₂) h (fib j₂) = fib j₁) →
    ∃ (hU : IsTannSubcat (fun x => ∃ j, sub j x))
      (ωU : Fib (fun x => ∃ j, sub j x) hU),
      ∀ j, res (hsub j) hU (fun _ hx => ⟨j, hx⟩) ωU = fib j
  fingen_neutral : ∀ α (hf : IsFinGen α), Nonempty (Fib α (fingen_subcat α hf))
  ext_system : ∀ (α : Obj → Prop) (hα : IsTannSubcat α), Fib α hα → Obj →
    ClosedContInvSystem
      (finGenPreorder Obj IsFinGen base base_fingen α (base_le α hα) (fingen_directed α hα))
  ext_glue : ∀ (α : Obj → Prop) (hα : IsTannSubcat α) (ω : Fib α hα) (X : Obj)
    (s : ∀ i, ((ext_system α hα ω X).space i).Carrier),
    IsCompatibleSection (ext_system α hα ω X) s →
    ∃ ω' : Fib (adjoin α X) (adjoin_subcat α X hα),
      res hα (adjoin_subcat α X hα) (le_adjoin α X) ω' = ω

theorem main :
    (∀ (I : DirectedPreorder) (S : ClosedContInvSystem I),
      (∃ A : ∀ i : I.Idx, (S.space i).Carrier → Prop,
        (∀ i, (S.space i).IsClosed (A i)) ∧
        (∀ i, ∃ x, A i x) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (x : (S.space j).Carrier),
          A j x → A i (S.map hij x)) ∧
        (∀ {i j : I.Idx} (hij : I.le i j) (y : (S.space i).Carrier),
          A i y → ∃ x, A j x ∧ S.map hij x = y) ∧
        (∀ i x y, A i x → A i y → x = y)) ∧
      (∃ x : ∀ i : I.Idx, (S.space i).Carrier, IsCompatibleSection S x)) ∧
    (∀ (T : TannakianNeutralityData) (α : T.Obj → Prop) (hα : T.IsTannSubcat α)
      (ω : T.Fib α hα) (X : T.Obj),
      ∃ ω' : T.Fib (T.adjoin α X) (T.adjoin_subcat α X hα),
        T.res hα (T.adjoin_subcat α X hα) (T.le_adjoin α X) ω' = ω) ∧
    (∀ (T : TannakianNeutralityData),
      (∀ (α : T.Obj → Prop) (hα : T.IsTannSubcat α) (ω : T.Fib α hα),
        ∃ ω_top : T.Fib (fun _ => True) T.univ_subcat,
          T.res hα T.univ_subcat (fun _ _ => trivial) ω_top = ω) ∧
      Nonempty (T.Fib (fun _ => True) T.univ_subcat)) ∧
    (¬ ∃ x : ℕ → ℕ, (∀ n, n ≤ x n) ∧ ∀ {n m : ℕ}, n ≤ m → x m = x n) := by
  sorry

end OMA.S_mo_415783
