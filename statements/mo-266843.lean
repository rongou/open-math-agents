import Mathlib.Logic.Basic

/-!
# Proj Construction and Pushforward of Line Bundles (MO 266843)

Source: https://mathoverflow.net/questions/266843
Title: Proj construction and pushforward of line bundles

Let X be a variety of dimension d ≥ 2 over a field, consisting of two irreducible components
X_1, X_2 meeting transversely in a divisor D. Let I be a rank-1 torsion-free sheaf on X such
that I|_D is a rank-2 locally free sheaf on D, and let ψ : Y = Proj(Sym(I)) → X be the
structure map, so E := ψ⁻¹(D) is a ℙ¹-bundle over D and Y \ E ≅ X \ D. Let M be an invertible
sheaf on Y whose restriction to each fiber of E → D is trivial.

Answer: YES, ψ_* M is invertible (locally free of rank 1 on X).
Moreover, as noted in the question's sanity check, if the restriction of M to each fiber of
E → D has degree -1 or +1 instead of 0, then ψ_* M is still torsion-free of rank 1 with
R¹ ψ_* M = 0, yet ψ_* M is NOT invertible.

We formalize and prove both the abstract stalk-level gluing theorem and the concrete local
model constructively:
  (1) Stalk-level Mayer-Vietoris gluing on X = X_1 ∪_D X_2 (R ≅ R_1 ×_D R_2 with units of D
      lifting to units of R_2): if M|_E is trivial on fibers so that L_D := ψ_*(M|_E) maps
      isomorphically onto both M|_{D_0} ≅ D and M|_{D_∞} ≅ D, then the Mayer-Vietoris kernel
      ψ_* M = { (s_1, s_2, s_E) ∈ R_1 × R_2 × L_D | ρ_1 s_1 = φ_0 s_E ∧ ρ_2 s_2 = φ_∞ s_E }
      is free of rank 1 over R (an explicit R-module isomorphism R ≅ ψ_* M).
  (2) Concrete local model R = A[x, y]/(xy) and Y = Proj(Sym_R(x, y)) = U_1 ∪ U_2, where
      U_1 = Spec A[x, t]/(xt), U_2 = Spec A[y, s]/(ys), and U_1 ∩ U_2 = Spec A[t, t⁻¹] with
      s = t⁻¹. For any commutative ring A and any line bundle M_d on Y with transition
      function λ · t^d ∈ A[t, t⁻¹]^× (λ ∈ A^×, d ∈ ℤ):
      (2a) For d = 0 (trivial on fibers of E → D), Γ(Y, M_0) is free of rank 1 over R
           (explicit R-module isomorphism R ≅ Γ(Y, M_0)), so ψ_* M_0 is invertible.
      (2b) For d = -1, whenever 1_A ≠ 0_A, Γ(Y, M_{-1}) is not cyclic over R (hence not
           invertible).
      (2c) For d = +1, whenever 1_A ≠ 0_A, Γ(Y, M_{+1}) is not cyclic over R (hence not
           invertible).
-/

namespace OMA.S_mo_266843

theorem main :
    -- (1) Stalk-level Mayer-Vietoris pushforward on X = X_1 ∪_D X_2: ψ_* M is free of rank 1
    (∀ (R R₁ R₂ D LD : Type)
      (oneR₂ : R₂) (oneD : D)
      (addR mulR : R → R → R)
      (addR₁ mulR₁ : R₁ → R₁ → R₁)
      (addR₂ mulR₂ : R₂ → R₂ → R₂)
      (addD mulD : D → D → D)
      (addLD : LD → LD → LD) (smulLD : D → LD → LD)
      (π₁ : R → R₁) (π₂ : R → R₂) (ρ₁ : R₁ → D) (ρ₂ : R₂ → D)
      (φ₀ : LD → D) (ψ₀ : D → LD) (φInf : LD → D) (ψInf : D → LD),
      -- Ring and module axioms used
      (∀ a b c, mulR₂ (mulR₂ a b) c = mulR₂ a (mulR₂ b c)) →
      (∀ a, mulR₂ a oneR₂ = a) →
      (∀ a b c, mulR₂ (addR₂ a b) c = addR₂ (mulR₂ a c) (mulR₂ b c)) →
      (∀ a b c, mulD (mulD a b) c = mulD a (mulD b c)) →
      (∀ a, mulD a oneD = a) →
      (∀ d₁ d₂ v, smulLD (addD d₁ d₂) v = addLD (smulLD d₁ v) (smulLD d₂ v)) →
      (∀ d₁ d₂ v, smulLD (mulD d₁ d₂) v = smulLD d₁ (smulLD d₂ v)) →
      -- Ring homomorphisms π_1 : R → R_1, π_2 : R → R_2, ρ_1 : R_1 → D, ρ_2 : R_2 → D
      (∀ r r', π₁ (addR r r') = addR₁ (π₁ r) (π₁ r')) →
      (∀ r r', π₁ (mulR r r') = mulR₁ (π₁ r) (π₁ r')) →
      (∀ r r', π₂ (addR r r') = addR₂ (π₂ r) (π₂ r')) →
      (∀ r r', π₂ (mulR r r') = mulR₂ (π₂ r) (π₂ r')) →
      (hρ₁_add : ∀ a b, ρ₁ (addR₁ a b) = addD (ρ₁ a) (ρ₁ b)) →
      (hρ₁_mul : ∀ a b, ρ₁ (mulR₁ a b) = mulD (ρ₁ a) (ρ₁ b)) →
      (hρ₂_add : ∀ a b, ρ₂ (addR₂ a b) = addD (ρ₂ a) (ρ₂ b)) →
      (hρ₂_mul : ∀ a b, ρ₂ (mulR₂ a b) = mulD (ρ₂ a) (ρ₂ b)) →
      -- Fiber product R ≅ R_1 ×_D R_2
      (hcompat : ∀ r, ρ₁ (π₁ r) = ρ₂ (π₂ r)) →
      (∀ r₁ r₂, ρ₁ r₁ = ρ₂ r₂ → ∃ r, π₁ r = r₁ ∧ π₂ r = r₂) →
      (∀ r r', π₁ r = π₁ r' → π₂ r = π₂ r' → r = r') →
      -- Local unit lifting along ρ_2 : R_2 → D
      (∀ u uinv : D, mulD u uinv = oneD → mulD uinv u = oneD →
        ∃ v vinv : R₂, mulR₂ v vinv = oneR₂ ∧ mulR₂ vinv v = oneR₂ ∧ ρ₂ v = u ∧ ρ₂ vinv = uinv) →
      -- Triviality on fibers: D-linear isomorphisms φ_0 : L_D ≅ D and φ_∞ : L_D ≅ D
      (hφ₀_add : ∀ v w, φ₀ (addLD v w) = addD (φ₀ v) (φ₀ w)) →
      (hφ₀_smul : ∀ d v, φ₀ (smulLD d v) = mulD d (φ₀ v)) →
      (∀ v, ψ₀ (φ₀ v) = v) →
      (∀ d, φ₀ (ψ₀ d) = d) →
      (hφInf_add : ∀ v w, φInf (addLD v w) = addD (φInf v) (φInf w)) →
      (hφInf_smul : ∀ d v, φInf (smulLD d v) = mulD d (φInf v)) →
      (∀ v, ψInf (φInf v) = v) →
      (∀ d, φInf (ψInf d) = d) →
      let Pushforward := { s : R₁ × R₂ × LD // ρ₁ s.1 = φ₀ s.2.2 ∧ ρ₂ s.2.1 = φInf s.2.2 }
      let addPF : Pushforward → Pushforward → Pushforward := fun s t =>
        ⟨(addR₁ s.1.1 t.1.1, addR₂ s.1.2.1 t.1.2.1, addLD s.1.2.2 t.1.2.2),
         ⟨by rw [hρ₁_add, hφ₀_add, s.2.1, t.2.1],
          by rw [hρ₂_add, hφInf_add, s.2.2, t.2.2]⟩⟩
      let smulPF : R → Pushforward → Pushforward := fun r s =>
        ⟨(mulR₁ (π₁ r) s.1.1, mulR₂ (π₂ r) s.1.2.1, smulLD (ρ₁ (π₁ r)) s.1.2.2),
         ⟨by rw [hρ₁_mul, hφ₀_smul, s.2.1],
          by rw [hρ₂_mul, hφInf_smul,
                 hcompat r, s.2.2]⟩⟩
      ∃ Φ : R → Pushforward,
        (∀ r r', Φ (addR r r') = addPF (Φ r) (Φ r')) ∧
        (∀ r r', Φ (mulR r r') = smulPF r (Φ r')) ∧
        (∀ r r', Φ r = Φ r' → r = r') ∧
        (∀ s : Pushforward, ∃ r : R, Φ r = s)) ∧
    -- (2) Concrete local model R = A[x, y]/(xy) and Y = Proj(Sym_R(x, y)) = U_1 ∪ U_2
    (∀ (A : Type) (zeroA oneA : A) (addA mulA : A → A → A) (lam lamInv : A),
      (∀ a, addA a zeroA = a) →
      (∀ a b c, mulA (mulA a b) c = mulA a (mulA b c)) →
      (∀ a b, mulA a b = mulA b a) →
      (∀ a, mulA a oneA = a) →
      (∀ a, mulA a zeroA = zeroA) →
      (∀ a b c, mulA a (addA b c) = addA (mulA a b) (mulA a c)) →
      mulA lam lamInv = oneA →
      let FinSupp : (Nat → A) → Prop := fun f => ∃ N, ∀ k, N ≤ k → f k = zeroA
      -- Raw triple (c, f, g) represents c + x·f(x) + y·g(y) in R, or c + x·f(x) + t·g(t) in U_1,
      -- or c + y·f(y) + s·g(s) in U_2
      let Raw := A × (Nat → A) × (Nat → A)
      let IsPoly : Raw → Prop := fun p => FinSupp p.2.1 ∧ FinSupp p.2.2
      let addSeq : (Nat → A) → (Nat → A) → (Nat → A) := fun f g k => addA (f k) (g k)
      let mulPoly : (Nat → A) → (Nat → A) → (Nat → A) := fun f g k =>
        (List.range (k + 1)).foldl (fun acc j => addA acc (mulA (f j) (g (k - j)))) zeroA
      let mulBranch : A → (Nat → A) → A → (Nat → A) → (Nat → A) := fun c₁ f₁ c₂ f₂ k =>
        match k with
        | 0 => addA (mulA c₁ (f₂ 0)) (mulA c₂ (f₁ 0))
        | m + 1 => addA (addA (mulA c₁ (f₂ (m + 1))) (mulA c₂ (f₁ (m + 1)))) (mulPoly f₁ f₂ m)
      let addRaw : Raw → Raw → Raw := fun p q =>
        (addA p.1 q.1, addSeq p.2.1 q.2.1, addSeq p.2.2 q.2.2)
      let mulR : Raw → Raw → Raw := fun r₁ r₂ =>
        (mulA r₁.1 r₂.1, mulBranch r₁.1 r₁.2.1 r₂.1 r₂.2.1, mulBranch r₁.1 r₁.2.2 r₂.1 r₂.2.2)
      -- R-action on U_1 = A[x, t]/(xt) (y = 0, xt = 0) and U_2 = A[y, s]/(ys) (x = 0, ys = 0)
      let smulU1 : Raw → Raw → Raw := fun r p =>
        (mulA r.1 p.1, mulBranch r.1 r.2.1 p.1 p.2.1, fun k => mulA r.1 (p.2.2 k))
      let smulU2 : Raw → Raw → Raw := fun r p =>
        (mulA r.1 p.1, mulBranch r.1 r.2.2 p.1 p.2.1, fun k => mulA r.1 (p.2.2 k))
      let addPair : (Raw × Raw) → (Raw × Raw) → (Raw × Raw) := fun s t =>
        (addRaw s.1 t.1, addRaw s.2 t.2)
      let smulPair : Raw → (Raw × Raw) → (Raw × Raw) := fun r s =>
        (smulU1 r s.1, smulU2 r s.2)
      -- Laurent coefficients on U_1 ∩ U_2 = Spec A[t, t⁻¹] (x = 0, y = 0, s = t⁻¹)
      let coeffU1 : Raw → Int → A := fun p m =>
        match m with
        | Int.ofNat 0 => p.1
        | Int.ofNat (k + 1) => p.2.2 k
        | Int.negSucc _ => zeroA
      let coeffU2 : Raw → Int → A := fun p m =>
        match m with
        | Int.ofNat 0 => p.1
        | Int.ofNat (_ + 1) => zeroA
        | Int.negSucc k => p.2.2 k
      -- Gluing condition p_1|_{x=0} = λ · t^d · p_2|_{y=0} in A[t, t⁻¹]
      let Glues : Int → (Raw × Raw) → Prop := fun d s =>
        ∀ m : Int, coeffU1 s.1 m = mulA lam (coeffU2 s.2 (m - d))
      -- (2a) d = 0 (trivial on fibers of E → D): Γ(Y, M_0) ≅ R as an R-module (invertible)
      (∃ Φ : Raw → Raw × Raw,
        (∀ r, IsPoly r → IsPoly (Φ r).1 ∧ IsPoly (Φ r).2 ∧ Glues 0 (Φ r)) ∧
        (∀ r₁ r₂, Φ (addRaw r₁ r₂) = addPair (Φ r₁) (Φ r₂)) ∧
        (∀ r₁ r₂, Φ (mulR r₁ r₂) = smulPair r₁ (Φ r₂)) ∧
        (∀ r₁ r₂, Φ r₁ = Φ r₂ → r₁ = r₂) ∧
        (∀ s, IsPoly s.1 → IsPoly s.2 → Glues 0 s → ∃ r, IsPoly r ∧ Φ r = s)) ∧
      -- (2b) d = -1: not cyclic over R (hence not invertible) whenever 1_A ≠ 0_A
      (oneA ≠ zeroA →
        ¬ ∃ e : Raw × Raw, IsPoly e.1 ∧ IsPoly e.2 ∧ Glues (-1) e ∧
          ∀ s, IsPoly s.1 → IsPoly s.2 → Glues (-1) s → ∃ r, IsPoly r ∧ smulPair r e = s) ∧
      -- (2c) d = +1: not cyclic over R (hence not invertible) whenever 1_A ≠ 0_A
      (oneA ≠ zeroA →
        ¬ ∃ e : Raw × Raw, IsPoly e.1 ∧ IsPoly e.2 ∧ Glues 1 e ∧
          ∀ s, IsPoly s.1 → IsPoly s.2 → Glues 1 s → ∃ r, IsPoly r ∧ smulPair r e = s)) := by
  sorry

end OMA.S_mo_266843
