import Mathlib.Algebra.BigOperators.Fin

/-!
# MathOverflow 296423: Question about Corollary II.5.18 in Hartshorne

Hartshorne's Corollary II.5.18 states that on a projective scheme $X = \mathrm{Proj}\, S$
(where $S = \bigoplus_{d \ge 0} S_d$ is a standard graded ring generated in degree $1$ by
finitely many elements $x_0, \dots, x_r \in S_1$), every coherent sheaf $\mathcal{F} = \widetilde{M}$
is a quotient of a finite direct sum of twisted structure sheaves $\bigoplus_{i=1}^k \mathcal{O}_X(n_i)$.

MO 296423 asks why Hartshorne allows several different twists $n_i$ when the proof appears to
yield a single uniform twist $\mathcal{O}_X(N)^{\oplus K} \twoheadrightarrow \mathcal{F}$.
We formalize the complete answer:
1. At the graded-module level, any finitely generated graded $S$-module $M$ is a strict
   homogeneous quotient of a mixed-twist free graded module $\bigoplus_{i=1}^k S(n_i)$.
2. Because $S$ is generated in degree $1$, for any finite family of twists $(n_i)$ and any
   single integer $N \le \min_i n_i$, there is a homogeneous $S$-linear map
   $S(N)^{\oplus K} \to \bigoplus_{i=1}^k S(n_i)$ that is both eventually surjective (in all
   sufficiently high degrees) and locally surjective on every standard affine open $D_+(x_j)$
   of $\mathrm{Proj}\, S$ (hence surjective as a morphism of sheaves on $X$).
3. Consequently, every finitely generated graded $S$-module $M$ admits a single-twist
   sheaf-level surjection $S(N)^{\oplus K} \to M$ (both eventually surjective and locally
   surjective on every $D_+(x_j)$).
4. By contrast, before passing to $\mathrm{Proj}\, S$, mixed twists are strictly necessary:
   over any nontrivial standard graded ring $S$, the graded $S$-module $S(0) \oplus S(1)$
   admits no strictly graded-surjective homogeneous $S$-linear map from any single-twist
   module $S(N)^{\oplus K}$.
-/

namespace OMA.S_mo_296423

universe u

/-- A standard `ℕ`-graded commutative ring `S` (indexed by `ℤ` with negative degrees zero),
generated in degree `1` by finitely many elements `gen 0, ..., gen r ∈ S_1`. -/
structure StdGradedRing (S : Type u) [CommRing S] (r : ℕ) where
  homog : ℤ → S → Prop
  homog_zero : ∀ d, homog d 0
  homog_one : homog 0 1
  homog_add : ∀ {d a b}, homog d a → homog d b → homog d (a + b)
  homog_neg : ∀ {d a}, homog d a → homog d (-a)
  homog_mul : ∀ {d₁ d₂ a b}, homog d₁ a → homog d₂ b → homog (d₁ + d₂) (a * b)
  homog_neg_eq_zero : ∀ {d a}, d < 0 → homog d a → a = 0
  gen : Fin (r + 1) → S
  gen_deg : ∀ j, homog 1 (gen j)
  gen_deg1 :
    ∀ (d : ℕ) (s : S), homog ((d : ℤ) + 1) s →
      ∃ c : Fin (r + 1) → S, (∀ j, homog (d : ℤ) (c j)) ∧
        s = Finset.univ.sum fun j => c j * gen j

/-- A `ℤ`-graded module over a standard graded ring `G`. -/
structure GradedModule {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r) where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  smul : S → carrier → carrier
  one_smul : ∀ m, smul 1 m = m
  mul_smul : ∀ a b m, smul (a * b) m = smul a (smul b m)
  smul_add : ∀ a m₁ m₂, smul a (addCommGroup.add m₁ m₂) = addCommGroup.add (smul a m₁) (smul a m₂)
  add_smul : ∀ a b m, smul (a + b) m = addCommGroup.add (smul a m) (smul b m)
  homog : ℤ → carrier → Prop
  homog_zero : ∀ d, homog d addCommGroup.zero
  homog_add : ∀ {d m₁ m₂}, homog d m₁ → homog d m₂ → homog d (addCommGroup.add m₁ m₂)
  homog_smul : ∀ {d₁ d₂ a m}, G.homog d₁ a → homog d₂ m → homog (d₁ + d₂) (smul a m)

/-- The finite direct sum of twisted graded free modules `⨁_{i : Fin k} S(n i)`, where an
element `f : Fin k → S` is homogeneous of degree `d` iff `f i ∈ S_{d + n i}` for each `i`. -/
def twistDirectSum {S : Type u} [CommRing S] {r : ℕ} (G : StdGradedRing S r)
    {k : ℕ} (n : Fin k → ℤ) : GradedModule G where
  carrier := Fin k → S
  addCommGroup := Pi.addCommGroup
  smul a f := fun i => a * f i
  one_smul f := funext fun i => one_mul (f i)
  mul_smul a b f := funext fun i => mul_assoc a b (f i)
  smul_add a f g := funext fun i => mul_add a (f i) (g i)
  add_smul a b f := funext fun i => add_mul a b (f i)
  homog d f := ∀ i, G.homog (d + n i) (f i)
  homog_zero d := fun i => G.homog_zero (d + n i)
  homog_add hf hg := fun i => G.homog_add (hf i) (hg i)
  homog_smul {d₁ d₂ _ _} ha hf := fun i =>
    add_assoc d₁ d₂ (n i) ▸ G.homog_mul ha (hf i)

/-- A degree-preserving `S`-linear homomorphism between graded `G`-modules. -/
structure GradedHom {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    (P M : GradedModule G) where
  toFun : P.carrier → M.carrier
  map_add : ∀ x y, toFun (P.addCommGroup.add x y) = M.addCommGroup.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (P.smul a x) = M.smul a (toFun x)
  map_homog : ∀ {d x}, P.homog d x → M.homog d (toFun x)

/-- Finite generation of a graded `G`-module `M` by homogeneous elements. -/
def IsFinGen {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    (M : GradedModule G) : Prop :=
  letI := M.addCommGroup
  ∃ (k : ℕ) (deg : Fin k → ℤ) (gen : Fin k → M.carrier),
    (∀ i, M.homog (deg i) (gen i)) ∧
    (∀ (d : ℤ) (m : M.carrier), M.homog d m →
      ∃ c : Fin k → S, (∀ i, G.homog (d - deg i) (c i)) ∧
        m = Finset.univ.sum fun i => M.smul (c i) (gen i))

/-- Strict graded surjectivity of a homogeneous `S`-linear map `f : P → M` in every degree. -/
def IsGradedSurj {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P M : GradedModule G} (f : GradedHom P M) : Prop :=
  ∀ (d : ℤ) (m : M.carrier), M.homog d m → ∃ p : P.carrier, P.homog d p ∧ f.toFun p = m

/-- Eventual surjectivity: `f : P → M` is surjective in all sufficiently high degrees `d ≥ d₀`. -/
def IsEventuallySurj {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P M : GradedModule G} (f : GradedHom P M) : Prop :=
  ∃ d₀ : ℤ, ∀ (d : ℤ), d₀ ≤ d → ∀ (m : M.carrier), M.homog d m →
    ∃ p : P.carrier, P.homog d p ∧ f.toFun p = m

/-- Sheaf-level surjectivity on `Proj S`: `f : P → M` becomes surjective after localizing at
every degree-1 generator `x_j = G.gen j` (i.e. on every standard affine open `D_+(x_j)`). -/
def IsProjSurj {S : Type u} [CommRing S] {r : ℕ} {G : StdGradedRing S r}
    {P M : GradedModule G} (f : GradedHom P M) : Prop :=
  ∀ (j : Fin (r + 1)) (d : ℤ) (m : M.carrier), M.homog d m →
    ∃ (e : ℕ) (p : P.carrier), P.homog (d + (e : ℤ)) p ∧ f.toFun p = M.smul (G.gen j ^ e) m

/-- **Main Theorem (Hartshorne Cor. II.5.18 & MO 296423).**
For any standard graded ring `S` generated in degree `1` by `x_0, ..., x_r`:
1. Every finitely generated graded `S`-module `M` admits a strict graded surjection from a
   mixed-twist free module `⨁_{i : Fin k} S(n i)`.
2. Every mixed-twist free module `⨁_{i : Fin k} S(n i)` receives a homogeneous `S`-linear map
   from a single-twist free module `S(N)^{⊕ K}` (for any `N ≤ min_i n i`) that is both
   eventually surjective and locally surjective on every standard affine open `D_+(x_j)`.
3. Consequently, every finitely generated graded `S`-module `M` admits a single-twist
   sheaf-level surjection `S(N)^{⊕ K} → M` (both eventually surjective and locally surjective
   on every `D_+(x_j)`).
4. Sharpness: if `S` is nontrivial (`1 ≠ 0`), then `S(0) ⊕ S(1)` admits no strict graded
   surjection from any single-twist free module `S(N)^{⊕ K}`. -/
theorem main :
    ∀ (S : Type u) [CommRing S] (r : ℕ) (G : StdGradedRing S r),
      (∀ M : GradedModule G, IsFinGen M →
        ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M),
          IsGradedSurj f) ∧
      (∀ (k : ℕ) (n : Fin k → ℤ) (N : ℤ), (∀ i, N ≤ n i) →
        ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
          IsEventuallySurj g ∧ IsProjSurj g) ∧
      (∀ M : GradedModule G, IsFinGen M →
        ∃ (N : ℤ) (K : ℕ) (h : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M),
          IsEventuallySurj h ∧ IsProjSurj h) ∧
      ((1 : S) ≠ 0 →
        ∀ (N : ℤ) (K : ℕ)
          (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
            (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))),
          ¬ IsGradedSurj f) := by
  sorry

end OMA.S_mo_296423
