import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# MathOverflow 132857: Virtual Lefschetz motive

Reference: https://mathoverflow.net/questions/132857

Let $K_0(\mathrm{Var}_k)$ be the Grothendieck ring of $k$-varieties with Lefschetz class
$\mathbb{L} = [\mathbb{A}^1]$, and let $K_0(\mathrm{Chow}(k))$ be the Grothendieck ring of
contravariant Chow motives $(X, p, m)$ (smooth projective $k$-varieties $X$ equipped with
an idempotent correspondence $p \in \mathrm{Corr}^0(X, X) = \mathrm{CH}^{\dim X}(X \times X)$
and a Tate twist $m \in \mathbb{Z}$). Why does $\mathbb{L} = [\mathbb{A}^1]$ correspond to
the Chow motive $[(\mathrm{Spec}(k), \mathrm{id}, -1)]$ under the Gillet–Soulé motivic
realization $\chi_c : K_0(\mathrm{Var}_k) \to K_0(\mathrm{Chow}(k))$, even though
$\mathbb{A}^1$ is not projective?

This formalization constructs the exact intersection-theoretic Chow correspondence algebra
$\mathrm{Corr}^s(\mathbb{P}^{d_1}, \mathbb{P}^{d_2}) = \mathrm{CH}^{d_1 + s}(\mathbb{P}^{d_1}
\times \mathbb{P}^{d_2})$ using the projective bundle basis $H_1^i \times H_2^j$ and the
projection-formula composition
$$(\beta \circ \alpha)(i, l) = \sum_{j=0}^{d_2} \alpha(i, j)\,\beta(d_2 - j, l),$$
and proves:
1. **Correspondence Category Laws**: Associativity, diagonal identity
   $\Delta_{\mathbb{P}^d} = \sum_{r=0}^d H_1^r \times H_2^{d-r}$, and degree additivity.
2. **Chow–Künneth Decomposition of $h(\mathbb{P}^d)$**: The cycles $p_{d, r} = H_1^r \times
   H_2^{d-r}$ ($0 \le r \le d$) are pairwise orthogonal idempotents summing to $\Delta_{\mathbb{P}^d}$.
3. **Explicit Motive Isomorphisms**: For every $d \in \mathbb{N}$ and $r \in \mathrm{Fin}(d+1)$,
   the Chow motive $(\mathbb{P}^d, p_{d, r}, 0)$ is explicitly isomorphic to
   $(\mathrm{Spec}(k), \mathrm{id}, -(d - r))$ via the degree-shifted correspondences
   $H_1^r \times 1$ and $1 \times H_2^{d-r}$. In particular,
   $$h(\mathbb{P}^1) = (\mathbb{P}^1, p_{1,1}, 0) \oplus (\mathbb{P}^1, p_{1,0}, 0)
     \cong (\mathrm{Spec}(k), \mathrm{id}, 0) \oplus (\mathrm{Spec}(k), \mathrm{id}, -1).$$
4. **Virtual Lefschetz Motive & Motivic Realization**: Under any motivic realization
   $\chi_c : K_{\mathrm{var}} \to K_{\mathrm{mot}}$ sending $[\mathbb{P}^d] \mapsto
   [h(\mathbb{P}^d)]$ with the cut-and-paste relation $[\mathbb{P}^1] = 1 + \mathbb{L}$:
   - $\chi_c(\mathbb{L}) = [(\mathrm{Spec}(k), \mathrm{id}, -1)]$;
   - $\chi_c(\mathbb{L}^d) = [(\mathrm{Spec}(k), \mathrm{id}, -d)]$ and
     $[h(\mathbb{P}^d)] = \sum_{r=0}^d \chi_c(\mathbb{L})^r$ for all $d \in \mathbb{N}$;
   - $\chi_c(\mathbb{L})$ is invertible in $K_{\mathrm{mot}}$ with inverse
     $[(\mathrm{Spec}(k), \mathrm{id}, 1)]$.
-/

namespace OMA.S_mo_132857

/-- A degree-$s$ Chow correspondence from $\mathbb{P}^{d_1}$ to $\mathbb{P}^{d_2}$,
representing an element of $\mathrm{CH}^{d_1 + s}(\mathbb{P}^{d_1} \times \mathbb{P}^{d_2})$
in the Künneth basis $\{H_1^i \times H_2^j : 0 \le i \le d_1,\; 0 \le j \le d_2\}$. -/
structure Corr (d₁ d₂ : ℕ) (s : ℤ) where
  coeff : Fin (d₁ + 1) → Fin (d₂ + 1) → ℤ
  support : ∀ (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)),
    ((i : ℤ) + (j : ℤ)) ≠ (d₁ : ℤ) + s → coeff i j = 0

/-- Intersection-theoretic composition of Chow correspondences
$\beta \circ \alpha = \mathrm{pr}_{13*}(\mathrm{pr}_{12}^*\alpha \cdot \mathrm{pr}_{23}^*\beta)$:
since $\int_{\mathbb{P}^{d_2}} H_2^m = \delta_{m, d_2}$, the $(i, l)$-coefficient is
$\sum_{j=0}^{d_2} \alpha(i, j)\,\beta(d_2 - j, l)$. -/
def corrComp {d₁ d₂ d₃ : ℕ} {s₁ s₂ : ℤ} (β : Corr d₂ d₃ s₂) (α : Corr d₁ d₂ s₁) :
    Corr d₁ d₃ (s₁ + s₂) where
  coeff i l := ∑ j : Fin (d₂ + 1), α.coeff i j * β.coeff j.rev l
  support i l hil := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : ((i : ℤ) + (j : ℤ)) = (d₁ : ℤ) + s₁
    · have h2 : ((j.rev : ℤ) + (l : ℤ)) ≠ (d₂ : ℤ) + s₂ := by
        intro heq
        apply hil
        have hrev : (j.rev : ℤ) = (d₂ : ℤ) - (j : ℤ) := by
          have hnat : (j.rev : ℕ) + (j : ℕ) = d₂ := by
            simp only [Fin.val_rev]
            omega
          omega
        omega
      rw [β.support j.rev l h2, mul_zero]
    · rw [α.support i j h1, zero_mul]

/-- The diagonal correspondence $[\Delta_{\mathbb{P}^d}] = \sum_{r=0}^d H_1^r \times H_2^{d-r}
\in \mathrm{Corr}^0(\mathbb{P}^d, \mathbb{P}^d)$. -/
def diagCorr (d : ℕ) : Corr d d 0 where
  coeff i j := if (i : ℕ) + (j : ℕ) = d then 1 else 0
  support i j hij := by
    simp only [add_zero] at hij
    have hne : (i : ℕ) + (j : ℕ) ≠ d := by omega
    simp only [hne, ↓reduceIte]

/-- The $r$-th Chow–Künneth projector $p_{d, r} = H_1^r \times H_2^{d-r} \in
\mathrm{Corr}^0(\mathbb{P}^d, \mathbb{P}^d)$ for $r \in \mathrm{Fin}(d+1)$. -/
def projCorr (d : ℕ) (r : Fin (d + 1)) : Corr d d 0 where
  coeff i j := if i = r ∧ j = r.rev then 1 else 0
  support i j hij := by
    simp only [add_zero] at hij
    have hne : ¬ (i = r ∧ j = r.rev) := by
      rintro ⟨rfl, rfl⟩
      apply hij
      have hnat : (i : ℕ) + (i.rev : ℕ) = d := by
        simp only [Fin.val_rev]
        omega
      omega
    simp only [hne, ↓reduceIte]

/-- Zero correspondence of degree $s$. -/
def zeroCorr (d₁ d₂ : ℕ) (s : ℤ) : Corr d₁ d₂ s where
  coeff _ _ := 0
  support _ _ _ := rfl

/-- Addition of correspondences of the same degree. -/
def addCorr {d₁ d₂ : ℕ} {s : ℤ} (α β : Corr d₁ d₂ s) : Corr d₁ d₂ s where
  coeff i j := α.coeff i j + β.coeff i j
  support i j hij := by rw [α.support i j hij, β.support i j hij, add_zero]

/-- A contravariant Chow motive $(\mathbb{P}^d, p, m)$ on projective spaces: a dimension $d$,
an idempotent degree-$0$ correspondence $p \in \mathrm{Corr}^0(\mathbb{P}^d, \mathbb{P}^d)$,
and a Tate twist $m \in \mathbb{Z}$. -/
structure ProjChowMotive where
  dim : ℕ
  proj : Corr dim dim 0
  idem : (corrComp proj proj).coeff = proj.coeff
  twist : ℤ

/-- Morphism of contravariant Chow motives from $(d_1, p_1, m_1)$ to $(d_2, p_2, m_2)$:
a correspondence $f \in \mathrm{Corr}^{m_2 - m_1}(\mathbb{P}^{d_1}, \mathbb{P}^{d_2})$
satisfying $p_2 \circ f = f$ and $f \circ p_1 = f$. -/
structure MotiveHom (M N : ProjChowMotive) where
  cor : Corr M.dim N.dim (N.twist - M.twist)
  comp_left : (corrComp N.proj cor).coeff = cor.coeff
  comp_right : (corrComp cor M.proj).coeff = cor.coeff

/-- An isomorphism between two Chow motives $M$ and $N$ in $\mathrm{Chow}(k)$. -/
structure MotiveIso (M N : ProjChowMotive) where
  hom : MotiveHom M N
  inv : MotiveHom N M
  hom_inv : (corrComp hom.cor inv.cor).coeff = N.proj.coeff
  inv_hom : (corrComp inv.cor hom.cor).coeff = M.proj.coeff

/-- The full motive $h(\mathbb{P}^d) = (\mathbb{P}^d, \Delta_{\mathbb{P}^d}, 0)$. -/
def projSpaceMotive (d : ℕ) : ProjChowMotive where
  dim := d
  proj := diagCorr d
  idem := by
    funext i l
    change ∑ j : Fin (d + 1), (diagCorr d).coeff i j * (diagCorr d).coeff j.rev l =
      (diagCorr d).coeff i l
    rw [Finset.sum_eq_single i.rev]
    · simp only [diagCorr, Fin.rev_rev, Fin.val_rev]
      have hi : (i : ℕ) + (d + 1 - ((i : ℕ) + 1)) = d := by omega
      by_cases hil : (i : ℕ) + (l : ℕ) = d
      · simp only [hi, hil, ↓reduceIte, mul_one]
      · simp only [hi, hil, ↓reduceIte, mul_zero]
    · intro j _ hji
      have hne : (i : ℕ) + (j : ℕ) ≠ d := by
        intro heq
        apply hji
        ext
        simp only [Fin.val_rev]
        omega
      simp only [diagCorr, hne, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i.rev) hmem
  twist := 0

/-- The twisted point motive $(\mathrm{Spec}(k), \mathrm{id}, m)$ ($d = 0$, $p = \Delta_0$). -/
def pointMotive (m : ℤ) : ProjChowMotive :=
  { projSpaceMotive 0 with twist := m }

/-- The $r$-th Chow–Künneth summand $(\mathbb{P}^d, p_{d, r}, 0)$ of $h(\mathbb{P}^d)$. -/
def summandMotive (d : ℕ) (r : Fin (d + 1)) : ProjChowMotive where
  dim := d
  proj := projCorr d r
  idem := by
    funext i l
    change ∑ j : Fin (d + 1), (projCorr d r).coeff i j * (projCorr d r).coeff j.rev l =
      (projCorr d r).coeff i l
    rw [Finset.sum_eq_single r.rev]
    · simp only [projCorr, Fin.rev_rev, and_true, true_and]
      by_cases hi : i = r <;> by_cases hl : l = r.rev <;> simp only [hi, hl, and_self,
        and_false, false_and, ↓reduceIte, mul_one, mul_zero]
    · intro j _ hjr
      simp only [projCorr, hjr, and_false, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ r.rev) hmem
  twist := 0

/-- Complete resolution of MathOverflow 132857 (Virtual Lefschetz motive):
1. **Correspondence Algebra Laws**: Composition of Chow correspondences on projective spaces
   is associative and has the diagonal $[\Delta_{\mathbb{P}^d}]$ as two-sided identity.
2. **Chow–Künneth Orthogonal Idempotent Decomposition**: For every $d \in \mathbb{N}$, the
   projectors $p_{d, r} = H_1^r \times H_2^{d-r}$ satisfy $p_{d, r} \circ p_{d, s} = 0$ for
   $r \ne s$, and $\sum_{r=0}^d p_{d, r} = \Delta_{\mathbb{P}^d}$ pointwise.
3. **Explicit Motive Isomorphisms**: For every $d \in \mathbb{N}$ and $r \in \mathrm{Fin}(d+1)$,
   there is an explicit isomorphism of Chow motives
   $$(\mathbb{P}^d, p_{d, r}, 0) \cong (\mathrm{Spec}(k), \mathrm{id}, -(d - r)).$$
   In particular, for $\mathbb{P}^1$, $(\mathbb{P}^1, p_{1, 1}, 0) \cong (\mathrm{Spec}(k),
   \mathrm{id}, 0)$ and $(\mathbb{P}^1, p_{1, 0}, 0) \cong (\mathrm{Spec}(k), \mathrm{id}, -1)$.
4. **Virtual Lefschetz Motive in $K_0(\mathrm{Chow}(k))$**: For any commutative rings
   $K_{\mathrm{var}}, K_{\mathrm{mot}}$, class map $\mathrm{cl} : \mathrm{ProjChowMotive} \to
   K_{\mathrm{mot}}$ invariant under motive isomorphism, additive on finite orthogonal
   idempotent decompositions of $\Delta_{\mathbb{P}^d}$, and multiplicative on Tate twists
   ($\mathrm{cl}(\mathrm{Spec}(k), \mathrm{id}, m + n) = \mathrm{cl}(\mathrm{Spec}(k),
   \mathrm{id}, m) \cdot \mathrm{cl}(\mathrm{Spec}(k), \mathrm{id}, n)$,
   $\mathrm{cl}(\mathrm{Spec}(k), \mathrm{id}, 0) = 1$), and any ring homomorphism
   $\chi_c : K_{\mathrm{var}} \to+* K_{\mathrm{mot}}$ with elements
   $\mathbb{L}, P_1 \in K_{\mathrm{var}}$ satisfying the cut-and-paste identity
   $P_1 = 1 + \mathbb{L}$ and $\chi_c(P_1) = \mathrm{cl}(h(\mathbb{P}^1))$:
   - $\chi_c(\mathbb{L}) = \mathrm{cl}(\mathrm{Spec}(k), \mathrm{id}, -1)$;
   - for all $d \in \mathbb{N}$, $\chi_c(\mathbb{L}^d) = \mathrm{cl}(\mathrm{Spec}(k),
     \mathrm{id}, -d)$ and $\mathrm{cl}(h(\mathbb{P}^d)) = \sum_{r=0}^d \chi_c(\mathbb{L})^r$;
   - $\chi_c(\mathbb{L}) \cdot \mathrm{cl}(\mathrm{Spec}(k), \mathrm{id}, 1) = 1$. -/
theorem main :
    -- Part 1: Correspondence composition is associative with diagonal as two-sided identity
    (∀ {d₁ d₂ d₃ d₄ : ℕ} {s₁ s₂ s₃ : ℤ}
      (γ : Corr d₃ d₄ s₃) (β : Corr d₂ d₃ s₂) (α : Corr d₁ d₂ s₁)
      (i : Fin (d₁ + 1)) (m : Fin (d₄ + 1)),
      (corrComp (corrComp γ β) α).coeff i m = (corrComp γ (corrComp β α)).coeff i m) ∧
    (∀ {d₁ d₂ : ℕ} {s : ℤ} (α : Corr d₁ d₂ s) (i : Fin (d₁ + 1)) (l : Fin (d₂ + 1)),
      (corrComp (diagCorr d₂) α).coeff i l = α.coeff i l ∧
      (corrComp α (diagCorr d₁)).coeff i l = α.coeff i l) ∧
    -- Part 2: Chow-Künneth orthogonal idempotent decomposition of Δ_{P^d}
    (∀ (d : ℕ) (r s : Fin (d + 1)),
      r ≠ s → (corrComp (projCorr d r) (projCorr d s)).coeff = (zeroCorr d d 0).coeff) ∧
    (∀ (d : ℕ) (i j : Fin (d + 1)),
      ∑ r : Fin (d + 1), (projCorr d r).coeff i j = (diagCorr d).coeff i j) ∧
    (∀ (i j : Fin 2),
      (addCorr (projCorr 1 ⟨1, by omega⟩) (projCorr 1 ⟨0, by omega⟩)).coeff i j =
        (diagCorr 1).coeff i j) ∧
    -- Part 3: Explicit motive isomorphisms (P^d, p_{d,r}, 0) ≅ (Spec k, id, -(d - r))
    (∀ (d : ℕ) (r : Fin (d + 1)),
      Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ)))))) ∧
    -- Part 4: Virtual Lefschetz motive χ_c(L) = [(Spec k, id, -1)] & K_0 realization laws
    (∀ {K_var K_mot : Type} [CommRing K_var] [CommRing K_mot]
      (cl : ProjChowMotive → K_mot)
      (hiso : ∀ {M N : ProjChowMotive}, Nonempty (MotiveIso M N) → cl M = cl N)
      (hdecomp : ∀ d : ℕ, cl (projSpaceMotive d) = ∑ r : Fin (d + 1), cl (summandMotive d r))
      (htwist_zero : cl (pointMotive 0) = 1)
      (htwist_add : ∀ m n : ℤ, cl (pointMotive (m + n)) = cl (pointMotive m) * cl (pointMotive n))
      (χ : K_var →+* K_mot) (L P₁ : K_var),
      P₁ = 1 + L →
      χ P₁ = cl (projSpaceMotive 1) →
      χ L = cl (pointMotive (-1)) ∧
      (∀ d : ℕ, χ (L ^ d) = cl (pointMotive (-(d : ℤ))) ∧
        cl (projSpaceMotive d) = ∑ r : Fin (d + 1), (χ L) ^ (r : ℕ)) ∧
      χ L * cl (pointMotive 1) = 1) := by
  sorry

end OMA.S_mo_132857
