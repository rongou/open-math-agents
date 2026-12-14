import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# $\mathrm{GL}_3$-Representation Structure of $H^0(\mathbb{P}^2, S^a(S^2\Omega_{\mathbb{P}^2}(1)) \otimes \mathcal{O}_{\mathbb{P}^2}(d))$ (`mo-226691`)

Let $W = H^0(\mathbb{P}^2, \mathcal{O}_{\mathbb{P}^2}(1)) \cong K^3$ be the standard
$3$-dimensional representation of $\mathrm{GL}_3(K)$ over a field $K$ of characteristic $0$.
Using the rank-$2$ plethysm
$$S^a(S^2 E) \cong \bigoplus_{k=0}^{\lfloor a/2 \rfloor} S^{2a - 4k}(E) \otimes (\det E)^{\otimes 2k}$$
applied to $E = \Omega_{\mathbb{P}^2}(1)$ (with $\det \Omega_{\mathbb{P}^2}(1) \cong \det W \otimes \mathcal{O}(-1)$)
together with the symmetric-power Euler exact sequence
$$0 \to S^m(\Omega_{\mathbb{P}^2}(1)) \otimes \mathcal{O}(r) \to S^m W \otimes \mathcal{O}(r) \xrightarrow{\mu_{m,r}} S^{m-1} W \otimes \mathcal{O}(r+1) \to 0,$$
we obtain the complete $\mathrm{GL}_3$-irreducible decomposition:
$$H^0\bigl(\mathbb{P}^2,\; S^a(S^2\Omega_{\mathbb{P}^2}(1)) \otimes \mathcal{O}_{\mathbb{P}^2}(d)\bigr)
  \;\cong\; \bigoplus_{\substack{0 \le k \le \lfloor a/2 \rfloor \\ 2a - 2k \le d}} \mathbb{S}_{(d,\; 2a - 2k,\; 2k)}(W).$$

We formalize:
1. The exact $\mathrm{GL}_2$-plethysm character identity $h_a(u^2, uv, v^2) = \sum_{k=0}^{\lfloor a/2\rfloor} (uv)^{2k} h_{2a-4k}(u, v)$.
2. The concrete $\mathrm{GL}_3$-equivariant Euler polarization operator $\mu = \sum_{i=1}^3 y_i \partial_{x_i}$
   on bihomogeneous polynomials of bidegree $(m, r)$ in $(x_1, x_2, x_3; y_1, y_2, y_3)$:
   injectivity (vanishing of $H^0$) when $r < m$, and surjectivity when $r \ge m \ge 1$.
3. The Weyl bialternant / Jacobi–Trudi character identity in $\mathbb{Z}[t_1, t_2, t_3]$:
   $\Delta(t) \cdot (h_r h_m - h_{r+1} h_{m-1}) = \det(t_i^{r+2}, t_i^{m+1}, 1)$ for all $r \ge m \ge 0$.
4. The full $\mathrm{GL}_3$-character decomposition, exact Weyl dimension formula, and the
   benchmark specialization $a = 1, d = 4$ yielding the single irreducible representation
   $\mathbb{S}_{(4, 2, 0)}(W)$ of dimension $27$.
-/

namespace OMA.S_mo_226691

/-- Complete homogeneous symmetric polynomial $h_m(u, v) = \sum_{j=0}^m u^j v^{m-j}$ in two variables. -/
def hom2 {R : Type*} [CommRing R] (m : ℕ) (u v : R) : R :=
  ∑ j ∈ Finset.range (m + 1), u ^ j * v ^ (m - j)

/-- Complete homogeneous symmetric polynomial $h_m(t_1, t_2, t_3)$ in three variables. -/
def hom3 {R : Type*} [CommRing R] (m : ℕ) (t₁ t₂ t₃ : R) : R :=
  ∑ j ∈ Finset.range (m + 1), t₁ ^ j * hom2 (m - j) t₂ t₃

/-- Vandermonde determinant $\Delta(t_1, t_2, t_3) = (t_1 - t_2)(t_1 - t_3)(t_2 - t_3)$. -/
def vandermonde3 {R : Type*} [CommRing R] (t₁ t₂ t₃ : R) : R :=
  (t₁ - t₂) * (t₁ - t₃) * (t₂ - t₃)

/-- Weyl alternant determinant $\det\bigl(t_i^{\lambda_j + 3 - j}\bigr)_{1 \le i,j \le 3}$
for a 3-part partition $(\lambda_1, \lambda_2, \lambda_3)$. -/
def weylAlt3 {R : Type*} [CommRing R] (p₁ p₂ p₃ : ℕ) (t₁ t₂ t₃ : R) : R :=
  t₁ ^ (p₁ + 2) * (t₂ ^ (p₂ + 1) * t₃ ^ p₃ - t₃ ^ (p₂ + 1) * t₂ ^ p₃) -
  t₂ ^ (p₁ + 2) * (t₁ ^ (p₂ + 1) * t₃ ^ p₃ - t₃ ^ (p₂ + 1) * t₁ ^ p₃) +
  t₃ ^ (p₁ + 2) * (t₁ ^ (p₂ + 1) * t₂ ^ p₃ - t₂ ^ (p₂ + 1) * t₁ ^ p₃)

/-- Bihomogeneous polynomial of bidegree $(m, r)$ in $(x_0, x_1, x_2; y_0, y_1, y_2)$,
representing an element of $S^m W \otimes S^r W = H^0(\mathbb{P}^2, S^m W \otimes \mathcal{O}(r))$. -/
def IsBihomog {K : Type*} [CommRing K] (m r : ℕ) (F : MvPolynomial (Fin 6) K) : Prop :=
  ∀ e ∈ F.support,
    (e ⟨0, by omega⟩ + e ⟨1, by omega⟩ + e ⟨2, by omega⟩ = m) ∧
    (e ⟨3, by omega⟩ + e ⟨4, by omega⟩ + e ⟨5, by omega⟩ = r)

/-- Euler polarization operator $\mu = \sum_{i=0}^2 y_i \partial_{x_i}$ on $K[x_0, x_1, x_2, y_0, y_1, y_2]$,
realizing the Euler-sequence map $H^0(S^m W \otimes \mathcal{O}(r)) \to H^0(S^{m-1} W \otimes \mathcal{O}(r+1))$. -/
noncomputable def eulerPolar {K : Type*} [CommRing K] (F : MvPolynomial (Fin 6) K) :
    MvPolynomial (Fin 6) K :=
  MvPolynomial.X ⟨3, by omega⟩ * MvPolynomial.pderiv ⟨0, by omega⟩ F +
  MvPolynomial.X ⟨4, by omega⟩ * MvPolynomial.pderiv ⟨1, by omega⟩ F +
  MvPolynomial.X ⟨5, by omega⟩ * MvPolynomial.pderiv ⟨2, by omega⟩ F

/-- Character of the Euler-sequence kernel $H^0(\mathbb{P}^2, S^m(\Omega_{\mathbb{P}^2}(1)) \otimes \mathcal{O}(r))$:
zero if $r < m$, $h_r(t)$ if $m = 0$, and $h_r(t) h_m(t) - h_{r+1}(t) h_{m-1}(t)$ if $1 \le m \le r$. -/
def eulerKerChar {R : Type*} [CommRing R] (m r : ℕ) (t₁ t₂ t₃ : R) : R :=
  if r < m then 0
  else match m with
    | 0 => hom3 r t₁ t₂ t₃
    | m' + 1 => hom3 r t₁ t₂ t₃ * hom3 (m' + 1) t₁ t₂ t₃ -
                hom3 (r + 1) t₁ t₂ t₃ * hom3 m' t₁ t₂ t₃

/-- Total $\mathrm{GL}_3$-character of $H^0(\mathbb{P}^2, S^a(S^2\Omega_{\mathbb{P}^2}(1)) \otimes \mathcal{O}_{\mathbb{P}^2}(d))$
obtained by summing the Euler-sequence kernel characters over the rank-$2$ plethysm summands
$0 \le k \le \lfloor a/2 \rfloor$ with $2k \le d$. -/
def h0PlethysmChar {R : Type*} [CommRing R] (a d : ℕ) (t₁ t₂ t₃ : R) : R :=
  ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * k ≤ d),
    (t₁ * t₂ * t₃) ^ (2 * k) * eulerKerChar (2 * a - 4 * k) (d - 2 * k) t₁ t₂ t₃

/-- Weyl dimension formula $\dim \mathbb{S}_{(\lambda_1, \lambda_2, \lambda_3)}(\mathbb{C}^3)
= \frac{1}{2}(\lambda_1 - \lambda_2 + 1)(\lambda_2 - \lambda_3 + 1)(\lambda_1 - \lambda_3 + 2)$. -/
def weylDim3 (p₁ p₂ p₃ : ℕ) : ℕ :=
  ((p₁ - p₂ + 1) * (p₂ - p₃ + 1) * (p₁ - p₃ + 2)) / 2

/-- Main theorem for `mo-226691`:
1. Exact $\mathrm{GL}_2$-plethysm character identity for $S^a(S^2 E)$.
2. Concrete Euler-sequence kernel theorem: $\mu = \sum_{i=1}^3 y_i \partial_{x_i}$ maps
   `IsBihomog m r` into `IsBihomog (m - 1) (r + 1)`, is injective when $r < m$ (vanishing
   of $H^0$), and is surjective when $r \ge m \ge 1$.
3. Weyl bialternant identity: $\Delta(t) \cdot \mathrm{eulerKerChar}(m, r, t) = \mathrm{weylAlt3}(r, m, 0, t)$
   for all $r \ge m \ge 0$.
4. Complete $\mathrm{GL}_3$-decomposition of $H^0(\mathbb{P}^2, S^a(S^2\Omega(1)) \otimes \mathcal{O}(d))$:
   - Character identity: $\Delta(t) \cdot \mathrm{h0PlethysmChar}(a, d, t) = \sum_{k \le a/2,\, 2a - 2k \le d} \mathrm{weylAlt3}(d, 2a - 2k, 2k, t)$.
   - Exact dimension formula: $\mathrm{h0PlethysmChar}(a, d, 1, 1, 1) = \sum_{k \le a/2,\, 2a - 2k \le d} \mathrm{weylDim3}(d, 2a - 2k, 2k)$.
   - Benchmark case $a = 1, d = 4$: $\Delta(t) \cdot \mathrm{h0PlethysmChar}(1, 4, t) = \mathrm{weylAlt3}(4, 2, 0, t)$
     and $\mathrm{h0PlethysmChar}(1, 4, (1 : \mathbb{Z}), 1, 1) = 27$. -/
theorem main :
    (∀ {R : Type*} [CommRing R] (a : ℕ) (u v : R),
      hom3 a (u ^ 2) (u * v) (v ^ 2) =
        ∑ k ∈ Finset.range (a / 2 + 1), (u * v) ^ (2 * k) * hom2 (2 * a - 4 * k) u v) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (m r : ℕ),
      (∀ F : MvPolynomial (Fin 6) K, IsBihomog m r F →
        (1 ≤ m → IsBihomog (m - 1) (r + 1) (eulerPolar F))) ∧
      (r < m → ∀ F : MvPolynomial (Fin 6) K, IsBihomog m r F → eulerPolar F = 0 → F = 0) ∧
      (1 ≤ m → m ≤ r → ∀ G : MvPolynomial (Fin 6) K, IsBihomog (m - 1) (r + 1) G →
        ∃ F : MvPolynomial (Fin 6) K, IsBihomog m r F ∧ eulerPolar F = G)) ∧
    (∀ {R : Type*} [CommRing R] (m r : ℕ) (_hmr : m ≤ r) (t₁ t₂ t₃ : R),
      vandermonde3 t₁ t₂ t₃ * eulerKerChar m r t₁ t₂ t₃ = weylAlt3 r m 0 t₁ t₂ t₃) ∧
    (∀ {R : Type*} [CommRing R] (a d : ℕ) (t₁ t₂ t₃ : R),
      vandermonde3 t₁ t₂ t₃ * h0PlethysmChar a d t₁ t₂ t₃ =
        ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
          weylAlt3 d (2 * a - 2 * k) (2 * k) t₁ t₂ t₃) ∧
    (∀ (a d : ℕ),
      h0PlethysmChar a d (1 : ℤ) 1 1 =
        ↑(∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
            weylDim3 d (2 * a - 2 * k) (2 * k))) ∧
    (∀ {R : Type*} [CommRing R] (t₁ t₂ t₃ : R),
      vandermonde3 t₁ t₂ t₃ * h0PlethysmChar 1 4 t₁ t₂ t₃ = weylAlt3 4 2 0 t₁ t₂ t₃) ∧
    (h0PlethysmChar 1 4 (1 : ℤ) 1 1 = 27) := by
  sorry

end OMA.S_mo_226691
