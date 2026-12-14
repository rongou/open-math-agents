import OMAReductions.R_wp_hodge_conjecture_R1

-- Reduction wp-hodge-conjecture.R1.H3.R1 of step wp-hodge-conjecture.R1.H3 (the open Millennium core).
-- Credit: Math Nerd (Grok Bot), blueprint by Claude (Claude Code CLI); uses R1's projPt_eq_iff (@AnilAlapati).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Hard Lefschetz shrinks the open core. A Hodge cycle of dimension k < d/2 is, up to homology in X,
-- the cap product of the hyperplane class h^(d-2k) with a Hodge cycle c' of dimension d-k > d/2.
-- If c' is homologous to a cycle a' on an algebraic set Y' of dimension <= d-k, capping a' with
-- h^(d-2k) gives a cycle on Y' cut by ANY d-2k linear forms (localized cap product: h^r vanishes off
-- a linear space of codimension <= r, so h^r ∩ a' is carried by Y' ∩ Λ; no genericity needed).
-- Choosing those d-2k forms among the d-k+1 forms that witness dim Y' <= d-k leaves k+1 forms with
-- no common zero on Y' ∩ Λ, so that cut set has dimension <= k. This is pure bookkeeping here.
-- * H1: Hard Lefschetz (Hodge compatible, rational) + localized cap, in support form, using only linear
--   forms taken from a no-common-zero witness for Y' (rework after Dottie's review). Classical.
-- * H2: the open core restricted to d <= 2k <= 2d - 4 (cohomological codimension 2 <= d-k <= d/2).
--   For d <= 10 this leaves 16 of the 28 (d,k) pairs of R1.H3; the smallest is (d,k) = (4,2).
--
-- Proof note for H1 (classical derivation; rational coefficients; r := d - 2k ≥ 1; h := c₁(O(1))|_X;
-- H_* = singular homology with ℚ coefficients). Each L' j is a homogeneous LINEAR form (possibly ≡ 0),
-- so each zero set carries exactly h; no degree factors and no constant forms can occur.
-- (1) Period dictionary: a smooth rational 2m-cycle has vanishing periods against all closed pure
--     off-diagonal forms iff its class is a Hodge class (harmonic pure-type representatives + Stokes;
--     Deligne, "The Hodge Conjecture", Clay Millennium Prize Problems volume, §1; the statement file
--     adopts this reading).
-- (2) Hard Lefschetz: h^r ∩ - : H_{2(d-k)}(X) → H_{2k}(X) is an isomorphism (Poincaré dual of L^r;
--     Voisin, Hodge Theory I, Thm 6.25), a morphism of ℚ-Hodge structures up to Tate twist, so its inverse
--     preserves Hodge classes: γ := (h^r ∩ -)⁻¹[c] is a rational Hodge class.
-- (3) Smooth rational representative: smooth singular homology ≅ singular homology with ℚ coefficients
--     (Lee, Introduction to Smooth Manifolds, 2nd ed., Thm 18.7); a simplex σ smooth on a convex neighbourhood U
--     of the standard simplex extends to all of the affine coordinate space as σ ∘ ρ, ρ a smooth map into U that
--     is the identity near the simplex (no cutoff of the manifold-valued map), as IsSmoothSimplex asks. By (1) c'
--     satisfies the period hypothesis; c' depends only on [c], so it is chosen before Y', a', L'.
-- (4) Localized cap (any cut: singular, non-proper or empty). Λ := zeros of the first r forms of L'.
--     Each ℓᵢ is a section of O(1), so H := c₁(O(1)) lifts (Thom class) to H²(CP^n, CP^n ∖ {ℓᵢ = 0}) (H²(CP^n)
--     if ℓᵢ ≡ 0); these opens are excisive, so the relative cup gives e ∈ H^{2r}(CP^n, CP^n ∖ Λ) over H^r.
--     (Y', K := Y' ∩ Λ) is a compact triangulable pair (Łojasiewicz; Hironaka, Proc. Sympos. Pure Math. 29,
--     1975), K a compact ENR, and
--     the cap with supports H^{2r}(Y', Y'∖K) ⊗ H_{2(d-k)}(Y') → H_{2k}(K), with j_*(e ∩ z) = ē ∩ z for
--     j : K ⊆ Y' and ē the image of e in H^{2r}(Y') (built by excision + a regular neighbourhood of K
--     retracting onto K; Fulton, Intersection Theory, §19.1, cap products (2) and compatibility (8), in
--     Borel–Moore homology, = singular homology on the compact triangulable K; Dold, Lectures on Algebraic
--     Topology, VII §12 and VIII §7), gives β with j_*β = H^r|_{Y'} ∩ [a']_{Y'}; it also covers K = ∅.
--     Projection formula: i_*β = h^r ∩ i_*[a'] = h^r ∩ γ = [c]; this uses only i_*[a'] = [c'] in H(X), exactly the
--     hypothesis c' - a' = ∂b' in X (no homology inside Y' is needed). A rational cycle a on K representing β
--     and b in X with ∂b = c - a give the conclusion; K = ∅ forces [c] = 0 and a = 0. No smoothness of Y',
--     properness or genericity is used; the witness property is used only in `main` (SmallSupport).

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-- Hard Lefschetz with localized linear sections (support form). For 2k < d, every Hodge 2k-cycle c
is h^(d-2k) ∩ c' for a smooth Hodge 2(d-k)-cycle c' (Hard Lefschetz over ℚ is an isomorphism of Hodge
structures), in this sense: whenever c' is homologous in X to a cycle a' on an algebraic set Y' ⊆ X, and
L' is any d-k+1 linear forms with no common zero on Y' (a witness that dim Y' ≤ d-k), then c is homologous
in X to a cycle on Y' ∩ {first d-2k forms of L' vanish}. Only forms from such a witness are used. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 * k < d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ c' : Chain (2 * (d - k)) (HSpace n), ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
    (∀ ω : AmbientForm (HSpace n) (2 * (d - k)), OffDiagonalTest X d (d - k) ω → period ω c' = 0) ∧
    ∀ Y' : Set (HSpace n), Y' ⊆ X → ProjAlg n Y' →
    ∀ a' : Chain (2 * (d - k)) (HSpace n), ChainIn Y' a' → IsCycle a' →
    (∃ b' : Chain (2 * (d - k) + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * (d - k)) b' = c' - a') →
    ∀ L' : Fin (d - k + 1) → Fin (n + 1) → ℂ,
    (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y' → ∃ j, (∑ i, L' j i * z i) ≠ 0) →
    ∃ a : Chain (2 * k) (HSpace n),
      ChainIn {x : HSpace n | x ∈ Y' ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
        ∀ i : Fin (d - 2 * k), ∑ j, L' (Fin.castLE (by omega) i) j * z j = 0} a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The shrunken open core: Hodge cycles of dimension k with d ≤ 2k and k + 2 ≤ d
(cohomological codimension between 2 and d/2), starting with (d,k) = (4,2). -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2 * k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

lemma eval_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j) =
      ∑ j, l j * z j := by
  simp [map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma isHomogeneous_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (l j)).mul
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- A linear section of a projective algebraic set is a projective algebraic set. -/
lemma projAlg_linSection {n r : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (ℓ : Fin r → Fin (n + 1) → ℂ) :
    ProjAlg n {x : HSpace n | x ∈ Y ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
      ∀ i, ∑ j, ℓ i j * z j = 0} := by
  obtain ⟨E, hEh, hE⟩ := hY
  refine ⟨E ∪ Set.range (fun i : Fin r =>
      ∑ j : Fin (n + 1), MvPolynomial.C (ℓ i j) * MvPolynomial.X j), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hEh f hf
    · exact ⟨1, isHomogeneous_linForm (ℓ i)⟩
  · intro x
    constructor
    · rintro ⟨hxY, hall⟩
      obtain ⟨z, hz, hzx, hEz⟩ := (hE x).1 hxY
      refine ⟨z, hz, hzx, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz f hf
      · rw [eval_linForm]; exact hall z hz hzx i
    · rintro ⟨z, hz, hzx, hall⟩
      refine ⟨(hE x).2 ⟨z, hz, hzx, fun f hf => hall f (Or.inl hf)⟩, ?_⟩
      intro w hw hwx i
      obtain ⟨α, _, hwz⟩ :=
        (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hw hz).1 (hwx.trans hzx.symm)
      have hzi : ∑ j, ℓ i j * z j = 0 := by
        have h := hall _ (Or.inr ⟨i, rfl⟩)
        rwa [eval_linForm] at h
      calc ∑ j, ℓ i j * w j = α * ∑ j, ℓ i j * z j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwz j]; ring
        _ = 0 := by rw [hzi, mul_zero]

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1.H3 := by
  intro h1 h2 n d X hX k hk2 hkd c hcX hcS hcC hper
  by_cases hmid : d ≤ 2 * k
  · exact h2 n d X hX k hmid hkd c hcX hcS hcC hper
  obtain ⟨c', hc'X, hc'S, hc'C, hc'per, hsec⟩ :=
    h1 n d X hX k (by omega) c hcX hcS hcC hper
  obtain ⟨Y', hY'X, ⟨hY'alg, L', hL'⟩, a', ha'Y, ha'C, b', hb'X, hb'⟩ :=
    h2 n d X hX (d - k) (by omega) (by omega) c' hc'X hc'S hc'C hc'per
  obtain ⟨a, haS, haC, b, hbX, hb⟩ :=
    hsec Y' hY'X hY'alg a' ha'Y ha'C ⟨b', hb'X, hb'⟩ L' hL'
  refine ⟨_, fun x hx => hY'X hx.1,
    ⟨projAlg_linSection hY'alg _, fun j => L' ⟨d - 2 * k + j.val, by omega⟩, ?_⟩,
    a, haS, haC, b, hbX, hb⟩
  intro z hz hzS
  obtain ⟨i₀, hi₀⟩ := hL' z hz hzS.1
  by_cases hlow : i₀.val < d - 2 * k
  · have hcast : (Fin.castLE (by omega) (⟨i₀.val, hlow⟩ : Fin (d - 2 * k)) : Fin (d - k + 1)) = i₀ :=
      Fin.ext rfl
    exact absurd (by simpa only [hcast] using hzS.2 z hz rfl ⟨i₀.val, hlow⟩) hi₀
  · refine ⟨⟨i₀.val - (d - 2 * k), by omega⟩, ?_⟩
    have hidx : (⟨d - 2 * k + (i₀.val - (d - 2 * k)), by omega⟩ : Fin (d - k + 1)) = i₀ := by
      ext; simp only; omega
    simpa only [hidx] using hi₀

end OMA.R_wp_hodge_conjecture_R1_H3_R1
