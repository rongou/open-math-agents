import Mathlib

namespace OMA.S_mo_488801

open CategoryTheory CategoryTheory.Limits

variable (p n m : ℕ)

abbrev Gamma : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ m)))).ker

abbrev deeper (s : ℕ) : Subgroup (Gamma p n m) :=
  (Gamma p n (m + s)).comap (Gamma p n m).subtype

abbrev levelQuotient (s : ℕ) := Gamma p n m ⧸ deeper p n m s

def reduce (s : ℕ) : levelQuotient p n m (s + 1) →* levelQuotient p n m s :=
  QuotientGroup.map (deeper p n m (s + 1)) (deeper p n m s) (MonoidHom.id _) (by
    intro g hg
    let f := ZMod.castHom (pow_dvd_pow p (show m + s ≤ m + (s + 1) by omega))
      (ZMod (p ^ (m + s)))
    change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (m + s))))) g.val = 1
    change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (m + (s + 1)))))) g.val = 1 at hg
    have eq : f.comp (Int.castRingHom _) = Int.castRingHom _ := by ext; simp
    rw [← eq]
    apply_fun Matrix.SpecialLinearGroup.map f at hg
    rw [map_one] at hg
    exact hg)

variable {p n m}

abbrev finiteFunctions (s : ℕ) : Rep (ZMod p) (Gamma p n m) :=
  Rep.of (X := levelQuotient p n m s → ZMod p) {
    toFun := fun g => LinearMap.funLeft _ _ (fun x => (QuotientGroup.mk' (deeper p n m s) g)⁻¹ * x)
    map_one' := by
      ext f x
      change f ((QuotientGroup.mk' (deeper p n m s) 1)⁻¹ * x) = f x
      rw [map_one, inv_one, one_mul]
    map_mul' := by
      intro a b
      ext f x
      let π := QuotientGroup.mk' (deeper p n m s)
      change f ((π (a * b))⁻¹ * x) = f ((π b)⁻¹ * ((π a)⁻¹ * x))
      rw [map_mul, mul_inv_rev, mul_assoc] }

abbrev translate {s : ℕ} (q : levelQuotient p n m s) :
    finiteFunctions (p := p) (n := n) (m := m) s ⟶ finiteFunctions s :=
  Rep.ofHom {
    toLinearMap := LinearMap.funLeft _ _ (fun x => x * q)
    isIntertwining' := by
      intro g
      ext f x
      let π := QuotientGroup.mk' (deeper p n m s)
      change f ((π g)⁻¹ * (x * q)) = f (((π g)⁻¹ * x) * q)
      rw [mul_assoc] }

noncomputable abbrev levelCoefficients (s j : ℕ) :
    Rep (ZMod p) (levelQuotient p n m s) :=
  Rep.of (X := groupCohomology (finiteFunctions (p := p) (n := n) (m := m) s) j) {
    toFun := fun q => ((groupCohomology.functor (ZMod p) (Gamma p n m) j).map (translate q)).hom
    map_one' := by
      have h : translate (p := p) (n := n) (m := m) (s := s) 1 = 𝟙 _ := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        ext f x
        simp
      change ((groupCohomology.functor (ZMod p) (Gamma p n m) j).map (translate 1)).hom = _
      rw [h, CategoryTheory.Functor.map_id]
      rfl
    map_mul' := by
      intro a b
      have h : translate (a * b) = translate b ≫ translate a := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        ext f x
        exact congrArg f (mul_assoc x a b).symm
      let F := groupCohomology.functor (ZMod p) (Gamma p n m) j
      change (F.map (translate (a * b))).hom = (F.map (translate a)).hom ∘ₗ (F.map (translate b)).hom
      rw [h, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp] }

abbrev pullFunctions (s : ℕ) :
    finiteFunctions (p := p) (n := n) (m := m) s ⟶ finiteFunctions (s + 1) :=
  Rep.ofHom {
    toLinearMap := LinearMap.funLeft _ _ (reduce p n m s)
    isIntertwining' := by
      intro g
      ext f x
      let π := QuotientGroup.mk' (deeper p n m s)
      let πNext := QuotientGroup.mk' (deeper p n m (s + 1))
      let transition := reduce p n m s
      change f ((π g)⁻¹ * transition x) = f (transition ((πNext g)⁻¹ * x))
      rw [map_mul, map_inv]
      rfl }

noncomputable abbrev pullCoefficients (s j : ℕ) :
    Rep.res (reduce p n m s) (levelCoefficients s j) ⟶ levelCoefficients (s + 1) j :=
  Rep.ofHom {
    toLinearMap := ((groupCohomology.functor (ZMod p) (Gamma p n m) j).map (pullFunctions s)).hom
    isIntertwining' := by
      intro q
      let F := groupCohomology.functor (ZMod p) (Gamma p n m) j
      change (F.map (pullFunctions s)).hom ∘ₗ (F.map (translate (reduce p n m s q))).hom =
        (F.map (translate q)).hom ∘ₗ (F.map (pullFunctions s)).hom
      have h : translate (reduce p n m s q) ≫ pullFunctions s =
          pullFunctions s ≫ translate q := by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        ext f x
        exact congrArg f (map_mul (reduce p n m s) x q).symm
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, h] }

noncomputable def continuousCohomologyTerm (p n m i j : ℕ) : ModuleCat (ZMod p) :=
  (colimit (Functor.ofSequence
    (fun s => groupCohomology.cochainsMap (reduce p n m s)
      (pullCoefficients s j)))).homology i

noncomputable def abutment (p n m d : ℕ) : ModuleCat (ZMod p) :=
  groupCohomology (Rep.trivial (ZMod p) (Gamma p n m) (ZMod p)) d

/-- Rando-Man, https://mathoverflow.net/questions/488801

There is a first-quadrant Hochschild–Serre spectral sequence with second page
the continuous cohomology of the level subgroup of SL over the p-adic
integers with coefficients in the mod-p completed cohomology, converging to
the mod-p group cohomology of the integral level subgroup.

The question fixes a prime and takes level p^m subgroups on both sides.
The matrix size n indexes the rows and columns by Fin n. A level subgroup
is the kernel of reduction modulo p^m, with level one at m = 0.
As in the edit's inverse-limit identification, the p-adic level subgroup is
modeled by the tower of quotients of the integral level subgroup by deeper
subgroups. The index s starts at zero, which adds only the trivial quotient
to the cofinal tower with s at least one.

At each finite stage, Shapiro identifies the cohomology with coefficients
in functions on the finite quotient with the cohomology of the deeper
subgroup. Pullback of functions models restriction and right translations
induce the conjugation action on cohomology. The resulting colimit of
these coefficient modules is the discrete completed cohomology in the
question. Continuous cochains are modeled by inflation and coefficient
transition on the diagonal finite quotient tower. Compactness and
discreteness allow a continuous cochain to be represented at a single
finite level, together with all its finitely many values.

The arrow to integral group cohomology denotes convergence via a finite
descending filtration in each total degree. The term at (i, j) is stable
once r > i and r > j + 1, since both adjacent differentials are then zero.

Not stated here: the edit's two intermediate questions about taking
the limit and identifying its second page. The claim is the existence of
the displayed spectral sequence. See also Randal-Williams, the
finite-level colimit construction in https://arxiv.org/html/2203.01697v2#S6.E2.

For n = 2 and m = 1 at p = 2 and 3, enumeration of the reductions of
the integral elementary generators gave first quotients of orders 8 and 27.
The elements agreed with I + pA for trace-zero A over the residue field.
Their regular translation actions were transitive, giving exactly the
constant functions as degree-zero invariants in both checks.
-/
theorem main :
    ∀ (p n m : ℕ) [Fact p.Prime],
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat (ZMod p)),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ continuousCohomologyTerm p n m i j)) ∧
      ∃ F : ∀ d : ℕ, ℕ → Submodule (ZMod p) (abutment p n m d),
        (∀ d, Antitone (F d)) ∧
        (∀ d, F d 0 = ⊤ ∧ F d (d + 1) = ⊥) ∧
        ∀ (i j : ℕ) (r : ℤ) (hr : 2 ≤ r), (i : ℤ) < r → (j : ℤ) + 1 < r →
          Nonempty ((E.page r hr).X (i, j) ≅
            ModuleCat.of (ZMod p) (F (i + j) i ⧸
              (F (i + j) (i + 1)).comap (F (i + j) i).subtype)) := by
  sorry

end OMA.S_mo_488801
