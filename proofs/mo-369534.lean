import OMAStatements.S_mo_369534

/- Crux. For all (A B K L : Type) [CommRing A] [IsDomain A] [CommRing B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B]
    [Algebra K L] [Algebra A L] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.Free A B] [Module.Finite A B]
    (f : B →ₗ[A] A),
    ∃! x : L, ∀ b : B, Algebra.trace K L (x * algebraMap B L b) = algebraMap A K (f b).
-/

open OMA.S_mo_369534 Module Algebra
open scoped nonZeroDivisors TensorProduct

namespace ShriekProof

theorem shriek_ext {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {f g : ShriekModule A B M}
    (h : ∀ b, f.toLinearMap b = g.toLinearMap b) : f = g :=
  congrArg ShriekModule.mk (LinearMap.ext h)

section Trace

variable (A B K L : Type) [CommRing A] [IsDomain A] [CommRing B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B]
    [Algebra K L] [Algebra A L] [IsFractionRing A K] [IsFractionRing B L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.Free A B] [Module.Finite A B]

theorem traceRepresentative (f : B →ₗ[A] A) :
    ∃! x : L, ∀ b : B, trace K L (x * algebraMap B L b) = algebraMap A K (f b) := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  -- Every nonzero denominator in B divides a nonzero scalar from A.
  have : IsLocalization (algebraMapSubmonoid B A⁰) L := {
    map_units := by
      rintro ⟨_, a, ha, rfl⟩
      change IsUnit (algebraMap B L (algebraMap A B a))
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L]
      exact (IsLocalization.map_units K (⟨a, ha⟩ : A⁰)).map (algebraMap K L)
    surj := by
      intro z
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj B⁰ z
      obtain ⟨a, ha, c, hc⟩ :=
        (Algebra.IsIntegral.isIntegral (R := A) s.val).isAlgebraic.exists_nonzero_dvd s.property
      refine ⟨⟨b * c, ⟨algebraMap A B a, a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩⟩, ?_⟩
      change z * algebraMap B L s.val = algebraMap B L b at hs
      change z * algebraMap B L (algebraMap A B a) = algebraMap B L (b * c)
      rw [hc, map_mul, ← mul_assoc, hs, map_mul]
    exists_of_eq := by
      intro x y h
      exact ⟨1, congrArg _ (IsFractionRing.injective B L h)⟩ }
  -- Prescribe the functional on the localized basis, then invert the trace pairing.
  let e := Free.chooseBasis A B
  let E := e.localizationLocalization K A⁰ L
  let D := (traceForm K L).toDual (traceForm_nondegenerate K L)
  let F := E.constr K (fun i => algebraMap A K (f (e i)))
  obtain ⟨x, hx⟩ := D.surjective F
  have H : ∀ i, D x (algebraMap B L (e i)) = algebraMap A K (f (e i)) := by
    intro i
    rw [hx, ← Basis.localizationLocalization_apply K A⁰ L e i]
    exact E.constr_basis K _ i
  refine ⟨x, ?_, ?_⟩
  · have heq : ((D x).restrictScalars A).comp (IsScalarTower.toAlgHom A B L).toLinearMap =
        (Algebra.linearMap A K).comp f := e.ext H
    intro b
    exact LinearMap.congr_fun heq b
  · intro y hy
    apply D.injective
    apply E.ext
    intro i
    change D y (e.localizationLocalization K A⁰ L i) = D x (e.localizationLocalization K A⁰ L i)
    rw [Basis.localizationLocalization_apply, H]
    exact hy (e i)

theorem traceDuality :
    Nonempty (codifferent A B K L ≃ₗ[B] ShriekModule A B A) := by
  let T (x : codifferent A B K L) : B →ₗ[A] K :=
    ((traceForm K L x.val).restrictScalars A).comp (IsScalarTower.toAlgHom A B L).toLinearMap
  -- The defining trace condition lands in the range of A in K.
  let j := LinearEquiv.ofInjective (Algebra.linearMap A K) (IsFractionRing.injective A K)
  let t (x : codifferent A B K L) :=
    (T x).codRestrict (Algebra.linearMap A K).range x.property
  let F (x : codifferent A B K L) : ShriekModule A B A :=
    ⟨j.symm.toLinearMap.comp (t x)⟩
  have spec (x : codifferent A B K L) (b : B) :
      algebraMap A K ((F x).toLinearMap b) = trace K L (x.val * algebraMap B L b) :=
    congrArg Subtype.val (j.apply_symm_apply (t x b))
  let G : codifferent A B K L →ₗ[B] ShriekModule A B A := {
    toFun := F
    map_add' := by
      intro x y
      apply shriek_ext
      intro b
      apply IsFractionRing.injective A K
      change algebraMap A K ((F (x + y)).toLinearMap b) =
        algebraMap A K ((F x).toLinearMap b + (F y).toLinearMap b)
      rw [map_add, spec, spec, spec, Submodule.coe_add, add_mul, map_add]
    map_smul' := by
      intro c x
      apply shriek_ext
      intro b
      apply IsFractionRing.injective A K
      change algebraMap A K ((F (c • x)).toLinearMap b) = algebraMap A K ((F x).toLinearMap (c * b))
      rw [spec, spec, Submodule.coe_smul_of_tower, Algebra.smul_def,
        mul_comm (algebraMap B L c), mul_assoc, map_mul (algebraMap B L)] }
  refine ⟨LinearEquiv.ofBijective G ⟨?_, ?_⟩⟩
  · intro x y h
    change F x = F y at h
    apply Subtype.ext
    apply (traceRepresentative A B K L (F x).toLinearMap).unique
    · exact fun b => (spec x b).symm
    · rw [h]
      exact fun b => (spec y b).symm
  · intro f
    obtain ⟨x, hx, _⟩ := traceRepresentative A B K L f.toLinearMap
    let y : codifferent A B K L := ⟨x, fun b => ⟨f.toLinearMap b, (hx b).symm⟩⟩
    refine ⟨y, shriek_ext fun b => IsFractionRing.injective A K ?_⟩
    exact (spec y b).trans (hx b)

end Trace

theorem spanOneEquiv (B L : Type) [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L] :
    Nonempty (Submodule.span B {(1 : L)} ≃ₗ[B] B) := by
  have heq : Submodule.span B {(1 : L)} = (Algebra.linearMap B L).range := by
    ext x
    simp only [Submodule.mem_span_singleton, Algebra.smul_def, mul_one, LinearMap.mem_range,
      Algebra.linearMap_apply]
  let j := LinearEquiv.ofInjective (Algebra.linearMap B L) (IsFractionRing.injective B L)
  exact ⟨(LinearEquiv.ofEq _ _ heq).trans j.symm⟩

section Modules

variable (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M]

theorem shriek_smul (a : A) (f : ShriekModule A B M) (b : B) :
    (a • f).toLinearMap b = a • f.toLinearMap b := by
  change f.toLinearMap (algebraMap A B a * b) = _
  rw [← Algebra.smul_def, map_smul]

theorem adjunction (N : Type) [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] :
    Nonempty ((N →ₗ[B] ShriekModule A B M) ≃ₗ[A] (N →ₗ[A] M)) := by
  let ev : ShriekModule A B M →ₗ[A] M := {
    toFun f := f.toLinearMap 1
    map_add' _ _ := rfl
    map_smul' a f := shriek_smul A B M a f 1 }
  let G (f : N →ₗ[A] M) : N →ₗ[B] ShriekModule A B M := {
    toFun x := ⟨{
      toFun b := f (b • x)
      map_add' b c := by rw [add_smul, map_add]
      map_smul' a b := by rw [smul_assoc, map_smul]; rfl }⟩
    map_add' x y := shriek_ext fun b => by
      change f (b • (x + y)) = f (b • x) + f (b • y)
      rw [smul_add, map_add]
    map_smul' b x := shriek_ext fun c => by
      change f (c • b • x) = f ((b * c) • x)
      rw [mul_comm b c, mul_smul] }
  refine ⟨{
    toFun := fun f => ev.comp (f.restrictScalars A)
    invFun := G
    map_add' := fun _ _ => rfl
    map_smul' := fun a f => LinearMap.ext fun x => shriek_smul A B M a (f x) 1
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro f
    apply LinearMap.ext
    intro x
    apply shriek_ext
    intro b
    change (f (b • x)).toLinearMap 1 = (f x).toLinearMap b
    rw [map_smul]
    change (f x).toLinearMap (b * 1) = _
    rw [mul_one]
  · intro f
    apply LinearMap.ext
    intro x
    change f ((1 : B) • x) = f x
    rw [one_smul]

theorem finiteDualFamily [Module.Finite A M] [Projective A M] :
    ∃ (n : ℕ) (v : Fin n → M) (d : Fin n → M →ₗ[A] A), ∀ m : M, ∑ i, d i m • v i = m := by
  -- Split a finite free presentation and apply the projection to the basis expansion.
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let e := Pi.basisFun A (Fin n)
  refine ⟨n, fun i => p (e i), fun i => (e.coord i).comp s, ?_⟩
  intro m
  have h := congrArg p (e.sum_repr (s m))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (LinearMap.congr_fun hs m)

theorem projection [Module.Finite A M] [Projective A M] :
    Function.Bijective (shriekProjMap A B M) := by
  obtain ⟨n, v, d, hd⟩ := finiteDualFamily A M
  let P := shriekProjMap A B M
  -- Pair each coordinate functional with the corresponding generator.
  let coord (f : ShriekModule A B M) (i : Fin n) : ShriekModule A B A :=
    ⟨(d i).comp f.toLinearMap⟩
  let G (f : ShriekModule A B M) := ∑ i, coord f i ⊗ₜ[A] v i
  have addG (f g : ShriekModule A B M) : G (f + g) = G f + G g := by
    unfold G
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : coord (f + g) i = coord f i + coord g i :=
      shriek_ext fun b => map_add (d i) (f.toLinearMap b) (g.toLinearMap b)
    rw [h, TensorProduct.add_tmul]
  refine Function.bijective_iff_has_inverse.mpr ⟨G, ?_, ?_⟩
  · intro z
    change G (P z) = z
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact add_left_cancel (show G 0 + G 0 = G 0 + 0 by rw [← addG, add_zero, add_zero])
    | add x y hx hy => rw [map_add, addG, hx, hy]
    | tmul f m =>
      have hc (i : Fin n) : coord (P (f ⊗ₜ[A] m)) i = d i m • f := by
        apply shriek_ext
        intro b
        rw [shriek_smul]
        change d i (f.toLinearMap b • m) = d i m • f.toLinearMap b
        rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      unfold G
      simp only [hc, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hd]
  · intro f
    change P (G f) = f
    unfold G
    rw [map_sum]
    apply shriek_ext
    intro b
    let ev : ShriekModule A B M →+ M := {
      toFun g := g.toLinearMap b
      map_zero' := rfl
      map_add' _ _ := rfl }
    change ev (∑ i, P (coord f i ⊗ₜ[A] v i)) = f.toLinearMap b
    rw [map_sum]
    exact hd (f.toLinearMap b)

end Modules

section Polynomials

open Polynomial

variable {k : Type} [Field k] {n : ℕ}

theorem slice_coeff (i : Fin n) (p : k[X]) (m : ℕ) :
    (polySlice k n i p).coeff m = p.coeff (m * n + i.val) := by
  change (∑ q ∈ Finset.range (p.natDegree + 1),
      C (p.coeff (q * n + i.val)) * X ^ q).coeff m = _
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · symm
    apply coeff_eq_zero_of_natDegree_lt
    have : m ≤ m * n := Nat.le_mul_of_pos_right m (Fin.pos i)
    omega

theorem slice_Xn_mul (i : Fin n) (p : k[X]) :
    polySlice k n i (X ^ n * p) = X * polySlice k n i p := by
  ext m
  rw [slice_coeff]
  cases m with
  | zero =>
    rw [zero_mul, zero_add, coeff_X_pow_mul', if_neg (not_le.mpr i.isLt), coeff_X_mul_zero]
  | succ m =>
    rw [coeff_X_mul, slice_coeff, Nat.succ_mul, add_right_comm, coeff_X_pow_mul]

theorem slice_comp_mul (i : Fin n) (a p : k[X]) :
    polySlice k n i (a.comp (X ^ n) * p) = a * polySlice k n i p := by
  induction a using Polynomial.induction_on with
  | C c => rw [C_comp, C_mul', map_smul, C_mul']
  | add a b ha hb => rw [add_comp, add_mul, map_add, ha, hb, add_mul]
  | monomial m c ih =>
    rw [pow_succ, ← mul_assoc, mul_comp, X_comp, mul_comm _ (X ^ n),
      mul_assoc, slice_Xn_mul, ih, mul_comm _ X, ← mul_assoc X]

theorem slice_basis (i j : Fin n) :
    polySlice k n i (X ^ j.val) = if i = j then 1 else 0 := by
  ext m
  rw [slice_coeff, coeff_X_pow]
  cases m with
  | zero =>
    simp only [zero_mul, zero_add, ← Fin.ext_iff]
    split <;> simp
  | succ m =>
    rw [Nat.succ_mul, if_neg (by omega)]
    split <;> simp [coeff_one]

theorem reconstruct_block (j : Fin n) (a : k[X]) :
    a.comp (X ^ n) * X ^ j.val =
      ∑ i : Fin n, (polySlice k n i (a.comp (X ^ n) * X ^ j.val)).comp (X ^ n) * X ^ i.val := by
  rw [Finset.sum_eq_single j]
  · rw [slice_comp_mul, slice_basis, if_pos rfl, mul_one]
  · intro i _ hij
    rw [slice_comp_mul, slice_basis, if_neg hij, mul_zero, zero_comp, zero_mul]
  · simp

theorem reconstruct (hn : 1 ≤ n) (p : k[X]) :
    p = ∑ i : Fin n, (polySlice k n i p).comp (X ^ n) * X ^ i.val := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_comp, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hp hq
  | monomial m c =>
    let j : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    have h : monomial m c = (C c * X ^ (m / n)).comp (X ^ n) * X ^ j.val := by
      rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_assoc, ← pow_add]
      change monomial m c = C c * X ^ (n * (m / n) + m % n)
      rw [Nat.div_add_mod, C_mul_X_pow_eq_monomial]
    rw [h]
    exact reconstruct_block j _

def firstIndex (hn : 1 ≤ n) : Fin n := ⟨0, hn⟩

def finalIndex (hn : 1 ≤ n) : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

-- Multiplying by a power of X before slicing reads an earlier residue class.
theorem slice_shift (i j : Fin n) (h : i.val ≤ j.val) (p : k[X]) :
    polySlice k n j (p * X ^ (j.val - i.val)) = polySlice k n i p := by
  ext m
  rw [slice_coeff, slice_coeff]
  have he : m * n + j.val = m * n + i.val + (j.val - i.val) := by omega
  rw [he, coeff_mul_X_pow]

theorem read_slice (hn : 1 ≤ n) (i : Fin n) (p : k[X]) :
    polySlice k n (finalIndex hn) (p * X ^ (n - 1 - i.val)) = polySlice k n i p :=
  slice_shift i (finalIndex hn) (by change i.val ≤ n - 1; omega) p

theorem trace_sum (hn : 1 ≤ n) (p : k[X]) :
    powerTrace k n p = (n : k) • polySlice k n (firstIndex hn) p := by
  have h (i : Fin n) : polySlice k n i (p * X ^ i.val) = polySlice k n (firstIndex hn) p := by
    exact slice_shift (firstIndex hn) i (Nat.zero_le _) p
  unfold powerTrace
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

theorem trace_X_mul (hn : 1 ≤ n) (p : k[X]) :
    powerTrace k n (X * p) = (n : k) • (X * polySlice k n (finalIndex hn) p) := by
  rw [trace_sum hn, ← read_slice hn (firstIndex hn), ← slice_Xn_mul]
  have e : X * p * X ^ (n - 1 - (firstIndex hn).val) = X ^ n * p := by
    change X * p * X ^ (n - 1) = X ^ n * p
    rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel hn]
  rw [e]

theorem represent (hn : 1 ≤ n) (φ : k[X] →ₗ[k] k[X])
    (hφ : ∀ a p : k[X], φ (a.comp (X ^ n) * p) = a * φ p) :
    ∃! g : k[X], ∀ p : k[X], φ p = polySlice k n (finalIndex hn) (g * p) := by
  -- The exponents complementary to the basis exponents pair to the final slice.
  let g : k[X] := ∑ i : Fin n, (φ (X ^ i.val)).comp (X ^ n) * X ^ (n - 1 - i.val)
  have hg (p : k[X]) : φ p = polySlice k n (finalIndex hn) (g * p) := by
    calc
      φ p = φ (∑ i : Fin n, (polySlice k n i p).comp (X ^ n) * X ^ i.val) :=
        congrArg φ (reconstruct hn p)
      _ = polySlice k n (finalIndex hn) (g * p) := by
        unfold g
        rw [map_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hφ, mul_assoc, mul_comm (X ^ (n - 1 - i.val)) p, slice_comp_mul, read_slice,
          mul_comm]
  refine ⟨g, hg, ?_⟩
  intro f hf
  have eq (i : Fin n) : polySlice k n i f = polySlice k n i g := by
    rw [← read_slice hn i f, ← read_slice hn i g, ← hf, ← hg]
  exact (reconstruct hn f).trans (by simp only [eq]; exact (reconstruct hn g).symm)

theorem slice_dvd (hn : 1 ≤ n) (d : ℕ) (g : k[X]) :
    (∀ p : k[X], X ^ d ∣ polySlice k n (finalIndex hn) (g * p)) ↔ X ^ (n * d) ∣ g := by
  have hx : (X ^ d : k[X]).comp (X ^ n) = X ^ (n * d) := by
    rw [pow_comp, X_comp, pow_mul]
  constructor
  · intro hg
    rw [reconstruct hn g]
    apply Finset.dvd_sum
    intro i _
    have hi : X ^ d ∣ polySlice k n i g := by
      rw [← read_slice hn i]
      exact hg _
    obtain ⟨a, ha⟩ := hi
    rw [ha, mul_comp, hx, mul_assoc]
    exact dvd_mul_right _ _
  · rintro ⟨a, rfl⟩ p
    rw [mul_assoc, ← hx, slice_comp_mul]
    exact dvd_mul_right _ _

theorem degree_one (hn : 1 ≤ n) (e : n = 1) (p : k[X]) :
    polySlice k n (finalIndex hn) p = p := by
  ext m
  rw [slice_coeff]
  simp [finalIndex, e]

theorem ramified (hn : 1 ≤ n) (h : 2 ≤ n) :
    polySlice k n (finalIndex hn) 1 = 0 ∧
    polySlice k n (finalIndex hn) (X ^ (n - 1)) = 1 := by
  have hne : finalIndex hn ≠ firstIndex hn := by
    simp only [Ne, Fin.ext_iff, finalIndex, firstIndex]
    omega
  constructor
  · simpa [firstIndex, finalIndex] using
      (slice_basis (k := k) (finalIndex hn) (firstIndex hn)).trans (if_neg hne)
  · exact (slice_basis (finalIndex hn) (finalIndex hn)).trans (if_pos rfl)

end Polynomials

end ShriekProof

open ShriekProof

theorem OMA.solution : type_of% @OMA.S_mo_369534.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B M N
    intros
    exact adjunction A B M N
  · intro A B M
    intros
    exact projection A B M
  · intro A B K L
    intros
    obtain ⟨e⟩ := traceDuality A B K L
    refine ⟨⟨e⟩, fun h => ?_⟩
    obtain ⟨j⟩ := spanOneEquiv B L
    exact ⟨(e.symm.trans (LinearEquiv.ofEq _ _ h)).trans j⟩
  · intro k _ n hn _
    exact ⟨reconstruct hn, slice_comp_mul, fun p => ⟨trace_sum hn p, trace_X_mul hn p⟩,
      represent hn, slice_dvd hn, degree_one hn, ramified hn⟩
