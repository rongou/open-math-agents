import OMAStatements.S_mo_160695

open OMA.S_mo_160695 MvPolynomial Filter Topology
open scoped DirectSum
namespace Aux160

variable {k : Type*} [Field k]
abbrev P (k : Type*) [Field k] := MvPolynomial (Fin 2) k

noncomputable def expEquiv (r : ℕ) : {s : Fin 2 →₀ ℕ // Finsupp.degree s = r} ≃ Fin (r + 1) where
  toFun s := ⟨s.1 0, by have h := s.2; rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h; omega⟩
  invFun i := ⟨Finsupp.single 0 i.val + Finsupp.single 1 (r - i.val), by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩
  left_inv s := by
    have h := s.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    apply Subtype.ext
    ext j
    fin_cases j <;> simp <;> omega
  right_inv i := by apply Fin.ext; simp

noncomputable def formsEquiv (k : Type*) [Field k] (r : ℕ) : BinaryForms k r ≃ₗ[k] (Fin (r + 1) → k) := by
  unfold BinaryForms
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact (AddMonoidAlgebra.supportedEquivFinsupp _).trans ((Finsupp.domLCongr (expEquiv r)).trans (Finsupp.linearEquivFunOnFinite k k _))

instance formsModuleFinite (r : ℕ) : Module.Finite k (BinaryForms k r) :=
  Module.Finite.of_surjective (formsEquiv k r).symm.toLinearMap (formsEquiv k r).symm.surjective

lemma formsRank (r : ℕ) : Module.finrank k (BinaryForms k r) = r + 1 := by
  rw [(formsEquiv k r).finrank_eq]
  simp

instance formsFinite [Finite k] (r : ℕ) : Finite (BinaryForms k r) :=
  Finite.of_injective (formsEquiv k r) (formsEquiv k r).injective

lemma mapDim (n d r : ℕ) : mapExpectedDimension k n d r = affineExpectedDimension n d r - 1 := by
  unfold mapExpectedDimension CoefficientTuples affineExpectedDimension
  rw [Module.finrank_pi_fintype]
  simp only [formsRank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

lemma affineOne [Finite k] (r : ℕ) : normalizedAffineCount k 3 1 r = 1 := by
  let e : AffinePoints k 3 1 r ≃ (Fin 3 → BinaryForms k r) := {
    toFun := fun x i => x.val i.succ
    invFun := fun y => ⟨Fin.cons (-∑ i, y i) y, by simp [FermatEquation, Fin.sum_univ_succ]⟩
    left_inv := by
      intro x
      have h := x.property
      simp only [FermatEquation, pow_one, Fin.sum_univ_succ] at h
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · apply Subtype.ext
        simp only [Fin.cons_zero, Submodule.coe_neg, Submodule.coe_sum]
        exact (eq_neg_of_add_eq_zero_left h).symm
      · rfl
    right_inv := fun y => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_fun, Nat.card_fin, Nat.card_congr (formsEquiv k r).toEquiv, Nat.card_fun, Nat.card_fin, ← pow_mul] at h
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos (α := k)
  rw [normalizedAffineCount, h, Nat.cast_pow, ← zpow_natCast]
  have he : (((r + 1) * 3 : ℕ) : ℤ) = affineExpectedDimension 3 1 r := by
    simp [affineExpectedDimension]; ring
  rw [he, div_self (by positivity)]

set_option maxHeartbeats 2000000 in
lemma component_mul (p q : P k) (n : ℕ) :
    homogeneousComponent n (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal (homogeneousSubmodule (Fin 2) k)
      (DirectSum.decompose (homogeneousSubmodule (Fin 2) k) p)
      (DirectSum.decompose (homogeneousSubmodule (Fin 2) k) q) n
  rw [← DirectSum.decompose_mul] at h
  have hc (f : P k) (i : ℕ) :
      ((DirectSum.decompose (homogeneousSubmodule (Fin 2) k) f i : BinaryForms k i) : P k) = homogeneousComponent i f := by
    exact MvPolynomial.decomposition.decompose'_apply f i
  simpa only [hc] using h

lemma extreme {p q : P k} {a b : ℕ}
    (h : ∀ i j : ℕ, i + j = a + b → (i,j) ≠ (a,b) →
      homogeneousComponent i p = 0 ∨ homogeneousComponent j q = 0) :
    homogeneousComponent (a+b) (p*q) = homogeneousComponent a p * homogeneousComponent b q := by
  rw [component_mul]
  apply Finset.sum_eq_single (a,b)
  · rintro ⟨i,j⟩ hij hne
    rcases h i j (Finset.HasAntidiagonal.mem_antidiagonal.mp hij) hne with hp | hq
    · simp [hp]
    · simp [hq]
  · simp

lemma homFactors {p q : P k} {r : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (p * q).IsHomogeneous r) : p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree := by
  classical
  let S := fun f : P k => (Finset.range (f.totalDegree + 1)).filter (fun i => homogeneousComponent i f ≠ 0)
  have hmem (f : P k) (i : ℕ) : i ∈ S f ↔ homogeneousComponent i f ≠ 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hn
    by_contra! hle
    exact hn (homogeneousComponent_eq_zero _ _ (by omega))
  have hex (f : P k) (hf : f ≠ 0) : (S f).Nonempty := by
    by_contra hn
    apply hf
    calc
      f = ∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f := (sum_homogeneousComponent f).symm
      _ = 0 := Finset.sum_eq_zero fun i _ => not_not.mp (fun hi => hn ⟨i, (hmem f i).mpr hi⟩)
  let a := (S p).min' (hex p hp)
  let b := (S q).min' (hex q hq)
  let A := (S p).max' (hex p hp)
  let B := (S q).max' (hex q hq)
  have ha : a ∈ S p := Finset.min'_mem _ _
  have hb : b ∈ S q := Finset.min'_mem _ _
  have hA : A ∈ S p := Finset.max'_mem _ _
  have hB : B ∈ S q := Finset.max'_mem _ _
  have hh : ∀ i, homogeneousComponent i (p*q) ≠ 0 → i = r := by
    intro i hi
    by_contra hn
    exact hi ((homogeneousComponent_of_mem (m := i) (n := r) h).trans (if_neg hn))
  have hl : a+b = r := by
    apply hh
    rw [extreme]
    · exact mul_ne_zero ((hmem p _).mp ha) ((hmem q _).mp hb)
    · intro i j hij hn
      by_contra! hh'
      have hi : a ≤ i := Finset.min'_le _ _ ((hmem p _).mpr hh'.1)
      have hj : b ≤ j := Finset.min'_le _ _ ((hmem q _).mpr hh'.2)
      exact hn (Prod.ext (by omega) (by omega))
  have hu : A+B = r := by
    apply hh
    rw [extreme]
    · exact mul_ne_zero ((hmem p _).mp hA) ((hmem q _).mp hB)
    · intro i j hij hn
      by_contra! hh'
      have hi : i ≤ A := Finset.le_max' _ _ ((hmem p _).mpr hh'.1)
      have hj : j ≤ B := Finset.le_max' _ _ ((hmem q _).mpr hh'.2)
      exact hn (Prod.ext (by omega) (by omega))
  have h₁ : a ≤ A := Finset.min'_le _ _ hA
  have h₂ : b ≤ B := Finset.min'_le _ _ hB
  have onlyOne (f : P k) (hf : f ≠ 0) (he : (S f).min' (hex f hf) = (S f).max' (hex f hf)) :
      f.IsHomogeneous f.totalDegree := by
    let m := (S f).min' (hex f hf)
    have hm : m ∈ S f := Finset.min'_mem _ _
    have hm' : m ∈ Finset.range (f.totalDegree + 1) := (Finset.mem_filter.mp hm).1
    have heq : f = homogeneousComponent m f := by
      calc
        f = ∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f := (sum_homogeneousComponent f).symm
        _ = _ := by
          apply Finset.sum_eq_single_of_mem m hm'
          intro j hj hne
          by_contra hnj
          have hj' := (hmem f j).mpr hnj
          have hmin : m ≤ j := Finset.min'_le _ _ hj'
          have hmax : j ≤ m := by dsimp [m]; rw [he]; exact Finset.le_max' _ _ hj'
          exact hne (le_antisymm hmax hmin)
    have hf' : f.IsHomogeneous m := heq.symm ▸ homogeneousComponent_isHomogeneous m f
    rwa [← hf'.totalDegree hf] at hf'
  exact ⟨onlyOne p hp (show a = A by omega), onlyOne q hq (show b = B by omega)⟩

lemma unitC {f : P k} (h : IsUnit f) : ∃ u : kˣ, C (u : k) = f := by
  obtain ⟨ha, hf⟩ := MvPolynomial.isUnit_iff.mp h
  refine ⟨ha.unit, ?_⟩
  rw [IsUnit.unit_spec, ← homogeneousComponent_zero]
  ext s
  rw [coeff_homogeneousComponent]
  by_cases hs : s = 0
  · subst s; simp
  · have hzero := (hf s hs).eq_zero
    simp [hzero]

lemma gcdFactor {ι : Type*} [Fintype ι] (x : ι → P k) (hx : ∃ i, x i ≠ 0) :
    ∃ (g : P k) (y : ι → P k), g ≠ 0 ∧ (∀ i, g*y i = x i) ∧
      (∀ a, (∀ i, a ∣ y i) → IsUnit a) := by
  classical
  letI : NormalizedGCDMonoid (P k) := Classical.choice inferInstance
  let g := Finset.univ.gcd x
  have hg i : g ∣ x i := Finset.gcd_dvd (Finset.mem_univ i)
  choose y hy using hg
  have hgn : g ≠ 0 := by
    obtain ⟨i, hi⟩ := hx
    intro h
    exact hi (by simp [hy i, h])
  refine ⟨g, y, hgn, fun i => (hy i).symm, ?_⟩
  intro a ha
  have hdiv : g*a ∣ g := Finset.dvd_gcd (fun i _ => by rw [hy i]; exact mul_dvd_mul_left g (ha i))
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hgn).mp (by simpa using hdiv : g*a ∣ g*1))

lemma product_unique {ι : Type*} [Fintype ι] {g g' : P k} {y y' : ι → P k}
    (hy : ∀ a, (∀ i, a ∣ y i) → IsUnit a) (hy' : ∀ a, (∀ i, a ∣ y' i) → IsUnit a)
    (h : ∀ i, g*y i = g'*y' i) : ∃ u : kˣ, C (u : k) * g = g' := by
  classical
  letI : NormalizedGCDMonoid (P k) := Classical.choice inferInstance
  have assocGcd (a : P k) (z : ι → P k) (hz : ∀ c, (∀ i, c ∣ z i) → IsUnit c) :
      Associated (Finset.univ.gcd (fun i => a * z i)) a := by
    have hu : IsUnit (Finset.univ.gcd z) := hz _ fun i => Finset.gcd_dvd (Finset.mem_univ i)
    exact (Finset.gcd_mul_left' Finset.univ z a).trans (associated_mul_unit_right _ _ hu).symm
  have hd := (assocGcd g y hy).symm.trans ((funext h) ▸ assocGcd g' y' hy')
  obtain ⟨u, hu⟩ := hd
  obtain ⟨s, hs⟩ := unitC (k := k) u.isUnit
  exact ⟨s, by rw [hs, mul_comm]; exact hu⟩

abbrev Prim (k : Type*) [Field k] (n d r : ℕ) :=
  {x : CoefficientTuples k n r // FermatEquation k d x ∧ x ≠ 0 ∧
    ∀ g : P k, (∀ i, g ∣ (x i : P k)) → IsUnit g}

abbrev NonzeroAff (k : Type*) [Field k] (n d r : ℕ) :=
  {x : CoefficientTuples k n r // FermatEquation k d x ∧ x ≠ 0}

lemma vals_smul {n r : ℕ} (u : kˣ) (x : CoefficientTuples k n r) (i : Fin (n+1)) :
    ((u • x) i : P k) = C (u : k) * (x i : P k) := by
  rw [Units.smul_def, Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_C_mul]

lemma nonzeroCoord {n r : ℕ} {x : CoefficientTuples k n r} (h : x ≠ 0) : ∃ i, (x i : P k) ≠ 0 := by
  by_contra! H
  apply h
  funext i
  exact Subtype.ext (H i)

lemma eqnFactor {n d r s : ℕ} {x : CoefficientTuples k n r} {y : CoefficientTuples k n s}
    {g : P k} (hg : g ≠ 0) (h : ∀ i, (x i : P k) = g * (y i : P k)) :
    FermatEquation k d x ↔ FermatEquation k d y := by
  unfold FermatEquation
  simp_rw [h, mul_pow, ← Finset.mul_sum, mul_eq_zero, pow_ne_zero _ hg, false_or]

lemma primScale {n r : ℕ} {x : CoefficientTuples k n r} (u : kˣ)
    (h : ∀ g : P k, (∀ i, g ∣ (x i : P k)) → IsUnit g) :
    ∀ g : P k, (∀ i, g ∣ ((u • x) i : P k)) → IsUnit g := by
  intro g hg
  apply h g
  intro i
  have hu : IsUnit (C (u : k) : P k) := (Units.isUnit u).map C
  simpa only [vals_smul, hu.dvd_mul_left] using hg i

noncomputable def primEquiv (n d r : ℕ) : MapPoints k n d r × kˣ ≃ Prim k n d r := by
  let f : MapPoints k n d r × kˣ → Prim k n d r := fun ⟨L,u⟩ =>
    ⟨u • L.val.rep, (eqnFactor (C_ne_zero.mpr (Units.ne_zero u)) (vals_smul u L.val.rep)).mpr L.property.1,
      smul_ne_zero (Units.ne_zero u) L.val.rep_nonzero, primScale u L.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨L,u⟩ ⟨L',v⟩ h
    have he : u • L.val.rep = v • L'.val.rep := congrArg Subtype.val h
    have hL : L = L' := by
      apply Subtype.ext
      rw [← L.val.mk_rep, ← L'.val.mk_rep, Projectivization.mk_eq_mk_iff]
      refine ⟨u⁻¹ * v, ?_⟩
      rw [mul_smul, ← he, inv_smul_smul]
    subst L'
    obtain ⟨i, hi⟩ := nonzeroCoord L.val.rep_nonzero
    have hp := congrArg (fun x : CoefficientTuples k n r => (x i : P k)) he
    change ((u • L.val.rep) i : P k) = ((v • L.val.rep) i : P k) at hp
    rw [vals_smul, vals_smul, mul_left_inj' hi] at hp
    exact Prod.ext rfl (Units.ext (C_injective _ _ hp))
  · intro x
    let L := Projectivization.mk k x.val x.property.2.1
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep k x.val x.property.2.1
    have he : u • x.val = L.rep := hu
    have hp : FermatEquation k d L.rep ∧ ∀ g : P k, (∀ i, g ∣ (L.rep i : P k)) → IsUnit g := by
      rw [← he]
      exact ⟨(eqnFactor (C_ne_zero.mpr (Units.ne_zero u)) (vals_smul u x.val)).mpr x.property.1, primScale u x.property.2.2⟩
    refine ⟨(⟨L,hp⟩, u⁻¹), Subtype.ext ?_⟩
    change u⁻¹ • L.rep = x.val
    rw [← he, inv_smul_smul]

lemma proj_mul_rep {r : ℕ} (L : Projectivization k (BinaryForms k r)) :
    (L.rep : P k) ≠ 0 := fun h => L.rep_nonzero (Subtype.ext h)

noncomputable def prodMap (n d r : ℕ) (s : Σ e : Fin (r+1), Projectivization k (BinaryForms k e) × Prim k n d (r-e)) :
    NonzeroAff k n d r := by
  let e := s.1
  let g := s.2.1
  let y := s.2.2
  have he : e.val + (r-e.val) = r := Nat.add_sub_of_le (by omega)
  let x : CoefficientTuples k n r := fun i =>
    ⟨(g.rep : P k) * (y.val i : P k), by
      exact (congrArg (fun j : ℕ => ((g.rep : P k) * (y.val i : P k)).IsHomogeneous j) he).mp
        (IsHomogeneous.mul g.rep.property (y.val i).property)⟩
  have hg := proj_mul_rep g
  refine ⟨x, (eqnFactor hg (fun _ => rfl)).mpr y.property.1, ?_⟩
  obtain ⟨i, hi⟩ := nonzeroCoord y.property.2.1
  intro h
  exact mul_ne_zero hg hi (congrArg (fun z : CoefficientTuples k n r => (z i : P k)) h)

lemma prodInj (n d r : ℕ) : Function.Injective (prodMap (k := k) n d r) := by
  rintro ⟨e,L,y⟩ ⟨e',L',y'⟩ h
  have hh (i : Fin (n+1)) : (L.rep : P k) * (y.val i : P k) = (L'.rep : P k) * (y'.val i : P k) :=
    congrArg (fun z : NonzeroAff k n d r => (z.val i : P k)) h
  obtain ⟨u, hu⟩ := product_unique y.property.2.2 y'.property.2.2 hh
  have he : e = e' := by
    apply Fin.ext
    have h₁ : (L'.rep : P k).IsHomogeneous e := hu ▸ (IsHomogeneous.C_mul L.rep.property (u : k))
    exact (h₁.totalDegree (proj_mul_rep L')).symm.trans (IsHomogeneous.totalDegree L'.rep.property (proj_mul_rep L'))
  subst e'
  have hL : L' = L := by
    rw [← L'.mk_rep, ← L.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨u, Subtype.ext (by simpa [Units.smul_def, Submodule.coe_smul_of_tower, smul_eq_C_mul] using hu)⟩
  subst L'
  have hy : y = y' := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact mul_left_cancel₀ (proj_mul_rep L) (hh i)
  subst y'
  rfl

lemma prodSurj (n d r : ℕ) : Function.Surjective (prodMap (k := k) n d r) := by
  intro x
  obtain ⟨i, hi⟩ := nonzeroCoord x.property.2
  obtain ⟨g,y,hg,hy,hp⟩ := gcdFactor (fun j => (x.val j : P k)) ⟨i,hi⟩
  have hy0 : y i ≠ 0 := by intro h; exact hi (by rw [← hy i, h, mul_zero])
  have hom (j) : (g*y j).IsHomogeneous r := by rw [hy j]; exact (x.val j).property
  have hgH := (homFactors hg hy0 (hom i)).1
  have deg {j} (hj : y j ≠ 0) : g.totalDegree + (y j).totalDegree = r := by
    have hh := hgH.mul (homFactors hg hj (hom j)).2
    exact (hh.totalDegree (mul_ne_zero hg hj)).symm.trans ((hom j).totalDegree (mul_ne_zero hg hj))
  let e : Fin (r+1) := ⟨g.totalDegree, by have := deg hy0; omega⟩
  let gb : BinaryForms k e := ⟨g,hgH⟩
  have hgb : gb ≠ 0 := fun h => hg (congrArg Subtype.val h)
  let L := Projectivization.mk k gb hgb
  obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep k gb hgb
  have hu' : (L.rep : P k) = C (u : k) * g := by
    rw [← hu, Units.smul_def, Submodule.coe_smul_of_tower, smul_eq_C_mul]
  let Y : CoefficientTuples k n (r-e) := fun j => ⟨y j, by
    by_cases hj : y j = 0
    · rw [hj]; exact isHomogeneous_zero _ _ _
    · have he : (y j).totalDegree = r - e.val := by have h := deg hj; dsimp [e]; omega
      exact he ▸ (homFactors hg hj (hom j)).2⟩
  let Z := u⁻¹ • Y
  have hmul (j) : (x.val j : P k) = (L.rep : P k) * (Z j : P k) := by
    rw [hu', vals_smul, ← hy j]
    change g*y j = (C (u : k)*g)*(C ((↑(u⁻¹) : k))*y j)
    rw [show (C (u : k)*g)*(C ((↑(u⁻¹) : k))*y j) = (C (u : k)*C ((↑(u⁻¹) : k)))*(g*y j) by ring,
      ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hZ : Z ≠ 0 := by
    intro h
    exact hi (by rw [hmul i,h]; simp)
  let z : Prim k n d (r-e) := ⟨Z, (eqnFactor (proj_mul_rep L) hmul).mp x.property.1, hZ, primScale u⁻¹ hp⟩
  refine ⟨⟨e,L,z⟩, Subtype.ext ?_⟩
  funext j
  exact Subtype.ext (hmul j).symm

noncomputable def zeroSplit (n d r : ℕ) (hd : 0 < d) : Unit ⊕ NonzeroAff k n d r ≃ AffinePoints k n d r := by
  classical
  have h0 : FermatEquation k (n := n) (r := r) d 0 := by simp [FermatEquation, hd.ne']
  apply Equiv.ofBijective (Sum.elim (fun _ => ⟨0,h0⟩) (fun x => ⟨x.val,x.property.1⟩))
  constructor
  · rintro (⟨⟩ | x) (⟨⟩ | y) h
    · rfl
    · exact False.elim (y.property.2 (congrArg Subtype.val h).symm)
    · exact False.elim (x.property.2 (congrArg Subtype.val h))
    · have he : x.val = y.val := congrArg (fun a : AffinePoints k n d r => a.val) h
      exact congrArg Sum.inr (Subtype.ext he)
  · intro ⟨x,hx⟩
    by_cases he : x = 0
    · subst x; exact ⟨Sum.inl (),rfl⟩
    · exact ⟨Sum.inr ⟨x,hx,he⟩,rfl⟩

lemma affineCard [Finite k] (n d r : ℕ) (hd : 0 < d) :
    (Nat.card (AffinePoints k n d r) : ℝ) = 1 + ((Nat.card k : ℝ)-1) *
      ∑ e ∈ Finset.range (r+1), (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * (Nat.card (MapPoints k n d (r-e)) : ℝ) := by
  classical
  let E : (Σ e : Fin (r+1), Projectivization k (BinaryForms k e) × (MapPoints k n d (r-e) × kˣ)) ≃ NonzeroAff k n d r :=
    (Equiv.sigmaCongrRight fun e : Fin (r+1) => Equiv.prodCongr
      (Equiv.refl (Projectivization k (BinaryForms k e))) (primEquiv (k := k) n d (r-e.val))).trans
      (Equiv.ofBijective (prodMap n d r) ⟨prodInj n d r, prodSurj n d r⟩)
  haveI : ∀ s, Finite (MapPoints k n d s) := fun _ => by unfold MapPoints; infer_instance
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  have hu : Nat.card kˣ = Nat.card k - 1 := by
    letI := Fintype.ofFinite k
    rw [← Fintype.card_eq_nat_card, Fintype.card_units, Fintype.card_eq_nat_card]
  have hU : Nat.card Unit = 1 := by simp
  rw [← Nat.card_congr (zeroSplit n d r hd), Nat.card_sum, hU, ← Nat.card_congr E, Nat.card_sigma]
  simp only [Nat.card_prod, hu, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hq]
  have hs := Fin.sum_univ_eq_sum_range (fun i : ℕ => (Nat.card (Projectivization k (BinaryForms k i)) : ℝ) *
    ((Nat.card (MapPoints k n d (r-i)) : ℝ) * ((Nat.card k : ℝ)-1))) (r+1)
  rw [Finset.mul_sum, hs]
  apply congrArg (fun x : ℝ => 1+x)
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma algebraNormalize (q : ℝ) (hq : 0 < q) (n d r : ℕ) (P M : ℕ → ℝ) (card : ℝ)
    (h : card = 1 + (q-1) * ∑ e ∈ Finset.range (r+1), P e * M (r-e)) :
    card / q ^ affineExpectedDimension n d r = q ^ (-(affineExpectedDimension n d r)) +
    (1-q⁻¹) * ∑ e ∈ Finset.range (r+1), (P e * (q^((d:ℤ)-n-1))^e) *
      (M (r-e) / q^(affineExpectedDimension n d (r-e) - 1)) := by
  rw [h, add_div, one_div, ← zpow_neg, mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have hel : e ≤ r := by simpa using he
  have hex : ((d:ℤ)-n-1)*(e:ℤ) - (affineExpectedDimension n d (r-e)-1) = 1 - affineExpectedDimension n d r := by
    rw [affineExpectedDimension, affineExpectedDimension, Nat.cast_sub hel]
    ring
  calc
    _ = (q-1) * (P e * M (r-e)) * q^(-affineExpectedDimension n d r) := by rw [zpow_neg]; ring
    _ = (1-q⁻¹) * (P e * M (r-e)) * (q * q^(-affineExpectedDimension n d r)) := by field_simp
    _ = _ := by
      rw [← zpow_one_add₀ hq.ne', ← zpow_natCast, ← zpow_mul, div_eq_mul_inv,
        ← zpow_neg, show ((1:ℤ) + -affineExpectedDimension n d r) = 1 - affineExpectedDimension n d r by ring,
        ← hex, zpow_sub₀ hq.ne', div_eq_mul_inv, ← zpow_neg]
      ring

lemma normalized [Finite k] (n d r : ℕ) (hd : 0 < d) :
    let q : ℝ := Nat.card k
    normalizedAffineCount k n d r = q ^ (-(affineExpectedDimension n d r)) +
      (1-q⁻¹) * ∑ e ∈ Finset.range (r+1),
      ((Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * (q^((d:ℤ)-n-1))^e) * normalizedMapCount k n d (r-e) := by
  dsimp only
  simp only [normalizedAffineCount, normalizedMapCount, mapDim]
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos (α := k)
  exact algebraNormalize (Nat.card k : ℝ) hq n d r
    (fun e => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ))
    (fun s => (Nat.card (MapPoints k n d s) : ℝ))
    (Nat.card (AffinePoints k n d r) : ℝ) (affineCard (k := k) n d r hd)

lemma timesMon (a : ℝ) : PowerSeries.monomial 1 a = PowerSeries.C a * PowerSeries.X := by
  rw [PowerSeries.X_eq, ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_mul_monomial]
  simp

lemma shift0 (a : ℝ) (F : PowerSeries ℝ) : PowerSeries.coeff 0 ((1 - PowerSeries.monomial 1 a) * F) = PowerSeries.coeff 0 F := by
  rw [timesMon, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rw [mul_comm PowerSeries.X, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]

lemma shiftS (a : ℝ) (F : PowerSeries ℝ) (n : ℕ) : PowerSeries.coeff (n+1) ((1 - PowerSeries.monomial 1 a) * F) = PowerSeries.coeff (n+1) F - a * PowerSeries.coeff n F := by
  rw [timesMon, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rw [mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X]

lemma series (q t : ℝ) : (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q*t)) *
    PowerSeries.mk (fun n => (∑ i ∈ Finset.range (n+1), q^i) * t^n) = 1 := by
  rw [mul_comm (1 - PowerSeries.monomial 1 t), mul_assoc]
  have h : (1 - PowerSeries.monomial 1 t) * PowerSeries.mk (fun n => (∑ i ∈ Finset.range (n+1), q^i) * t^n) = PowerSeries.mk (fun n => (q*t)^n) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [shift0]
    | succ n => simp only [shiftS, PowerSeries.coeff_mk, Finset.sum_range_succ (n := n+1), mul_pow, pow_succ t]; ring
  rw [h]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [shift0]
  | succ n => simp [shiftS, PowerSeries.coeff_one, pow_succ']

lemma seriesCount [Finite k] (t : ℝ) :
    let q : ℝ := Nat.card k
    (1 - PowerSeries.monomial 1 t) * (1 - PowerSeries.monomial 1 (q*t)) *
    PowerSeries.mk (fun e => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * t^e) = 1 := by
  have h (e : ℕ) := Projectivization.card_of_finrank k (BinaryForms k e) (formsRank (k := k) e)
  simpa only [h, Nat.cast_sum, Nat.cast_pow] using (series (Nat.card k : ℝ) t)

lemma conv (A B W : ℕ → ℝ) (c a b : ℝ)
    (h : ∀ r, A r = c * ∑ e ∈ Finset.range (r+1), W e * B (r-e))
    (hs : (1 - PowerSeries.monomial 1 a) * (1 - PowerSeries.monomial 1 b) * PowerSeries.mk W = 1) :
    ∀ r, c * B (r+2) = A (r+2) - b * A (r+1) - a * (A (r+1) - b * A r) := by
  have H : PowerSeries.mk A = PowerSeries.mk W * (PowerSeries.C c * PowerSeries.mk B) := by
    apply PowerSeries.ext
    intro r
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    have hh := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => W i * (c * B j)) r
    rw [hh, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have G : (1 - PowerSeries.monomial 1 a) * ((1 - PowerSeries.monomial 1 b) * PowerSeries.mk A) = PowerSeries.C c * PowerSeries.mk B := by
    rw [H, ← mul_assoc, ← mul_assoc, hs, one_mul]
  intro r
  have hg := congrArg (PowerSeries.coeff (r+2)) G
  simp only [shiftS, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at hg
  exact hg.symm

lemma boundCounter (v : ℝ) (hv : 0 < v) (hv' : v < 1) (B : ℕ → ℝ)
    (h : ∀ r : ℕ, (1-v)*B (r+2) = (1-(v^3)^(r+3)) - v^2*(1-(v^3)^(r+2)) -
        v^3*((1-(v^3)^(r+2)) - v^2*(1-(v^3)^(r+1)))) :
    ¬ Asymptotics.IsBigO atTop (fun r : ℕ => 1 - (1-v)*B r * (1 / ((1-v^2)*(1-v)))) (fun r : ℕ => (v^3)^r) := by
  let a := v^3
  let b := v^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hav : a < v := by dsimp [a]; nlinarith [mul_pos hv (mul_pos hv (sub_pos.mpr hv')), mul_pos hv (sub_pos.mpr hv')]
  have hb : b < 1 := by dsimp [b]; nlinarith [mul_pos hv (sub_pos.mpr hv')]
  have tp : Tendsto (fun r : ℕ => a^r) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le (hav.trans hv')
  have tA (s : ℕ) : Tendsto (fun r : ℕ => 1-a^(r+s)) atTop (𝓝 1) := by
    simpa only [pow_add, zero_mul, sub_zero] using tendsto_const_nhds.sub (tp.mul_const (a^s))
  let L := 1 / ((1-b)*(1-v))
  have tC : Tendsto (fun r : ℕ => (1-v)*B (r+2)) atTop (𝓝 (1-b-a*(1-b))) := by
    simpa only [h, mul_one] using ((tA 3).sub ((tA 2).const_mul b)).sub (((tA 2).sub ((tA 1).const_mul b)).const_mul a)
  intro hbO
  have t0 := (hbO.trans_tendsto tp).comp (tendsto_add_atTop_nat 2)
  have tL : Tendsto (fun r : ℕ => 1 - (1-v)*B (r+2)*L) atTop (𝓝 (1-(1-b-a*(1-b))*L)) :=
    tendsto_const_nhds.sub (tC.mul_const L)
  have he := tendsto_nhds_unique tL t0
  have hne₁ : 1-b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hb)
  have hne₂ : 1-v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv')
  have he' : 1-(1-a)/(1-v) = 0 := by
    calc
      _ = 1-(1-b-a*(1-b))*L := by dsimp [L]; field_simp
      _ = 0 := he
  have := (div_eq_iff hne₂).mp (sub_eq_zero.mp he').symm
  linarith

lemma asymCounter [Finite k] :
    let q : ℝ := Nat.card k
    let z : ℝ := q ^ ((1 : ℤ) - (3 : ℤ))
    ¬ Asymptotics.IsBigO atTop
      (fun r : ℕ => normalizedAffineCount k 3 1 r - (1-q⁻¹)*normalizedMapCount k 3 1 r * (1/((1-z)*(1-q*z))))
      (fun r : ℕ => q^((r:ℤ)*((1:ℤ)-3-1))) := by
  let q : ℝ := Nat.card k
  let v := q⁻¹
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card (α := k))
  have hn : q ≠ 0 := by linarith
  have hv : 0 < v := inv_pos.mpr (zero_lt_one.trans hq)
  have hv' : v < 1 := inv_lt_one_of_one_lt₀ hq
  have hp (s : ℕ) : q ^ (-(s : ℤ)) = v^s := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hmul (s : ℕ) : q * v^(s+1) = v^s := by
    rw [pow_succ, ← mul_assoc, mul_comm q, mul_assoc, show q*v = 1 by exact mul_inv_cancel₀ hn, mul_one]
  have hA (r : ℕ) : q^(-affineExpectedDimension 3 1 r) = (v^3)^(r+1) := by
    rw [show -affineExpectedDimension 3 1 r = -((3*(r+1) : ℕ) : ℤ) by simp [affineExpectedDimension]; ring, hp, pow_mul]
  let B := normalizedMapCount k 3 1
  let W := fun e : ℕ => (Nat.card (Projectivization k (BinaryForms k e)) : ℝ) * (v^3)^e
  have hI (r : ℕ) : (1-(v^3)^(r+1)) = (1-v)*∑ e ∈ Finset.range (r+1), W e * B (r-e) := by
    have h := normalized (k := k) 3 1 r (by norm_num)
    change normalizedAffineCount k 3 1 r = q^(-affineExpectedDimension 3 1 r) +
      (1-v)*∑ e ∈ Finset.range (r+1), ((Nat.card (Projectivization k (BinaryForms k e)) : ℝ)*(q^(-(3:ℤ)))^e)*B (r-e) at h
    rw [affineOne, hA, show q ^ (-(3:ℤ)) = v^3 from hp 3] at h
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))
  have hS : (1 - PowerSeries.monomial 1 (v^3)) * (1 - PowerSeries.monomial 1 (v^2)) * PowerSeries.mk W = 1 := by
    rw [← hmul 2]
    exact seriesCount (k := k) (v^3)
  have hc := conv (fun r => 1-(v^3)^(r+1)) B W (1-v) (v^3) (v^2) hI hS
  change ¬ Asymptotics.IsBigO atTop
      (fun r : ℕ => normalizedAffineCount k 3 1 r - (1-v)*B r * (1/((1-q^(-(2:ℤ)))*(1-q*q^(-(2:ℤ))))))
      (fun r : ℕ => q^((r:ℤ)*(-(3:ℤ))))
  simp_rw [affineOne, show q^(-(2:ℤ)) = v^2 from hp 2, show q*v^2 = v from (hmul 1).trans (pow_one v),
    mul_comm (_ : ℤ) (-(3:ℤ)), zpow_mul, show q^(-(3:ℤ)) = v^3 from hp 3, zpow_natCast]
  exact boundCounter v hv hv' B hc

end Aux160

open Aux160

theorem OMA.solution : type_of% @OMA.S_mo_160695.main := by
  intro k _ _
  constructor
  · intro n d hd
    dsimp only
    exact ⟨mapDim n d, fun r => normalized n d r hd, seriesCount _⟩
  · intro h
    exact asymCounter (k := k) (h 3 1 (by norm_num) (by norm_num))