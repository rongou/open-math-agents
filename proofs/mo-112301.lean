import OMAStatements.S_mo_112301

-- Crux: for every natural number d with 1 ≤ d, the degree-d homogeneous
-- quotient of ℚ[x,y,z,w] by (x,y*z*w) ∩ (y,z+w) has ℚ-dimension 4*d.
-- The plane triangle and the other line share a single reduced point.
-- The witness field is a universe lift of ℚ.

open MvPolynomial
open OMA.S_mo_112301

namespace Mo112301

noncomputable section

universe u

def K := ULift.{u} ℚ
instance : Field K := inferInstanceAs (Field (ULift ℚ))
abbrev R := CoordinateRing K
abbrev x : R := X 0
abbrev y : R := X 1
abbrev z : R := X 2
abbrev w : R := X 3
abbrev t : R := z + w
abbrev g : R := y * z * w

def plane : Ideal R := Ideal.span {x, g}
def line : Ideal R := Ideal.span {y, t}
def curve : Ideal R := plane ⊓ line
def generators : Fin 3 → R := ![x * y, x * t, g]

local instance : GradedAlgebra (homogeneousSubmodule (Fin 4) K) := MvPolynomial.gradedAlgebra

private abbrev V (d : ℕ) := homogeneousSubmodule (Fin 4) K d
private abbrev piece (J : Ideal R) (d : ℕ) := (J.restrictScalars K).comap (V d).subtype
private abbrev Graded (J : Ideal R) := J.IsHomogeneous (homogeneousSubmodule (Fin 4) K)

private theorem graded_span (s : Set R)
    (hs : ∀ p ∈ s, ∃ d, p.IsHomogeneous d) : Graded (Ideal.span s) := by
  exact Ideal.homogeneous_span _ _ hs

private def degreeSym {σ : Type*} [DecidableEq σ] (d : ℕ) :
    {a : σ →₀ ℕ // a.degree = d} ≃ Sym σ d where
  toFun a := ⟨a.1.toMultiset, (Finsupp.card_toMultiset _).trans a.2⟩
  invFun a := ⟨a.1.toFinsupp, by
    exact (Finsupp.card_toMultiset _).symm.trans
      ((congrArg Multiset.card (Multiset.toFinsupp_toMultiset a.1)).trans a.2)⟩
  left_inv a := Subtype.ext (Finsupp.toMultiset_toFinsupp _)
  right_inv a := Subtype.ext (Multiset.toFinsupp_toMultiset _)

private instance finiteV (d : ℕ) : Module.Finite K (V d) := by
  classical
  have hv : V d = restrictSupport K {a | a.degree = d} :=
    homogeneousSubmodule_eq_finsupp_supported (Fin 4) K d
  rw [hv]
  letI : Finite (↑({a : Fin 4 →₀ ℕ | a.degree = d} : Set _) : Type) :=
    Finite.of_injective _ (degreeSym d).injective
  exact Module.Finite.of_basis (basisRestrictSupport (R := K) {a | a.degree = d})

private theorem hilbert_inf_add_sup (J L : Ideal R) (hJ : Graded J) (hL : Graded L)
    (d : ℕ) : hilbertFunction (J ⊓ L) d + hilbertFunction (J ⊔ L) d =
      hilbertFunction J d + hilbertFunction L d := by
  have hi : piece (J ⊓ L) d = piece J d ⊓ piece L d := rfl
  have hs : piece (J ⊔ L) d = piece J d ⊔ piece L d := by
    apply le_antisymm
    swap
    · exact sup_le (fun _ hp => (le_sup_left : J ≤ J ⊔ L) hp)
        (fun _ hp => (le_sup_right : L ≤ J ⊔ L) hp)
    intro p hp
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (show (p : R) ∈ J ⊔ L from hp)
    apply Submodule.mem_sup.mpr
    refine ⟨⟨homogeneousComponent d a, homogeneousComponent_mem _ _⟩,
      homogeneousComponent_mem_of_mem hJ ha d,
      ⟨homogeneousComponent d b, homogeneousComponent_mem _ _⟩,
      homogeneousComponent_mem_of_mem hL hb d, ?_⟩
    apply Subtype.ext
    change homogeneousComponent d a + homogeneousComponent d b = (p : R)
    rw [← map_add, hab, homogeneousComponent_eq_self p.property]
  have hf (A : Ideal R) :
      hilbertFunction A d + Module.finrank K (piece A d) = Module.finrank K (V d) :=
    Submodule.finrank_quotient_add_finrank _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (piece J d) (piece L d)
  have h1 := hf (J ⊓ L)
  have h2 := hf (J ⊔ L)
  rw [hi] at h1
  rw [hs] at h2
  have h3 := hf J
  have h4 := hf L
  omega

private def vars (s : Set (Fin 4)) : Ideal R := Ideal.span (X '' s)

private theorem vars_graded (s : Set (Fin 4)) : Graded (vars s) := by
  apply graded_span
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨1, isHomogeneous_X _ _⟩

private theorem vars_union (a b : Set (Fin 4)) : vars (a ∪ b) = vars a ⊔ vars b := by
  simp [vars, Set.image_union, Ideal.span_union]

private theorem vars_mem {s : Set (Fin 4)} {p : R} :
    p ∈ vars s ↔ ∀ m ∈ p.support, ∃ j ∈ s, m j ≠ 0 :=
  mem_ideal_span_X_image

private theorem finrank_supported (s : Set (Fin 4 →₀ ℕ)) [Finite s] :
    Module.finrank K (restrictSupport K s) = Nat.card s := by
  classical
  letI := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (basisRestrictSupport (R := K) s)

private def deg_restrict_equiv (s : Set (Fin 4)) (d : ℕ) :
    {a : Fin 4 →₀ ℕ // a.degree = d ∧ ∀ j ∈ s, a j = 0} ≃
      {a : (sᶜ : Set (Fin 4)) →₀ ℕ // a.degree = d} := by
  classical
  let f : (sᶜ : Set (Fin 4)) → Fin 4 := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have aux (a : Fin 4 →₀ ℕ) (ha : ∀ j ∈ s, a j = 0) :
      Finsupp.mapDomain f (a.subtypeDomain (· ∈ sᶜ)) = a := by
    ext j
    by_cases hj : j ∈ s
    · rw [ha j hj, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨v, rfl⟩
      exact v.property hj
    · rw [show j = f ⟨j, hj⟩ from rfl, Finsupp.mapDomain_apply hf, Finsupp.subtypeDomain_apply]
  refine
    { toFun := fun a => ⟨a.1.subtypeDomain (· ∈ sᶜ), by
        rw [← Finsupp.degree_mapDomain f, aux _ a.2.2]
        exact a.2.1⟩
      invFun := fun a => ⟨Finsupp.mapDomain f a.1, by
        refine ⟨(Finsupp.degree_mapDomain f _).trans a.2, fun j hj => ?_⟩
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨v, rfl⟩
        exact v.property hj⟩
      left_inv := fun a => Subtype.ext (aux _ a.2.2)
      right_inv := fun a => Subtype.ext (by
        ext j
        rw [Finsupp.subtypeDomain_apply]
        exact Finsupp.mapDomain_apply hf a.1 j) }

private theorem supp_union (a b : Set (Fin 4 →₀ ℕ)) :
    restrictSupport K (a ∪ b) = restrictSupport K a ⊔ restrictSupport K b := by
  simp only [restrictSupport_eq_span, Set.image_union, Submodule.span_union]

private theorem supp_inter (a b : Set (Fin 4 →₀ ℕ)) :
    restrictSupport K (a ∩ b) = restrictSupport K a ⊓ restrictSupport K b := by
  apply Submodule.ext
  intro p
  simp [mem_restrictSupport_iff, Set.subset_inter_iff]

private theorem vars_hilbert (s : Set (Fin 4)) (d : ℕ) :
    hilbertFunction (vars s) d = Nat.card (Sym (sᶜ : Set (Fin 4)) d) := by
  classical
  let A : Set (Fin 4 →₀ ℕ) := {m | m.degree = d ∧ ∃ j ∈ s, m j ≠ 0}
  let B : Set (Fin 4 →₀ ℕ) := {m | m.degree = d ∧ ∀ j ∈ s, m j = 0}
  have hA : (piece (vars s) d).map (V d).subtype = restrictSupport K A := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    apply Submodule.ext
    intro p
    change (p.IsHomogeneous d ∧ p ∈ vars s) ↔ p ∈ restrictSupport K A
    rw [vars_mem, mem_restrictSupport_iff]
    constructor
    · rintro ⟨h1, h2⟩ m hm
      have hm' : m ∈ p.support := hm
      refine ⟨?_, h2 m hm'⟩
      rw [Finsupp.degree_eq_weight_one]
      exact h1 (mem_support_iff.mp hm')
    · intro h
      refine ⟨?_, fun m hm => (h hm).2⟩
      intro m hm
      change Finsupp.weight (fun _ => 1) m = d
      rw [← Finsupp.degree_eq_weight_one]
      exact (h (mem_support_iff.mpr hm)).1
  have hAB : restrictSupport K A ⊔ restrictSupport K B = V d := by
    rw [← supp_union]
    change restrictSupport K (A ∪ B) = homogeneousSubmodule (Fin 4) K d
    rw [homogeneousSubmodule_eq_finsupp_supported]
    change restrictSupport K (A ∪ B) = restrictSupport K {m | m.degree = d}
    congr 1
    ext m
    simp only [Set.mem_union, A, B, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hd
      by_cases h : ∀ j ∈ s, m j = 0
      · exact Or.inr ⟨hd,h⟩
      · push_neg at h
        exact Or.inl ⟨hd,h⟩
  have hEmpty : A ∩ B = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro m ⟨h1,h2⟩
    obtain ⟨j,hj,hne⟩ := h1.2
    exact hne (h2.2 j hj)
  have hdis : Disjoint (restrictSupport K A) (restrictSupport K B) := by
    rw [disjoint_iff, ← supp_inter, hEmpty, restrictSupport_eq_span]
    simp
  letI : Finite A := Finite.of_injective
    (fun m : A => degreeSym d ⟨m.1,m.2.1⟩) (fun _ _ h =>
      Subtype.ext (congrArg (fun a : {a : Fin 4 →₀ ℕ // a.degree = d} => a.1) ((degreeSym d).injective h)))
  letI : Module.Finite K (restrictSupport K A) :=
    Module.Finite.of_basis (basisRestrictSupport (R := K) A)
  have hBf : Finite B :=
    Finite.of_injective _ ((deg_restrict_equiv s d).trans (degreeSym d)).injective
  letI : Fintype B := Fintype.ofFinite B
  letI : Module.Finite K (restrictSupport K B) := Module.Finite.of_basis (basisRestrictSupport (R := K) B)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (restrictSupport K A) (restrictSupport K B)
  rw [hAB, hdis.eq_bot, finrank_bot, add_zero] at hh
  have he := (Submodule.equivMapOfInjective (V d).subtype Subtype.val_injective
    (piece (vars s) d)).finrank_eq
  rw [hA] at he
  have hf : hilbertFunction (vars s) d + Module.finrank K (piece (vars s) d) =
      Module.finrank K (V d) := Submodule.finrank_quotient_add_finrank _
  rw [finrank_supported B] at hh
  have hc : Nat.card B = Nat.card (Sym (sᶜ : Set (Fin 4)) d) :=
    Nat.card_congr ((deg_restrict_equiv s d).trans (degreeSym d))
  rw [hc] at hh
  omega

private def shearVars (j : Fin 4) : R :=
  if j = 2 then t else if j = 3 then -w else X j

private def shearHom : R →ₐ[K] R := aeval shearVars

private theorem shear_involutive : shearHom.comp shearHom = AlgHom.id K R := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  change aeval shearVars (aeval shearVars (X j)) = X j
  rw [aeval_X]
  fin_cases j <;> simp [shearVars, map_add, map_neg]

private def shear : R ≃ₐ[K] R :=
  AlgEquiv.ofAlgHom shearHom shearHom shear_involutive shear_involutive

private theorem shear_homogeneous {p : R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (shearHom p).IsHomogeneous d := by
  have hh : ∀ j, (shearVars j).IsHomogeneous 1 := by
    intro j
    fin_cases j <;> simp only [shearVars, Fin.isValue, Fin.reduceEq, if_true, if_false]
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).neg
  change (aeval shearVars p).IsHomogeneous d
  simpa only [one_mul] using hp.aeval shearVars hh

private def shearV (d : ℕ) : V d ≃ₗ[K] V d where
  toFun p := ⟨shearHom p, shear_homogeneous p.property⟩
  invFun p := ⟨shearHom p, shear_homogeneous p.property⟩
  left_inv p := Subtype.ext (DFunLike.congr_fun shear_involutive (p : R))
  right_inv p := Subtype.ext (DFunLike.congr_fun shear_involutive (p : R))
  map_add' p q := Subtype.ext (map_add shearHom _ _)
  map_smul' c p := Subtype.ext (map_smul shearHom _ _)

private theorem hilbert_shear (J : Ideal R) (d : ℕ) :
    hilbertFunction (J.map shearHom.toRingHom) d = hilbertFunction J d := by
  have hmap : (piece J d).map (shearV d).toLinearMap =
      piece (J.map shearHom.toRingHom) d := by
    apply Submodule.ext
    intro p
    rw [Submodule.mem_map]
    change (∃ q : V d, (q : R) ∈ J ∧ shearV d q = p) ↔
      (p : R) ∈ J.map shearHom.toRingHom
    rw [Ideal.mem_map_iff_of_surjective shearHom.toRingHom (show Function.Surjective shearHom from shear.surjective)]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, he⟩
      have hq' : shearHom (p : R) = q := by
        rw [← he]
        exact DFunLike.congr_fun shear_involutive q
      exact ⟨⟨q, hq' ▸ shear_homogeneous p.property⟩, hq, Subtype.ext he⟩
  exact (Submodule.Quotient.equiv _ _ (shearV d) hmap).finrank_eq.symm

private theorem vars_pair (a b : Fin 4) : vars {a,b} = Ideal.span {X a, X b} := by
  simp [vars, Set.image_insert_eq]

private theorem vars_triple (a b c : Fin 4) :
    vars {a,b,c} = Ideal.span {X a, X b, X c} := by
  simp [vars, Set.image_insert_eq]

private theorem line_map : (vars {1,2}).map shearHom.toRingHom = line := by
  rw [vars_pair, Ideal.map_span]
  simp [line, shearHom, shearVars, Set.image_insert_eq]

private theorem sum_map : (vars {0,1,2}).map shearHom.toRingHom = plane ⊔ line := by
  rw [vars_triple, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, shearHom, aeval_X, shearVars, Fin.isValue, Fin.reduceEq, if_true, if_false]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(le_sup_left : plane ≤ plane ⊔ line) (Ideal.subset_span (by simp)),
      (le_sup_right : line ≤ plane ⊔ line) (Ideal.subset_span (by simp)),
      (le_sup_right : line ≤ plane ⊔ line) (Ideal.subset_span (by simp))⟩
  · apply sup_le
    · apply Ideal.span_le.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.subset_span (by simp), by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (Ideal.span {x, y, t}).mul_mem_left (z*w) (Ideal.subset_span (by simp : y ∈ ({x,y,t} : Set R)))⟩
    · apply Ideal.span_le.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private abbrev exp (j : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single j 1

private theorem le_exp_sum (m : Fin 4 →₀ ℕ) :
    (exp 1 + exp 2 + exp 3 ≤ m) ↔ m 1 ≠ 0 ∧ m 2 ≠ 0 ∧ m 3 ≠ 0 := by
  constructor
  · intro h
    have h1 := h (1 : Fin 4)
    have h2 := h (2 : Fin 4)
    have h3 := h (3 : Fin 4)
    simpa [Finsupp.single_apply, Nat.one_le_iff_ne_zero] using And.intro h1 (And.intro h2 h3)
  · rintro ⟨h1,h2,h3⟩ j
    fin_cases j <;> simp [Finsupp.single_apply, Nat.one_le_iff_ne_zero, *]

private theorem plane_support {p : R} :
    p ∈ plane ↔ ∀ m ∈ p.support, m 0 ≠ 0 ∨ (m 1 ≠ 0 ∧ m 2 ≠ 0 ∧ m 3 ≠ 0) := by
  have he : ({x,g} : Set R) = (fun m => monomial m (1 : K)) '' {exp 0, exp 1 + exp 2 + exp 3} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
    have hg : g = monomial (exp 1 + exp 2 + exp 3) (1 : K) := by
      change monomial (exp 1) 1 * monomial (exp 2) 1 * monomial (exp 3) 1 = _
      simp [monomial_mul]
    rw [hg]
    rfl
  rw [plane, he, mem_ideal_span_monomial_image]
  simp [le_exp_sum, Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]

private theorem plane_split : plane = (vars {0,1} ⊓ vars {0,2}) ⊓ vars {0,3} := by
  apply Submodule.ext
  intro p
  simp only [Submodule.mem_inf, plane_support, vars_mem, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  constructor
  · intro h
    exact ⟨⟨fun m hm => (h m hm).imp_right And.left,
      fun m hm => (h m hm).imp_right (fun hh => hh.2.1)⟩,
      fun m hm => (h m hm).imp_right (fun hh => hh.2.2)⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩ m hm
    rcases h1 m hm with h | h
    · exact Or.inl h
    · by_cases h0 : m 0 = 0
      · exact Or.inr ⟨h, (h2 m hm).resolve_left (not_not_intro h0),
          (h3 m hm).resolve_left (not_not_intro h0)⟩
      · exact Or.inl h0

private theorem plane_cross :
    (vars {0,1} ⊓ vars {0,2}) ⊔ vars {0,3} = vars {0,1,3} ⊓ vars {0,2,3} := by
  classical
  let a : Set (Fin 4 →₀ ℕ) := {m | m 0 ≠ 0 ∨ m 1 ≠ 0}
  let b : Set (Fin 4 →₀ ℕ) := {m | m 0 ≠ 0 ∨ m 2 ≠ 0}
  let c : Set (Fin 4 →₀ ℕ) := {m | m 0 ≠ 0 ∨ m 3 ≠ 0}
  have h1 : (vars {0,1}).restrictScalars K = restrictSupport K a := by
    apply Submodule.ext
    intro p
    change p ∈ vars {0,1} ↔ ↑p.support ⊆ a
    simp [vars_mem, Set.subset_def, a]
  have h2 : (vars {0,2}).restrictScalars K = restrictSupport K b := by
    apply Submodule.ext
    intro p
    change p ∈ vars {0,2} ↔ ↑p.support ⊆ b
    simp [vars_mem, Set.subset_def, b]
  have h3 : (vars {0,3}).restrictScalars K = restrictSupport K c := by
    apply Submodule.ext
    intro p
    change p ∈ vars {0,3} ↔ ↑p.support ⊆ c
    simp [vars_mem, Set.subset_def, c]
  have h13 : vars {0,1,3} = vars {0,1} ⊔ vars {0,3} := by
    rw [← vars_union]
    congr 1
    ext j
    simp
    tauto
  have h23 : vars {0,2,3} = vars {0,2} ⊔ vars {0,3} := by
    rw [← vars_union]
    congr 1
    ext j
    simp
    tauto
  apply Submodule.restrictScalars_injective K R R
  rw [h13, h23]
  change (((vars {0,1} : Submodule R R) ⊓ vars {0,2}) ⊔ vars {0,3}).restrictScalars K =
    ((vars {0,1} ⊔ vars {0,3}) ⊓ (vars {0,2} ⊔ vars {0,3}) : Submodule R R).restrictScalars K
  rw [Submodule.restrictScalars_sup, Submodule.restrictScalars_inf,
    Submodule.restrictScalars_inf, Submodule.restrictScalars_sup, Submodule.restrictScalars_sup,
    h1, h2, h3]
  simp only [← supp_inter, ← supp_union]
  congr 1
  ext m
  simp
  tauto

private theorem vars_hilbert_ncard (s : Set (Fin 4)) (d : ℕ) :
    hilbertFunction (vars s) d = Nat.multichoose (4 - s.ncard) d := by
  classical
  letI := Fintype.ofFinite (sᶜ : Set (Fin 4))
  rw [vars_hilbert, Nat.card_eq_fintype_card, Sym.card_sym_eq_multichoose,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin]

private theorem hf_pair {a b : Fin 4} (h : a ≠ b) (d : ℕ) :
    hilbertFunction (vars {a,b}) d = d + 1 := by
  rw [vars_hilbert_ncard, Set.ncard_pair h, Nat.multichoose_two]

private theorem hf_triple {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (d : ℕ) : hilbertFunction (vars {a,b,c}) d = 1 := by
  rw [vars_hilbert_ncard, Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_pair hbc, Nat.multichoose_one]

private theorem union_left : vars {0,1} ⊔ vars {0,2} = vars {0,1,2} := by
  rw [← vars_union]
  congr 1
  ext j
  simp
  tauto

private theorem union_right : vars {0,1,3} ⊔ vars {0,2,3} = vars Set.univ := by
  rw [← vars_union]
  congr 1
  ext j
  fin_cases j <;> simp

private theorem plane_graded : Graded plane := by
  rw [plane_split]
  exact ((vars_graded _).inf (vars_graded _)).inf (vars_graded _)

private theorem line_graded : Graded line := by
  apply graded_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨1,isHomogeneous_X _ _⟩
  · exact ⟨1,(isHomogeneous_X _ _).add (isHomogeneous_X _ _)⟩

-- Count the triangle by successive unions of coordinate lines, then add the transverse line.
private theorem curve_hilbert (d : ℕ) (hd : 1 ≤ d) :
    hilbertFunction curve d = 4 * d := by
  have h1 := hilbert_inf_add_sup (vars {0,1}) (vars {0,2})
    (vars_graded _) (vars_graded _) d
  rw [union_left, hf_triple (by decide) (by decide) (by decide),
    hf_pair (by decide), hf_pair (by decide)] at h1
  have h2 := hilbert_inf_add_sup (vars {0,1,3}) (vars {0,2,3})
    (vars_graded _) (vars_graded _) d
  have ht : hilbertFunction (vars Set.univ) d = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [vars_hilbert_ncard, Set.ncard_univ, Nat.card_fin, Nat.multichoose_zero_succ]
  rw [union_right, ht, hf_triple (by decide) (by decide) (by decide),
    hf_triple (by decide) (by decide) (by decide)] at h2
  have h3 := hilbert_inf_add_sup (vars {0,1} ⊓ vars {0,2}) (vars {0,3})
    ((vars_graded _).inf (vars_graded _)) (vars_graded _) d
  rw [← plane_split, plane_cross, hf_pair (by decide)] at h3
  have h4 := hilbert_inf_add_sup plane line plane_graded line_graded d
  have hl : hilbertFunction line d = d+1 := by
    rw [← line_map, hilbert_shear, hf_pair (by decide)]
  have hs : hilbertFunction (plane ⊔ line) d = 1 := by
    rw [← sum_map, hilbert_shear, hf_triple (by decide) (by decide) (by decide)]
  rw [hs, hl] at h4
  change hilbertFunction (plane ⊓ line) d = _
  omega

private def variableIdeal {σ : Type*} (s : Set σ) : Ideal (MvPolynomial σ K) :=
  Ideal.span (X '' s)

private theorem variableIdeal_prime {σ : Type*} (s : Set σ) : (variableIdeal s).IsPrime := by
  classical
  let e : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (fun j => if j ∈ s then 0 else X j)
  let q := Ideal.Quotient.mkₐ K (variableIdeal s)
  have hq : q.comp e = q := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply]
    change q (aeval (fun j => if j ∈ s then 0 else X j) (X j)) = q (X j)
    rw [aeval_X]
    split_ifs with hj
    · rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr ((show X j ∈ variableIdeal s from Ideal.subset_span ⟨j,hj,rfl⟩))).symm
    · rfl
  have hk : RingHom.ker e.toRingHom = variableIdeal s := by
    apply le_antisymm
    · intro p hp
      have hh := DFunLike.congr_fun hq p
      change q (e p) = q p at hh
      rw [show e p = 0 from hp, map_zero] at hh
      exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change aeval (fun j => if j ∈ s then 0 else X j) (X j) = 0
      simp [hj]
  rw [← hk]
  exact RingHom.ker_isPrime _

private theorem X_not_mem_var {σ : Type*} {s : Set σ} {j : σ} (hj : j ∉ s) :
    (X j : MvPolynomial σ K) ∉ variableIdeal s := by
  classical
  intro h
  have h' := mem_ideal_span_X_image.mp h (Finsupp.single j 1)
    (by rw [X, support_monomial]; simp)
  obtain ⟨i,hi,hne⟩ := h'
  have hij : j = i := by
    by_contra hji
    simp [Finsupp.single_apply, hji] at hne
  exact hj (hij ▸ hi)

private theorem vars_prime (s : Set (Fin 4)) : (vars s).IsPrime :=
  variableIdeal_prime s

private theorem line_prime : line.IsPrime := by
  letI : (vars {1,2}).IsPrime := vars_prime _
  rw [← line_map]
  change ((vars {1,2}).map shear.toRingHom).IsPrime
  have he : (vars {1,2}).map shear.toRingHom = (vars {1,2}).comap shear.toRingEquiv.symm.toRingHom :=
    Ideal.map_comap_of_equiv shear.toRingEquiv
  rw [he]
  infer_instance

private theorem x_not_mem_line : x ∉ line := by
  rw [← line_map]
  change x ∉ (vars {1,2}).map shear.toRingHom
  have he : (vars {1,2}).map shear.toRingHom = (vars {1,2}).comap shear.toRingEquiv.symm.toRingHom :=
    Ideal.map_comap_of_equiv shear.toRingEquiv
  rw [he]
  change shearHom x ∉ vars {1,2}
  have hx : shearHom x = x := by simp [shearHom, shearVars]
  rw [hx]
  exact X_not_mem_var (by simp : (0 : Fin 4) ∉ ({1,2} : Set (Fin 4)))

private theorem curve_projective : IsProjectiveIdeal curve := by
  refine ⟨fun f hf n => homogeneousComponent_mem_of_mem (plane_graded.inf line_graded) hf n, ?_, ?_⟩
  · rw [curve, plane_split]
    exact (((vars_prime _).isRadical.inf (vars_prime _).isRadical).inf
      (vars_prime _).isRadical).inf line_prime.isRadical
  · intro f hf
    have hcoord (s : Set (Fin 4)) (hs : curve ≤ vars s) (j : Fin 4) (hj : j ∉ s) :
        f ∈ vars s := by
      obtain ⟨n,hn⟩ := hf j
      exact ((vars_prime s).mem_or_mem (hs hn)).resolve_left
        (fun hp => X_not_mem_var hj ((vars_prime s).mem_of_pow_mem n hp))
    rw [curve, plane_split]
    refine ⟨⟨⟨hcoord _ ?_ 2 (by simp), hcoord _ ?_ 1 (by simp)⟩,
      hcoord _ ?_ 1 (by simp)⟩, ?_⟩
    · rw [curve, plane_split]
      exact inf_le_left.trans (inf_le_left.trans inf_le_left)
    · rw [curve, plane_split]
      exact inf_le_left.trans (inf_le_left.trans inf_le_right)
    · rw [curve, plane_split]
      exact inf_le_left.trans inf_le_right
    · obtain ⟨n,hn⟩ := hf 0
      exact (line_prime.mem_or_mem (show X 0 ^ n * f ∈ line from hn.2)).resolve_left
        (fun hp => x_not_mem_line (line_prime.mem_of_pow_mem n hp))

private theorem generators_range : Set.range generators = {x*y,x*t,g} := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [generators]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private theorem curve_span :
    Ideal.span (Set.range generators) = curve := by
  have hg : Ideal.span ({g} : Set R) ≤ line := by
    apply (Ideal.span_singleton_le_iff_mem line).mpr
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      line.mul_mem_left (z*w) (Ideal.subset_span (by simp : y ∈ ({y,t} : Set R)))
  have hx : Ideal.span ({x} : Set R) ⊓ line = Ideal.span ({x} : Set R) * line := by
    apply le_antisymm
    · rintro p ⟨hpx,hpl⟩
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hpx
      refine Ideal.mem_span_singleton_mul.mpr ⟨a, ?_, ha.symm⟩
      exact (line_prime.mem_or_mem (ha ▸ hpl)).resolve_left x_not_mem_line
    · exact Ideal.mul_le_inf
  rw [curve, plane, Ideal.span_insert, sup_comm, sup_inf_assoc_of_le _ hg, hx, line,
    Ideal.span_insert, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, generators_range]
  simp only [Ideal.span_insert]
  ac_rfl

open scoped Pointwise

private lemma weak_pair {B : Type*} [CommRing B] [IsDomain B] {a b : B}
    (ha : a ≠ 0) (hprime : (Ideal.span ({a} : Set B)).IsPrime)
    (hb : b ∉ Ideal.span ({a} : Set B)) :
    RingTheory.Sequence.IsWeaklyRegular B [a,b] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨mul_right_injective₀ ha, ?_⟩
  change IsSMulRegular (B ⧸ (a • ⊤ : Submodule B B)) b
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
    Ideal.map_id]
  exact fun r hr => (hprime.mem_or_mem hr).resolve_left hb

private def chartX (i j : Fin 4) : ChartRing K i := dehomogenize K i (X j)

private lemma chartX_self (i : Fin 4) : chartX i i = 1 := by simp [chartX,dehomogenize]

private lemma chartX_other {i j : Fin 4} (h : j ≠ i) : chartX i j = X ⟨j,h⟩ := by
  simp [chartX,dehomogenize,h]

private def chartPoint (i a : Fin 4) : ChartRing K i →+* K :=
  eval (fun j => if j.val = a then 0 else 1)

private lemma chartPoint_X {i a : Fin 4} (hai : a ≠ i) (j : Fin 4) :
    chartPoint i a (chartX i j) = if j = a then 0 else 1 := by
  by_cases hj : j = i
  · subst j
    simp [chartX_self, Ne.symm hai]
  · rw [chartX_other hj]
    simp [chartPoint]

private lemma chart_weak_pair {i a : Fin 4} (hai : a ≠ i) (b : ChartRing K i)
    (hb : chartPoint i a b ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular (ChartRing K i) [chartX i a,b] := by
  apply weak_pair
  · rw [chartX_other hai]
    exact X_ne_zero _
  · rw [chartX_other hai]
    have hs : variableIdeal ({⟨a,hai⟩} : Set {j : Fin 4 // j ≠ i}) =
        Ideal.span {X ⟨a,hai⟩} := by simp [variableIdeal, Set.image_singleton]
    rw [← hs]
    exact variableIdeal_prime _
  · intro h
    have hle : Ideal.span ({chartX i a} : Set (ChartRing K i)) ≤ RingHom.ker (chartPoint i a) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by simp [RingHom.mem_ker,chartPoint_X hai])
    exact hb (hle h)

private lemma map_span_three {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (a b c : B) :
    (Ideal.span ({a,b,c} : Set B)).map f = Ideal.span ({f a,f b,f c} : Set C) := by
  rw [Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma chart_span (i : Fin 4) :
    curve.map (dehomogenize K i) =
      Ideal.span ({chartX i 0 * chartX i 1,
        chartX i 0 * (chartX i 2 + chartX i 3),
        chartX i 1 * chartX i 2 * chartX i 3} : Set (ChartRing K i)) := by
  rw [← curve_span, generators_range, map_span_three, map_mul, map_mul, map_add,
    map_mul, map_mul]
  rfl

private lemma K_two_ne_zero : (1 + 1 : K) ≠ 0 := by
  intro h
  have h' : (1 + 1 : ℚ) = 0 := congrArg ULift.down h
  norm_num at h'

private theorem curve_lci : IsLocallyCutOutByRegularPair curve := by
  intro i p hp
  let B := ChartRing K i
  let A := Localization.AtPrime p.asIdeal
  let F := algebraMap B A
  let X' := chartX i 0
  let Y' := chartX i 1
  let Z' := chartX i 2
  let W' := chartX i 3
  let T' := Z' + W'
  let G' := Y' * Z' * W'
  let X := F X'
  let Y := F Y'
  let Z := F Z'
  let W := F W'
  let T := F T'
  let G := F G'
  let J := (curve.map (dehomogenize K i)).map F
  change ∃ a b : A, RingTheory.Sequence.IsRegular A [a,b] ∧ J = Ideal.ofList [a,b]
  have hJ : J = Ideal.span ({X*Y,X*T,G} : Set A) := by
    change (curve.map (dehomogenize K i)).map F = _
    rw [chart_span, map_span_three, map_mul, map_mul]
  have hxy : X*Y ∈ J := hJ ▸ Ideal.subset_span (by simp)
  have hxt : X*T ∈ J := hJ ▸ Ideal.subset_span (by simp)
  have hg : G ∈ J := hJ ▸ Ideal.subset_span (by simp)
  have hG : G = Y*Z*W := by simp [G,G',Y,Z,W]
  have hT : T = Z + W := map_add F _ _
  have getUnit (b : B) (hb : b ∉ p.asIdeal) : IsUnit (F b) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal b).mpr hb
  have finish (a : Fin 4) (b : B)
      (hEq : J = Ideal.span ({F (chartX i a), F b} : Set A))
      (hb : chartPoint i a b ≠ 0) :
      ∃ a b : A, RingTheory.Sequence.IsRegular A [a,b] ∧ J = Ideal.ofList [a,b] := by
    have hmax : J ≤ IsLocalRing.maximalIdeal A := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A]
      exact Ideal.map_mono hp
    have haJ : F (chartX i a) ∈ J := by
      rw [hEq]
      exact Ideal.subset_span (by simp)
    have hbJ : F b ∈ J := by
      rw [hEq]
      exact Ideal.subset_span (by simp)
    have haP : chartX i a ∈ p.asIdeal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.asIdeal _).mp (hmax haJ)
    have hbP : b ∈ p.asIdeal :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.asIdeal _).mp (hmax hbJ)
    have hai : a ≠ i := by
      rintro rfl
      rw [chartX_self] at haP
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ haP isUnit_one)
    refine ⟨F (chartX i a), F b, ?_, ?_⟩
    · have hr := (chart_weak_pair hai b hb).isRegular_of_isLocalization_of_mem A p.asIdeal
          (by simp [haP,hbP])
      exact hr
    · simpa only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.span_insert] using hEq
  have hnot (a : Fin 4) (ha : chartX i a ∈ p.asIdeal) : a ≠ i := by
    rintro rfl
    rw [chartX_self] at ha
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha isUnit_one)
  -- Use the plane generators off the line, the line generators off the plane,
  -- and the product of the two transverse linear equations at their intersection.
  by_cases hx : X' ∈ p.asIdeal
  · have hxi : (0 : Fin 4) ≠ i := hnot 0 hx
    have planeCase (hxJ : X ∈ J) :
        ∃ a b : A, RingTheory.Sequence.IsRegular A [a,b] ∧ J = Ideal.ofList [a,b] := by
      apply finish 0 G'
      · change J = Ideal.span ({X,G} : Set A)
        apply le_antisymm
        · rw [hJ]
          apply Ideal.span_le.mpr
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
          refine ⟨?_, ?_, Ideal.subset_span (by simp)⟩
          · simpa [mul_comm] using
              (Ideal.span ({X,G} : Set A)).mul_mem_left Y (Ideal.subset_span (by simp))
          · simpa [mul_comm] using
              (Ideal.span ({X,G} : Set A)).mul_mem_left T (Ideal.subset_span (by simp))
        · exact Ideal.span_le.mpr (by
                simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
                exact ⟨hxJ,hg⟩)
      · simp [G',Y',Z',W',chartPoint_X hxi]
    by_cases hy : Y' ∈ p.asIdeal
    · by_cases ht : T' ∈ p.asIdeal
      · have hyi : (1 : Fin 4) ≠ i := hnot 1 hy
        have hZW : IsUnit (Z * W) := by
          have hz : Z' ∉ p.asIdeal := by
            intro hz
            have hw := p.asIdeal.sub_mem ht hz
            have hw' : W' ∈ p.asIdeal := by simpa [T', add_comm] using hw
            fin_cases i
            · exact hxi rfl
            · exact hyi rfl
            · exact hnot 2 hz rfl
            · exact hnot 3 hw' rfl
          have hw : W' ∉ p.asIdeal := by
            intro hw
            have hsub := p.asIdeal.sub_mem ht hw
            have hz' : Z' ∈ p.asIdeal := by simpa [T'] using hsub
            exact hz hz'
          exact (getUnit Z' hz).mul (getUnit W' hw)
        have hyJ : Y ∈ J := (J.unit_mul_mem_iff_mem hZW).mp
          (by simpa [hG, mul_assoc, mul_comm, mul_left_comm] using hg)
        apply finish 1 (X' * T')
        · rw [map_mul]
          change J = Ideal.span ({Y,X*T} : Set A)
          apply le_antisymm
          · rw [hJ]
            apply Ideal.span_le.mpr
            simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
            have hY : Y ∈ Ideal.span ({Y,X*T} : Set A) := Ideal.subset_span (by simp)
            refine ⟨(Ideal.span _).mul_mem_left X hY, Ideal.subset_span (by simp), ?_⟩
            rw [hG]
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              (Ideal.span ({Y,X*T} : Set A)).mul_mem_left (Z*W) hY
          · exact Ideal.span_le.mpr (by
                simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
                exact ⟨hyJ,hxt⟩)
        · simp [X',T',Z',W',chartPoint_X hyi, K_two_ne_zero]
      · apply planeCase
        exact (J.unit_mul_mem_iff_mem (getUnit T' ht)).mp (by simpa [mul_comm] using hxt)
    · apply planeCase
      exact (J.unit_mul_mem_iff_mem (getUnit Y' hy)).mp (by simpa [mul_comm] using hxy)
  · have hyJ : Y ∈ J := (J.unit_mul_mem_iff_mem (getUnit X' hx)).mp hxy
    have htJ : T ∈ J := (J.unit_mul_mem_iff_mem (getUnit X' hx)).mp hxt
    have hyP : Y' ∈ p.asIdeal := by
      apply p.isPrime.mem_or_mem (hp ?_) |>.resolve_left hx
      rw [chart_span]
      exact Ideal.subset_span (by simp [X',Y'])
    have hyi : (1 : Fin 4) ≠ i := hnot 1 hyP
    apply finish 1 T'
    · change J = Ideal.span ({Y,T} : Set A)
      apply le_antisymm
      · rw [hJ]
        apply Ideal.span_le.mpr
        simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
        have hY : Y ∈ Ideal.span ({Y,T} : Set A) := Ideal.subset_span (by simp)
        have hT' : T ∈ Ideal.span ({Y,T} : Set A) := Ideal.subset_span (by simp)
        refine ⟨(Ideal.span _).mul_mem_left X hY, (Ideal.span _).mul_mem_left X hT', ?_⟩
        rw [hG]
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (Ideal.span ({Y,T} : Set A)).mul_mem_left (Z*W) hY
      · exact Ideal.span_le.mpr (by
                simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
                exact ⟨hyJ,htJ⟩)
    · simp [T',Z',W',chartPoint_X hyi, K_two_ne_zero]

-- The first three monomial coefficients detect the three generators modulo the variables.
private def marked : Fin 4 → Fin 4 →₀ ℕ :=
  ![exp 0 + exp 1, exp 0 + exp 2, exp 1 + exp 2 + exp 3, exp 0 + exp 3]

private def forms : R →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun i => lcoeff K (marked (Fin.castSucc i))

private lemma generators_monomials :
    generators 0 = monomial (marked 0) 1 ∧
    generators 1 = monomial (marked 1) 1 + monomial (marked 3) 1 ∧
    generators 2 = monomial (marked 2) 1 := by
  change (monomial (exp 0) 1 * monomial (exp 1) 1 = _) ∧
    (monomial (exp 0) 1 * (monomial (exp 2) 1 + monomial (exp 3) 1) = _) ∧
    (monomial (exp 1) 1 * monomial (exp 2) 1 * monomial (exp 3) 1 = _)
  simp [marked, mul_add, monomial_mul]

private lemma marked_le : ∀ i j : Fin 4, marked i ≤ marked j ↔ i = j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [marked, Finsupp.le_def, Fin.forall_fin_succ, Finsupp.single_apply]

private lemma forms_monomial (q : R) (j : Fin 4) (i : Fin 3) :
    forms (q * monomial (marked j) 1) i =
      if j = i.castSucc then constantCoeff q else 0 := by
  change coeff (marked i.castSucc) _ = _
  by_cases h : j = i.castSucc
  · subst j
    simp [coeff_mul_monomial', constantCoeff_eq]
  · simp [coeff_mul_monomial', marked_le, h]

private lemma forms_gen_mul (q : R) (j : Fin 3) :
    forms (q * generators j) = constantCoeff q • Pi.single j 1 := by
  ext i
  obtain ⟨h0,h1,h2⟩ := generators_monomials
  fin_cases j
  · change forms (q * generators 0) i = (constantCoeff q • Pi.single 0 1) i
    rw [h0, forms_monomial]
    fin_cases i <;> simp [Pi.single, Function.update, Fin.castSucc]
  · change forms (q * generators 1) i = (constantCoeff q • Pi.single 1 1) i
    rw [h1, mul_add, map_add, Pi.add_apply, forms_monomial, forms_monomial]
    fin_cases i <;> simp [Pi.single, Function.update, Fin.castSucc]
  · change forms (q * generators 2) i = (constantCoeff q • Pi.single 2 1) i
    rw [h2, forms_monomial]
    fin_cases i <;> simp [Pi.single, Function.update, Fin.castSucc]

private lemma forms_mul (q p : R) (hp : p ∈ curve) :
    forms (q*p) = constantCoeff q • forms p := by
  rw [← curve_span] at hp
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hp
  simp only [smul_eq_mul, Finset.mul_sum, map_sum, ← mul_assoc, forms_gen_mul, map_mul,
    mul_smul, Finset.smul_sum]

private theorem generators_degrees_aux (i : Fin 3) :
    (generators i).IsHomogeneous ((![2, 2, 3] : Fin 3 → ℕ) i) := by
  have h (j : Fin 4) : (X j : R).IsHomogeneous 1 := isHomogeneous_X _ _
  fin_cases i
  · exact (h 0).mul (h 1)
  · exact (h 0).mul ((h 2).add (h 3))
  · exact ((h 1).mul (h 2)).mul (h 3)

private theorem generators_degrees (i : Fin 3) :
    (generators i).totalDegree = (![2, 2, 3] : Fin 3 → ℕ) i := by
  apply (generators_degrees_aux i).totalDegree
  intro h
  have hm : forms (generators i) i = 1 := by simpa using congrFun (forms_gen_mul 1 i) i
  rw [h, map_zero] at hm
  exact zero_ne_one hm

private theorem generators_minimal : IsMinimalHomogeneousGeneratingFamily curve generators := by
  refine ⟨curve_span, fun i => generators_degrees i ▸ generators_degrees_aux i, ?_⟩
  intro m f hf
  classical
  let U := Submodule.span K (Set.range (forms ∘ f))
  have hspan (i : Fin 3) : Pi.single i (1 : K) ∈ U := by
    have hp : generators i ∈ Ideal.span (Set.range f) := by
      rw [hf, ← curve_span]
      exact Ideal.subset_span (Set.mem_range_self i)
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hp
    have hforms : forms (generators i) = Pi.single i 1 := by simpa using forms_gen_mul 1 i
    rw [← hforms, ← ha, map_sum]
    apply Submodule.sum_mem
    intro j hj
    change forms (a j * f j) ∈ U
    rw [forms_mul _ _ (hf ▸ Ideal.subset_span (Set.mem_range_self j))]
    exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have htop : U = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin 3)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa [Pi.basisFun_apply] using hspan i
  have hm := finrank_range_le_card (R := K) (forms ∘ f)
  change Module.finrank K U ≤ Fintype.card (Fin m) at hm
  rw [htop, finrank_top, Module.finrank_pi_fintype] at hm
  simpa using hm

end
end Mo112301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112301.main) := by
  open Mo112301 in
  intro h
  have hc : IsLocalCompleteIntersectionCurveOfDegree curve 4 :=
    ⟨curve_projective, curve_lci, by decide, 1, fun n hn => by
      rw [curve_hilbert n hn, curve_hilbert (n+1) (by omega)]
      omega⟩
  have hm : Monotone (fun i : Fin 3 => (generators i).totalDegree) := by
    simp only [generators_degrees]
    decide
  have hb := h K curve 4 1 hc generators generators_minimal hm
  rw [generators_degrees, generators_degrees] at hb
  norm_num at hb
