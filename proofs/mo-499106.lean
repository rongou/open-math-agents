import OMAStatements.S_mo_499106
import Mathlib

-- Problem: mo-499106
-- Upstream: https://mathoverflow.net/questions/499106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499106
open OMA.S_mo_499106 MvPolynomial
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {n : ℕ}

private abbrev R (k : Type u) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
private abbrev H (k : Type u) [Field k] (n j : ℕ) := homogeneousSubmodule (Fin n) k j
private abbrev Q (I : Ideal (R k n)) (j : ℕ) := H k n j ⧸ idealDegreePart I j

private theorem regular_exists [Infinite k] (I : Ideal (R k n)) (hs : IsSaturated I) :
    ∃ L : R k n, L.IsHomogeneous 1 ∧ ∀ f : R k n, L * f ∈ I → f ∈ I := by
  classical
  let P := associatedPrimes (R k n) (R k n ⧸ I)
  let : Fintype P := (associatedPrimes.finite (R k n) (R k n ⧸ I)).fintype
  let V (p : P) : Submodule k (H k n 1) :=
    (p.val.restrictScalars k).comap (H k n 1).subtype
  have hV (p : P) : V p ≠ ⊤ := by
    intro h
    obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp p.property
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : f ∈ I := hs f fun i => by
      have hi : (⟨X i, isHomogeneous_X k i⟩ : H k n 1) ∈ V p := by rw [h]; trivial
      have hh : X i ∈ p.val := hi
      rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hh
      refine ⟨1, ?_⟩
      change Ideal.Quotient.mk I (X i * f) = 0 at hh
      simpa only [pow_one, Ideal.Quotient.eq_zero_iff_mem] using hh
    apply hp.ne_top
    rw [hx, Ideal.Quotient.eq_zero_iff_mem.mpr hf, Submodule.colon_singleton_zero]
  have hu := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
    (Finset.univ : Finset P) V hV (by rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _)
  obtain ⟨L, -, hL⟩ := Set.exists_of_ssubset hu
  refine ⟨L.val, L.property, ?_⟩
  intro f hf
  by_contra hn
  have hzero : L.val • (Ideal.Quotient.mk I f) = 0 := by
    change Ideal.Quotient.mk I (L.val * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hz : L.val ∈ ⋃ p ∈ associatedPrimes (R k n) (R k n ⧸ I), (p : Set (R k n)) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨_, fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h), hzero⟩
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hpp, hLp⟩ := Set.mem_iUnion.mp hp
  apply hL
  exact Set.mem_iUnion.mpr ⟨⟨p, hpp⟩, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hLp⟩⟩

private noncomputable def multH (L : R k n) (hL : L.IsHomogeneous 1) (j : ℕ) :
    H k n j →ₗ[k] H k n (j + 1) where
  toFun f := ⟨L * f.val, by simpa [Nat.add_comm] using hL.mul f.property⟩
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [Algebra.mul_smul_comm]

private noncomputable def multQ (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) : Q I j →ₗ[k] Q I (j + 1) :=
  (idealDegreePart I j).mapQ (idealDegreePart I (j + 1)) (multH L hL j) (by
    intro f hf
    change multH L hL j f ∈ idealDegreePart I (j+1)
    exact I.mul_mem_left L hf)

private theorem multQ_inj (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (hreg : ∀ f, L * f ∈ I → f ∈ I) (j : ℕ) :
    Function.Injective (multQ I L hL j) := by
  rw [← LinearMap.ker_eq_bot, multQ, Submodule.ker_mapQ]
  have he : (idealDegreePart I (j+1)).comap (multH L hL j) = idealDegreePart I j := by
    ext f
    exact ⟨hreg f.val, I.mul_mem_left L⟩
  rw [he, Submodule.mkQ_map_self]

private theorem multQ_surj_iff (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) :
    Function.Surjective (multQ I L hL j) ↔
      ∀ f ∈ H k n (j+1), ∃ g ∈ H k n j, f - L * g ∈ I := by
  constructor
  · intro hs f hf
    obtain ⟨y, hy⟩ := hs ((idealDegreePart I (j+1)).mkQ ⟨f,hf⟩)
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
    refine ⟨g.val, g.property, ?_⟩
    change (idealDegreePart I (j+1)).mkQ (multH L hL j g) =
      (idealDegreePart I (j+1)).mkQ ⟨f,hf⟩ at hy
    have := (Submodule.Quotient.eq (idealDegreePart I (j+1))).mp hy.symm
    exact this
  · intro hs y
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨g,hg,hfg⟩ := hs f.val f.property
    refine ⟨(idealDegreePart I j).mkQ ⟨g,hg⟩, ?_⟩
    change (idealDegreePart I (j+1)).mkQ (multH L hL j ⟨g,hg⟩) =
      (idealDegreePart I (j+1)).mkQ f
    symm
    exact (Submodule.Quotient.eq (idealDegreePart I (j+1))).mpr hfg

private theorem surj_next (I : Ideal (R k n)) (L : R k n)
    (hL : L.IsHomogeneous 1) (j : ℕ) (hs : Function.Surjective (multQ I L hL j)) :
    Function.Surjective (multQ I L hL (j+1)) := by
  rw [multQ_surj_iff] at hs ⊢
  let W : Submodule k (R k n) := I.restrictScalars k ⊔
    (H k n (j+1)).map (LinearMap.mul k (R k n) L)
  have hW (f : R k n) : f ∈ W ↔ ∃ g ∈ H k n (j+1), f - L * g ∈ I := by
    constructor
    · intro hf
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hf
      obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hb
      exact ⟨g,hg,by simpa [← hab, LinearMap.mul_apply'] using ha⟩
    · rintro ⟨g,hg,hfg⟩
      exact Submodule.mem_sup.mpr ⟨_,hfg,_,Submodule.mem_map.mpr ⟨g,hg,rfl⟩,sub_add_cancel _ _⟩
  have hh : H k n (j+1+1) ≤ W := by
    change homogeneousSubmodule (Fin n) k (j+1+1) ≤ W
    rw [← homogeneousSubmodule_one_pow, pow_succ, homogeneousSubmodule_one_pow, Submodule.mul_le]
    intro f hf x hx
    obtain ⟨g,hg,hfg⟩ := hs f hf
    apply (hW _).mpr
    refine ⟨g*x, homogeneousSubmodule_mul j 1 (Submodule.mul_mem_mul hg hx), ?_⟩
    convert I.mul_mem_left x hfg using 1
    ring
  intro f hf
  exact (hW f).mp (hh hf)

private theorem first_part [Infinite k] (I : Ideal (R k n)) (c : ℕ)
    (hc : 1 ≤ c) (hs : IsSaturated I) (he : HasConstantHilbertPoly I c) :
    (∀ j : ℕ, hilbertFunction I j ≤ hilbertFunction I (j+1)) ∧
    (∀ j : ℕ, hilbertFunction I j = hilbertFunction I (j+1) →
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j) ∧
    (∀ j ≥ c-1, hilbertFunction I j = c) := by
  classical
  let (j : ℕ) : Module.Finite k (H k n j) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  obtain ⟨L,hL,hreg⟩ := regular_exists I hs
  have hinj := multQ_inj I L hL hreg
  have hm (j : ℕ) : hilbertFunction I j ≤ hilbertFunction I (j+1) :=
    LinearMap.finrank_le_finrank_of_injective (hinj j)
  have hp (j : ℕ) (hj : hilbertFunction I j = hilbertFunction I (j+1)) :
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j := by
    have hsur : Function.Surjective (multQ I L hL j) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hj).mp (hinj j)
    have hall (m : ℕ) (hm : j ≤ m) : Function.Surjective (multQ I L hL m) := by
      induction m, hm using Nat.le_induction with
      | base => exact hsur
      | succ m h ih => exact surj_next I L hL m ih
    intro m hm'
    induction m, hm' using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      exact (le_antisymm (LinearMap.finrank_le_finrank_of_surjective (hall m h)) (hm m)).trans ih
  refine ⟨hm,hp,?_⟩
  obtain ⟨N,hN⟩ := he
  have hmono : Monotone (hilbertFunction I) := monotone_nat_of_le_succ hm
  have hle (j : ℕ) : hilbertFunction I j ≤ c := by
    calc
      hilbertFunction I j ≤ hilbertFunction I (max j N) := hmono (le_max_left _ _)
      _ = c := hN _ (le_max_right _ _)
  have hzero : hilbertFunction I 0 ≠ 0 := by
    intro hz
    have htop : I = ⊤ := by
      have hq : Subsingleton (Q I 0) := Module.finrank_zero_iff.mp hz
      have h1 : (1 : R k n) ∈ I := by
        have h := Subsingleton.elim ((idealDegreePart I 0).mkQ ⟨1,isHomogeneous_one _ _⟩) 0
        exact (Submodule.Quotient.mk_eq_zero (idealDegreePart I 0)).mp h
      exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
    have : hilbertFunction I N = 0 := by
      have hpart : idealDegreePart I N = ⊤ := by
        subst I
        ext f
        simp [idealDegreePart]
      have : Subsingleton (Q I N) := Submodule.Quotient.subsingleton_iff.mpr hpart
      exact Module.finrank_zero_of_subsingleton
    rw [hN _ le_rfl] at this
    omega
  have hbound (j : ℕ) : hilbertFunction I j = c ∨ j+1 ≤ hilbertFunction I j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : hilbertFunction I (j+1) = c
      · exact Or.inl h
      · right
        have hlt : hilbertFunction I j < hilbertFunction I (j+1) := by
          refine lt_of_le_of_ne (hm j) ?_
          intro hh
          have hh' := hp j hh (max j N) (le_max_left _ _)
          rw [hN _ (le_max_right _ _)] at hh'
          omega
        rcases ih with ih | ih <;> have := hle (j+1) <;> omega
  intro j hj
  rcases hbound j with hh | hh
  · exact hh
  · have := hle j
    omega


private noncomputable def monIdeal (B : Set (Fin n →₀ ℕ)) : Ideal (R k n) :=
  Ideal.span ((fun e => monomial e (1 : k)) '' B)

private theorem mon_mem (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) (f : R k n) :
    f ∈ monIdeal B ↔ ∀ e ∈ f.support, e ∈ B := by
  rw [monIdeal, mem_ideal_span_monomial_image]
  exact ⟨fun h e he => by obtain ⟨a,ha,hle⟩ := h e he; exact hB hle ha,
    fun h e he => ⟨e,h e he,le_rfl⟩⟩

private theorem mon_hom (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) :
    IsHomogeneousIdeal (monIdeal (k := k) B) := by
  intro f hf j
  rw [mon_mem B hB] at hf ⊢
  intro e he
  apply hf e
  exact (Finset.mem_filter.mp (by simpa only [support_homogeneousComponent] using he)).1

private theorem mon_hf (B : Set (Fin n →₀ ℕ)) (hB : IsUpperSet B) (j : ℕ) :
    hilbertFunction (monIdeal (k := k) B) j =
      Nat.card {e : Fin n →₀ ℕ // e.degree = j ∧ e ∉ B} := by
  classical
  let G := {e : Fin n →₀ ℕ // e.degree = j ∧ e ∉ B}
  have hG : {e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B}.Finite :=
    (Finsupp.finite_of_degree_eq j).subset (fun _ he => he.1)
  let : Fintype G := hG.fintype
  let F : H k n j →ₗ[k] (G → k) :=
    { toFun := fun f e => f.val.coeff e.val
      map_add' := by intro f g; funext e; exact coeff_add _ _ _
      map_smul' := by intro r f; funext e; exact coeff_smul _ _ _ }
  have hker : LinearMap.ker F = idealDegreePart (monIdeal (k := k) B) j := by
    ext f
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ e : G, f.val.coeff e.val = 0) ↔ f.val ∈ monIdeal B
    rw [mon_mem B hB]
    constructor
    · intro h e he
      by_contra hn
      have hd : e.degree = j := (f.property.degree_eq_sum_deg_support he).symm
      exact (mem_support_iff.mp he) (h ⟨e,hd,hn⟩)
    · intro h e
      by_contra hn
      exact e.property.2 (h _ (mem_support_iff.mpr hn))
  have hsur : Function.Surjective F := by
    intro v
    let p : R k n := ∑ e : G, monomial e.val (v e)
    have hp : p.IsHomogeneous j :=
      IsHomogeneous.sum _ _ _ (fun e _ => isHomogeneous_monomial _ e.property.1)
    refine ⟨⟨p,hp⟩,?_⟩
    funext e
    change coeff e.val p = v e
    simp only [p, coeff_sum, coeff_monomial]
    have heq (x : G) : x.val = e.val ↔ x = e := Subtype.ext_iff.symm
    simp_rw [heq]
    rw [Fintype.sum_eq_single e]
    · simp
    · intro x hx
      exact if_neg hx
  unfold hilbertFunction
  rw [← hker]
  rw [LinearEquiv.finrank_eq (F.quotKerEquivOfSurjective hsur)]
  change Module.finrank k (G → k) = Nat.card G
  simp [Nat.card_eq_fintype_card]

private theorem degree_two (a b : Fin n) (hab : a ≠ b) (e : Fin n →₀ ℕ)
    (he : ∀ i, i ≠ a → i ≠ b → e i = 0) :
    e.degree = e a + e b := by
  classical
  rw [Finsupp.degree_eq_sum]
  have hsub : ({a,b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hi => by
    have hh : i ≠ a ∧ i ≠ b := by simpa using hi
    exact he i hh.1 hh.2)]
  exact Finset.sum_pair hab

private theorem two_card (a b : Fin n) (hab : a ≠ b) (P : ℕ → ℕ → Prop) (j : ℕ) :
    Nat.card {e : Fin n →₀ ℕ // e.degree = j ∧
        (∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)} =
      Nat.card {x : ℕ // x ≤ j ∧ P x (j-x)} := by
  classical
  let equiv : {e : Fin n →₀ ℕ // e.degree = j ∧
        (∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)} ≃
        {x : ℕ // x ≤ j ∧ P x (j-x)} :=
    { toFun := fun e => ⟨e.val a, by
        have hd := degree_two a b hab e.val e.property.2.1
        rw [e.property.1] at hd
        have hb : j - e.val a = e.val b := by omega
        exact ⟨by omega, by rw [hb]; exact e.property.2.2⟩⟩
      invFun := fun x => ⟨Finsupp.single a x.val + Finsupp.single b (j-x.val), by
        have hx := x.property.1
        refine ⟨by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega, ?_, ?_⟩
        · intro i hi hib
          simp [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hib]
        · simpa [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne hab.symm] using x.property.2⟩
      left_inv := by
        intro e
        apply Subtype.ext
        ext i
        have hd := degree_two a b hab e.val e.property.2.1
        rw [e.property.1] at hd
        have hb : j - e.val a = e.val b := by omega
        change (Finsupp.single a (e.val a) + Finsupp.single b (j-e.val a)) i = e.val i
        by_cases ha : i = a
        · subst i
          simp [Finsupp.single_eq_of_ne hab]
        by_cases hh : i = b
        · subst i
          simp [Finsupp.single_eq_of_ne hab.symm, hb]
        simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hh, e.property.2.1 _ ha hh]
      right_inv := by
        intro x
        apply Subtype.ext
        change (Finsupp.single a x.val + Finsupp.single b (j-x.val)) a = x.val
        simp [Finsupp.single_eq_of_ne hab] }
  exact Nat.card_congr equiv


private theorem card_range (P : ℕ → Prop) (m : ℕ) (h : ∀ x, P x ↔ x < m) :
    Nat.card {x : ℕ // P x} = m := by
  let e : {x : ℕ // P x} ≃ Fin m :=
    { toFun := fun x => ⟨x.val,(h _).mp x.property⟩
      invFun := fun x => ⟨x.val,(h _).mpr x.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private theorem two_mon_hf (a b : Fin n) (hab : a ≠ b) (P : ℕ → ℕ → Prop)
    (hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y') (j : ℕ) :
    let B : Set (Fin n →₀ ℕ) :=
      { e | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)) }
    hilbertFunction (monIdeal (k := k) B) j =
      Nat.card {x : ℕ // x ≤ j ∧ P x (j-x)} := by
  classical
  intro B
  have hB : IsUpperSet B := by
    intro e f hef he hf
    apply he
    refine ⟨fun i hia hib => ?_, hP (f a) (f b) (e a) (e b) (hef a) (hef b) hf.2⟩
    have hh := hef i
    rw [hf.1 i hia hib] at hh
    omega
  rw [mon_hf B hB]
  have hset : {e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B} =
      {e : Fin n →₀ ℕ | e.degree = j ∧ (∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)} := by
    ext e
    simp [B]
  change Nat.card ↑{e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B} = _
  rw [hset]
  exact two_card a b hab P j

private theorem two_upper (a b : Fin n) (P : ℕ → ℕ → Prop)
    (hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y') :
    IsUpperSet { e : Fin n →₀ ℕ | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)) } := by
  intro e f hef he hf
  apply he
  refine ⟨fun i hia hib => ?_, hP (f a) (f b) (e a) (e b) (hef a) (hef b) hf.2⟩
  have hh := hef i
  rw [hf.1 i hia hib] at hh
  omega

private theorem second_part (n c : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ IsSaturated I ∧ HasConstantHilbertPoly I c ∧
      (∀ j < c-1, hilbertFunction I j = j+1) ∧
      (∀ j ≥ c-1, hilbertFunction I j = c) := by
  classical
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    contradiction
  let P (x y : ℕ) : Prop := x < c
  have hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y' := by
    intro x y x' y' hx hy h
    exact lt_of_le_of_lt hx h
  let B : Set (Fin n →₀ ℕ) :=
    { e | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b)) }
  have hB : IsUpperSet B := two_upper a b P hP
  let I : Ideal (R k n) := monIdeal B
  have hsat : IsSaturated I := by
    intro f hf
    obtain ⟨N,hN⟩ := hf b
    change X b ^ N * f ∈ monIdeal B at hN
    rw [X_pow_eq_monomial, mon_mem B hB] at hN
    change f ∈ monIdeal B
    rw [mon_mem B hB]
    intro e he hgood
    let s := Finsupp.single b N
    have hsupp : s + e ∈ (monomial s (1:k) * f).support := by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp he
    have hbad : s + e ∈ B := hN _ hsupp
    apply hbad
    have hgood' : (∀ i, i ≠ a → i ≠ b → e i = 0) ∧ e a < c := hgood
    refine ⟨fun i hia hib => ?_, ?_⟩
    · simp [s, Finsupp.single_eq_of_ne hib, hgood'.1 i hia hib]
    · change (s+e) a < c
      simpa [s,Finsupp.single_eq_of_ne hab] using hgood'.2
  have hfun (j : ℕ) : hilbertFunction I j = min (j+1) c := by
    change hilbertFunction (monIdeal B) j = _
    rw [two_mon_hf a b hab P hP]
    apply card_range
    intro x
    change (x ≤ j ∧ x < c) ↔ x < min (j+1) c
    omega
  have hlarge : ∀ j ≥ c-1, hilbertFunction I j = c := by
    intro j hj
    rw [hfun]
    omega
  refine ⟨I,mon_hom B hB,hsat,⟨c-1,hlarge⟩,?_,hlarge⟩
  intro j hj
  rw [hfun]
  omega

private theorem third_part (n d : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ IsGeneratedInDegLe I d ∧ HasConstantHilbertPoly I 0 ∧
      hilbertFunction I (n*(d-1)) = 1 ∧ (∀ j > n*(d-1), hilbertFunction I j = 0) := by
  classical
  let B : Set (Fin n →₀ ℕ) := {e | ∃ i, d ≤ e i}
  have hB : IsUpperSet B := by
    rintro e f hef ⟨i,hi⟩
    exact ⟨i,hi.trans (hef i)⟩
  let I : Ideal (R k n) := monIdeal B
  have hgen : IsGeneratedInDegLe I d := by
    refine ⟨Set.range (fun i : Fin n => X i ^ d),?_,?_⟩
    · ext f
      change f ∈ Ideal.span (Set.range (fun i : Fin n => X i ^ d)) ↔ f ∈ monIdeal B
      simp_rw [X_pow_eq_monomial]
      rw [Set.range_comp' (fun e : Fin n →₀ ℕ => monomial e (1:k))
        (fun i : Fin n => Finsupp.single i d), mem_ideal_span_monomial_image, mon_mem B hB]
      simp [B,Finsupp.single_le_iff]
    · rintro f ⟨i,rfl⟩
      exact ⟨d,le_rfl,isHomogeneous_X_pow i d⟩
  have hfun (j : ℕ) : hilbertFunction I j =
      Nat.card {e : Fin n →₀ ℕ // e.degree = j ∧ ∀ i, e i ≤ d-1} := by
    change hilbertFunction (monIdeal B) j = _
    rw [mon_hf B hB]
    have he : {e : Fin n →₀ ℕ | e.degree = j ∧ e ∉ B} =
        {e : Fin n →₀ ℕ | e.degree = j ∧ ∀ i, e i ≤ d-1} := by
      ext e
      simp only [Set.mem_ofPred_eq, B, not_exists, not_le]
      constructor
      · rintro ⟨hh,h⟩
        exact ⟨hh,fun i => by have := h i; omega⟩
      · rintro ⟨hh,h⟩
        exact ⟨hh,fun i => by have := h i; omega⟩
    exact Nat.card_congr (Equiv.setCongr he)
  have hdeg (e : Fin n →₀ ℕ) (h : ∀ i, e i ≤ d-1) :
      e.degree ≤ n*(d-1) := by
    rw [Finsupp.degree_eq_sum]
    calc
      ∑ i, e i ≤ ∑ _i : Fin n, (d-1) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp
  have hlarge (j : ℕ) (hj : j > n*(d-1)) : hilbertFunction I j = 0 := by
    rw [hfun]
    have : IsEmpty {e : Fin n →₀ ℕ // e.degree = j ∧ ∀ i, e i ≤ d-1} :=
      ⟨fun e => by have hh := hdeg e.val e.property.2; rw [e.property.1] at hh; omega⟩
    exact Nat.card_of_isEmpty
  refine ⟨I,mon_hom B hB,hgen,⟨n*(d-1)+1,fun j hj => hlarge j (by omega)⟩,?_,hlarge⟩
  rw [hfun]
  let e₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d-1)
  have he₀ (i : Fin n) : e₀ i = d-1 := rfl
  have hd₀ : e₀.degree = n*(d-1) := by
    rw [Finsupp.degree_eq_sum]
    simp [he₀]
  let e : {e : Fin n →₀ ℕ // e.degree = n*(d-1) ∧ ∀ i, e i ≤ d-1} := ⟨e₀,hd₀,fun i => le_of_eq (he₀ i)⟩
  have he (f : {e : Fin n →₀ ℕ // e.degree = n*(d-1) ∧ ∀ i, e i ≤ d-1}) : f = e := by
    apply Subtype.ext
    ext i
    change f.val i = e₀ i
    rw [he₀]
    by_contra hne
    have hlt : f.val i < d-1 := lt_of_le_of_ne (f.property.2 i) hne
    have hsum : (∑ i, f.val i) < ∑ _i : Fin n, (d-1) :=
      Finset.sum_lt_sum (fun i _ => f.property.2 i) ⟨i,Finset.mem_univ _,hlt⟩
    rw [← Finsupp.degree_eq_sum, f.property.1] at hsum
    simp at hsum
  let eqv : {e : Fin n →₀ ℕ // e.degree = n*(d-1) ∧ ∀ i, e i ≤ d-1} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => e
      left_inv := fun f => (he f).symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [Nat.card_congr eqv, Nat.card_fin]

private theorem fourth_part (n c M : ℕ) (hn : 2 ≤ n) (_hc : 1 ≤ c) :
    ∃ I : Ideal (R k n),
      IsHomogeneousIdeal I ∧ HasConstantHilbertPoly I c ∧ hilbertFunction I (c+M) = c+1 ∧
      (∀ j ≥ c+M+1, hilbertFunction I j = c) := by
  classical
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg Fin.val h
    contradiction
  let P (x y : ℕ) : Prop := x < c ∨ x = c ∧ y ≤ M
  have hP : ∀ x y x' y', x' ≤ x → y' ≤ y → P x y → P x' y' := by
    intro x y x' y' hx hy h
    change (x < c ∨ x = c ∧ y ≤ M) at h
    change x' < c ∨ x' = c ∧ y' ≤ M
    omega
  let B : Set (Fin n →₀ ℕ) :=
    {e | ¬ ((∀ i, i ≠ a → i ≠ b → e i = 0) ∧ P (e a) (e b))}
  have hB : IsUpperSet B := two_upper a b P hP
  let I : Ideal (R k n) := monIdeal B
  have hfun (j : ℕ) : hilbertFunction I j = Nat.card {x : ℕ // x ≤ j ∧ P x (j-x)} :=
    two_mon_hf a b hab P hP j
  have hlarge (j : ℕ) (hj : j ≥ c+M+1) : hilbertFunction I j = c := by
    rw [hfun]
    apply card_range
    intro x
    change (x ≤ j ∧ (x < c ∨ x = c ∧ j-x ≤ M)) ↔ x < c
    omega
  refine ⟨I,mon_hom B hB,⟨c+M+1,hlarge⟩,?_,hlarge⟩
  rw [hfun]
  apply card_range
  intro x
  change (x ≤ c+M ∧ (x < c ∨ x = c ∧ c+M-x ≤ M)) ↔ x < c+1
  omega

end OMA.Aux_mo_499106

theorem OMA.solution : type_of% @OMA.S_mo_499106.main := by
  intro k hk
  refine ⟨?_,?_,?_,?_⟩
  · intro hi n I c hn hc hh hs he
    exact OMA.Aux_mo_499106.first_part I c hc hs he
  · exact OMA.Aux_mo_499106.second_part
  · exact OMA.Aux_mo_499106.third_part
  · exact OMA.Aux_mo_499106.fourth_part
