import OMAStatements.S_mo_39474
import Mathlib

namespace OMA.MO39474

open Classical

universe u v

private def IsIdem {A : Type u} [CommRing A] (e : A) : Prop :=
  e * e = e

private def IsAtom {A : Type u} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdem e ∧ ∀ f : A, IsIdem f → f * e = f → f = 0 ∨ f = e

private lemma isIdem_zero {A : Type u} [CommRing A] : IsIdem (0 : A) := by
  simp [IsIdem]

private lemma isIdem_one {A : Type u} [CommRing A] : IsIdem (1 : A) := by
  simp [IsIdem]

private lemma isIdem_mul {A : Type u} [CommRing A] {e f : A}
    (he : IsIdem e) (hf : IsIdem f) : IsIdem (e * f) := by
  unfold IsIdem at *
  calc
    e * f * (e * f) = (e * e) * (f * f) := by ring
    _ = e * f := by rw [he, hf]

private lemma isIdem_sub {A : Type u} [CommRing A] {e f : A}
    (he : IsIdem e) (hf : IsIdem f) (hfe : f * e = f) : IsIdem (e - f) := by
  unfold IsIdem at *
  have hef : e * f = f := by rw [mul_comm, hfe]
  calc
    (e - f) * (e - f) = e * e - e * f - f * e + f * f := by ring
    _ = e - f := by rw [he, hf, hfe, hef]; ring

private lemma sub_mul_eq_self {A : Type u} [CommRing A] {e f : A}
    (he : IsIdem e) (hfe : f * e = f) : (e - f) * e = e - f := by
  unfold IsIdem at he
  calc
    (e - f) * e = e * e - f * e := by ring
    _ = e - f := by rw [he, hfe]

private lemma mul_sub_eq_zero {A : Type u} [CommRing A] {e f : A}
    (hf : IsIdem f) (hfe : f * e = f) : f * (e - f) = 0 := by
  unfold IsIdem at hf
  calc
    f * (e - f) = f * e - f * f := by ring
    _ = 0 := by rw [hfe, hf, sub_self]

private lemma atom_mul_idem {A : Type u} [CommRing A] {a e : A}
    (ha : IsAtom a) (he : IsIdem e) : a * e = 0 ∨ a * e = a := by
  have h1 : IsIdem (a * e) := isIdem_mul ha.2.1 he
  have h2 : a * e * a = a * e := by
    calc
      a * e * a = (a * a) * e := by ring
      _ = a * e := by rw [ha.2.1]
  exact ha.2.2 (a * e) h1 h2

private lemma atom_mul_eq_zero {A : Type u} [CommRing A] {a b : A}
    (ha : IsAtom a) (hb : IsAtom b) (hne : a ≠ b) : a * b = 0 := by
  rcases atom_mul_idem ha hb.2.1 with h | h
  · exact h
  · exfalso
    have hba : b * a = a := by rw [mul_comm, h]
    rcases atom_mul_idem hb ha.2.1 with h0 | h1
    · rw [hba] at h0
      exact ha.1 h0
    · rw [hba] at h1
      exact hne h1

private noncomputable def below {A : Type u} [CommRing A] [Fintype A] (e : A) : Finset A :=
  Finset.univ.filter fun x => IsIdem x ∧ x * e = x

private noncomputable def atomsUnder {A : Type u} [CommRing A] [Fintype A] (e : A) : Finset A :=
  Finset.univ.filter fun a => IsAtom a ∧ a * e = a

private lemma below_ssubset {A : Type u} [CommRing A] [Fintype A] {e f : A}
    (he : IsIdem e) (hfe : f * e = f) (hne : f ≠ e) :
    below f ⊂ below e := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    calc
      x * e = (x * f) * e := by rw [hx.2]
      _ = x * (f * e) := by ring
      _ = x * f := by rw [hfe]
      _ = x := hx.2
  · intro heq
    have he_mem : e ∈ below e := by
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he, he⟩
    rw [← heq] at he_mem
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
    have : f = e := by
      calc
        f = f * e := hfe.symm
        _ = e * f := mul_comm f e
        _ = e := he_mem.2
    exact hne this

private lemma atomsUnder_partition {A : Type u} [CommRing A] [Fintype A] {e f : A}
    (he : IsIdem e) (hf : IsIdem f) (hfe : f * e = f) :
    atomsUnder e = atomsUnder f ∪ atomsUnder (e - f) ∧
      Disjoint (atomsUnder f) (atomsUnder (e - f)) := by
  have hge : (e - f) * e = e - f := sub_mul_eq_self he hfe
  have hfg : f * (e - f) = 0 := mul_sub_eq_zero hf hfe
  constructor
  · ext a
    simp only [atomsUnder, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hae⟩
      rcases atom_mul_idem ha hf with h0 | h1
      · right
        refine ⟨ha, ?_⟩
        calc
          a * (e - f) = a * e - a * f := by ring
          _ = a - 0 := by rw [hae, h0]
          _ = a := sub_zero a
      · exact Or.inl ⟨ha, h1⟩
    · rintro (⟨ha, haf⟩ | ⟨ha, hag⟩)
      · refine ⟨ha, ?_⟩
        calc
          a * e = (a * f) * e := by rw [haf]
          _ = a * (f * e) := by ring
          _ = a * f := by rw [hfe]
          _ = a := haf
      · refine ⟨ha, ?_⟩
        calc
          a * e = (a * (e - f)) * e := by rw [hag]
          _ = a * ((e - f) * e) := by ring
          _ = a * (e - f) := by rw [hge]
          _ = a := hag
  · rw [Finset.disjoint_left]
    intro a haf hag
    simp only [atomsUnder, Finset.mem_filter, Finset.mem_univ, true_and] at haf hag
    have : a = 0 := by
      calc
        a = a * (e - f) := hag.2.symm
        _ = (a * f) * (e - f) := by rw [haf.2]
        _ = a * (f * (e - f)) := by ring
        _ = a * 0 := by rw [hfg]
        _ = 0 := mul_zero a
    exact haf.1.1 this

private lemma sum_atomsUnder_eq {A : Type u} [CommRing A] [Fintype A] :
    ∀ m : ℕ, ∀ e : A, IsIdem e → (below e).card = m →
      ∑ a ∈ atomsUnder e, a = e := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro e he hcard
    by_cases he0 : e = 0
    · subst he0
      have hemp : atomsUnder (0 : A) = ∅ := by
        ext a
        simp only [atomsUnder, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro ha h
        rw [mul_zero] at h
        exact ha.1 h.symm
      rw [hemp, Finset.sum_empty]
    · by_cases hatom : IsAtom e
      · have hsing : atomsUnder e = {e} := by
          ext a
          simp only [atomsUnder, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨ha, hae⟩
            rcases hatom.2.2 a ha.2.1 hae with h0 | h1
            · exact False.elim (ha.1 h0)
            · exact h1
          · rintro rfl
            exact ⟨hatom, he⟩
        rw [hsing, Finset.sum_singleton]
      · have hex : ∃ f : A, IsIdem f ∧ f * e = f ∧ f ≠ 0 ∧ f ≠ e := by
          unfold IsAtom at hatom
          push Not at hatom
          rcases hatom he0 he with ⟨f, hf, hfe, hf0, hfe'⟩
          exact ⟨f, hf, hfe, hf0, hfe'⟩
        rcases hex with ⟨f, hf, hfe, hf0, hfe'⟩
        have hg_idem : IsIdem (e - f) := isIdem_sub he hf hfe
        have hge : (e - f) * e = e - f := sub_mul_eq_self he hfe
        have hge' : e - f ≠ e := by
          intro h
          exact hf0 (sub_eq_self.mp h)
        have hlt_f : (below f).card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (below_ssubset he hfe hfe')
        have hlt_g : (below (e - f)).card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (below_ssubset he hge hge')
        have hsum_f := ih (below f).card hlt_f f hf rfl
        have hsum_g := ih (below (e - f)).card hlt_g (e - f) hg_idem rfl
        rcases atomsUnder_partition he hf hfe with ⟨hunion, hdisj⟩
        rw [hunion, Finset.sum_union hdisj, hsum_f, hsum_g]
        ring

private abbrev Atoms (A : Type u) [CommRing A] : Type u :=
  {a : A // IsAtom a}

private lemma sum_atoms_eq_one {A : Type u} [CommRing A] [Fintype A] :
    ∑ a : Atoms A, a.1 = 1 := by
  have h1 : ∑ a ∈ atomsUnder (1 : A), a = 1 :=
    sum_atomsUnder_eq (below (1 : A)).card 1 isIdem_one rfl
  have h2 : atomsUnder (1 : A) = Finset.univ.filter IsAtom := by
    ext a
    simp [atomsUnder]
  rw [h2] at h1
  rw [← h1]
  exact (Finset.sum_subtype (Finset.univ.filter IsAtom) (fun _ => by simp) (fun x => x)).symm

private abbrev Comp {A : Type u} [CommRing A] (a : Atoms A) : Type u :=
  A ⧸ Ideal.span ({1 - a.1} : Set A)

private noncomputable def decompHom (k : Type v) [CommRing k]
    (A : Type u) [CommRing A] [Algebra k A] :
    A →ₐ[k] ((a : Atoms A) → Comp a) where
  toFun x a := Ideal.Quotient.mk (Ideal.span ({1 - a.1} : Set A)) x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma decompHom_bijective (k : Type v) [CommRing k]
    (A : Type u) [CommRing A] [Algebra k A] [Fintype A] :
    Function.Bijective (decompHom k A) := by
  constructor
  · intro x y hxy
    have hdiff : ∀ a : Atoms A, a.1 * (x - y) = 0 := by
      intro a
      have ha : Ideal.Quotient.mk (Ideal.span ({1 - a.1} : Set A)) x =
          Ideal.Quotient.mk (Ideal.span ({1 - a.1} : Set A)) y := congrFun hxy a
      have hmem : x - y ∈ Ideal.span ({1 - a.1} : Set A) :=
        Ideal.Quotient.eq.mp ha
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [hc]
      calc
        a.1 * ((1 - a.1) * c) = (a.1 - a.1 * a.1) * c := by ring
        _ = (a.1 - a.1) * c := by rw [a.2.2.1]
        _ = 0 := by ring
    have hzero : x - y = 0 := by
      calc
        x - y = 1 * (x - y) := (one_mul _).symm
        _ = (∑ a : Atoms A, a.1) * (x - y) := by rw [sum_atoms_eq_one]
        _ = ∑ a : Atoms A, a.1 * (x - y) := Finset.sum_mul _ _ _
        _ = ∑ a : Atoms A, (0 : A) := by
          refine Finset.sum_congr rfl fun a _ => hdiff a
        _ = 0 := Finset.sum_const_zero
    exact sub_eq_zero.mp hzero
  · intro y
    choose r hr using fun a : Atoms A => Ideal.Quotient.mk_surjective (y a)
    refine ⟨∑ a : Atoms A, a.1 * r a, ?_⟩
    funext b
    change Ideal.Quotient.mk (Ideal.span ({1 - b.1} : Set A)) (∑ a : Atoms A, a.1 * r a) = y b
    rw [← hr b]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    have hbx : b.1 * (∑ a : Atoms A, a.1 * r a) = b.1 * r b := by
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single b]
      · calc
          b.1 * (b.1 * r b) = (b.1 * b.1) * r b := by ring
          _ = b.1 * r b := by rw [b.2.2.1]
      · intro a _ hab
        have hba : b.1 * a.1 = 0 :=
          atom_mul_eq_zero b.2 a.2 (fun h => hab (Subtype.ext h.symm))
        calc
          b.1 * (a.1 * r a) = (b.1 * a.1) * r a := by ring
          _ = 0 := by rw [hba, zero_mul]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    refine ⟨(∑ a : Atoms A, a.1 * r a) - r b, ?_⟩
    calc
      (∑ a : Atoms A, a.1 * r a) - r b
          = (1 - b.1) * ((∑ a : Atoms A, a.1 * r a) - r b) +
              (b.1 * (∑ a : Atoms A, a.1 * r a) - b.1 * r b) := by ring
      _ = (1 - b.1) * ((∑ a : Atoms A, a.1 * r a) - r b) := by rw [hbx, sub_self, add_zero]

private noncomputable def decomp (k : Type v) [CommRing k]
    (A : Type u) [CommRing A] [Algebra k A] [Fintype A] :
    A ≃ₐ[k] ((a : Atoms A) → Comp a) :=
  AlgEquiv.ofBijective (decompHom k A) (decompHom_bijective k A)

private lemma isIdem_map {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A ≃ₐ[k] B) {e : A} : IsIdem (φ e) ↔ IsIdem e := by
  unfold IsIdem
  rw [← map_mul, φ.injective.eq_iff]

private lemma isAtom_map {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A ≃ₐ[k] B) {a : A} (ha : IsAtom a) : IsAtom (φ a) := by
  refine ⟨?_, (isIdem_map φ).mpr ha.2.1, ?_⟩
  · intro h
    apply ha.1
    apply φ.injective
    rw [h, map_zero]
  · intro f hf hfa
    have hf' : IsIdem (φ.symm f) := (isIdem_map φ.symm).mpr hf
    have hfa' : φ.symm f * a = φ.symm f := by
      apply φ.injective
      rw [map_mul, φ.apply_symm_apply, hfa]
    rcases ha.2.2 (φ.symm f) hf' hfa' with h0 | h1
    · left
      rw [← φ.apply_symm_apply f, h0, map_zero]
    · right
      rw [← φ.apply_symm_apply f, h1]

private def atomsEquiv {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A ≃ₐ[k] B) : Atoms A ≃ Atoms B where
  toFun a := ⟨φ a.1, isAtom_map φ a.2⟩
  invFun b := ⟨φ.symm b.1, isAtom_map φ.symm b.2⟩
  left_inv a := Subtype.ext (φ.symm_apply_apply a.1)
  right_inv b := Subtype.ext (φ.apply_symm_apply b.1)

private noncomputable def compEquivOfAlgEquiv {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A ≃ₐ[k] B) (a : Atoms A) :
    Comp a ≃ₐ[k] Comp (atomsEquiv φ a) := by
  let I : Ideal A := Ideal.span ({1 - a.1} : Set A)
  let J : Ideal B := Ideal.span ({1 - φ a.1} : Set B)
  let fwd : (A ⧸ I) →ₐ[k] (B ⧸ J) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k J).comp φ.toAlgHom) (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, hc⟩
      change Ideal.Quotient.mk J (φ x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨φ c, ?_⟩
      rw [hc, map_mul, map_sub, map_one])
  let bwd : (B ⧸ J) →ₐ[k] (A ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k I).comp φ.symm.toAlgHom) (by
      intro y hy
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨c, hc⟩
      change Ideal.Quotient.mk I (φ.symm y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨φ.symm c, ?_⟩
      rw [hc, map_mul, map_sub, map_one, φ.symm_apply_apply])
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun y => ?_
    change Ideal.Quotient.mk J (φ (φ.symm y)) = Ideal.Quotient.mk J y
    rw [φ.apply_symm_apply]
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun x => ?_
    change Ideal.Quotient.mk I (φ.symm (φ x)) = Ideal.Quotient.mk I x
    rw [φ.symm_apply_apply]

private lemma isAtom_prod_inl {A B : Type u} [CommRing A] [CommRing B]
    {a : A} (ha : IsAtom a) : IsAtom ((a, (0 : B)) : A × B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ha.1 (congrArg Prod.fst h)
  · exact Prod.ext ha.2.1 (mul_zero 0)
  · rintro ⟨u, v⟩ huv huva
    have hu_idem : IsIdem u := congrArg Prod.fst huv
    have hua : u * a = u := congrArg Prod.fst huva
    have hv0 : v = 0 := by
      have := congrArg Prod.snd huva
      simpa using this.symm
    subst hv0
    rcases ha.2.2 u hu_idem hua with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma isAtom_prod_inr {A B : Type u} [CommRing A] [CommRing B]
    {b : B} (hb : IsAtom b) : IsAtom (((0 : A), b) : A × B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hb.1 (congrArg Prod.snd h)
  · exact Prod.ext (mul_zero 0) hb.2.1
  · rintro ⟨u, v⟩ huv huvb
    have hv_idem : IsIdem v := congrArg Prod.snd huv
    have hvb : v * b = v := congrArg Prod.snd huvb
    have hu0 : u = 0 := by
      have := congrArg Prod.fst huvb
      simpa using this.symm
    subst hu0
    rcases hb.2.2 v hv_idem hvb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma prod_atom_cases {A B : Type u} [CommRing A] [CommRing B]
    {p : A × B} (hp : IsAtom p) :
    (p.2 = 0 ∧ IsAtom p.1) ∨ (p.1 = 0 ∧ IsAtom p.2) := by
  rcases p with ⟨x, y⟩
  have hx_idem : IsIdem x := congrArg Prod.fst hp.2.1
  have hy_idem : IsIdem y := congrArg Prod.snd hp.2.1
  have hx0_idem : IsIdem ((x, (0 : B)) : A × B) := Prod.ext hx_idem (mul_zero 0)
  have hx0_mul : ((x, (0 : B)) : A × B) * (x, y) = (x, 0) :=
    Prod.ext hx_idem (zero_mul y)
  rcases hp.2.2 (x, 0) hx0_idem hx0_mul with h0 | h1
  · right
    have hx0 : x = 0 := congrArg Prod.fst h0
    subst hx0
    refine ⟨rfl, ?_, hy_idem, ?_⟩
    · intro hy0
      subst hy0
      exact hp.1 rfl
    · intro v hv hvy
      have hv0_idem : IsIdem (((0 : A), v) : A × B) := Prod.ext (mul_zero 0) hv
      have hv0_mul : (((0 : A), v) : A × B) * (0, y) = (0, v) :=
        Prod.ext (mul_zero 0) hvy
      rcases hp.2.2 (0, v) hv0_idem hv0_mul with h2 | h3
      · exact Or.inl (congrArg Prod.snd h2)
      · exact Or.inr (congrArg Prod.snd h3)
  · left
    have hy0 : y = 0 := (congrArg Prod.snd h1).symm
    subst hy0
    refine ⟨rfl, ?_, hx_idem, ?_⟩
    · intro hx0
      subst hx0
      exact hp.1 rfl
    · intro u hu hux
      have hu0_idem : IsIdem ((u, (0 : B)) : A × B) := Prod.ext hu (mul_zero 0)
      have hu0_mul : ((u, (0 : B)) : A × B) * (x, 0) = (u, 0) :=
        Prod.ext hux (mul_zero 0)
      rcases hp.2.2 (u, 0) hu0_idem hu0_mul with h2 | h3
      · exact Or.inl (congrArg Prod.fst h2)
      · exact Or.inr (congrArg Prod.fst h3)

private noncomputable def prodAtoms (A B : Type u) [CommRing A] [CommRing B] :
    Atoms A ⊕ Atoms B ≃ Atoms (A × B) where
  toFun
    | Sum.inl a => ⟨(a.1, 0), isAtom_prod_inl a.2⟩
    | Sum.inr b => ⟨(0, b.1), isAtom_prod_inr b.2⟩
  invFun p :=
    if h : p.1.2 = 0 then
      Sum.inl ⟨p.1.1, by
        rcases prod_atom_cases p.2 with ⟨_, ha⟩ | ⟨_, hb⟩
        · exact ha
        · exfalso
          exact hb.1 h⟩
    else
      Sum.inr ⟨p.1.2, by
        rcases prod_atom_cases p.2 with ⟨hy0, _⟩ | ⟨_, hb⟩
        · exact False.elim (h hy0)
        · exact hb⟩
  left_inv u := by
    rcases u with a | b
    · simp
    · simp [b.2.1]
  right_inv p := by
    rcases prod_atom_cases p.2 with ⟨hy0, _⟩ | ⟨hx0, hb⟩
    · simp only [hy0, dite_true]
      apply Subtype.ext
      exact Prod.ext rfl hy0.symm
    · simp only [hb.1, dite_false]
      apply Subtype.ext
      exact Prod.ext hx0.symm rfl

private noncomputable def compProdInl (k : Type v) [CommRing k]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (a : Atoms A) :
    Comp a ≃ₐ[k] Comp (prodAtoms A B (Sum.inl a)) := by
  let I : Ideal A := Ideal.span ({1 - a.1} : Set A)
  let J : Ideal (A × B) := Ideal.span ({1 - (a.1, (0 : B))} : Set (A × B))
  let toQ : A →ₐ[k] ((A × B) ⧸ J) :=
    { toFun := fun x => Ideal.Quotient.mk J (x, 0)
      map_one' := by
        change Ideal.Quotient.mk J (1, 0) = Ideal.Quotient.mk J (1, 1)
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨(0, -1), ?_⟩
        ext <;> simp
      map_mul' := fun x y => by
        change Ideal.Quotient.mk J (x * y, 0) =
          Ideal.Quotient.mk J (x, 0) * Ideal.Quotient.mk J (y, 0)
        rw [← map_mul]
        congr 1
        ext <;> simp
      map_zero' := by
        change Ideal.Quotient.mk J (0, 0) = 0
        exact map_zero _
      map_add' := fun x y => by
        change Ideal.Quotient.mk J (x + y, 0) =
          Ideal.Quotient.mk J (x, 0) + Ideal.Quotient.mk J (y, 0)
        rw [← map_add]
        congr 1
        ext <;> simp
      commutes' := fun r => by
        change Ideal.Quotient.mk J (algebraMap k A r, 0) =
          Ideal.Quotient.mk J (algebraMap k A r, algebraMap k B r)
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨(0, -algebraMap k B r), ?_⟩
        ext <;> simp }
  let fwd : (A ⧸ I) →ₐ[k] ((A × B) ⧸ J) :=
    Ideal.Quotient.liftₐ I toQ (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, hc⟩
      change Ideal.Quotient.mk J (x, 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(c, 0), ?_⟩
      ext <;> simp [hc])
  let bwd : ((A × B) ⧸ J) →ₐ[k] (A ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k I).comp (AlgHom.fst k A B)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨⟨c, d⟩, hcd⟩
      change Ideal.Quotient.mk I p.1 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨c, ?_⟩
      have := congrArg Prod.fst hcd
      simpa using this)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun p => ?_
    rcases p with ⟨x, y⟩
    change Ideal.Quotient.mk J (x, 0) = Ideal.Quotient.mk J (x, y)
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨(0, -y), ?_⟩
    ext <;> simp
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun x => ?_
    rfl

private noncomputable def compProdInr (k : Type v) [CommRing k]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (b : Atoms B) :
    Comp b ≃ₐ[k] Comp (prodAtoms A B (Sum.inr b)) := by
  let I : Ideal B := Ideal.span ({1 - b.1} : Set B)
  let J : Ideal (A × B) := Ideal.span ({1 - ((0 : A), b.1)} : Set (A × B))
  let toQ : B →ₐ[k] ((A × B) ⧸ J) :=
    { toFun := fun y => Ideal.Quotient.mk J (0, y)
      map_one' := by
        change Ideal.Quotient.mk J (0, 1) = Ideal.Quotient.mk J (1, 1)
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨(-1, 0), ?_⟩
        ext <;> simp
      map_mul' := fun x y => by
        change Ideal.Quotient.mk J (0, x * y) =
          Ideal.Quotient.mk J (0, x) * Ideal.Quotient.mk J (0, y)
        rw [← map_mul]
        congr 1
        ext <;> simp
      map_zero' := by
        change Ideal.Quotient.mk J (0, 0) = 0
        exact map_zero _
      map_add' := fun x y => by
        change Ideal.Quotient.mk J (0, x + y) =
          Ideal.Quotient.mk J (0, x) + Ideal.Quotient.mk J (0, y)
        rw [← map_add]
        congr 1
        ext <;> simp
      commutes' := fun r => by
        change Ideal.Quotient.mk J (0, algebraMap k B r) =
          Ideal.Quotient.mk J (algebraMap k A r, algebraMap k B r)
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨(-algebraMap k A r, 0), ?_⟩
        ext <;> simp }
  let fwd : (B ⧸ I) →ₐ[k] ((A × B) ⧸ J) :=
    Ideal.Quotient.liftₐ I toQ (by
      intro y hy
      rw [Ideal.mem_span_singleton] at hy
      rcases hy with ⟨c, hc⟩
      change Ideal.Quotient.mk J (0, y) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨(0, c), ?_⟩
      ext <;> simp [hc])
  let bwd : ((A × B) ⧸ J) →ₐ[k] (B ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k I).comp (AlgHom.snd k A B)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨⟨c, d⟩, hcd⟩
      change Ideal.Quotient.mk I p.2 = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨d, ?_⟩
      have := congrArg Prod.snd hcd
      simpa using this)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun p => ?_
    rcases p with ⟨x, y⟩
    change Ideal.Quotient.mk J (0, y) = Ideal.Quotient.mk J (x, y)
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨(-x, 0), ?_⟩
    ext <;> simp
  · refine AlgHom.ext fun q => Quotient.inductionOn q fun y => ?_
    rfl

private structure AlgObj (k : Type v) [CommRing k] : Type (max (u + 1) v) where
  carrier : Type u
  instCommRing : CommRing carrier
  instAlgebra : Algebra k carrier

private def algIso {k : Type v} [CommRing k] (X Y : AlgObj.{u, v} k) : Prop :=
  let _ := X.instCommRing
  let _ := X.instAlgebra
  let _ := Y.instCommRing
  let _ := Y.instAlgebra
  Nonempty (X.carrier ≃ₐ[k] Y.carrier)

private lemma algIso_equivalence {k : Type v} [CommRing k] :
    Equivalence (algIso (k := k)) where
  refl X := by
    let _ := X.instCommRing
    let _ := X.instAlgebra
    exact ⟨AlgEquiv.refl⟩
  symm := fun {X Y} h => by
    let _ := X.instCommRing
    let _ := X.instAlgebra
    let _ := Y.instCommRing
    let _ := Y.instAlgebra
    rcases h with ⟨e⟩
    exact ⟨e.symm⟩
  trans := fun {X Y Z} h1 h2 => by
    let _ := X.instCommRing
    let _ := X.instAlgebra
    let _ := Y.instCommRing
    let _ := Y.instAlgebra
    let _ := Z.instCommRing
    let _ := Z.instAlgebra
    rcases h1 with ⟨e1⟩
    rcases h2 with ⟨e2⟩
    exact ⟨e1.trans e2⟩

private def algObjSetoid (k : Type v) [CommRing k] : Setoid (AlgObj.{u, v} k) where
  r := algIso
  iseqv := algIso_equivalence

private def IsoClass (k : Type v) [CommRing k] : Type (max (u + 1) v) :=
  Quotient (algObjSetoid.{u, v} k)

private def compObj (k : Type v) [CommRing k]
    {A : Type u} [CommRing A] [Algebra k A] (a : Atoms A) : AlgObj.{u, v} k :=
  ⟨Comp a, inferInstance, inferInstance⟩

private def compCls (k : Type v) [CommRing k]
    {A : Type u} [CommRing A] [Algebra k A] (a : Atoms A) : IsoClass.{u, v} k :=
  Quotient.mk (algObjSetoid k) (compObj k a)

private lemma compCls_eq_of_algEquiv {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {a : Atoms A} {b : Atoms B} (e : Comp a ≃ₐ[k] Comp b) :
    compCls k a = compCls k b :=
  Quotient.sound ⟨e⟩

private lemma prod_cls_eq {k : Type v} [CommRing k]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (u : Atoms A ⊕ Atoms B) :
    Sum.elim (compCls k) (compCls k) u = compCls k (prodAtoms A B u) := by
  rcases u with a | b
  · exact compCls_eq_of_algEquiv (compProdInl k A B a)
  · exact compCls_eq_of_algEquiv (compProdInr k A B b)

private def subtypeSumEquiv {α β : Type*} (P : α → Prop) (Q : β → Prop) :
    {u : α ⊕ β // Sum.elim P Q u} ≃ {a : α // P a} ⊕ {b : β // Q b} where
  toFun
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  invFun
    | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
    | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv := by
    rintro ⟨a | b, h⟩ <;> rfl
  right_inv := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> rfl

private lemma eq_mp_apply_symm {ι κ : Type*} {G : κ → Type*} (ψ : ι ≃ κ)
    (y : ∀ i, G (ψ i)) (i : ι) :
    Eq.mp (congrArg G (ψ.apply_symm_apply (ψ i))) (y (ψ.symm (ψ i))) = y i := by
  have h : ∀ (i' : ι) (hi : ψ i' = ψ i), Eq.mp (congrArg G hi) (y i') = y i := by
    intro i' hi
    have : i' = i := ψ.injective hi
    subst this
    rfl
  exact h (ψ.symm (ψ i)) (ψ.apply_symm_apply (ψ i))

private noncomputable def piAlgEquivOfEquiv {k : Type v} [CommRing k]
    {ι κ : Type u} {F : ι → Type u} {G : κ → Type u}
    [∀ i, CommRing (F i)] [∀ j, CommRing (G j)]
    [∀ i, Algebra k (F i)] [∀ j, Algebra k (G j)]
    (ψ : ι ≃ κ) (g : ∀ i, F i ≃ₐ[k] G (ψ i)) :
    (∀ i, F i) ≃ₐ[k] (∀ j, G j) := by
  let reindex : (∀ j, G j) →ₐ[k] (∀ i, G (ψ i)) :=
    { toFun := fun x i => x (ψ i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hbij : Function.Bijective reindex := by
    constructor
    · intro x y hxy
      funext j
      have h : x (ψ (ψ.symm j)) = y (ψ (ψ.symm j)) := congrFun hxy (ψ.symm j)
      rw [ψ.apply_symm_apply] at h
      exact h
    · intro y
      refine ⟨fun j => Eq.mp (congrArg G (ψ.apply_symm_apply j)) (y (ψ.symm j)), ?_⟩
      funext i
      exact eq_mp_apply_symm ψ y i
  let reindexEquiv : (∀ j, G j) ≃ₐ[k] (∀ i, G (ψ i)) :=
    AlgEquiv.ofBijective reindex hbij
  let compEquiv : (∀ i, F i) ≃ₐ[k] (∀ i, G (ψ i)) :=
    { toFun := fun x i => g i (x i)
      invFun := fun y i => (g i).symm (y i)
      left_inv := fun x => funext fun i => (g i).symm_apply_apply (x i)
      right_inv := fun y => funext fun i => (g i).apply_symm_apply (y i)
      map_mul' := fun x y => funext fun i => map_mul (g i) (x i) (y i)
      map_add' := fun x y => funext fun i => map_add (g i) (x i) (y i)
      commutes' := fun r => funext fun i => (g i).commutes r }
  exact compEquiv.trans reindexEquiv.symm

private theorem cancel_prod (k : Type v) [CommRing k]
    (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    [Finite R] [Finite S] [Finite T]
    (φ : (R × T) ≃ₐ[k] (S × T)) :
    Nonempty (R ≃ₐ[k] S) := by
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype T := Fintype.ofFinite T
  let π : Atoms R ⊕ Atoms T ≃ Atoms S ⊕ Atoms T :=
    (prodAtoms R T).trans ((atomsEquiv φ).trans (prodAtoms S T).symm)
  have hπ_cls : ∀ u : Atoms R ⊕ Atoms T,
      Sum.elim (compCls k) (compCls k) u = Sum.elim (compCls k) (compCls k) (π u) := by
    intro u
    rw [prod_cls_eq u, prod_cls_eq (π u)]
    have h1 : prodAtoms S T (π u) = atomsEquiv φ (prodAtoms R T u) := by
      simp [π]
    rw [h1]
    exact compCls_eq_of_algEquiv (compEquivOfAlgEquiv φ (prodAtoms R T u))
  have hcard : ∀ c : IsoClass.{u, v} k,
      Fintype.card {a : Atoms R // compCls k a = c} =
        Fintype.card {b : Atoms S // compCls k b = c} := by
    intro c
    have heq_sub :
        {u : Atoms R ⊕ Atoms T // Sum.elim (compCls k) (compCls k) u = c} ≃
          {v : Atoms S ⊕ Atoms T // Sum.elim (compCls k) (compCls k) v = c} :=
      Equiv.subtypeEquiv π (fun u => by rw [hπ_cls u])
    have h1 :
        Fintype.card {u : Atoms R ⊕ Atoms T // Sum.elim (compCls k) (compCls k) u = c} =
          Fintype.card {v : Atoms S ⊕ Atoms T // Sum.elim (compCls k) (compCls k) v = c} :=
      Fintype.card_congr heq_sub
    have hL :
        Fintype.card {u : Atoms R ⊕ Atoms T // Sum.elim (compCls k) (compCls k) u = c} =
          Fintype.card {a : Atoms R // compCls k a = c} +
            Fintype.card {t : Atoms T // compCls k t = c} := by
      have eL := subtypeSumEquiv (fun a : Atoms R => compCls k a = c)
        (fun t : Atoms T => compCls k t = c)
      have hcast :
          {u : Atoms R ⊕ Atoms T // Sum.elim (compCls k) (compCls k) u = c} ≃
            {u : Atoms R ⊕ Atoms T //
              Sum.elim (fun a : Atoms R => compCls k a = c)
                (fun t : Atoms T => compCls k t = c) u} :=
        Equiv.subtypeEquivRight (fun u => by rcases u with a | t <;> rfl)
      rw [Fintype.card_congr (hcast.trans eL), Fintype.card_sum]
    have hR :
        Fintype.card {v : Atoms S ⊕ Atoms T // Sum.elim (compCls k) (compCls k) v = c} =
          Fintype.card {b : Atoms S // compCls k b = c} +
            Fintype.card {t : Atoms T // compCls k t = c} := by
      have eR := subtypeSumEquiv (fun b : Atoms S => compCls k b = c)
        (fun t : Atoms T => compCls k t = c)
      have hcast :
          {v : Atoms S ⊕ Atoms T // Sum.elim (compCls k) (compCls k) v = c} ≃
            {v : Atoms S ⊕ Atoms T //
              Sum.elim (fun b : Atoms S => compCls k b = c)
                (fun t : Atoms T => compCls k t = c) v} :=
        Equiv.subtypeEquivRight (fun v => by rcases v with b | t <;> rfl)
      rw [Fintype.card_congr (hcast.trans eR), Fintype.card_sum]
    rw [hL, hR] at h1
    exact Nat.add_right_cancel h1
  let fiberEquiv : ∀ c : IsoClass.{u, v} k,
      {a : Atoms R // compCls k a = c} ≃ {b : Atoms S // compCls k b = c} :=
    fun c => Fintype.equivOfCardEq (hcard c)
  let ψ : Atoms R ≃ Atoms S :=
    (Equiv.sigmaFiberEquiv (compCls k)).symm.trans
      ((Equiv.sigmaCongrRight fiberEquiv).trans (Equiv.sigmaFiberEquiv (compCls k)))
  have hψ_cls : ∀ a : Atoms R, compCls k a = compCls k (ψ a) := by
    intro a
    exact (fiberEquiv (compCls k a) ⟨a, rfl⟩).2.symm
  have hψ_iso : ∀ a : Atoms R, Nonempty (Comp a ≃ₐ[k] Comp (ψ a)) := by
    intro a
    exact Quotient.exact (hψ_cls a)
  let g : ∀ a : Atoms R, Comp a ≃ₐ[k] Comp (ψ a) :=
    fun a => Classical.choice (hψ_iso a)
  exact ⟨(decomp k R).trans ((piAlgEquivOfEquiv ψ g).trans (decomp k S).symm)⟩

end OMA.MO39474

theorem OMA.solution : type_of% @OMA.S_mo_39474.main := by
  intro p n _ _ R S T _ _ _ _ _ _ _ _ _ φ
  exact OMA.MO39474.cancel_prod (ZMod (p ^ n)) R S T φ
