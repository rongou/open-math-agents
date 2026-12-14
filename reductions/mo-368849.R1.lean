import OMAStatements.S_mo_368849
import Mathlib

/-
Reduction mo-368849.R1 of Bhatt's question on formally etale algebras in characteristic zero
following Shubhodip Mondal and Alapan Mukhopadhyay (Ind-etale vs Formally etale, arXiv:2209.09392):
- H1 (Mondal-Mukhopadhyay Question 1.4): every formally etale algebra over a field of
  characteristic zero is reduced (the open nilpotent-freeness bottleneck).
- H2 (Mondal-Mukhopadhyay Corollary 2.7): every formally unramified algebra over a field of
  characteristic zero is integral over the base field.
In main, we prove countable Skolem descent of Algebra.FormallyEtale from arbitrary universes (u, v)
to Type 0 via the naive cotangent complex, together with Mondal-Mukhopadhyay Theorem 2.8
decomposing every finitely generated reduced integral subalgebra into a finite product of
characteristic-zero separable field extensions.
-/

namespace OMA.R_mo_368849_R1

def H1 : Prop :=
  ∀ (k : Type) (A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A],
    Algebra.FormallyEtale k A → IsReduced A

def H2 : Prop :=
  ∀ (k : Type) (A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A],
    Algebra.FormallyUnramified k A → Algebra.IsIntegral k A

/- Section 1: Countability helpers -/

lemma countable_finsupp {α β : Type*} [Countable α] [Countable β] [AddCommMonoid β] :
    Countable (α →₀ β) := by
  classical
  have hsurj : Function.Surjective
      (fun L : List (α × β) => (L.map fun p => Finsupp.single p.1 p.2).sum) := by
    intro f
    refine ⟨f.support.toList.map (fun a => (a, f a)), ?_⟩
    dsimp only
    rw [List.map_map]
    change (Multiset.ofList (f.support.toList.map (fun a => Finsupp.single a (f a)))).sum = f
    rw [← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
    ext b
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases hb : b ∈ f.support
    · rw [Finset.sum_eq_single b (fun a _ hab => if_neg hab) (fun h => (h hb).elim), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun a ha => if_neg (fun h : a = b => hb (h ▸ ha)))]
      exact (Finsupp.notMem_support_iff.mp hb).symm
  exact hsurj.countable

lemma countable_mvPolynomial {σ R : Type*} [CommSemiring R] [Countable σ] [Countable R] :
    Countable (MvPolynomial σ R) := by
  classical
  have : Countable (σ →₀ ℕ) := countable_finsupp
  have : Countable ((σ →₀ ℕ) →₀ R) := countable_finsupp
  have hinj : Function.Injective
      (fun p : MvPolynomial σ R =>
        Finsupp.onFinset p.support p.coeff (fun _ h => MvPolynomial.mem_support_iff.mpr h)) := by
    intro p q h
    ext d
    simpa only [Finsupp.onFinset_apply] using DFunLike.congr_fun h d
  exact hinj.countable

lemma countable_subring_closure {R : Type*} [CommRing R] (S : Set R) (hS : S.Countable) :
    (Subring.closure S : Set R).Countable := by
  let step : Set R → Set R := fun X =>
    X ∪ {0, 1} ∪ ((fun p : R × R => p.1 + p.2) '' (X ×ˢ X)) ∪
    ((fun p : R × R => p.1 * p.2) '' (X ×ˢ X)) ∪ (Neg.neg '' X)
  have hstep_cnt : ∀ X : Set R, X.Countable → (step X).Countable := by
    intro X hX
    refine (((hX.union (by simp)).union ((hX.prod hX).image _)).union
      ((hX.prod hX).image _)).union (hX.image _)
  let U : Set R := ⋃ n : ℕ, step^[n] S
  have hU_cnt : U.Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => simpa using hS
    | succ n ih => simpa [Function.iterate_succ_apply'] using hstep_cnt _ ih
  have hmono : ∀ n : ℕ, step^[n] S ⊆ step^[n + 1] S := by
    intro n x hx
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → step^[m] S ⊆ step^[n] S := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let Uring : Subring R :=
    { carrier := U
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩)
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr (by simp))))⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩))
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr (by simp))))⟩
      neg_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inr ⟨a, ha, rfl⟩ }
  have hle : Subring.closure S ≤ Uring :=
    Subring.closure_le.mpr (fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩)
  exact hU_cnt.mono hle

lemma countable_subfield_closure {K : Type*} [Field K] (S : Set K) (hS : S.Countable) :
    (Subfield.closure S : Set K).Countable := by
  let step : Set K → Set K := fun X =>
    X ∪ {0, 1} ∪ ((fun p : K × K => p.1 + p.2) '' (X ×ˢ X)) ∪
    ((fun p : K × K => p.1 * p.2) '' (X ×ˢ X)) ∪ (Neg.neg '' X) ∪ (Inv.inv '' X)
  have hstep_cnt : ∀ X : Set K, X.Countable → (step X).Countable := by
    intro X hX
    refine ((((hX.union (by simp)).union ((hX.prod hX).image _)).union
      ((hX.prod hX).image _)).union (hX.image _)).union (hX.image _)
  let U : Set K := ⋃ n : ℕ, step^[n] S
  have hU_cnt : U.Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => simpa using hS
    | succ n ih => simpa [Function.iterate_succ_apply'] using hstep_cnt _ ih
  have hmono : ∀ n : ℕ, step^[n] S ⊆ step^[n + 1] S := by
    intro n x hx
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → step^[m] S ⊆ step^[n] S := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  let Ufield : Subfield K :=
    { carrier := U
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩))
      one_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨hmono_le (le_max_left m n) ha,
          hmono_le (le_max_right m n) hb⟩, rfl⟩)))
      zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))⟩
      neg_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      inv_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact Or.inr ⟨a, ha, rfl⟩ }
  have hle : Subfield.closure S ≤ Ufield :=
    Subfield.closure_le.mpr (fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩)
  exact hU_cnt.mono hle

/- Section 2: MvPolynomial characterization of `Algebra.FormallyEtale` -/

lemma formallyEtale_iff_mvPoly {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] :
    Algebra.FormallyEtale R S ↔
      (∀ s : S, ∃ g : MvPolynomial S R,
        MvPolynomial.aeval (id : S → S) g = 0 ∧
        (∀ i : S, (i = s → MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i g) = 1) ∧
          (i ≠ s → MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i g) = 0))) ∧
      (∀ f : MvPolynomial S R,
        MvPolynomial.aeval (id : S → S) f = 0 →
        (∀ i : S, MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i f) = 0) →
        ∃ L : List (MvPolynomial S R × MvPolynomial S R),
          (∀ p ∈ L, MvPolynomial.aeval (id : S → S) p.1 = 0 ∧
            MvPolynomial.aeval (id : S → S) p.2 = 0) ∧
          f = (L.map fun p => p.1 * p.2).sum) := by
  classical
  let P := Algebra.Generators.self R S
  have hker : ∀ g : MvPolynomial S R,
      g ∈ P.toExtension.ker ↔ MvPolynomial.aeval (id : S → S) g = 0 := fun _ => Iff.rfl
  constructor
  · intro _
    have : Subsingleton Ω[S⁄R] := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    have : Subsingleton (Algebra.H1Cotangent R S) := Algebra.FormallyEtale.subsingleton_h1Cotangent
    constructor
    · intro s
      have hzero : P.toExtension.toKaehler (P.cotangentSpaceBasis s) = 0 :=
        Subsingleton.elim _ _
      obtain ⟨y, hy⟩ := (P.toExtension.exact_cotangentComplex_toKaehler _).mp hzero
      obtain ⟨⟨g, hg⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
      refine ⟨g, (hker g).mp hg, fun i => ?_⟩
      have hrepr := congr_arg (fun v => P.cotangentSpaceBasis.repr v i) hy
      rw [Algebra.Extension.cotangentComplex_mk,
        P.cotangentSpaceBasis_repr_one_tmul, Module.Basis.repr_self,
        Finsupp.single_apply] at hrepr
      change MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i g) =
        (if s = i then (1 : S) else 0) at hrepr
      exact ⟨fun his => by subst his; simpa using hrepr,
        fun hne => by rw [if_neg (Ne.symm hne)] at hrepr; exact hrepr⟩
    · intro f hf0 hfd
      have hinj : Function.Injective P.toExtension.cotangentComplex :=
        (P.toExtension.subsingleton_h1Cotangent).mp inferInstance
      have hcc : P.toExtension.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨f, hf0⟩) = 0 := by
        apply P.cotangentSpaceBasis.repr.injective
        ext i
        rw [Algebra.Extension.cotangentComplex_mk, P.cotangentSpaceBasis_repr_one_tmul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply]
        exact hfd i
      have hmk0 : Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨f, hf0⟩ = 0 :=
        hinj (by rw [hcc, map_zero])
      have hsq : f ∈ P.toExtension.ker ^ 2 :=
        (Algebra.Extension.Cotangent.mk_eq_zero_iff (P := P.toExtension) ⟨f, hf0⟩).mp hmk0
      let K_id : Ideal (MvPolynomial S R) := RingHom.ker (MvPolynomial.aeval (id : S → S)).toRingHom
      have hsq' : f ∈ K_id * K_id := by
        rw [sq] at hsq
        exact hsq
      refine Submodule.mul_induction_on hsq' ?_ ?_
      · intro u hu v hv
        exact ⟨[(u, v)], by simpa using ⟨hu, hv⟩, by simp⟩
      · rintro x y ⟨Lx, hLx, rfl⟩ ⟨Ly, hLy, rfl⟩
        refine ⟨Lx ++ Ly, ?_, by simp [List.map_append, List.sum_append]⟩
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hLx p hp
        · exact hLy p hp
  · rintro ⟨hunr, hh1⟩
    have hbasis_mem : ∀ s : S,
        P.cotangentSpaceBasis s ∈ LinearMap.range P.toExtension.cotangentComplex := by
      intro s
      obtain ⟨g, hg0, hgd⟩ := hunr s
      refine ⟨Algebra.Extension.Cotangent.mk ⟨g, hg0⟩, ?_⟩
      apply P.cotangentSpaceBasis.repr.injective
      ext i
      rw [Algebra.Extension.cotangentComplex_mk, P.cotangentSpaceBasis_repr_one_tmul,
        Module.Basis.repr_self, Finsupp.single_apply]
      change MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i g) =
        if s = i then (1 : S) else 0
      by_cases hsi : s = i
      · rw [if_pos hsi]; exact (hgd i).1 hsi.symm
      · rw [if_neg hsi]; exact (hgd i).2 (Ne.symm hsi)
    have hsurj_cc : Function.Surjective P.toExtension.cotangentComplex := by
      intro v
      change v ∈ LinearMap.range P.toExtension.cotangentComplex
      rw [← P.cotangentSpaceBasis.linearCombination_repr v, Finsupp.linearCombination_apply,
        Finsupp.sum]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hbasis_mem s)
    have hsub_kaehler : Subsingleton Ω[S⁄R] := by
      refine subsingleton_of_forall_eq 0 fun ω => ?_
      obtain ⟨v, rfl⟩ := P.toExtension.toKaehler_surjective ω
      exact (P.toExtension.exact_cotangentComplex_toKaehler v).mpr (hsurj_cc v)
    have hinj_cc : Function.Injective P.toExtension.cotangentComplex := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨⟨f, hf0⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
      have hfd : ∀ i : S, MvPolynomial.aeval (id : S → S) (MvPolynomial.pderiv i f) = 0 := by
        intro i
        have hrepr := congr_arg (fun v => P.cotangentSpaceBasis.repr v i) hy
        rw [Algebra.Extension.cotangentComplex_mk, P.cotangentSpaceBasis_repr_one_tmul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply] at hrepr
        exact hrepr
      obtain ⟨L, hL, rfl⟩ := hh1 f ((hker f).mp hf0) hfd
      rw [Algebra.Extension.Cotangent.mk_eq_zero_iff (P := P.toExtension), sq]
      have hsum_mem : ∀ M : List (MvPolynomial S R × MvPolynomial S R),
          (∀ p ∈ M, MvPolynomial.aeval (id : S → S) p.1 = 0 ∧
            MvPolynomial.aeval (id : S → S) p.2 = 0) →
          (M.map fun p => p.1 * p.2).sum ∈ P.toExtension.ker * P.toExtension.ker := by
        intro M hM
        induction M with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhd := hM hd (by simp)
          exact add_mem (Submodule.mul_mem_mul ((hker hd.1).mpr hhd.1) ((hker hd.2).mpr hhd.2))
            (ih fun p hp => hM p (by simp [hp]))
      exact hsum_mem L hL
    have hsub_h1 : Subsingleton (Algebra.H1Cotangent R S) :=
      (P.toExtension.subsingleton_h1Cotangent).mpr hinj_cc
    exact { subsingleton_kaehlerDifferential := hsub_kaehler
            subsingleton_h1Cotangent := hsub_h1 }

/- Section 3: Countable Skolem descent of `Algebra.FormallyEtale` to `Type 0` -/

lemma mem_range_liftPoly {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) (p : MvPolynomial A k)
    (hcoeff : ∀ d ∈ p.support, p.coeff d ∈ K)
    (hvars : (p.vars : Set A) ⊆ (B : Set A)) :
    p ∈ Set.range ((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) := by
  classical
  let φ : MvPolynomial B K →+* MvPolynomial A k :=
    (MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)
  change p ∈ (φ.range : Set (MvPolynomial A k))
  rw [p.as_sum]
  refine Subring.sum_mem φ.range fun d hd => ?_
  rw [MvPolynomial.monomial_eq]
  refine Subring.mul_mem φ.range ?_ ?_
  · refine ⟨MvPolynomial.C ⟨p.coeff d, hcoeff d hd⟩, ?_⟩
    simp [φ]
  · rw [Finsupp.prod]
    refine Subring.prod_mem φ.range fun a ha => ?_
    have ha_vars : a ∈ p.vars := (MvPolynomial.mem_vars a).mpr ⟨d, hd, ha⟩
    have haB : a ∈ B := hvars ha_vars
    refine Subring.pow_mem φ.range ⟨MvPolynomial.X ⟨a, haB⟩, ?_⟩ (d a)
    simp [φ]

lemma liftPoly_injective {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) :
    Function.Injective
      ((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) := by
  exact (MvPolynomial.rename_injective _ Subtype.val_injective).comp
    (MvPolynomial.map_injective _ K.subtype_injective)

lemma aeval_liftPoly {k : Type*} {A : Type*} [Field k] [CommRing A] [Algebra k A]
    (K : Subfield k) (B : Subring A) (hKB : ∀ c : K, algebraMap k A c.1 ∈ B) :
    letI : Algebra K B :=
      (RingHom.codRestrict ((algebraMap k A).comp K.subtype) B hKB).toAlgebra
    ∀ f₀ : MvPolynomial B K,
      MvPolynomial.aeval (id : A → A)
        (((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) f₀) =
      B.subtype (MvPolynomial.aeval (id : B → B) f₀) := by
  letI : Algebra K B :=
    (RingHom.codRestrict ((algebraMap k A).comp K.subtype) B hKB).toAlgebra
  intro f₀
  induction f₀ using MvPolynomial.induction_on with
  | C c =>
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.aeval_C]
    rfl
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
  | mul_X p b ihp =>
    rw [map_mul, map_mul, ihp, map_mul, map_mul]
    congr 1
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      id_eq, Subring.coe_subtype]

lemma pderiv_liftPoly_mem {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) (b : B) (f₀ : MvPolynomial B K) :
    MvPolynomial.pderiv (b : A)
      (((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) f₀) =
    ((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype))
      (MvPolynomial.pderiv b f₀) := by
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hinj : Function.Injective B.subtype := Subtype.val_injective
  change MvPolynomial.pderiv (B.subtype b)
    (MvPolynomial.rename B.subtype (MvPolynomial.map K.subtype f₀)) = _
  rw [MvPolynomial.pderiv_rename hinj, MvPolynomial.pderiv_map]

lemma pderiv_liftPoly_notMem {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) {a : A} (ha : a ∉ B) (f₀ : MvPolynomial B K) :
    MvPolynomial.pderiv a
      (((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) f₀) = 0 := by
  classical
  apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
  intro hmem
  have hsub := MvPolynomial.vars_rename B.subtype (MvPolynomial.map K.subtype f₀) hmem
  rcases Finset.mem_image.mp hsub with ⟨b, _, rfl⟩
  exact ha b.2

lemma coeff_liftPoly_mem {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) (p₀ : MvPolynomial B K) :
    ∀ e : A →₀ ℕ,
    (((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) p₀).coeff e ∈
      K := by
  classical
  induction p₀ using MvPolynomial.induction_on with
  | C c =>
    intro e
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.coeff_C]
    split_ifs
    · exact c.2
    · exact K.zero_mem
  | add u v ihu ihv =>
    intro e
    rw [map_add, MvPolynomial.coeff_add]
    exact K.add_mem (ihu e) (ihv e)
  | mul_X u b ihu =>
    intro e
    simp only [map_mul, RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      MvPolynomial.coeff_mul_X']
    split_ifs
    · exact ihu _
    · exact K.zero_mem

lemma vars_liftPoly_subset {k : Type*} {A : Type*} [Field k] [CommRing A]
    (K : Subfield k) (B : Subring A) (p₀ : MvPolynomial B K) :
    ((((MvPolynomial.rename B.subtype).toRingHom.comp (MvPolynomial.map K.subtype)) p₀).vars :
      Set A) ⊆ (B : Set A) := by
  classical
  intro a ha
  have hsub := MvPolynomial.vars_rename B.subtype (MvPolynomial.map K.subtype p₀) ha
  rcases Finset.mem_image.mp hsub with ⟨b, _, rfl⟩
  exact b.2

lemma exists_countable_formallyEtale_subalgebra
    {k : Type*} {A : Type*} [Field k] [CommRing A] [Algebra k A]
    (hFE : Algebra.FormallyEtale k A) (x₀ : A) :
    ∃ (k₀ : Type) (A₀ : Type) (_ : Field k₀) (_ : CommRing A₀) (_ : Algebra k₀ A₀)
      (ik : k₀ →+* k) (iA : A₀ →+* A) (y₀ : A₀),
      Function.Injective ik ∧ Function.Injective iA ∧
      (∀ c : k₀, iA (algebraMap k₀ A₀ c) = algebraMap k A (ik c)) ∧
      iA y₀ = x₀ ∧ Algebra.FormallyEtale k₀ A₀ := by
  classical
  obtain ⟨hunr, hh1⟩ := (formallyEtale_iff_mvPoly (R := k) (S := A)).mp hFE
  choose gWit hgWit0 hgWitd using hunr
  let LWit : MvPolynomial A k → List (MvPolynomial A k × MvPolynomial A k) := fun f =>
    if h : MvPolynomial.aeval (id : A → A) f = 0 ∧
        ∀ i : A, MvPolynomial.aeval (id : A → A) (MvPolynomial.pderiv i f) = 0 then
      Classical.choose (hh1 f h.1 h.2)
    else []
  let nextStep : Subfield k × Subring A → Subfield k × Subring A := fun KB =>
    let liftKB : MvPolynomial KB.2 KB.1 →+* MvPolynomial A k :=
      (MvPolynomial.rename KB.2.subtype).toRingHom.comp (MvPolynomial.map KB.1.subtype)
    let polys : Set (MvPolynomial A k) :=
      (gWit '' (KB.2 : Set A)) ∪
        ⋃ q ∈ Set.range liftKB, {r : MvPolynomial A k | ∃ p ∈ LWit q, r = p.1 ∨ r = p.2}
    let K' : Subfield k :=
      Subfield.closure ((KB.1 : Set k) ∪ ⋃ p ∈ polys, (p.support.image p.coeff : Set k))
    let B' : Subring A :=
      Subring.closure ((KB.2 : Set A) ∪ (algebraMap k A '' (K' : Set k)) ∪
        ⋃ p ∈ polys, (p.vars : Set A))
    (K', B')
  let Kinit : Subfield k := Subfield.closure (∅ : Set k)
  let Binit : Subring A := Subring.closure ({x₀} ∪ (algebraMap k A '' (Kinit : Set k)))
  let seq : ℕ → Subfield k × Subring A := fun n => nextStep^[n] (Kinit, Binit)
  have hstep_props : ∀ KB : Subfield k × Subring A,
      (KB.1 : Set k).Countable → (KB.2 : Set A).Countable →
      KB.1 ≤ (nextStep KB).1 ∧ KB.2 ≤ (nextStep KB).2 ∧
      ((nextStep KB).1 : Set k).Countable ∧ ((nextStep KB).2 : Set A).Countable ∧
      (∀ c ∈ (nextStep KB).1, algebraMap k A c ∈ (nextStep KB).2) := by
    intro KB hKcnt hBcnt
    have : Countable KB.1 := hKcnt.to_subtype
    have : Countable KB.2 := hBcnt.to_subtype
    have : Countable (MvPolynomial KB.2 KB.1) := countable_mvPolynomial
    let liftKB : MvPolynomial KB.2 KB.1 →+* MvPolynomial A k :=
      (MvPolynomial.rename KB.2.subtype).toRingHom.comp (MvPolynomial.map KB.1.subtype)
    let polys : Set (MvPolynomial A k) :=
      (gWit '' (KB.2 : Set A)) ∪
        ⋃ q ∈ Set.range liftKB, {r : MvPolynomial A k | ∃ p ∈ LWit q, r = p.1 ∨ r = p.2}
    have hpolys_cnt : polys.Countable := by
      refine (hBcnt.image gWit).union ?_
      refine (Set.countable_range liftKB).biUnion fun q _ => ?_
      have hsub : {r : MvPolynomial A k | ∃ p ∈ LWit q, r = p.1 ∨ r = p.2} ⊆
          (((LWit q).map Prod.fst ++ (LWit q).map Prod.snd).toFinset : Set (MvPolynomial A k)) := by
        rintro r ⟨p, hp, rfl | rfl⟩
        · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map]
          exact Or.inl ⟨p, hp, rfl⟩
        · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hp, rfl⟩
      exact (Finset.countable_toSet _).mono hsub
    have hK'_cnt : ((nextStep KB).1 : Set k).Countable := by
      refine countable_subfield_closure _ (hKcnt.union ?_)
      exact hpolys_cnt.biUnion fun p _ => Finset.countable_toSet _
    have hB'_cnt : ((nextStep KB).2 : Set A).Countable := by
      refine countable_subring_closure _ ((hBcnt.union (hK'_cnt.image _)).union ?_)
      exact hpolys_cnt.biUnion fun p _ => Finset.countable_toSet _
    refine ⟨?_, ?_, hK'_cnt, hB'_cnt, ?_⟩
    · intro c hc
      exact Subfield.subset_closure (Or.inl hc)
    · intro a ha
      exact Subring.subset_closure (Or.inl (Or.inl ha))
    · intro c hc
      exact Subring.subset_closure (Or.inl (Or.inr ⟨c, hc, rfl⟩))
  have hseq_cnt_alg : ∀ n : ℕ,
      ((seq n).1 : Set k).Countable ∧ ((seq n).2 : Set A).Countable ∧
      (∀ c ∈ (seq n).1, algebraMap k A c ∈ (seq n).2) := by
    intro n
    induction n with
    | zero =>
      have hK0 : (Kinit : Set k).Countable := countable_subfield_closure _ Set.countable_empty
      have hB0 : (Binit : Set A).Countable :=
        countable_subring_closure _ ((Set.countable_singleton x₀).union (hK0.image _))
      refine ⟨hK0, hB0, fun c hc => Subring.subset_closure (Or.inr ⟨c, hc, rfl⟩)⟩
    | succ n ih =>
      have hp := hstep_props (seq n) ih.1 ih.2.1
      simpa [seq, Function.iterate_succ_apply'] using ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  have hseq_mono1 : ∀ n : ℕ, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq n).2 ≤ (seq (n + 1)).2 := by
    intro n
    have hp := hstep_props (seq n) (hseq_cnt_alg n).1 (hseq_cnt_alg n).2.1
    simpa [seq, Function.iterate_succ_apply'] using ⟨hp.1, hp.2.1⟩
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq m).2 ≤ (seq n).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | step _ ih =>
      exact ⟨ih.1.trans (hseq_mono1 _).1, ih.2.trans (hseq_mono1 _).2⟩
  let Kinf : Subfield k :=
    { carrier := ⋃ n : ℕ, ((seq n).1 : Set k)
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n,
          (seq (max m n)).1.mul_mem ((hseq_mono (le_max_left m n)).1 ha)
            ((hseq_mono (le_max_right m n)).1 hb)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, (seq 0).1.one_mem⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n,
          (seq (max m n)).1.add_mem ((hseq_mono (le_max_left m n)).1 ha)
            ((hseq_mono (le_max_right m n)).1 hb)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (seq 0).1.zero_mem⟩
      neg_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m, (seq m).1.neg_mem ha⟩
      inv_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m, (seq m).1.inv_mem ha⟩ }
  let Binf : Subring A :=
    { carrier := ⋃ n : ℕ, ((seq n).2 : Set A)
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n,
          (seq (max m n)).2.mul_mem ((hseq_mono (le_max_left m n)).2 ha)
            ((hseq_mono (le_max_right m n)).2 hb)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, (seq 0).2.one_mem⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hb⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n,
          (seq (max m n)).2.add_mem ((hseq_mono (le_max_left m n)).2 ha)
            ((hseq_mono (le_max_right m n)).2 hb)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (seq 0).2.zero_mem⟩
      neg_mem' := by
        intro a ha
        obtain ⟨m, ha⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m, (seq m).2.neg_mem ha⟩ }
  have hKBinf : ∀ c : Kinf, algebraMap k A c.1 ∈ Binf := by
    intro c
    obtain ⟨n, hc⟩ := Set.mem_iUnion.mp c.2
    exact Set.mem_iUnion.mpr ⟨n, (hseq_cnt_alg n).2.2 c.1 hc⟩
  letI algInf : Algebra Kinf Binf :=
    (RingHom.codRestrict ((algebraMap k A).comp Kinf.subtype) Binf hKBinf).toAlgebra
  have hFE_inf : Algebra.FormallyEtale Kinf Binf := by
    rw [formallyEtale_iff_mvPoly]
    let liftInf : MvPolynomial Binf Kinf →+* MvPolynomial A k :=
      (MvPolynomial.rename Binf.subtype).toRingHom.comp (MvPolynomial.map Kinf.subtype)
    constructor
    · intro s
      obtain ⟨n, hs⟩ := Set.mem_iUnion.mp s.2
      have hg_in_polys : gWit s.1 ∈
          (let liftKB := (MvPolynomial.rename (seq n).2.subtype).toRingHom.comp
              (MvPolynomial.map (seq n).1.subtype)
           (gWit '' ((seq n).2 : Set A)) ∪
            ⋃ q ∈ Set.range liftKB, {r | ∃ p ∈ LWit q, r = p.1 ∨ r = p.2}) :=
        Or.inl ⟨s.1, hs, rfl⟩
      have hcoeff : ∀ d ∈ (gWit s.1).support, (gWit s.1).coeff d ∈ Kinf := by
        intro d hd
        refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
        simp only [seq, Function.iterate_succ_apply']
        exact Subfield.subset_closure (Or.inr
          (Set.mem_biUnion hg_in_polys (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd))))
      have hvars : ((gWit s.1).vars : Set A) ⊆ (Binf : Set A) := by
        intro a ha
        refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
        simp only [seq, Function.iterate_succ_apply']
        exact Subring.subset_closure (Or.inr (Set.mem_biUnion hg_in_polys ha))
      obtain ⟨g₀, hg₀⟩ := mem_range_liftPoly Kinf Binf (gWit s.1) hcoeff hvars
      refine ⟨g₀, ?_, fun i => ⟨fun his => ?_, fun hne => ?_⟩⟩
      · apply Subtype.val_injective
        rw [← Binf.coe_subtype, ← aeval_liftPoly Kinf Binf hKBinf g₀, hg₀, hgWit0 s.1, map_zero]
      · subst his
        apply Subtype.val_injective
        rw [← Binf.coe_subtype, ← aeval_liftPoly Kinf Binf hKBinf,
          ← pderiv_liftPoly_mem Kinf Binf i g₀, hg₀, (hgWitd i.1 i.1).1 rfl, map_one]
      · apply Subtype.val_injective
        have hneA : (i : A) ≠ (s : A) := fun h => hne (Subtype.ext h)
        rw [← Binf.coe_subtype, ← aeval_liftPoly Kinf Binf hKBinf,
          ← pderiv_liftPoly_mem Kinf Binf i g₀, hg₀, (hgWitd s.1 i.1).2 hneA, map_zero]
    · intro f₀ hf₀0 hf₀d
      let q : MvPolynomial A k := liftInf f₀
      have hq0 : MvPolynomial.aeval (id : A → A) q = 0 := by
        change MvPolynomial.aeval (id : A → A) (liftInf f₀) = 0
        rw [aeval_liftPoly Kinf Binf hKBinf f₀, hf₀0, map_zero]
      have hqd : ∀ a : A, MvPolynomial.aeval (id : A → A) (MvPolynomial.pderiv a q) = 0 := by
        intro a
        by_cases ha : a ∈ Binf
        · change MvPolynomial.aeval (id : A → A)
            (MvPolynomial.pderiv (⟨a, ha⟩ : Binf).1 (liftInf f₀)) = 0
          rw [pderiv_liftPoly_mem Kinf Binf ⟨a, ha⟩ f₀, aeval_liftPoly Kinf Binf hKBinf,
            hf₀d ⟨a, ha⟩, map_zero]
        · rw [pderiv_liftPoly_notMem Kinf Binf ha f₀, map_zero]
      have hcoeff_ex : ∀ d : A →₀ ℕ, ∃ n : ℕ, q.coeff d ∈ (seq n).1 :=
        fun d => Set.mem_iUnion.mp (coeff_liftPoly_mem Kinf Binf f₀ d)
      choose nc hnc using hcoeff_ex
      have hvar_ex : ∀ a : q.vars, ∃ n : ℕ, a.1 ∈ (seq n).2 :=
        fun a => Set.mem_iUnion.mp (vars_liftPoly_subset Kinf Binf f₀ a.2)
      choose nv hnv using hvar_ex
      let N : ℕ := max (q.support.sup nc) (q.vars.attach.sup nv)
      have hq_in_N : q ∈ Set.range
          ((MvPolynomial.rename (seq N).2.subtype).toRingHom.comp
            (MvPolynomial.map (seq N).1.subtype)) := by
        refine mem_range_liftPoly (seq N).1 (seq N).2 q (fun d hd => ?_) (fun a ha => ?_)
        · exact (hseq_mono ((Finset.le_sup hd).trans (le_max_left _ _))).1 (hnc d)
        · exact (hseq_mono ((Finset.le_sup (Finset.mem_attach _ ⟨a, ha⟩)).trans
            (le_max_right _ _))).2 (hnv ⟨a, ha⟩)
      have hLWit_spec : (∀ p ∈ LWit q, MvPolynomial.aeval (id : A → A) p.1 = 0 ∧
            MvPolynomial.aeval (id : A → A) p.2 = 0) ∧
          q = ((LWit q).map fun p => p.1 * p.2).sum := by
        have hcond : MvPolynomial.aeval (id : A → A) q = 0 ∧
            ∀ i : A, MvPolynomial.aeval (id : A → A) (MvPolynomial.pderiv i q) = 0 := ⟨hq0, hqd⟩
        simpa only [LWit, dif_pos hcond] using Classical.choose_spec (hh1 q hq0 hqd)
      have hcomp_lift : ∀ r : MvPolynomial A k,
          (∃ p ∈ LWit q, r = p.1 ∨ r = p.2) → ∃ r₀ : MvPolynomial Binf Kinf, liftInf r₀ = r := by
        intro r hr
        have hr_in_polys : r ∈
            (let liftKB := (MvPolynomial.rename (seq N).2.subtype).toRingHom.comp
                (MvPolynomial.map (seq N).1.subtype)
             (gWit '' ((seq N).2 : Set A)) ∪
              ⋃ q' ∈ Set.range liftKB, {r' | ∃ p ∈ LWit q', r' = p.1 ∨ r' = p.2}) :=
          Or.inr (Set.mem_biUnion hq_in_N hr)
        have hrcoeff : ∀ d ∈ r.support, r.coeff d ∈ Kinf := by
          intro d hd
          refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
          simp only [seq, Function.iterate_succ_apply']
          exact Subfield.subset_closure (Or.inr
            (Set.mem_biUnion hr_in_polys (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd))))
        have hrvars : (r.vars : Set A) ⊆ (Binf : Set A) := by
          intro a ha
          refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
          simp only [seq, Function.iterate_succ_apply']
          exact Subring.subset_closure (Or.inr (Set.mem_biUnion hr_in_polys ha))
        exact mem_range_liftPoly Kinf Binf r hrcoeff hrvars
      have hpair_lift : ∀ p : {x // x ∈ LWit q},
          ∃ p₀ : MvPolynomial Binf Kinf × MvPolynomial Binf Kinf,
            liftInf p₀.1 = p.1.1 ∧ liftInf p₀.2 = p.1.2 := by
        intro p
        obtain ⟨u₀, hu₀⟩ := hcomp_lift p.1.1 ⟨p.1, p.2, Or.inl rfl⟩
        obtain ⟨v₀, hv₀⟩ := hcomp_lift p.1.2 ⟨p.1, p.2, Or.inr rfl⟩
        exact ⟨(u₀, v₀), hu₀, hv₀⟩
      choose pair₀ hpair₀ using hpair_lift
      let L₀ : List (MvPolynomial Binf Kinf × MvPolynomial Binf Kinf) :=
        (LWit q).attach.map pair₀
      refine ⟨L₀, ?_, ?_⟩
      · intro p₀ hp₀
        rcases List.mem_map.mp hp₀ with ⟨p, _, rfl⟩
        have hpA := hLWit_spec.1 p.1 p.2
        constructor <;> apply Subtype.val_injective
        · rw [← Binf.coe_subtype, ← aeval_liftPoly Kinf Binf hKBinf, (hpair₀ p).1, hpA.1, map_zero]
        · rw [← Binf.coe_subtype, ← aeval_liftPoly Kinf Binf hKBinf, (hpair₀ p).2, hpA.2, map_zero]
      · apply liftPoly_injective Kinf Binf
        change q = liftInf ((L₀.map fun p => p.1 * p.2).sum)
        rw [map_list_sum, List.map_map, List.map_map]
        have hmap_eq : ((LWit q).attach.map
            ((liftInf ∘ fun p : MvPolynomial Binf Kinf × MvPolynomial Binf Kinf => p.1 * p.2) ∘
              pair₀)) =
            (LWit q).map (fun p => p.1 * p.2) := by
          have hcongr : ∀ x ∈ (LWit q).attach,
              liftInf ((pair₀ x).1 * (pair₀ x).2) = (fun p : MvPolynomial A k × MvPolynomial A k =>
                p.1 * p.2) x.1 := by
            intro x _
            rw [map_mul, (hpair₀ x).1, (hpair₀ x).2]
          calc
            _ = (LWit q).attach.map ((fun p => p.1 * p.2) ∘ Subtype.val) :=
              List.map_congr_left hcongr
            _ = _ := by rw [← List.map_map, List.attach_map_subtype_val]
        rw [hmap_eq]
        exact hLWit_spec.2
  have hKinf_cnt : (Kinf : Set k).Countable :=
    Set.countable_iUnion fun n => (hseq_cnt_alg n).1
  have hBinf_cnt : (Binf : Set A).Countable :=
    Set.countable_iUnion fun n => (hseq_cnt_alg n).2.1
  have : Countable Kinf := hKinf_cnt.to_subtype
  have : Countable Binf := hBinf_cnt.to_subtype
  letI smK : Small.{0} Kinf := Countable.toSmall Kinf
  letI smB : Small.{0} Binf := Countable.toSmall Binf
  let k₀ : Type := Shrink.{0} Kinf
  let A₀ : Type := Shrink.{0} Binf
  let ek : k₀ ≃ Kinf := (equivShrink.{0} Kinf).symm
  let eA : A₀ ≃ Binf := (equivShrink.{0} Binf).symm
  letI fk₀ : Field k₀ := ek.field
  letI rA₀ : CommRing A₀ := eA.commRing
  let rk : k₀ ≃+* Kinf := ek.ringEquiv
  let rA : A₀ ≃+* Binf := eA.ringEquiv
  letI alg₀ : Algebra k₀ A₀ :=
    (rA.symm.toRingHom.comp ((algebraMap Kinf Binf).comp rk.toRingHom)).toAlgebra
  letI algk₀K : Algebra k₀ Kinf := rk.toRingHom.toAlgebra
  letI algk₀B : Algebra k₀ Binf := ((algebraMap Kinf Binf).comp rk.toRingHom).toAlgebra
  haveI : IsScalarTower k₀ Kinf Binf := IsScalarTower.of_algebraMap_eq' rfl
  have hFE_k₀K : Algebra.FormallyEtale k₀ Kinf :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := rk) (fun _ => rfl))
  have hFE_k₀B : Algebra.FormallyEtale k₀ Binf :=
    Algebra.FormallyEtale.comp k₀ Kinf Binf
  have hFE₀ : Algebra.FormallyEtale k₀ A₀ :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := rA.symm) (fun _ => rfl))
  have hx₀_mem : x₀ ∈ Binf :=
    Set.mem_iUnion.mpr ⟨0, Subring.subset_closure (Or.inl (Set.mem_singleton x₀))⟩
  refine ⟨k₀, A₀, fk₀, rA₀, alg₀, Kinf.subtype.comp rk.toRingHom,
    Binf.subtype.comp rA.toRingHom, rA.symm ⟨x₀, hx₀_mem⟩,
    Kinf.subtype_injective.comp rk.injective, Binf.subtype_injective.comp rA.injective,
    ?_, ?_, hFE₀⟩
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply]
    change (rA (rA.symm (algebraMap Kinf Binf (rk c))) : A) = algebraMap k A (rk c).1
    rw [RingEquiv.apply_symm_apply]
    rfl
  · simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Function.comp_apply, RingEquiv.apply_symm_apply]
    rfl

/- Section 4: Mondal-Mukhopadhyay Theorem 2.8 and assembly of `main` -/

lemma charZero_of_ringHom_injective {R S : Type*} [Semiring R] [Semiring S] [CharZero S]
    (f : R →+* S) : CharZero R :=
  ⟨fun m n h => Nat.cast_injective (R := S) (by rw [← map_natCast f, ← map_natCast f, h])⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_368849.main := by
  classical
  intro h1 h2 k A _ _ _ _ hFE
  have hRedA : IsReduced A := by
    refine ⟨fun x ⟨n, hxn⟩ => ?_⟩
    obtain ⟨k₀, A₀, fk₀, rA₀, alg₀, ik, iA, y₀, _, hiA, _, hy₀, hFE₀⟩ :=
      exists_countable_formallyEtale_subalgebra hFE x
    letI := fk₀; letI := rA₀; letI := alg₀
    have : CharZero k₀ := charZero_of_ringHom_injective ik
    have hRed₀ : IsReduced A₀ := h1 k₀ A₀ hFE₀
    have hy₀_nil : y₀ ^ n = 0 := hiA (by rw [map_pow, hy₀, hxn, map_zero])
    have hy₀_zero : y₀ = 0 := eq_zero_of_pow_eq_zero hy₀_nil
    rw [← hy₀, hy₀_zero, map_zero]
  have hIntA : Algebra.IsIntegral k A := by
    refine ⟨fun x => ?_⟩
    obtain ⟨k₀, A₀, fk₀, rA₀, alg₀, ik, iA, y₀, _, _, hcomm, hy₀, hFE₀⟩ :=
      exists_countable_formallyEtale_subalgebra hFE x
    letI := fk₀; letI := rA₀; letI := alg₀
    have : CharZero k₀ := charZero_of_ringHom_injective ik
    have hUnr₀ : Algebra.FormallyUnramified k₀ A₀ := inferInstance
    obtain ⟨p, hp_monic, hp_eval⟩ := (h2 k₀ A₀ hUnr₀).isIntegral y₀
    refine ⟨p.map ik, hp_monic.map ik, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap k A).comp ik = iA.comp (algebraMap k₀ A₀) := by
      ext c
      exact (hcomm c).symm
    rw [← hy₀, hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  intro s
  let B : Subalgebra k A := Algebra.adjoin k (s : Set A)
  have : IsReduced B := by
    refine ⟨fun b ⟨n, hbn⟩ => Subtype.ext ?_⟩
    have hbA : (b : A) ^ n = 0 := congr_arg Subtype.val hbn
    exact eq_zero_of_pow_eq_zero hbA
  have : Algebra.FiniteType k B := ⟨(Subalgebra.fg_top B).mpr ⟨s, rfl⟩⟩
  have : Algebra.IsIntegral k B :=
    ⟨fun b => (isIntegral_algHom_iff B.val Subtype.val_injective).mp (hIntA.isIntegral b.1)⟩
  haveI : Module.Finite k B := Algebra.IsIntegral.finite
  haveI : Algebra.FinitePresentation k B :=
    (Algebra.FinitePresentation.of_finiteType (R := k) (A := B)).mp inferInstance
  haveI : IsArtinianRing B := IsArtinianRing.of_finite k B
  letI (I : MaximalSpectrum B) : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have hFE_B : Algebra.FormallyEtale k B := by
    rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi B).restrictScalars k),
      Algebra.FormallyEtale.pi_iff]
    exact fun I => Algebra.FormallyEtale.of_isSeparable k (B ⧸ I.asIdeal)
  exact ⟨B, Algebra.subset_adjoin,
    { formallyEtale := hFE_B, finitePresentation := inferInstance }⟩

end OMA.R_mo_368849_R1
