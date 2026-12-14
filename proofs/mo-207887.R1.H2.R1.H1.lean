import OMAReductions.R_mo_207887_R1_H2_R1
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Group
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Group.Torsion

/-!
# Descent from profinite to free metabelian word solutions

For a positive-degree one-variable equation with two coefficients, a solution
in the free profinite group yields a solution in the discrete free metabelian
quotient. Fix the abelianization by finite congruences. On this coset the
word acts affinely on the derived group, a module over the integral group
ring of the abelianization. Every failure of this linear equation survives
in a finite quotient, contradicting the profinite solution.

Credit: @shalunov
-/

namespace WordMetabelian

def ab2 : FreeGroup (Fin 2) →* (Fin 2 → Multiplicative ℤ) :=
  FreeGroup.lift (fun j i => if i = j then Multiplicative.ofAdd 1 else 1)

end WordMetabelian

namespace WordMetabelian

theorem int_dvd_of_zmod_affine_zero {c d v : ℤ}
    (hz : ((c + d * v : ℤ) : ZMod d.natAbs) = 0) : d ∣ c := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [Int.natCast_natAbs, abs_dvd] at h
  simpa using dvd_sub h (dvd_mul_right d v)

theorem int_exists_affine_zero {c d : ℤ} (h : d ∣ c) : ∃ u : ℤ, c + d * u = 0 := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨-k, by ring⟩

theorem int_sub_eq_mul_of_zmod_affine_zero {c d u v : ℤ} {e : ℕ} (hd : 0 < d)
    (hz : ((c + d * v : ℤ) : ZMod (d.natAbs * e)) = 0) (hu : c + d*u = 0) :
    ∃ k : ℤ, v-u = (e : ℤ)*k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hd] at hk
  refine ⟨k, mul_left_cancel₀ hd.ne' ?_⟩
  calc
    d * (v - u) = (c + d*v) - (c + d*u) := by ring
    _ = d * ((e : ℤ)*k) := by rw [hu, hk, sub_zero, mul_assoc]

end WordMetabelian

namespace WordMetabelian
open Classical
noncomputable section

def wordEval {K : Type} [Group K] (w : FreeGroup (Fin 3)) (a b t : K) : K :=
  FreeGroup.lift ![a,b,t] w

private abbrev F := FreeGroup (Fin 2)
private abbrev a : F := FreeGroup.of 0
private abbrev b : F := FreeGroup.of 1

theorem map_word {G K : Type} [Group G] [Group K] (f : G →* K)
    (w : FreeGroup (Fin 3)) (x y z : G) :
    f (wordEval w x y z) = wordEval w (f x) (f y) (f z) := by
  have eq : f.comp (FreeGroup.lift ![x,y,z]) = FreeGroup.lift ![f x,f y,f z] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp
  exact DFunLike.congr_fun eq w

private theorem finite_root {w : FreeGroup (Fin 3)}
    (loc : ∀ (K : Type) [Group K] [Finite K], ∀ x y : K, ∃ z : K, wordEval w x y z = 1)
    {K : Type} [Group K] [Finite K] (f : F →* K) : ∃ t : F, f (wordEval w a b t) = 1 := by
  obtain ⟨z, hz⟩ := loc f.range (f.rangeRestrict a) (f.rangeRestrict b)
  obtain ⟨t,rfl⟩ := f.rangeRestrict_surjective z
  refine ⟨t, ?_⟩
  rw [← map_word] at hz
  exact congrArg Subtype.val hz

private def base (u : Fin 2 → ℤ) : F := a ^ u 0 * b ^ u 1

private theorem base_coord (u : Fin 2 → ℤ) (i : Fin 2) :
    (ab2 (base u) i).toAdd = u i := by
  fin_cases i <;> simp [base, ab2, a, b, Pi.mul_apply, Pi.pow_apply]

private theorem affine (w : FreeGroup (Fin 3)) (t : F) (i : Fin 2) :
    (ab2 (wordEval w a b t) i).toAdd = (ab2 (wordEval w a b 1) i).toAdd +
      (wordEval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd * (ab2 t i).toAdd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [wordEval]
  | of j => fin_cases j <;> simp [wordEval]
  | inv_of j => fin_cases j <;> simp [wordEval]
  | mul x y hx hy =>
    simp only [wordEval, map_mul, Pi.mul_apply, toAdd_mul] at hx hy ⊢
    rw [hx, hy]
    ring

private def modAb (N : ℕ) : F →* (Fin 2 → Multiplicative (ZMod N)) where
  toFun t i := Multiplicative.ofAdd ((ab2 t i).toAdd : ZMod N)
  map_one' := by funext i; simp
  map_mul' x y := by
    funext i
    change Multiplicative.ofAdd (((ab2 (x*y) i).toAdd : ℤ) : ZMod N) =
      Multiplicative.ofAdd (((ab2 x i).toAdd : ℤ) : ZMod N) * Multiplicative.ofAdd (((ab2 y i).toAdd : ℤ) : ZMod N)
    simp [map_mul, ofAdd_add]

private theorem modAb_zero {N : ℕ} {t : F} (ht : modAb N t = 1) (i : Fin 2) :
    ((ab2 t i).toAdd : ZMod N) = 0 :=
  congrArg (fun (p : Fin 2 → Multiplicative (ZMod N)) => (p i).toAdd) ht

/-- A positive-degree equation soluble in every finite group admits a fixed
abelianization for its solutions in all two-generated finite images. -/
theorem fixed_coset (w : FreeGroup (Fin 3))
    (pos : 0 < (wordEval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd)
    (loc : ∀ (K : Type) [Group K] [Finite K], ∀ a b : K, ∃ z : K, wordEval w a b z = 1) :
    ∃ s : FreeGroup (Fin 2), ab2 (wordEval w (FreeGroup.of 0) (FreeGroup.of 1) s) = 1 ∧
      ∀ (K : Type) [Group K] [Finite K] (f : FreeGroup (Fin 2) →* K), ∃ t,
        ab2 t = ab2 s ∧ f (wordEval w (FreeGroup.of 0) (FreeGroup.of 1) t) = 1 := by
  classical
  let d := (wordEval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd
  let c (i : Fin 2) := (ab2 (wordEval w a b 1) i).toAdd
  have hd : 0 < d := pos
  have hdN : d.natAbs ≠ 0 := by simpa using ne_of_gt hd
  let : NeZero d.natAbs := ⟨hdN⟩
  obtain ⟨t0,h0⟩ := finite_root loc (modAb d.natAbs)
  have coord0 (i : Fin 2) : ∃ u : ℤ, c i + d * u = 0 := by
    have h := modAb_zero h0 i
    rw [affine] at h
    exact int_exists_affine_zero (int_dvd_of_zmod_affine_zero h)
  choose u hu using coord0
  refine ⟨base u, ?_, ?_⟩
  · funext i
    apply Multiplicative.ext
    change (ab2 (wordEval w a b (base u)) i).toAdd = 0
    rw [affine, base_coord]
    exact hu i
  · intro K _ _ f
    let N := Nat.card K
    have hN : N ≠ 0 := ne_of_gt Nat.card_pos
    let : NeZero (d.natAbs * N) := ⟨mul_ne_zero hdN hN⟩
    obtain ⟨t, ht⟩ := finite_root loc (f.prod (modAb (d.natAbs * N)))
    have hK : f (wordEval w a b t) = 1 := congrArg Prod.fst ht
    have hmod : modAb (d.natAbs * N) (wordEval w a b t) = 1 := congrArg Prod.snd ht
    have hc (i : Fin 2) : ∃ k : ℤ, (ab2 t i).toAdd - u i = (N : ℤ) * k := by
      have h := modAb_zero hmod i
      rw [affine] at h
      exact int_sub_eq_mul_of_zmod_affine_zero hd h (hu i)
    choose k hk using hc
    let v (i : Fin 2) := -((N : ℤ) * k i)
    have powOne (x : K) (i : Fin 2) : x ^ (v i) = 1 := by
      dsimp [v, N]
      rw [zpow_neg, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, inv_one]
    have unchanged : f (base v) = 1 := by simp [base, powOne]
    refine ⟨t * base v, ?_, ?_⟩
    · funext i
      apply Multiplicative.ext
      simp only [map_mul, Pi.mul_apply, toAdd_mul, base_coord]
      dsimp [v]
      have hi := hk i
      omega
    · rw [map_word, map_mul, unchanged, mul_one, ← map_word, hK]

end
end WordMetabelian

namespace WordMetabelian

/-- The exponent sums identify precisely the commutator subgroup. -/
theorem ab2_ker : ab2.ker = commutator (FreeGroup (Fin 2)) := by
  let gen (i : Fin 2) : Abelianization (FreeGroup (Fin 2)) := Abelianization.of (FreeGroup.of i)
  let back : (Fin 2 → Multiplicative ℤ) →* Abelianization (FreeGroup (Fin 2)) :=
    { toFun := fun v => gen 0 ^ (v 0).toAdd * gen 1 ^ (v 1).toAdd
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, mul_mul_mul_comm] }
  have comp : back.comp ab2 = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [back, gen, ab2]
  refine le_antisymm ?_ (Abelianization.commutator_subset_ker ab2)
  rw [← Abelianization.ker_of, ← comp]
  intro x hx
  change back (ab2 x) = 1
  rw [show ab2 x = 1 from hx, map_one]

/-- Coordinates descend through every quotient by a subgroup of the derived group. -/
def quotAb2 (N : Subgroup (FreeGroup (Fin 2))) [N.Normal]
    (hN : N ≤ commutator (FreeGroup (Fin 2))) :
    (FreeGroup (Fin 2) ⧸ N) →* (Fin 2 → Multiplicative ℤ) :=
  QuotientGroup.lift N ab2 (hN.trans (Abelianization.commutator_subset_ker _))

@[simp] theorem quotAb2_mk (N : Subgroup (FreeGroup (Fin 2))) [N.Normal]
    (hN : N ≤ commutator (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) :
    quotAb2 N hN (QuotientGroup.mk' N x) = ab2 x := rfl

theorem quotAb2_ker (N : Subgroup (FreeGroup (Fin 2))) [N.Normal]
    (hN : N ≤ commutator (FreeGroup (Fin 2))) :
    (quotAb2 N hN).ker = commutator (FreeGroup (Fin 2) ⧸ N) := by
  rw [quotAb2, QuotientGroup.ker_lift, ab2_ker, map_commutator_eq, QuotientGroup.range_mk']
  rfl

end WordMetabelian

namespace WordMetabelian

/-- Killing the second derived subgroup makes the commutator subgroup abelian. -/
theorem derived_quotient_commutes (F : Type*) [Group F] :
    IsMulCommutative (commutator (F ⧸ derivedSeries F 2)) := by
  let N := derivedSeries F 2
  let G := F ⧸ N
  let π := QuotientGroup.mk' N
  have killed : N.map π = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    exact (QuotientGroup.ker_mk' N).ge
  have second : derivedSeries G 2 = ⊥ :=
    (map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2).symm.trans killed
  apply (commutator_eq_bot_iff _).mp
  have h : (commutator (commutator G)).map (commutator G).subtype = ⊥ :=
    (commutator G).map_subtype_commutator.trans second
  simpa only [Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] using h

/-- The images of the two free generators generate any quotient of the rank-two free group. -/
theorem two_generate {G : Type*} [Group G] (π : FreeGroup (Fin 2) →* G)
    (hπ : Function.Surjective π) :
    Subgroup.closure ({π (FreeGroup.of 0), π (FreeGroup.of 1)} : Set G) = ⊤ := by
  have him : π '' Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) =
      ({π (FreeGroup.of 0), π (FreeGroup.of 1)} : Set G) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> simp
    · rintro (h | h)
      · exact ⟨_, ⟨0,rfl⟩, h.symm⟩
      · exact ⟨_, ⟨1,rfl⟩, h.symm⟩
  rw [← him, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
    Subgroup.map_top_of_surjective π hπ]

end WordMetabelian

namespace WordMetabelian

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    have hu := (Ideal.mem_jacobson_bot.mp hx) x
    rcases Int.isUnit_iff.mp hu with e | e <;> simp only [Submodule.mem_bot]
    · exact mul_self_eq_zero.mp (by linarith)
    · nlinarith [sq_nonneg x]
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- Closed points of an affine scheme of finite type over the integers have finite residue fields. -/
theorem finite_residue {R : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    (p : Ideal R) [p.IsMaximal] : Finite (R ⧸ p) := by
  classical
  let K := R ⧸ p
  letI : Field K := Ideal.Quotient.field p
  haveI : Algebra.FiniteType ℤ K := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ R) inferInstance
  have := int_jacobson
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  let I : Ideal K := ⊥
  let J := I.under ℤ
  have hJ : J.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal I
  haveI : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient (Ring.ne_bot_of_isMaximal_of_not_isField hJ Int.not_isField)
  haveI : Module.Finite (ℤ ⧸ J) (K ⧸ I) := Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : Finite (K ⧸ I) := Module.finite_of_finite (ℤ ⧸ J)
  exact Finite.of_equiv (K ⧸ I) (RingEquiv.quotientBot K).toEquiv

/-- Every nonzero element of a finite module over a finitely generated commutative ring
survives in a finite module quotient. -/
theorem separate_module {R M : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : M) (hx : x ≠ 0) :
    ∃ N : Submodule R M, x ∉ N ∧ Finite (M ⧸ N) := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let A := (⊥ : Submodule R M).colon {x}
  have proper : A ≠ ⊤ := by
    intro h
    have hx' : (1 : R) ∈ A := h ▸ Submodule.mem_top
    exact hx (by simpa [A, Submodule.mem_colon_singleton] using hx')
  obtain ⟨p, hmax, hap⟩ := Ideal.exists_le_maximal A proper
  haveI := hmax
  have hex : ∃ n : ℕ, x ∉ p ^ n • (⊤ : Submodule R M) := by
    by_contra! h
    obtain ⟨r, hr⟩ := (p.mem_iInf_smul_pow_eq_bot_iff x).mp (by simpa only [Submodule.mem_iInf] using h)
    have ha : (1 - (r : R)) ∈ A := by
      simpa [A, Submodule.mem_colon_singleton, sub_smul, hr]
    exact p.one_notMem (by simpa using p.add_mem (hap ha) r.property)
  obtain ⟨n, hn⟩ := hex
  haveI : Finite (R ⧸ p) := finite_residue p
  haveI : Finite (R ⧸ p ^ n) := p.finite_quotient_pow (IsNoetherian.noetherian _) n
  exact ⟨_, hn, Submodule.finite_quotient_smul (I := p ^ n) (N := (⊤ : Submodule R M)) (IsNoetherian.noetherian _)⟩

/-- A submodule of a finite module over an affine integer algebra is closed
for the topology defined by all the finite module quotients. -/
theorem separate_submodule {R M : Type*} [CommRing R] [Algebra.FiniteType ℤ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (L : Submodule R M) (x : M) (hx : x ∉ L) :
    ∃ N : Submodule R M, L ≤ N ∧ x ∉ N ∧ Finite (M ⧸ N) := by
  obtain ⟨T, ht, hfin⟩ := separate_module (R:=R) (M:=M ⧸ L) (L.mkQ x) (fun he => hx ((Submodule.Quotient.mk_eq_zero L).mp he))
  let f := T.mkQ.comp L.mkQ
  refine ⟨f.ker, ?_, ?_, ?_⟩
  · intro y hy
    change T.mkQ (L.mkQ y) = 0
    rw [show L.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hy, map_zero]
  · intro h
    exact ht ((Submodule.Quotient.mk_eq_zero T).mp h)
  · exact Finite.of_injective f.quotKerEquivRange f.quotKerEquivRange.injective

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative commutatorElement
open MonoidAlgebra

variable {G : Type*} [Group G] [IsMulCommutative (commutator G)]

/-- Conjugation on the derived group of a metabelian group factors through its abelianization. -/
def conjugationRep : Representation ℤ (Abelianization G) (Additive (commutator G)) :=
  let C := commutator G
  let f : G →* MulAut C := MulAut.conjNormal
  let u : Abelianization G →* MulAut C := QuotientGroup.lift C f (by
    intro g hg
    let c : C := ⟨g, hg⟩
    change (MulAut.conjNormal (H:=C) (c : G)) = (1 : MulAut C)
    rw [MulAut.conjNormal_val]
    apply MulEquiv.ext
    intro m
    change c * m * c⁻¹ = m
    simp [mul_comm c m, mul_assoc])
  letI : MulDistribMulAction (Abelianization G) C := MulDistribMulAction.compHom C u
  Representation.ofMulDistribMulAction (Abelianization G) C

/-- Regard an element of the derived subgroup as an element of its conjugation module. -/
def asVector (c : commutator G) : (conjugationRep (G:=G)).asModule :=
  (conjugationRep (G:=G)).asModuleEquiv.symm (Additive.ofMul c)

theorem vector_conj (g : G) (c : commutator G) :
    asVector (MulAut.conjNormal g c) =
      MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) • asVector c :=
  (conjugationRep (G:=G)).asModuleEquiv_symm_map_rho (Abelianization.of g) (Additive.ofMul c)

/-- Deducing a normal subgroup from a conjugation-stable subgroup. -/
def fromSubmodule (L : Submodule (MonoidAlgebra ℤ (Abelianization G))
    (conjugationRep (G := G)).asModule) : Subgroup G where
  carrier := {g | ∃ c : commutator G, (c : G) = g ∧ asVector c ∈ L}
  one_mem' := ⟨1, rfl, L.zero_mem⟩
  mul_mem' := by
    rintro a b ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
    exact ⟨c*d, rfl, L.add_mem hc hd⟩
  inv_mem' := by
    rintro a ⟨c, rfl, hc⟩
    exact ⟨c⁻¹, rfl, L.neg_mem hc⟩

instance fromSubmodule_normal (L : Submodule (MonoidAlgebra ℤ (Abelianization G))
    (conjugationRep (G := G)).asModule) : (fromSubmodule L).Normal where
  conj_mem := by
    rintro a ⟨c, rfl, hc⟩ g
    refine ⟨MulAut.conjNormal g c, rfl, ?_⟩
    rw [vector_conj]
    exact L.smul_mem _ hc

theorem fromSubmodule_iff (L : Submodule (MonoidAlgebra ℤ (Abelianization G))
    (conjugationRep (G := G)).asModule) (c : commutator G) :
    (c : G) ∈ fromSubmodule L ↔ asVector c ∈ L := by
  constructor
  · rintro ⟨d, hd, hL⟩
    exact (Subtype.ext hd : d = c) ▸ hL
  · exact fun hc => ⟨c, rfl, hc⟩

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative commutatorElement

theorem derived_le_of_pair {G : Type*} [Group G] (a b : G)
    (gen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (N : Subgroup G) [N.Normal] (hc : ⁅a,b⁆ ∈ N) : commutator G ≤ N := by
  let f := QuotientGroup.mk' N
  have gc : Subgroup.closure ({f a, f b} : Set (G ⧸ N)) = ⊤ := by
    have e := MonoidHom.map_closure f ({a,b} : Set G)
    simpa only [Set.image_insert_eq, Set.image_singleton, gen,
      Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective N)] using e.symm
  have eq : f a * f b = f b * f a := by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 hc
  have hab := Subgroup.isMulCommutative_closure
    (G := G ⧸ N) (k := {f a, f b}) (by
      intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact eq | exact eq.symm)
  rw [gc] at hab
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
  refine ⟨⟨fun x y => ?_⟩⟩
  exact congrArg Subtype.val (mul_comm' (⟨x, Subgroup.mem_top _⟩ : (⊤ : Subgroup (G ⧸ N)))
    ⟨y, Subgroup.mem_top _⟩)

theorem conjugationModule_finite {G : Type*} [Group G] [IsMulCommutative (commutator G)]
    (a b : G) (gen : Subgroup.closure ({a,b} : Set G) = ⊤) :
    Module.Finite (MonoidAlgebra ℤ (Abelianization G)) (conjugationRep (G:=G)).asModule := by
  classical
  let C := commutator G
  let c : C := ⟨⁅a,b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  let S := Submodule.span (MonoidAlgebra ℤ (Abelianization G)) {asVector c}
  have h : (c : G) ∈ fromSubmodule S :=
    (fromSubmodule_iff S c).2 (Submodule.mem_span_singleton_self _)
  have total := derived_le_of_pair a b gen (fromSubmodule S) h
  have Sfull : S = ⊤ := by
    apply top_unique
    intro v _
    let d := ((conjugationRep (G:=G)).asModuleEquiv v).toMul
    have hd := (fromSubmodule_iff S d).1 (total d.property)
    simpa [asVector, d] using hd
  exact ⟨Sfull ▸ Submodule.fg_span_singleton _⟩

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative

variable {G : Type*} [Group G] [IsMulCommutative (commutator G)]

/-- Embed the derived module back into the ambient group. -/
def fromVector (v : (conjugationRep (G:=G)).asModule) : G :=
  ((conjugationRep (G:=G)).asModuleEquiv v).toMul.val

@[simp] theorem fromVector_asVector (c : commutator G) : fromVector (asVector c) = c :=
  rfl

@[simp] theorem fromVector_zero : fromVector (0 : (conjugationRep (G:=G)).asModule) = 1 :=
  rfl

@[simp] theorem fromVector_add (u v : (conjugationRep (G:=G)).asModule) :
    fromVector (u + v) = fromVector u * fromVector v := rfl

@[simp] theorem fromVector_neg (u : (conjugationRep (G:=G)).asModule) :
    fromVector (-u) = (fromVector u)⁻¹ := rfl

theorem fromVector_action (g : G) (u : (conjugationRep (G:=G)).asModule) :
    fromVector (MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) • u) =
      g * fromVector u * g⁻¹ := by
  let c := ((conjugationRep (G:=G)).asModuleEquiv u).toMul
  change fromVector (MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) • asVector c) = _
  rw [← vector_conj, fromVector_asVector, MulAut.conjNormal_apply]
  rfl

/-- On any fixed abelianization coset, the error in a one-variable word is multiplication
by a single group-ring scalar on the derived module. -/
theorem word_scalar (a b s : G) (w : FreeGroup (Fin 3)) :
    ∃ P : MonoidAlgebra ℤ (Abelianization G),
      ∀ u : (conjugationRep (G:=G)).asModule,
        FreeGroup.lift ![a,b,fromVector u*s] w =
          fromVector (P • u) * FreeGroup.lift ![a,b,s] w := by
  let V := (conjugationRep (G:=G)).asModule
  let R := MonoidAlgebra ℤ (Abelianization G)
  let ev := fun (t : G) => FreeGroup.lift ![a,b,t]
  have generator (i : Fin 3) : ∃ P : R, ∀ u : V,
      ev (fromVector u*s) (FreeGroup.of i) = fromVector (P • u) * ev s (FreeGroup.of i) := by
    fin_cases i
    · exact ⟨0, fun u => by simp [ev]⟩
    · exact ⟨0, fun u => by simp [ev]⟩
    · exact ⟨1, fun u => by simp [ev]⟩
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun u => by simp⟩
  | of x => exact generator x
  | inv_of x =>
    obtain ⟨P, hp⟩ := generator x
    let g := (ev s (FreeGroup.of x))⁻¹
    refine ⟨-(MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g) * P), ?_⟩
    intro u
    change ev _ (FreeGroup.of x)⁻¹ = _ * ev s (FreeGroup.of x)⁻¹
    rw [map_inv (ev (fromVector u * s)) (FreeGroup.of x), map_inv (ev s) (FreeGroup.of x),
      hp, neg_smul, mul_smul, fromVector_neg, fromVector_action g (P • u)]
    dsimp [g]
    group
  | mul v w hv hw =>
    obtain ⟨P, hp⟩ := hv
    obtain ⟨Q, hq⟩ := hw
    let g := ev s v
    refine ⟨P + MonoidAlgebra.of ℤ (Abelianization G) (Abelianization.of g)*Q, ?_⟩
    intro u
    rw [map_mul, map_mul, hp, hq, add_smul, mul_smul, fromVector_add, fromVector_action]
    dsimp [g, ev]
    group

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative

/-- A finite subgroup which is the kernel of a homomorphism from a finitely
generated group to a torsion-free abelian group embeds in a finite quotient. -/
theorem finite_kernel_separate {H A : Type} [Group H] [Group.FG H] [CommGroup A]
    [IsMulTorsionFree A] (χ : H →* A) [Finite χ.ker] (c : H) (hc : c ≠ 1)
    (hk : χ c = 1) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : H →* K), f c ≠ 1 := by
  classical
  have he (g : commutatorSet H) : g.val ∈ χ.ker := by
    obtain ⟨x,y,hxy⟩ := mem_commutatorSet_iff.mp g.property
    rw [← hxy, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  letI : Finite (commutatorSet H) := Finite.of_injective (fun g : commutatorSet H =>
    (⟨g.val, he g⟩ : χ.ker)) (fun x y h => Subtype.ext (congrArg (fun z : χ.ker => z.val) h))
  let Z := Subgroup.center H
  let N := Nat.card χ.ker
  have hN : N ≠ 0 := Nat.card_pos.ne'
  let U : Subgroup Z := (powMonoidHom (α := Z) N).range
  let V := U.map Z.subtype
  letI : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg Z hN
  letI : V.FiniteIndex := by
    constructor
    change (U.map Z.subtype).index ≠ 0
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have avoid : c ∉ V := by
    rintro ⟨z, ⟨y, hy⟩, hz⟩
    have eq : (y.val : H) ^ N = c := (congrArg Subtype.val hy).trans hz
    have hyker : χ y.val = 1 := (pow_eq_one_iff_left hN).mp (by rw [← map_pow, eq, hk])
    have trivial_power : (⟨y.val,hyker⟩ : χ.ker) ^ N = 1 := pow_card_eq_one'
    exact hc (eq.symm.trans (congrArg Subtype.val trivial_power))
  refine ⟨H ⧸ V.normalCore, inferInstance, inferInstance, QuotientGroup.mk' V.normalCore, ?_⟩
  intro hc'
  exact avoid (V.normalCore_le ((QuotientGroup.eq_one_iff c).mp hc'))

theorem finite_by_ab2_separate {H : Type} [Group H] (a b : H)
    (generated : Subgroup.closure ({a,b} : Set H) = ⊤)
    (χ : H →* (Fin 2 → Multiplicative ℤ)) [Finite χ.ker]
    (c : H) (hc : c ≠ 1) (hk : χ c = 1) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : H →* K), f c ≠ 1 := by
  letI : Group.FG H := Group.fg_iff.mpr ⟨{a,b}, generated, (Set.finite_singleton b).insert a⟩
  exact finite_kernel_separate χ c hc hk

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative

variable {G : Type} [Group G] [IsMulCommutative (commutator G)]

private theorem finite_image_from_derived
    (S : Submodule (MonoidAlgebra ℤ (Abelianization G)) (conjugationRep (G:=G)).asModule)
    [Finite ((conjugationRep (G:=G)).asModule ⧸ S)] :
    Finite ((commutator G).map (QuotientGroup.mk' (fromSubmodule S))) := by
  let C := commutator G
  let V := (conjugationRep (G:=G)).asModule
  let q := QuotientGroup.mk' (fromSubmodule S)
  let T := C.map q
  let f : C →* Multiplicative (V ⧸ S) :=
    { toFun := fun c => Multiplicative.ofAdd (S.mkQ (asVector c))
      map_one' := map_zero S.mkQ
      map_mul' := fun c d => map_add S.mkQ (asVector c) (asVector d) }
  let g : C →* T := q.subgroupMap C
  have leker : f.ker ≤ g.ker := by
    intro c h
    apply Subtype.ext
    change q (c : G) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (fromSubmodule_iff S c).mpr
    change (Submodule.Quotient.mk (asVector c) : V ⧸ S) = 0 at h
    simpa only [Submodule.Quotient.mk_eq_zero] using h
  let l := QuotientGroup.lift f.ker g leker
  have hl : Function.Surjective l := by
    rintro ⟨_, c, hc, rfl⟩
    exact ⟨QuotientGroup.mk (⟨c,hc⟩ : C), rfl⟩
  exact Finite.of_surjective l hl

/-- Every coset disjoint from an invariant submodule of the derived module in a two-generator
metabelian group with torsion-free abelianization can be separated by a finite group quotient. -/
theorem separate_derived_coset (a b : G) (generated : Subgroup.closure ({a,b} : Set G) = ⊤)
    (χ : G →* (Fin 2 → Multiplicative ℤ)) (hχ : χ.ker = commutator G)
    (L : Submodule (MonoidAlgebra ℤ (Abelianization G)) (conjugationRep (G:=G)).asModule)
    (c : commutator G) (hc : asVector c ∉ L) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : G →* K),
      f c.val ≠ 1 ∧ ∀ v ∈ L, f (fromVector v) = 1 := by
  classical
  haveI : Group.FG G := Group.fg_iff.mpr ⟨{a,b}, generated, (Set.finite_singleton b).insert a⟩
  haveI : Group.FG (Abelianization G) := Group.fg_of_surjective (f := Abelianization.of)
    (QuotientGroup.mk'_surjective _)
  haveI : @Algebra.FiniteType ℤ (MonoidAlgebra ℤ (Abelianization G)) _ _
      (Ring.toIntAlgebra _) := by
    convert! (MonoidAlgebra.finiteType_of_fg (R := ℤ) (M := Abelianization G)) using 1
  haveI := conjugationModule_finite a b generated
  obtain ⟨S, incl, outside, hfin⟩ := separate_submodule L (asVector c) hc
  let N := fromSubmodule S
  let q := QuotientGroup.mk' N
  have leker : N ≤ χ.ker := by
    rintro x ⟨t, rfl, _⟩
    rw [hχ]
    exact t.property
  let ψ := QuotientGroup.lift N χ leker
  have kerψ : ψ.ker = (commutator G).map q := by
    rw [QuotientGroup.ker_lift, hχ]
  haveI : Finite ψ.ker := kerψ ▸ finite_image_from_derived S
  have hgen : Subgroup.closure ({q a,q b} : Set (G ⧸ N)) = ⊤ := by
    have e := MonoidHom.map_closure q ({a,b} : Set G)
    simpa only [Set.image_insert_eq, Set.image_singleton, generated,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)] using e.symm
  have hqc : q c ≠ 1 := by
    intro h
    exact outside ((fromSubmodule_iff S c).mp ((QuotientGroup.eq_one_iff _).mp h))
  have hk : ψ (q c) = 1 := by
    change χ c = 1
    show c.val ∈ χ.ker
    rw [hχ]
    exact c.property
  obtain ⟨K, grp, fin, f, hf⟩ := finite_by_ab2_separate (q a) (q b) hgen ψ (q c) hqc hk
  refine ⟨K, grp, fin, f.comp q, hf, ?_⟩
  intro v hv
  let t := ((conjugationRep (G:=G)).asModuleEquiv v).toMul
  have ht : t.val ∈ N := (fromSubmodule_iff S t).2 (by simpa [t, asVector] using incl hv)
  have eq : q t.val = 1 := (QuotientGroup.eq_one_iff _).mpr ht
  change f (q t.val) = 1
  rw [eq, map_one]

end WordMetabelian

namespace WordMetabelian
open scoped IsMulCommutative

/-- A positive-degree equation satisfied in every finite group has a discrete
root in the free metabelian group on its two coefficients. -/
theorem discrete_metabelian_root (w : FreeGroup (Fin 3))
    (pos : 0 < (wordEval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd)
    (loc : ∀ (K : Type) [Group K] [Finite K], ∀ a b : K, ∃ z : K, wordEval w a b z = 1) :
    let F := FreeGroup (Fin 2)
    let π := QuotientGroup.mk' (derivedSeries F 2)
    ∃ t : F, wordEval w (π (FreeGroup.of 0)) (π (FreeGroup.of 1)) (π t) = 1 := by
  classical
  let F := FreeGroup (Fin 2)
  let N := derivedSeries F 2
  let G := F ⧸ N
  let π : F →* G := QuotientGroup.mk' N
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  have hN : N ≤ commutator F := (derivedSeries_antitone F (show 1 ≤ 2 by decide))
  let χ : G →* (Fin 2 → Multiplicative ℤ) := quotAb2 N hN
  have hχ : χ.ker = commutator G := quotAb2_ker N hN
  letI : IsMulCommutative (commutator G) := derived_quotient_commutes F
  let R := MonoidAlgebra ℤ (Abelianization G)
  let V := (conjugationRep (G:=G)).asModule
  obtain ⟨s,hs,localRoot⟩ := fixed_coset w pos loc
  let z := wordEval w (π a) (π b) (π s)
  have hz : z ∈ commutator G := by
    rw [← hχ]
    change χ (wordEval w (π a) (π b) (π s)) = 1
    rw [← map_word π]
    exact hs
  let c : commutator G := ⟨z,hz⟩
  obtain ⟨P,lin⟩ := word_scalar (π a) (π b) (π s) w
  let T : V →ₗ[R] V := P • LinearMap.id
  let L := LinearMap.range T
  have inL : asVector c ∈ L := by
    by_contra h
    obtain ⟨K, gK, finK, f, hc, hL⟩ :=
      separate_derived_coset (π a) (π b) (two_generate π (QuotientGroup.mk'_surjective N))
        χ hχ L c h
    obtain ⟨t, hts, good⟩ := localRoot K (f.comp π)
    let d := π t * (π s)⁻¹
    have hd : d ∈ commutator G := by
      rw [← hχ]
      change χ (π t * (π s)⁻¹) = 1
      rw [map_mul, map_inv]
      change ab2 t * (ab2 s)⁻¹ = 1
      rw [hts, mul_inv_cancel]
    let u : V := asVector (⟨d,hd⟩ : commutator G)
    have ht : fromVector u * π s = π t := by
      change (π t * (π s)⁻¹) * π s = π t
      simp
    have killed : f (fromVector (P • u)) = 1 := hL (T u) ⟨u,rfl⟩
    have eq := congrArg f (lin u)
    change f (wordEval w (π a) (π b) (fromVector u * π s)) = f (fromVector (P • u) * z) at eq
    rw [ht, ← map_word π, map_mul, killed, one_mul] at eq
    exact hc (eq.symm.trans good)
  obtain ⟨v,hv⟩ := inL
  have hval : P • v = asVector c := hv
  obtain ⟨t,ht⟩ := QuotientGroup.mk'_surjective N (fromVector (-v) * π s)
  refine ⟨t, ?_⟩
  change wordEval w (π a) (π b) (π t) = 1
  rw [show π t = fromVector (-v) * π s from ht]
  change FreeGroup.lift ![π a,π b,fromVector (-v) * π s] w = 1
  rw [lin, smul_neg, hval, fromVector_neg, fromVector_asVector]
  exact inv_mul_cancel _

end WordMetabelian

theorem OMA.solution : OMA.R_mo_207887_R1_H2_R1.H1 := by
  intro w hpos hprof
  exact WordMetabelian.discrete_metabelian_root w hpos ((WordProfinite.free_pair w).mpr hprof)
