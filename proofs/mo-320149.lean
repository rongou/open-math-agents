import OMAStatements.S_mo_320149
import Mathlib.RingTheory.NoetherNormalization

namespace OMA.Mo320149

open S_mo_320149 (HasExactlyTwoIdempotents)
open Polynomial

universe u

private theorem domain_idempotents (A : Type*) [CommRing A] [IsDomain A] :
    HasExactlyTwoIdempotents A :=
  ⟨zero_ne_one, fun _ h ↦ IsIdempotentElem.iff_eq_zero_or_one.mp h⟩

private theorem polynomial_dim : ringKrullDim (Polynomial ℂ) = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

private def CurveConn {A : Type u} [CommRing A] [Algebra ℂ A]
    (f g : A →ₐ[ℂ] ℂ) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra ℂ C),
    Algebra.FiniteType ℂ C ∧ HasExactlyTwoIdempotents C ∧ ringKrullDim C = 1 ∧
      ∃ (c : A →ₐ[ℂ] C) (f' g' : C →ₐ[ℂ] ℂ), f'.comp c = f ∧ g'.comp c = g

private theorem CurveConn.pullback {A B : Type u} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) {f g : B →ₐ[ℂ] ℂ}
    (h : CurveConn f g) : CurveConn (f.comp φ) (g.comp φ) := by
  obtain ⟨C, _, _, hft, hc, hd, c, f', g', rfl, rfl⟩ := h
  exact ⟨C, _, _, hft, hc, hd, c.comp φ, f', g', rfl, rfl⟩

private theorem CurveConn.refl {A : Type u} [CommRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] ℂ) : CurveConn f f := by
  let e : ULift.{u} (Polynomial ℂ) ≃ₐ[ℂ] Polynomial ℂ := ULift.algEquiv
  have : IsDomain (ULift.{u} (Polynomial ℂ)) := Function.Injective.isDomain e.toRingEquiv.toRingHom e.injective
  let c := e.symm.toAlgHom.comp ((Algebra.ofId ℂ (Polynomial ℂ)).comp f)
  let p := (aeval (0 : ℂ)).comp e.toAlgHom
  refine ⟨_, _, _, Algebra.FiniteType.equiv inferInstance e.symm, domain_idempotents _,
    e.toRingEquiv.ringKrullDim.trans polynomial_dim, c, p, p, ?_, ?_⟩ <;>
    ext x <;> simp [p, c]

private theorem CurveConn.symm {A : Type u} [CommRing A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] ℂ} (h : CurveConn f g) : CurveConn g f := by
  obtain ⟨C, _, _, hft, hc, hd, c, f', g', hf, hg⟩ := h
  exact ⟨C, _, _, hft, hc, hd, c, g', f', hg, hf⟩

private def glue {B D : Type u} [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]
    (b : B →ₐ[ℂ] ℂ) (d : D →ₐ[ℂ] ℂ) : Subalgebra ℂ (B × D) where
  carrier := {x | b x.1 = d x.2}
  add_mem' {x y} hx hy := by
    change b x.1 = d x.2 at hx
    change b y.1 = d y.2 at hy
    simp [hx, hy]
  mul_mem' {x y} hx hy := by
    change b x.1 = d x.2 at hx
    change b y.1 = d y.2 at hy
    simp [hx, hy]
  zero_mem' := by simp
  one_mem' := by simp
  algebraMap_mem' z := by simp

private theorem no_prime_triple {B D : Type*} [CommRing B] [CommRing D]
    (π : B →+* D) (hπ : Function.Surjective π) [Ring.KrullDimLE 1 D]
    {p q r : Ideal B} [p.IsPrime] [q.IsPrime] [r.IsPrime]
    (hp : RingHom.ker π ≤ p) (hpq : p < q) (hqr : q < r) : False := by
  have eq (s : Ideal B) (hs : RingHom.ker π ≤ s) : (s.map π).comap π = s := by
    rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, sup_of_le_left hs]
  have strict {s t : Ideal B} (hs : RingHom.ker π ≤ s) (hst : s < t) :
      s.map π < t.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono hst.le) fun he ↦ hst.ne ?_
    rw [← eq s hs, ← eq t (hs.trans hst.le), he]
  let : (p.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hp
  let : (q.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hp.trans hpq.le)
  let : (r.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ (hp.trans (hpq.le.trans hqr.le))
  let P : PrimeSpectrum D := ⟨p.map π, inferInstance⟩
  let Q : PrimeSpectrum D := ⟨q.map π, inferInstance⟩
  let R : PrimeSpectrum D := ⟨r.map π, inferInstance⟩
  have hdim : Order.krullDim (PrimeSpectrum D) ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
  rcases Order.krullDim_le_one_iff.mp hdim Q with hmin | hmax
  · exact (not_lt_of_ge (hmin (show P ≤ Q from (strict hp hpq).le))) (strict hp hpq)
  · exact (not_lt_of_ge (hmax (show Q ≤ R from (strict (hp.trans hpq.le) hqr).le)))
      (strict (hp.trans hpq.le) hqr)

-- Glue two curves at the specified common complex point.
private theorem CurveConn.trans {A : Type u} [CommRing A] [Algebra ℂ A]
    {f h g : A →ₐ[ℂ] ℂ} (hf : CurveConn f h) (hg : CurveConn h g) : CurveConn f g := by
  obtain ⟨B, _, _, hB, hBc, hBd, c₁, f₁, b, hf₁, hb⟩ := hf
  obtain ⟨D, _, _, hD, hDc, hDd, c₂, d, g₂, hd, hg₂⟩ := hg
  let C := glue b d
  let π₁ := (AlgHom.fst ℂ B D).comp C.val
  let π₂ := (AlgHom.snd ℂ B D).comp C.val
  let s₁ : B →ₐ[ℂ] C := ((AlgHom.id ℂ B).prod ((Algebra.ofId ℂ D).comp b)).codRestrict C
    (fun x ↦ show b x = d (algebraMap ℂ D (b x)) by simp)
  let s₂ : D →ₐ[ℂ] C := (((Algebra.ofId ℂ B).comp d).prod (AlgHom.id ℂ D)).codRestrict C
    (fun x ↦ show b (algebraMap ℂ B (d x)) = d x by simp)
  have hs₁ : Function.Surjective π₁ := fun x ↦ ⟨s₁ x, rfl⟩
  have hs₂ : Function.Surjective π₂ := fun x ↦ ⟨s₂ x, rfl⟩
  have hcft : Algebra.FiniteType ℂ C := by
    have htop : s₁.range ⊔ s₂.range = ⊤ := by
      apply top_unique
      intro x _
      have hx : b (π₁ x) = d (π₂ x) := x.property
      have h₁ : s₁ (π₁ x) ∈ s₁.range ⊔ s₂.range := (show s₁.range ≤ s₁.range ⊔ s₂.range from le_sup_left) (s₁.mem_range_self _)
      have h₂ : s₂ (π₂ x) ∈ s₁.range ⊔ s₂.range := (show s₂.range ≤ s₁.range ⊔ s₂.range from le_sup_right) (s₂.mem_range_self _)
      have he : s₁ (π₁ x) + s₂ (π₂ x) - algebraMap ℂ C (b (π₁ x)) = x := by
        apply Subtype.ext
        apply Prod.ext
        · change π₁ x + algebraMap ℂ B (d (π₂ x)) - algebraMap ℂ B (b (π₁ x)) = π₁ x
          rw [← hx, add_sub_cancel_right]
        · change algebraMap ℂ D (b (π₁ x)) + π₂ x - algebraMap ℂ D (b (π₁ x)) = π₂ x
          exact add_sub_cancel_left _ _
      rw [← he]
      exact (s₁.range ⊔ s₂.range).sub_mem ((s₁.range ⊔ s₂.range).add_mem h₁ h₂)
        ((s₁.range ⊔ s₂.range).algebraMap_mem _)
    have h₁ : s₁.range.FG := (Subalgebra.fg_iff_finiteType _).mpr
      (Algebra.FiniteType.of_surjective s₁.rangeRestrict s₁.rangeRestrict_surjective)
    have h₂ : s₂.range.FG := (Subalgebra.fg_iff_finiteType _).mpr
      (Algebra.FiniteType.of_surjective s₂.rangeRestrict s₂.rangeRestrict_surjective)
    have hh := htop ▸ h₁.sup h₂
    obtain ⟨S, hS⟩ := hh
    exact ⟨⟨S, hS⟩⟩
  have hcc : HasExactlyTwoIdempotents C := by
    refine ⟨fun he ↦ hBc.1 (by simpa using congrArg π₁ he), fun x hx ↦ ?_⟩
    have h₁ := hBc.2 (π₁ x) (by simpa only [isIdempotentElem_iff, map_mul] using congrArg π₁ hx.eq)
    have h₂ := hDc.2 (π₂ x) (by simpa only [isIdempotentElem_iff, map_mul] using congrArg π₂ hx.eq)
    have he : b (π₁ x) = d (π₂ x) := x.property
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (Subtype.ext (Prod.ext h₁ h₂))
    · simp [h₁, h₂] at he
    · simp [h₁, h₂] at he
    · exact Or.inr (Subtype.ext (Prod.ext h₁ h₂))
  have hcd : ringKrullDim C = 1 := by
    have hi : RingHom.ker π₁ ⊓ RingHom.ker π₂ = (⊥ : Ideal C) := by
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      exact Ideal.mem_bot.mpr (Subtype.ext (Prod.ext (RingHom.mem_ker.mp hx.1)
        (RingHom.mem_ker.mp hx.2)))
    have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr (by simp [hBd])
    have : Ring.KrullDimLE 1 D := Ring.krullDimLE_iff.mpr (by simp [hDd])
    refine le_antisymm ?_ (hBd ▸ ringKrullDim_le_of_surjective π₁.toRingHom hs₁)
    change Order.krullDim (PrimeSpectrum C) ≤ 1
    rw [Order.krullDim_le_one_iff]
    intro q
    by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := (not_isMin_iff.mp hn.1)
    obtain ⟨r, hr⟩ := (not_isMax_iff.mp hn.2)
    have hle : RingHom.ker π₁ ⊓ RingHom.ker π₂ ≤ p.asIdeal := hi.le.trans bot_le
    have hker := p.isPrime.inf_le.mp hle
    exact hker.elim (fun h ↦ no_prime_triple π₁.toRingHom hs₁ h hp hr)
      (fun h ↦ no_prime_triple π₂.toRingHom hs₂ h hp hr)
  let c := (c₁.prod c₂).codRestrict C fun x ↦
    (DFunLike.congr_fun hb x).trans (DFunLike.congr_fun hd x).symm
  exact ⟨C, _, _, hcft, hcc, hcd, c, f₁.comp π₁, g₂.comp π₂, hf₁, hg₂⟩

private theorem point_of_maximal {A : Type u} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (m : Ideal A) [m.IsMaximal] :
    ∃ f : A →ₐ[ℂ] ℂ, RingHom.ker f = m := by
  let := Ideal.Quotient.field m
  let := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let := Algebra.IsIntegral.of_finite ℂ (A ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), ?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← e.symm.injective.eq_iff, map_zero]

private theorem prime_above_sInf {A : Type*} [CommRing A] {S : Set (Ideal A)}
    (hS : S.Finite) {p : Ideal A} (hp : p.IsPrime) (h : sInf S ≤ p) :
    ∃ q ∈ S, q ≤ p := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (hp.ne_top (top_le_iff.mp (by simpa using h))).elim
  | @insert q S _ _ ih =>
    rw [sInf_insert, hp.inf_le] at h
    rcases h with h | h
    · exact ⟨q, Set.mem_insert _ _, h⟩
    · obtain ⟨r, hr, hrp⟩ := ih h
      exact ⟨r, Set.mem_insert_of_mem _ hr, hrp⟩

-- A disconnected graph of minimal primes produces a nontrivial idempotent.
private theorem minimal_primes_joined {A : Type u} [CommRing A] [IsNoetherianRing A]
    (hc : HasExactlyTwoIdempotents A) (p₀ : minimalPrimes A) :
    ∀ q : minimalPrimes A,
      Relation.ReflTransGen (fun p q : minimalPrimes A ↦ p.val ⊔ q.val ≠ ⊤) p₀ q := by
  classical
  let adj := fun p q : minimalPrimes A ↦ p.val ⊔ q.val ≠ ⊤
  let S : Set (Ideal A) := {p | ∃ hp : p ∈ minimalPrimes A,
    Relation.ReflTransGen adj p₀ ⟨p, hp⟩}
  let T := minimalPrimes A \ S
  have h₀ : p₀.val ∈ S := ⟨p₀.property, .refl⟩
  have hS : S ⊆ minimalPrimes A := fun _ ⟨hp, _⟩ ↦ hp
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  let I := sInf S
  let J := sInf T
  have hIJ : I ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p, ⟨hp, hpath⟩, hpm⟩ := prime_above_sInf (hfin.subset hS) hm.isPrime
      (le_sup_left.trans hm' : I ≤ m)
    obtain ⟨q, ⟨hq, hq'⟩, hqm⟩ := prime_above_sInf (hfin.sdiff) hm.isPrime
      (le_sup_right.trans hm' : J ≤ m)
    exact hq' ⟨hq, hpath.tail (fun he ↦ hm.ne_top (top_le_iff.mp (he ▸ sup_le hpm hqm)))⟩
  have hcover : S ∪ T = minimalPrimes A := Set.union_sdiff_cancel hS
  have hinf : I ⊓ J = nilradical A := by
    rw [← sInf_union, hcover, Ideal.sInf_minimalPrimes]
    rfl
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have hnn : (nilradical A) ^ (n + 1) = ⊥ := by
    rw [pow_succ, hn, zero_mul]
    rfl
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp
    ((Ideal.isCoprime_iff_sup_eq.mpr hIJ).pow (m := n + 1) (n := n + 1))
  have hzero : x * y = 0 := by
    apply Ideal.mem_bot.mp
    have hmem := Ideal.mul_mem_mul hx hy
    rw [← mul_pow] at hmem
    exact (show (I * J) ^ (n + 1) ≤ (⊥ : Ideal A) by
      rw [← hnn, ← hinf]
      exact pow_le_pow_left' (le_inf Ideal.mul_le_left Ideal.mul_le_right) _) hmem
  have hidem : IsIdempotentElem x := by
    have he := congrArg (x * ·) hxy
    simpa [isIdempotentElem_iff, mul_add, hzero] using he
  intro q
  by_contra hq
  have hqT : q.val ∈ T := ⟨q.property, fun ⟨_, h⟩ ↦ hq h⟩
  rcases hc.2 x hidem with h | h
  · have hy₁ : y = 1 := by simpa [h] using hxy
    exact q.property.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (hy₁ ▸ (sInf_le hqT) (Ideal.pow_le_self (Nat.succ_ne_zero n) hy)))
  · exact p₀.property.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (h ▸ (sInf_le h₀) (Ideal.pow_le_self (Nat.succ_ne_zero n) hx)))

private theorem connected_of_domains
    (domain_case : ∀ (A : Type u) [CommRing A] [Algebra ℂ A] [IsDomain A]
      [Algebra.FiniteType ℂ A] (f g : A →ₐ[ℂ] ℂ), CurveConn f g)
    {A : Type u} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (hc : HasExactlyTwoIdempotents A) (f g : A →ₐ[ℂ] ℂ) : CurveConn f g := by
  let := Algebra.FiniteType.isNoetherianRing ℂ A
  have same (p : minimalPrimes A) (a b : A →ₐ[ℂ] ℂ) (ha : p.val ≤ RingHom.ker a)
      (hb : p.val ≤ RingHom.ker b) : CurveConn a b := by
    let := p.property.isPrime
    let a' := Ideal.Quotient.liftₐ p.val a fun _ hx ↦ ha hx
    let b' := Ideal.Quotient.liftₐ p.val b fun _ hx ↦ hb hx
    exact (domain_case (A ⧸ p.val) a' b').pullback (Ideal.Quotient.mkₐ ℂ p.val)
  have adj (p q : minimalPrimes A) (he : p.val ⊔ q.val ≠ ⊤)
      (a b : A →ₐ[ℂ] ℂ) (ha : p.val ≤ RingHom.ker a) (hb : q.val ≤ RingHom.ker b) :
      CurveConn a b := by
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ he
    obtain ⟨c, hker⟩ := point_of_maximal m
    rw [← hker] at hle
    exact (same p a c ha (le_sup_left.trans hle)).trans (same q c b (le_sup_right.trans hle) hb)
  let : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  obtain ⟨p, hp, hpf⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker f) bot_le
  obtain ⟨q, hq, hqg⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker g) bot_le
  have path := minimal_primes_joined hc ⟨p, hp⟩ ⟨q, hq⟩
  have via (q' : minimalPrimes A)
      (hpath : Relation.ReflTransGen (fun p q : minimalPrimes A ↦ p.val ⊔ q.val ≠ ⊤)
        ⟨p, hp⟩ q') : ∀ b : A →ₐ[ℂ] ℂ, q'.val ≤ RingHom.ker b → CurveConn f b := by
    induction hpath with
    | refl => exact fun b hb ↦ same ⟨p, hp⟩ f b hpf hb
    | @tail r s _ hrs ih =>
      intro b hb
      obtain ⟨m, hm, hr⟩ := Ideal.exists_le_maximal r.val r.property.isPrime.ne_top
      obtain ⟨a, ha⟩ := point_of_maximal m
      rw [← ha] at hr
      exact (ih a hr).trans (adj r s hrs a b hr hb)
  exact via ⟨q, hq⟩ path g hqg

private theorem eval_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p ≠ 0) :
    ∃ a, MvPolynomial.eval a p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun a ↦ by simp [h a])

private theorem eq_zero_on_open {n : ℕ} {h p : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0)
    (hp : ∀ a, MvPolynomial.eval a h ≠ 0 → MvPolynomial.eval a p = 0) : p = 0 := by
  have hz : h * p = 0 := MvPolynomial.funext fun a ↦ by
    by_cases ha : MvPolynomial.eval a h = 0
    · simp [ha]
    · simp [hp a ha]
  exact (mul_eq_zero.mp hz).resolve_left hh

private noncomputable def line {n : ℕ} (a v : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i ↦ C (a i) + C (v i) * X

private theorem line_eval {n : ℕ} (a v : Fin n → ℂ) (t : ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    (line a v p).eval t = MvPolynomial.eval (fun i ↦ a i + v i * t) p := by
  change ((aeval t).comp (line a v)) p = _
  have he : (aeval t).comp (line a v) =
      MvPolynomial.aeval (fun i ↦ a i + v i * t) := by
    ext i
    simp [line]
  rw [he, MvPolynomial.aeval_eq_eval]

private theorem line_natDegree {n : ℕ} (a v : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (line a v p).natDegree ≤ p.totalDegree := by
  classical
  simp only [line, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply natDegree_sum_le_of_forall_le
  intro m hm
  apply le_trans natDegree_mul_le
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add]
  apply (natDegree_prod_le _ _).trans
  have hd (i : Fin n) : (C (a i) + C (v i) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  calc
    ∑ i, ((C (a i) + C (v i) * X) ^ m i).natDegree ≤ ∑ i, m i :=
      Finset.sum_le_sum (f := fun i ↦ ((C (a i) + C (v i) * X) ^ m i).natDegree)
        fun i _ ↦ (natDegree_pow_le_of_le (m i) (hd i)).trans (by simp)
    _ ≤ p.totalDegree := ?_
  simpa only [Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)] using
    MvPolynomial.le_totalDegree hm

private theorem swap_coeff (p : Polynomial (Polynomial ℂ)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    induction r using Polynomial.induction_on' with
    | add r s hr hs => simpa only [map_add, coeff_add] using congrArg₂ (· + ·) hr hs
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n = j <;> by_cases hm : m = i <;>
        simp [coeff_monomial, hn, hm]

-- Swap the variables to bound the degree in the line parameter of every divisor.
private theorem coeff_degree_of_dvd {P Q : Polynomial (Polynomial ℂ)} {M : ℕ}
    (hP : P ≠ 0) (hd : ∀ j, (P.coeff j).natDegree ≤ M) (hPQ : Q ∣ P) (j : ℕ) :
    (Q.coeff j).natDegree ≤ M := by
  have h : (Bivariate.swap P).natDegree ≤ M := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    ext k
    rw [swap_coeff, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((hd _).trans_lt hi)
  obtain ⟨R, hR⟩ := hPQ
  have hs : Bivariate.swap P = Bivariate.swap Q * Bivariate.swap R := by rw [hR, map_mul]
  have hn : Bivariate.swap P ≠ 0 := fun he ↦ hP (Bivariate.swap.injective (he.trans (map_zero _).symm))
  have hd' : (Bivariate.swap Q).natDegree ≤ M := by
    rw [hs] at h hn
    rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
    exact (Nat.le_add_right _ _).trans h
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [← swap_coeff, coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hi), coeff_zero]

private theorem eval_comp_aeval {n m : ℕ} (b : Fin m → ℂ)
    (v : Fin n → MvPolynomial (Fin m) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval b (MvPolynomial.aeval v p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval b (v i)) p := by
  change ((MvPolynomial.aeval b).comp (MvPolynomial.aeval v)) p = _
  have he : (MvPolynomial.aeval b).comp (MvPolynomial.aeval v) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.eval b (v i)) := by
    ext i
    simp [MvPolynomial.aeval_eq_eval]
  rw [he, MvPolynomial.aeval_eq_eval]

private theorem grid_interpolation (n B : ℕ)
    (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) (f : (Fin n → ℂ) → ℂ)
    (haxis : ∀ i a, (∃ t, MvPolynomial.eval (Function.update a i t) h ≠ 0) →
      ∃ q : Polynomial ℂ, q.natDegree ≤ B ∧ ∀ t,
        MvPolynomial.eval (Function.update a i t) h ≠ 0 →
        f (Function.update a i t) = q.eval t) :
    ∃ H : MvPolynomial (Fin n) ℂ, H ≠ 0 ∧ ∃ F : MvPolynomial (Fin n) ℂ, ∀ a,
      MvPolynomial.eval a h ≠ 0 → MvPolynomial.eval a H ≠ 0 →
      MvPolynomial.eval a F = f a := by
  classical
  induction n with
  | zero =>
    refine ⟨1, one_ne_zero, MvPolynomial.C (f Fin.elim0), fun a _ _ ↦ ?_⟩
    rw [Subsingleton.elim a Fin.elim0, MvPolynomial.eval_C]
  | succ n ih =>
    let slice (t : ℂ) := MvPolynomial.aeval (R := ℂ)
      (Fin.cons (MvPolynomial.C t) (MvPolynomial.X : Fin n → _)) h
    have hs (t : ℂ) (x : Fin n → ℂ) :
        MvPolynomial.eval x (slice t) = MvPolynomial.eval (Fin.cons t x) h := by
      dsimp only [slice]
      rw [eval_comp_aeval]
      apply congrArg (fun v ↦ MvPolynomial.eval v h)
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    obtain ⟨x₀, hx₀⟩ := eval_ne_zero hh
    let r := line (Fin.cons 0 (Fin.tail x₀)) (Fin.cons 1 (fun _ ↦ 0)) h
    have hr (t : ℂ) : r.eval t = MvPolynomial.eval (Fin.cons t (Fin.tail x₀)) h := by
      dsimp only [r]
      rw [line_eval]
      apply congrArg (fun v ↦ MvPolynomial.eval v h)
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    have hr₀ : r ≠ 0 := fun he ↦ hx₀ (by simpa [he, Fin.cons_self_tail] using (hr (x₀ 0)).symm)
    have htinf : Set.Infinite {t : ℂ | r.eval t ≠ 0} := by
      apply (r.roots.toFinset.finite_toSet).infinite_compl.mono
      intro z hz hzero
      exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr₀).mpr hzero))
    let emb := htinf.natEmbedding _
    let t (j : Fin (B + 1)) : ℂ := (emb j.val).val
    have ht : Function.Injective t :=
      fun _ _ he ↦ Fin.ext (emb.injective (Subtype.ext he))
    have hslice (j : Fin (B + 1)) : slice (t j) ≠ 0 := by
      intro he
      exact (emb j.val).property (by rw [hr, ← hs, he, map_zero])
    have slice_axis (t : ℂ) (i : Fin n) (a : Fin n → ℂ) :
        (∃ s, MvPolynomial.eval (Function.update a i s) (slice t) ≠ 0) →
        ∃ q : Polynomial ℂ, q.natDegree ≤ B ∧ ∀ s,
          MvPolynomial.eval (Function.update a i s) (slice t) ≠ 0 →
          f (Fin.cons t (Function.update a i s)) = q.eval s := by
      intro he
      have hc (s : ℂ) : Function.update (Fin.cons t a : Fin (n + 1) → ℂ) i.succ s =
          Fin.cons t (Function.update a i s) := by
        funext k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp [Function.update, Ne.symm (Fin.succ_ne_zero i)]
        · by_cases hji : j = i <;> simp [Function.update, hji]
      simp_rw [hs] at he ⊢
      simpa only [hc] using haxis i.succ (Fin.cons t a) (by simpa only [hc])
    choose H hH F hF using fun j ↦ ih (slice (t j)) (hslice j)
      (fun x ↦ f (Fin.cons (t j) x)) (slice_axis (t j))
    let lift := MvPolynomial.rename (R := ℂ) (Fin.succ : Fin n → Fin (n + 1))
    let J := lift (∏ j, slice (t j) * H j)
    let L (j : Fin (B + 1)) := Lagrange.basis Finset.univ t j
    let G := ∑ j, lift (F j) * aeval (MvPolynomial.X 0) (L j)
    have hJ : J ≠ 0 := fun he ↦ (Finset.prod_ne_zero_iff.mpr
      (fun j _ ↦ mul_ne_zero (hslice j) (hH j))) (MvPolynomial.rename_injective _ (Fin.succ_injective n)
        (he.trans (map_zero lift).symm))
    refine ⟨J, hJ, G, fun a ha hja ↦ ?_⟩
    obtain ⟨s, x, rfl⟩ := Fin.exists_fin_succ_pi.mp ⟨a, rfl⟩
    have hv (j : Fin (B + 1)) : MvPolynomial.eval x (slice (t j) * H j) ≠ 0 := by
      intro hz
      apply hja
      simp only [J, lift, MvPolynomial.eval_rename, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hz
    have hvals (j : Fin (B + 1)) : (MvPolynomial.eval x) (F j) = f (Fin.cons (t j) x) :=
      hF j x (fun hz ↦ hv j (by rw [map_mul, hz, zero_mul]))
        (fun hz ↦ hv j (by rw [map_mul, hz, mul_zero]))
    have hu (z : ℂ) : Function.update (Fin.cons s x : Fin (n + 1) → ℂ) 0 z = Fin.cons z x := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Function.update]
    obtain ⟨q, hq, hqe⟩ := haxis 0 (Fin.cons s x) ⟨s, by simpa only [hu] using ha⟩
    have hqi : q = Lagrange.interpolate Finset.univ t (fun j ↦ MvPolynomial.eval x (F j)) := by
      apply Lagrange.eq_interpolate_of_eval_eq _ ht.injOn
      · refine degree_le_natDegree.trans_lt ?_
        exact_mod_cast (show q.natDegree < (Finset.univ : Finset (Fin (B + 1))).card by
          simpa using Nat.lt_succ_of_le hq)
      · intro j _
        have hj : MvPolynomial.eval (Function.update (Fin.cons s x : Fin (n + 1) → ℂ) 0 (t j)) h ≠ 0 := by
          rw [hu, ← hs]
          exact fun hz ↦ hv j (by rw [map_mul, hz, zero_mul])
        rw [hvals, ← hqe (t j) hj, hu]
    have he := hqe s (by simpa only [hu] using ha)
    rw [hu, hqi, Lagrange.interpolate_apply, eval_finsetSum] at he
    rw [he]
    simp only [G, map_sum, map_mul, lift, MvPolynomial.eval_rename, L]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_mul, eval_C]
    have htail : (Fin.cons s x : Fin (n + 1) → ℂ) ∘ Fin.succ = x := rfl
    rw [htail]
    congr 1
    rw [← MvPolynomial.aeval_eq_eval, ← aeval_algHom_apply, MvPolynomial.aeval_X,
      Fin.cons_zero, aeval_def, Algebra.algebraMap_self, eval₂_id]

section Primitive

open nonZeroDivisors

variable {R D : Type*} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D]
    [Algebra R D] [FaithfulSMul R D]

omit [FaithfulSMul R D] in
private theorem fraction_multiple [Algebra.IsIntegral R D] (x : FractionRing D) :
    ∃ (r : R) (d : D), r ≠ 0 ∧ r • x = algebraMap D (FractionRing D) d := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective D x
  obtain ⟨c, r, hr, hc⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a (nonZeroDivisors.ne_zero hb)
  refine ⟨r, c, hr, ?_⟩
  rw [← he, Algebra.smul_def, IsScalarTower.algebraMap_apply R D, ← mul_div_assoc]
  apply (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective D _)).mpr (nonZeroDivisors.ne_zero hb))).mpr
  have hh := congrArg (algebraMap D (FractionRing D)) hc
  simp only [Algebra.smul_def, map_mul] at hh
  exact hh.trans (mul_comm _ _)

omit [FaithfulSMul R D] in
private theorem finite_fraction [Module.Finite R D]
    [Algebra (FractionRing R) (FractionRing D)]
    [IsScalarTower R (FractionRing R) (FractionRing D)] :
    Module.Finite (FractionRing R) (FractionRing D) := by
  classical
  have := Algebra.IsIntegral.of_finite R D
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := D)
  let K := FractionRing D
  let F := FractionRing R
  let T : Submodule F K := Submodule.span F ((algebraMap D K) '' (S : Set D))
  have hT (x : D) : algebraMap D K x ∈ T := by
    have hx : x ∈ Submodule.span R (S : Set D) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using T.add_mem hx hy
    | smul r x _ hx =>
      have he : algebraMap D K (r • x) =
          (algebraMap R F r) • algebraMap D K x := by
        simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
      rw [he]
      exact T.smul_mem _ hx
  refine ⟨⟨S.image (algebraMap D K), top_unique ?_⟩⟩
  intro x _
  rw [Finset.coe_image]
  change x ∈ T
  obtain ⟨r, d, hr, he⟩ := fraction_multiple (R := R) x
  have hh : (algebraMap R F r) • x = algebraMap D K d := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, he]
  exact (T.smul_mem_iff ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr)).mp (hh ▸ hT d)

private theorem polynomial_multiple (p : Polynomial (FractionRing R)) :
    ∃ (r : R) (q : Polynomial R), r ≠ 0 ∧
      q.map (algebraMap R (FractionRing R)) = C (algebraMap R _ r) * p := by
  let F := FractionRing R
  let : Algebra (Polynomial R) (Polynomial F) := Polynomial.algebra R F
  have : IsLocalization (R⁰.map (C : R →+* Polynomial R)) (Polynomial F) :=
    Polynomial.isLocalization (R⁰) F
  obtain ⟨s, q, hq⟩ := IsLocalization.exists_integer_multiple' (R⁰.map (C : R →+* Polynomial R)) p
  have hr := s.property
  obtain ⟨r, hr₀, hr⟩ := hr
  refine ⟨r, q, nonZeroDivisors.ne_zero hr₀, ?_⟩
  change q.map (algebraMap R F) = p * s.val.map (algebraMap R F) at hq
  simpa [← hr, mul_comm] using hq

private theorem separable_open [IsIntegrallyClosed R] {P : Polynomial R}
    (hP : (P.map (algebraMap R (FractionRing R))).Separable) :
    ∃ r : R, r ≠ 0 ∧ ∀ (f : R →+* ℂ), f r ≠ 0 → (P.map f).Separable := by
  let F := FractionRing R
  let ι := algebraMap R F
  obtain ⟨u, v, huv⟩ := hP
  obtain ⟨r, U, hr, hU⟩ := polynomial_multiple u
  obtain ⟨s, V, hs, hV⟩ := polynomial_multiple v
  have hbez : (C s * U) * P + (C r * V) * P.derivative = C (s * r) := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R F)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, map_C, ← derivative_map, hU, hV, map_mul, C_mul]
    linear_combination C (ι s) * C (ι r) * huv
  refine ⟨s * r, mul_ne_zero hs hr, fun f hf ↦ ?_⟩
  have he := congrArg (Polynomial.map f) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at he
  refine ⟨C (f (s * r))⁻¹ * (C (f s) * U.map f),
    C (f (s * r))⁻¹ * (C (f r) * V.map f), ?_⟩
  calc
    _ = C (f (s * r))⁻¹ * ((C (f s) * U.map f) * P.map f +
        (C (f r) * V.map f) * (P.map f).derivative) := by ring
    _ = 1 := by rw [he, ← C_mul, inv_mul_cancel₀ hf, map_one]

private theorem primitive_data [Module.Finite R D] [IsIntegrallyClosed R] [CharZero R] :
    ∃ (a : D) (h : R), h ≠ 0 ∧
      Irreducible ((minpoly R a).map (algebraMap R (FractionRing R))) ∧
      (∀ f : R →+* ℂ, f h ≠ 0 → ((minpoly R a).map f).Separable) ∧
      ∀ x : D, ∃ p : Polynomial R, aeval a p = h • x := by
  classical
  let F := FractionRing R
  let K := FractionRing D
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R D K]
    exact (IsFractionRing.injective D K).comp (FaithfulSMul.algebraMap_injective R D)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  let : Algebra F K := FractionRing.liftAlgebra R K
  have : IsScalarTower R F K := FractionRing.isScalarTower_liftAlgebra R K
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  have : Module.Finite F K := finite_fraction (R := R) (D := D)
  have := Algebra.IsIntegral.of_finite R D
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F K
  obtain ⟨r, a, hr, ha⟩ := fraction_multiple (R := R) (D := D) θ
  let α := algebraMap D K a
  have hα : IntermediateField.adjoin F {α} = ⊤ := by
    have hmem := IntermediateField.subset_adjoin F ({α} : Set K) (Set.mem_singleton α)
    have hh : α = algebraMap F K (algebraMap R F r) * θ := by
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ha]
    have hm : θ ∈ IntermediateField.adjoin F {α} := by
      have hmem' : algebraMap F K (algebraMap R F r) * θ ∈ IntermediateField.adjoin F {α} :=
        hh ▸ hmem
      have he : algebraMap F K (algebraMap R F r) ≠ 0 :=
        (map_ne_zero_iff _ (RingHom.injective _)).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr)
      have hcancel := (IntermediateField.adjoin F ({α} : Set K)).mul_mem
        ((IntermediateField.adjoin F ({α} : Set K)).inv_mem
          ((IntermediateField.adjoin F ({α} : Set K)).algebraMap_mem (algebraMap R F r))) hmem'
      rwa [← mul_assoc, inv_mul_cancel₀ he, one_mul] at hcancel
    exact top_unique (hθ ▸ IntermediateField.adjoin_simple_le_iff.mpr hm)
  have htop : (aeval α : Polynomial F →ₐ[F] K).range = ⊤ := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic α) hα
  let P := minpoly R a
  have hP : P.map (algebraMap R F) = minpoly F α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions F K (Algebra.IsIntegral.isIntegral a)).symm
  have hirr : Irreducible (P.map (algebraMap R F)) := hP ▸
    minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  obtain ⟨s, hs, hsep⟩ := separable_open (P := P) (by rw [hP]; exact Algebra.IsSeparable.isSeparable F α)
  have multiples (x : D) : ∃ (r : R) (q : Polynomial R), r ≠ 0 ∧ aeval a q = r • x := by
    obtain ⟨p, hp⟩ := (AlgHom.range_eq_top _).mp htop (algebraMap D K x)
    obtain ⟨r, q, hr, hq⟩ := polynomial_multiple p
    refine ⟨r, q, hr, IsFractionRing.injective D K ?_⟩
    have he := congrArg (aeval α : Polynomial F →ₐ[F] K) hq
    rw [map_mul, aeval_C, hp, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R D] at he
    rw [Algebra.smul_def, map_mul, ← he, aeval_map_algebraMap]
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom R D K) a q).symm
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := D)
  choose d q hd hq using multiples
  let b : R := ∏ x ∈ S, d x
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ ↦ hd x)
  refine ⟨a, s * b, mul_ne_zero hs hb, hirr, fun f hf ↦ hsep f ?_, ?_⟩
  · exact fun hz ↦ hf (by rw [map_mul, hz, zero_mul])
  · intro x
    have hx : x ∈ Submodule.span R (S : Set D) := hS ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d hx
      refine ⟨C (s * e) * q x, ?_⟩
      change ∏ i ∈ S, d i = _ at he
      rw [map_mul, aeval_C, hq, ← Algebra.smul_def, smul_smul, show b = _ from he]
      congr 1
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q', hq'⟩ := hy
      exact ⟨p + q', by rw [map_add, hp, hq', smul_add]⟩
    | smul r x _ hx =>
      obtain ⟨p, hp⟩ := hx
      exact ⟨C r * p, by rw [map_mul, aeval_C, hp, ← Algebra.smul_def, smul_comm]⟩

end Primitive

private theorem points_eq_of_ker_eq {A : Type*} [CommRing A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] ℂ} (h : RingHom.ker f = RingHom.ker g) : f = g := by
  ext x
  have hx : x - algebraMap ℂ A (f x) ∈ RingHom.ker f := by
    change f (x - algebraMap ℂ A (f x)) = 0
    simp
  rw [h] at hx
  change g (x - algebraMap ℂ A (f x)) = 0 at hx
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hx
  exact hx.symm

private theorem extend_point {B D : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]
    (i : B →ₐ[ℂ] D) (hi : i.toRingHom.IsIntegral) (p : B →ₐ[ℂ] ℂ) (J : Ideal D)
    (hJ : J.comap i ≤ RingHom.ker p) :
    ∃ q : D →ₐ[ℂ] ℂ, J ≤ RingHom.ker q ∧ q.comp i = p := by
  let : Algebra B D := i.toRingHom.toAlgebra
  have : Algebra.IsIntegral B D := ⟨hi⟩
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨m, hJm, hm, hm'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker p) J hJ
  have hpm : (RingHom.ker p).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective p (fun c ↦ ⟨algebraMap ℂ B c, by simp⟩)
  have : m.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (hm' ▸ hpm)
  obtain ⟨q, hq⟩ := point_of_maximal m
  refine ⟨q, hq ▸ hJm, points_eq_of_ker_eq ?_⟩
  change RingHom.ker (q.toRingHom.comp i.toRingHom) = _
  exact (RingHom.comap_ker _ _).symm.trans (by change (RingHom.ker q).comap i = _; rw [hq]; exact hm')

private theorem dim_one_of_integral {B D : Type*} [CommRing B] [Algebra ℂ B] [IsDomain B]
    [CommRing D] [Algebra ℂ D] [IsDomain D] [Algebra.FiniteType ℂ D]
    (i : B →ₐ[ℂ] D) (hi : Function.Injective i) (hint : i.toRingHom.IsIntegral)
    (hB : ringKrullDim B = 1) : ringKrullDim D = 1 := by
  let : Algebra B D := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ B D := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦ (i.commutes z).symm)
  have : Algebra.FiniteType B D := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B D
  have : Algebra.IsIntegral B D := ⟨hint⟩
  have : Module.Finite B D := Algebra.IsIntegral.finite
  refine le_antisymm ?_ ?_
  · rw [← hB]
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap i.toRingHom)
      (fun p q hpq ↦ lt_of_le_of_ne (Ideal.comap_mono hpq.le) (fun he ↦ hpq.ne
        (PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq p.asIdeal q.asIdeal hpq.le
          (congrArg (fun s : PrimeSpectrum B ↦ s.asIdeal) he)))))
  · obtain ⟨p, q, hpq⟩ := Order.one_le_krullDim_iff.mp hB.ge
    have hq : q.asIdeal ≠ ⊥ := fun he ↦ hpq.not_ge (show q.asIdeal ≤ p.asIdeal from he ▸ bot_le)
    have hker : (⊥ : Ideal D).comap i = ⊥ := Ideal.comap_bot_of_injective i hi
    obtain ⟨Q, _, hQ, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
      (⊥ : Ideal D) (show (⊥ : Ideal D).comap i ≤ q.asIdeal from hker ▸ bot_le)
    apply Order.one_le_krullDim_iff.mpr
    refine ⟨⟨⊥, inferInstance⟩, ⟨Q, hQ⟩, lt_of_le_of_ne bot_le (fun he ↦ hq ?_)⟩
    have he' : (⊥ : Ideal D) = Q := congrArg (fun s : PrimeSpectrum D ↦ s.asIdeal) he
    exact hcomap.symm.trans (he' ▸ hker)

private theorem quotient_curve {B D E : Type*} [CommRing B] [Algebra ℂ B]
    [CommRing D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]
    [CommRing E] [Algebra ℂ E] [IsDomain E]
    (i : B →ₐ[ℂ] D) (hi : i.toRingHom.IsIntegral) (f : B →ₐ[ℂ] E)
    (hf : Function.Surjective f) (q : Ideal D) [q.IsPrime]
    (hq : q.comap i = RingHom.ker f) (hE : ringKrullDim E = 1) :
    ringKrullDim (D ⧸ q) = 1 := by
  let j := (Ideal.Quotient.mkₐ ℂ q).comp i
  have hker : RingHom.ker j = RingHom.ker f := by
    change RingHom.ker ((Ideal.Quotient.mk q).comp i.toRingHom) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact hq
  let e := AlgHom.liftOfSurjective f hf j hker.ge
  have he : e.comp f = j := AlgHom.liftOfSurjective_comp _ _ _ _
  have heinj : Function.Injective e := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    change (e.comp f) x = (e.comp f) y at hxy
    rw [he] at hxy
    have hm : x - y ∈ RingHom.ker j := by simpa [RingHom.mem_ker, map_sub, sub_eq_zero] using hxy
    rw [hker] at hm
    simpa [RingHom.mem_ker, map_sub, sub_eq_zero] using hm
  have hej : j.toRingHom.IsIntegral :=
    hi.trans _ _ ((Ideal.Quotient.mk q).isIntegral_of_surjective Ideal.Quotient.mk_surjective)
  have he' : e.toRingHom.comp f.toRingHom = j.toRingHom := congrArg AlgHom.toRingHom he
  have hint : e.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top f.toRingHom e.toRingHom
    (he'.symm ▸ hej)
  exact dim_one_of_integral e heinj hint hE

private theorem line_surjective {n : ℕ} (a v : Fin n → ℂ) (j : Fin n) (hj : v j ≠ 0) :
    Function.Surjective (line a v) := by
  let T := MvPolynomial.C (v j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (a j))
  have hT : line a v T = X := by
    simp [T, line, ← C_mul, ← mul_assoc, inv_mul_cancel₀ hj]
  intro p
  exact ⟨aeval T p, by rw [← aeval_algHom_apply, hT, aeval_X_left_apply]⟩

private theorem line_ker {n : ℕ} (a v : Fin n → ℂ) (j : Fin n) (hj : v j ≠ 0) :
    RingHom.ker (line a v) = Ideal.span (Set.range
      (fun i : {i : Fin n // i ≠ j} ↦ MvPolynomial.X i.val -
        (MvPolynomial.C (a i.val) + MvPolynomial.C (v i.val) *
          (MvPolynomial.C (v j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (a j)))))) := by
  let T := MvPolynomial.C (v j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (a j))
  let l (i : {i : Fin n // i ≠ j}) := MvPolynomial.X i.val -
    (MvPolynomial.C (a i.val) + MvPolynomial.C (v i.val) * T)
  let I := Ideal.span (Set.range l)
  let π := Ideal.Quotient.mkₐ ℂ I
  have hT : line a v T = X := by
    simp [T, line, ← C_mul, ← mul_assoc, inv_mul_cancel₀ hj]
  have hπ : (aeval (π T)).comp (line a v) = π := by
    ext i
    rw [AlgHom.comp_apply, show line a v (MvPolynomial.X i) = C (a i) + C (v i) * X by simp [line]]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    by_cases hi : i = j
    · subst i
      simp only [T, map_mul, map_sub]
      have hc (z : ℂ) : π (MvPolynomial.C z) = algebraMap ℂ _ z := π.commutes z
      rw [hc, hc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hj, map_one, one_mul]
      ring
    · have hh : π (l ⟨i, hi⟩) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, rfl⟩)
      have hc (z : ℂ) : π (MvPolynomial.C z) = algebraMap ℂ _ z := π.commutes z
      simp only [l, map_sub, map_add, map_mul, hc, sub_eq_zero] at hh
      exact hh.symm
  change RingHom.ker (line a v) = I
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [← hπ, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change line a v (l i) = 0
    simp only [l, map_sub, map_add, map_mul, hT]
    simp [line]

private theorem point_height (n : ℕ) (x : Fin n → ℂ) :
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)).height = n := by
  induction n with
  | zero =>
    have h := MvPolynomial.aeval_injective_iff_of_isEmpty (R := ℂ) (f := x)
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (h.mpr (RingHom.injective _)), Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv ℂ n
    let g : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] ℂ :=
      (MvPolynomial.aeval x).comp e.symm.toAlgHom
    let P := RingHom.ker g
    let p := RingHom.ker (MvPolynomial.aeval (Fin.tail x) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
    have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective g
      (fun z ↦ ⟨algebraMap ℂ _ z, g.commutes z⟩)
    have : P.LiesOver p := by
      constructor
      have he : g.comp (CAlgHom : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ)) = MvPolynomial.aeval (Fin.tail x) := by
        apply MvPolynomial.algHom_ext
        intro i
        have hx : e (MvPolynomial.X i.succ) = C (MvPolynomial.X i) :=
          MvPolynomial.finSuccEquiv_X_succ
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
        change MvPolynomial.aeval x (e.symm (C (MvPolynomial.X i))) = Fin.tail x i
        rw [← hx, e.symm_apply_apply, MvPolynomial.aeval_X]
        rfl
      change p = Ideal.comap C P
      exact (congrArg RingHom.ker (congrArg AlgHom.toRingHom he)).symm
    have hp : (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] ℂ)) =
        Ideal.comap e.toRingEquiv P := by
      ext z
      simp [P, g, e]
    have he := Ideal.map_comap_of_surjective e.toRingEquiv e.surjective P
    rw [hp, ← e.toRingEquiv.height_map (Ideal.comap e.toRingEquiv P), he,
      Polynomial.height_eq_height_add_one p P]
    change p.height + 1 = _
    rw [show p.height = n from ih (Fin.tail x), Nat.cast_succ]

section Normalization

variable {n : ℕ}
private abbrev Base (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {D : Type u} [CommRing D] [Algebra ℂ D] [IsDomain D] [Algebra.FiniteType ℂ D]
    [Algebra (Base n) D] [IsScalarTower ℂ (Base n) D]
    [FaithfulSMul (Base n) D] [Module.Finite (Base n) D]

private noncomputable def coordinates (p : D →ₐ[ℂ] ℂ) : Fin n → ℂ :=
  fun i ↦ p (algebraMap (Base n) D (MvPolynomial.X i))

omit [IsDomain D] [Algebra.FiniteType ℂ D] [FaithfulSMul (Base n) D]
  [Module.Finite (Base n) D] in
private theorem restrict_point (p : D →ₐ[ℂ] ℂ) :
    p.comp (IsScalarTower.toAlgHom ℂ (Base n) D) = MvPolynomial.aeval (coordinates p) := by
  ext i
  simp [coordinates]

-- Cut out a line through the point. Going down excludes vertical components through it.
private theorem curve_to_open (h : Base n) (hh : h ≠ 0) (p : D →ₐ[ℂ] ℂ) :
    ∃ p' : D →ₐ[ℂ] ℂ, MvPolynomial.eval (coordinates p') h ≠ 0 ∧ CurveConn p p' := by
  classical
  by_cases hp : MvPolynomial.eval (coordinates p) h = 0
  · have := Algebra.FiniteType.isNoetherianRing ℂ D
    have := Algebra.IsIntegral.of_finite (Base n) D
    let i := IsScalarTower.toAlgHom ℂ (Base n) D
    let a := coordinates (n := n) p
    obtain ⟨b, hb⟩ := eval_ne_zero hh
    let v := fun k ↦ b k - a k
    have hv : ∃ j, v j ≠ 0 := by
      by_contra! hz
      have he : b = a := funext fun k ↦ sub_eq_zero.mp (hz k)
      exact hb (he ▸ hp)
    obtain ⟨j, hj⟩ := hv
    let f := line a v
    have hf := line_surjective a v j hj
    let l (k : {k : Fin n // k ≠ j}) := MvPolynomial.X k.val -
      (MvPolynomial.C (a k.val) + MvPolynomial.C (v k.val) *
        (MvPolynomial.C (v j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (a j))))
    have hline : RingHom.ker f = Ideal.span (Set.range l) := line_ker a v j hj
    let S := Finset.univ.image (i ∘ l)
    let I := Ideal.span (S : Set D)
    have hI : I = (RingHom.ker f).map i := by
      dsimp only [I]
      rw [hline, Ideal.map_span]
      congr 1
      simpa only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        Set.range_comp (⇑i) l
    have he₀ : (aeval (0 : ℂ)).comp f = MvPolynomial.aeval a := by
      ext k
      simp [f, line]
    have he₁ : (aeval (1 : ℂ)).comp f = MvPolynomial.aeval b := by
      ext k
      simp [f, line, v]
    have hIker : I ≤ RingHom.ker p := by
      rw [hI, Ideal.map_le_iff_le_comap]
      intro x hx
      have he := DFunLike.congr_fun ((restrict_point p).trans he₀.symm) x
      change p (i x) = 0
      change p (i x) = ((aeval (0 : ℂ)).comp f) x at he
      rw [he, AlgHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
    have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hIker
    have : q.IsPrime := hq.isPrime
    let P := q.comap i
    have : P.IsPrime := Ideal.comap_isPrime i q
    have hk : RingHom.ker f ≤ P :=
      Ideal.map_le_iff_le_comap.mp (hI ▸ hq.le)
    have hP : P = RingHom.ker f := by
      by_contra hne
      have hPM : (P.map f).IsMaximal := by
        have : (P.map f).IsPrime := Ideal.map_isPrime_of_surjective hf hk
        have : Ring.KrullDimLE 1 (Polynomial ℂ) := Ring.krullDimLE_iff.mpr polynomial_dim.le
        apply Ideal.IsPrime.isMaximal_of_ne_bot ‹(P.map f).IsPrime›
        intro hz
        apply hne
        have he := Ideal.comap_map_of_surjective f hf P
        rw [hz, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk] at he
        exact he.symm
      have hmax : P.IsMaximal := by
        have he := Ideal.comap_map_of_surjective f hf P
        rw [← RingHom.ker_eq_comap_bot, sup_of_le_left hk] at he
        rw [← he]
        exact Ideal.comap_isMaximal_of_surjective f hf
      have hpa : P = RingHom.ker (MvPolynomial.aeval a : Base n →ₐ[ℂ] ℂ) := by
        apply hmax.eq_of_le (RingHom.ker_ne_top _)
        rw [← restrict_point p]
        exact Ideal.comap_mono hqp
      have : q.LiesOver P := ⟨rfl⟩
      have hlow : (n : ℕ∞) ≤ q.height := by
        rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P q, ← point_height n a, ← hpa]
        exact le_self_add
      have hup := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq
      have hcard : S.card ≤ n - 1 := (Finset.card_image_le).trans (by
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin]
        simp)
      have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
      have hlt : ((n - 1 : ℕ) : ℕ∞) < n := by
        exact_mod_cast (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos)
      exact hlt.not_ge (hlow.trans (hup.trans (by exact_mod_cast hcard)))
    have hd := quotient_curve i Algebra.IsIntegral.isIntegral f hf q hP polynomial_dim
    obtain ⟨g, hgq, hg⟩ := extend_point i Algebra.IsIntegral.isIntegral
      (MvPolynomial.aeval b) q (by
        change P ≤ _
        rw [← he₁, hP]
        exact (Ideal.ker_le_comap f).trans_eq (RingHom.comap_ker _ _))
    have hgcoord : coordinates g = b := by
      funext k
      simpa [coordinates, i] using DFunLike.congr_fun hg (MvPolynomial.X k)
    refine ⟨g, hgcoord ▸ hb, ⟨D ⧸ q, _, _, inferInstance, domain_idempotents _, hd,
      Ideal.Quotient.mkₐ ℂ q, Ideal.Quotient.liftₐ q p (fun _ hx ↦ hqp hx),
      Ideal.Quotient.liftₐ q g (fun _ hx ↦ hgq hx), rfl, rfl⟩⟩
  · exact ⟨p, hp, CurveConn.refl p⟩

end Normalization


section OpenFibers

variable {n : ℕ} {D : Type u} [CommRing D] [Algebra ℂ D] [IsDomain D]
  [Algebra.FiniteType ℂ D] [Algebra (Base n) D] [IsScalarTower ℂ (Base n) D]
  [FaithfulSMul (Base n) D] [Module.Finite (Base n) D]

private noncomputable def evaluation (a : Fin n → ℂ) (y : ℂ) :
    Polynomial (Base n) →ₐ[ℂ] ℂ :=
  eval₂AlgHom (MvPolynomial.aeval a) y (fun _ ↦ Commute.all _ _)

private theorem evaluation_eq (a : Fin n → ℂ) (y : ℂ) (P : Polynomial (Base n)) :
    evaluation a y P = (P.map (MvPolynomial.eval a)).eval y := by
  rw [eval_map]
  rfl

omit [IsDomain D] [Algebra.FiniteType ℂ D] [FaithfulSMul (Base n) D]
  [Module.Finite (Base n) D] in
private theorem evaluate_point (α : D) (p : D →ₐ[ℂ] ℂ) :
    p.comp ((aeval α : Polynomial (Base n) →ₐ[Base n] D).restrictScalars ℂ) =
      evaluation (coordinates p) (p α) := by
  apply AlgHom.coe_ringHom_injective
  apply Polynomial.ringHom_ext
  · intro z
    simpa [evaluation] using DFunLike.congr_fun (restrict_point p) z
  · simp [evaluation]

private theorem fiber_point (α : D) (a : Fin n → ℂ) (y : ℂ)
    (hy : (map (MvPolynomial.eval a) (minpoly (Base n) α)).eval y = 0) :
    ∃ p : D →ₐ[ℂ] ℂ, coordinates p = a ∧ p α = y := by
  let i := (aeval α : Polynomial (Base n) →ₐ[Base n] D).restrictScalars ℂ
  have := Algebra.IsIntegral.of_finite (Base n) D
  have hi : i.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top C i.toRingHom
    (by rw [show i.toRingHom.comp C = algebraMap (Base n) D from
      RingHom.ext fun x ↦ aeval_C α x]; exact Algebra.IsIntegral.isIntegral)
  have hk : RingHom.ker i = Ideal.span {minpoly (Base n) α} :=
    minpoly.ker_eval (Algebra.IsIntegral.isIntegral α)
  obtain ⟨p, _, hp⟩ := extend_point i hi (evaluation a y) ⊥ (by
    rw [← RingHom.ker_eq_comap_bot, hk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      evaluation_eq]
    exact hy)
  rw [evaluate_point] at hp
  refine ⟨p, ?_, ?_⟩
  · funext k
    simpa [evaluation] using DFunLike.congr_fun hp (C (MvPolynomial.X k))
  · simpa [evaluation] using DFunLike.congr_fun hp X

omit [IsDomain D] [Algebra.FiniteType ℂ D] [FaithfulSMul (Base n) D]
  [Module.Finite (Base n) D] in
private theorem fiber_unique (α : D) (h : Base n)
    (hm : ∀ x : D, ∃ P : Polynomial (Base n), aeval α P = h • x)
    {p q : D →ₐ[ℂ] ℂ} (hp : MvPolynomial.eval (coordinates (n := n) p) h ≠ 0)
    (ha : coordinates (n := n) p = coordinates q) (hy : p α = q α) : p = q := by
  have heval : evaluation (coordinates (n := n) p) (p α) =
      evaluation (coordinates (n := n) q) (q α) := by
    rw [ha, hy]
  have he := (evaluate_point (n := n) α p).trans (heval.trans (evaluate_point (n := n) α q).symm)
  ext x
  obtain ⟨P, hP⟩ := hm x
  have hcomp := DFunLike.congr_fun he P
  change p (aeval α P) = q (aeval α P) at hcomp
  rw [hP, Algebra.smul_def, map_mul, map_mul] at hcomp
  have ep := DFunLike.congr_fun (restrict_point p) h
  have eq := DFunLike.congr_fun (restrict_point q) h
  change p (algebraMap (Base n) D h) = MvPolynomial.eval (coordinates p) h at ep
  change q (algebraMap (Base n) D h) = MvPolynomial.eval (coordinates q) h at eq
  rw [ep, eq, ← ha] at hcomp
  exact mul_left_cancel₀ hp hcomp

private theorem line_factor_curve (α : D) (h : Base n)
    (hm : ∀ x : D, ∃ P : Polynomial (Base n), aeval α P = h • x)
    (a v : Fin n → ℂ) (hsurj : Function.Surjective (line a v))
    (F : Polynomial (Polynomial ℂ)) (hFm : F.Monic) (hFi : Irreducible F)
    (hFd : F ∣ (minpoly (Base n) α).map (line a v))
    (s t : ℂ) (p q : D →ₐ[ℂ] ℂ)
    (hp : MvPolynomial.eval (coordinates p) h ≠ 0)
    (hq : MvPolynomial.eval (coordinates q) h ≠ 0)
    (hps : coordinates p = fun k ↦ a k + v k * s)
    (hqt : coordinates q = fun k ↦ a k + v k * t)
    (hpr : (F.map (evalRingHom s)).eval (p α) = 0)
    (hqr : (F.map (evalRingHom t)).eval (q α) = 0) : CurveConn p q := by
  let E := AdjoinRoot F
  have hprime : (Ideal.span ({F} : Set (Polynomial (Polynomial ℂ)))).IsPrime :=
    (Ideal.span_singleton_prime hFi.ne_zero).mpr (irreducible_iff_prime.mp hFi)
  have : IsDomain E := (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
  have hE : ringKrullDim E = 1 := by
    apply dim_one_of_integral (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) E)
    · apply AdjoinRoot.of.injective_of_degree_ne_zero
      intro hz
      have hz' := natDegree_eq_of_degree_eq_some hz
      have hc := hFm.coeff_natDegree
      rw [hz'] at hc
      change F.coeff 0 = 1 at hc
      exact hFi.not_isUnit (hFm.isUnit_iff.mpr (by rw [eq_C_of_natDegree_eq_zero hz', hc, map_one]))
    · have := hFm.finite_adjoinRoot
      exact (Algebra.IsIntegral.of_finite (Polynomial ℂ) E).isIntegral
    · exact polynomial_dim
  let i := (aeval α : Polynomial (Base n) →ₐ[Base n] D).restrictScalars ℂ
  let f := ((AdjoinRoot.mkₐ F).restrictScalars ℂ).comp (mapAlgHom (line a v))
  have hf : Function.Surjective f := AdjoinRoot.mk_surjective.comp (map_surjective _ hsurj)
  have := Algebra.IsIntegral.of_finite (Base n) D
  let : Algebra (Polynomial (Base n)) D := i.toRingHom.toAlgebra
  have hi : i.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top C i.toRingHom
    (by rw [show i.toRingHom.comp C = algebraMap (Base n) D from
      RingHom.ext fun x ↦ aeval_C α x]; exact Algebra.IsIntegral.isIntegral)
  have : Algebra.IsIntegral (Polynomial (Base n)) D := ⟨hi⟩
  have hk : RingHom.ker i = Ideal.span {minpoly (Base n) α} :=
    minpoly.ker_eval (Algebra.IsIntegral.isIntegral α)
  have hker : (⊥ : Ideal D).comap i ≤ RingHom.ker f := by
    rw [← RingHom.ker_eq_comap_bot, hk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hFd)
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨J, _, hJ, hJf⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker f) (⊥ : Ideal D) hker
  have hd := quotient_curve i hi f hf J hJf hE
  have lift (z : ℂ) (r : D →ₐ[ℂ] ℂ) (hr : MvPolynomial.eval (coordinates r) h ≠ 0)
      (hc : coordinates r = fun k ↦ a k + v k * z)
      (he : (F.map (evalRingHom z)).eval (r α) = 0) : J ≤ RingHom.ker r := by
    have he' : F.eval₂ (aeval z : Polynomial ℂ →ₐ[ℂ] ℂ) (r α) = 0 := by
      simpa only [Polynomial.coe_aeval_eq_evalRingHom] using
        (eval_map (evalRingHom z) (r α)).symm.trans he
    let w := AdjoinRoot.liftAlgHom F (aeval z) (r α) he'
    have hw : w.comp f = evaluation (coordinates r) (r α) := by
      apply AlgHom.coe_ringHom_injective
      apply Polynomial.ringHom_ext
      · intro x
        have hc' : (line a v x).eval z = MvPolynomial.eval (coordinates r) x :=
          (line_eval a v z x).trans (by rw [hc])
        have hw' : w (AdjoinRoot.of F (line a v x)) = MvPolynomial.eval (coordinates r) x :=
          (AdjoinRoot.liftAlgHom_of F (aeval z) (r α) he' (line a v x)).trans hc'
        simpa [f, evaluation, w] using hw'
      · simp [f, evaluation, w]
    obtain ⟨r', hr'J, hr'⟩ := extend_point i hi (w.comp f) J (by
      change J.comap (algebraMap (Polynomial (Base n)) D) ≤ _
      rw [hJf]
      exact (Ideal.ker_le_comap f).trans_eq (RingHom.comap_ker _ _))
    rw [hw, evaluate_point] at hr'
    have hc' : coordinates (n := n) r' = coordinates r := by
      funext k
      simpa [evaluation] using DFunLike.congr_fun hr' (C (MvPolynomial.X k))
    have hy : r' α = r α := by simpa [evaluation] using DFunLike.congr_fun hr' X
    have heq := fiber_unique (n := n) α h hm hr hc'.symm hy.symm
    exact heq.symm ▸ hr'J
  exact ⟨D ⧸ J, _, _, inferInstance, domain_idempotents _, hd, Ideal.Quotient.mkₐ ℂ J,
    Ideal.Quotient.liftₐ J p (fun _ hx ↦ lift s p hp hps hpr hx),
    Ideal.Quotient.liftₐ J q (fun _ hx ↦ lift t q hq hqt hqr hx), rfl, rfl⟩

end OpenFibers

private theorem select_factors (P : Polynomial (Polynomial ℂ)) (hm : P.Monic)
    (U : ℂ → Prop) (S : ℂ → ℂ → Prop)
    (stable : ∀ F : Polynomial (Polynomial ℂ), F.Monic → Irreducible F → F ∣ P →
      ∀ s t x y, U s → U t → (F.map (evalRingHom s)).eval x = 0 →
        (F.map (evalRingHom t)).eval y = 0 → (S s x ↔ S t y)) :
    ∃ Q : Polynomial (Polynomial ℂ), Q.Monic ∧ Q ∣ P ∧
      ∀ t, U t → ∀ y, (Q.map (evalRingHom t)).eval y = 0 ↔
        (P.map (evalRingHom t)).eval y = 0 ∧ S t y := by
  classical
  open UniqueFactorizationMonoid in
  let fac := normalizedFactors P
  have hprod : fac.prod = P :=
    (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hfac (F : Polynomial (Polynomial ℂ)) (hF : F ∈ fac) :
      F.Monic ∧ Irreducible F ∧ F ∣ P := by
    obtain ⟨hi, hn, hd⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hm.ne_zero).mp hF
    refine ⟨?_, hi, hd⟩
    rw [← hn, Monic, leadingCoeff_normalize, normalize_eq_one]
    exact hm.isUnit_leadingCoeff_of_dvd hd
  let chosen (F : Polynomial (Polynomial ℂ)) := ∃ s x, U s ∧
    (F.map (evalRingHom s)).eval x = 0 ∧ S s x
  let sel := fac.filter chosen
  have hsub : sel ≤ fac := Multiset.filter_le _ _
  have hroots (m : Multiset (Polynomial (Polynomial ℂ))) (t y : ℂ) :
      (m.prod.map (evalRingHom t)).eval y = 0 ↔
        ∃ F ∈ m, (F.map (evalRingHom t)).eval y = 0 := by
    change ((evalRingHom y).comp (mapRingHom (evalRingHom t))) m.prod = 0 ↔ _
    simp [map_multiset_prod, Multiset.mem_map]
  have hmon : sel.prod.Monic := by
    simpa using (monic_multiset_prod_of_monic sel id (fun F hF ↦
      (hfac F (Multiset.mem_of_le hsub hF)).1))
  refine ⟨sel.prod, hmon,
    hprod ▸ Multiset.prod_dvd_prod_of_le hsub, fun t ht y ↦ ?_⟩
  rw [← hprod, hroots, hroots]
  constructor
  · rintro ⟨F, hF, hy⟩
    obtain ⟨hFF, s, x, hs, hx, hS⟩ := Multiset.mem_filter.mp hF
    obtain ⟨hFm, hFi, hFd⟩ := hfac F hFF
    exact ⟨⟨F, hFF, hy⟩, (stable F hFm hFi hFd s t x y hs ht hx hy).mp hS⟩
  · rintro ⟨⟨F, hF, hy⟩, hy'⟩
    exact ⟨F, Multiset.mem_filter.mpr ⟨hF, t, y, ht, hy, hy'⟩, hy⟩


private noncomputable def rootFactor {n : ℕ} (P : Polynomial (Base n))
    (S : (Fin n → ℂ) → ℂ → Prop) (a : Fin n → ℂ) : Polynomial ℂ := by
  classical
  exact (((P.map (MvPolynomial.eval a)).roots.filter (S a)).map (fun y ↦ X - C y)).prod

private theorem specialize_factor {n : ℕ} (P : Polynomial (Base n))
    (S : (Fin n → ℂ) → ℂ → Prop) (a : Fin n → ℂ) (Q : Polynomial ℂ)
    (hP : (P.map (MvPolynomial.eval a)).Separable) (hQ : Q.Monic)
    (hdiv : Q ∣ P.map (MvPolynomial.eval a))
    (hr : ∀ y, Q.eval y = 0 ↔ (P.map (MvPolynomial.eval a)).eval y = 0 ∧ S a y) :
    Q = rootFactor P S a := by
  classical
  have hroots : Q.roots = (P.map (MvPolynomial.eval a)).roots.filter (S a) := by
    apply (Multiset.Nodup.ext (Polynomial.nodup_roots (hP.of_dvd hdiv))
      ((Polynomial.nodup_roots hP).filter (S a))).mpr
    intro y
    rw [Multiset.mem_filter, mem_roots hQ.ne_zero, mem_roots hP.ne_zero]
    exact hr y
  rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ, hroots]
  rfl

-- The selected roots on the open locus determine a global monic factor by interpolation.
private theorem global_factor {n : ℕ} (P : Polynomial (Base n)) (hm : P.Monic)
    (h : Base n) (hh : h ≠ 0)
    (S : (Fin n → ℂ) → ℂ → Prop)
    (line_factors : ∀ (a v : Fin n → ℂ), v ≠ 0 →
      ∃ Q : Polynomial (Polynomial ℂ), Q.Monic ∧ Q ∣ P.map (line a v) ∧
        ∀ t, MvPolynomial.eval (fun i ↦ a i + v i * t) h ≠ 0 →
          Q.map (evalRingHom t) = rootFactor P S (fun i ↦ a i + v i * t))
    (a₀ : Fin n → ℂ) (ha₀ : MvPolynomial.eval a₀ h ≠ 0) :
    ∃ Q : Polynomial (Base n), Q.Monic ∧ Q ∣ P ∧ Q.natDegree = (rootFactor P S a₀).natDegree := by
  classical
  let k := (rootFactor P S a₀).natDegree
  have hk (a : Fin n → ℂ) (ha : MvPolynomial.eval a h ≠ 0) :
      (rootFactor P S a).natDegree = k := by
    by_cases he : a = a₀
    · subst a
      rfl
    let v := fun i ↦ a i - a₀ i
    have hv : v ≠ 0 := fun hz ↦ he (funext fun i ↦ sub_eq_zero.mp (congrFun hz i))
    obtain ⟨Q, hQ, _, hQr⟩ := line_factors a₀ v hv
    have h₀ : Q.map (evalRingHom 0) = rootFactor P S a₀ := by
      simpa using hQr 0 (by simpa using ha₀)
    have h₁ : Q.map (evalRingHom 1) = rootFactor P S a := by
      simpa [v] using hQr 1 (by simpa [v] using ha)
    change _ = (rootFactor P S a₀).natDegree
    rw [← h₁, hQ.natDegree_map, ← h₀, hQ.natDegree_map]
  let M := P.support.sup fun j ↦ (P.coeff j).totalDegree
  have hM (j : ℕ) : (P.coeff j).totalDegree ≤ M := by
    by_cases he : j ∈ P.support
    · exact Finset.le_sup (f := fun j ↦ (P.coeff j).totalDegree) he
    · simp [notMem_support_iff.mp he]
  have haxis (r : Fin k) (i : Fin n) (a : Fin n → ℂ) :
      ∃ q : Polynomial ℂ, q.natDegree ≤ M ∧ ∀ t,
        MvPolynomial.eval (Function.update a i t) h ≠ 0 →
        (rootFactor P S (Function.update a i t)).coeff r.val = q.eval t := by
    let a' := Function.update a i 0
    let v : Fin n → ℂ := Function.update 0 i 1
    have hv : v ≠ 0 := fun hz ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun hz i)
    have he (t : ℂ) : (fun j ↦ a' j + v j * t) = Function.update a i t := by
      funext j
      by_cases hj : j = i <;> simp [hj, a', v, Function.update]
    obtain ⟨Q, _, hdiv, hQr⟩ := line_factors a' v hv
    refine ⟨Q.coeff r.val, coeff_degree_of_dvd ((hm.map (line a' v)).ne_zero)
      (fun j ↦ by rw [coeff_map]; exact (line_natDegree _ _ _).trans (hM j)) hdiv _, ?_⟩
    intro t ht
    simp_rw [he] at hQr
    rw [← hQr t ht, coeff_map]
    rfl
  have hinterp (r : Fin k) := grid_interpolation n M h hh
    (fun a ↦ (rootFactor P S a).coeff r.val) (fun i a _ ↦ haxis r i a)
  choose H hH F hF using hinterp
  let J := h * ∏ r, H r
  have hJ : J ≠ 0 := mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hH r)
  let Q : Polynomial (Base n) := X ^ k + ∑ r : Fin k, monomial r.val (F r)
  have hcoeff (j : ℕ) : Q.coeff j = if j = k then 1 else if hj : j < k then F ⟨j, hj⟩ else 0 := by
    simp only [Q, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial]
    by_cases hj : j < k
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
      · simp [hj, Nat.ne_of_lt hj]
      · intro b _ hb
        simp [show b.val ≠ j from fun he ↦ hb (Fin.ext he)]
      · simp
    · have he (r : Fin k) : r.val ≠ j := fun hz ↦ hj (hz ▸ r.isLt)
      simp [he, hj]
  have hd : Q.natDegree = k := by
    apply le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      simp [hcoeff, hj.ne', hj.not_gt]) (le_natDegree_of_ne_zero (by simp [hcoeff]))
  have hQ : Q.Monic := by rw [Monic, ← coeff_natDegree, hd, hcoeff, if_pos rfl]
  refine ⟨Q, hQ, (modByMonic_eq_zero_iff_dvd hQ).mp ?_, hd⟩
  apply Polynomial.ext
  intro j
  rw [coeff_zero]
  apply eq_zero_on_open hJ
  intro a ha
  have ha' : MvPolynomial.eval a h ≠ 0 := fun hz ↦ ha (by simp [J, hz])
  have hHa (r : Fin k) : MvPolynomial.eval a (H r) ≠ 0 := fun hz ↦ ha (by
    simp only [J, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hz, mul_zero])
  have he : Q.map (MvPolynomial.eval a) = rootFactor P S a := by
    ext j
    rw [coeff_map, hcoeff]
    have hmono : (rootFactor P S a).Monic := monic_multisetProd_X_sub_C _
    by_cases hj : j = k
    · subst j
      rw [if_pos rfl, map_one, ← hk a ha', coeff_natDegree, hmono.leadingCoeff]
    · rw [if_neg hj]
      by_cases hj' : j < k
      · simpa [hj'] using hF ⟨j, hj'⟩ a ha' (hHa ⟨j, hj'⟩)
      · rw [dif_neg hj', map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hk a ha']; omega)]
  have hdiv : rootFactor P S a ∣ P.map (MvPolynomial.eval a) := by
    rw [(IsAlgClosed.splits (P.map (MvPolynomial.eval a))).eq_prod_roots_of_monic (hm.map _)]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _))
  have hmon : (rootFactor P S a).Monic := monic_multisetProd_X_sub_C _
  have hrem := (modByMonic_eq_zero_iff_dvd hmon).mpr hdiv
  rw [← coeff_map, map_modByMonic _ hQ, he, hrem, coeff_zero]

private theorem normalized_case {n : ℕ} {D : Type u}
    [CommRing D] [Algebra ℂ D] [IsDomain D] [Algebra.FiniteType ℂ D]
    [Algebra (Base n) D] [IsScalarTower ℂ (Base n) D]
    [FaithfulSMul (Base n) D] [Module.Finite (Base n) D]
    (f g : D →ₐ[ℂ] ℂ) : CurveConn f g := by
  classical
  have hInt := Algebra.IsIntegral.of_finite (Base n) D
  obtain ⟨α, h, hh, hirr, hsep, hmultiples⟩ := primitive_data (R := Base n) (D := D)
  let P := minpoly (Base n) α
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  obtain ⟨f₀, hf₀, hf⟩ := curve_to_open h hh f
  obtain ⟨g₀, hg₀, hg⟩ := curve_to_open h hh g
  apply hf.trans
  apply CurveConn.trans _ hg.symm
  by_contra hng
  let S (a : Fin n → ℂ) (y : ℂ) := ∃ p : D →ₐ[ℂ] ℂ, coordinates (n := n) p = a ∧ p α = y ∧ CurveConn f₀ p
  have line_factors (a v : Fin n → ℂ) (hv : v ≠ 0) :
      ∃ Q : Polynomial (Polynomial ℂ), Q.Monic ∧ Q ∣ P.map (line a v) ∧
        ∀ t, MvPolynomial.eval (fun i ↦ a i + v i * t) h ≠ 0 →
          Q.map (evalRingHom t) = rootFactor P S (fun i ↦ a i + v i * t) := by
    let b (t : ℂ) := fun i ↦ a i + v i * t
    have hmaps (t : ℂ) : (P.map (line a v)).map (evalRingHom t) = P.map (MvPolynomial.eval (b t)) := by
      rw [map_map]
      congr 1
      exact RingHom.ext (line_eval a v t)
    have hsurj : Function.Surjective (line a v) := by
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra! hz
        exact hv (funext hz)
      exact line_surjective a v j hj
    have stable (F : Polynomial (Polynomial ℂ)) (hFm : F.Monic) (hFi : Irreducible F)
        (hFd : F ∣ P.map (line a v)) (s t x y : ℂ)
        (hs : MvPolynomial.eval (b s) h ≠ 0) (ht : MvPolynomial.eval (b t) h ≠ 0)
        (hx : (F.map (evalRingHom s)).eval x = 0)
        (hy : (F.map (evalRingHom t)).eval y = 0) : S (b s) x ↔ S (b t) y := by
      have bridge (s t x y : ℂ) (hs : MvPolynomial.eval (b s) h ≠ 0)
          (ht : MvPolynomial.eval (b t) h ≠ 0) (hx : (F.map (evalRingHom s)).eval x = 0)
          (hy : (F.map (evalRingHom t)).eval y = 0) : S (b s) x → S (b t) y := by
        rintro ⟨p, hp, hpx, hcp⟩
        obtain ⟨G, hG⟩ := map_dvd (mapRingHom (evalRingHom t)) hFd
        have hyr : (P.map (MvPolynomial.eval (b t))).eval y = 0 := by
          rw [← hmaps, show (P.map (line a v)).map (evalRingHom t) =
            F.map (evalRingHom t) * G from hG, eval_mul, hy, zero_mul]
        obtain ⟨q, hq, hqy⟩ := fiber_point (D := D) α (b t) y hyr
        refine ⟨q, hq, hqy, hcp.trans (line_factor_curve α h hmultiples a v hsurj F hFm hFi hFd
          s t p q (hp ▸ hs) (hq ▸ ht) hp hq ?_ ?_)⟩
        · rwa [hpx]
        · rwa [hqy]
      exact ⟨bridge s t x y hs ht hx hy, bridge t s y x ht hs hy hx⟩
    obtain ⟨Q, hQ, hdiv, hroots⟩ := select_factors (P.map (line a v)) (hm.map _)
      (fun t ↦ MvPolynomial.eval (b t) h ≠ 0) (fun t ↦ S (b t)) stable
    refine ⟨Q, hQ, hdiv, fun t ht ↦ specialize_factor P S (b t) _ (hsep _ ht) (hQ.map _) ?_ ?_⟩
    · rw [← hmaps]
      exact map_dvd (mapRingHom _) hdiv
    · intro y
      rw [← hmaps]
      exact hroots t ht y
  obtain ⟨Q, hQ, hdiv, hd⟩ := global_factor P hm h hh S
    line_factors (coordinates (n := n) f₀) hf₀
  let k := (rootFactor P S (coordinates (n := n) f₀)).natDegree
  have root_point (p : D →ₐ[ℂ] ℂ) : (P.map (MvPolynomial.eval (coordinates (n := n) p))).eval (p α) = 0 := by
    rw [← evaluation_eq, ← evaluate_point]
    change p (aeval α P) = 0
    rw [minpoly.aeval, map_zero]
  have kpos : 0 < k := by
    have hroot : (rootFactor P S (coordinates (n := n) f₀)).eval (f₀ α) = 0 := by
      classical
      rw [rootFactor, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
      exact Multiset.mem_map.mpr ⟨f₀ α, Multiset.mem_filter.mpr
        ⟨(mem_roots ((hm.map _).ne_zero)).mpr (root_point f₀),
        f₀, rfl, rfl, CurveConn.refl _⟩, by simp⟩
    have hmon : (rootFactor P S (coordinates (n := n) f₀)).Monic := monic_multisetProd_X_sub_C _
    exact natDegree_pos_of_monic_of_aeval_eq_zero hmon (by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hroot)
  have hk : (rootFactor P S (coordinates (n := n) g₀)).natDegree = k := by
    by_cases he : coordinates (n := n) g₀ = coordinates (n := n) f₀
    · rw [he]
    let v := fun i ↦ coordinates (n := n) g₀ i - coordinates (n := n) f₀ i
    have hv : v ≠ 0 := fun hz ↦ he (funext fun i ↦ sub_eq_zero.mp (congrFun hz i))
    obtain ⟨L, hL, _, hLe⟩ := line_factors (coordinates (n := n) f₀) v hv
    have h₀ : L.map (evalRingHom 0) = rootFactor P S (coordinates (n := n) f₀) := by
      simpa using hLe 0 (by simpa using hf₀)
    have h₁ : L.map (evalRingHom 1) = rootFactor P S (coordinates (n := n) g₀) := by
      simpa [v] using hLe 1 (by simpa [v] using hg₀)
    change _ = (rootFactor P S (coordinates (n := n) f₀)).natDegree
    rw [← h₁, hL.natDegree_map, ← h₀, hL.natDegree_map]
  have hnot : ¬ S (coordinates (n := n) g₀) (g₀ α) := by
    rintro ⟨p, hp, hy, hcp⟩
    exact hng ((fiber_unique (n := n) α h hmultiples hg₀ hp.symm hy.symm).symm ▸ hcp)
  have ksmall : k < P.natDegree := by
    rw [← hk]
    let T := (P.map (MvPolynomial.eval (coordinates (n := n) g₀))).roots
    have hgmem : g₀ α ∈ T := (mem_roots (hm.map _).ne_zero).mpr (root_point g₀)
    have hlt : T.filter (S (coordinates (n := n) g₀)) < T := by
      refine lt_of_le_of_ne (Multiset.filter_le _ _) fun he ↦ hnot ?_
      exact (Multiset.mem_filter.mp (he.symm ▸ hgmem)).2
    have ht : T.card = P.natDegree :=
      ((IsAlgClosed.splits (P.map (MvPolynomial.eval (coordinates (n := n) g₀)))).natDegree_eq_card_roots.symm).trans
        (hm.natDegree_map _)
    rw [← ht]
    change ((T.filter (S (coordinates (n := n) g₀))).map (fun y ↦ X - C y)).prod.natDegree < T.card
    rw [natDegree_multiset_prod_X_sub_C_eq_card]
    exact Multiset.card_lt_card hlt
  let ι := algebraMap (Base n) (FractionRing (Base n))
  have hdiv' := map_dvd (mapRingHom ι) hdiv
  have hone : IsUnit (Q.map ι) := by
    obtain ⟨W, hW⟩ := hdiv'
    rcases hirr.isUnit_or_isUnit hW with h | h
    · exact h
    · exfalso
      change P.map ι = Q.map ι * W at hW
      have hw : W.natDegree = 0 := natDegree_eq_of_degree_eq_some
        (isUnit_iff_degree_eq_zero.mp h)
      have ht := congrArg natDegree hW
      rw [natDegree_mul (hQ.map _).ne_zero h.ne_zero, hm.natDegree_map, hQ.natDegree_map,
        hw, add_zero, hd] at ht
      exact ksmall.ne ht.symm
  have hq1 := (hQ.map ι).isUnit_iff.mp hone
  have hz : Q.natDegree = 0 := by rw [← hQ.natDegree_map ι, hq1, natDegree_one]
  exact kpos.ne' (hd.symm.trans hz)

private theorem domain_case (D : Type u) [CommRing D] [Algebra ℂ D] [IsDomain D]
    [Algebra.FiniteType ℂ D] (f g : D →ₐ[ℂ] ℂ) : CurveConn f g := by
  obtain ⟨n, φ, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ D
  let : Algebra (Base n) D := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (Base n) D := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun z ↦ (φ.commutes z).symm)
  have : FaithfulSMul (Base n) D := (faithfulSMul_iff_algebraMap_injective (Base n) D).mpr hinj
  have : Module.Finite (Base n) D := hfin
  exact normalized_case (n := n) f g

end OMA.Mo320149

-- Credit: @mrcoven94
theorem OMA.solution : type_of% @OMA.S_mo_320149.main := by
  intro A _ _ hft hc f g
  exact OMA.Mo320149.connected_of_domains OMA.Mo320149.domain_case hc f g
