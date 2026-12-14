import OMAStatements.S_mo_511709

-- Problem: Weird fields; algebraic closure is obtained by adjoining roots of unity?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_511709.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial IntermediateField

namespace Mo511709

universe u

/-- Odd roots exist in a finite extension when all finite extensions have 2-power degree. -/
theorem odd_root {F : Type u} [Field F]
    (hQ : ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M],
      ∃ n : ℕ, Module.finrank F M = 2 ^ n)
    (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] (m : ℕ) (hm : Odd m) (a : L) :
    ∃ c : L, c ^ m = a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, zero_pow hm.pos.ne']⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) a) hm.pos
  have hbi : IsIntegral L b := Algebra.IsIntegral.isIntegral b
  have : FiniteDimensional L L⟮b⟯ := IntermediateField.adjoin.finiteDimensional hbi
  have : FiniteDimensional F L⟮b⟯ := Module.Finite.trans L L⟮b⟯
  obtain ⟨n, hn⟩ := hQ L⟮b⟯
  have hmul := Module.finrank_mul_finrank F L L⟮b⟯
  have hd : Module.finrank L L⟮b⟯ ∣ 2 ^ n := ⟨Module.finrank F L, by rw [← hn, ← hmul, mul_comm]⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hb' : (⟨b, IntermediateField.mem_adjoin_simple_self L b⟩ : L⟮b⟯) ^ m
      = algebraMap L L⟮b⟯ a := Subtype.ext hb
  have hN : (Algebra.norm L (⟨b, IntermediateField.mem_adjoin_simple_self L b⟩ : L⟮b⟯)) ^ m
      = a ^ (2 ^ i) := by
    rw [← map_pow, hb', Algebra.norm_algebraMap, hi]
  generalize Algebra.norm L (⟨b, IntermediateField.mem_adjoin_simple_self L b⟩ : L⟮b⟯) = c at hN
  have hcop : Nat.Coprime m (2 ^ i) := Nat.Coprime.pow_right i hm.coprime_two_right
  have hbez := Int.gcd_eq_gcd_ab (m : ℤ) ((2 ^ i : ℕ) : ℤ)
  rw [Int.gcd_natCast_natCast, hcop] at hbez
  refine ⟨a ^ (Int.gcdA m ((2 ^ i : ℕ) : ℤ)) * c ^ (Int.gcdB m ((2 ^ i : ℕ) : ℤ)), ?_⟩
  generalize Int.gcdA m ((2 ^ i : ℕ) : ℤ) = x at hbez
  generalize Int.gcdB m ((2 ^ i : ℕ) : ℤ) = y at hbez
  have e1 : (a ^ x) ^ m = a ^ ((m : ℤ) * x) := by
    rw [← zpow_natCast (a ^ x) m, ← zpow_mul, mul_comm]
  have e2 : (c ^ y) ^ m = a ^ (((2 ^ i : ℕ) : ℤ) * y) := by
    rw [← zpow_natCast (c ^ y) m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hN, zpow_mul,
      zpow_natCast]
  rw [mul_pow, e1, e2, ← zpow_add₀ ha, ← hbez]
  simp

section Abstract

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (h2 : (2 : Ω) = 0) {K : Subfield Ω} {α : Ω}
  (hαK : α ∉ K) (ht : α ^ 2 + α ∈ K) (hmax : ∀ E : Subfield Ω, K ≤ E → α ∉ E → E ≤ K)

include h2 hαK ht hmax in
theorem sqrtK (x : Ω) (hx : x ∈ K) : ∃ y ∈ K, y ^ 2 = x := by
  have : CharP Ω 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
  refine ⟨y, ?_, hy⟩
  have hE : K.comap (frobenius Ω 2) ≤ K := by
    apply hmax
    · intro z hz
      rw [Subfield.mem_comap, frobenius_def]
      exact pow_mem hz 2
    · intro h
      rw [Subfield.mem_comap, frobenius_def] at h
      apply hαK
      have := sub_mem ht h
      simpa using this
  apply hE
  rw [Subfield.mem_comap, frobenius_def, hy]
  exact hx

include h2 in
theorem two_K : (2 : K) = 0 := Subtype.ext (h2 : ((2 : K) : Ω) = 0)

include h2 hαK ht hmax in
theorem perfK : PerfectField K := by
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (two_K h2)
  have : PerfectRing K 2 := PerfectRing.ofSurjective K 2 (fun x => by
    obtain ⟨y, hy, hxy⟩ := sqrtK h2 hαK ht hmax x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa [frobenius_def] using hxy)⟩)
  exact PerfectRing.toPerfectField K 2

include h2 hαK ht hmax in
theorem gal_two_pow (N : IntermediateField K Ω) [FiniteDimensional K N] [IsGalois K N] :
    ∃ n : ℕ, Module.finrank K N = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← IsGalois.card_aut_eq_finrank K N, ← IsPGroup.iff_card]
  by_contra hnot
  have h2N : (2 : N) = 0 := Subtype.ext (h2 : ((2 : N) : Ω) = 0)
  have hprop : ∀ Q : Sylow 2 (N ≃ₐ[K] N), ∃ a : N, (a : Ω) = α ∧
      ∀ f ∈ (Q : Subgroup (N ≃ₐ[K] N)), f a = a := by
    intro Q
    have hQ : (Q : Subgroup (N ≃ₐ[K] N)) ≠ ⊤ := by
      intro h
      apply hnot
      intro g
      obtain ⟨k, hk⟩ := Q.isPGroup' ⟨g, h ▸ Subgroup.mem_top g⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    have hF : IntermediateField.fixedField (Q : Subgroup (N ≃ₐ[K] N)) ≠ ⊥ := by
      intro h
      have := IntermediateField.fixingSubgroup_fixedField (Q : Subgroup (N ≃ₐ[K] N))
      rw [h, IntermediateField.fixingSubgroup_bot] at this
      exact hQ this.symm
    by_contra hcon
    apply hF
    rw [eq_bot_iff]
    intro y hy
    have hE : ((IntermediateField.fixedField (Q : Subgroup (N ≃ₐ[K] N))).map N.val).toSubfield
        ≤ K := by
      apply hmax
      · intro x hx
        exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
      · intro hα
        obtain ⟨a, ha, haα⟩ := hα
        exact hcon ⟨a, haα, (IntermediateField.mem_fixedField_iff _ a).mp ha⟩
    have hyK : (y : Ω) ∈ K := hE ⟨y, hy, rfl⟩
    exact IntermediateField.mem_bot.mpr ⟨⟨y, hyK⟩, Subtype.ext rfl⟩
  obtain ⟨Q0⟩ := (inferInstance : Nonempty (Sylow 2 (N ≃ₐ[K] N)))
  obtain ⟨a, haα, -⟩ := hprop Q0
  have habot : a ∉ (⊥ : IntermediateField K N) := by
    intro h
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    apply hαK
    rw [← haα, ← hx]
    exact x.2
  rw [IsGalois.mem_bot_iff_fixed] at habot
  push Not at habot
  obtain ⟨g, hg⟩ := habot
  have hroot : ∀ f : N ≃ₐ[K] N, f a = a ∨ f a = a + 1 := by
    intro f
    have h1 : a ^ 2 + a = algebraMap K N ⟨α ^ 2 + α, ht⟩ := Subtype.ext (by
      show (a : Ω) ^ 2 + a = α ^ 2 + α
      rw [haα])
    have h3 : (f a) ^ 2 + f a = a ^ 2 + a := by
      rw [← map_pow, ← map_add, h1, f.commutes]
    have h4 : (f a - a) * (f a - a - 1) = 0 := by
      linear_combination h3 + (-(f a) + a ^ 2 + a - a * f a) * h2N
    rcases mul_eq_zero.mp h4 with h | h
    · left; exact sub_eq_zero.mp h
    · right; linear_combination h
  have hga : g a = a + 1 := (hroot g).resolve_left hg
  have hgg : g (g a) = a := by
    rw [hga, map_add, map_one, hga]; linear_combination h2N
  have heven : ∀ q : ℕ, (g ^ (2 * q)) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have : g ^ (2 * (q + 1)) = g ^ (2 * q) * (g * g) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by ring, pow_add, pow_two]
      rw [this, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hgg, ih]
  obtain ⟨k, m, hm, hcard⟩ :=
    Nat.exists_eq_two_pow_mul_odd (n := Nat.card (N ≃ₐ[K] N)) Nat.card_pos.ne'
  obtain ⟨q, rfl⟩ := hm
  have hha : (g ^ (2 * q + 1)) a = a + 1 := by
    rw [pow_succ, AlgEquiv.mul_apply, hga, map_add, map_one, heven q]
  have hpow : (g ^ (2 * q + 1)) ^ (2 ^ k) = 1 := by
    rw [← pow_mul, mul_comm, ← hcard, pow_card_eq_one']
  have hP : IsPGroup 2 (Subgroup.zpowers (g ^ (2 * q + 1))) := by
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨k, Subtype.ext ?_⟩
    show ((g ^ (2 * q + 1)) ^ i) ^ (2 ^ k) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast, hpow, one_zpow]
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  obtain ⟨a', ha', hfix⟩ := hprop Q
  have haa : a' = a := Subtype.ext (ha'.trans haα.symm)
  rw [haa] at hfix
  have := hfix _ (hQ (Subgroup.mem_zpowers _))
  rw [hha] at this
  simp at this

include h2 hαK ht hmax in
theorem ext_two_pow (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ n : ℕ, Module.finrank K L = 2 ^ n := by
  have := perfK h2 hαK ht hmax
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, Algebra.IsAlgebraic.trans K L _⟩
  have : Normal K (AlgebraicClosure L) := IsAlgClosure.normal K _
  let φ : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  have e : L ≃ₐ[K] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hd := IntermediateField.finrank_dvd_of_le_right (AlgHom.fieldRange_le_normalClosure φ)
  have : IsGalois K (IntermediateField.normalClosure K L (AlgebraicClosure L)) := ⟨⟩
  let ψ : IntermediateField.normalClosure K L (AlgebraicClosure L) →ₐ[K] Ω := IsAlgClosed.lift
  have e2 : IntermediateField.normalClosure K L (AlgebraicClosure L) ≃ₐ[K] ψ.fieldRange :=
    AlgEquiv.ofInjectiveField ψ
  have : FiniteDimensional K ψ.fieldRange := e2.toLinearEquiv.finiteDimensional
  have : IsGalois K ψ.fieldRange := IsGalois.of_algEquiv e2
  obtain ⟨n, hn⟩ := gal_two_pow h2 hαK ht hmax ψ.fieldRange
  rw [← e.toLinearEquiv.finrank_eq, e2.toLinearEquiv.finrank_eq, hn] at hd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨j, hj⟩

include h2 hαK ht hmax in
theorem divMod : OMA.S_mo_511709.DivisibleModuloTorsion K := by
  intro L _ _ _
  have := perfK h2 hαK ht hmax
  have h2L : (2 : L) = 0 := by
    rw [← map_ofNat (algebraMap K L) 2, two_K h2, map_zero]
  have : CharP L 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : PerfectField L := Algebra.IsAlgebraic.perfectField K
  have : PerfectRing L 2 := PerfectField.toPerfectRing 2
  have hsq : ∀ a : L, ∃ c : L, c ^ 2 = a := fun a => by
    obtain ⟨c, hc⟩ := surjective_frobenius L 2 a
    exact ⟨c, by rwa [frobenius_def] at hc⟩
  have hall : ∀ k m : ℕ, Odd m → ∀ a : L, ∃ c : L, c ^ (2 ^ k * m) = a := by
    intro k
    induction k with
    | zero =>
      intro m hm a
      simpa using odd_root (F := K) (fun M _ _ _ => ext_two_pow h2 hαK ht hmax M) L m hm a
    | succ k ih =>
      intro m hm a
      obtain ⟨c, hc⟩ := ih m hm a
      obtain ⟨d, hd⟩ := hsq c
      have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      exact ⟨d, by rw [e, pow_mul, hd, hc]⟩
  refine ⟨rootableByOfPowLeftSurj _ _ ?_⟩
  intro n hn q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨c, hc⟩ := hall k m hm (u : L)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hc
    exact u.ne_zero hc.symm
  refine ⟨QuotientGroup.mk (Units.mk0 c hc0), ?_⟩
  show (QuotientGroup.mk (Units.mk0 c hc0) : Lˣ ⧸ CommGroup.torsion Lˣ) ^ (2 ^ k * m) = _
  rw [← QuotientGroup.mk_pow]
  congr 1
  ext
  simpa using hc

include h2 hαK ht in
theorem notListed (hτ : ∀ n : ℕ, 0 < n → (α ^ 2 + α) ^ n ≠ 1) :
    ¬ OMA.S_mo_511709.ListedClass K := by
  rintro (hac | hrc | ⟨F, hF, hfin, hAlg, halg⟩)
  · have hdeg : (X ^ 2 + X - C (⟨α ^ 2 + α, ht⟩ : K) : K[X]).natDegree = 2 := by
      compute_degree!
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 + X - C (⟨α ^ 2 + α, ht⟩ : K) : K[X])
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num)).ne'
    simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hr
    have hr' : (r : Ω) ^ 2 + r - (α ^ 2 + α) = 0 := by
      simpa using congrArg Subtype.val hr
    have h4 : ((r : Ω) - α) * (r - α - 1) = 0 := by
      linear_combination hr' + (-(r : Ω) + α ^ 2 + α - α * r) * h2
    rcases mul_eq_zero.mp h4 with h | h
    · apply hαK
      rw [← sub_eq_zero.mp h]
      exact r.2
    · apply hαK
      have : α = r - 1 := by linear_combination -h
      rw [this]
      exact sub_mem r.2 (one_mem K)
  · have hs : IsSumSq (1 * 1 + 0 : K) := IsSumSq.sq_add 1 IsSumSq.zero
    have := hrc.toIsSemireal.one_add_ne_zero hs
    apply this
    have h2K := two_K (K := K) h2
    linear_combination h2K
  · let := hF
    let := hAlg
    have hτ0 : (⟨α ^ 2 + α, ht⟩ : K) ≠ 0 := by
      intro h
      have h0 : α * (α + 1) = 0 := by
        have := congrArg Subtype.val h
        simp only [ZeroMemClass.coe_zero] at this
        linear_combination this
      rcases mul_eq_zero.mp h0 with h | h
      · exact hαK (h ▸ zero_mem K)
      · apply hαK
        have : α = -1 := by linear_combination h
        rw [this]
        exact neg_mem (one_mem K)
    have hint : IsIntegral F (⟨α ^ 2 + α, ht⟩ : K) := (halg.isAlgebraic _).isIntegral
    have := IntermediateField.adjoin.finiteDimensional hint
    have : Finite F⟮(⟨α ^ 2 + α, ht⟩ : K)⟯ := Module.finite_of_finite F
    have hu0 : (⟨_, IntermediateField.mem_adjoin_simple_self F (⟨α ^ 2 + α, ht⟩ : K)⟩ :
        F⟮(⟨α ^ 2 + α, ht⟩ : K)⟯) ≠ 0 := fun h => hτ0 (congrArg Subtype.val h)
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite (Units.mk0 _ hu0)).exists_pow_eq_one
    apply hτ n hn
    have h1 := congrArg
      (fun v : (F⟮(⟨α ^ 2 + α, ht⟩ : K)⟯)ˣ => (((v : F⟮(⟨α ^ 2 + α, ht⟩ : K)⟯) : K) : Ω)) hpow
    simpa using h1

end Abstract

section Concrete

abbrev k0 : Type u := ULift.{u} (ZMod 2)

theorem two_k0 : (2 : k0.{u}) = 0 := by
  have := CharP.cast_eq_zero k0.{u} 2
  exact_mod_cast this

theorem two_alg (A : Type u) [CommRing A] [Algebra k0.{u} A] : (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap k0.{u} A) 2, two_k0, map_zero]

noncomputable def shift : k0.{u}[X] →+* k0.{u}[X] :=
  (Polynomial.algEquivAevalXAddC (1 : k0.{u})).toAlgHom.toRingHom

theorem shift_inj : Function.Injective (shift.{u}) :=
  (Polynomial.algEquivAevalXAddC (1 : k0.{u})).injective

theorem shift_X : shift.{u} X = X + 1 := by
  simp [shift]

noncomputable def sig : RatFunc k0.{u} →+* RatFunc k0.{u} :=
  IsLocalization.map (M := nonZeroDivisors k0.{u}[X]) (T := nonZeroDivisors k0.{u}[X])
    (RatFunc k0.{u}) shift
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective shift shift_inj)

theorem sig_X : sig.{u} (algebraMap k0.{u}[X] (RatFunc k0.{u}) X)
    = algebraMap k0.{u}[X] (RatFunc k0.{u}) X + 1 := by
  rw [sig, IsLocalization.map_eq, shift_X, map_add, map_one]

theorem exists_field : ∃ (K : Subfield (AlgebraicClosure (RatFunc k0.{u})))
    (α : AlgebraicClosure (RatFunc k0.{u})),
    α ∉ K ∧ α ^ 2 + α ∈ K ∧ (∀ E : Subfield (AlgebraicClosure (RatFunc k0.{u})),
      K ≤ E → α ∉ E → E ≤ K) ∧ (∀ n : ℕ, 0 < n → (α ^ 2 + α) ^ n ≠ 1) := by
  have h2 : (2 : RatFunc k0.{u}) = 0 := two_alg _
  have hfix : sig.{u} ((algebraMap k0.{u}[X] (RatFunc k0.{u}) X) ^ 2
      + algebraMap k0.{u}[X] (RatFunc k0.{u}) X)
      = (algebraMap k0.{u}[X] (RatFunc k0.{u}) X) ^ 2
        + algebraMap k0.{u}[X] (RatFunc k0.{u}) X := by
    rw [map_add, map_pow, sig_X]
    linear_combination (algebraMap k0.{u}[X] (RatFunc k0.{u}) X + 1) * h2
  generalize hx : algebraMap k0.{u}[X] (RatFunc k0.{u}) X = x at hfix
  have hsx : sig.{u} x = x + 1 := by rw [← hx, sig_X]
  have hτ : (algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x) ^ 2
      + algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x
      ∈ (RingHom.eqLocusField sig.{u} (RingHom.id _)).map
        (algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u}))) :=
    Subfield.mem_map.mpr ⟨x ^ 2 + x, hfix, by simp⟩
  have hα : algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x
      ∉ (RingHom.eqLocusField sig.{u} (RingHom.id _)).map
        (algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u}))) := by
    intro h
    obtain ⟨y, hy, hyα⟩ := Subfield.mem_map.mp h
    have hyx : y = x := (algebraMap (RatFunc k0.{u}) _).injective hyα
    rw [hyx] at hy
    have hy' : sig.{u} x = x := hy
    rw [hsx] at hy'
    simp at hy'
  obtain ⟨K, -, hK⟩ := zorn_le_nonempty₀
    {E : Subfield (AlgebraicClosure (RatFunc k0.{u})) |
      (algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x) ^ 2
      + algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x ∈ E ∧
      algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u})) x ∉ E} (by
    intro c hc hchain y hy
    refine ⟨sSup c, ⟨(le_sSup hy : y ≤ sSup c) (hc hy).1, ?_⟩, fun z hz => le_sSup hz⟩
    rw [Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn]
    rintro ⟨s, hs, hαs⟩
    exact (hc hs).2 hαs) _ ⟨hτ, hα⟩
  refine ⟨K, _, hK.1.2, hK.1.1, fun E hKE hαE => hK.2 ⟨hKE hK.1.1, hαE⟩ hKE, ?_⟩
  intro n hn h
  have hpoly : ((X ^ 2 + X : k0.{u}[X])) ^ n = 1 := by
    apply RatFunc.algebraMap_injective k0.{u}
    apply (algebraMap (RatFunc k0.{u}) (AlgebraicClosure (RatFunc k0.{u}))).injective
    simpa [hx] using h
  have := congrArg (Polynomial.eval 0) hpoly
  simp [hn.ne'] at this

end Concrete

end Mo511709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) := by
  intro hmain
  obtain ⟨K, α, hαK, ht, hmax, hτ⟩ := Mo511709.exists_field
  have h2 := Mo511709.two_alg (AlgebraicClosure (RatFunc Mo511709.k0))
  exact Mo511709.notListed h2 hαK ht hτ ((hmain K).2.mp (Mo511709.divMod h2 hαK ht hmax))
