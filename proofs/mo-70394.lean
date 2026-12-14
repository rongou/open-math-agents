import OMAStatements.S_mo_70394

namespace OMA.S_mo_70394

/-! ### Part 1: Structure of AGL_1(F_p) and its transitive subgroups -/

private lemma agl1_toPerm_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (AGL1.toPerm p) := by
  intro g h hgh
  have h0 : AGL1.toPerm p g 0 = AGL1.toPerm p h 0 := by rw [hgh]
  have h1 : AGL1.toPerm p g 1 = AGL1.toPerm p h 1 := by rw [hgh]
  change (g.a : ZMod p) * 0 + g.b = (h.a : ZMod p) * 0 + h.b at h0
  change (g.a : ZMod p) * 1 + g.b = (h.a : ZMod p) * 1 + h.b at h1
  simp only [mul_zero, zero_add] at h0
  simp only [mul_one, h0, add_right_cancel_iff] at h1
  exact congrArg₂ AGL1.mk (Units.ext h1) h0

private lemma agl1_linPart_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (AGL1.linPart p) :=
  fun a => ⟨⟨a, 0⟩, rfl⟩

private lemma agl1_linPart_ker (p : ℕ) [Fact p.Prime] :
    (AGL1.linPart p).ker = AGL1.transSubgroup p := by
  ext g
  rfl

private lemma agl1_conj_transElem (p : ℕ) [Fact p.Prime] (g : AGL1 p) (b : ZMod p) :
    g * AGL1.transElem p b * g⁻¹ = AGL1.transElem p ((AGL1.linPart p g : ZMod p) * b) := by
  apply congrArg₂ AGL1.mk
  · change g.a * 1 * g.a⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  · change ((g.a * 1 : (ZMod p)ˣ) : ZMod p) * (-((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * g.b) +
        ((g.a : ZMod p) * b + g.b) = (g.a : ZMod p) * b
    rw [mul_one]
    have hmul : (g.a : ZMod p) * ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv g.a
    calc (g.a : ZMod p) * (-((g.a⁻¹ : (ZMod p)ˣ) : ZMod p) * g.b) + ((g.a : ZMod p) * b + g.b)
        = -(((g.a : ZMod p) * ((g.a⁻¹ : (ZMod p)ˣ) : ZMod p)) * g.b) + (g.a : ZMod p) * b + g.b := by
            ring
      _ = (g.a : ZMod p) * b := by rw [hmul]; ring

private lemma agl1_transElem_pow (p : ℕ) [Fact p.Prime] (c : ZMod p) (m : ℕ) :
    (AGL1.transElem p c) ^ m = AGL1.transElem p ((m : ZMod p) * c) := by
  induction m with
  | zero =>
    apply congrArg₂ AGL1.mk rfl
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply congrArg₂ AGL1.mk
    · change (1 : (ZMod p)ˣ) * 1 = 1; exact mul_one 1
    · change (1 : ZMod p) * c + (m : ZMod p) * c = (((m + 1 : ℕ) : ZMod p) * c)
      push_cast
      ring

private lemma agl1_trans_le_of_nonzero {p : ℕ} [Fact p.Prime] {H : Subgroup (AGL1 p)}
    {c : ZMod p} (hc : c ≠ 0) (ht : AGL1.transElem p c ∈ H) :
    AGL1.transSubgroup p ≤ H := by
  intro g hg
  have hga : g.a = 1 := hg
  have hge : g = AGL1.transElem p g.b := congrArg₂ AGL1.mk hga rfl
  rw [hge]
  let q : ZMod p := g.b * c⁻¹
  have hq : (q.val : ZMod p) * c = g.b := by
    rw [ZMod.natCast_zmod_val]
    calc (g.b * c⁻¹) * c = g.b * (c⁻¹ * c) := by ring
      _ = g.b := by rw [inv_mul_cancel₀ hc, mul_one]
  rw [← hq, ← agl1_transElem_pow]
  exact H.pow_mem ht q.val

private lemma agl1_transitive_contains_trans {p : ℕ} [Fact p.Prime]
    (H : Subgroup (AGL1 p)) (hH : AGL1.IsTransitive H) :
    AGL1.transSubgroup p ≤ H := by
  by_cases hall : ∀ g ∈ H, g.a = 1
  · intro g hg
    obtain ⟨h, hh, h0⟩ := hH 0 g.b
    change (h.a : ZMod p) * 0 + h.b = g.b at h0
    simp only [mul_zero, zero_add] at h0
    have heq : g = h := congrArg₂ AGL1.mk (hg.trans (hall h hh).symm) h0.symm
    rwa [heq]
  · push Not at hall
    obtain ⟨g, hgH, hga⟩ := hall
    have hsub_ne : (g.a : ZMod p) - 1 ≠ 0 := by
      intro h0
      exact hga (Units.ext (sub_eq_zero.mp h0))
    let x₀ : ZMod p := -((g.a : ZMod p) - 1)⁻¹ * g.b
    have hfix : AGL1.toPerm p g x₀ = x₀ := by
      change (g.a : ZMod p) * (-((g.a : ZMod p) - 1)⁻¹ * g.b) + g.b =
        -((g.a : ZMod p) - 1)⁻¹ * g.b
      have hmul : ((g.a : ZMod p) - 1) * ((g.a : ZMod p) - 1)⁻¹ = 1 := mul_inv_cancel₀ hsub_ne
      calc (g.a : ZMod p) * (-((g.a : ZMod p) - 1)⁻¹ * g.b) + g.b
          = -(((g.a : ZMod p) - 1) * ((g.a : ZMod p) - 1)⁻¹) * g.b +
              g.b - ((g.a : ZMod p) - 1)⁻¹ * g.b := by ring
        _ = -((g.a : ZMod p) - 1)⁻¹ * g.b := by rw [hmul]; ring
    obtain ⟨h, hhH, hmove⟩ := hH x₀ (x₀ + 1)
    let t : AGL1 p := g⁻¹ * (h * g * h⁻¹)
    have htH : t ∈ H := H.mul_mem (H.inv_mem hgH) (H.mul_mem (H.mul_mem hhH hgH) (H.inv_mem hhH))
    have hta : t.a = 1 := by
      change g.a⁻¹ * (h.a * g.a * h.a⁻¹) = 1
      calc g.a⁻¹ * (h.a * g.a * h.a⁻¹)
          = (g.a⁻¹ * g.a) * (h.a * h.a⁻¹) := by
              rw [mul_comm h.a g.a, mul_assoc, ← mul_assoc g.a⁻¹ g.a]
        _ = 1 := by simp
    have hte : t = AGL1.transElem p t.b := congrArg₂ AGL1.mk hta rfl
    have htb : t.b ≠ 0 := by
      intro hb0
      have ht1 : t = 1 := congrArg₂ AGL1.mk hta hb0
      have hact : AGL1.toPerm p t (x₀ + 1) = x₀ + 1 := by
        rw [ht1, map_one]; rfl
      have hact2 : AGL1.toPerm p t (x₀ + 1) = AGL1.toPerm p g⁻¹ (x₀ + 1) := by
        dsimp only [t]
        rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ← hmove]
        have hinv : AGL1.toPerm p h⁻¹ (AGL1.toPerm p h x₀) = x₀ := by
          rw [map_inv]; exact (AGL1.toPerm p h).symm_apply_apply x₀
        rw [hinv, hfix, hmove]
      rw [hact2] at hact
      have hgfix2 : AGL1.toPerm p g (x₀ + 1) = x₀ + 1 := by
        have := congrArg (AGL1.toPerm p g) hact
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
        exact this.symm
      change (g.a : ZMod p) * (x₀ + 1) + g.b = x₀ + 1 at hgfix2
      change (g.a : ZMod p) * x₀ + g.b = x₀ at hfix
      have hdiff : (g.a : ZMod p) - 1 = 0 := by
        calc (g.a : ZMod p) - 1
            = ((g.a : ZMod p) * (x₀ + 1) + g.b) - ((g.a : ZMod p) * x₀ + g.b) - 1 := by ring
          _ = (x₀ + 1) - x₀ - 1 := by rw [hgfix2, hfix]
          _ = 0 := by ring
      exact hsub_ne hdiff
    exact agl1_trans_le_of_nonzero htb (hte ▸ htH)

private lemma agl1_transitive_abelian_iff {p : ℕ} [Fact p.Prime]
    (H : Subgroup (AGL1 p)) (hH : AGL1.IsTransitive H) :
    (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ = h₂ * h₁) ↔ H = AGL1.transSubgroup p := by
  have hle := agl1_transitive_contains_trans H hH
  constructor
  · intro hab
    apply le_antisymm _ hle
    intro h hh
    have ht1 : AGL1.transElem p 1 ∈ H := hle rfl
    have hcomm := hab h hh (AGL1.transElem p 1) ht1
    have hconj : h * AGL1.transElem p 1 * h⁻¹ = AGL1.transElem p 1 := by
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    rw [agl1_conj_transElem] at hconj
    have hb := congrArg AGL1.b hconj
    change (h.a : ZMod p) * 1 = 1 at hb
    rw [mul_one] at hb
    exact Units.ext hb
  · rintro rfl h₁ h₁m h₂ h₂m
    apply congrArg₂ AGL1.mk
    · rw [h₁m, h₂m]
    · rw [h₁m, h₂m]
      simp only [Units.val_one, one_mul]
      exact add_comm _ _

/-! ### Part 2: Kummer map on F^x / (F^x)^{p-1} and local field cardinality (p-1)^2 -/

private lemma kummerCocycle_indep {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (a : Fˣ) (α β : Kˣ)
    (hα : α ^ m = Units.map (algebraMap F K).toMonoidHom a)
    (hβ : β ^ m = Units.map (algebraMap F K).toMonoidHom a)
    (hfix : ∀ u : Kˣ, u ^ m = 1 → ∀ σ : K ≃ₐ[F] K, σ (u : K) = (u : K)) :
    kummerCocycle a α hα hfix = kummerCocycle a β hβ hfix := by
  ext σ
  have hratio : (α * β⁻¹) ^ m = 1 := by
    rw [mul_pow, inv_pow, hα, hβ, mul_inv_cancel]
  have hσ := hfix (α * β⁻¹) hratio σ
  have hσ' : σ (α : K) * (σ (β : K))⁻¹ = (α : K) * (β : K)⁻¹ := by
    have h1 : σ ((α : K) * (β : K)⁻¹) = (α : K) * (β : K)⁻¹ := by
      simpa [Units.val_mul, Units.val_inv_eq_inv_val] using hσ
    rwa [map_mul, map_inv₀] at h1
  simp only [kummerCocycle, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.coe_map]
  change σ (α : K) * (α : K)⁻¹ = σ (β : K) * (β : K)⁻¹
  have hα0 : (α : K) ≠ 0 := α.ne_zero
  have hβ0 : (β : K) ≠ 0 := β.ne_zero
  have hσβ0 : σ (β : K) ≠ 0 := fun hz => hβ0 (σ.injective (hz.trans (map_zero σ).symm))
  have hcross : σ (α : K) * (β : K) = (α : K) * σ (β : K) := by
    have h2 := congrArg (fun x => x * (σ (β : K) * (β : K))) hσ'
    have hL : σ (α : K) * (σ (β : K))⁻¹ * (σ (β : K) * (β : K)) = σ (α : K) * (β : K) := by
      field_simp [hσβ0]
    have hR : (α : K) * (β : K)⁻¹ * (σ (β : K) * (β : K)) = (α : K) * σ (β : K) := by
      field_simp [hβ0]
    rw [hL, hR] at h2
    exact h2
  field_simp [hα0, hβ0]
  linear_combination hcross

private lemma part2a_kummerMap (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K]
    (hfix : ∀ u : Kˣ, u ^ (p - 1) = 1 → ∀ σ : K ≃ₐ[F] K, σ (u : K) = (u : K))
    (hroot : ∀ a : Fˣ, ∃ α : Kˣ, α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a) :
    ∃ Φ : (Fˣ ⧸ powSubgroup F (p - 1)) →* ((K ≃ₐ[F] K) →* muSubgroup K (p - 1)),
      (∀ (a : Fˣ) (α : Kˣ) (hα : α ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom a),
        Φ (QuotientGroup.mk a) = kummerCocycle a α hα hfix) ∧
      ((∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ c : F, algebraMap F K c = x) →
        Function.Injective Φ) := by
  let ψ : Fˣ →* ((K ≃ₐ[F] K) →* muSubgroup K (p - 1)) :=
    { toFun := fun a => kummerCocycle a (Classical.choose (hroot a)) (Classical.choose_spec (hroot a)) hfix
      map_one' := by
        have h1 : (1 : Kˣ) ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom 1 := by simp
        rw [kummerCocycle_indep 1 _ 1 (Classical.choose_spec (hroot 1)) h1 hfix]
        ext σ
        simp [kummerCocycle]
      map_mul' := fun a b => by
        let α := Classical.choose (hroot a)
        let β := Classical.choose (hroot b)
        have hα := Classical.choose_spec (hroot a)
        have hβ := Classical.choose_spec (hroot b)
        have hαβ : (α * β) ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom (a * b) := by
          rw [mul_pow, hα, hβ, map_mul]
        rw [kummerCocycle_indep (a * b) _ (α * β) (Classical.choose_spec (hroot (a * b))) hαβ hfix]
        ext σ
        simp only [kummerCocycle, MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          Subgroup.coe_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
        change σ ((α : K) * (β : K)) * ((α : K) * (β : K))⁻¹ =
          (σ (α : K) * (α : K)⁻¹) * (σ (β : K) * (β : K)⁻¹)
        rw [map_mul, mul_inv]
        ring }
  have hker : powSubgroup F (p - 1) ≤ ψ.ker := by
    rintro a ⟨b, rfl⟩
    change ψ (b ^ (p - 1)) = 1
    let β : Kˣ := Units.map (algebraMap F K).toMonoidHom b
    have hβ : β ^ (p - 1) = Units.map (algebraMap F K).toMonoidHom (b ^ (p - 1)) :=
      (map_pow _ b (p - 1)).symm
    let α := Classical.choose (hroot (b ^ (p - 1)))
    have hα := Classical.choose_spec (hroot (b ^ (p - 1)))
    change kummerCocycle (b ^ (p - 1)) α hα hfix = 1
    rw [kummerCocycle_indep (b ^ (p - 1)) α β hα hβ hfix]
    ext σ
    simp only [kummerCocycle, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
      Subgroup.coe_one, Units.val_one, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
    change σ (algebraMap F K (b : F)) * (algebraMap F K (b : F))⁻¹ = 1
    rw [AlgEquiv.commutes]
    have hne : algebraMap F K (b : F) ≠ 0 := fun hz =>
      b.ne_zero ((algebraMap F K).injective (hz.trans (map_zero _).symm))
    exact mul_inv_cancel₀ hne
  let Φ := QuotientGroup.lift (powSubgroup F (p - 1)) ψ hker
  refine ⟨Φ, ?_, ?_⟩
  · intro a α hα
    change ψ a = kummerCocycle a α hα hfix
    exact kummerCocycle_indep a _ α (Classical.choose_spec (hroot a)) hα hfix
  · intro hgal
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H a =>
      have hψa : ψ a = 1 := hq
      let α := Classical.choose (hroot a)
      have hα := Classical.choose_spec (hroot a)
      have hαfix : ∀ σ : K ≃ₐ[F] K, σ (α : K) = (α : K) := by
        intro σ
        have h1 : (ψ a σ : Kˣ) = 1 := by
          have := congrArg (fun f => (f σ : Kˣ)) hψa
          exact this
        have h2 : σ (α : K) * (α : K)⁻¹ = 1 := by
          have := congrArg Units.val h1
          simpa [α, ψ, kummerCocycle, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map] using this
        exact mul_inv_eq_one₀ α.ne_zero |>.mp h2
      obtain ⟨c, hc⟩ := hgal (α : K) hαfix
      have hc0 : c ≠ 0 := by
        intro hz
        rw [hz, map_zero] at hc
        exact α.ne_zero hc.symm
      let cu : Fˣ := Units.mk0 c hc0
      have hpow : cu ^ (p - 1) = a := by
        apply Units.ext
        apply (algebraMap F K).injective
        rw [Units.val_pow_eq_pow_val, map_pow]
        have hcu : algebraMap F K (cu : F) = (α : K) := hc
        rw [hcu]
        have hαval := congrArg Units.val hα
        simpa [α, Units.val_pow_eq_pow_val, Units.coe_map] using hαval
      exact (QuotientGroup.eq_one_iff a).mpr ⟨cu, hpow⟩

private lemma nat_card_cyclic_quot_pow {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (d : ℕ) (hd : 0 < d) (hdvd : d ∣ Fintype.card kˣ) :
    Nat.card (kˣ ⧸ powSubgroup k d) = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord : orderOf g = Fintype.card kˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q, hq⟩ := hdvd
  let φ : kˣ →* Multiplicative (ZMod d) :=
    { toFun := fun x =>
        let k := Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg x))
        Multiplicative.ofAdd (k : ZMod d)
      map_one' := by
        have hspec := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (hg 1))
        have hdvd1 : Fintype.card kˣ ∣ Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg 1)) := by
          rw [← hord]; exact orderOf_dvd_of_pow_eq_one hspec
        have hdvd2 : d ∣ Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg 1)) :=
          dvd_trans ⟨q, hq⟩ hdvd1
        have h0 : ((Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg 1)) : ℕ) : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff _ d).mpr hdvd2
        change Multiplicative.ofAdd ((Classical.choose _ : ℕ) : ZMod d) = Multiplicative.ofAdd 0
        rw [h0]
      map_mul' := fun x y => by
        let kx := Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg x))
        let ky := Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg y))
        let kxy := Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg (x * y)))
        have hx : g ^ kx = x := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (hg x))
        have hy : g ^ ky = y := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (hg y))
        have hxy : g ^ kxy = x * y := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (hg (x * y)))
        have heq : g ^ kxy = g ^ (kx + ky) := by rw [pow_add, hx, hy, hxy]
        have hmod : kxy ≡ kx + ky [MOD orderOf g] :=
          (pow_eq_pow_iff_modEq (x := g)).mp heq
        have hmod_d : kxy ≡ kx + ky [MOD d] := hmod.of_dvd (hord.symm ▸ ⟨q, hq⟩)
        have hz : (kxy : ZMod d) = (kx : ZMod d) + (ky : ZMod d) := by
          rw [← Nat.cast_add]
          exact (ZMod.natCast_eq_natCast_iff kxy (kx + ky) d).mpr hmod_d
        change Multiplicative.ofAdd (kxy : ZMod d) =
          Multiplicative.ofAdd ((kx : ZMod d) + (ky : ZMod d))
        rw [hz] }
  have hφ_g : ∀ m : ℕ, φ (g ^ m) = Multiplicative.ofAdd (m : ZMod d) := by
    intro m
    let k := Classical.choose (mem_powers_iff_mem_zpowers.mpr (hg (g ^ m)))
    have hk : g ^ k = g ^ m := Classical.choose_spec (mem_powers_iff_mem_zpowers.mpr (hg (g ^ m)))
    have hmod : k ≡ m [MOD orderOf g] := (pow_eq_pow_iff_modEq (x := g)).mp hk
    have hmod_d : k ≡ m [MOD d] := hmod.of_dvd (hord.symm ▸ ⟨q, hq⟩)
    change Multiplicative.ofAdd (k : ZMod d) = Multiplicative.ofAdd (m : ZMod d)
    congr 1
    exact (ZMod.natCast_eq_natCast_iff k m d).mpr hmod_d
  have hsurj : Function.Surjective φ := by
    intro z
    refine ⟨g ^ (Multiplicative.toAdd z).val, ?_⟩
    rw [hφ_g]
    have : NeZero d := ⟨Nat.ne_of_gt hd⟩
    simp
  have hker : φ.ker = powSubgroup k d := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg x)
      rw [← hk] at hx
      change φ (g ^ k) = 1 at hx
      rw [hφ_g] at hx
      have h0 : (k : ZMod d) = 0 := Multiplicative.ofAdd.injective hx
      obtain ⟨m, rfl⟩ := (ZMod.natCast_eq_zero_iff k d).mp h0
      refine ⟨g ^ m, ?_⟩
      rw [← pow_mul, mul_comm]; exact hk
    · rintro ⟨y, rfl⟩
      change φ (y ^ d) = 1
      rw [map_pow]
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg y)
      rw [← hk, hφ_g]
      change Multiplicative.ofAdd (d • (k : ZMod d)) = Multiplicative.ofAdd 0
      simp [nsmul_eq_mul]
  have heq := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  rw [← hker, Nat.card_congr heq.toEquiv]
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma part2b_localField_card (p : ℕ) [Fact p.Prime] (F k : Type*) [Field F] [Field k]
    [Fintype k] [CharP k p]
    (v : Fˣ →* Multiplicative ℤ) (hv : Function.Surjective v)
    (res : v.ker →* kˣ) (hres : Function.Surjective res)
    (hdiv : ∀ u ∈ res.ker, ∃ w ∈ res.ker, w ^ (p - 1) = u) :
    Nat.card (Fˣ ⧸ powSubgroup F (p - 1)) = (p - 1) ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hd_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p - 1) := ⟨Nat.ne_of_gt hd_pos⟩
  obtain ⟨π, hπ⟩ := hv (Multiplicative.ofAdd (1 : ℤ))
  have hunit_mem : ∀ x : Fˣ, x * π ^ (-(Multiplicative.toAdd (v x))) ∈ v.ker := by
    intro x
    change v (x * π ^ (-(Multiplicative.toAdd (v x)))) = 1
    rw [map_mul, map_zpow, hπ]
    change Multiplicative.ofAdd (Multiplicative.toAdd (v x) + (-(Multiplicative.toAdd (v x))) * 1) =
      Multiplicative.ofAdd 0
    simp
  let uPart : Fˣ →* v.ker :=
    { toFun := fun x => ⟨x * π ^ (-(Multiplicative.toAdd (v x))), hunit_mem x⟩
      map_one' := by
        ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change (x * y) * π ^ (-(Multiplicative.toAdd (v (x * y)))) =
          (x * π ^ (-(Multiplicative.toAdd (v x)))) * (y * π ^ (-(Multiplicative.toAdd (v y))))
        rw [map_mul, toAdd_mul, neg_add, zpow_add]
        exact mul_mul_mul_comm x y _ _ }
  let θ : Fˣ →* Multiplicative (ZMod (p - 1)) × (kˣ ⧸ powSubgroup k (p - 1)) :=
    { toFun := fun x =>
        (Multiplicative.ofAdd ((Multiplicative.toAdd (v x) : ℤ) : ZMod (p - 1)),
         QuotientGroup.mk (res (uPart x)))
      map_one' := by
        ext
        · simp
        · simp
      map_mul' := fun x y => by
        ext
        · change Multiplicative.ofAdd (((Multiplicative.toAdd (v (x * y)) : ℤ) : ZMod (p - 1))) =
            Multiplicative.ofAdd (((Multiplicative.toAdd (v x) : ℤ) : ZMod (p - 1)) +
              ((Multiplicative.toAdd (v y) : ℤ) : ZMod (p - 1)))
          rw [map_mul, toAdd_mul, Int.cast_add]
        · change QuotientGroup.mk (res (uPart (x * y))) =
            QuotientGroup.mk (res (uPart x)) * QuotientGroup.mk (res (uPart y))
          rw [map_mul, map_mul, QuotientGroup.mk_mul] }
  have hθ_surj : Function.Surjective θ := by
    rintro ⟨a, b⟩
    induction b using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨u, hu⟩ := hres y
      let m : ℤ := ((Multiplicative.toAdd a).val : ℤ)
      refine ⟨π ^ m * u.1, ?_⟩
      have hv_el : v (π ^ m * u.1) = Multiplicative.ofAdd m := by
        rw [map_mul, map_zpow, hπ, u.2, mul_one]
        change Multiplicative.ofAdd (m * 1) = Multiplicative.ofAdd m
        simp
      have hu_el : uPart (π ^ m * u.1) = u := by
        apply Subtype.ext
        change (π ^ m * u.1) * π ^ (-(Multiplicative.toAdd (v (π ^ m * u.1)))) = u.1
        rw [hv_el, toAdd_ofAdd, mul_comm (π ^ m) u.1, mul_assoc, ← zpow_add, add_neg_cancel,
          zpow_zero, mul_one]
      apply Prod.ext
      · change Multiplicative.ofAdd ((Multiplicative.toAdd (v (π ^ m * u.1)) : ℤ) : ZMod (p - 1)) = a
        rw [hv_el, toAdd_ofAdd]
        dsimp only [m]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · change QuotientGroup.mk (res (uPart (π ^ m * u.1))) = QuotientGroup.mk y
        rw [hu_el, hu]
  have hθ_ker : θ.ker = powSubgroup F (p - 1) := by
    ext x
    constructor
    · intro hx
      have h1 : ((Multiplicative.toAdd (v x) : ℤ) : ZMod (p - 1)) = 0 := by
        have := congrArg Prod.fst hx
        exact Multiplicative.ofAdd.injective this
      have h2 : res (uPart x) ∈ powSubgroup k (p - 1) := by
        have := congrArg Prod.snd hx
        exact (QuotientGroup.eq_one_iff _).mp this
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p - 1)).mp h1
      obtain ⟨y, hy⟩ := h2
      obtain ⟨w₁, hw₁⟩ := hres y
      have hres_ker : uPart x * (w₁ ^ (p - 1))⁻¹ ∈ res.ker := by
        change res (uPart x * (w₁ ^ (p - 1))⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hw₁, hy, mul_inv_cancel]
      obtain ⟨w₂, hw₂ker, hw₂pow⟩ := hdiv _ hres_ker
      refine ⟨π ^ q * w₁.1 * w₂.1, ?_⟩
      have hu_eq : (uPart x : Fˣ) = w₁.1 ^ (p - 1) * w₂.1 ^ (p - 1) := by
        have hmul := congrArg Subtype.val hw₂pow
        simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv] at hmul
        calc (uPart x : Fˣ)
            = w₁.1 ^ (p - 1) * ((uPart x : Fˣ) * (w₁.1 ^ (p - 1))⁻¹) := by
                rw [mul_comm (uPart x : Fˣ), ← mul_assoc, mul_inv_cancel, one_mul]
          _ = w₁.1 ^ (p - 1) * w₂.1 ^ (p - 1) := by rw [hmul]
      have hx_eq : x = π ^ (Multiplicative.toAdd (v x)) * (uPart x : Fˣ) := by
        change x = π ^ (Multiplicative.toAdd (v x)) * (x * π ^ (-(Multiplicative.toAdd (v x))))
        rw [mul_comm x, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      rw [hx_eq, hq, hu_eq, mul_pow, mul_pow]
      have hπpow : (π ^ q) ^ (p - 1) = π ^ ((p - 1 : ℕ) * q : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      rw [hπpow, mul_assoc]
    · rintro ⟨z, rfl⟩
      apply Prod.ext
      · change Multiplicative.ofAdd ((Multiplicative.toAdd (v (z ^ (p - 1))) : ℤ) : ZMod (p - 1)) = 1
        rw [map_pow, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul]
        rfl
      · change QuotientGroup.mk (res (uPart (z ^ (p - 1)))) = 1
        rw [map_pow, map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨res (uPart z), rfl⟩
  have heq := QuotientGroup.quotientKerEquivOfSurjective θ hθ_surj
  rw [← hθ_ker, Nat.card_congr heq.toEquiv, Nat.card_prod]
  have hcard1 : Nat.card (Multiplicative (ZMod (p - 1))) = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  obtain ⟨f, _, hkf⟩ := FiniteField.card k p
  have hk_units : Fintype.card kˣ = p ^ (f : ℕ) - 1 := by
    rw [Fintype.card_units, hkf]
  have hdvd : (p - 1) ∣ Fintype.card kˣ := by
    rw [hk_units]
    have h := Nat.sub_dvd_pow_sub_pow p 1 (f : ℕ)
    simpa only [one_pow] using h
  have hcard2 : Nat.card (kˣ ⧸ powSubgroup k (p - 1)) = p - 1 :=
    nat_card_cyclic_quot_pow (p - 1) hd_pos hdvd
  rw [hcard1, hcard2, sq]

/-! ### Part 3: Canonical character chi : Gal(K/F) -> F_p^x on G-stable F_p-lines -/

private lemma asQuot_smul_p_eq_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : K ⧸ artinSchreierIm K p) : p • d = 0 := by
  induction d using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hp0 : p • x = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
    rw [hp0]
    rfl

private lemma asQuot_zmod_smul_injective {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : K ⧸ artinSchreierIm K p} (hd : d ≠ 0) :
    Function.Injective (fun c : ZMod p => c.val • d) := by
  intro c₁ c₂ heq
  have hsub : (c₁ - c₂).val • d = 0 := by
    have h1 : c₁.val • d = c₂.val • d := heq
    have h2 : (c₁.val : ZMod p) = c₁ := ZMod.natCast_zmod_val c₁
    have h3 : (c₂.val : ZMod p) = c₂ := ZMod.natCast_zmod_val c₂
    have hmod : ∀ a b : ℕ, (a : ZMod p) = (b : ZMod p) → a • d = b • d := by
      intro a b hab
      have hdiv := (ZMod.natCast_eq_natCast_iff a b p).mp hab
      wlog hle : b ≤ a generalizing a b
      · exact (this b a hab.symm hdiv.symm (le_of_not_ge hle)).symm
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hdiv.symm
      have ha : a = b + p * t := by omega
      rw [ha, add_nsmul, mul_nsmul d p t, asQuot_smul_p_eq_zero p d, smul_zero, add_zero]
    have hsum : ((c₁ - c₂).val + c₂.val) • d = c₁.val • d := by
      apply hmod
      push_cast
      rw [ZMod.natCast_zmod_val, h2, h3, sub_add_cancel]
    rw [add_nsmul, h1] at hsum
    exact add_right_cancel (hsum.trans (zero_add _).symm)
  by_contra hne
  have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul : ((c₁ - c₂)⁻¹.val * (c₁ - c₂).val : ℕ) • d = d := by
    have h1 : (((c₁ - c₂)⁻¹.val * (c₁ - c₂).val : ℕ) : ZMod p) = (1 : ℕ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne0]
    have hmod : ((c₁ - c₂)⁻¹.val * (c₁ - c₂).val) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ 1 p).mp h1
    have hle : 1 ≤ (c₁ - c₂)⁻¹.val * (c₁ - c₂).val := by
      have hpos1 : 0 < (c₁ - c₂)⁻¹.val := Nat.pos_of_ne_zero (fun h =>
        inv_ne_zero hne0 (by rw [← ZMod.natCast_zmod_val (c₁ - c₂)⁻¹, h, Nat.cast_zero]))
      have hpos2 : 0 < (c₁ - c₂).val := Nat.pos_of_ne_zero (fun h =>
        hne0 (by rw [← ZMod.natCast_zmod_val (c₁ - c₂), h, Nat.cast_zero]))
      exact Nat.mul_pos hpos1 hpos2
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq1 : (c₁ - c₂)⁻¹.val * (c₁ - c₂).val = 1 + p * t := by omega
    rw [heq1, add_nsmul, one_nsmul, mul_nsmul d p t, asQuot_smul_p_eq_zero p d, smul_zero, add_zero]
  rw [mul_nsmul', hsub, smul_zero] at hmul
  exact hd hmul.symm

private lemma asQuot_smul_mul {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : K ⧸ artinSchreierIm K p) (a b : ZMod p) :
    a.val • (b.val • d) = (a * b).val • d := by
  rw [← mul_nsmul']
  have h1 : ((a.val * b.val : ℕ) : ZMod p) = ((a * b).val : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hmod := (ZMod.natCast_eq_natCast_iff (a.val * b.val) (a * b).val p).mp h1
  rcases le_total (a * b).val (a.val * b.val) with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq : a.val * b.val = (a * b).val + p * t := by omega
    rw [heq, add_nsmul, mul_nsmul d p t, asQuot_smul_p_eq_zero p d, smul_zero, add_zero]
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq : (a * b).val = a.val * b.val + p * t := by omega
    rw [heq, add_nsmul, mul_nsmul d p t, asQuot_smul_p_eq_zero p d, smul_zero, add_zero]

private lemma part3a_asChar (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K] [CharP K p]
    (d : K ⧸ artinSchreierIm K p) (hd : d ≠ 0)
    (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, asQuotAct p σ d = c.val • d) :
    ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
      (∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = (χ σ : ZMod p).val • d) ∧
      (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
        asQuotAct p σ (u.val.val • d) = (χ σ : ZMod p).val • (u.val.val • d)) ∧
      (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = d) := by
  have hinj := asQuot_zmod_smul_injective p hd
  have hcomp : ∀ (σ τ : K ≃ₐ[F] K) (x : K ⧸ artinSchreierIm K p),
      asQuotAct p (σ * τ) x = asQuotAct p σ (asQuotAct p τ x) := by
    intro σ τ x
    induction x using QuotientAddGroup.induction_on with
    | H y => rfl
  have hone : ∀ x : K ⧸ artinSchreierIm K p, asQuotAct p (1 : K ≃ₐ[F] K) x = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y => rfl
  have hc_ne : ∀ σ : K ≃ₐ[F] K, Classical.choose (hstab σ) ≠ 0 := by
    intro σ hc0
    have hact := Classical.choose_spec (hstab σ)
    rw [hc0, ZMod.val_zero, zero_nsmul] at hact
    have hback := congrArg (asQuotAct p σ⁻¹) hact
    rw [← hcomp, inv_mul_cancel, hone, map_zero] at hback
    exact hd hback
  let χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ :=
    { toFun := fun σ => Units.mk0 (Classical.choose (hstab σ)) (hc_ne σ)
      map_one' := by
        apply Units.ext
        apply hinj
        change (Classical.choose (hstab 1)).val • d = (1 : ZMod p).val • d
        rw [← Classical.choose_spec (hstab 1), hone]
        have hp1 : (1 : ZMod p).val = 1 := ZMod.val_one p
        rw [hp1, one_smul]
      map_mul' := fun σ τ => by
        apply Units.ext
        apply hinj
        let cσ := Classical.choose (hstab σ)
        let cτ := Classical.choose (hstab τ)
        have hσ : asQuotAct p σ d = cσ.val • d := Classical.choose_spec (hstab σ)
        have hτ : asQuotAct p τ d = cτ.val • d := Classical.choose_spec (hstab τ)
        have hστ : asQuotAct p (σ * τ) d = (Classical.choose (hstab (σ * τ))).val • d :=
          Classical.choose_spec (hstab (σ * τ))
        change (Classical.choose (hstab (σ * τ))).val • d = (cσ * cτ).val • d
        rw [← hστ, hcomp, hτ, map_nsmul, hσ, asQuot_smul_mul, mul_comm] }
  have hχ_act : ∀ σ : K ≃ₐ[F] K, asQuotAct p σ d = (χ σ : ZMod p).val • d :=
    fun σ => Classical.choose_spec (hstab σ)
  refine ⟨χ, ⟨hχ_act, ?_, ?_⟩, ?_⟩
  · intro u σ
    rw [map_nsmul, hχ_act σ, asQuot_smul_mul, mul_comm, ← asQuot_smul_mul]
  · constructor
    · intro h1 σ
      rw [hχ_act σ, h1, MonoidHom.one_apply, Units.val_one, ZMod.val_one p, one_smul]
    · intro hfix
      ext σ
      apply hinj
      dsimp only
      rw [← hχ_act σ, hfix σ, MonoidHom.one_apply, Units.val_one, ZMod.val_one p, one_smul]
  · intro χ' ⟨hχ'_act, _, _⟩
    ext σ
    apply hinj
    dsimp only
    rw [← hχ'_act σ, hχ_act σ]

private lemma kummerQuot_pow_p_eq_one {K : Type*} [Field K] (p : ℕ)
    (d : Kˣ ⧸ powSubgroup K p) : d ^ p = 1 := by
  induction d using QuotientGroup.induction_on with
  | H x =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

private lemma kummerQuot_zmod_pow_injective {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    {d : Kˣ ⧸ powSubgroup K p} (hd : d ≠ 1) :
    Function.Injective (fun c : ZMod p => d ^ c.val) := by
  intro c₁ c₂ heq
  have hmod : ∀ a b : ℕ, (a : ZMod p) = (b : ZMod p) → d ^ a = d ^ b := by
    intro a b hab
    have hdiv := (ZMod.natCast_eq_natCast_iff a b p).mp hab
    wlog hle : b ≤ a generalizing a b
    · exact (this b a hab.symm hdiv.symm (le_of_not_ge hle)).symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hdiv.symm
    have ha : a = b + p * t := by omega
    rw [ha, pow_add, pow_mul, kummerQuot_pow_p_eq_one p d, one_pow, mul_one]
  have hsub : d ^ (c₁ - c₂).val = 1 := by
    have hsum : d ^ ((c₁ - c₂).val + c₂.val) = d ^ c₁.val := by
      apply hmod
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
    dsimp only at heq
    rw [pow_add, heq] at hsum
    have h := congrArg (· * (d ^ c₂.val)⁻¹) hsum
    simpa [mul_assoc] using h
  by_contra hne
  have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul : d ^ ((c₁ - c₂).val * (c₁ - c₂)⁻¹.val) = d := by
    have h1 : (((c₁ - c₂).val * (c₁ - c₂)⁻¹.val : ℕ) : ZMod p) = (1 : ℕ) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_inv_cancel₀ hne0]
    rw [hmod _ 1 h1, pow_one]
  rw [pow_mul, hsub, one_pow] at hmul
  exact hd hmul.symm

private lemma kummerQuot_pow_mul {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (d : Kˣ ⧸ powSubgroup K p) (a b : ZMod p) :
    (d ^ a.val) ^ b.val = d ^ (a * b).val := by
  rw [← pow_mul]
  have h1 : ((a.val * b.val : ℕ) : ZMod p) = ((a * b).val : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hmod := (ZMod.natCast_eq_natCast_iff (a.val * b.val) (a * b).val p).mp h1
  rcases le_total (a * b).val (a.val * b.val) with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have heq : a.val * b.val = (a * b).val + p * t := by omega
    rw [heq, pow_add, pow_mul d p t, kummerQuot_pow_p_eq_one p d, one_pow, mul_one]
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have heq : (a * b).val = a.val * b.val + p * t := by omega
    rw [heq, pow_add, pow_mul d p t, kummerQuot_pow_p_eq_one p d, one_pow, mul_one]

private lemma part3b_kummerChar (p : ℕ) [Fact p.Prime] (F K : Type*) [Field F] [Field K]
    [Algebra F K]
    (d : Kˣ ⧸ powSubgroup K p) (hd : d ≠ 1)
    (hstab : ∀ σ : K ≃ₐ[F] K, ∃ c : ZMod p, kummerQuotAct p σ d = d ^ c.val) :
    ∃! χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ,
      (∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d ^ (χ σ : ZMod p).val) ∧
      (∀ (u : (ZMod p)ˣ) (σ : K ≃ₐ[F] K),
        kummerQuotAct p σ (d ^ u.val.val) = (d ^ u.val.val) ^ (χ σ : ZMod p).val) ∧
      (χ = 1 ↔ ∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d) := by
  have hinj := kummerQuot_zmod_pow_injective p hd
  have hcomp : ∀ (σ τ : K ≃ₐ[F] K) (x : Kˣ ⧸ powSubgroup K p),
      kummerQuotAct p (σ * τ) x = kummerQuotAct p σ (kummerQuotAct p τ x) := by
    intro σ τ x
    induction x using QuotientGroup.induction_on with
    | H y => rfl
  have hone : ∀ x : Kˣ ⧸ powSubgroup K p, kummerQuotAct p (1 : K ≃ₐ[F] K) x = x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H y => rfl
  have hc_ne : ∀ σ : K ≃ₐ[F] K, Classical.choose (hstab σ) ≠ 0 := by
    intro σ hc0
    have hact := Classical.choose_spec (hstab σ)
    rw [hc0, ZMod.val_zero, pow_zero] at hact
    have hback := congrArg (kummerQuotAct p σ⁻¹) hact
    rw [← hcomp, inv_mul_cancel, hone, map_one] at hback
    exact hd hback
  let χ : (K ≃ₐ[F] K) →* (ZMod p)ˣ :=
    { toFun := fun σ => Units.mk0 (Classical.choose (hstab σ)) (hc_ne σ)
      map_one' := by
        apply Units.ext
        apply hinj
        change d ^ (Classical.choose (hstab 1)).val = d ^ (1 : ZMod p).val
        rw [← Classical.choose_spec (hstab 1), hone, ZMod.val_one p, pow_one]
      map_mul' := fun σ τ => by
        apply Units.ext
        apply hinj
        let cσ := Classical.choose (hstab σ)
        let cτ := Classical.choose (hstab τ)
        have hσ : kummerQuotAct p σ d = d ^ cσ.val := Classical.choose_spec (hstab σ)
        have hτ : kummerQuotAct p τ d = d ^ cτ.val := Classical.choose_spec (hstab τ)
        have hστ : kummerQuotAct p (σ * τ) d = d ^ (Classical.choose (hstab (σ * τ))).val :=
          Classical.choose_spec (hstab (σ * τ))
        change d ^ (Classical.choose (hstab (σ * τ))).val = d ^ (cσ * cτ).val
        rw [← hστ, hcomp, hτ, map_pow, hσ, kummerQuot_pow_mul] }
  have hχ_act : ∀ σ : K ≃ₐ[F] K, kummerQuotAct p σ d = d ^ (χ σ : ZMod p).val :=
    fun σ => Classical.choose_spec (hstab σ)
  refine ⟨χ, ⟨hχ_act, ?_, ?_⟩, ?_⟩
  · intro u σ
    rw [map_pow, hχ_act σ, kummerQuot_pow_mul, mul_comm, ← kummerQuot_pow_mul]
  · constructor
    · intro h1 σ
      rw [hχ_act σ, h1, MonoidHom.one_apply, Units.val_one, ZMod.val_one p, pow_one]
    · intro hfix
      ext σ
      apply hinj
      dsimp only
      rw [← hχ_act σ, hfix σ, MonoidHom.one_apply, Units.val_one, ZMod.val_one p, pow_one]
  · intro χ' ⟨hχ'_act, _, _⟩
    ext σ
    apply hinj
    dsimp only
    rw [← hχ'_act σ, hχ_act σ]

/-! ### Part 4: Artin-Schreier and Kummer pairing compatibility -/

private lemma part4a_asPairing (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K]
    [Field L] [Algebra K L] [Algebra F L] [CharP L p]
    (α y : L) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b : (ZMod p)ˣ)
    (hτα : τ α = α + 1) (hτy : τ y = y)
    (hconj : ∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x))
    (hσα : σ α = ((b : ZMod p).val : L) * α + y) :
    a * b = 1 := by
  have hτpow_α : ∀ m : ℕ, (τ ^ m) α = α + (m : L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, hτα, map_natCast]
      push_cast
      ring
  have hτpow_y : ∀ m : ℕ, (τ ^ m) y = y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hτy]
  have hLHS : σ (τ α) = σ α + 1 := by
    rw [hτα, map_add, map_one]
  have hRHS : σ (τ α) = σ α + (((a : ZMod p).val * (b : ZMod p).val : ℕ) : L) := by
    rw [hconj α, hσα, map_add, map_mul, map_natCast, hτpow_α, hτpow_y]
    push_cast
    ring
  have h1 : (((a : ZMod p).val * (b : ZMod p).val : ℕ) : L) = (1 : L) :=
    add_left_cancel (hRHS.symm.trans hLHS)
  have h2 : (((a : ZMod p).val * (b : ZMod p).val : ℕ) : ZMod p) = 1 := by
    have hsub : (((((a : ZMod p).val * (b : ZMod p).val : ℕ) : ℤ) - 1 : ℤ) : L) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      exact sub_eq_zero.mpr h1
    have hmod := (CharP.intCast_eq_zero_iff L p _).mp hsub
    have hz : (((((a : ZMod p).val * (b : ZMod p).val : ℕ) : ℤ) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hmod
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hz
    exact sub_eq_zero.mp hz
  apply Units.ext
  simpa only [Units.val_mul, Units.val_one, Nat.cast_mul, ZMod.natCast_zmod_val] using h2

private lemma part4b_kummerPairing (p : ℕ) [Fact p.Prime] (F K L : Type*) [Field F] [Field K]
    [Field L] [Algebra K L] [Algebra F L]
    (α y ζ : Lˣ) (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[F] L) (a b e : (ZMod p)ˣ)
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (hτζ : τ (ζ : L) = (ζ : L))
    (hτα : τ (α : L) = (ζ : L) * (α : L)) (hτy : τ (y : L) = (y : L))
    (hconj : ∀ x : L, σ (τ x) = (τ ^ (a : ZMod p).val) (σ x))
    (hσζ : σ (ζ : L) = ((ζ ^ (e : ZMod p).val : Lˣ) : L))
    (hσα : σ (α : L) = ((α ^ (b : ZMod p).val * y : Lˣ) : L)) :
    a * b = e := by
  have hτpow_ζ : ∀ m : ℕ, (τ ^ m) (ζ : L) = (ζ : L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτζ]
  have hτpow_α : ∀ m : ℕ, (τ ^ m) (α : L) = (ζ : L) ^ m * (α : L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hτζ, hτα]
      rw [pow_succ']
      ring
  have hτpow_y : ∀ m : ℕ, (τ ^ m) (y : L) = (y : L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτy]
  have hLHS : σ (τ (α : L)) = (ζ : L) ^ (e : ZMod p).val * σ (α : L) := by
    rw [hτα, map_mul, hσζ, Units.val_pow_eq_pow_val]
  have hRHS : σ (τ (α : L)) = (ζ : L) ^ ((a : ZMod p).val * (b : ZMod p).val) * σ (α : L) := by
    rw [hconj (α : L), hσα]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hτpow_α, hτpow_y]
    rw [mul_pow, ← pow_mul]
    ring
  have hσα0 : σ (α : L) ≠ 0 := fun hz => α.ne_zero (σ.injective (hz.trans (map_zero σ).symm))
  have hζeq_L : (ζ : L) ^ ((a : ZMod p).val * (b : ZMod p).val) = (ζ : L) ^ (e : ZMod p).val :=
    mul_right_cancel₀ hσα0 (hRHS.symm.trans hLHS)
  have hζeq : ζ ^ ((a : ZMod p).val * (b : ZMod p).val) = ζ ^ (e : ZMod p).val := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using hζeq_L
  have hord : orderOf ζ = p := by
    have hdvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζp
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | hp
    · exact absurd (orderOf_eq_one_iff.mp h1) hζ1
    · exact hp
  have hmod : (a : ZMod p).val * (b : ZMod p).val ≡ (e : ZMod p).val [MOD p] := by
    have hmod' : (a : ZMod p).val * (b : ZMod p).val ≡ (e : ZMod p).val [MOD orderOf ζ] :=
      (pow_eq_pow_iff_modEq (x := ζ)).mp hζeq
    rwa [hord] at hmod'
  have hz : (((a : ZMod p).val * (b : ZMod p).val : ℕ) : ZMod p) = ((e : ZMod p).val : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  apply Units.ext
  simpa only [Units.val_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hz

end OMA.S_mo_70394

theorem OMA.solution : type_of% @OMA.S_mo_70394.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    exact ⟨OMA.S_mo_70394.agl1_toPerm_injective p,
      OMA.S_mo_70394.agl1_linPart_surjective p,
      OMA.S_mo_70394.agl1_linPart_ker p,
      OMA.S_mo_70394.agl1_conj_transElem p,
      fun H hH => ⟨OMA.S_mo_70394.agl1_transitive_contains_trans H hH,
        OMA.S_mo_70394.agl1_transitive_abelian_iff H hH⟩⟩
  · exact fun p _ F K _ _ _ hfix hroot =>
      OMA.S_mo_70394.part2a_kummerMap p F K hfix hroot
  · exact fun p _ F k _ _ _ _ v hv res hres hdiv =>
      OMA.S_mo_70394.part2b_localField_card p F k v hv res hres hdiv
  · exact fun p _ F K _ _ _ _ d hd hstab =>
      OMA.S_mo_70394.part3a_asChar p F K d hd hstab
  · exact fun p _ F K _ _ _ d hd hstab =>
      OMA.S_mo_70394.part3b_kummerChar p F K d hd hstab
  · exact fun p _ F K L _ _ _ _ _ _ α y τ σ a b hτα hτy hconj hσα =>
      OMA.S_mo_70394.part4a_asPairing p F K L α y τ σ a b hτα hτy hconj hσα
  · exact fun p _ F K L _ _ _ _ _ α y ζ τ σ a b e hζp hζ1 hτζ hτα hτy hconj hσζ hσα =>
      OMA.S_mo_70394.part4b_kummerPairing p F K L α y ζ τ σ a b e hζp hζ1 hτζ hτα hτy hconj hσζ hσα
