import OMAReductions.R_mo_158476_R1

-- Step mo-158476.R1.H2: hypothesis H2 of reduction mo-158476.R1
-- Credit: @MatEE404
-- H2 := a Sylow q-subgroup P of order q or q^2 is central when, for every other prime r of the
-- order, no two powers r^b, r^a (b < a, r^a | n) agree mod q and no two powers of q agree mod r.
-- Proof: P is abelian. Counting fixed points of a p-group acting by conjugation on a group of
-- prime-power order t^m gives t^m = t^c mod p for the fixed subgroup of order t^c, so the tests
-- force c = m. Hence every Sylow r-subgroup of N(P) centralizes P, so N(P) = C(P), and Burnside's
-- transfer theorem gives a normal complement K. P fixes a Sylow r-subgroup of K for each r (their
-- number divides |K|, prime to q) and centralizes it by the same count, so P centralizes K and
-- G = K P.

namespace OMA.M158476

variable {G : Type} [Group G]

/-- conjugation action of `H` on a subgroup `X` it normalizes -/
def cact (H X : Subgroup G) (hc : ∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X) : MulAction H X where
  smul h x := ⟨h * x * h⁻¹, hc h h.2 x x.2⟩
  one_smul x := Subtype.ext (by
    change ((1 : H) : G) * x * ((1 : H) : G)⁻¹ = x
    simp)
  mul_smul a b x := Subtype.ext (by
    change ((a * b : H) : G) * x * ((a * b : H) : G)⁻¹ = (a : G) * ((b : G) * x * (b : G)⁻¹) * (a : G)⁻¹
    simp only [Subgroup.coe_mul, mul_inv_rev]
    group)

lemma fix_all [Finite G] (H X : Subgroup G) (s t m : ℕ) [Fact s.Prime] (hH : IsPGroup s H)
    (ht : t.Prime) (hX : Nat.card X = t ^ m) (hc : ∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X)
    (hno : ∀ c, c < m → t ^ c % s ≠ t ^ m % s) : ∀ h ∈ H, ∀ x ∈ X, h * x = x * h := by
  letI := cact H X hc
  have key : ∀ (g : H) (a : X), ((g • a : X) : G) = (g : G) * a * (g : G)⁻¹ := fun _ _ => rfl
  let D : Subgroup X :=
    { carrier := MulAction.fixedPoints H X
      mul_mem' := by
        intro a b ha hb g
        have ha' := congrArg Subtype.val (ha g)
        have hb' := congrArg Subtype.val (hb g)
        rw [key] at ha' hb'
        apply Subtype.ext
        rw [key, Subgroup.coe_mul]
        calc (g : G) * (a * b) * (g : G)⁻¹ = ((g : G) * a * (g : G)⁻¹) * ((g : G) * b * (g : G)⁻¹) := by
              group
          _ = a * b := by rw [ha', hb']
      one_mem' := by
        intro g
        apply Subtype.ext
        rw [key]
        simp
      inv_mem' := by
        intro a ha g
        have ha' := congrArg Subtype.val (ha g)
        rw [key] at ha'
        apply Subtype.ext
        rw [key, Subgroup.coe_inv]
        calc (g : G) * (a : G)⁻¹ * (g : G)⁻¹ = ((g : G) * a * (g : G)⁻¹)⁻¹ := by group
          _ = (a : G)⁻¹ := by rw [ha'] }
  have hmod := hH.card_modEq_card_fixedPoints X
  have hD : Nat.card D = Nat.card (MulAction.fixedPoints H X) := rfl
  have hdvd : Nat.card D ∣ t ^ m := hX ▸ Subgroup.card_subgroup_dvd_card D
  obtain ⟨c, hcm, hcD⟩ := (Nat.dvd_prime_pow ht).1 hdvd
  have hcm' : c = m := by
    by_contra hne
    apply hno c (by omega)
    rw [← hcD, hD, ← hX]
    exact hmod.symm
  have htop : D = ⊤ := (Subgroup.card_eq_iff_eq_top D).1 (by rw [hcD, hcm', hX])
  intro h hh x hx
  have hmem : (⟨x, hx⟩ : X) ∈ D := htop ▸ Subgroup.mem_top _
  have h2 : (⟨h, hh⟩ : H) • (⟨x, hx⟩ : X) = ⟨x, hx⟩ := hmem ⟨h, hh⟩
  have h3 := congrArg Subtype.val h2
  rw [key] at h3
  change h * x * h⁻¹ = x at h3
  calc h * x = h * x * h⁻¹ * h := by group
    _ = x * h := by rw [h3]

lemma gen_eq [Finite G] (C K : Subgroup G) (hle : C ≤ K)
    (h : ∀ r : ℕ, r.Prime → r ∣ Nat.card K → ∃ S : Subgroup G, S ≤ C ∧
      r ^ (Nat.card K).factorization r ∣ Nat.card S) : C = K := by
  apply Subgroup.eq_of_le_of_card_ge hle
  have hK0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hC0 : Nat.card C ≠ 0 := Nat.card_pos.ne'
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hC0)
  rw [← Nat.factorization_prime_le_iff_dvd hK0 hC0]
  intro r hr
  by_cases hd : r ∣ Nat.card K
  · obtain ⟨S, hS, hdS⟩ := h r hr hd
    exact (hr.pow_dvd_iff_le_factorization hC0).1 (hdS.trans (Subgroup.card_dvd_of_le hS))
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

lemma sylow_in [Finite G] (K : Subgroup G) (r : ℕ) (hr : r.Prime) :
    ∃ S : Subgroup G, S ≤ K ∧ IsPGroup r S ∧ Nat.card S = r ^ (Nat.card K).factorization r := by
  haveI := Fact.mk hr
  let S0 : Sylow r K := default
  refine ⟨(S0 : Subgroup K).map K.subtype, Subgroup.map_subtype_le _, S0.isPGroup'.map _, ?_⟩
  rw [Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity]

end OMA.M158476

open scoped Pointwise in
lemma OMA.M158476.mainlemma : ∀ (G : Type) [Group G] [Finite G] (n q : ℕ), q.Prime →
    ∀ P : Sylow q G, Nat.card G = n → (Nat.card P = q ∨ Nat.card P = q^2) →
      (∀ r : ℕ, r.Prime → r ∣ n → r ≠ q →
          (∀ a b : ℕ, r^a ∣ n → b < a → r^b % q ≠ r^a % q) ∧
          (∀ a b : ℕ, q^a ∣ n → b < a → q^b % r ≠ q^a % r)) → (P : Subgroup G) ≤ Subgroup.center G := by
  intro G _ _ n q hq P hG hs tests
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.card P = q ^ m := hs.elim (fun h => ⟨1, by rw [h, pow_one]⟩)
    (fun h => ⟨2, h⟩)
  have hab : IsMulCommutative P := hs.elim
    (fun h => (isCyclic_of_prime_card h).isMulCommutative)
    (fun h => IsPGroup.isMulCommutative_of_card_eq_prime_sq h)
  have comm : ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hab.is_comm.comm (⟨x, hx⟩ : P) (⟨y, hy⟩ : P))
  have hPn : q ^ m ∣ n := by
    rw [← hm, ← hG]
    exact Subgroup.card_subgroup_dvd_card _
  -- Step A: the normalizer centralizes P
  have hP : Subgroup.normalizer ((P : Subgroup G) : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    let N := Subgroup.normalizer ((P : Subgroup G) : Set G)
    have hCN := OMA.M158476.gen_eq (N ⊓ Subgroup.centralizer (P : Set G)) N inf_le_left (by
      intro r hr hrN
      by_cases hrq : r = q
      · subst hrq
        refine ⟨P, le_inf Subgroup.le_normalizer ?_, ?_⟩
        · intro x hx
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          exact comm y hy x hx
        · rw [Sylow.card_eq_multiplicity]
          apply Nat.pow_dvd_pow
          have h1 : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
          exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2 h1 r
      · obtain ⟨S, hSN, hSp, hScard⟩ := OMA.M158476.sylow_in N r hr
        refine ⟨S, le_inf hSN ?_, hScard ▸ dvd_rfl⟩
        haveI := Fact.mk hr
        have hrn : r ∣ n := by
          rw [← hG]
          exact hrN.trans (Subgroup.card_subgroup_dvd_card N)
        have hfix := OMA.M158476.fix_all S P r q m hSp hq hm
          (fun h hh x hx => (Subgroup.mem_normalizer_iff.1 (hSN hh) x).1 hx)
          (fun c hc => (tests r hr hrn hrq).2 m c hPn hc)
        intro g hg
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        exact (hfix g hg x hx).symm)
    exact (le_of_eq hCN.symm).trans inf_le_right
  -- Step B: Burnside's normal complement
  let K := (MonoidHom.transferSylow P hP).ker
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hP
  have hqK := MonoidHom.not_dvd_card_ker_transferSylow P hP
  -- Step C: P centralizes K
  have hKN : K.Normal := MonoidHom.normal_ker _
  have hCK := OMA.M158476.gen_eq (K ⊓ Subgroup.centralizer (P : Set G)) K inf_le_left (by
    intro r hr hrK
    haveI := Fact.mk hr
    have hrq : r ≠ q := by
      rintro rfl
      exact hqK hrK
    letI : MulDistribMulAction (P : Subgroup G) K := MulDistribMulAction.compHom K
      ((MulEquiv.toMonoidHom ConjAct.toConjAct).comp (P : Subgroup G).subtype)
    have hnd : ¬ q ∣ Nat.card (Sylow r K) := by
      intro hd
      exact hqK (hd.trans ((Sylow.card_dvd_index (default : Sylow r K)).trans
        (Subgroup.index_dvd_card _)))
    obtain ⟨R0, hR0⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r K) hnd
    have hval : ∀ (g : (P : Subgroup G)) (y : K), ((g • y : K) : G) = (g : G) * y * (g : G)⁻¹ :=
      fun g y => by
        change ConjAct.toConjAct (g : G) • (y : G) = _
        rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    let S := (R0 : Subgroup K).map K.subtype
    have hrn : r ∣ n := by
      rw [← hG]
      exact hrK.trans (Subgroup.card_subgroup_dvd_card K)
    have hScard : Nat.card S = r ^ (Nat.card K).factorization r := by
      rw [Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity]
    have hSn : r ^ (Nat.card K).factorization r ∣ n := by
      rw [← hScard, ← hG]
      exact Subgroup.card_subgroup_dvd_card _
    have hc : ∀ g ∈ (P : Subgroup G), ∀ x ∈ S, g * x * g⁻¹ ∈ S := by
      intro g hg x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      have h1 : (⟨g, hg⟩ : (P : Subgroup G)) • y ∈ (R0 : Subgroup K) := by
        have h2 := hR0 ⟨g, hg⟩
        have h3 : (⟨g, hg⟩ : (P : Subgroup G)) • y ∈ (⟨g, hg⟩ : (P : Subgroup G)) • (R0 : Subgroup K) :=
          Subgroup.smul_mem_pointwise_smul y _ _ hy
        rw [← Sylow.pointwise_smul_def, h2] at h3
        exact h3
      refine Subgroup.mem_map.2 ⟨_, h1, ?_⟩
      rw [Subgroup.coe_subtype, hval]
    have hfix := OMA.M158476.fix_all (P : Subgroup G) S q r _ P.isPGroup' hr hScard hc
      (fun c hc => (tests r hr hrn hrq).1 _ c hSn hc)
    refine ⟨S, le_inf (Subgroup.map_subtype_le _) ?_, hScard ▸ dvd_rfl⟩
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact hfix g hg x hx)
  -- Step D: P is central
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨⟨⟨k, hk⟩, ⟨p, hp⟩⟩, hkp⟩ := hcomp.2 g
  simp only at hkp
  subst hkp
  have hkc : k ∈ Subgroup.centralizer (P : Set G) := by
    have : k ∈ K ⊓ Subgroup.centralizer (P : Set G) := by rw [hCK]; exact hk
    exact this.2
  rw [Subgroup.mem_centralizer_iff] at hkc
  calc k * p * x = k * (x * p) := by rw [mul_assoc, comm p hp x hx]
    _ = x * (k * p) := by rw [← mul_assoc, ← hkc x hx, mul_assoc]

theorem OMA.solution : OMA.R_mo_158476_R1.H2 := OMA.M158476.mainlemma
