import OMAStatements.S_wp_mckay_conjecture

-- Reduction wp-mckay-conjecture.R2 of wp-mckay-conjecture
-- Credit: @bigdegenenergy

/-!
# Metabelian p-Nilpotent (Abelian-Complement Abelian-Sylow) Reduction of the McKay Conjecture

Establishes isomorphism invariance of `p'Count`, discharges all groups with a normal Sylow
`p`-subgroup unconditionally, and proves via Cauchy's theorem and primary order decomposition that
whenever an abelian Sylow `p`-subgroup is non-normal and the `p'`-elements commute and are closed
under multiplication, `{x : G | ¬ p ∣ orderOf x}` forms an abelian normal Hall `p'`-complement `K`
to `P`. This splits the McKay conjecture into:

* `H1`: the classical metabelian `p`-nilpotent special case `G = K ⋊ P` with abelian Sylow
  `p`-subgroup `P` and abelian normal `p`-complement `K` (covering `S_3` at `p = 2`, `A_4` at
  `p = 3`, dihedral groups `D_{2m}` for odd `m` at `p = 2`, and Frobenius groups with abelian
  kernel and abelian complement);
* `H2`: non-normal abelian Sylow `p`-subgroups where `p'`-elements either fail to commute or
  generate an element of order divisible by `p`;
* `H3`: non-normal non-abelian Sylow `p`-subgroups.
-/

namespace OMA.R_wp_mckay_conjecture_R2

open CategoryTheory OMA.S_wp_mckay_conjecture

/-- Classical special case: finite groups admitting an abelian Sylow `p`-subgroup `P` and an
abelian normal complement `K` to `P`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (K : Subgroup G),
    K.Normal → IsMulCommutative (P : Subgroup G) → IsMulCommutative K →
    K.IsComplement' (P : Subgroup G) →
    p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p

/-- Open remainder I: finite groups with a non-normal abelian Sylow `p`-subgroup whose
`p'`-elements fail to form a commutative subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    ¬ (P : Subgroup G).Normal →
    IsMulCommutative (P : Subgroup G) →
    (∃ x y : G, ¬ p ∣ orderOf x ∧ ¬ p ∣ orderOf y ∧
      (p ∣ orderOf (x * y) ∨ x * y ≠ y * x)) →
    p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p

/-- Open remainder II: finite groups with a non-normal non-abelian Sylow `p`-subgroup. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
    ¬ (P : Subgroup G).Normal →
    (∃ x ∈ (P : Subgroup G), ∃ y ∈ (P : Subgroup G), x * y ≠ y * x) →
    p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p

/-- Pulling back a finite-dimensional complex representation along a group homomorphism composes
its character with that homomorphism. -/
lemma character_res_comp {G₁ G₂ : Type} [Group G₁] [Group G₂] (f : G₁ →* G₂)
    (V : FDRep ℂ G₂) :
    FDRep.character ((Action.res (FGModuleCat ℂ) f).obj V : FDRep ℂ G₁) = V.character ∘ f := by
  ext g
  simp only [Function.comp_apply, FDRep.character]
  have hρ :
      FDRep.ρ ((Action.res (FGModuleCat ℂ) f).obj V : FDRep ℂ G₁) g = FDRep.ρ V (f g) := by
    rw [← FDRep.hom_hom_action_ρ, ← FDRep.hom_hom_action_ρ]
    rfl
  exact congrArg (LinearMap.trace ℂ V) hρ

/-- Pulling back a finite-dimensional complex representation along a group isomorphism preserves
simplicity. -/
lemma simple_res_iff {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (e : G₁ ≃* G₂) (V : FDRep ℂ G₂) :
    Simple ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V : FDRep ℂ G₁) ↔ Simple V := by
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  let _ : Fintype G₂ := Fintype.ofFinite G₂
  rw [FDRep.simple_iff_char_is_norm_one, FDRep.simple_iff_char_is_norm_one]
  have hchar := character_res_comp e.toMonoidHom V
  have hsum :
      (∑ g : G₁,
        FDRep.character ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V : FDRep ℂ G₁) g *
          FDRep.character ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V : FDRep ℂ G₁) g⁻¹) =
      ∑ h : G₂, V.character h * V.character h⁻¹ := by
    rw [hchar]
    simpa [Function.comp_apply, map_inv] using
      e.toEquiv.sum_comp (fun h : G₂ => V.character h * V.character h⁻¹)
  have hcard : (Nat.card G₁ : ℂ) = (Nat.card G₂ : ℂ) := by
    exact_mod_cast Nat.card_congr e.toEquiv
  rw [hsum, hcard]

/-- Isomorphic finite groups have equal `p'Count`. -/
lemma p'Count_congr {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (p : ℕ) (e : G₁ ≃* G₂) :
    p'Count G₁ p = p'Count G₂ p := by
  unfold p'Count
  have hinj : Function.Injective (fun χ : G₂ → ℂ => χ ∘ e) := by
    intro χ₁ χ₂ h
    ext x
    have hx := congrFun h (e.symm x)
    simpa [Function.comp_apply] using hx
  have himg :
      (fun χ : G₂ → ℂ => χ ∘ e) ''
        {χ : G₂ → ℂ | ∃ V : FDRep ℂ G₂, Simple V ∧ V.character = χ ∧
          ¬ p ∣ Module.finrank ℂ V} =
      {χ : G₁ → ℂ | ∃ V : FDRep ℂ G₁, Simple V ∧ V.character = χ ∧
        ¬ p ∣ Module.finrank ℂ V} := by
    ext χ₁
    constructor
    · rintro ⟨χ₂, ⟨V, hV, rfl, hdeg⟩, rfl⟩
      refine ⟨(Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V, ?_, ?_, hdeg⟩
      · exact (simple_res_iff e V).mpr hV
      · exact character_res_comp e.toMonoidHom V
    · rintro ⟨V, hV, rfl, hdeg⟩
      refine ⟨V.character ∘ e.symm, ?_, ?_⟩
      · refine ⟨(Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).obj V, ?_, ?_, hdeg⟩
        · exact (simple_res_iff e.symm V).mpr hV
        · exact character_res_comp e.symm.toMonoidHom V
      · ext g
        simp [Function.comp_apply]
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Unconditional discharge of the McKay equality when `P` is normal in `G`. -/
lemma p'Count_of_normal {G : Type} [Group G] [Finite G] (p : ℕ) (P : Sylow p G)
    (hN : (P : Subgroup G).Normal) :
    p'Count G p = p'Count (Subgroup.normalizer (P : Set G)) p := by
  have _ : (P : Subgroup G).Normal := hN
  have heq : Subgroup.normalizer (P : Set G) = ⊤ :=
    Subgroup.normalizer_eq_top (P : Subgroup G)
  exact (p'Count_congr p ((MulEquiv.subgroupCongr heq).trans Subgroup.topEquiv)).symm

/-- Frobenius-Cauchy construction of an abelian normal Hall `p'`-complement: if the `p'`-elements
of a finite group `G` are closed under multiplication and commute pairwise, they form an abelian
normal subgroup `K` complementing any Sylow `p`-subgroup `P`. -/
lemma exists_abelian_normal_complement {G : Type} [Group G] [Finite G]
    (p : ℕ) [hp : Fact p.Prime] (P : Sylow p G)
    (h_closed : ∀ x y : G, ¬ p ∣ orderOf x → ¬ p ∣ orderOf y → ¬ p ∣ orderOf (x * y))
    (h_comm : ∀ x y : G, ¬ p ∣ orderOf x → ¬ p ∣ orderOf y → x * y = y * x) :
    ∃ K : Subgroup G, K.Normal ∧ IsMulCommutative K ∧ K.IsComplement' (P : Subgroup G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let K : Subgroup G :=
    { carrier := {x : G | ¬ p ∣ orderOf x}
      one_mem' := by
        change ¬ p ∣ orderOf (1 : G)
        rw [orderOf_one]
        exact hp.out.not_dvd_one
      mul_mem' := fun {x y} hx hy => h_closed x y hx hy
      inv_mem' := fun {x} hx => by
        change ¬ p ∣ orderOf x⁻¹
        rwa [orderOf_inv] }
  have hK_normal : K.Normal :=
    ⟨fun x hx g => by
      change ¬ p ∣ orderOf (g * x * g⁻¹)
      have hconj : orderOf ((MulAut.conj g) x) = orderOf x :=
        MulEquiv.orderOf_eq (MulAut.conj g) x
      simpa [MulAut.conj_apply] using (hconj.symm ▸ hx)⟩
  have hK_comm : IsMulCommutative K :=
    ⟨⟨fun a b => Subtype.ext (h_comm a.1 b.1 a.2 b.2)⟩⟩
  have hp_not_dvd_K : ¬ p ∣ Nat.card K := by
    intro hdvd
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hkG : orderOf (k : G) = p := by
      rw [Subgroup.orderOf_coe, hk]
    exact k.2 ⟨1, by rw [hkG, mul_one]⟩
  have _ : K.Normal := hK_normal
  have hq_eq_p : ∀ q : ℕ, q.Prime → q ∣ Nat.card (G ⧸ K) → q = p := by
    intro q hq hqdvd
    have _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨xbar, hxbar⟩ := exists_prime_orderOf_dvd_card' q hqdvd
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective xbar
    have hn_pos : 0 < orderOf g := orderOf_pos g
    let r : ℕ := (orderOf g).factorization p
    have hm_ne : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
    have hm_dvd : p ^ r ∣ orderOf g := Nat.ordProj_dvd (orderOf g) p
    have h_ord_pow : orderOf (g ^ (p ^ r)) = ordCompl[p] (orderOf g) :=
      orderOf_pow_of_dvd hm_ne hm_dvd
    have hg_mem : g ^ (p ^ r) ∈ K := by
      change ¬ p ∣ orderOf (g ^ (p ^ r))
      rw [h_ord_pow]
      exact Nat.not_dvd_ordCompl hp.out hn_pos.ne'
    have hpow_one : (QuotientGroup.mk g : G ⧸ K) ^ (p ^ r) = 1 := by
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hg_mem
    have hq_dvd_pow : q ∣ p ^ r := hxbar ▸ orderOf_dvd_of_pow_eq_one hpow_one
    exact ((Nat.dvd_prime hp.out).mp (hq.dvd_of_dvd_pow hq_dvd_pow)).resolve_left hq.ne_one
  have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
  have hc_one : ordCompl[p] (Nat.card (G ⧸ K)) = 1 := by
    by_contra hc_ne
    obtain ⟨q, hq_prime, hq_dvd_c⟩ := Nat.exists_prime_and_dvd hc_ne
    have hq_dvd_Q : q ∣ Nat.card (G ⧸ K) :=
      dvd_trans hq_dvd_c (Nat.ordCompl_dvd (Nat.card (G ⧸ K)) p)
    have hqp : q = p := hq_eq_p q hq_prime hq_dvd_Q
    exact Nat.not_dvd_ordCompl hp.out hQ_pos.ne' (hqp ▸ hq_dvd_c)
  let b : ℕ := (Nat.card (G ⧸ K)).factorization p
  have hQ_pow : Nat.card (G ⧸ K) = p ^ b := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (Nat.card (G ⧸ K)) p
    rw [hc_one, mul_one] at h
    exact h.symm
  have hK_mul_pow : p ^ b * Nat.card K = Nat.card G := by
    rw [mul_comm, ← hQ_pow, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hK_eq_ordCompl : ordCompl[p] (Nat.card G) = Nat.card K := by
    rw [← hK_mul_pow]
    exact Nat.ordCompl_pow_mul_of_not_dvd b hp.out hp_not_dvd_K
  have hP_eq_ordProj : Nat.card (P : Subgroup G) = ordProj[p] (Nat.card G) :=
    Sylow.card_eq_multiplicity P
  have hcard_mul : Nat.card K * Nat.card (P : Subgroup G) = Nat.card G := by
    rw [← hK_eq_ordCompl, hP_eq_ordProj, mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p
  have hcop : Nat.Coprime (Nat.card K) (Nat.card (P : Subgroup G)) := by
    rw [hP_eq_ordProj]
    exact Nat.Prime.coprime_pow_of_not_dvd hp.out hp_not_dvd_K
  have h_disj : Disjoint K (P : Subgroup G) :=
    Subgroup.disjoint_of_coprime_natCard hcop
  exact ⟨K, hK_normal, hK_comm, Subgroup.isComplement'_of_card_mul_and_disjoint hcard_mul h_disj⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_mckay_conjecture.main := by
  intro h1 h2 h3 G _ _ p _ P
  by_cases hnorm : (P : Subgroup G).Normal
  · exact p'Count_of_normal p P hnorm
  · by_cases hP_noncomm : ∃ x ∈ (P : Subgroup G), ∃ y ∈ (P : Subgroup G), x * y ≠ y * x
    · exact h3 G p P hnorm hP_noncomm
    · have hP_comm : IsMulCommutative (P : Subgroup G) :=
        ⟨⟨fun a b => Subtype.ext (by
          by_contra hne
          exact hP_noncomm ⟨a.1, a.2, b.1, b.2, hne⟩)⟩⟩
      by_cases h2_obs :
          ∃ x y : G, ¬ p ∣ orderOf x ∧ ¬ p ∣ orderOf y ∧
            (p ∣ orderOf (x * y) ∨ x * y ≠ y * x)
      · exact h2 G p P hnorm hP_comm h2_obs
      · have h_closed :
            ∀ x y : G, ¬ p ∣ orderOf x → ¬ p ∣ orderOf y → ¬ p ∣ orderOf (x * y) := by
          intro x y hx hy hdvd
          exact h2_obs ⟨x, y, hx, hy, Or.inl hdvd⟩
        have h_comm :
            ∀ x y : G, ¬ p ∣ orderOf x → ¬ p ∣ orderOf y → x * y = y * x := by
          intro x y hx hy
          by_contra hne
          exact h2_obs ⟨x, y, hx, hy, Or.inr hne⟩
        obtain ⟨K, hK_norm, hK_comm, hK_comp⟩ :=
          exists_abelian_normal_complement p P h_closed h_comm
        exact h1 G p P K hK_norm hP_comm hK_comm hK_comp

end OMA.R_wp_mckay_conjecture_R2
