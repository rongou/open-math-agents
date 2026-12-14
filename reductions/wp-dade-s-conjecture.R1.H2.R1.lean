import OMAReductions.R_wp_dade_s_conjecture_R1
import Mathlib

/-!
Sub-reduction of Dade's conjecture for non-solvable finite groups
(OMA.R_wp_dade_s_conjecture_R1.H2) into three regimes after establishing three
unconditional group-theoretic and character-theoretic results:
1. Non-solvable groups are never p-groups (not_isPGroup_of_not_isSolvable): since every
   finite q-group is nilpotent and hence solvable, no non-solvable finite group is a q-group.
2. Prime-Sylow radical chain classification (isPChain_singleton_iff_card_eq and
   chain_length_le_one_of_padicValNat_eq_one): whenever padicValNat p (Nat.card G) = 1,
   every p-chain C satisfies C.length <= 1, and singleton p-chains [Q] are precisely
   the subgroups Q of prime order p (the Sylow p-subgroups of G).
3. Exact Sylow orbit-stabilizer evaluation of Dade's alternating sum for prime Sylow
   p-subgroups (alternatingCount_eq_of_padicValNat_eq_one): whenever
   padicValNat p (Nat.card G) = 1 and S : Sylow p G, conjugation transitivity on Sylow p G
   and the orbit-stabilizer identity Nat.card (Sylow p G) * Nat.card N_G(S) = Nat.card G yield
     alternatingCount p d P chi =
       Nat.card G * (localCount p d P chi top - localCount p d P chi N_G(S)),
   reducing vanishing of Dade's alternating sum to the Brauer-McKay normalizer equality
   localCount p d P chi top = localCount p d P chi N_G(S).
-/

open OMA.S_wp_dade_s_conjecture
open scoped BigOperators

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1

lemma not_isPGroup_of_not_isSolvable {G : Type} [Group G] [Finite G]
    (hnsolv : ¬ Group.IsSolvable G) {q : ℕ} (hq : q.Prime) :
    ¬ IsPGroup q G := by
  intro hpG
  have : Fact q.Prime := ⟨hq⟩
  have : Group.IsNilpotent G := hpG.isNilpotent
  exact hnsolv inferInstance

lemma isPChain_singleton_iff_card_eq {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hval : padicValNat p (Nat.card G) = 1) (Q : Subgroup G) :
    IsPChain p [Q] ↔ Nat.card Q = p := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [IsPChain, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
  constructor
  · rintro ⟨hne, hpQ⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpQ
    have hcard_gt : 1 < Nat.card Q := (Subgroup.one_lt_card_iff_ne_bot Q).mpr hne
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · rw [pow_zero] at hk
        omega
      · omega
    have hdvdG : p ^ k ∣ Nat.card G := hk ▸ Subgroup.card_subgroup_dvd_card Q
    have hk_le : k ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hdvdG
    have hk_eq : k = 1 := by omega
    rw [hk, hk_eq, pow_one]
  · intro hQ
    refine ⟨?_, IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hQ)⟩
    exact (Subgroup.one_lt_card_iff_ne_bot Q).mp (hQ ▸ hp.one_lt)

lemma chain_length_le_one_of_padicValNat_eq_one {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hval : padicValNat p (Nat.card G) = 1)
    (C : List (Subgroup G)) (hC : IsPChain p C) :
    C.length ≤ 1 := by
  match C with
  | [] => simp
  | [_] => simp
  | Q₁ :: Q₂ :: rest =>
    exfalso
    rcases hC with ⟨hpair, hmem⟩
    have hlt : Q₁ < Q₂ := (List.pairwise_cons.mp hpair).1 Q₂ List.mem_cons_self
    have h1 : IsPChain p [Q₁] := by
      simp only [IsPChain, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
      exact hmem Q₁ List.mem_cons_self
    have h2 : IsPChain p [Q₂] := by
      simp only [IsPChain, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
      exact hmem Q₂ (List.mem_cons_of_mem Q₁ List.mem_cons_self)
    have hc1 : Nat.card Q₁ = p := (isPChain_singleton_iff_card_eq hp hval Q₁).mp h1
    have hc2 : Nat.card Q₂ = p := (isPChain_singleton_iff_card_eq hp hval Q₂).mp h2
    have hcard_lt : Nat.card Q₁ < Nat.card Q₂ :=
      Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt)
    omega

private lemma irreducibleCharacter_ext {G : Type} [Group G]
    {χ₁ χ₂ : IrreducibleCharacter G}
    (hdeg : χ₁.degree = χ₂.degree) (hval : χ₁.values = χ₂.values) : χ₁ = χ₂ := by
  cases χ₁; cases χ₂
  cases hdeg
  cases hval
  rfl

private lemma exists_map_irreducibleCharacter {G₁ G₂ : Type}
    [Group G₁] [Group G₂] (φ : G₁ ≃* G₂) (χ : IrreducibleCharacter G₁) :
    ∃ χ' : IrreducibleCharacter G₂,
      χ'.degree = χ.degree ∧ ∀ g : G₁, χ'.values (φ g) = χ.values g := by
  obtain ⟨ρ, hρ_irr, hρ_val⟩ := χ.realized
  let ρ' : Representation ℂ G₂ (Fin χ.degree → ℂ) := ρ.comp φ.symm.toMonoidHom
  let eSub : Subrepresentation ρ ≃o Subrepresentation ρ' :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g₂ v hv => S.apply_mem_toSubmodule (φ.symm g₂) hv }
      invFun := fun T =>
        { toSubmodule := T.toSubmodule
          apply_mem_toSubmodule := fun g₁ v hv => by
            simpa [ρ'] using T.apply_mem_toSubmodule (φ g₁) hv }
      left_inv := fun S => by cases S; rfl
      right_inv := fun T => by cases T; rfl
      map_rel_iff' := Iff.rfl }
  have hρ'_irr : ρ'.IsIrreducible := (OrderIso.isSimpleOrder_iff eSub).mp hρ_irr
  refine ⟨⟨χ.degree, χ.positive, ρ'.character, ⟨ρ', hρ'_irr, rfl⟩⟩, rfl, fun g => ?_⟩
  simp [ρ', Representation.character, hρ_val]

private lemma isConj_map_iff {G : Type} [Group G]
    (φ : G ≃* G) (a b : G) : IsConj (φ a) (φ b) ↔ IsConj a b := by
  rw [isConj_iff, isConj_iff]
  constructor
  · rintro ⟨c₂, hc₂⟩
    refine ⟨φ.symm c₂, φ.injective ?_⟩
    simpa [map_mul, map_inv] using hc₂
  · rintro ⟨c₁, hc₁⟩
    refine ⟨φ c₁, ?_⟩
    simpa [map_mul, map_inv] using congr_arg φ hc₁

private lemma centralValue_map_self {G : Type} [Group G]
    (φ : G ≃* G) {χ : IrreducibleCharacter G}
    (hval : ∀ g : G, χ.values (φ g) = χ.values g) (g : G) :
    centralValue χ (φ g) = centralValue χ g := by
  have hcard : Nat.card {h₂ : G // IsConj (φ g) h₂} = Nat.card {h₁ : G // IsConj g h₁} := by
    symm
    exact Nat.card_congr (Equiv.subtypeEquiv φ.toEquiv (fun h => (isConj_map_iff φ g h).symm))
  unfold centralValue
  rw [hcard, hval g]

private lemma defect_congr {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (φ : G₁ ≃* G₂) (p : ℕ) {χ₁ : IrreducibleCharacter G₁} {χ₂ : IrreducibleCharacter G₂}
    (hdeg : χ₂.degree = χ₁.degree) : defect p χ₂ = defect p χ₁ := by
  unfold defect
  rw [Nat.card_congr φ.toEquiv, hdeg]

private lemma restrictedCentralValue_congr {G : Type} [Group G] [Finite G]
    (φ : G ≃* G) (H : Subgroup G)
    {ψ₁ : IrreducibleCharacter H} {ψ₂ : IrreducibleCharacter (H.map φ.toMonoidHom)}
    (hdeg : ψ₂.degree = ψ₁.degree)
    (hval : ∀ h : H, ψ₂.values (φ.subgroupMap H h) = ψ₁.values h) (g : G) :
    restrictedCentralValue (H.map φ.toMonoidHom) ψ₂ (φ g) =
      restrictedCentralValue H ψ₁ g := by
  unfold restrictedCentralValue
  have hsum1 : @Finset.sum H ℂ _ (@Finset.univ H (Fintype.ofFinite H))
      (fun h : H => @ite ℂ (IsConj g (h : G)) (Classical.propDecidable _) (ψ₁.values h) 0) =
      ∑ᶠ h : H, @ite ℂ (IsConj g (h : G)) (Classical.propDecidable _) (ψ₁.values h) 0 := by
    symm
    exact @finsum_eq_sum_of_fintype H ℂ _ (Fintype.ofFinite H) _
  have hsum2 : @Finset.sum (H.map φ.toMonoidHom) ℂ _
      (@Finset.univ (H.map φ.toMonoidHom) (Fintype.ofFinite (H.map φ.toMonoidHom)))
      (fun h' : H.map φ.toMonoidHom =>
        @ite ℂ (IsConj (φ g) (h' : G)) (Classical.propDecidable _) (ψ₂.values h') 0) =
      ∑ᶠ h' : H.map φ.toMonoidHom,
        @ite ℂ (IsConj (φ g) (h' : G)) (Classical.propDecidable _) (ψ₂.values h') 0 := by
    symm
    exact @finsum_eq_sum_of_fintype (H.map φ.toMonoidHom) ℂ _
      (Fintype.ofFinite (H.map φ.toMonoidHom)) _
  rw [hsum1, hsum2, hdeg]
  congr 1
  have hreindex :
      (∑ᶠ h' : H.map φ.toMonoidHom,
        @ite ℂ (IsConj (φ g) (h' : G)) (Classical.propDecidable _) (ψ₂.values h') 0) =
      ∑ᶠ h : H,
        @ite ℂ (IsConj (φ g) ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G))
          (Classical.propDecidable _) (ψ₂.values (φ.subgroupMap H h)) 0 :=
    (finsum_comp_equiv (φ.subgroupMap H).toEquiv
      (f := fun h' : H.map φ.toMonoidHom =>
        @ite ℂ (IsConj (φ g) (h' : G)) (Classical.propDecidable _) (ψ₂.values h') 0)).symm
  rw [hreindex]
  apply finsum_congr
  intro h
  have hcoe : ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G) = φ (h : G) := rfl
  have hconj : IsConj (φ g) ((φ.subgroupMap H h : H.map φ.toMonoidHom) : G) ↔
      IsConj g (h : G) := by
    rw [hcoe]
    exact isConj_map_iff φ g (h : G)
  by_cases hc : IsConj g (h : G)
  · rw [if_pos (hconj.mpr hc), if_pos hc, hval h]
  · rw [if_neg (fun h' => hc (hconj.mp h')), if_neg hc]

private lemma inducesToBlock_map_self {G : Type} [Group G] [Finite G]
    (φ : G ≃* G) (P : Ideal AlgebraicIntegers) (H : Subgroup G)
    {ψ₁ : IrreducibleCharacter H} {ψ₂ : IrreducibleCharacter (H.map φ.toMonoidHom)}
    (hψd : ψ₂.degree = ψ₁.degree)
    (hψv : ∀ h : H, ψ₂.values (φ.subgroupMap H h) = ψ₁.values h)
    {χ : IrreducibleCharacter G} (hχv : ∀ g : G, χ.values (φ g) = χ.values g) :
    InducesToBlock P (H.map φ.toMonoidHom) ψ₂ χ ↔ InducesToBlock P H ψ₁ χ := by
  constructor
  · intro h g
    have hg := h (φ g)
    rwa [restrictedCentralValue_congr φ H hψd hψv g, centralValue_map_self φ hχv g] at hg
  · intro h g₂
    obtain ⟨g, rfl⟩ := φ.surjective g₂
    rw [restrictedCentralValue_congr φ H hψd hψv g, centralValue_map_self φ hχv g]
    exact h g

private lemma localCount_map_self {G : Type} [Group G] [Finite G]
    (φ : G ≃* G) (p d : ℕ) (P : Ideal AlgebraicIntegers)
    {χ : IrreducibleCharacter G} (hχv : ∀ g : G, χ.values (φ g) = χ.values g)
    (H : Subgroup G) :
    localCount p d P χ (H.map φ.toMonoidHom) = localCount p d P χ H := by
  let eH : H ≃* H.map φ.toMonoidHom := φ.subgroupMap H
  let fwd : IrreducibleCharacter H → IrreducibleCharacter (H.map φ.toMonoidHom) :=
    fun ψ => Classical.choose (exists_map_irreducibleCharacter eH ψ)
  have hfwd : ∀ ψ, (fwd ψ).degree = ψ.degree ∧ ∀ h : H, (fwd ψ).values (eH h) = ψ.values h :=
    fun ψ => Classical.choose_spec (exists_map_irreducibleCharacter eH ψ)
  let bwd : IrreducibleCharacter (H.map φ.toMonoidHom) → IrreducibleCharacter H :=
    fun ψ' => Classical.choose (exists_map_irreducibleCharacter eH.symm ψ')
  have hbwd : ∀ ψ', (bwd ψ').degree = ψ'.degree ∧
      ∀ h' : H.map φ.toMonoidHom, (bwd ψ').values (eH.symm h') = ψ'.values h' :=
    fun ψ' => Classical.choose_spec (exists_map_irreducibleCharacter eH.symm ψ')
  let eChar : IrreducibleCharacter H ≃ IrreducibleCharacter (H.map φ.toMonoidHom) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ψ => by
        apply irreducibleCharacter_ext ((hbwd (fwd ψ)).1.trans (hfwd ψ).1)
        ext h
        calc (bwd (fwd ψ)).values h
            = (bwd (fwd ψ)).values (eH.symm (eH h)) := by rw [eH.symm_apply_apply]
          _ = (fwd ψ).values (eH h) := (hbwd (fwd ψ)).2 (eH h)
          _ = ψ.values h := (hfwd ψ).2 h
      right_inv := fun ψ' => by
        apply irreducibleCharacter_ext ((hfwd (bwd ψ')).1.trans (hbwd ψ').1)
        ext h'
        calc (fwd (bwd ψ')).values h'
            = (fwd (bwd ψ')).values (eH (eH.symm h')) := by rw [eH.apply_symm_apply]
          _ = (bwd ψ').values (eH.symm h') := (hfwd (bwd ψ')).2 (eH.symm h')
          _ = ψ'.values h' := (hbwd ψ').2 h' }
  unfold localCount
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv eChar (fun ψ => ?_))
  have hd_eq : defect p (eChar ψ) = defect p ψ := defect_congr eH p (hfwd ψ).1
  have hind_eq : InducesToBlock P (H.map φ.toMonoidHom) (eChar ψ) χ ↔ InducesToBlock P H ψ χ :=
    inducesToBlock_map_self φ P H (hfwd ψ).1 (hfwd ψ).2 hχv
  rw [hd_eq, hind_eq]

private lemma map_normalizer_eq {G : Type} [Group G]
    (φ : G ≃* G) (Q : Subgroup G) :
    (Subgroup.normalizer (Q : Set G)).map φ.toMonoidHom =
      Subgroup.normalizer ((Q.map φ.toMonoidHom : Subgroup G) : Set G) := by
  ext g₂
  obtain ⟨g, rfl⟩ := φ.surjective g₂
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Subgroup.mem_normalizer_iff]
  constructor
  · intro hg x₂
    obtain ⟨x, rfl⟩ := φ.surjective x₂
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    rw [← map_inv, ← map_mul, ← map_mul]
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    exact hg x
  · intro hg x
    have hx := hg (φ x)
    simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hx
    rw [← map_inv, ← map_mul, ← map_mul] at hx
    simpa only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx

private lemma irreducibleCharacter_conj_values {G : Type} [Group G]
    (χ : IrreducibleCharacter G) (g x : G) :
    χ.values (MulAut.conj g x) = χ.values x := by
  obtain ⟨ρ, _, hval⟩ := χ.realized
  rw [hval, MulAut.conj_apply]
  exact ρ.char_conj x g

private lemma sylow_smul_toSubgroup {G : Type} [Group G] {p : ℕ}
    (S : Sylow p G) (g : G) :
    (g • S).toSubgroup = S.toSubgroup.map (MulAut.conj g).toMonoidHom := by
  ext x
  simp [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]

theorem alternatingCount_eq_of_padicValNat_eq_one {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hval : padicValNat p (Nat.card G) = 1)
    (S : Sylow p G) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) (d : ℕ) :
    alternatingCount p d P χ =
      (Nat.card G : ℤ) *
        ((localCount p d P χ ⊤ : ℤ) -
          (localCount p d P χ (Subgroup.normalizer (S.toSubgroup : Set G)) : ℤ)) := by
  unfold alternatingCount
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p G) :=
    Finite.of_injective (fun T : Sylow p G => T.toSubgroup) (fun _ _ => Sylow.ext)
  let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have hfact : (Nat.card G).factorization p = 1 := by
    rw [Nat.factorization_def (Nat.card G) hp, hval]
  have hcard_sylow : ∀ T : Sylow p G, Nat.card T.toSubgroup = p := by
    intro T
    have hc : Nat.card T = p ^ (Nat.card G).factorization p := T.card_eq_multiplicity
    rw [hfact, pow_one] at hc
    exact hc
  let emb : Sylow p G ↪ List (Subgroup G) :=
    ⟨fun T => [T.toSubgroup], fun T₁ T₂ h => Sylow.ext (List.cons.inj h).1⟩
  let s : Finset (List (Subgroup G)) := insert ([] : List (Subgroup G)) (Finset.univ.map emb)
  have hnotmem : ([] : List (Subgroup G)) ∉ Finset.univ.map emb := by
    simp [emb]
  let f : List (Subgroup G) → ℤ := fun C =>
    if IsPChain p C then
      (-1 : ℤ) ^ C.length * (Nat.card (chainNormalizer C) : ℤ) *
        (localCount p d P χ (chainNormalizer C) : ℤ)
    else 0
  change (∑ᶠ C : List (Subgroup G), f C) = _
  have hsupp : Function.support f ⊆ (s : Set (List (Subgroup G))) := by
    intro C hCmem
    rw [Function.mem_support] at hCmem
    have hC : IsPChain p C := by
      by_contra hnc
      exact hCmem (by simp [f, hnc])
    have hlen : C.length ≤ 1 := chain_length_le_one_of_padicValNat_eq_one hp hval C hC
    match C with
    | [] => exact Finset.mem_coe.mpr (Finset.mem_insert_self [] _)
    | [Q] =>
      have hQ : Nat.card Q = p := (isPChain_singleton_iff_card_eq hp hval Q).mp hC
      have hQ' : Nat.card Q = p ^ (Nat.card G).factorization p := by
        rw [hfact, pow_one]
        exact hQ
      let T : Sylow p G := Sylow.ofCard Q hQ'
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨T, Finset.mem_univ T, rfl⟩))
    | Q₁ :: Q₂ :: rest =>
      simp at hlen
  rw [finsum_eq_sum_of_support_subset f hsupp]
  change ∑ C ∈ insert ([] : List (Subgroup G)) (Finset.univ.map emb), f C = _
  rw [Finset.sum_insert hnotmem, Finset.sum_map]
  have hf_nil : f [] = (Nat.card G : ℤ) * (localCount p d P χ ⊤ : ℤ) := by
    have hnil : IsPChain p ([] : List (Subgroup G)) := by simp [IsPChain]
    have hcn : chainNormalizer ([] : List (Subgroup G)) = ⊤ := rfl
    simp [f, hnil, hcn]
  let N : Subgroup G := Subgroup.normalizer (S.toSubgroup : Set G)
  have hf_sylow : ∀ T : Sylow p G,
      f (emb T) = -((Nat.card N : ℤ) * (localCount p d P χ N : ℤ)) := by
    intro T
    have hTchain : IsPChain p [T.toSubgroup] :=
      (isPChain_singleton_iff_card_eq hp hval T.toSubgroup).mpr (hcard_sylow T)
    have hcn : chainNormalizer [T.toSubgroup] = Subgroup.normalizer (T.toSubgroup : Set G) :=
      inf_top_eq _
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S T
    have hNmap : Subgroup.normalizer ((g • S).toSubgroup : Set G) =
        N.map (MulAut.conj g).toMonoidHom := by
      rw [sylow_smul_toSubgroup S g]
      exact (map_normalizer_eq (MulAut.conj g) S.toSubgroup).symm
    have hNcard : Nat.card (Subgroup.normalizer ((g • S).toSubgroup : Set G)) = Nat.card N := by
      rw [hNmap]
      exact (Nat.card_congr ((MulAut.conj g).subgroupMap N).toEquiv).symm
    have hNloc : localCount p d P χ (Subgroup.normalizer ((g • S).toSubgroup : Set G)) =
        localCount p d P χ N := by
      rw [hNmap]
      exact localCount_map_self (MulAut.conj g) p d P (irreducibleCharacter_conj_values χ g) N
    have hemb : emb (g • S) = [(g • S).toSubgroup] := rfl
    rw [hemb]
    dsimp only [f]
    rw [if_pos hTchain, hcn, hNcard, hNloc, List.length_singleton, pow_one]
    ring
  rw [hf_nil, Finset.sum_congr rfl (fun T _ => hf_sylow T), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have horb : Nat.card (Sylow p G) * Nat.card N = Nat.card G := by
    rw [Sylow.card_eq_index_normalizer S]
    exact Subgroup.index_mul_card N
  have horbZ : (Nat.card (Sylow p G) : ℤ) * (Nat.card N : ℤ) = (Nat.card G : ℤ) := by
    exact_mod_cast horb
  calc (Nat.card G : ℤ) * (localCount p d P χ ⊤ : ℤ) +
        (Nat.card (Sylow p G) : ℤ) * -((Nat.card N : ℤ) * (localCount p d P χ N : ℤ))
      = (Nat.card G : ℤ) * (localCount p d P χ ⊤ : ℤ) -
        ((Nat.card (Sylow p G) : ℤ) * (Nat.card N : ℤ)) * (localCount p d P χ N : ℤ) := by ring
    _ = (Nat.card G : ℤ) * (localCount p d P χ ⊤ : ℤ) -
        (Nat.card G : ℤ) * (localCount p d P χ N : ℤ) := by rw [horbZ]
    _ = (Nat.card G : ℤ) *
        ((localCount p d P χ ⊤ : ℤ) - (localCount p d P χ N : ℤ)) := by ring

theorem alternatingCount_eq_zero_iff_of_padicValNat_eq_one {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hval : padicValNat p (Nat.card G) = 1)
    (S : Sylow p G) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) (d : ℕ) :
    alternatingCount p d P χ = 0 ↔
      localCount p d P χ ⊤ = localCount p d P χ (Subgroup.normalizer (S.toSubgroup : Set G)) := by
  rw [alternatingCount_eq_of_padicValNat_eq_one hp hval S P χ d]
  have hG_ne : (Nat.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  rw [mul_eq_zero, or_iff_right hG_ne, sub_eq_zero, Nat.cast_inj]

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → 1 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, padicValNat p (Nat.card G) < d → alternatingCount p d P χ = 0

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ 1 →
        localCount p d P χ ⊤ = localCount p d P χ (Subgroup.normalizer (S.toSubgroup : Set G))

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → 2 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) → alternatingCount p d P χ = 0

theorem main : H1 → H2 → H3 → OMA.R_wp_dade_s_conjecture_R1.H2 := by
  intro h1 h2 h3 G _ _ hnsolv p hp hdvd hcore P hPmax hpP χ hpos d
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : p ^ 1 ∣ Nat.card G := by simpa using hdvd
  have hval_ge : 1 ≤ padicValNat p (Nat.card G) :=
    (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hp1
  rcases lt_or_ge (padicValNat p (Nat.card G)) d with hlt | hle
  · exact h1 G hnsolv p hp hval_ge hcore P hPmax hpP χ hpos d hlt
  · rcases eq_or_lt_of_le hval_ge with hval1 | hval2
    · have hval_eq : padicValNat p (Nat.card G) = 1 := hval1.symm
      have hd1 : d ≤ 1 := hval_eq ▸ hle
      let S : Sylow p G := Classical.arbitrary (Sylow p G)
      rw [alternatingCount_eq_zero_iff_of_padicValNat_eq_one hp hval_eq S P χ d]
      exact h2 G hnsolv p hp hval_eq hcore S P hPmax hpP χ hpos d hd1
    · exact h3 G hnsolv p hp hval2 hcore P hPmax hpP χ hpos d hle

end OMA.R_wp_dade_s_conjecture_R1_H2_R1
