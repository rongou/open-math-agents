import OMAReductions.R_mo_52552_R2
import Mathlib

/-!
# Proof of step H1 of mo-52552.R2

-- Credit: @bigdegenenergy

Every finite perfect group of order `< 60` is trivial.

Proof strategy:
1. By strong induction on `Nat.card G`, reduce a minimal nontrivial finite perfect group `G` of order
   `< 60` to a finite simple group `G` with `commutator G = ⊤` and `Nat.card G < 60`.
2. Using Sylow's theorems and the conjugation action of `G` on `Sylow p G`, every prime `p ∣ |G|`
   must admit a Sylow count `k = Nat.card (Sylow p G)` satisfying `2 ≤ k`, `k ∣ |G|`,
   `k % p = 1`, and `|G| ∣ k!`.
3. A finite arithmetic check shows that the only integers `2 ≤ n < 60` satisfying these Sylow
   constraints are `n = 30` and `n = 56`.
4. `n = 30` is squarefree, so `G` is a Z-group (`IsZGroup.of_squarefree`), contradicting
   `commutator G = ⊤` via `IsZGroup.commutator_lt`.
5. `n = 56` yields `8` Sylow `7`-subgroups of prime order `7`, giving `8 * 6 = 48` elements of
   order `7`, disjoint from the union of two distinct Sylow `2`-subgroups of order `8` (which has
   at least `8 + 1 = 9` elements), giving `48 + 9 = 57 ≤ 56`, a contradiction.
-/

namespace OMA.P_mo_52552_R2_H1

open Subgroup

private lemma commutator_quotient_eq_top {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hcomm : commutator G = ⊤) :
    commutator (G ⧸ N) = ⊤ := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  calc
    commutator (G ⧸ N)
        = ⁅(⊤ : Subgroup (G ⧸ N)), ⊤⁆ := rfl
    _ = ⁅Subgroup.map f ⊤, Subgroup.map f ⊤⁆ := by rw [Subgroup.map_top_of_surjective f hf]
    _ = Subgroup.map f ⁅⊤, ⊤⁆ := (Subgroup.map_commutator ⊤ ⊤ f).symm
    _ = Subgroup.map f ⊤ := by
      change Subgroup.map f (commutator G) = Subgroup.map f ⊤
      rw [hcomm]
    _ = ⊤ := Subgroup.map_top_of_surjective f hf

private lemma sylow_ne_top_of_isSimple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hcomm : commutator G = ⊤) {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G) ≠ ⊤ := by
  intro htop
  have hpg : IsPGroup p G := by
    have hP : IsPGroup p P := P.isPGroup'
    intro g
    obtain ⟨k, hk⟩ := hP ⟨g, by rw [htop]; trivial⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hbot : ⊥ < Subgroup.center G := hpg.bot_lt_center
  have hne : Subgroup.center G ≠ ⊥ := ne_of_gt hbot
  have hcenter : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance).resolve_left hne
  have hcomm_bot : commutator G = ⊥ := (commutator_eq_bot_iff_center_eq_top G).mpr hcenter
  rw [hcomm] at hcomm_bot
  exact bot_ne_top hcomm_bot.symm

private lemma sylow_nontrivial_of_isSimple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hcomm : commutator G = ⊤) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card G) :
    Nontrivial (Sylow p G) := by
  by_contra hnot
  have : Subsingleton (Sylow p G) := not_nontrivial_iff_subsingleton.mp hnot
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hnorm : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hne_bot : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hdvd
  have hne_top : (P : Subgroup G) ≠ ⊤ := sylow_ne_top_of_isSimple hcomm P
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) hnorm with h | h
  · exact hne_bot h
  · exact hne_top h

private lemma sylow_constraints_of_isSimple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hcomm : commutator G = ⊤) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    ∃ k : ℕ, 2 ≤ k ∧ k ∣ Nat.card G ∧ k % p = 1 ∧ Nat.card G ∣ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  let k := Nat.card (Sylow p G)
  have hnt : Nontrivial (Sylow p G) := sylow_nontrivial_of_isSimple hcomm hdvd
  have hk2 : 2 ≤ k := by
    have h1 : 1 < Nat.card (Sylow p G) := Finite.one_lt_card
    omega
  have hk_dvd : k ∣ Nat.card G :=
    dvd_trans P.card_dvd_index (Subgroup.index_dvd_card (P : Subgroup G))
  have hk_mod : k % p = 1 := by
    have hmod : k ≡ 1 [MOD p] := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod
  have hk_fact : Nat.card G ∣ k.factorial := by
    let φ : G →* Equiv.Perm (Sylow p G) := MulAction.toPermHom G (Sylow p G)
    have hker_ne_top : φ.ker ≠ ⊤ := by
      intro hker
      obtain ⟨Q₁, Q₂, hQ⟩ := hnt.exists_pair_ne
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q₁ Q₂
      have hg_ker : g ∈ φ.ker := by rw [hker]; trivial
      rw [MonoidHom.mem_ker] at hg_ker
      have hfix : g • Q₁ = Q₁ := by
        have := congrArg (fun σ : Equiv.Perm (Sylow p G) => σ Q₁) hg_ker
        simpa [φ] using this
      exact hQ (hfix.symm.trans hg)
    have hker_bot : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker).resolve_right hker_ne_top
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hdvd_perm : Nat.card G ∣ Nat.card (Equiv.Perm (Sylow p G)) :=
      Subgroup.card_dvd_of_injective φ hinj
    rwa [Nat.card_perm] at hdvd_perm
  exact ⟨k, hk2, hk_dvd, hk_mod, hk_fact⟩

private def hasSylowWitness (n p : ℕ) : Bool :=
  (List.range (n + 1)).any fun k =>
    2 ≤ k && k ∣ n && k % p == 1 && n ∣ k.factorial

private def satisfiesSylowArithmetic (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun p =>
    !(Nat.Prime p && p ∣ n) || hasSylowWitness n p

private lemma arithmetic_elim_aux :
    (List.range 60).all
      (fun n => !(2 ≤ n && satisfiesSylowArithmetic n) || (n == 30 || n == 56)) = true := by
  decide

private lemma card_eq_30_or_56 {n : ℕ} (hn2 : 2 ≤ n) (hn60 : n < 60)
    (hsyl : ∀ p, p.Prime → p ∣ n → ∃ k, 2 ≤ k ∧ k ∣ n ∧ k % p = 1 ∧ n ∣ k.factorial) :
    n = 30 ∨ n = 56 := by
  have hsat : satisfiesSylowArithmetic n = true := by
    unfold satisfiesSylowArithmetic
    rw [List.all_eq_true]
    intro p _
    by_cases hp : p.Prime ∧ p ∣ n
    · obtain ⟨k, hk2, hkdvd, hkmod, hkfact⟩ := hsyl p hp.1 hp.2
      have hkle : k ≤ n := Nat.le_of_dvd (by omega) hkdvd
      have hwit : hasSylowWitness n p = true := by
        unfold hasSylowWitness
        rw [List.any_eq_true]
        refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
        simp [hk2, hkdvd, hkmod, hkfact]
      simp [hwit]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      left
      by_cases h1 : p.Prime
      · right; exact fun h2 => hp ⟨h1, h2⟩
      · left; exact h1
  have hall := List.all_eq_true.mp arithmetic_elim_aux n (List.mem_range.mpr hn60)
  simp [hn2, hsat] at hall
  exact hall

private lemma squarefree_30 : Squarefree (30 : ℕ) := by
  intro x hx
  have hxle : x ≤ 30 := Nat.le_of_dvd (by decide) (dvd_trans (dvd_mul_right x x) hx)
  interval_cases x
  · exfalso; revert hx; decide
  · exact isUnit_one
  all_goals (exfalso; revert hx; decide)

private lemma not_card_56_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hcomm : commutator G = ⊤) (hcard : Nat.card G = 56) : False := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hfc : Fintype.card G = 56 := by rw [← Nat.card_eq_fintype_card, hcard]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
  have hf7 : (56 : ℕ).factorization 7 = 1 := by
    have h1 : 1 ≤ (56 : ℕ).factorization 7 :=
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega)).mp (by decide))
    have h2 : ¬ 2 ≤ (56 : ℕ).factorization 7 := fun h =>
      (by decide : ¬ 7 ^ 2 ∣ 56)
        ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega)).mpr h)
    omega
  have hf2 : (56 : ℕ).factorization 2 = 3 := by
    have h1 : 3 ≤ (56 : ℕ).factorization 2 :=
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega)).mp (by decide))
    have h2 : ¬ 4 ≤ (56 : ℕ).factorization 2 := fun h =>
      (by decide : ¬ 2 ^ 4 ∣ 56)
        ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega)).mpr h)
    omega
  have hP7_card : ∀ P : Sylow 7 G, Nat.card P = 7 := fun P => by
    rw [P.card_eq_multiplicity, hcard, hf7, pow_one]
  have hP2_card : ∀ Q : Sylow 2 G, Nat.card Q = 8 := fun Q => by
    rw [Q.card_eq_multiplicity, hcard, hf2]
    norm_num
  have hn7 : Fintype.card (Sylow 7 G) = 8 := by
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 7 G))
    have hidx : (P0 : Subgroup G).index = 8 := by
      have hmul := Subgroup.card_mul_index (P0 : Subgroup G)
      rw [hP7_card P0, hcard] at hmul
      omega
    have hdvd8 : Nat.card (Sylow 7 G) ∣ 8 := by
      rw [← hidx]
      exact P0.card_dvd_index
    have hmod7 : Nat.card (Sylow 7 G) % 7 = 1 := by
      have hm : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 7)] at hm
      exact hm
    have : Nontrivial (Sylow 7 G) := sylow_nontrivial_of_isSimple hcomm (by rw [hcard]; decide)
    have hgt1 : 1 < Nat.card (Sylow 7 G) := Finite.one_lt_card
    have hle8 : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
    rw [← Nat.card_eq_fintype_card]
    omega
  let f : Sylow 7 G → Finset G := fun P => (P : Set G).toFinset.erase 1
  have hf_card : ∀ P : Sylow 7 G, (f P).card = 6 := fun P => by
    have h1mem : (1 : G) ∈ (P : Set G).toFinset := by simp
    have hset : (P : Set G).toFinset.card = 7 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hP7_card P
    rw [Finset.card_erase_of_mem h1mem, hset]
  have hf_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 7 G)) f := by
    intro P₁ _ P₂ _ hne
    change Disjoint (f P₁) (f P₂)
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg₁).1
    have hmem₁ : g ∈ (P₁ : Subgroup G) := Set.mem_toFinset.mp (Finset.mem_erase.mp hg₁).2
    have hmem₂ : g ∈ (P₂ : Subgroup G) := Set.mem_toFinset.mp (Finset.mem_erase.mp hg₂).2
    let K : Subgroup G := (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G)
    have hinf_dvd : Nat.card K ∣ 7 := by
      rw [← hP7_card P₁]
      exact Subgroup.card_dvd_of_le (show K ≤ (P₁ : Subgroup G) from inf_le_left)
    have hinf_gt1 : 1 < Nat.card K := by
      have : Nontrivial K :=
        ⟨⟨⟨g, hmem₁, hmem₂⟩, 1, fun h => hg1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have hinf_eq7 : Nat.card K = 7 := by
      rcases (Nat.Prime.dvd_iff_eq (by decide) (by omega)).mp hinf_dvd with h
      exact h.symm
    have hinf_eq_P1 : K = (P₁ : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hinf_eq7, hP7_card P₁])
    have hle12 : (P₁ : Subgroup G) ≤ (P₂ : Subgroup G) := by
      rw [← hinf_eq_P1]
      exact inf_le_right
    have heq_sub : (P₁ : Subgroup G) = (P₂ : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hle12 (by rw [hP7_card P₁, hP7_card P₂])
    exact hne (Sylow.ext heq_sub)
  let S : Finset G := Finset.univ.biUnion f
  have hS_card : S.card = 48 := by
    rw [Finset.card_biUnion hf_disj]
    simp [hf_card, hn7]
  have hS_ord : ∀ g ∈ S, orderOf g = 7 := by
    intro g hg
    rw [Finset.mem_biUnion] at hg
    obtain ⟨P, _, hgP⟩ := hg
    have hg1 : g ≠ 1 := (Finset.mem_erase.mp hgP).1
    have hmem : g ∈ (P : Subgroup G) := Set.mem_toFinset.mp (Finset.mem_erase.mp hgP).2
    have hdvd : orderOf g ∣ 7 := by
      rw [← hP7_card P]
      exact Subgroup.orderOf_dvd_natCard (P : Subgroup G) hmem
    have hne1 : orderOf g ≠ 1 := by
      intro h1
      exact hg1 (orderOf_eq_one_iff.mp h1)
    exact ((Nat.Prime.dvd_iff_eq (by decide) hne1).mp hdvd).symm
  have hnt2 : Nontrivial (Sylow 2 G) := sylow_nontrivial_of_isSimple hcomm (by rw [hcard]; decide)
  obtain ⟨Q₁, Q₂, hQne⟩ := hnt2.exists_pair_ne
  let T : Finset G := (Q₁ : Set G).toFinset ∪ (Q₂ : Set G).toFinset
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro g hgS hgT
    have hord7 : orderOf g = 7 := hS_ord g hgS
    have hord_dvd8 : orderOf g ∣ 8 := by
      rcases Finset.mem_union.mp hgT with h1 | h2
      · rw [← hP2_card Q₁]
        exact Subgroup.orderOf_dvd_natCard (Q₁ : Subgroup G) (Set.mem_toFinset.mp h1)
      · rw [← hP2_card Q₂]
        exact Subgroup.orderOf_dvd_natCard (Q₂ : Subgroup G) (Set.mem_toFinset.mp h2)
    rw [hord7] at hord_dvd8
    exact (by decide : ¬ 7 ∣ 8) hord_dvd8
  have hT_ge9 : 9 ≤ T.card := by
    have hnotle : ¬ (Q₂ : Subgroup G) ≤ (Q₁ : Subgroup G) := fun hle =>
      hQne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle (by rw [hP2_card Q₁, hP2_card Q₂])).symm)
    rw [SetLike.not_le_iff_exists] at hnotle
    obtain ⟨x, hx2, hx1⟩ := hnotle
    have hsub : insert x (Q₁ : Set G).toFinset ⊆ T := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact Finset.mem_union_right _ (Set.mem_toFinset.mpr hx2)
      · exact Finset.mem_union_left _ hy1
    have hx_not_in : x ∉ (Q₁ : Set G).toFinset := Set.mem_toFinset.not.mpr hx1
    have hQ1_card : (Q₁ : Set G).toFinset.card = 8 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hP2_card Q₁
    calc
      9 = (Q₁ : Set G).toFinset.card + 1 := by omega
      _ = (insert x (Q₁ : Set G).toFinset).card := (Finset.card_insert_of_notMem hx_not_in).symm
      _ ≤ T.card := Finset.card_le_card hsub
  have hle56 : (S ∪ T).card ≤ 56 := by
    rw [← hfc]
    exact Finset.card_le_univ (S ∪ T)
  rw [Finset.card_union_of_disjoint hST_disj, hS_card] at hle56
  omega

private lemma not_isSimple_commutator_eq_top_of_card_lt_60 {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (hcard : Nat.card G < 60) (hcomm : commutator G = ⊤) : False := by
  have hn2 : 2 ≤ Nat.card G := by
    have h1 : 1 < Nat.card G := Finite.one_lt_card
    omega
  have h30_or_56 : Nat.card G = 30 ∨ Nat.card G = 56 :=
    card_eq_30_or_56 hn2 hcard fun p hp hdvd => sylow_constraints_of_isSimple hcomm hp hdvd
  rcases h30_or_56 with h30 | h56
  · have hsq : Squarefree (Nat.card G) := by
      rw [h30]
      exact squarefree_30
    have : IsZGroup G := IsZGroup.of_squarefree hsq
    exact ne_of_lt (IsZGroup.commutator_lt G) hcomm
  · exact not_card_56_simple hcomm h56

private lemma subsingleton_of_card_eq_and_lt_60 :
    ∀ n : ℕ, n < 60 → ∀ (G : Type) [Group G] [Finite G],
      Nat.card G = n → commutator G = ⊤ → Subsingleton G := by
  intro n
  refine Nat.strongRecOn n fun n ih hn60 G _ _ hcard hcomm => ?_
  by_contra hsub
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hsimple : IsSimpleGroup G
  · exact not_isSimple_commutator_eq_top_of_card_lt_60 (by omega) hcomm
  · have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra hno
      push Not at hno
      apply hsimple
      exact ⟨fun H hH => by_cases (fun hb => Or.inl hb) (fun hb => Or.inr (hno H hH hb))⟩
    obtain ⟨N, hN_norm, hN_bot, hN_top⟩ := hex
    have : N.Normal := hN_norm
    have : Finite (G ⧸ N) :=
      Finite.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    have hN_gt1 : 1 < Nat.card N := by
      have : Nontrivial N := by
        rw [Subgroup.nontrivial_iff_ne_bot]
        exact hN_bot
      exact Finite.one_lt_card
    have hQ_gt1 : 1 < Nat.card (G ⧸ N) := by
      have hne_one : Nat.card (G ⧸ N) ≠ 1 := fun h1 => hN_top (Subgroup.index_eq_one.mp h1)
      have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      omega
    have hQ_lt : Nat.card (G ⧸ N) < n := by
      have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := Subgroup.card_mul_index N
      rw [hcard] at hmul
      nlinarith
    have hQ_sub : Subsingleton (G ⧸ N) :=
      ih (Nat.card (G ⧸ N)) hQ_lt (by omega) (G ⧸ N) rfl (commutator_quotient_eq_top N hcomm)
    have hQ_nt : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
    exact not_subsingleton_iff_nontrivial.mpr hQ_nt hQ_sub

end OMA.P_mo_52552_R2_H1

theorem OMA.solution : OMA.R_mo_52552_R2.H1 := by
  intro G _ _ hcard hcomm
  exact OMA.P_mo_52552_R2_H1.subsingleton_of_card_eq_and_lt_60 (Nat.card G) hcard G rfl hcomm
