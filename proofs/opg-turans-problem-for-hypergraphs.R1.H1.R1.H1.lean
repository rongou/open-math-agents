import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

-- Credit: @dr-jun

/-!
# Turán's `K_4^(3)` bound on 9 vertices (`ex(9, K_4^(3)) ≤ 54`)

Adapts `kns_bound` and `turan_fin6` from
`reductions/opg-turans-problem-for-hypergraphs.R1.H1.R1.lean` by `@gdyan2022`.

Outline:
1. `kns_bound` at `m = 5` yields `ex(5, K_4^(3)) ≤ 7` (`turan_fin5`).
2. Every 14-edge `K_4^(3)`-free family on 6 vertices is 7-regular (`six_regular`).
3. Deletion averaging bounds `Fin 7` by 24; equality is ruled out (`turan_fin7`)
   by examining a degree-10 vertex deletion (7-regular) and the link of a vertex of
   degree `≥ 11`.
4. Deletion averaging yields `ex(8, K_4^(3)) ≤ 36` and `ex(9, K_4^(3)) ≤ 54`.
-/

namespace TuranFin9

private lemma card_superset_succ {α : Type*} [DecidableEq α] {S e : Finset α} {k : ℕ}
    (heS : e ⊆ S) (hek : e.card = k) :
    ((S.powersetCard (k + 1)).filter (fun K => e ⊆ K)).card = S.card - k := by
  classical
  let D : Finset α := S \ e
  let f : {x : α // x ∈ D} → Finset α := fun x => insert x.1 e
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, _⟩ hxy
    dsimp only [f] at hxy
    apply Subtype.ext
    have hmem : x ∈ insert y e := hxy ▸ Finset.mem_insert_self x e
    rcases Finset.mem_insert.mp hmem with rfl | hxe
    · rfl
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 hxe)
  have himg : D.attach.image f = ((S.powersetCard (k + 1)).filter (fun K => e ⊆ K)) := by
    ext K
    simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hx_not : x ∉ e := (Finset.mem_sdiff.mp hx).2
      have hsub : insert x e ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, heS⟩
      have hcard : (insert x e).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hx_not, hek]
      exact ⟨⟨hsub, hcard⟩, Finset.subset_insert x e⟩
    · rintro ⟨⟨hKS, hKcard⟩, heK⟩
      have hcard_sd : (K \ e).card = 1 := by
        have hun := Finset.card_union_of_disjoint (s := K \ e) (t := e) Finset.sdiff_disjoint
        rw [Finset.sdiff_union_of_subset heK, hek, hKcard] at hun
        omega
      rcases Finset.card_pos.mp (by omega : 0 < (K \ e).card) with ⟨x, hx_sd⟩
      have hxK : x ∈ K := (Finset.mem_sdiff.mp hx_sd).1
      have hx_not : x ∉ e := (Finset.mem_sdiff.mp hx_sd).2
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hKS hxK, hx_not⟩, ?_⟩
      have hsub : insert x e ⊆ K := Finset.insert_subset_iff.mpr ⟨hxK, heK⟩
      have hcard : (insert x e).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hx_not, hek]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  have hun := Finset.card_union_of_disjoint (s := D) (t := e) Finset.sdiff_disjoint
  dsimp only [D] at hun ⊢
  rw [Finset.sdiff_union_of_subset heS, hek] at hun
  omega

private lemma kns_bound {m : ℕ} (F : Finset (Finset (Fin m)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin m), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    (m - 3) * F.card ≤ 3 * m.choose 4 := by
  classical
  let U4 : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 4
  have hlhs : ∑ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) = F.card * (m - 3) := by
    have h1 : ∀ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) = m - 3 := by
      intro e he
      rw [← Finset.card_filter]
      simpa [U4] using card_superset_succ (Finset.subset_univ e) (h3 e he)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hrhs : ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) ≤ U4.card * 3 := by
    have h2 : ∀ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) ≤ 3 := by
      intro K hK
      rw [← Finset.card_filter]
      have hK4 : K.card = 4 := (Finset.mem_powersetCard.mp hK).2
      have hsub : F.filter (fun e => e ⊆ K) ⊆ K.powersetCard 3 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, h3 e (Finset.mem_filter.mp he).1⟩
      have hcard_pw : (K.powersetCard 3).card = 4 := by
        rw [Finset.card_powersetCard, hK4]
        decide
      have hle4 : (F.filter (fun e => e ⊆ K)).card ≤ 4 :=
        (Finset.card_le_card hsub).trans_eq hcard_pw
      by_contra hgt
      have heq : F.filter (fun e => e ⊆ K) = K.powersetCard 3 :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      apply hfree K hK4
      rw [← heq]
      exact Finset.filter_subset _ F
    calc ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0)
        ≤ ∑ _K ∈ U4, 3 := Finset.sum_le_sum h2
      _ = U4.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
  have hcomm : ∑ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) =
      ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) := Finset.sum_comm
  have hU4_card : U4.card = m.choose 4 := by
    dsimp only [U4]
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [Nat.mul_comm] at hlhs hrhs
  rw [hlhs] at hcomm
  rw [← hcomm, hU4_card] at hrhs
  exact hrhs

private lemma turan_fin5 (F : Finset (Finset (Fin 5)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 5), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 7 := by
  have h := kns_bound F h3 hfree
  have hc : Nat.choose 5 4 = 5 := by decide
  rw [hc] at h
  omega

private lemma turan_fin6 (F : Finset (Finset (Fin 6)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 6), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 14 := by
  classical
  let U3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  let U4 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 4
  have hU3_card : U3.card = 20 := by
    dsimp only [U3]; rw [Finset.card_powersetCard, Finset.card_fin]; decide
  have hU4_card : U4.card = 15 := by
    dsimp only [U4]; rw [Finset.card_powersetCard, Finset.card_fin]; decide
  have hF_sub : F ⊆ U3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  have hkns := kns_bound F h3 hfree
  have hc64 : Nat.choose 6 4 = 15 := by decide
  rw [hc64] at hkns
  by_contra hgt14
  have hF15 : F.card = 15 := by omega
  let G : Finset (Finset (Fin 6)) := U3 \ F
  have hg3 : ∀ g ∈ G, g.card = 3 := fun g hg =>
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hg).1).2
  have hG_card : G.card = 5 := by
    have hun := Finset.card_union_of_disjoint (s := G) (t := F) Finset.sdiff_disjoint
    dsimp only [G] at hun ⊢
    rw [Finset.sdiff_union_of_subset hF_sub, hU3_card, hF15] at hun
    omega
  have hGK_ge1 : ∀ K ∈ U4, 1 ≤ (G.filter (fun g => g ⊆ K)).card := by
    intro K hK
    have hK4 : K.card = 4 := (Finset.mem_powersetCard.mp hK).2
    by_contra hlt1
    have hemp : G.filter (fun g => g ⊆ K) = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hfree K hK4
    intro e he
    rcases Finset.mem_powersetCard.mp he with ⟨heK, he3⟩
    by_contra he_notF
    have heG : e ∈ G :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he3⟩, he_notF⟩
    have he_filt : e ∈ G.filter (fun g => g ⊆ K) := Finset.mem_filter.mpr ⟨heG, heK⟩
    rw [hemp] at he_filt
    exact Finset.notMem_empty e he_filt
  have hsum_GK : ∑ K ∈ U4, (G.filter (fun g => g ⊆ K)).card = 15 := by
    calc ∑ K ∈ U4, (G.filter (fun g => g ⊆ K)).card
        = ∑ K ∈ U4, ∑ g ∈ G, (if g ⊆ K then 1 else 0) :=
          Finset.sum_congr rfl fun K _ => Finset.card_filter _ _
      _ = ∑ g ∈ G, ∑ K ∈ U4, (if g ⊆ K then 1 else 0) := Finset.sum_comm
      _ = ∑ g ∈ G, (U4.filter (fun K => g ⊆ K)).card :=
          Finset.sum_congr rfl fun g _ => (Finset.card_filter _ _).symm
      _ = ∑ _g ∈ G, (6 - 3) := Finset.sum_congr rfl fun g hg => by
          simpa [U4] using card_superset_succ (Finset.subset_univ g) (hg3 g hg)
      _ = G.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 15 := by omega
  have hGK_le1 : ∀ K ∈ U4, (G.filter (fun g => g ⊆ K)).card ≤ 1 := by
    intro K₀ hK₀
    by_contra hgt1
    have her_ge : 14 ≤ ∑ K ∈ U4.erase K₀, (G.filter (fun g => g ⊆ K)).card := by
      calc 14 = (U4.erase K₀).card * 1 := by rw [Finset.card_erase_of_mem hK₀, hU4_card]
        _ = ∑ _K ∈ U4.erase K₀, 1 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ K ∈ U4.erase K₀, (G.filter (fun g => g ⊆ K)).card :=
            Finset.sum_le_sum fun K hK => hGK_ge1 K (Finset.mem_of_mem_erase hK)
    have hsplit := Finset.add_sum_erase U4 (fun K => (G.filter (fun g => g ⊆ K)).card) hK₀
    omega
  have hinter_le1 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → (g₁ ∩ g₂).card ≤ 1 := by
    intro g₁ hg₁ g₂ hg₂ hne
    by_contra hge2
    have hun_inter := Finset.card_union_add_card_inter g₁ g₂
    rw [hg3 g₁ hg₁, hg3 g₂ hg₂] at hun_inter
    have hun_not_le3 : ¬ (g₁ ∪ g₂).card ≤ 3 := by
      intro hle3
      have heq1 : g₁ = g₁ ∪ g₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hg3 g₁ hg₁]; exact hle3)
      have heq2 : g₂ = g₁ ∪ g₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hg3 g₂ hg₂]; exact hle3)
      exact hne (heq1.trans heq2.symm)
    have hun4 : (g₁ ∪ g₂).card = 4 := by omega
    have hK₀_mem : g₁ ∪ g₂ ∈ U4 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hun4⟩
    have hpair_sub : ({g₁, g₂} : Finset (Finset (Fin 6))) ⊆ G.filter (fun g => g ⊆ g₁ ∪ g₂) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hg₁, Finset.subset_union_left⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hg₂, Finset.subset_union_right⟩)⟩
    have hpair_card : ({g₁, g₂} : Finset (Finset (Fin 6))).card = 2 := Finset.card_pair hne
    have hge2_f : 2 ≤ (G.filter (fun g => g ⊆ g₁ ∪ g₂)).card :=
      hpair_card ▸ Finset.card_le_card hpair_sub
    have hle1_f := hGK_le1 (g₁ ∪ g₂) hK₀_mem
    omega
  have hsum_deg : ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card = 15 := by
    calc ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card
        = ∑ v : Fin 6, ∑ g ∈ G, (if v ∈ g then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ g ∈ G, ∑ v : Fin 6, (if v ∈ g then 1 else 0) := Finset.sum_comm
      _ = ∑ g ∈ G, ((Finset.univ : Finset (Fin 6)).filter (fun v => v ∈ g)).card :=
          Finset.sum_congr rfl fun g _ => (Finset.card_filter _ _).symm
      _ = ∑ g ∈ G, g.card := Finset.sum_congr rfl fun g _ => by simp
      _ = ∑ _g ∈ G, 3 := Finset.sum_congr rfl fun g hg => hg3 g hg
      _ = G.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 15 := by omega
  have hex_v : ∃ v₀ : Fin 6, 3 ≤ (G.filter (fun g => v₀ ∈ g)).card := by
    by_contra hall_le2
    have hle12 : ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card ≤ 12 := by
      calc ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card
          ≤ ∑ _v : Fin 6, 2 := Finset.sum_le_sum fun v _ => by
            by_contra hgt2; exact hall_le2 ⟨v, by omega⟩
        _ = 12 := by simp
    omega
  rcases hex_v with ⟨v₀, hv₀⟩
  let Gv : Finset (Finset (Fin 6)) := G.filter (fun g => v₀ ∈ g)
  let B : Finset (Fin 6) := Gv.biUnion (fun g => g.erase v₀)
  have hB_sub : B ⊆ (Finset.univ : Finset (Fin 6)).erase v₀ := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨g, _, hw_er⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1, Finset.mem_univ w⟩
  have hB_le5 : B.card ≤ 5 := by
    calc B.card ≤ ((Finset.univ : Finset (Fin 6)).erase v₀).card := Finset.card_le_card hB_sub
      _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
  have hB_disj : ∀ g₁ ∈ Gv, ∀ g₂ ∈ Gv, g₁ ≠ g₂ → Disjoint (g₁.erase v₀) (g₂.erase v₀) := by
    intro g₁ hg₁ g₂ hg₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hw_ne : w ≠ v₀ := (Finset.mem_erase.mp hw₁).1
    have hsub_int : ({w, v₀} : Finset (Fin 6)) ⊆ g₁ ∩ g₂ :=
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₂).2⟩,
         Finset.singleton_subset_iff.mpr
           (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2⟩)⟩
    have hcard2 : ({w, v₀} : Finset (Fin 6)).card = 2 := Finset.card_pair hw_ne
    have hge2 : 2 ≤ (g₁ ∩ g₂).card := hcard2 ▸ Finset.card_le_card hsub_int
    have hle1 := hinter_le1 g₁ (Finset.mem_filter.mp hg₁).1 g₂ (Finset.mem_filter.mp hg₂).1 hne
    omega
  have hB_ge6 : 6 ≤ B.card := by
    have hbi : B.card = ∑ g ∈ Gv, (g.erase v₀).card := Finset.card_biUnion hB_disj
    have her2 : ∀ g ∈ Gv, (g.erase v₀).card = 2 := fun g hg => by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hg).2,
        hg3 g (Finset.mem_filter.mp hg).1]
    rw [Finset.sum_congr rfl her2, Finset.sum_const, smul_eq_mul] at hbi
    change 3 ≤ Gv.card at hv₀
    omega
  omega

private noncomputable def pull {n : ℕ} (v : Fin (n + 1)) (e : Finset (Fin (n + 1))) :
    Finset (Fin n) :=
  e.preimage v.succAbove Fin.succAbove_right_injective.injOn

private lemma pull_image_eq {n : ℕ} {v : Fin (n + 1)} {e : Finset (Fin (n + 1))} (hv : v ∉ e) :
    (pull v e).image v.succAbove = e := by
  ext x
  simp only [pull, Finset.mem_image, Finset.mem_preimage]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨z, hx, rfl⟩

private lemma pull_injOn {n : ℕ} (v : Fin (n + 1)) (S : Finset (Finset (Fin (n + 1))))
    (hno : ∀ e ∈ S, v ∉ e) :
    Set.InjOn (pull v) S := by
  intro e₁ he₁ e₂ he₂ h
  have := congrArg (Finset.image v.succAbove) h
  rwa [pull_image_eq (hno e₁ he₁), pull_image_eq (hno e₂ he₂)] at this

private noncomputable def delFamily {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (v : Fin (n + 1)) : Finset (Finset (Fin n)) :=
  (F.filter (fun e => v ∉ e)).image (pull v)

private lemma delFamily_card {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) (v : Fin (n + 1)) :
    (delFamily F v).card = (F.filter (fun e => v ∉ e)).card :=
  Finset.card_image_of_injOn (pull_injOn v _ fun _ he => (Finset.mem_filter.mp he).2)

private lemma delFamily_edges {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (h3 : ∀ e ∈ F, e.card = 3) (v : Fin (n + 1)) :
    ∀ e' ∈ delFamily F v, e'.card = 3 := by
  intro e' he'
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  have heF : e ∈ F := (Finset.mem_filter.mp he).1
  have hv : v ∉ e := (Finset.mem_filter.mp he).2
  have him := pull_image_eq hv
  have hcard : ((pull v e).image v.succAbove).card = (pull v e).card :=
    Finset.card_image_of_injective _ Fin.succAbove_right_injective
  rw [← hcard, him, h3 e heF]

private lemma delFamily_free {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (hfree : ∀ K : Finset (Fin (n + 1)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (v : Fin (n + 1)) :
    ∀ K : Finset (Fin n), K.card = 4 → ¬ K.powersetCard 3 ⊆ delFamily F v := by
  intro K hK4 hsub
  let K' : Finset (Fin (n + 1)) := K.image v.succAbove
  have hK'4 : K'.card = 4 := by
    dsimp only [K']
    rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hK4]
  apply hfree K' hK'4
  intro t' ht'
  rcases Finset.mem_powersetCard.mp ht' with ⟨ht'K, ht'3⟩
  have ht'_no_v : v ∉ t' := by
    intro hv
    rcases Finset.mem_image.mp (ht'K hv) with ⟨y, _, hy⟩
    exact Fin.succAbove_ne v y hy
  let t : Finset (Fin n) := pull v t'
  have him : t.image v.succAbove = t' := pull_image_eq ht'_no_v
  have htK : t ⊆ K := by
    intro y hy
    have hmem : v.succAbove y ∈ t' := Finset.mem_preimage.mp hy
    rcases Finset.mem_image.mp (ht'K hmem) with ⟨z, hzK, hzx⟩
    exact (Fin.succAbove_right_injective hzx) ▸ hzK
  have ht3 : t.card = 3 := by
    have hcard : (t.image v.succAbove).card = t.card :=
      Finset.card_image_of_injective _ Fin.succAbove_right_injective
    rw [← hcard, him, ht'3]
  have ht_mem : t ∈ delFamily F v := hsub (Finset.mem_powersetCard.mpr ⟨htK, ht3⟩)
  rcases Finset.mem_image.mp ht_mem with ⟨e, he, heq⟩
  have heF : e ∈ F := (Finset.mem_filter.mp he).1
  have he_no_v : v ∉ e := (Finset.mem_filter.mp he).2
  have him_e : e = t.image v.succAbove := by rw [← heq, pull_image_eq he_no_v]
  rwa [← him, ← him_e]

private lemma delFamily_deg {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    {u v : Fin (n + 1)} (huv : u ≠ v) :
    let w := Classical.choose (Fin.exists_succAbove_eq huv)
    ((delFamily F v).filter (fun e' => w ∈ e')).card =
      (F.filter (fun e => u ∈ e ∧ v ∉ e)).card := by
  classical
  intro w
  have hw : v.succAbove w = u := Classical.choose_spec (Fin.exists_succAbove_eq huv)
  have heq : (delFamily F v).filter (fun e' => w ∈ e') =
      (F.filter (fun e => u ∈ e ∧ v ∉ e)).image (pull v) := by
    ext e'
    simp only [delFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, ⟨heF, hvn⟩, rfl⟩, hwe⟩
      refine ⟨e, ⟨heF, ?_, hvn⟩, rfl⟩
      rw [← hw]
      exact Finset.mem_preimage.mp hwe
    · rintro ⟨e, ⟨heF, hue, hvn⟩, rfl⟩
      refine ⟨⟨e, ⟨heF, hvn⟩, rfl⟩, ?_⟩
      rw [pull, Finset.mem_preimage, hw]
      exact hue
  rw [heq]
  exact Finset.card_image_of_injOn (pull_injOn v _ fun _ he => (Finset.mem_filter.mp he).2.2)

private lemma sum_filter_not_card {m : ℕ} (F : Finset (Finset (Fin m)))
    (h3 : ∀ e ∈ F, e.card = 3) :
    ∑ v : Fin m, (F.filter (fun e => v ∉ e)).card = F.card * (m - 3) := by
  classical
  calc ∑ v : Fin m, (F.filter (fun e => v ∉ e)).card
      = ∑ v : Fin m, ∑ e ∈ F, (if v ∉ e then 1 else 0) :=
        Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
    _ = ∑ e ∈ F, ∑ v : Fin m, (if v ∉ e then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ F, ((Finset.univ : Finset (Fin m)).filter (fun v => v ∉ e)).card :=
        Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    _ = ∑ _e ∈ F, (m - 3) := Finset.sum_congr rfl fun e he => by
        have hfeq : (Finset.univ : Finset (Fin m)).filter (fun v => v ∉ e) = Finset.univ \ e := by
          ext v; simp
        rw [hfeq]
        have hun := Finset.card_union_of_disjoint (s := Finset.univ \ e) (t := e)
          Finset.sdiff_disjoint
        rw [Finset.sdiff_union_of_subset (Finset.subset_univ e), Finset.card_fin, h3 e he] at hun
        omega
    _ = F.card * (m - 3) := by rw [Finset.sum_const, smul_eq_mul]

private lemma deletion_avg {n B : ℕ}
    (hbound : ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = 3) →
      (∀ K : Finset (Fin n), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) → G.card ≤ B)
    (F : Finset (Finset (Fin (n + 1))))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin (n + 1)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    (n + 1 - 3) * F.card ≤ (n + 1) * B := by
  have hsum := sum_filter_not_card F h3
  have hle : ∑ v : Fin (n + 1), (F.filter (fun e => v ∉ e)).card ≤ (n + 1) * B := by
    calc ∑ v : Fin (n + 1), (F.filter (fun e => v ∉ e)).card
        = ∑ v : Fin (n + 1), (delFamily F v).card :=
          Finset.sum_congr rfl fun v _ => (delFamily_card F v).symm
      _ ≤ ∑ _v : Fin (n + 1), B :=
          Finset.sum_le_sum fun v _ =>
            hbound (delFamily F v) (delFamily_edges F h3 v) (delFamily_free F hfree v)
      _ = (n + 1) * B := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hsum] at hle
  simpa only [Nat.mul_comm] using hle

private lemma six_regular (F : Finset (Finset (Fin 6)))
    (hcard : F.card = 14)
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 6), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    ∀ v : Fin 6, (F.filter (fun e => v ∈ e)).card = 7 := by
  have hle : ∀ v : Fin 6, (F.filter (fun e => v ∉ e)).card ≤ 7 := fun v => by
    rw [← delFamily_card F v]
    exact turan_fin5 (delFamily F v) (delFamily_edges F h3 v) (delFamily_free F hfree v)
  have hsum : ∑ v : Fin 6, (F.filter (fun e => v ∉ e)).card = 42 := by
    rw [sum_filter_not_card F h3, hcard]
  have heq_not : ∀ v : Fin 6, (F.filter (fun e => v ∉ e)).card = 7 := by
    intro v
    by_contra hne
    have hlt_v : (F.filter (fun e => v ∉ e)).card < 7 := lt_of_le_of_ne (hle v) hne
    have hlt_sum : ∑ u : Fin 6, (F.filter (fun e => u ∉ e)).card < ∑ _u : Fin 6, 7 :=
      Finset.sum_lt_sum (fun u _ => hle u) ⟨v, Finset.mem_univ v, hlt_v⟩
    simp at hlt_sum
    omega
  intro v
  have hpart := Finset.card_filter_add_card_filter_not (fun e => v ∈ e) (s := F)
  have hnot := heq_not v
  omega

private lemma turan_fin7 (F : Finset (Finset (Fin 7)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 7), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 23 := by
  classical
  by_contra hgt23
  obtain ⟨F0, hF0_sub, hF0_card⟩ := Finset.exists_subset_card_eq (show 24 ≤ F.card by omega)
  have h3_0 : ∀ e ∈ F0, e.card = 3 := fun e he => h3 e (hF0_sub he)
  have hfree_0 : ∀ K : Finset (Fin 7), K.card = 4 → ¬ K.powersetCard 3 ⊆ F0 :=
    fun K hK hsub => hfree K hK (hsub.trans hF0_sub)
  let deg : Fin 7 → ℕ := fun v => (F0.filter (fun e => v ∈ e)).card
  let codeg : Fin 7 → Fin 7 → ℕ := fun u v => (F0.filter (fun e => u ∈ e ∧ v ∈ e)).card
  have hdeg_ge10 : ∀ v : Fin 7, 10 ≤ deg v := by
    intro v
    have hdel : (F0.filter (fun e => v ∉ e)).card ≤ 14 := by
      rw [← delFamily_card F0 v]
      exact turan_fin6 (delFamily F0 v) (delFamily_edges F0 h3_0 v) (delFamily_free F0 hfree_0 v)
    have hpart := Finset.card_filter_add_card_filter_not (fun e => v ∈ e) (s := F0)
    change deg v + (F0.filter (fun e => v ∉ e)).card = F0.card at hpart
    omega
  have hsum_deg : ∑ v : Fin 7, deg v = 72 := by
    calc ∑ v : Fin 7, deg v
        = ∑ v : Fin 7, ∑ e ∈ F0, (if v ∈ e then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
      _ = ∑ e ∈ F0, ∑ v : Fin 7, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ F0, ((Finset.univ : Finset (Fin 7)).filter (fun v => v ∈ e)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
      _ = ∑ e ∈ F0, e.card := Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ _e ∈ F0, 3 := Finset.sum_congr rfl fun e he => h3_0 e he
      _ = F0.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 72 := by omega
  have hcodeg_sum : ∀ x : Fin 7, ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase x, codeg x v = 2 * deg x := by
    intro x
    calc ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase x, codeg x v
        = ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase x,
            ∑ e ∈ F0.filter (fun e => x ∈ e), (if v ∈ e then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [codeg]
          rw [Finset.card_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hx : x ∈ e <;> by_cases hv : v ∈ e <;> simp [hx, hv]
      _ = ∑ e ∈ F0.filter (fun e => x ∈ e),
            ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase x, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ F0.filter (fun e => x ∈ e), (((Finset.univ : Finset (Fin 7)).erase x).filter (fun v => v ∈ e)).card :=
          Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
      _ = ∑ e ∈ F0.filter (fun e => x ∈ e), (e.erase x).card := by
          refine Finset.sum_congr rfl fun e _ => congrArg Finset.card ?_
          ext v; simp [and_comm]
      _ = ∑ _e ∈ F0.filter (fun e => x ∈ e), 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
            h3_0 e (Finset.mem_filter.mp he).1]
      _ = 2 * deg x := by rw [Finset.sum_const, smul_eq_mul]; dsimp only [deg]; ring
  have hcodeg_of_deg10 : ∀ v : Fin 7, deg v = 10 → ∀ u : Fin 7, u ≠ v → codeg u v = deg u - 7 := by
    intro v hv10 u huv
    have hdel14 : (delFamily F0 v).card = 14 := by
      have hsub : (delFamily F0 v).card = (F0.filter (fun e => v ∉ e)).card := by
        convert delFamily_card F0 v
      rw [hsub]
      have hpart := Finset.card_filter_add_card_filter_not (fun e => v ∈ e) (s := F0)
      change deg v + (F0.filter (fun e => v ∉ e)).card = F0.card at hpart
      rw [hv10, hF0_card] at hpart
      omega
    have hreg := six_regular (delFamily F0 v) hdel14 (delFamily_edges F0 h3_0 v)
      (delFamily_free F0 hfree_0 v)
    have h7 := hreg (Classical.choose (Fin.exists_succAbove_eq huv))
    have hdu := delFamily_deg F0 huv
    dsimp only at hdu
    have hno_v : (F0.filter (fun e => u ∈ e ∧ v ∉ e)).card = 7 := by
      rw [← hdu]
      exact h7
    have hsplit : deg u = codeg u v + (F0.filter (fun e => u ∈ e ∧ v ∉ e)).card := by
      have hp := Finset.card_filter_add_card_filter_not (fun e => v ∈ e) (s := F0.filter (fun e => u ∈ e))
      have ha : (F0.filter (fun e => u ∈ e)).filter (fun e => v ∈ e) = F0.filter (fun e => u ∈ e ∧ v ∈ e) := by
        ext e; simp [and_assoc]
      have hb : (F0.filter (fun e => u ∈ e)).filter (fun e => v ∉ e) = F0.filter (fun e => u ∈ e ∧ v ∉ e) := by
        ext e; simp [and_assoc]
      rw [ha, hb] at hp
      exact hp.symm
    omega
  let S : Finset (Fin 7) := Finset.univ.filter (fun v => deg v = 10)
  let T : Finset (Fin 7) := Finset.univ.filter (fun v => 11 ≤ deg v)
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    have h1 := (Finset.mem_filter.mp hvS).2
    have h2 := (Finset.mem_filter.mp hvT).2
    omega
  have hST_union : S ∪ T = Finset.univ := by
    ext v
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Nat.eq_or_lt_of_le (hdeg_ge10 v) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hST_card : S.card + T.card = 7 := by
    have hu := Finset.card_union_of_disjoint hST_disj
    rw [hST_union, Finset.card_fin] at hu
    exact hu.symm
  have hsum_ST : ∑ v ∈ S, deg v + ∑ v ∈ T, deg v = 72 := by
    rw [← Finset.sum_union hST_disj, hST_union]
    exact hsum_deg
  have hS_sum : ∑ v ∈ S, deg v = 10 * S.card := by
    calc ∑ v ∈ S, deg v = ∑ _v ∈ S, 10 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 10 * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hT_sum_ge : 11 * T.card ≤ ∑ v ∈ T, deg v := by
    calc 11 * T.card = ∑ _v ∈ T, 11 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ T, deg v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have hT_le2 : T.card ≤ 2 := by omega
  have hT_ge1 : 1 ≤ T.card := by
    by_contra h0
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hT0, Finset.sum_empty] at hsum_ST
    omega
  rcases (show T.card = 1 ∨ T.card = 2 by omega) with hT1 | hT2
  · obtain ⟨x, hxT⟩ := Finset.card_eq_one.mp hT1
    have hS_eq : S = (Finset.univ : Finset (Fin 7)).erase x := by
      ext v
      have hmem : v ∈ S ∨ v = x := by
        rcases Finset.mem_union.mp (hST_union ▸ Finset.mem_univ v) with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [hxT] using h)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hv hvx
        subst hvx
        exact Finset.disjoint_left.mp hST_disj hv (by simp [hxT])
      · intro hne
        exact hmem.resolve_right hne
    have hS6 : S.card = 6 := by rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
    have hdegx : deg x = 12 := by
      rw [hxT, Finset.sum_singleton] at hsum_ST
      omega
    have hsum_x := hcodeg_sum x
    have h5 : ∀ v ∈ (Finset.univ : Finset (Fin 7)).erase x, codeg x v = 5 := by
      intro v hv
      have hvS : v ∈ S := hS_eq ▸ hv
      have hv10 : deg v = 10 := (Finset.mem_filter.mp hvS).2
      have hne : x ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hc := hcodeg_of_deg10 v hv10 x hne
      omega
    have h30 : ∑ v ∈ (Finset.univ : Finset (Fin 7)).erase x, codeg x v = 30 := by
      rw [Finset.sum_congr rfl h5, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
      decide
    omega
  · obtain ⟨x, y, hxy, hTxy⟩ := Finset.card_eq_two.mp hT2
    have hxT : x ∈ T := by rw [hTxy]; simp
    have hyT : y ∈ T := by rw [hTxy]; simp
    have hx11 : 11 ≤ deg x := (Finset.mem_filter.mp hxT).2
    have hy11 : 11 ≤ deg y := (Finset.mem_filter.mp hyT).2
    have hS5 : S.card = 5 := by omega
    have hdeg_xy : deg x = 11 ∧ deg y = 11 := by
      have hsumT : ∑ v ∈ T, deg v = deg x + deg y := by
        rw [hTxy, Finset.sum_pair hxy]
      omega
    have hS_eq : S = (Finset.univ : Finset (Fin 7)) \ {x, y} := by
      ext v
      have hmem : v ∈ S ∨ v = x ∨ v = y := by
        rcases Finset.mem_union.mp (hST_union ▸ Finset.mem_univ v) with h | h
        · exact Or.inl h
        · exact Or.inr (by simpa [hTxy] using h)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hv hxy_v
        rcases hxy_v with rfl | rfl
        · exact Finset.disjoint_left.mp hST_disj hv hxT
        · exact Finset.disjoint_left.mp hST_disj hv hyT
      · intro hnot
        rcases hmem with h | rfl | rfl
        · exact h
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
    have hS_no_x : x ∉ S := fun hx => Finset.disjoint_left.mp hST_disj hx hxT
    have hS_no_y : y ∉ S := fun hy => Finset.disjoint_left.mp hST_disj hy hyT
    have hcodeg_x_S : ∀ v ∈ S, codeg x v = 4 := by
      intro v hv
      have hv10 : deg v = 10 := (Finset.mem_filter.mp hv).2
      have hne : x ≠ v := fun h => hS_no_x (h ▸ hv)
      have hc := hcodeg_of_deg10 v hv10 x hne
      omega
    have her_x : (Finset.univ : Finset (Fin 7)).erase x = insert y S := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, hS_eq,
        Finset.mem_sdiff, Finset.mem_singleton, true_and, not_or]
      by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp [hvx, hvy, hxy, hxy.symm]
    have hcodeg_xy : codeg x y = 2 := by
      have hsum_x := hcodeg_sum x
      rw [her_x, Finset.sum_insert hS_no_y, Finset.sum_congr rfl hcodeg_x_S,
        Finset.sum_const, smul_eq_mul, hS5] at hsum_x
      omega
    let Fx := F0.filter (fun e => x ∈ e)
    let Fy := F0.filter (fun e => y ∈ e)
    let FS := F0.filter (fun e => e ⊆ S)
    have hFS_eq : FS = F0.filter (fun e => ¬ (x ∈ e ∨ y ∈ e)) := by
      ext e
      simp only [FS, Finset.mem_filter, not_or]
      refine and_congr_right fun _ => ?_
      constructor
      · intro heS; exact ⟨fun hx => hS_no_x (heS hx), fun hy => hS_no_y (heS hy)⟩
      · rintro ⟨hx, hy⟩ z hz
        rw [hS_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ z, ?_⟩
        rintro (rfl | rfl)
        · exact hx hz
        · exact hy hz
    have hFx_union_y : (Fx ∪ Fy).card = 20 := by
      have hcu := Finset.card_union_add_card_inter Fx Fy
      have hinter : Fx ∩ Fy = F0.filter (fun e => x ∈ e ∧ y ∈ e) := by
        ext e
        simp only [Fx, Fy, Finset.mem_inter, Finset.mem_filter]
        tauto
      rw [hinter] at hcu
      change (Fx ∪ Fy).card + codeg x y = deg x + deg y at hcu
      omega
    have hFx_union_y_filt : Fx ∪ Fy = F0.filter (fun e => x ∈ e ∨ y ∈ e) := by
      ext e; simp [Fx, Fy, and_or_left]
    have hFS_card : FS.card = 4 := by
      have hp := Finset.card_filter_add_card_filter_not (fun e => x ∈ e ∨ y ∈ e) (s := F0)
      rw [← hFx_union_y_filt, ← hFS_eq] at hp
      omega
    let FxNoY := F0.filter (fun e => x ∈ e ∧ y ∉ e)
    have hFxNoY_card : FxNoY.card = 9 := by
      have hp := Finset.card_filter_add_card_filter_not (fun e => y ∈ e) (s := Fx)
      have ha : Fx.filter (fun e => y ∈ e) = F0.filter (fun e => x ∈ e ∧ y ∈ e) := by
        ext e; simp [Fx, and_assoc]
      have hb : Fx.filter (fun e => y ∉ e) = FxNoY := by
        ext e; simp [Fx, FxNoY, and_assoc]
      rw [ha, hb] at hp
      change codeg x y + FxNoY.card = deg x at hp
      omega
    let Ex : Finset (Finset (Fin 7)) := (S.powersetCard 2).filter (fun p => insert x p ∈ F0)
    have hEx_eq : Ex = FxNoY.image (fun e => e.erase x) := by
      ext p
      simp only [Ex, FxNoY, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hpS, hp2⟩, hins⟩
        have hxp : x ∉ p := fun hx => hS_no_x (hpS hx)
        have hyp : y ∉ p := fun hy => hS_no_y (hpS hy)
        refine ⟨insert x p, ⟨hins, Finset.mem_insert_self x p, ?_⟩, Finset.erase_insert hxp⟩
        simp [hxy.symm, hyp]
      · rintro ⟨e, ⟨heF, hxe, hye⟩, rfl⟩
        have heS : e.erase x ⊆ S := by
          intro z hz
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hze : z ∈ e := (Finset.mem_erase.mp hz).2
          rw [hS_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨Finset.mem_univ z, ?_⟩
          rintro (rfl | rfl)
          · exact hzx rfl
          · exact hye hze
        refine ⟨⟨heS, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hxe, h3_0 e heF]
        · rwa [Finset.insert_erase hxe]
    have hEx_inj : Set.InjOn (fun e : Finset (Fin 7) => e.erase x) FxNoY := by
      intro e₁ he₁ e₂ he₂ h
      have h1 := (Finset.mem_filter.mp he₁).2.1
      have h2 := (Finset.mem_filter.mp he₂).2.1
      have := congrArg (insert x) h
      rwa [Finset.insert_erase h1, Finset.insert_erase h2] at this
    have hEx_card : Ex.card = 9 := by
      rw [hEx_eq, Finset.card_image_of_injOn hEx_inj, hFxNoY_card]
    let M : Finset (Finset (Fin 7)) := S.powersetCard 2 \ Ex
    have hEx_sub : Ex ⊆ S.powersetCard 2 := Finset.filter_subset _ _
    have hM_card : M.card = 1 := by
      have hu := Finset.card_union_of_disjoint (s := M) (t := Ex) Finset.sdiff_disjoint
      dsimp only [M] at hu ⊢
      rw [Finset.sdiff_union_of_subset hEx_sub, Finset.card_powersetCard, hS5] at hu
      have hc52 : Nat.choose 5 2 = 10 := by decide
      omega
    obtain ⟨p₀, hp₀M⟩ := Finset.card_eq_one.mp hM_card
    have hp₀_mem : p₀ ∈ S.powersetCard 2 := by
      have hp₀ : p₀ ∈ M := by rw [hp₀M]; simp
      exact (Finset.mem_sdiff.mp hp₀).1
    have hp₀S : p₀ ⊆ S := (Finset.mem_powersetCard.mp hp₀_mem).1
    have hp₀2 : p₀.card = 2 := (Finset.mem_powersetCard.mp hp₀_mem).2
    have hFS_sub : FS ⊆ (S.powersetCard 3).filter (fun e => p₀ ⊆ e) := by
      intro e heFS
      have heF : e ∈ F0 := (Finset.mem_filter.mp heFS).1
      have heS : e ⊆ S := (Finset.mem_filter.mp heFS).2
      have he3 : e.card = 3 := h3_0 e heF
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heS, he3⟩, ?_⟩
      by_contra hno_p0
      have hall : ∀ p ∈ e.powersetCard 2, p ∈ Ex := by
        intro p hp
        by_contra hp_not
        have hpS : p ∈ S.powersetCard 2 := by
          rcases Finset.mem_powersetCard.mp hp with ⟨hpe, hp2⟩
          exact Finset.mem_powersetCard.mpr ⟨hpe.trans heS, hp2⟩
        have hpM : p ∈ M := Finset.mem_sdiff.mpr ⟨hpS, hp_not⟩
        rw [hp₀M, Finset.mem_singleton] at hpM
        subst hpM
        exact hno_p0 (Finset.mem_powersetCard.mp hp).1
      have hxe : x ∉ e := fun hx => hS_no_x (heS hx)
      let K : Finset (Fin 7) := insert x e
      have hK4 : K.card = 4 := by
        dsimp only [K]; rw [Finset.card_insert_of_notMem hxe, he3]
      apply hfree_0 K hK4
      intro t ht
      rcases Finset.mem_powersetCard.mp ht with ⟨htK, ht3⟩
      by_cases hxt : x ∈ t
      · have hter : t.erase x ∈ e.powersetCard 2 := by
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro z hz
            have hzx := (Finset.mem_erase.mp hz).1
            have hzt := (Finset.mem_erase.mp hz).2
            rcases Finset.mem_insert.mp (htK hzt) with rfl | hze
            · exact absurd rfl hzx
            · exact hze
          · rw [Finset.card_erase_of_mem hxt, ht3]
        have hins : insert x (t.erase x) ∈ F0 := (Finset.mem_filter.mp (hall _ hter)).2
        rwa [Finset.insert_erase hxt] at hins
      · have hte : t ⊆ e := by
          intro z hz
          rcases Finset.mem_insert.mp (htK hz) with rfl | hze
          · exact absurd hz hxt
          · exact hze
        have hteq : t = e := Finset.eq_of_subset_of_card_le hte (by omega)
        exact hteq ▸ heF
    have hle3 : FS.card ≤ 3 := by
      calc FS.card ≤ ((S.powersetCard 3).filter (fun e => p₀ ⊆ e)).card := Finset.card_le_card hFS_sub
        _ = S.card - 2 := card_superset_succ hp₀S hp₀2
        _ = 3 := by omega
    omega

private lemma turan_fin8 (F : Finset (Finset (Fin 8)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 8), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 36 := by
  have h := deletion_avg (n := 7) (B := 23) turan_fin7 F h3 hfree
  omega

private lemma turan_fin9 (F : Finset (Finset (Fin 9)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 9), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 54 := by
  have h := deletion_avg (n := 8) (B := 36) turan_fin8 F h3 hfree
  omega

end TuranFin9

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1.H1 :=
  TuranFin9.turan_fin9
