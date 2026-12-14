import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# MathOverflow 206188, non-normal case: reduction to groups without abelian normal subgroups

Claim (the step `mo-206188.R1.H2`, here proved for every subgroup `H`): if the subgroups between `H`
and the finite group `G` have pairwise distinct orders, then `G = ⟨H, g⟩` for some `g`.

The proof is a strong induction on `|G|`. If `G` has a nontrivial abelian normal subgroup, take one,
`M`, of least order; it is a minimal normal subgroup. The interval above `HM/M` in `G/M` again has
distinct orders, so by induction `⟨H, g⟩ M = G` for some `g`. For `n ∈ M` put `X_n = ⟨H, g n⟩`; then
`X_n M = G`. If no `X_n` is all of `G`, then `X_n ∩ M` is normalized by `X_n` and by the abelian `M`,
hence normal in `G`, hence trivial by minimality (`M ≤ X_n` would give `X_n = G`). So every `X_n` is a
complement of `M` and has order `|G/M|`; distinct orders force all `X_n` to coincide, and the common
subgroup contains `g` and every `g n`, hence `M`: a contradiction. So some `⟨H, g n⟩ = G`.

What remains are the groups with no nontrivial abelian normal subgroup (trivial solvable radical):
`H1` treats the simple ones (non-abelian simple groups), `H2` the others. Computer checks found no
counterexample in A5, S5, A6, PSL(2,7), PSL(2,11), A5×C2, A5×C3, A5×S3.
-/

namespace OMA.R_mo_206188_R1_H2_R1

/-- The claim for non-abelian simple groups (simple groups with no nontrivial abelian normal subgroup). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (H : Subgroup G),
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- The claim for groups that are not simple and have no nontrivial abelian normal subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ IsSimpleGroup G →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

lemma card_comap_mk {G : Type} [Group G] [Finite G] (M : Subgroup G) [M.Normal]
    (K : Subgroup (G ⧸ M)) :
    Nat.card (K.comap (QuotientGroup.mk' M)) = Nat.card K * Nat.card M := by
  have h1 := Subgroup.card_mul_index (K.comap (QuotientGroup.mk' M))
  have h2 := Subgroup.card_mul_index K
  rw [Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective M)] at h1
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
  have hidx : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hidx
  rw [h1, h3, ← h2]
  ring

lemma card_of_compl {G : Type} [Group G] [Finite G] (M X : Subgroup G) [M.Normal]
    (hinf : X ⊓ M = ⊥) (hsup : X ⊔ M = ⊤) : Nat.card X = Nat.card (G ⧸ M) := by
  apply Nat.card_eq_of_bijective (fun x : X => ((x : G) : G ⧸ M))
  constructor
  · intro a b hab
    have h1 : (a : G)⁻¹ * b ∈ M := QuotientGroup.eq.1 hab
    have h2 : (a : G)⁻¹ * b ∈ X := X.mul_mem (X.inv_mem a.2) b.2
    have h3 : (a : G)⁻¹ * b ∈ X ⊓ M := ⟨h2, h1⟩
    rw [hinf, Subgroup.mem_bot, inv_mul_eq_one] at h3
    exact Subtype.ext h3
  · intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hy : y ∈ ((X ⊔ M : Subgroup G) : Set G) := by rw [hsup]; trivial
    rw [Subgroup.mul_normal] at hy
    obtain ⟨x, hx, m, hm, rfl⟩ := hy
    refine ⟨⟨x, hx⟩, ?_⟩
    change ((x : G) : G ⧸ M) = ((x * m : G) : G ⧸ M)
    rw [QuotientGroup.eq]
    simpa using hm

theorem full (h1 : H1) (h2 : H2) : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
    ∀ H : Subgroup G, (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn H hdist
  classical
  by_cases hA : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x
  · -- an abelian normal subgroup of least order is minimal normal
    have hP : ∃ c, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧
        Nat.card N = c := by
      obtain ⟨N, h⟩ := hA
      exact ⟨_, N, h.1, h.2.1, h.2.2, rfl⟩
    obtain ⟨M, hMn, hMne, hMab, hMc⟩ := Nat.find_spec hP
    have hMmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ M → K = M := by
      intro K hK hKne hKM
      have hle := Nat.find_min' hP ⟨K, hK, hKne, fun x hx y hy => hMab x (hKM hx) y (hKM hy), rfl⟩
      exact Subgroup.eq_of_le_of_card_ge hKM (by omega)
    have := hMn
    set f : G →* G ⧸ M := QuotientGroup.mk' M with hfdef
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
    have hcardQ : Nat.card (G ⧸ M) < n := by
      have hcG := Subgroup.card_eq_card_quotient_mul_card_subgroup M
      have hM1 : 1 < Nat.card M := (Subgroup.one_lt_card_iff_ne_bot M).2 hMne
      have hQpos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
      rw [← hn, hcG]
      nlinarith
    have hdistQ : ∀ K L : Subgroup (G ⧸ M), H.map f ≤ K → H.map f ≤ L →
        Nat.card K = Nat.card L → K = L := by
      intro K L hK hL hKL
      apply Subgroup.comap_injective hf
      apply hdist
      · exact Subgroup.map_le_iff_le_comap.1 hK
      · exact Subgroup.map_le_iff_le_comap.1 hL
      · rw [card_comap_mk M K, card_comap_mk M L, hKL]
    obtain ⟨q, hq⟩ := ih (Nat.card (G ⧸ M)) hcardQ (G ⧸ M) rfl (H.map f) hdistQ
    obtain ⟨g, rfl⟩ := hf q
    -- every `⟨H, g m⟩` with `m ∈ M` supplements `M`
    have hsup : ∀ m ∈ M, H ⊔ Subgroup.zpowers (g * m) ⊔ M = ⊤ := by
      intro m hm
      have hker : f.ker ≤ H ⊔ Subgroup.zpowers (g * m) ⊔ M := by
        rw [hfdef, QuotientGroup.ker_mk']
        exact le_sup_right
      rw [← Subgroup.comap_map_eq_self hker, Subgroup.map_sup, Subgroup.map_sup,
        MonoidHom.map_zpowers]
      have hfm : f (g * m) = f g := by
        rw [map_mul]
        have : f m = 1 := (QuotientGroup.eq_one_iff m).2 hm
        rw [this, mul_one]
      have hM0 : M.map f = ⊥ := by
        rw [Subgroup.map_eq_bot_iff, hfdef, QuotientGroup.ker_mk']
      rw [hfm, hM0, sup_bot_eq, hq, Subgroup.comap_top]
    by_contra hno
    push Not at hno
    -- each `⟨H, g m⟩` meets `M` trivially
    have hinf : ∀ m ∈ M, (H ⊔ Subgroup.zpowers (g * m)) ⊓ M = ⊥ := by
      intro m hm
      set X := H ⊔ Subgroup.zpowers (g * m) with hX
      have hnorm : (X ⊓ M).Normal := by
        have hle : X ⊔ M ≤ Subgroup.normalizer ((X ⊓ M : Subgroup G) : Set G) := by
          apply sup_le
          · intro x hx
            rw [Subgroup.mem_normalizer_iff]
            intro y
            constructor
            · intro hy
              exact ⟨X.mul_mem (X.mul_mem hx hy.1) (X.inv_mem hx), hMn.conj_mem y hy.2 x⟩
            · intro hy
              have e : y = x⁻¹ * (x * y * x⁻¹) * x⁻¹⁻¹ := by group
              rw [e]
              exact ⟨X.mul_mem (X.mul_mem (X.inv_mem hx) hy.1) (X.inv_mem (X.inv_mem hx)),
                hMn.conj_mem _ hy.2 x⁻¹⟩
          · intro m' hm'
            rw [Subgroup.mem_normalizer_iff]
            intro y
            constructor
            · intro hy
              have hc := hMab m' hm' y hy.2
              have e : m' * y * m'⁻¹ = y := by rw [hc]; group
              rw [e]
              exact hy
            · intro hy
              have hyM : y ∈ M := by
                have e : y = m'⁻¹ * (m' * y * m'⁻¹) * m'⁻¹⁻¹ := by group
                rw [e]
                exact hMn.conj_mem _ hy.2 m'⁻¹
              have hc := hMab m' hm' y hyM
              have e : m' * y * m'⁻¹ = y := by rw [hc]; group
              rw [← e]
              exact hy
        rw [hsup m hm, top_le_iff] at hle
        exact Subgroup.normalizer_eq_top_iff.mp hle
      by_contra hne
      have heq := hMmin (X ⊓ M) hnorm hne inf_le_right
      have hMX : M ≤ X := inf_eq_right.mp heq
      have hs := hsup m hm
      rw [← hX, sup_eq_left.mpr hMX] at hs
      exact hno (g * m) hs
    -- all of them are complements of `M`, hence of the same order, hence equal
    have hall : ∀ m ∈ M, H ⊔ Subgroup.zpowers (g * m) = H ⊔ Subgroup.zpowers (g * 1) := by
      intro m hm
      apply hdist _ _ le_sup_left le_sup_left
      rw [card_of_compl M _ (hinf m hm) (hsup m hm),
        card_of_compl M _ (hinf 1 (M.one_mem)) (hsup 1 (M.one_mem))]
    have hMle : M ≤ H ⊔ Subgroup.zpowers (g * 1) := by
      intro m hm
      have hg : g ∈ H ⊔ Subgroup.zpowers (g * 1) := by
        apply le_sup_right (a := H)
        rw [mul_one]
        exact Subgroup.mem_zpowers g
      have hgm : g * m ∈ H ⊔ Subgroup.zpowers (g * 1) := by
        rw [← hall m hm]
        exact le_sup_right (a := H) (Subgroup.mem_zpowers (g * m))
      have e : m = g⁻¹ * (g * m) := by group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hgm
    have h0 := hinf 1 M.one_mem
    rw [inf_eq_right.mpr hMle] at h0
    exact hMne h0
  · -- no nontrivial abelian normal subgroup
    push Not at hA
    have hab : ∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥ := by
      intro N hN hc
      by_contra hne
      obtain ⟨x, hx, y, hy, hxy⟩ := hA N hN hne
      exact hxy (hc x hx y hy)
    by_cases hs : IsSimpleGroup G
    · exact h1 G H hab hdist
    · exact h2 G H hs hab hdist

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro h1 h2 G _ _ H _ hdist
  exact full h1 h2 _ G rfl H hdist

end OMA.R_mo_206188_R1_H2_R1
