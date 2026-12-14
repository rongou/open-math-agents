import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1

-- Reduction Erdos813.erdos_813.variants.erdos_hajnal.R1.H1.R1 of step Erdos813.erdos_813.variants.erdos_hajnal.R1.H1
-- Credit: @mfmiami
-- uses note #768573
-- uses note #774760

/-!
# Moser-Spindle Ramsey Reduction for the Erdős-Hajnal Upper Bound (`Erdos813`)

Passing to the complement graph `H = Gᶜ`, a graph `G` satisfies `EverySevenHasTriangle G`
whenever `H` is `{K_4, Moser spindle}`-free, because every `K_4`-free graph on `7` vertices
with triangle-free complement contains the 11-edge Moser spindle (`H1`).

Combining `H1` with `{K_4, Moser spindle}`-free graphs on square vertex counts `m^2` having
independence number `O(m)` (`H2`), we restrict along `Fin n ↪ Fin ((Nat.sqrt n + 1) ^ 2)` to
deduce `Erdos813.h n = O(n ^ (1 / 2))` for all `n`.
-/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1

open Filter Asymptotics

private lemma compl_comap_eq {α β : Type*} (H : SimpleGraph β) (ι : α ↪ β) :
    (H.comap ι)ᶜ = Hᶜ.comap ι := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, ne_eq, ι.injective.eq_iff]

private lemma cliqueFree_comap {α β : Type*} (H : SimpleGraph β) (ι : α ↪ β) (k : ℕ)
    (hH : H.CliqueFree k) : (H.comap ι).CliqueFree k := by
  intro s hs
  apply hH (s.map ι)
  refine ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact hs.isClique ha hb (fun h => hxy (congrArg ι h))

private lemma cliqueNum_le_of_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hle : k + 1 ≤ s.card := by
    rw [hs.card_eq]
    omega
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hle
  exact hG t ⟨hs.isClique.subset hts, htcard⟩

private lemma h_le_of_graph {n k : ℕ} (G : SimpleGraph (Fin n))
    (h7 : Erdos813.EverySevenHasTriangle G) (hcf : G.CliqueFree (k + 1)) :
    Erdos813.h n ≤ k := by
  have hmem : G.cliqueNum ∈
      {m : ℕ | ∃ G' : SimpleGraph (Fin n), Erdos813.EverySevenHasTriangle G' ∧ G'.cliqueNum = m} :=
    ⟨G, h7, rfl⟩
  exact (Nat.sInf_le hmem).trans (cliqueNum_le_of_cliqueFree G k hcf)

/-- Every `K_4`-free graph on `7` vertices whose complement is triangle-free contains a copy of
the 11-edge Moser spindle. -/
def H1 : Prop :=
  ∀ H : SimpleGraph (Fin 7), H.CliqueFree 4 → Hᶜ.CliqueFree 3 →
    ∃ p : Equiv.Perm (Fin 7),
      H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
      H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
      H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
      H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6)

/-- Existence of `{K_4, Moser spindle}`-free graphs on `m^2` vertices with independence number at
most `C * m` (i.e. complement `(C * m + 1)`-clique-free) for all sufficiently large `m`. -/
def H2 : Prop :=
  ∃ C M₀ : ℕ, 1 ≤ C ∧ ∀ m : ℕ, M₀ ≤ m →
    ∃ H : SimpleGraph (Fin (m ^ 2)),
      H.CliqueFree 4 ∧
      (∀ f : Fin 7 ↪ Fin (m ^ 2),
        ¬ (H.Adj (f 0) (f 1) ∧ H.Adj (f 0) (f 2) ∧ H.Adj (f 1) (f 2) ∧
           H.Adj (f 1) (f 3) ∧ H.Adj (f 2) (f 3) ∧
           H.Adj (f 0) (f 4) ∧ H.Adj (f 0) (f 5) ∧ H.Adj (f 4) (f 5) ∧
           H.Adj (f 4) (f 6) ∧ H.Adj (f 5) (f 6) ∧ H.Adj (f 3) (f 6))) ∧
      Hᶜ.CliqueFree (C * m + 1)

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1.H1 := by
  intro h1 h2
  obtain ⟨C, M₀, hC, hM₀⟩ := h2
  unfold OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1.H1
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * C : ℝ), Filter.eventually_atTop.mpr ⟨max 1 (M₀ ^ 2), fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := (le_max_left 1 (M₀ ^ 2)).trans hn
  have hnM : M₀ ^ 2 ≤ n := (le_max_right 1 (M₀ ^ 2)).trans hn
  let m : ℕ := Nat.sqrt n + 1
  have hmM : M₀ ≤ m := by
    have hsq : M₀ ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hnM)
    omega
  have hn_lt : n < m ^ 2 := by
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    simpa [m, sq] using hlt
  obtain ⟨H, hcf4, hspindle, hccf⟩ := hM₀ m hmM
  let ι : Fin n ↪ Fin (m ^ 2) := Fin.castLEEmb (le_of_lt hn_lt)
  let H' : SimpleGraph (Fin n) := H.comap ι
  have hcf4' : H'.CliqueFree 4 := cliqueFree_comap H ι 4 hcf4
  have hccf' : H'ᶜ.CliqueFree (C * m + 1) := by
    rw [compl_comap_eq]
    exact cliqueFree_comap Hᶜ ι (C * m + 1) hccf
  have h7 : Erdos813.EverySevenHasTriangle H'ᶜ := by
    intro S hS
    let e : Fin 7 ↪o Fin n := S.orderEmbOfFin hS
    let H7 : SimpleGraph (Fin 7) := H'.comap e.toEmbedding
    have h7cf4 : H7.CliqueFree 4 := cliqueFree_comap H' e.toEmbedding 4 hcf4'
    have hnotcf3 : ¬ H7ᶜ.CliqueFree 3 := by
      intro h7ccf3
      obtain ⟨p, hp⟩ := h1 H7 h7cf4 h7ccf3
      exact hspindle ((p.toEmbedding.trans e.toEmbedding).trans ι) hp
    unfold SimpleGraph.CliqueFree at hnotcf3
    push Not at hnotcf3
    obtain ⟨t₀, ht₀⟩ := hnotcf3
    refine ⟨t₀.map e.toEmbedding, ?_, ?_, by rw [Finset.card_map]; exact ht₀.card_eq⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS a
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg e h)
      have hadj : H7ᶜ.Adj a b := ht₀.isClique ha hb hab
      rw [compl_comap_eq] at hadj
      exact hadj
  have hh_le : Erdos813.h n ≤ C * m := h_le_of_graph H'ᶜ h7 hccf'
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n)
  have hone_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hn1
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    change ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ)
    push_cast
    linarith
  have hpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nonneg]
  have hh_real : (Erdos813.h n : ℝ) ≤ (C : ℝ) * (m : ℝ) := by exact_mod_cast hh_le
  have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  calc
    (Erdos813.h n : ℝ) ≤ (C : ℝ) * (m : ℝ) := hh_real
    _ ≤ (C : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hm_le hC_nonneg
    _ = 2 * (C : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by ring

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1
