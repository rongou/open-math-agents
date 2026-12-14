import OMAStatements.S_arxiv_1806_00457
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv180600457

open OMA.S_arxiv_1806_00457

private lemma val_le_orderEmb {n : ℕ} (f : Fin n ↪o Fin (n + 1)) :
    ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := val_le_orderEmb f k (Nat.lt_of_succ_lt hk)
    have hlt : (f ⟨k, Nat.lt_of_succ_lt hk⟩).val < (f ⟨k + 1, hk⟩).val :=
      f.strictMono (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ from by
        change k < k + 1; omega)
    omega

private lemma le_iff_le_orderEmb {n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (j : Fin n) :
    i ≤ (f j).val ↔ i ≤ j.val := by
  by_cases hj : j.val < i
  · rw [hf j hj]
  · have hle : j.val ≤ (f j).val := val_le_orderEmb f j.val j.isLt
    omega

private lemma rowWeight_rename {c n i : ℕ} (k : Fin c) (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    rowWeight i k (rename f u) = rowWeight i k u := by
  unfold rowWeight rename
  rw [Finsupp.support_embDomain, Finset.sup_map]
  refine Finset.sup_congr rfl fun e _ => ?_
  dsimp only [Function.comp_apply]
  rw [Finsupp.embDomain_apply_self]
  change (if e.1 = k ∧ i ≤ (f e.2).val then u e else 0) =
    (if e.1 = k ∧ i ≤ e.2.val then u e else 0)
  by_cases h1 : e.1 = k <;> by_cases h2 : i ≤ e.2.val <;>
    simp [h1, h2, le_iff_le_orderEmb f hf e.2]

private lemma weight_rename {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    weight i (rename f u) = weight i u := by
  unfold weight
  exact Finset.sup_congr rfl fun k _ => rowWeight_rename k f hf u

private lemma rowWeight_mono {c n i : ℕ} (k : Fin c) {u v : Exponents c n} (huv : u ≤ v) :
    rowWeight i k u ≤ rowWeight i k v := by
  unfold rowWeight
  refine Finset.sup_le fun e he => ?_
  have hev : e ∈ v.support := by
    rw [Finsupp.mem_support_iff] at he ⊢
    have hle : u e ≤ v e := huv e
    omega
  calc (if e.1 = k ∧ i ≤ e.2.val then u e else 0)
      ≤ (if e.1 = k ∧ i ≤ e.2.val then v e else 0) := by
        split_ifs
        · exact huv e
        · exact le_rfl
    _ ≤ v.support.sup fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0 :=
        Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0) hev

private lemma weight_mono {c n i : ℕ} {u v : Exponents c n} (huv : u ≤ v) :
    weight i u ≤ weight i v :=
  Finset.sup_le fun k _ =>
    (rowWeight_mono k huv).trans (Finset.le_sup (f := fun k => rowWeight i k v) (Finset.mem_univ k))

private def castSuccOrderEmb (n : ℕ) : Fin n ↪o Fin (n + 1) :=
  ⟨⟨Fin.castSucc, Fin.castSucc_injective n⟩, Fin.castSucc_le_castSucc_iff⟩

private theorem main_proof : type_of% @OMA.S_arxiv_1806_00457.main := by
  intro c n i G H _ hGanti hHanti hgen
  have hH_eq : ∀ w ∈ H, ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ w = rename f u := by
    intro w hw
    rcases (hgen w).mp ⟨w, hw, le_rfl⟩ with ⟨u, hu, f, hf, hle⟩
    rcases (hgen (rename f u)).mpr ⟨u, hu, f, hf, le_rfl⟩ with ⟨w', hw', hw'_le⟩
    have hww' : w' = w := hHanti w' hw' w hw (hw'_le.trans hle)
    exact ⟨u, hu, f, hf, le_antisymm (hww' ▸ hw'_le) hle⟩
  refine ⟨?_, ?_⟩
  · intro k
    refine Finset.sup_le fun w hw => ?_
    rcases hH_eq w hw with ⟨u, hu, f, hf, rfl⟩
    rw [rowWeight_rename k f hf u]
    exact Finset.le_sup (f := rowWeight i k) hu
  · have hPG_to_PH : ∀ u ∈ G, (u ≠ 0 ∧ ∀ e ∈ u.support, i ≤ e.2.val) →
        ∃ w ∈ H, (w ≠ 0 ∧ ∀ e ∈ w.support, i ≤ e.2.val) ∧ weight i w ≤ weight i u := by
      intro u huG ⟨hu0, husupp⟩
      let f₀ : Fin n ↪o Fin (n + 1) := castSuccOrderEmb n
      have hf₀ : ∀ j : Fin n, j.val < i → (f₀ j).val = j.val := fun _ _ => rfl
      rcases (hgen (rename f₀ u)).mpr ⟨u, huG, f₀, hf₀, le_rfl⟩ with ⟨w, hwH, hwle⟩
      refine ⟨w, hwH, ⟨?_, ?_⟩, (weight_mono hwle).trans_eq (weight_rename f₀ hf₀ u)⟩
      · intro hw0
        rcases hH_eq w hwH with ⟨u₁, hu₁G, _, _, hwu₁⟩
        have hu₁0 : u₁ = 0 := Finsupp.embDomain_eq_zero.mp (hwu₁.symm.trans hw0)
        have h0le : u₁ ≤ u := fun e => by rw [hu₁0]; exact Nat.zero_le (u e)
        exact hu0 ((hGanti u₁ hu₁G u huG h0le).symm.trans hu₁0)
      · intro e he
        have her : e ∈ (rename f₀ u).support := by
          rw [Finsupp.mem_support_iff] at he ⊢
          have hle : w e ≤ rename f₀ u e := hwle e
          omega
        rw [rename, Finsupp.support_embDomain, Finset.mem_map] at her
        rcases her with ⟨e', he', rfl⟩
        exact husupp e' he'
    unfold omegaWeight
    dsimp only
    split_ifs with hPH hPG hPG
    · rcases Finset.exists_mem_eq_inf' hPG (weight i) with ⟨u, huPG, hu_eq⟩
      rw [hu_eq]
      rcases Finset.mem_filter.mp huPG with ⟨huG, huprop⟩
      rcases hPG_to_PH u huG huprop with ⟨w, hwH, hwprop, hwu⟩
      exact (Finset.inf'_le (weight i) (Finset.mem_filter.mpr ⟨hwH, hwprop⟩)).trans hwu
    · exfalso
      apply hPG
      rcases hPH with ⟨w, hwPH⟩
      rcases Finset.mem_filter.mp hwPH with ⟨hwH, hw0, hwsupp⟩
      rcases hH_eq w hwH with ⟨u, huG, f, hf, rfl⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨huG, fun hu0 => hw0 (Finsupp.embDomain_eq_zero.mpr hu0), ?_⟩⟩
      intro e he
      have he' : ((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) e ∈
          (rename f u).support := by
        rw [rename, Finsupp.support_embDomain]
        exact (Finset.mem_map' _).mpr he
      exact (le_iff_le_orderEmb f hf e.2).mp (hwsupp _ he')
    · exfalso
      apply hPH
      rcases hPG with ⟨u, huPG⟩
      rcases Finset.mem_filter.mp huPG with ⟨huG, huprop⟩
      rcases hPG_to_PH u huG huprop with ⟨w, hwH, hwprop, _⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hwH, hwprop⟩⟩
    · refine Finset.sup_le fun w hw => ?_
      rcases hH_eq w hw with ⟨u, hu, f, hf, rfl⟩
      rw [weight_rename f hf u]
      exact Finset.le_sup (f := weight i) hu

end OMA.Sub6B56_Arxiv180600457

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main :=
  OMA.Sub6B56_Arxiv180600457.main_proof
