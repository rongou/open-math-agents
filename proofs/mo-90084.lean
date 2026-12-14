import OMAStatements.S_mo_90084

namespace OMA.P_mo_90084

open Finset OMA.S_mo_90084

variable {A : Type} {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → Equiv.Perm (Fin n)

noncomputable def miss (r c : Fin n → Fin n ↪ A) (v : Fin n × Fin n) :
    Finset (Rows n) := by
  classical
  exact univ.filter fun σ => ∀ i, r i (σ i v.1) ≠ c v.1 v.2

noncomputable def good (r c : Fin n → Fin n ↪ A) : Finset (Rows n) := by
  classical
  exact univ.inf fun v : Fin n × Fin n => (miss r c v)ᶜ

theorem mem_good {r c : Fin n → Fin n ↪ A} {σ : Rows n} :
    σ ∈ good r c ↔ ∀ j k, ∃ i, r i (σ i j) = c j k := by
  classical
  simp [good, miss, mem_inf, Prod.forall]

theorem count_avoiding (r c : Fin n → Fin n ↪ A) (B : Finset (Fin n × Fin n)) :
    (B.inf (miss r c)).card = ∏ i, (rowChoices r c B i).card := by
  classical
  have h : B.inf (miss r c) = Fintype.piFinset fun i => rowChoices r c B i := by
    ext σ
    simp only [mem_inf, miss, Fintype.mem_piFinset, rowChoices,
      mem_filter, mem_univ, true_and]
    exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
  simp [h]

theorem criterion_count (r c : Fin n → Fin n ↪ A) :
    (good r c).card = criterion r c := by
  classical
  unfold criterion good
  rw [inclusion_exclusion_card_inf_compl]
  simp only [count_avoiding, Nat.cast_prod]

theorem columns_of_coverage {r c : Fin n → Fin n ↪ A} {σ : Rows n}
    (h : ∀ j k, ∃ i, r i (σ i j) = c j k) :
    ∃ τ : Rows n, ∀ i j, r i (σ i j) = c j (τ j i) := by
  classical
  choose f hf using h
  let e (j : Fin n) : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (f j) ((Finite.injective_iff_bijective).mp
      (fun k l hkl => (c j).injective (by rw [← hf j k, ← hf j l, hkl])))
  refine ⟨fun j => (e j).symm, ?_⟩
  intro i j
  have hfi : f j ((e j).symm i) = i := (e j).apply_symm_apply i
  simpa only [hfi] using hf j ((e j).symm i)

end OMA.P_mo_90084

open OMA.S_mo_90084 OMA.P_mo_90084

theorem OMA.solution : type_of% @OMA.S_mo_90084.main := by
  intro A n r c
  rw [← criterion_count]
  norm_cast
  rw [Finset.card_pos]
  constructor
  · rintro ⟨σ, τ, h⟩
    refine ⟨σ, mem_good.mpr fun j k => ⟨(τ j).symm k, ?_⟩⟩
    simpa only [Equiv.apply_symm_apply] using h ((τ j).symm k) j
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, columns_of_coverage (mem_good.mp hσ)⟩

