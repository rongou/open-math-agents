import OMAReductions.R_arxiv_2608_27058_R1

open OMA.S_arxiv_2608_27058
open scoped BigOperators

namespace Arxiv260827058H2

/-! ## Part 1: Combinatorial recurrence for `zigzag` -/

private def IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ Even i.val)

private def IsDownUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ ¬ Even i.val)

private def IsAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsUpDown σ ∨ IsDownUp σ

private instance {n : ℕ} : DecidablePred (@IsUpDown n) := fun σ => by
  unfold IsUpDown; infer_instance

private instance {n : ℕ} : DecidablePred (@IsDownUp n) := fun σ => by
  unfold IsDownUp; infer_instance

private instance {n : ℕ} : DecidablePred (@IsAlt n) := fun σ => by
  unfold IsAlt; infer_instance

private theorem zigzag_zero : zigzag 0 = 1 := by decide
private theorem zigzag_one : zigzag 1 = 1 := by decide

private theorem zigzag_eq_card_upDown (n : ℕ) :
    zigzag n = (Finset.univ.filter (@IsUpDown n)).card := rfl

private theorem card_downUp_eq_zigzag (n : ℕ) :
    (Finset.univ.filter (@IsDownUp n)).card = zigzag n := by
  rw [zigzag_eq_card_upDown]
  refine Finset.card_bij (fun σ _ => σ.trans Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i j hij
    have hne : σ i ≠ σ j := fun h => by
      have := σ.injective h
      omega
    have hlt : Fin.rev (σ i) < Fin.rev (σ j) ↔ σ j < σ i := Fin.rev_lt_rev
    have hnot : σ j < σ i ↔ ¬ (σ i < σ j) := by
      constructor
      · exact fun h => not_lt.mpr (le_of_lt h)
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    change Fin.rev (σ i) < Fin.rev (σ j) ↔ Even i.val
    rw [hlt, hnot, hσ i j hij, not_not]
  · intro σ₁ _ σ₂ _ h
    apply Equiv.ext
    intro i
    have hi := Equiv.congr_fun h i
    exact Fin.rev_injective hi
  · intro τ hτ
    refine ⟨τ.trans Fin.revPerm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro i j hij
      have hne : τ i ≠ τ j := fun h => by
        have := τ.injective h
        omega
      have hlt : Fin.rev (τ i) < Fin.rev (τ j) ↔ τ j < τ i := Fin.rev_lt_rev
      have hnot : τ j < τ i ↔ ¬ (τ i < τ j) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
      change Fin.rev (τ i) < Fin.rev (τ j) ↔ ¬ Even i.val
      rw [hlt, hnot, hτ i j hij]
    · ext i
      simp [Equiv.trans_apply, Fin.revPerm_apply]

private theorem card_alt_eq_two_mul_zigzag {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (@IsAlt (n + 1))).card = 2 * zigzag (n + 1) := by
  have hdisj : Disjoint (Finset.univ.filter (@IsUpDown (n + 1)))
      (Finset.univ.filter (@IsDownUp (n + 1))) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hlt1 := (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
    have hlt2 := (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mp hlt1
    exact hlt2 ⟨0, rfl⟩
  have hunion : Finset.univ.filter (@IsAlt (n + 1)) =
      Finset.univ.filter (@IsUpDown (n + 1)) ∪ Finset.univ.filter (@IsDownUp (n + 1)) := by
    ext σ
    simp [IsAlt]
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← zigzag_eq_card_upDown,
      card_downUp_eq_zigzag, two_mul]

private theorem isAlt_at_last_iff_ge {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) (hk : σ k = Fin.last n) :
    IsAlt σ ↔
      (∀ i j : Fin (n + 1), j.val = i.val + 1 →
        (σ i < σ j ↔ (Even i.val ↔ ¬ Even k.val))) := by
  constructor
  · intro h i j hij
    rcases h with hu | hd
    · have hkodd : ¬ Even k.val := by
        intro hke
        by_cases hkn : k.val < n
        · have hlt := (hu k ⟨k.val + 1, by omega⟩ rfl).mpr hke
          rw [hk] at hlt
          exact not_lt.mpr (Fin.le_last _) hlt
        · have hkeq : k.val = n := by omega
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
              have := σ.injective (heq.trans hk.symm)
              have : k.val - 1 = k.val := congrArg Fin.val this
              omega)
          have hev := (hu ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
          rcases hke with ⟨m, hm⟩
          rcases hev with ⟨m', hm'⟩
          dsimp only at hm'
          omega
      simpa [hkodd] using hu i j hij
    · have hkeven : Even k.val := by
        by_contra hko
        by_cases hkn : k.val < n
        · have hlt := (hd k ⟨k.val + 1, by omega⟩ rfl).mpr hko
          rw [hk] at hlt
          exact not_lt.mpr (Fin.le_last _) hlt
        · have h1 : 1 ≤ k.val := by omega
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
              have := σ.injective (heq.trans hk.symm)
              have : k.val - 1 = k.val := congrArg Fin.val this
              omega)
          have hnot := (hd ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
          rcases Nat.even_or_odd k.val with he | ⟨m, hm⟩
          · exact hko he
          · exact hnot ⟨m, by dsimp only; omega⟩
      simpa [hkeven] using hd i j hij
  · intro h
    by_cases hke : Even k.val
    · right
      intro i j hij
      simpa [hke] using h i j hij
    · left
      intro i j hij
      simpa [hke] using h i j hij

private theorem card_alt_with_last {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
      IsAlt σ ∧ σ k = Fin.last n).card =
    n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
  let A := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n
  let P := (Finset.univ : Finset (Fin n)).powersetCard k.val
  let U1 := Finset.univ.filter (@IsUpDown k.val)
  let U2 := Finset.univ.filter (@IsUpDown (n - k.val))
  have hcardB : (P ×ˢ (U1 ×ˢ U2)).card = n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, ← zigzag_eq_card_upDown, ← zigzag_eq_card_upDown,
        mul_assoc]
  rw [← hcardB]
  -- Build explicit bijection from P ×ˢ (U1 ×ˢ U2) to A
  have hsub_compl : ∀ S : Finset (Fin n), S.card = k.val → Sᶜ.card = n - k.val := by
    intro S hS
    have := Finset.card_compl S
    simp [Fintype.card_fin, hS] at this
    exact this
  let buildFn : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
      (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
      Fin (n + 1) → Fin (n + 1) := fun S hS τ₁ τ₂ i =>
    if h1 : i.val < k.val then
      ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc
    else if h2 : i.val = k.val then
      Fin.last n
    else
      ((Sᶜ.orderIsoOfFin (hsub_compl S hS)) (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val.castSucc
  have hbuild_inj : ∀ S hS τ₁ τ₂, Function.Injective (buildFn S hS τ₁ τ₂) := by
    intro S hS τ₁ τ₂ i j hij
    dsimp only [buildFn] at hij
    by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
    · simp only [hi1, hj1, ↓reduceDIte] at hij
      have hval := Fin.castSucc_injective _ hij
      have hsub := Subtype.ext hval
      have hτ := τ₁.injective ((S.orderIsoOfFin hS).injective hsub)
      have hfin := congrArg Fin.val hτ
      dsimp only at hfin
      ext; omega
    · by_cases hj2 : j.val = k.val
      · simp only [hi1, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij).elim
      · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hmem1 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).property
        have hmem2 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
          (τ₂ ⟨j.val - k.val - 1, by omega⟩)).property
        rw [← hval] at hmem2
        exact (Finset.mem_compl.mp hmem2 hmem1).elim
    · by_cases hi2 : i.val = k.val
      · simp only [hi1, hi2, hj1, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij.symm).elim
      · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hmem1 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
          (τ₂ ⟨i.val - k.val - 1, by omega⟩)).property
        have hmem2 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).property
        rw [hval] at hmem1
        exact (Finset.mem_compl.mp hmem1 hmem2).elim
    · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
      · ext; omega
      · simp only [hi1, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij.symm).elim
      · simp only [hi1, hi2, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
        exact (Fin.castSucc_ne_last _ hij).elim
      · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hsub := Subtype.ext hval
        have hτ := τ₂.injective ((Sᶜ.orderIsoOfFin (hsub_compl S hS)).injective hsub)
        have hfin := congrArg Fin.val hτ
        dsimp only at hfin
        ext; omega
  let buildPerm : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
      (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
      Equiv.Perm (Fin (n + 1)) := fun S hS τ₁ τ₂ =>
    Equiv.ofBijective (buildFn S hS τ₁ τ₂)
      (Finite.injective_iff_bijective.mp (hbuild_inj S hS τ₁ τ₂))
  symm
  refine Finset.card_bij
    (fun x hx => buildPerm x.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).1).2
      x.2.1 x.2.2) ?_ ?_ ?_
  · intro ⟨S, τ₁, τ₂⟩ hx
    simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and, P, U1, U2] at hx
    rcases hx with ⟨⟨_, hS⟩, hτ₁, hτ₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    have hklast : buildPerm S hS τ₁ τ₂ k = Fin.last n := by
      change buildFn S hS τ₁ τ₂ k = Fin.last n
      simp [buildFn]
    refine ⟨?_, hklast⟩
    rw [isAlt_at_last_iff_ge hn _ k hklast]
    intro i j hij
    change buildFn S hS τ₁ τ₂ i < buildFn S hS τ₁ τ₂ j ↔ (Even i.val ↔ ¬ Even k.val)
    by_cases hi1 : i.val + 1 < k.val
    · have hi0 : i.val < k.val := by omega
      have hj0 : j.val < k.val := by omega
      simp only [buildFn, hi0, hj0, ↓reduceDIte]
      rw [Fin.castSucc_lt_castSucc_iff]
      have hord : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val <
          ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).val ↔
          τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ :=
        (S.orderIsoOfFin hS).lt_iff_lt
      rw [hord]
      have hne : τ₁ ⟨k.val - 1 - i.val, by omega⟩ ≠ τ₁ ⟨k.val - 1 - j.val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (τ₁.injective h)
        dsimp only at h1; omega
      have hswap : τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ ↔
          ¬ (τ₁ ⟨k.val - 1 - j.val, by omega⟩ < τ₁ ⟨k.val - 1 - i.val, by omega⟩) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
      rw [hswap, hτ₁ ⟨k.val - 1 - j.val, by omega⟩ ⟨k.val - 1 - i.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    · by_cases hi2 : i.val + 1 = k.val
      · have hi0 : i.val < k.val := by omega
        have hj1 : ¬ j.val < k.val := by omega
        have hj2 : j.val = k.val := by omega
        simp only [buildFn, hi0, hj1, hj2, lt_irrefl, ↓reduceDIte]
        have hlt : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc <
            Fin.last n := Fin.castSucc_lt_last _
        simp only [hlt, true_iff, Nat.even_iff]
        omega
      · by_cases hi3 : i.val = k.val
        · have hi0 : ¬ i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hj2 : ¬ j.val = k.val := by omega
          simp only [buildFn, hi0, hi3, hj1, hj2, lt_irrefl, ↓reduceDIte]
          have hnot : ¬ (Fin.last n <
              ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val.castSucc) :=
            not_lt.mpr (Fin.le_last _)
          simp only [hnot, false_iff]
          tauto
        · have hi0 : ¬ i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hj2 : ¬ j.val = k.val := by omega
          simp only [buildFn, hi0, hi3, hj1, hj2, ↓reduceDIte]
          rw [Fin.castSucc_lt_castSucc_iff]
          have hord : ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
              (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val <
              ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val ↔
              τ₂ ⟨i.val - k.val - 1, by omega⟩ < τ₂ ⟨j.val - k.val - 1, by omega⟩ :=
            (Sᶜ.orderIsoOfFin (hsub_compl S hS)).lt_iff_lt
          rw [hord, hτ₂ ⟨i.val - k.val - 1, by omega⟩ ⟨j.val - k.val - 1, by omega⟩ (by dsimp only; omega)]
          simp only [Nat.even_iff]
          omega
  · intro ⟨S₁, τ₁, τ₂⟩ hx₁ ⟨S₂, ρ₁, ρ₂⟩ hx₂ hEq
    simp only [Finset.mem_product, Finset.mem_powersetCard, P] at hx₁ hx₂
    have hS₁ : S₁.card = k.val := hx₁.1.2
    have hS₂ : S₂.card = k.val := hx₂.1.2
    have hS : S₁ = S₂ := by
      ext x
      constructor
      · intro hxS₁
        let a : Fin k.val := (S₁.orderIsoOfFin hS₁).symm ⟨x, hxS₁⟩
        let i : Fin (n + 1) := ⟨k.val - 1 - (τ₁.symm a).val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi, ↓reduceDIte] at heval
        have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = τ₁.symm a := by
          ext; dsimp [i]; omega
        rw [hidx, Equiv.apply_symm_apply] at heval
        have hval := Fin.castSucc_injective _ heval
        have hmem := ((S₂.orderIsoOfFin hS₂) (ρ₁ (τ₁.symm a))).property
        have hax : ((S₁.orderIsoOfFin hS₁) a).val = x := by
          dsimp only [a]; rw [OrderIso.apply_symm_apply]
        rw [hax] at hval
        rw [hval]
        exact hmem
      · intro hxS₂
        let a : Fin k.val := (S₂.orderIsoOfFin hS₂).symm ⟨x, hxS₂⟩
        let i : Fin (n + 1) := ⟨k.val - 1 - (ρ₁.symm a).val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi, ↓reduceDIte] at heval
        have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = ρ₁.symm a := by
          ext; dsimp [i]; omega
        rw [hidx, Equiv.apply_symm_apply] at heval
        have hval := Fin.castSucc_injective _ heval
        have hmem := ((S₁.orderIsoOfFin hS₁) (τ₁ (ρ₁.symm a))).property
        have hax : ((S₂.orderIsoOfFin hS₂) a).val = x := by
          dsimp only [a]; rw [OrderIso.apply_symm_apply]
        rw [hax] at hval
        rw [← hval]
        exact hmem
    subst hS
    have hτ₁ : τ₁ = ρ₁ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
      have hi : i.val < k.val := by dsimp [i]; omega
      have heval := Equiv.congr_fun hEq i
      change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
      simp only [buildFn, hi, ↓reduceDIte] at heval
      have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = j := by
        ext; dsimp [i]; omega
      rw [hidx] at heval
      have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
      exact congrArg Fin.val ((S₁.orderIsoOfFin hS₁).injective hsub)
    have hτ₂ : τ₂ = ρ₂ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
      have hi1 : ¬ i.val < k.val := by dsimp [i]; omega
      have hi2 : ¬ i.val = k.val := by dsimp [i]; omega
      have heval := Equiv.congr_fun hEq i
      change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
      simp only [buildFn, hi1, hi2, ↓reduceDIte] at heval
      have hidx : (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val)) = j := by
        ext; dsimp [i]; omega
      rw [hidx] at heval
      have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
      exact congrArg Fin.val ((S₁ᶜ.orderIsoOfFin (hsub_compl S₁ hS₁)).injective hsub)
    subst hτ₁; subst hτ₂; rfl
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hσ
    rcases hσ with ⟨halt, hklast⟩
    let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (σ.symm x.castSucc).val < k.val
    have hS_card : S.card = k.val := by
      have hbij : S.card = (Finset.univ : Finset (Fin k.val)).card := by
        refine Finset.card_bij (fun x hx => ⟨(σ.symm x.castSucc).val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x _ y _ hxy
          have hxy' := congrArg Fin.val hxy
          dsimp only at hxy'
          exact Fin.castSucc_injective _ (σ.symm.injective (Fin.ext hxy'))
        · intro j _
          have hne : σ ⟨j.val, by omega⟩ ≠ Fin.last n := fun h => by
            have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm))
            dsimp only at h1; omega
          let x : Fin n := (σ ⟨j.val, by omega⟩).castPred hne
          refine ⟨x, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
            rw [hx, Equiv.symm_apply_apply]
            exact j.isLt
          · apply Fin.ext
            change (σ.symm x.castSucc).val = j.val
            have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
            rw [hx, Equiv.symm_apply_apply]
      simpa using hbij
    let f1 : Fin k.val → Fin k.val := fun j =>
      let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
      have hne : σ i ≠ Fin.last n := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
        dsimp [i] at this; omega
      have hmem : (σ i).castPred hne ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred,
          Equiv.symm_apply_apply]
        dsimp [i]; omega
      (S.orderIsoOfFin hS_card).symm ⟨(σ i).castPred hne, hmem⟩
    have hf1_inj : Function.Injective f1 := by
      intro j₁ j₂ h
      dsimp only [f1] at h
      have hsub := (S.orderIsoOfFin hS_card).symm.injective h
      have hval := congrArg (fun z : S => z.val.castSucc) hsub
      simp only [Fin.castSucc_castPred] at hval
      have hi := congrArg Fin.val (σ.injective hval)
      dsimp only at hi
      ext; omega
    let τ₁ : Equiv.Perm (Fin k.val) :=
      Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
    let f2 : Fin (n - k.val) → Fin (n - k.val) := fun j =>
      let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
      have hne : σ i ≠ Fin.last n := fun h => by
        have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
        dsimp [i] at this; omega
      have hmem : (σ i).castPred hne ∈ Sᶜ := by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSucc_castPred, Equiv.symm_apply_apply]
        dsimp [i]; omega
      (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm ⟨(σ i).castPred hne, hmem⟩
    have hf2_inj : Function.Injective f2 := by
      intro j₁ j₂ h
      dsimp only [f2] at h
      have hsub := (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm.injective h
      have hval := congrArg (fun z : ↥(Sᶜ) => z.val.castSucc) hsub
      simp only [Fin.castSucc_castPred] at hval
      have hi := congrArg Fin.val (σ.injective hval)
      dsimp only at hi
      ext; omega
    let τ₂ : Equiv.Perm (Fin (n - k.val)) :=
      Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
    have halt' := (isAlt_at_last_iff_ge hn σ k hklast).mp halt
    have hτ₁_ud : IsUpDown τ₁ := by
      intro j₁ j₂ hj
      change f1 j₁ < f1 j₂ ↔ Even j₁.val
      dsimp only [f1]
      rw [OrderIso.lt_iff_lt]
      have hne1 : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      have hne2 : σ ⟨k.val - 1 - j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      change (σ ⟨k.val - 1 - j₁.val, by omega⟩).castPred hne1 <
        (σ ⟨k.val - 1 - j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
      have hne : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ σ ⟨k.val - 1 - j₂.val, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val (σ.injective h); dsimp only at h1; omega
      have hswap : σ ⟨k.val - 1 - j₁.val, by omega⟩ < σ ⟨k.val - 1 - j₂.val, by omega⟩ ↔
          ¬ (σ ⟨k.val - 1 - j₂.val, by omega⟩ < σ ⟨k.val - 1 - j₁.val, by omega⟩) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
      rw [hswap, halt' ⟨k.val - 1 - j₂.val, by omega⟩ ⟨k.val - 1 - j₁.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    have hτ₂_ud : IsUpDown τ₂ := by
      intro j₁ j₂ hj
      change f2 j₁ < f2 j₂ ↔ Even j₁.val
      dsimp only [f2]
      rw [OrderIso.lt_iff_lt]
      have hne1 : σ ⟨k.val + 1 + j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      have hne2 : σ ⟨k.val + 1 + j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
        have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
      change (σ ⟨k.val + 1 + j₁.val, by omega⟩).castPred hne1 <
        (σ ⟨k.val + 1 + j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
      rw [halt' ⟨k.val + 1 + j₁.val, by omega⟩ ⟨k.val + 1 + j₂.val, by omega⟩ (by dsimp only; omega)]
      simp only [Nat.even_iff]
      omega
    refine ⟨(S, τ₁, τ₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and, P, U1, U2]
      exact ⟨⟨Finset.subset_univ _, hS_card⟩, hτ₁_ud, hτ₂_ud⟩
    · ext i
      change (buildFn S hS_card τ₁ τ₂ i).val = (σ i).val
      dsimp only [buildFn]
      by_cases hi1 : i.val < k.val
      · simp only [hi1, ↓reduceDIte]
        change ((S.orderIsoOfFin hS_card) (f1 ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc.val =
          (σ i).val
        dsimp only [f1]
        rw [OrderIso.apply_symm_apply]
        have hne : σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        change ((σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩).castPred hne).castSucc.val = (σ i).val
        rw [Fin.castSucc_castPred]
        have hidx : (⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ : Fin (n + 1)) = i := by
          ext; dsimp only; omega
        rw [hidx]
      · by_cases hi2 : i.val = k.val
        · simp only [hi2, lt_irrefl, ↓reduceDIte]
          have hik : i = k := Fin.ext hi2
          rw [hik, hklast]
        · simp only [hi1, hi2, ↓reduceDIte]
          change ((Sᶜ.orderIsoOfFin (hsub_compl S hS_card))
            (f2 ⟨i.val - k.val - 1, by omega⟩)).val.castSucc.val = (σ i).val
          dsimp only [f2]
          rw [OrderIso.apply_symm_apply]
          have hne : σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ ≠ Fin.last n := fun h => by
            have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
          change ((σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩).castPred hne).castSucc.val = (σ i).val
          rw [Fin.castSucc_castPred]
          have hidx : (⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ : Fin (n + 1)) = i := by
            ext; dsimp only; omega
          rw [hidx]

private theorem zigzag_recurrence {n : ℕ} (hn : 1 ≤ n) :
    2 * zigzag (n + 1) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  rw [← card_alt_eq_two_mul_zigzag hn]
  have hpart : (Finset.univ.filter (@IsAlt (n + 1))).card =
      ∑ k : Fin (n + 1),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
          IsAlt σ ∧ σ k = Fin.last n).card := by
    have hmap : Finset.univ.filter (@IsAlt (n + 1)) =
        Finset.univ.biUnion (fun k : Fin (n + 1) =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
            IsAlt σ ∧ σ k = Fin.last n) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨σ.symm (Fin.last n), h, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨_, h, _⟩; exact h
    rw [hmap, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (σ.injective (h1.2.trans h2.2.symm))
  rw [hpart]
  simp_rw [card_alt_with_last hn]
  rw [Fin.sum_univ_eq_sum_range (fun k => n.choose k * zigzag k * zigzag (n - k))]

/-! ## Part 2: Gaussian integers mod q (`GM q`) -/

private structure GM (q : ℕ) where
  re : ZMod q
  im : ZMod q
deriving DecidableEq

namespace GM

private def zero {q : ℕ} : GM q := ⟨0, 0⟩
private def one {q : ℕ} : GM q := ⟨1, 0⟩
private def iG {q : ℕ} : GM q := ⟨0, 1⟩
private def add {q : ℕ} (a b : GM q) : GM q := ⟨a.re + b.re, a.im + b.im⟩
private def neg {q : ℕ} (a : GM q) : GM q := ⟨-a.re, -a.im⟩
private def mul {q : ℕ} (a b : GM q) : GM q :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

private theorem ext {q : ℕ} {a b : GM q} (hre : a.re = b.re) (him : a.im = b.im) :
    a = b := by
  cases a; cases b; congr

private instance {q : ℕ} : CommRing (GM q) where
  add := add
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply ext
    · change (a1 + b1) + c1 = a1 + (b1 + c1); ring
    · change (a2 + b2) + c2 = a2 + (b2 + c2); ring
  zero := zero
  zero_add := fun ⟨a1, a2⟩ => by
    apply ext
    · change 0 + a1 = a1; ring
    · change 0 + a2 = a2; ring
  add_zero := fun ⟨a1, a2⟩ => by
    apply ext
    · change a1 + 0 = a1; ring
    · change a2 + 0 = a2; ring
  nsmul n a := ⟨(n : ZMod q) * a.re, (n : ZMod q) * a.im⟩
  nsmul_zero := fun ⟨a1, a2⟩ => by
    apply ext
    · change (0 : ℕ) * a1 = 0; simp
    · change (0 : ℕ) * a2 = 0; simp
  nsmul_succ n := fun ⟨a1, a2⟩ => by
    apply ext
    · change ((n + 1 : ℕ) : ZMod q) * a1 = (n : ZMod q) * a1 + a1; push_cast; ring
    · change ((n + 1 : ℕ) : ZMod q) * a2 = (n : ZMod q) * a2 + a2; push_cast; ring
  neg := neg
  zsmul n a := ⟨(n : ZMod q) * a.re, (n : ZMod q) * a.im⟩
  zsmul_zero' := fun ⟨a1, a2⟩ => by
    apply ext
    · change ((0 : ℤ) : ZMod q) * a1 = 0; simp
    · change ((0 : ℤ) : ZMod q) * a2 = 0; simp
  zsmul_succ' n := fun ⟨a1, a2⟩ => by
    apply ext
    · change (((n.succ : ℕ) : ℤ) : ZMod q) * a1 = ((n : ℤ) : ZMod q) * a1 + a1; push_cast; ring
    · change (((n.succ : ℕ) : ℤ) : ZMod q) * a2 = ((n : ℤ) : ZMod q) * a2 + a2; push_cast; ring
  zsmul_neg' n := fun ⟨a1, a2⟩ => by
    apply ext
    · change ((Int.negSucc n : ℤ) : ZMod q) * a1 = -((((n.succ : ℕ) : ℤ) : ZMod q) * a1); push_cast; ring
    · change ((Int.negSucc n : ℤ) : ZMod q) * a2 = -((((n.succ : ℕ) : ℤ) : ZMod q) * a2); push_cast; ring
  neg_add_cancel := fun ⟨a1, a2⟩ => by
    apply ext
    · change -a1 + a1 = 0; ring
    · change -a2 + a2 = 0; ring
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    apply ext
    · change a1 + b1 = b1 + a1; ring
    · change a2 + b2 = b2 + a2; ring
  mul := mul
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply ext
    · change a1 * (b1 + c1) - a2 * (b2 + c2) = (a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2); ring
    · change a1 * (b2 + c2) + a2 * (b1 + c1) = (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1); ring
  right_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply ext
    · change (a1 + b1) * c1 - (a2 + b2) * c2 = (a1 * c1 - a2 * c2) + (b1 * c1 - b2 * c2); ring
    · change (a1 + b1) * c2 + (a2 + b2) * c1 = (a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1); ring
  zero_mul := fun ⟨a1, a2⟩ => by
    apply ext
    · change 0 * a1 - 0 * a2 = 0; ring
    · change 0 * a2 + 0 * a1 = 0; ring
  mul_zero := fun ⟨a1, a2⟩ => by
    apply ext
    · change a1 * 0 - a2 * 0 = 0; ring
    · change a1 * 0 + a2 * 0 = 0; ring
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply ext
    · change (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2 =
        a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1); ring
    · change (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1 =
        a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2); ring
  one := one
  one_mul := fun ⟨a1, a2⟩ => by
    apply ext
    · change 1 * a1 - 0 * a2 = a1; ring
    · change 1 * a2 + 0 * a1 = a2; ring
  mul_one := fun ⟨a1, a2⟩ => by
    apply ext
    · change a1 * 1 - a2 * 0 = a1; ring
    · change a1 * 0 + a2 * 1 = a2; ring
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    apply ext
    · change a1 * b1 - a2 * b2 = b1 * a1 - b2 * a2; ring
    · change a1 * b2 + a2 * b1 = b1 * a2 + b2 * a1; ring

private instance {q : ℕ} [NeZero q] : Fintype (GM q) :=
  Fintype.ofEquiv (ZMod q × ZMod q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def ofZMod {q : ℕ} : ZMod q →+* GM q where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply ext
    · change x * y = x * y - 0 * 0; ring
    · change 0 = x * 0 + 0 * y; ring
  map_zero' := rfl
  map_add' x y := by
    apply ext
    · change x + y = x + y; rfl
    · change 0 = (0 : ZMod q) + 0; ring

private theorem iG_sq {q : ℕ} : (iG : GM q) ^ 2 = -1 := by
  rw [sq]
  apply ext
  · change (0 : ZMod q) * 0 - 1 * 1 = -1; ring
  · change (0 : ZMod q) * 1 + 1 * 0 = -0; ring

private theorem iG_pow_four {q : ℕ} : (iG : GM q) ^ 4 = 1 := by
  have h : (iG : GM q) ^ 4 = ((iG : GM q) ^ 2) ^ 2 := by ring
  rw [h, iG_sq]
  ring

private theorem isUnit_iG {q : ℕ} : IsUnit (iG : GM q) :=
  ⟨⟨iG, -iG, by rw [mul_neg, ← sq, iG_sq, neg_neg], by rw [neg_mul, ← sq, iG_sq, neg_neg]⟩, rfl⟩

private theorem ofZMod_natCast {q : ℕ} (n : ℕ) : ofZMod (n : ZMod q) = (n : GM q) :=
  map_natCast ofZMod n

private theorem natCast_re {q : ℕ} (n : ℕ) : ((n : GM q)).re = (n : ZMod q) := by
  rw [← ofZMod_natCast]; rfl

end GM

/-! ## Part 3: Hurwitz series ring over `GM q` -/

private abbrev Hu (q : ℕ) := ℕ → GM q

namespace Hu

private def hmul {q : ℕ} (a b : Hu q) : Hu q :=
  fun n => ∑ k ∈ Finset.range (n + 1), (n.choose k : GM q) * a k * b (n - k)

private def hone {q : ℕ} : Hu q :=
  fun n => if n = 0 then 1 else 0

private def hD {q : ℕ} (a : Hu q) : Hu q :=
  fun n => a (n + 1)

private def expMode {q : ℕ} (α : GM q) : Hu q :=
  fun n => α ^ n

private def scale {q : ℕ} (c : GM q) (a : Hu q) : Hu q :=
  fun n => c ^ n * a n

private theorem hmul_comm {q : ℕ} (a b : Hu q) : hmul a b = hmul b a := by
  funext n
  dsimp only [hmul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
  simp only [Nat.add_sub_cancel]
  rw [hsub, Nat.choose_symm hkn]
  ring

private theorem hmul_assoc {q : ℕ} (a b c : Hu q) : hmul (hmul a b) c = hmul a (hmul b c) := by
  funext n
  dsimp only [hmul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨hj, hsub⟩
    subst hj
    have hk : k₁ = k₂ := by omega
    subst hk
    rfl
  · intro ⟨j, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨j + m, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hjk : j ≤ k := by omega
    have hkn : k ≤ n := by omega
    have hsub : n - j - (k - j) = n - k := by omega
    rw [hsub]
    have hch : n.choose k * k.choose j = n.choose j * (n - j).choose (k - j) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hkn
      have h2 := Nat.choose_mul_factorial_mul_factorial hjk
      have h3 := Nat.choose_mul_factorial_mul_factorial (le_trans hjk hkn)
      have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hkn j)
      have hpos : 0 < j.factorial * (k - j).factorial * (n - k).factorial :=
        mul_pos (mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))) (Nat.factorial_pos (n - k))
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hsub] at h4
      calc n.choose k * k.choose j * (j.factorial * (k - j).factorial * (n - k).factorial)
          = n.choose k * (k.choose j * j.factorial * (k - j).factorial) * (n - k).factorial := by ring
        _ = n.choose k * k.factorial * (n - k).factorial := by rw [h2]
        _ = n.factorial := h1
        _ = n.choose j * j.factorial * (n - j).factorial := h3.symm
        _ = n.choose j * j.factorial * ((n - j).choose (k - j) * (k - j).factorial * (n - k).factorial) := by rw [← h4]
        _ = n.choose j * (n - j).choose (k - j) * (j.factorial * (k - j).factorial * (n - k).factorial) := by ring
    have hchG : (n.choose k : GM q) * (k.choose j : GM q) =
        (n.choose j : GM q) * ((n - j).choose (k - j) : GM q) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → GM q) hch
    calc (n.choose k : GM q) * ((k.choose j : GM q) * a j * b (k - j)) * c (n - k)
        = ((n.choose k : GM q) * (k.choose j : GM q)) * a j * b (k - j) * c (n - k) := by ring
      _ = ((n.choose j : GM q) * ((n - j).choose (k - j) : GM q)) * a j * b (k - j) * c (n - k) := by rw [hchG]
      _ = (n.choose j : GM q) * a j * (((n - j).choose (k - j) : GM q) * b (k - j) * c (n - k)) := by ring

private theorem hmul_hone {q : ℕ} (a : Hu q) : hmul a hone = a := by
  funext n
  dsimp only [hmul, hone]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : n - k ≠ 0 := by omega
    simp [this]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private theorem hone_hmul {q : ℕ} (a : Hu q) : hmul hone a = a := by
  rw [hmul_comm, hmul_hone]

private theorem hmul_add {q : ℕ} (a b c : Hu q) :
    hmul a (b + c) = hmul a b + hmul a c := by
  funext n
  dsimp only [hmul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem add_hmul {q : ℕ} (a b c : Hu q) :
    hmul (a + b) c = hmul a c + hmul b c := by
  rw [hmul_comm, hmul_add, hmul_comm c a, hmul_comm c b]

private theorem hmul_sub {q : ℕ} (a b c : Hu q) :
    hmul a (b - c) = hmul a b - hmul a c := by
  funext n
  dsimp only [hmul, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem sub_hmul {q : ℕ} (a b c : Hu q) :
    hmul (a - b) c = hmul a c - hmul b c := by
  rw [hmul_comm, hmul_sub, hmul_comm c a, hmul_comm c b]

private theorem smul_hmul {q : ℕ} (c : GM q) (a b : Hu q) :
    hmul (fun n => c * a n) b = fun n => c * hmul a b n := by
  funext n
  dsimp only [hmul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem hmul_smul {q : ℕ} (c : GM q) (a b : Hu q) :
    hmul a (fun n => c * b n) = fun n => c * hmul a b n := by
  rw [hmul_comm, smul_hmul, hmul_comm]

private theorem hD_hmul {q : ℕ} (a b : Hu q) :
    hD (hmul a b) = hmul (hD a) b + hmul a (hD b) := by
  funext n
  dsimp only [hD, hmul, Pi.add_apply]
  rw [Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : GM q) * a (k + 1) * b (n + 1 - (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : GM q) * a (k + 1) * b (n - k) +
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : GM q) * a (k + 1) * b (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : ((n + 1).choose (k + 1) : GM q) =
        (n.choose k : GM q) + (n.choose (k + 1) : GM q) := by
      simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → GM q) (Nat.choose_succ_succ n k)
    rw [Nat.succ_sub_succ, hch]
    ring
  rw [hsplit]
  have hshift : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : GM q) * a (k + 1) * b (n - k) +
      ((n + 1).choose 0 : GM q) * a 0 * b (n + 1 - 0) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : GM q) * a k * b (n - k + 1) := by
    rw [Finset.sum_range_succ' (fun k => (n.choose k : GM q) * a k * b (n - k + 1))]
    rw [Finset.sum_range_succ (fun k => (n.choose (k + 1) : GM q) * a (k + 1) * b (n - k))]
    have hzero : (n.choose (n + 1) : GM q) = 0 := by
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hzero]
    simp only [zero_mul, add_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub]
  rw [add_assoc, hshift]

private theorem expMode_hmul {q : ℕ} (α β : GM q) :
    hmul (expMode α) (expMode β) = expMode (α + β) := by
  funext n
  dsimp only [hmul, expMode]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem expMode_zero {q : ℕ} : (expMode (0 : GM q)) = hone := by
  funext n
  cases n <;> simp [expMode, hone]

private theorem hD_expMode {q : ℕ} (α : GM q) :
    hD (expMode α) = fun n => α * expMode α n := by
  funext n
  simp [hD, expMode, pow_succ']

private theorem scale_hmul {q : ℕ} (c : GM q) (a b : Hu q) :
    scale c (hmul a b) = hmul (scale c a) (scale c b) := by
  funext n
  dsimp only [scale, hmul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : c ^ n = c ^ k * c ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow]
  ring

private theorem scale_hone {q : ℕ} (c : GM q) : scale c hone = hone := by
  funext n
  cases n <;> simp [scale, hone]

private theorem scale_expMode {q : ℕ} (c α : GM q) :
    scale c (expMode α) = expMode (c * α) := by
  funext n
  simp [scale, expMode, mul_pow]

private def hpow {q : ℕ} (a : Hu q) : ℕ → Hu q
  | 0 => hone
  | k + 1 => hmul (hpow a k) a

private theorem hpow_succ {q : ℕ} (a : Hu q) (k : ℕ) :
    hpow a (k + 1) = hmul (hpow a k) a := rfl

private theorem hmul_hpow_comm {q : ℕ} (a : Hu q) (k : ℕ) :
    hmul a (hpow a k) = hpow a (k + 1) := by
  rw [hpow_succ, hmul_comm]

private theorem hpow_expMode_sub_one_eq_zero {p r : ℕ} :
    hpow (expMode (GM.iG * (p : GM (p ^ r))) - hone) r = 0 := by
  have hdiv : ∀ k n, ∃ z : GM (p ^ r),
      hpow (expMode (GM.iG * (p : GM (p ^ r))) - hone) k n =
        (p : GM (p ^ r)) ^ k * z := by
    intro k
    induction k with
    | zero =>
      intro n
      exact ⟨hone n, by simp [hpow]⟩
    | succ k ih =>
      intro n
      change ∃ z, hmul (hpow (expMode (GM.iG * (p : GM (p ^ r))) - hone) k)
        (expMode (GM.iG * (p : GM (p ^ r))) - hone) n =
        (p : GM (p ^ r)) ^ (k + 1) * z
      dsimp only [hmul]
      choose g hg using ih
      have hv : ∀ m, ∃ w : GM (p ^ r),
          (expMode (GM.iG * (p : GM (p ^ r))) m - hone m) =
            (p : GM (p ^ r)) * w := by
        intro m
        cases m with
        | zero => exact ⟨0, by simp [expMode, hone]⟩
        | succ m =>
          refine ⟨GM.iG ^ (m + 1) * (p : GM (p ^ r)) ^ m, ?_⟩
          simp only [expMode, hone, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
            mul_pow, pow_succ']
          ring
      choose w hw using hv
      refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : GM (p ^ r)) * g j * w (n - j), ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub_val : ((expMode (GM.iG * (p : GM (p ^ r))) - hone) : Hu (p ^ r)) (n - j) =
          (p : GM (p ^ r)) * w (n - j) := hw (n - j)
      rw [hg j, hsub_val, pow_succ]
      ring
  funext n
  obtain ⟨z, hz⟩ := hdiv r n
  rw [hz]
  have hp0 : (p : GM (p ^ r)) ^ r = 0 := by
    rw [← Nat.cast_pow, ← GM.ofZMod_natCast]
    simp [ZMod.natCast_self]
  rw [hp0, zero_mul]
  rfl

private theorem hpow_sub_one_expand {q : ℕ} (α : GM q) (k : ℕ) :
    hpow (expMode α - hone) k =
      fun n => ∑ m ∈ Finset.range (k + 1),
        ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) * expMode ((m : GM q) * α) n := by
  induction k with
  | zero =>
    funext n
    simp [hpow, expMode_zero]
  | succ k ih =>
    rw [hpow_succ, ih, hmul_sub, hmul_hone]
    funext n
    have hmul_sum : ∀ (f : ℕ → Hu q) (s : Finset ℕ) (b : Hu q),
        hmul (fun n => ∑ m ∈ s, f m n) b n = ∑ m ∈ s, hmul (f m) b n := by
      intro f s b
      dsimp only [hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    dsimp only [Pi.sub_apply]
    rw [hmul_sum _ (Finset.range (k + 1)) (expMode α)]
    have hterm : ∀ m,
        hmul (fun n => ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) *
            expMode ((m : GM q) * α) n) (expMode α) n =
        ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) *
            expMode (((m + 1 : ℕ) : GM q) * α) n := by
      intro m
      rw [smul_hmul, expMode_hmul]
      have hadd : (m : GM q) * α + α = ((m + 1 : ℕ) : GM q) * α := by
        push_cast; ring
      rw [hadd]
    simp_rw [hterm]
    rw [Finset.sum_range_succ' (fun m =>
      ((-1 : GM q) ^ (k + 1 - m) * ((k + 1).choose m : GM q)) *
        expMode ((m : GM q) * α) n)]
    rw [Finset.sum_range_succ (fun m =>
      ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) *
        expMode (((m + 1 : ℕ) : GM q) * α) n)]
    rw [Finset.sum_range_succ' (fun m =>
      ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) *
        expMode ((m : GM q) * α) n)]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_self, Nat.cast_one,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_zero, zero_mul]
    rw [sub_eq_add_neg, add_assoc]
    have hneg_sum : -(∑ x ∈ Finset.range k,
        ((-1 : GM q) ^ (k - (x + 1)) * (k.choose (x + 1) : GM q)) *
          expMode (((x + 1 : ℕ) : GM q) * α) n +
        (-1 : GM q) ^ k * expMode 0 n) =
      ∑ x ∈ Finset.range k,
        -((-1 : GM q) ^ (k - (x + 1)) * (k.choose (x + 1) : GM q)) *
          expMode (((x + 1 : ℕ) : GM q) * α) n +
      (-1 : GM q) ^ (k + 1) * expMode 0 n := by
      rw [neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by ring
      · rw [pow_succ]; ring
    rw [hneg_sum]
    rw [Finset.sum_range_succ (fun m =>
      ((-1 : GM q) ^ (k + 1 - (m + 1)) * ((k + 1).choose (m + 1) : GM q)) *
        expMode (((m + 1 : ℕ) : GM q) * α) n)]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
    have hcomb : ∑ x ∈ Finset.range k,
        ((-1 : GM q) ^ (k - x) * (k.choose x : GM q)) *
          expMode (((x + 1 : ℕ) : GM q) * α) n +
      ∑ x ∈ Finset.range k,
        -((-1 : GM q) ^ (k - (x + 1)) * (k.choose (x + 1) : GM q)) *
          expMode (((x + 1 : ℕ) : GM q) * α) n =
      ∑ x ∈ Finset.range k,
        ((-1 : GM q) ^ (k + 1 - (x + 1)) * ((k + 1).choose (x + 1) : GM q)) *
          expMode (((x + 1 : ℕ) : GM q) * α) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have hsub1 : k + 1 - (x + 1) = k - x := by omega
      have hsub2 : k - x = (k - (x + 1)) + 1 := by omega
      have hch : ((k + 1).choose (x + 1) : GM q) =
          (k.choose x : GM q) + (k.choose (x + 1) : GM q) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → GM q) (Nat.choose_succ_succ k x)
      rw [hsub1, hch, hsub2, pow_succ]
      ring
    -- rearrange sums
    have hrearr : ∀ A B C D : GM q, A + (B + (C + D)) = ((A + C) + B) + D := by
      intros; ring
    rw [hrearr, hcomb]

end Hu

/-! ## Part 4: Algebraic frequency decomposition and proof of `H1` -/

private theorem zigzag_hurwitz_identity {p r : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    let q := p ^ r
    let E : Hu q := fun n => (zigzag n : GM q)
    Hu.hmul (Hu.expMode GM.iG - (fun n => GM.iG * Hu.hone n))
      (E + (fun n => GM.iG * Hu.hone n)) =
    fun n => (2 : GM q) * Hu.hone n := by
  intro q E
  have h2unit : IsUnit (2 : GM q) := by
    have hcop : Nat.Coprime 2 q := by
      refine Nat.Coprime.pow_right r ?_
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    have hzu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
    have hmap := hzu.map GM.ofZMod
    simpa [map_ofNat] using hmap
  have hDE : (fun n => (2 : GM q) * Hu.hD E n) = Hu.hmul E E + Hu.hone := by
    funext n
    cases n with
    | zero =>
      simp [Hu.hD, Hu.hmul, Hu.hone, E, zigzag_zero, zigzag_one]
      norm_num
    | succ n =>
      dsimp only [Hu.hD, Hu.hmul, Hu.hone, Pi.add_apply, E]
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      have hrec : 2 * zigzag (n + 1 + 1) =
          ∑ k ∈ Finset.range (n + 1 + 1),
            (n + 1).choose k * zigzag k * zigzag (n + 1 - k) :=
        zigzag_recurrence (Nat.succ_pos n)
      have hcast : ((2 * zigzag (n + 1 + 1) : ℕ) : GM q) =
          ((∑ k ∈ Finset.range (n + 1 + 1),
              (n + 1).choose k * zigzag k * zigzag (n + 1 - k) : ℕ) : GM q) :=
        congrArg (Nat.cast : ℕ → GM q) hrec
      simpa [Nat.cast_mul, Nat.cast_sum] using hcast
  let G : Hu q := E + fun n => GM.iG * Hu.hone n
  let A : Hu q := Hu.expMode GM.iG - fun n => GM.iG * Hu.hone n
  let H : Hu q := Hu.hmul A G - fun n => (2 : GM q) * Hu.hone n
  have hDG : (fun n => (2 : GM q) * Hu.hD G n) =
      Hu.hmul G G - fun n => (2 * GM.iG) * G n := by
    funext n
    have h1 : Hu.hD G n = Hu.hD E n := by
      dsimp only [G, Hu.hD, Pi.add_apply]
      have : (Hu.hone (q := q)) (n + 1) = 0 := by simp [Hu.hone]
      simp [this]
    rw [h1]
    have hDE_n := congrFun hDE n
    dsimp only [Pi.add_apply] at hDE_n
    rw [hDE_n]
    have hGG : Hu.hmul G G =
        Hu.hmul E E + (fun m => (2 * GM.iG) * E m) - Hu.hone := by
      dsimp only [G]
      rw [Hu.add_hmul, Hu.hmul_add, Hu.hmul_add,
          Hu.smul_hmul, Hu.hmul_smul, Hu.smul_hmul, Hu.hmul_smul, Hu.hone_hmul, Hu.hmul_hone, Hu.hone_hmul]
      funext m
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have hsq : (GM.iG : GM q) * GM.iG = -1 := by
        rw [← sq, GM.iG_sq]
      calc Hu.hmul E E m + GM.iG * E m +
            (GM.iG * E m + GM.iG * (GM.iG * Hu.hone m))
          = Hu.hmul E E m + (2 * GM.iG) * E m +
              (GM.iG * GM.iG) * Hu.hone m := by ring
        _ = Hu.hmul E E m + (2 * GM.iG) * E m - Hu.hone m := by rw [hsq]; ring
    have hGG_n := congrFun hGG n
    dsimp only [Pi.add_apply, Pi.sub_apply] at hGG_n
    dsimp only [Pi.sub_apply]
    rw [hGG_n]
    dsimp only [G, Pi.add_apply]
    have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
    calc Hu.hmul E E n + Hu.hone n
        = Hu.hmul E E n + 2 * GM.iG * E n - Hu.hone n -
            (2 * GM.iG * E n + 2 * (GM.iG * GM.iG) * Hu.hone n) := by
          rw [hsq]; ring
      _ = Hu.hmul E E n + 2 * GM.iG * E n - Hu.hone n -
            2 * GM.iG * (E n + GM.iG * Hu.hone n) := by ring
  have hDH : (fun n => (2 : GM q) * Hu.hD H n) = Hu.hmul G H := by
    funext n
    have hDH_eq : Hu.hD H n = Hu.hD (Hu.hmul A G) n := by
      dsimp only [H, Hu.hD, Pi.sub_apply]
      have : (Hu.hone (q := q)) (n + 1) = 0 := by simp [Hu.hone]
      simp [this]
    rw [hDH_eq, Hu.hD_hmul]
    have hDA : Hu.hD A = fun m => GM.iG * Hu.expMode GM.iG m := by
      funext m
      dsimp only [A, Hu.hD, Pi.sub_apply]
      have : (Hu.hone (q := q)) (m + 1) = 0 := by simp [Hu.hone]
      simp [this, Hu.expMode, pow_succ']
    dsimp only [Pi.add_apply]
    rw [hDA, mul_add]
    have h1 : (2 : GM q) * Hu.hmul A (Hu.hD G) n =
        Hu.hmul A (fun m => (2 : GM q) * Hu.hD G m) n := by
      rw [Hu.hmul_smul]
    rw [h1, hDG, Hu.hmul_sub, Hu.hmul_smul]
    dsimp only [Pi.sub_apply]
    have h2 : (2 : GM q) * Hu.hmul (fun m => GM.iG * Hu.expMode GM.iG m) G n =
        (2 * GM.iG) * Hu.hmul (Hu.expMode GM.iG) G n := by
      rw [Hu.smul_hmul]; ring
    rw [h2]
    have hAexp : Hu.hmul (Hu.expMode GM.iG) G =
        Hu.hmul A G + fun m => GM.iG * G m := by
      have : Hu.expMode GM.iG = A + fun m => GM.iG * Hu.hone m := by
        funext m; simp [A]
      rw [this, Hu.add_hmul, Hu.smul_hmul, Hu.hone_hmul]
    have hAexp_n := congrFun hAexp n
    dsimp only [Pi.add_apply] at hAexp_n
    rw [hAexp_n]
    have hGH : Hu.hmul G H n = Hu.hmul A (Hu.hmul G G) n - (2 : GM q) * G n := by
      dsimp only [H]
      rw [Hu.hmul_sub, Hu.hmul_smul, Hu.hmul_hone, Hu.hmul_comm G (Hu.hmul A G),
          Hu.hmul_assoc]
      rfl
    rw [hGH]
    have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
    calc 2 * GM.iG * (Hu.hmul A G n + GM.iG * G n) +
          (Hu.hmul A (Hu.hmul G G) n - 2 * GM.iG * Hu.hmul A G n)
        = Hu.hmul A (Hu.hmul G G) n + 2 * (GM.iG * GM.iG) * G n := by ring
      _ = Hu.hmul A (Hu.hmul G G) n - 2 * G n := by rw [hsq]; ring
  have hH0 : H 0 = 0 := by
    have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
    have hval : H 0 = (1 - GM.iG) * (1 + GM.iG) - 2 := by
      simp [H, A, G, Hu.hmul, Hu.expMode, Hu.hone, E, zigzag_zero]
    rw [hval]
    calc (1 - GM.iG) * (1 + GM.iG) - 2
        = 1 - GM.iG * GM.iG - 2 := by ring
      _ = 0 := by rw [hsq]; ring
  have hHzero : ∀ n, H n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hH0
      | succ m =>
        have hstep := congrFun hDH m
        have hsum0 : Hu.hmul G H m = 0 := by
          dsimp only [Hu.hmul]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : m - k < m + 1 := by
            have := Finset.mem_range.mp hk; omega
          rw [ih (m - k) hkm, mul_zero]
        rw [hsum0] at hstep
        dsimp only [Hu.hD] at hstep
        exact h2unit.mul_right_eq_zero.mp hstep
  funext n
  have := hHzero n
  dsimp only [H, Pi.sub_apply] at this
  exact sub_eq_zero.mp this

private theorem H2_proof : OMA.R_arxiv_2608_27058_R1.H2 := by
  intro p r hp hodd hr13
  have hrpos : 0 < r := by rcases hr13 with rfl | rfl <;> omega
  have hqpos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨Nat.ne_of_gt hqpos⟩
  let q := p ^ r
  let E : Hu q := fun n => (zigzag n : GM q)
  have h2unit : IsUnit (2 : GM q) := by
    have hcop : Nat.Coprime 2 q := by
      refine Nat.Coprime.pow_right r ?_
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    have hzu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
    have hmap := hzu.map GM.ofZMod
    simpa [map_ofNat] using hmap
  obtain ⟨u2, hu2⟩ := h2unit
  let inv2 : GM q := ↑u2⁻¹
  have hinv2 : inv2 * 2 = 1 := by
    change (↑u2⁻¹ : GM q) * 2 = 1
    rw [← hu2, Units.inv_mul]
  let ε : GM q := if p % 4 = 1 then 1 else -1
  have hpmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2ndvd : ¬ 2 ∣ p := fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    omega
  have hε_sq : ε * ε = 1 := by
    rcases hpmod4 with h | h <;> simp [ε, h]
  have hi_pow_pred : (GM.iG : GM q) ^ (p - 1) = ε := by
    rcases hpmod4 with h1 | h3
    · have hdecomp : p - 1 = 4 * (p / 4) := by omega
      rw [hdecomp, pow_mul, GM.iG_pow_four, one_pow]
      simp [ε, h1]
    · have hdecomp : p - 1 = 4 * (p / 4) + 2 := by omega
      rw [hdecomp, pow_add, pow_mul, GM.iG_pow_four, one_pow, one_mul, GM.iG_sq]
      simp [ε, h3]
  have hi_pow : (GM.iG : GM q) ^ p = ε * GM.iG := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1]
    rw [pow_succ, hi_pow_pred]
  -- Core identity: (exp(i z) - i) ⋆ (E + i) = 2
  have hcore := zigzag_hurwitz_identity (r := r) hp hodd
  -- Multiply by ∑_{j=0}^{p-1} i^{p-1-j} exp(i j z):
  let S_all : Hu q := fun n =>
    ∑ j ∈ Finset.range p, GM.iG ^ (p - 1 - j) * Hu.expMode ((j : GM q) * GM.iG) n
  have htele : Hu.hmul (Hu.expMode GM.iG - fun n => GM.iG * Hu.hone n) S_all =
      Hu.expMode ((p : GM q) * GM.iG) - fun n => GM.iG ^ p * Hu.hone n := by
    funext n
    have hhmul_sum : ∀ (a : Hu q) (f : ℕ → Hu q) (s : Finset ℕ),
        Hu.hmul a (fun m => ∑ j ∈ s, f j m) n = ∑ j ∈ s, Hu.hmul a (f j) n := by
      intro a f s
      dsimp only [Hu.hmul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hhmul_sum]
    have hterm : ∀ j, j < p →
        Hu.hmul (Hu.expMode GM.iG - fun m => GM.iG * Hu.hone m)
          (fun m => GM.iG ^ (p - 1 - j) * Hu.expMode ((j : GM q) * GM.iG) m) n =
        GM.iG ^ (p - 1 - j) * Hu.expMode (((j + 1 : ℕ) : GM q) * GM.iG) n -
        GM.iG ^ (p - j) * Hu.expMode ((j : GM q) * GM.iG) n := by
      intro j hj
      rw [Hu.hmul_smul, Hu.sub_hmul, Hu.expMode_hmul, Hu.smul_hmul, Hu.hone_hmul]
      dsimp only [Pi.sub_apply]
      have hadd : GM.iG + (j : GM q) * GM.iG =
          ((j + 1 : ℕ) : GM q) * GM.iG := by push_cast; ring
      have hexp : p - j = (p - 1 - j) + 1 := by omega
      rw [hadd, hexp, pow_succ]
      ring
    rw [Finset.sum_congr rfl (fun j hj => hterm j (Finset.mem_range.mp hj))]
    -- Telescope sum
    have htel : ∀ m, m ≤ p →
        ∑ j ∈ Finset.range m,
          (GM.iG ^ (p - 1 - j) * Hu.expMode (((j + 1 : ℕ) : GM q) * GM.iG) n -
           GM.iG ^ (p - j) * Hu.expMode ((j : GM q) * GM.iG) n) =
        GM.iG ^ (p - m) * Hu.expMode ((m : GM q) * GM.iG) n -
        GM.iG ^ p * Hu.expMode 0 n := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsub : p - 1 - m = p - (m + 1) := by omega
        rw [hsub]
        ring
    rw [htel p le_rfl]
    simp [Hu.expMode_zero]
  have hleft : Hu.hmul (Hu.expMode ((p : GM q) * GM.iG) -
        fun n => GM.iG ^ p * Hu.hone n)
      (E + fun n => GM.iG * Hu.hone n) =
      fun n => (2 : GM q) * S_all n := by
    rw [← htele, Hu.hmul_comm _ S_all, Hu.hmul_assoc, hcore, Hu.hmul_smul, Hu.hmul_hone]
  -- Scaled identity for the nilpotent part ε • scale (ε * p) E
  let N : Hu q := fun n => ε * Hu.scale (ε * (p : GM q)) E n
  have hnil : Hu.hmul (Hu.expMode ((p : GM q) * GM.iG) -
        fun n => GM.iG ^ p * Hu.hone n)
      (N + fun n => GM.iG * Hu.hone n) =
      fun n => (2 * ε) * Hu.hone n := by
    have hsc := congrArg (Hu.scale (ε * (p : GM q))) hcore
    rw [Hu.scale_hmul] at hsc
    have hsc_lhs1 : Hu.scale (ε * (p : GM q))
        (Hu.expMode GM.iG - fun n => GM.iG * Hu.hone n) =
        Hu.expMode (ε * (p : GM q) * GM.iG) - fun n => GM.iG * Hu.hone n := by
      funext n
      cases n <;> simp [Hu.scale, Hu.expMode, Hu.hone, mul_pow]
    have hsc_lhs2 : Hu.scale (ε * (p : GM q))
        (E + fun n => GM.iG * Hu.hone n) =
        Hu.scale (ε * (p : GM q)) E + fun n => GM.iG * Hu.hone n := by
      funext n
      cases n <;> simp [Hu.scale, Hu.hone]
    have hsc_rhs : Hu.scale (ε * (p : GM q)) (fun n => (2 : GM q) * Hu.hone n) =
        fun n => (2 : GM q) * Hu.hone n := by
      funext n
      cases n <;> simp [Hu.scale, Hu.hone]
    rw [hsc_lhs1, hsc_lhs2, hsc_rhs] at hsc
    rcases hpmod4 with h1 | h3
    · have hε1 : ε = 1 := by simp [ε, h1]
      have hN : N = Hu.scale (ε * (p : GM q)) E := by
        funext n; simp [N, hε1]
      rw [hN, hi_pow]
      simpa [hε1] using hsc
    · have hεm : ε = -1 := by simp [ε, h3]
      have hN : N = fun n => -Hu.scale (ε * (p : GM q)) E n := by
        funext n; simp [N, hεm]
      have hmul_i : Hu.hmul (fun n => GM.iG * Hu.expMode ((p : GM q) * GM.iG) n)
          (Hu.expMode (ε * (p : GM q) * GM.iG) - fun n => GM.iG * Hu.hone n) =
          Hu.expMode ((p : GM q) * GM.iG) - fun n => GM.iG ^ p * Hu.hone n := by
        rw [Hu.smul_hmul, Hu.hmul_sub, Hu.expMode_hmul, Hu.hmul_smul, Hu.hmul_hone, hi_pow]
        funext n
        dsimp only [Pi.sub_apply]
        have hzero : (p : GM q) * GM.iG + ε * (p : GM q) * GM.iG = 0 := by
          rw [hεm]; ring
        rw [hzero, Hu.expMode_zero]
        have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
        rw [hεm]
        calc GM.iG * (Hu.hone n - GM.iG * Hu.expMode ((p : GM q) * GM.iG) n)
            = GM.iG * Hu.hone n - (GM.iG * GM.iG) * Hu.expMode ((p : GM q) * GM.iG) n := by ring
          _ = Hu.expMode ((p : GM q) * GM.iG) n - (-1 * GM.iG) * Hu.hone n := by rw [hsq]; ring
      have hstep : Hu.hmul (Hu.expMode ((p : GM q) * GM.iG) -
            fun n => GM.iG ^ p * Hu.hone n)
          (Hu.scale (ε * (p : GM q)) E + fun n => GM.iG * Hu.hone n) =
          fun n => (2 * GM.iG) * Hu.expMode ((p : GM q) * GM.iG) n := by
        rw [← hmul_i, Hu.hmul_assoc, hsc, Hu.hmul_smul, Hu.hmul_hone]
        funext n; ring
      have hdiff : N + (fun n => GM.iG * Hu.hone n) =
          (fun n => (2 * GM.iG) * Hu.hone n) -
          (Hu.scale (ε * (p : GM q)) E + fun n => GM.iG * Hu.hone n) := by
        funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hN]; ring
      rw [hdiff, Hu.hmul_sub, hstep, Hu.hmul_smul, Hu.hmul_hone, hi_pow]
      funext n
      dsimp only [Pi.sub_apply]
      have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
      rw [hεm]
      calc 2 * GM.iG * (Hu.expMode ((p : GM q) * GM.iG) n -
              (-1 * GM.iG) * Hu.hone n) -
            2 * GM.iG * Hu.expMode ((p : GM q) * GM.iG) n
          = 2 * (GM.iG * GM.iG) * Hu.hone n := by ring
        _ = 2 * (-1) * Hu.hone n := by rw [hsq]
  -- Subtract: (exp(i p z) - i^p) ⋆ (E - N) = 2 * S_unit
  let S_unit : Hu q := fun n =>
    ∑ j ∈ Finset.Ico 1 p,
      GM.iG ^ (p - 1 - j) * Hu.expMode ((j : GM q) * GM.iG) n
  have hS_split : S_all = (fun n => ε * Hu.hone n) + S_unit := by
    funext n
    dsimp only [S_all, S_unit, Pi.add_apply]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [hi_pow_pred, Hu.expMode_zero]
  have hsub_eq : Hu.hmul (Hu.expMode ((p : GM q) * GM.iG) -
        fun n => GM.iG ^ p * Hu.hone n) (E - N) =
      fun n => (2 : GM q) * S_unit n := by
    have hEN : E - N = (E + fun n => GM.iG * Hu.hone n) -
        (N + fun n => GM.iG * Hu.hone n) := by
      funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hEN, Hu.hmul_sub, hleft, hnil, hS_split]
    funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  -- Explicit inverse of (exp(i p z) - i^p) using nilpotency of v = exp(i p z) - 1
  let c0 : GM q := inv2 * (1 + ε * GM.iG)
  have hc0 : c0 * (1 - ε * GM.iG) = 1 := by
    dsimp only [c0]
    have hsq : (GM.iG : GM q) * GM.iG = -1 := by rw [← sq, GM.iG_sq]
    calc inv2 * (1 + ε * GM.iG) * (1 - ε * GM.iG)
        = inv2 * (1 - (ε * ε) * (GM.iG * GM.iG)) := by ring
      _ = inv2 * 2 := by rw [hε_sq, hsq]; ring
      _ = 1 := hinv2
  let v : Hu q := Hu.expMode ((p : GM q) * GM.iG) - Hu.hone
  let invD : Hu q := fun n =>
    ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * Hu.hpow v k n
  have hinvD : Hu.hmul invD
      (Hu.expMode ((p : GM q) * GM.iG) - fun n => GM.iG ^ p * Hu.hone n) =
      Hu.hone := by
    have hD_decomp : Hu.expMode ((p : GM q) * GM.iG) -
        (fun n => GM.iG ^ p * Hu.hone n) =
        (fun n => (1 - ε * GM.iG) * Hu.hone n) + v := by
      funext n; dsimp only [v, Pi.add_apply, Pi.sub_apply]; rw [hi_pow]; ring
    rw [hD_decomp, Hu.hmul_add]
    have hhmul_sum : ∀ (f : ℕ → Hu q) (s : Finset ℕ) (b : Hu q),
        Hu.hmul (fun n => ∑ k ∈ s, f k n) b = fun n => ∑ k ∈ s, Hu.hmul (f k) b n := by
      intro f s b
      funext n
      dsimp only [Hu.hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hhmul_sum, hhmul_sum]
    funext n
    dsimp only [Pi.add_apply]
    have h1 : ∑ k ∈ Finset.range r,
        Hu.hmul (fun m => (c0 * (-c0) ^ k) * Hu.hpow v k m)
          (fun m => (1 - ε * GM.iG) * Hu.hone m) n =
        ∑ k ∈ Finset.range r, (-c0) ^ k * Hu.hpow v k n := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Hu.smul_hmul, Hu.hmul_smul, Hu.hmul_hone]
      calc c0 * (-c0) ^ k * ((1 - ε * GM.iG) * Hu.hpow v k n)
          = (c0 * (1 - ε * GM.iG)) * (-c0) ^ k * Hu.hpow v k n := by ring
        _ = (-c0) ^ k * Hu.hpow v k n := by rw [hc0, one_mul]
    have h2 : ∑ k ∈ Finset.range r,
        Hu.hmul (fun m => (c0 * (-c0) ^ k) * Hu.hpow v k m) v n =
        ∑ k ∈ Finset.range r, -((-c0) ^ (k + 1) * Hu.hpow v (k + 1) n) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Hu.smul_hmul, ← Hu.hpow_succ, pow_succ]
      ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    -- Telescope: ∑_{k=0}^{r-1} (a_k - a_{k+1}) = a_0 - a_r
    have htel : ∀ m, ∑ k ∈ Finset.range m,
        ((-c0) ^ k * Hu.hpow v k n + -((-c0) ^ (k + 1) * Hu.hpow v (k + 1) n)) =
        Hu.hone n - (-c0) ^ m * Hu.hpow v m n := by
      intro m
      induction m with
      | zero => simp [Hu.hpow]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel r]
    have hvr : Hu.hpow v r n = 0 := by
      have hv_comm : v = Hu.expMode (GM.iG * (p : GM q)) - Hu.hone := by
        dsimp only [v]; rw [mul_comm]
      rw [hv_comm, Hu.hpow_expMode_sub_one_eq_zero]
      rfl
    rw [hvr, mul_zero, sub_zero]
  -- Therefore U := E - N = invD ⋆ (2 * S_unit)
  let U : Hu q := E - N
  have hU_eq : U = Hu.hmul invD (fun n => (2 : GM q) * S_unit n) := by
    calc U = Hu.hmul Hu.hone U := (Hu.hone_hmul U).symm
      _ = Hu.hmul (Hu.hmul invD (Hu.expMode ((p : GM q) * GM.iG) -
            fun n => GM.iG ^ p * Hu.hone n)) U := by rw [hinvD]
      _ = Hu.hmul invD (Hu.hmul (Hu.expMode ((p : GM q) * GM.iG) -
            fun n => GM.iG ^ p * Hu.hone n) U) := Hu.hmul_assoc _ _ _
      _ = Hu.hmul invD (fun n => (2 : GM q) * S_unit n) := by rw [hsub_eq]
  -- Show U is purely periodic with period Q = Fintype.card (GM q)ˣ > 0
  -- Show U is purely periodic with period Q = p^(r-1) * lcm(p-1, 4)
  let Q : ℕ := p ^ (r - 1) * Nat.lcm (p - 1) 4
  have hphi : Nat.totient q = p ^ (r - 1) * (p - 1) := Nat.totient_prime_pow hp hrpos
  have hdiv_phi : Nat.totient q ∣ Q := by
    rw [hphi]
    exact mul_dvd_mul_left (p ^ (r - 1)) (Nat.dvd_lcm_left (p - 1) 4)
  have hdiv_4 : 4 ∣ Q := dvd_mul_of_dvd_right (Nat.dvd_lcm_right (p - 1) 4) (p ^ (r - 1))
  have hiQ : (GM.iG : GM q) ^ Q = 1 := by
    obtain ⟨c, hc⟩ := hdiv_4
    rw [hc, pow_mul, GM.iG_pow_four, one_pow]
  have hfreq_per : ∀ (a : ℕ), Nat.Coprime a q → ∀ n,
      Hu.expMode ((a : GM q) * GM.iG) (n + Q) =
      Hu.expMode ((a : GM q) * GM.iG) n := by
    intro a hcop n
    have haQ_z : (a : ZMod q) ^ Q = 1 := by
      have hzu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
      obtain ⟨u, hu⟩ := hzu
      obtain ⟨c, hc⟩ := hdiv_phi
      rw [← hu, hc, pow_mul]
      have htot : u ^ Nat.totient q = 1 := ZMod.pow_totient u
      have htot' : (u : ZMod q) ^ Nat.totient q = 1 := by
        rw [← Units.val_pow_eq_pow_val, htot]; rfl
      rw [htot', one_pow]
    have haQ : (a : GM q) ^ Q = 1 := by
      rw [← GM.ofZMod_natCast, ← map_pow, haQ_z, map_one]
    have hprodQ : ((a : GM q) * GM.iG) ^ Q = 1 := by
      rw [mul_pow, haQ, hiQ, one_mul]
    dsimp only [Hu.expMode]
    rw [pow_add, hprodQ, mul_one]
  have hU_per : ∀ n, U (n + Q) = U n := by
    intro n
    rw [hU_eq, Hu.hmul_smul]
    apply congrArg (fun x => (2 : GM q) * x)
    have hhmul_sumL : ∀ (f : ℕ → Hu q) (s : Finset ℕ) (b : Hu q) (m : ℕ),
        Hu.hmul (fun x => ∑ k ∈ s, f k x) b m = ∑ k ∈ s, Hu.hmul (f k) b m := by
      intro f s b m
      dsimp only [Hu.hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hhmul_sumR : ∀ (a : Hu q) (f : ℕ → Hu q) (s : Finset ℕ) (m : ℕ),
        Hu.hmul a (fun x => ∑ j ∈ s, f j x) m = ∑ j ∈ s, Hu.hmul a (f j) m := by
      intro a f s m
      dsimp only [Hu.hmul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    change Hu.hmul (fun x => ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * Hu.hpow v k x) S_unit (n + Q) =
      Hu.hmul (fun x => ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * Hu.hpow v k x) S_unit n
    rw [hhmul_sumL, hhmul_sumL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Hu.smul_hmul]
    apply congrArg (fun x => (c0 * (-c0) ^ k) * x)
    rw [Hu.hpow_sub_one_expand ((p : GM q) * GM.iG) k]
    rw [hhmul_sumL, hhmul_sumL]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Hu.smul_hmul]
    apply congrArg (fun x => ((-1 : GM q) ^ (k - m) * (k.choose m : GM q)) * x)
    change Hu.hmul (Hu.expMode ((m : GM q) * ((p : GM q) * GM.iG)))
      (fun x => ∑ j ∈ Finset.Ico 1 p, GM.iG ^ (p - 1 - j) * Hu.expMode ((j : GM q) * GM.iG) x) (n + Q) =
      Hu.hmul (Hu.expMode ((m : GM q) * ((p : GM q) * GM.iG)))
      (fun x => ∑ j ∈ Finset.Ico 1 p, GM.iG ^ (p - 1 - j) * Hu.expMode ((j : GM q) * GM.iG) x) n
    rw [hhmul_sumR, hhmul_sumR]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Hu.hmul_smul, Hu.expMode_hmul]
    apply congrArg (fun x => GM.iG ^ (p - 1 - j) * x)
    have hj_bounds := Finset.mem_Ico.mp hj
    have hcop_jm : Nat.Coprime (m * p + j) q := by
      refine Nat.Coprime.pow_right r ?_
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hdvdj : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p m)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hdvdj
      omega
    have hfreq_eq : (m : GM q) * ((p : GM q) * GM.iG) +
        (j : GM q) * GM.iG =
        ((m * p + j : ℕ) : GM q) * GM.iG := by
      push_cast; ring
    rw [hfreq_eq]
    exact hfreq_per (m * p + j) hcop_jm n
  -- For n ≥ r, N n = 0 so E n = U n, giving zigzag (n + Q) ≡ zigzag n [MOD p^r]
  have hN_zero : ∀ n, r ≤ n → N n = 0 := by
    intro n hnr
    dsimp only [N, Hu.scale]
    rw [mul_pow]
    have hp0 : (p : GM q) ^ n = 0 := by
      rw [← Nat.cast_pow, ← GM.ofZMod_natCast]
      have hdvd : q ∣ p ^ n := pow_dvd_pow p hnr
      simp [(ZMod.natCast_eq_zero_iff (p ^ n) q).mpr hdvd]
    rw [hp0, mul_zero, zero_mul, mul_zero]
  have hE_eq_U : ∀ n, r ≤ n → E n = U n := by
    intro n hnr
    have hUdef : U n = E n - N n := rfl
    rw [hUdef, hN_zero n hnr, sub_zero]
  intro n hnr
  have hEq : E (n + Q) = E n := by
    rw [hE_eq_U (n + Q) (by omega), hU_per n, ← hE_eq_U n hnr]
  have hre := congrArg GM.re hEq
  dsimp only [E] at hre
  rw [GM.natCast_re, GM.natCast_re] at hre
  exact (ZMod.natCast_eq_natCast_iff _ _ q).mp hre

end Arxiv260827058H2

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1.H2 :=
  Arxiv260827058H2.H2_proof
