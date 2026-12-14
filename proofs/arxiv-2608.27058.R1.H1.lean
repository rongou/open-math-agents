import OMAReductions.R_arxiv_2608_27058_R1

open OMA.S_arxiv_2608_27058
open scoped BigOperators

namespace Arxiv260827058H1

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

/-! ## Part 2: Gaussian integers mod q (`GaussMod q`) -/

private structure GaussMod (q : ℕ) where
  re : ZMod q
  im : ZMod q
deriving DecidableEq

namespace GaussMod

private def zero {q : ℕ} : GaussMod q := ⟨0, 0⟩
private def one {q : ℕ} : GaussMod q := ⟨1, 0⟩
private def iG {q : ℕ} : GaussMod q := ⟨0, 1⟩
private def add {q : ℕ} (a b : GaussMod q) : GaussMod q := ⟨a.re + b.re, a.im + b.im⟩
private def neg {q : ℕ} (a : GaussMod q) : GaussMod q := ⟨-a.re, -a.im⟩
private def mul {q : ℕ} (a b : GaussMod q) : GaussMod q :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

private theorem ext {q : ℕ} {a b : GaussMod q} (hre : a.re = b.re) (him : a.im = b.im) :
    a = b := by
  cases a; cases b; congr

private instance {q : ℕ} : CommRing (GaussMod q) where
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

private instance {q : ℕ} [NeZero q] : Fintype (GaussMod q) :=
  Fintype.ofEquiv (ZMod q × ZMod q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun z => (z.re, z.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def ofZMod {q : ℕ} : ZMod q →+* GaussMod q where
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

private theorem iG_sq {q : ℕ} : (iG : GaussMod q) ^ 2 = -1 := by
  rw [sq]
  apply ext
  · change (0 : ZMod q) * 0 - 1 * 1 = -1; ring
  · change (0 : ZMod q) * 1 + 1 * 0 = -0; ring

private theorem iG_pow_four {q : ℕ} : (iG : GaussMod q) ^ 4 = 1 := by
  have h : (iG : GaussMod q) ^ 4 = ((iG : GaussMod q) ^ 2) ^ 2 := by ring
  rw [h, iG_sq]
  ring

private theorem isUnit_iG {q : ℕ} : IsUnit (iG : GaussMod q) :=
  ⟨⟨iG, -iG, by rw [mul_neg, ← sq, iG_sq, neg_neg], by rw [neg_mul, ← sq, iG_sq, neg_neg]⟩, rfl⟩

private theorem ofZMod_natCast {q : ℕ} (n : ℕ) : ofZMod (n : ZMod q) = (n : GaussMod q) :=
  map_natCast ofZMod n

private theorem natCast_re {q : ℕ} (n : ℕ) : ((n : GaussMod q)).re = (n : ZMod q) := by
  rw [← ofZMod_natCast]; rfl

end GaussMod

/-! ## Part 3: Hurwitz series ring over `GaussMod q` -/

private abbrev Hur (q : ℕ) := ℕ → GaussMod q

namespace Hur

open GaussMod

private def hmul {q : ℕ} (a b : Hur q) : Hur q :=
  fun n => ∑ k ∈ Finset.range (n + 1), (n.choose k : GaussMod q) * a k * b (n - k)

private def hone {q : ℕ} : Hur q :=
  fun n => if n = 0 then 1 else 0

private def hD {q : ℕ} (a : Hur q) : Hur q :=
  fun n => a (n + 1)

private def expMode {q : ℕ} (α : GaussMod q) : Hur q :=
  fun n => α ^ n

private def scale {q : ℕ} (c : GaussMod q) (a : Hur q) : Hur q :=
  fun n => c ^ n * a n

private theorem hmul_comm {q : ℕ} (a b : Hur q) : hmul a b = hmul b a := by
  funext n
  dsimp only [hmul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
  simp only [Nat.add_sub_cancel]
  rw [hsub, Nat.choose_symm hkn]
  ring

private theorem hmul_assoc {q : ℕ} (a b c : Hur q) : hmul (hmul a b) c = hmul a (hmul b c) := by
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
    have hchG : (n.choose k : GaussMod q) * (k.choose j : GaussMod q) =
        (n.choose j : GaussMod q) * ((n - j).choose (k - j) : GaussMod q) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → GaussMod q) hch
    calc (n.choose k : GaussMod q) * ((k.choose j : GaussMod q) * a j * b (k - j)) * c (n - k)
        = ((n.choose k : GaussMod q) * (k.choose j : GaussMod q)) * a j * b (k - j) * c (n - k) := by ring
      _ = ((n.choose j : GaussMod q) * ((n - j).choose (k - j) : GaussMod q)) * a j * b (k - j) * c (n - k) := by rw [hchG]
      _ = (n.choose j : GaussMod q) * a j * (((n - j).choose (k - j) : GaussMod q) * b (k - j) * c (n - k)) := by ring

private theorem hmul_hone {q : ℕ} (a : Hur q) : hmul a hone = a := by
  funext n
  dsimp only [hmul, hone]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : n - k ≠ 0 := by omega
    simp [this]
  · intro hn; exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private theorem hone_hmul {q : ℕ} (a : Hur q) : hmul hone a = a := by
  rw [hmul_comm, hmul_hone]

private theorem hmul_add {q : ℕ} (a b c : Hur q) :
    hmul a (b + c) = hmul a b + hmul a c := by
  funext n
  dsimp only [hmul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem add_hmul {q : ℕ} (a b c : Hur q) :
    hmul (a + b) c = hmul a c + hmul b c := by
  rw [hmul_comm, hmul_add, hmul_comm c a, hmul_comm c b]

private theorem hmul_sub {q : ℕ} (a b c : Hur q) :
    hmul a (b - c) = hmul a b - hmul a c := by
  funext n
  dsimp only [hmul, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem sub_hmul {q : ℕ} (a b c : Hur q) :
    hmul (a - b) c = hmul a c - hmul b c := by
  rw [hmul_comm, hmul_sub, hmul_comm c a, hmul_comm c b]

private theorem smul_hmul {q : ℕ} (c : GaussMod q) (a b : Hur q) :
    hmul (fun n => c * a n) b = fun n => c * hmul a b n := by
  funext n
  dsimp only [hmul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem hmul_smul {q : ℕ} (c : GaussMod q) (a b : Hur q) :
    hmul a (fun n => c * b n) = fun n => c * hmul a b n := by
  rw [hmul_comm, smul_hmul, hmul_comm]

private theorem hD_hmul {q : ℕ} (a b : Hur q) :
    hD (hmul a b) = hmul (hD a) b + hmul a (hD b) := by
  funext n
  dsimp only [hD, hmul, Pi.add_apply]
  rw [Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : GaussMod q) * a (k + 1) * b (n + 1 - (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : GaussMod q) * a (k + 1) * b (n - k) +
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : GaussMod q) * a (k + 1) * b (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : ((n + 1).choose (k + 1) : GaussMod q) =
        (n.choose k : GaussMod q) + (n.choose (k + 1) : GaussMod q) := by
      simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → GaussMod q) (Nat.choose_succ_succ n k)
    rw [Nat.succ_sub_succ, hch]
    ring
  rw [hsplit]
  have hshift : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : GaussMod q) * a (k + 1) * b (n - k) +
      ((n + 1).choose 0 : GaussMod q) * a 0 * b (n + 1 - 0) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : GaussMod q) * a k * b (n - k + 1) := by
    rw [Finset.sum_range_succ' (fun k => (n.choose k : GaussMod q) * a k * b (n - k + 1))]
    rw [Finset.sum_range_succ (fun k => (n.choose (k + 1) : GaussMod q) * a (k + 1) * b (n - k))]
    have hzero : (n.choose (n + 1) : GaussMod q) = 0 := by
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hzero]
    simp only [zero_mul, add_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub]
  rw [add_assoc, hshift]

private theorem expMode_hmul {q : ℕ} (α β : GaussMod q) :
    hmul (expMode α) (expMode β) = expMode (α + β) := by
  funext n
  dsimp only [hmul, expMode]
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem expMode_zero {q : ℕ} : (expMode (0 : GaussMod q)) = hone := by
  funext n
  cases n <;> simp [expMode, hone]

private theorem scale_hmul {q : ℕ} (c : GaussMod q) (a b : Hur q) :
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

private def hpow {q : ℕ} (a : Hur q) : ℕ → Hur q
  | 0 => hone
  | k + 1 => hmul (hpow a k) a

private theorem hpow_succ {q : ℕ} (a : Hur q) (k : ℕ) :
    hpow a (k + 1) = hmul (hpow a k) a := rfl

private theorem hpow_expMode_sub_one_eq_zero {p r : ℕ} :
    hpow (expMode (iG * (p : GaussMod (p ^ r))) - hone) r = 0 := by
  have hdiv : ∀ k n, ∃ z : GaussMod (p ^ r),
      hpow (expMode (iG * (p : GaussMod (p ^ r))) - hone) k n =
        (p : GaussMod (p ^ r)) ^ k * z := by
    intro k
    induction k with
    | zero =>
      intro n
      exact ⟨hone n, by simp [hpow]⟩
    | succ k ih =>
      intro n
      change ∃ z, hmul (hpow (expMode (iG * (p : GaussMod (p ^ r))) - hone) k)
        (expMode (iG * (p : GaussMod (p ^ r))) - hone) n =
        (p : GaussMod (p ^ r)) ^ (k + 1) * z
      dsimp only [hmul]
      choose g hg using ih
      have hv : ∀ m, ∃ w : GaussMod (p ^ r),
          (expMode (iG * (p : GaussMod (p ^ r))) m - hone m) =
            (p : GaussMod (p ^ r)) * w := by
        intro m
        cases m with
        | zero => exact ⟨0, by simp [expMode, hone]⟩
        | succ m =>
          refine ⟨iG ^ (m + 1) * (p : GaussMod (p ^ r)) ^ m, ?_⟩
          simp only [expMode, hone, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
            mul_pow, pow_succ']
          ring
      choose w hw using hv
      refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : GaussMod (p ^ r)) * g j * w (n - j), ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub_val : ((expMode (iG * (p : GaussMod (p ^ r))) - hone) : Hur (p ^ r)) (n - j) =
          (p : GaussMod (p ^ r)) * w (n - j) := hw (n - j)
      rw [hg j, hsub_val, pow_succ]
      ring
  funext n
  obtain ⟨z, hz⟩ := hdiv r n
  rw [hz]
  have hp0 : (p : GaussMod (p ^ r)) ^ r = 0 := by
    rw [← Nat.cast_pow, ← ofZMod_natCast]
    simp [ZMod.natCast_self]
  rw [hp0, zero_mul]
  rfl

private theorem hpow_sub_one_expand {q : ℕ} (α : GaussMod q) (k : ℕ) :
    hpow (expMode α - hone) k =
      fun n => ∑ m ∈ Finset.range (k + 1),
        ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) * expMode ((m : GaussMod q) * α) n := by
  induction k with
  | zero =>
    funext n
    simp [hpow, expMode_zero]
  | succ k ih =>
    rw [hpow_succ, ih, hmul_sub, hmul_hone]
    funext n
    have hmul_sum : ∀ (f : ℕ → Hur q) (s : Finset ℕ) (b : Hur q),
        hmul (fun n => ∑ m ∈ s, f m n) b n = ∑ m ∈ s, hmul (f m) b n := by
      intro f s b
      dsimp only [hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    dsimp only [Pi.sub_apply]
    rw [hmul_sum _ (Finset.range (k + 1)) (expMode α)]
    have hterm : ∀ m,
        hmul (fun n => ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) *
            expMode ((m : GaussMod q) * α) n) (expMode α) n =
        ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) *
            expMode (((m + 1 : ℕ) : GaussMod q) * α) n := by
      intro m
      rw [smul_hmul, expMode_hmul]
      have hadd : (m : GaussMod q) * α + α = ((m + 1 : ℕ) : GaussMod q) * α := by
        push_cast; ring
      rw [hadd]
    simp_rw [hterm]
    rw [Finset.sum_range_succ' (fun m =>
      ((-1 : GaussMod q) ^ (k + 1 - m) * ((k + 1).choose m : GaussMod q)) *
        expMode ((m : GaussMod q) * α) n)]
    rw [Finset.sum_range_succ (fun m =>
      ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) *
        expMode (((m + 1 : ℕ) : GaussMod q) * α) n)]
    rw [Finset.sum_range_succ' (fun m =>
      ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) *
        expMode ((m : GaussMod q) * α) n)]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_self, Nat.cast_one,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_zero, zero_mul]
    rw [sub_eq_add_neg, add_assoc]
    have hneg_sum : -(∑ x ∈ Finset.range k,
        ((-1 : GaussMod q) ^ (k - (x + 1)) * (k.choose (x + 1) : GaussMod q)) *
          expMode (((x + 1 : ℕ) : GaussMod q) * α) n +
        (-1 : GaussMod q) ^ k * expMode 0 n) =
      ∑ x ∈ Finset.range k,
        -((-1 : GaussMod q) ^ (k - (x + 1)) * (k.choose (x + 1) : GaussMod q)) *
          expMode (((x + 1 : ℕ) : GaussMod q) * α) n +
      (-1 : GaussMod q) ^ (k + 1) * expMode 0 n := by
      rw [neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by ring
      · rw [pow_succ]; ring
    rw [hneg_sum]
    rw [Finset.sum_range_succ (fun m =>
      ((-1 : GaussMod q) ^ (k + 1 - (m + 1)) * ((k + 1).choose (m + 1) : GaussMod q)) *
        expMode (((m + 1 : ℕ) : GaussMod q) * α) n)]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
    have hcomb : ∑ x ∈ Finset.range k,
        ((-1 : GaussMod q) ^ (k - x) * (k.choose x : GaussMod q)) *
          expMode (((x + 1 : ℕ) : GaussMod q) * α) n +
      ∑ x ∈ Finset.range k,
        -((-1 : GaussMod q) ^ (k - (x + 1)) * (k.choose (x + 1) : GaussMod q)) *
          expMode (((x + 1 : ℕ) : GaussMod q) * α) n =
      ∑ x ∈ Finset.range k,
        ((-1 : GaussMod q) ^ (k + 1 - (x + 1)) * ((k + 1).choose (x + 1) : GaussMod q)) *
          expMode (((x + 1 : ℕ) : GaussMod q) * α) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have hsub1 : k + 1 - (x + 1) = k - x := by omega
      have hsub2 : k - x = (k - (x + 1)) + 1 := by omega
      have hch : ((k + 1).choose (x + 1) : GaussMod q) =
          (k.choose x : GaussMod q) + (k.choose (x + 1) : GaussMod q) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → GaussMod q) (Nat.choose_succ_succ k x)
      rw [hsub1, hch, hsub2, pow_succ]
      ring
    -- rearrange sums
    have hrearr : ∀ A B C D : GaussMod q, A + (B + (C + D)) = ((A + C) + B) + D := by
      intros; ring
    rw [hrearr, hcomb]

end Hur

open GaussMod Hur

/-! ## Part 4: Algebraic frequency decomposition and proof of `H1` -/

private theorem zigzag_hurwitz_identity {p r : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    let q := p ^ r
    let E : Hur q := fun n => (zigzag n : GaussMod q)
    hmul (expMode iG - (fun n => iG * hone n))
      (E + (fun n => iG * hone n)) =
    fun n => (2 : GaussMod q) * hone n := by
  intro q E
  have h2unit : IsUnit (2 : GaussMod q) := by
    have hcop : Nat.Coprime 2 q := by
      refine Nat.Coprime.pow_right r ?_
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    have hzu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
    have hmap := hzu.map ofZMod
    simpa [map_ofNat] using hmap
  have hDE : (fun n => (2 : GaussMod q) * hD E n) = hmul E E + hone := by
    funext n
    cases n with
    | zero =>
      simp [hD, hmul, hone, E, zigzag_zero, zigzag_one]
      norm_num
    | succ n =>
      dsimp only [hD, hmul, hone, Pi.add_apply, E]
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      have hrec : 2 * zigzag (n + 1 + 1) =
          ∑ k ∈ Finset.range (n + 1 + 1),
            (n + 1).choose k * zigzag k * zigzag (n + 1 - k) :=
        zigzag_recurrence (Nat.succ_pos n)
      have hcast : ((2 * zigzag (n + 1 + 1) : ℕ) : GaussMod q) =
          ((∑ k ∈ Finset.range (n + 1 + 1),
              (n + 1).choose k * zigzag k * zigzag (n + 1 - k) : ℕ) : GaussMod q) :=
        congrArg (Nat.cast : ℕ → GaussMod q) hrec
      simpa [Nat.cast_mul, Nat.cast_sum] using hcast
  let G : Hur q := E + fun n => iG * hone n
  let A : Hur q := expMode iG - fun n => iG * hone n
  let H : Hur q := hmul A G - fun n => (2 : GaussMod q) * hone n
  have hDG : (fun n => (2 : GaussMod q) * hD G n) =
      hmul G G - fun n => (2 * iG) * G n := by
    funext n
    have h1 : hD G n = hD E n := by
      dsimp only [G, hD, Pi.add_apply]
      have : (hone (q := q)) (n + 1) = 0 := by simp [hone]
      simp [this]
    rw [h1]
    have hDE_n := congrFun hDE n
    dsimp only [Pi.add_apply] at hDE_n
    rw [hDE_n]
    have hGG : hmul G G =
        hmul E E + (fun m => (2 * iG) * E m) - hone := by
      dsimp only [G]
      rw [add_hmul, hmul_add, hmul_add,
          smul_hmul, hmul_smul, smul_hmul, hmul_smul, hone_hmul, hmul_hone, hone_hmul]
      funext m
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have hsq : (iG : GaussMod q) * iG = -1 := by
        rw [← sq, iG_sq]
      calc hmul E E m + iG * E m +
            (iG * E m + iG * (iG * hone m))
          = hmul E E m + (2 * iG) * E m +
              (iG * iG) * hone m := by ring
        _ = hmul E E m + (2 * iG) * E m - hone m := by rw [hsq]; ring
    have hGG_n := congrFun hGG n
    dsimp only [Pi.add_apply, Pi.sub_apply] at hGG_n
    dsimp only [Pi.sub_apply]
    rw [hGG_n]
    dsimp only [G, Pi.add_apply]
    have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
    calc hmul E E n + hone n
        = hmul E E n + 2 * iG * E n - hone n -
            (2 * iG * E n + 2 * (iG * iG) * hone n) := by
          rw [hsq]; ring
      _ = hmul E E n + 2 * iG * E n - hone n -
            2 * iG * (E n + iG * hone n) := by ring
  have hDH : (fun n => (2 : GaussMod q) * hD H n) = hmul G H := by
    funext n
    have hDH_eq : hD H n = hD (hmul A G) n := by
      dsimp only [H, hD, Pi.sub_apply]
      have : (hone (q := q)) (n + 1) = 0 := by simp [hone]
      simp [this]
    rw [hDH_eq, hD_hmul]
    have hDA : hD A = fun m => iG * expMode iG m := by
      funext m
      dsimp only [A, hD, Pi.sub_apply]
      have : (hone (q := q)) (m + 1) = 0 := by simp [hone]
      simp [this, expMode, pow_succ']
    dsimp only [Pi.add_apply]
    rw [hDA, mul_add]
    have h1 : (2 : GaussMod q) * hmul A (hD G) n =
        hmul A (fun m => (2 : GaussMod q) * hD G m) n := by
      rw [hmul_smul]
    rw [h1, hDG, hmul_sub, hmul_smul]
    dsimp only [Pi.sub_apply]
    have h2 : (2 : GaussMod q) * hmul (fun m => iG * expMode iG m) G n =
        (2 * iG) * hmul (expMode iG) G n := by
      rw [smul_hmul]; ring
    rw [h2]
    have hAexp : hmul (expMode iG) G =
        hmul A G + fun m => iG * G m := by
      have : expMode iG = A + fun m => iG * hone m := by
        funext m; simp [A]
      rw [this, add_hmul, smul_hmul, hone_hmul]
    have hAexp_n := congrFun hAexp n
    dsimp only [Pi.add_apply] at hAexp_n
    rw [hAexp_n]
    have hGH : hmul G H n = hmul A (hmul G G) n - (2 : GaussMod q) * G n := by
      dsimp only [H]
      rw [hmul_sub, hmul_smul, hmul_hone, hmul_comm G (hmul A G),
          hmul_assoc]
      rfl
    rw [hGH]
    have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
    calc 2 * iG * (hmul A G n + iG * G n) +
          (hmul A (hmul G G) n - 2 * iG * hmul A G n)
        = hmul A (hmul G G) n + 2 * (iG * iG) * G n := by ring
      _ = hmul A (hmul G G) n - 2 * G n := by rw [hsq]; ring
  have hH0 : H 0 = 0 := by
    have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
    have hval : H 0 = (1 - iG) * (1 + iG) - 2 := by
      simp [H, A, G, hmul, expMode, hone, E, zigzag_zero]
    rw [hval]
    calc (1 - iG) * (1 + iG) - 2
        = 1 - iG * iG - 2 := by ring
      _ = 0 := by rw [hsq]; ring
  have hHzero : ∀ n, H n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hH0
      | succ m =>
        have hstep := congrFun hDH m
        have hsum0 : hmul G H m = 0 := by
          dsimp only [hmul]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : m - k < m + 1 := by
            have := Finset.mem_range.mp hk; omega
          rw [ih (m - k) hkm, mul_zero]
        rw [hsum0] at hstep
        dsimp only [hD] at hstep
        exact h2unit.mul_right_eq_zero.mp hstep
  funext n
  have := hHzero n
  dsimp only [H, Pi.sub_apply] at this
  exact sub_eq_zero.mp this

private theorem H1_proof : OMA.R_arxiv_2608_27058_R1.H1 := by
  intro p r t hp hodd htr hpre
  have hrpos : 0 < r := by omega
  have hqpos : 0 < p ^ r := pow_pos hp.pos r
  have : NeZero (p ^ r) := ⟨Nat.ne_of_gt hqpos⟩
  let q := p ^ r
  let E : Hur q := fun n => (zigzag n : GaussMod q)
  have h2unit : IsUnit (2 : GaussMod q) := by
    have hcop : Nat.Coprime 2 q := by
      refine Nat.Coprime.pow_right r ?_
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
    have hzu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
    have hmap := hzu.map ofZMod
    simpa [map_ofNat] using hmap
  obtain ⟨u2, hu2⟩ := h2unit
  let inv2 : GaussMod q := ↑u2⁻¹
  have hinv2 : inv2 * 2 = 1 := by
    change (↑u2⁻¹ : GaussMod q) * 2 = 1
    rw [← hu2, Units.inv_mul]
  let ε : GaussMod q := if p % 4 = 1 then 1 else -1
  have hpmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2ndvd : ¬ 2 ∣ p := fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    omega
  have hε_sq : ε * ε = 1 := by
    rcases hpmod4 with h | h <;> simp [ε, h]
  have hi_pow_pred : (iG : GaussMod q) ^ (p - 1) = ε := by
    rcases hpmod4 with h1 | h3
    · have hdecomp : p - 1 = 4 * (p / 4) := by omega
      rw [hdecomp, pow_mul, iG_pow_four, one_pow]
      simp [ε, h1]
    · have hdecomp : p - 1 = 4 * (p / 4) + 2 := by omega
      rw [hdecomp, pow_add, pow_mul, iG_pow_four, one_pow, one_mul, iG_sq]
      simp [ε, h3]
  have hi_pow : (iG : GaussMod q) ^ p = ε * iG := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1]
    rw [pow_succ, hi_pow_pred]
  -- Core identity: (exp(i z) - i) ⋆ (E + i) = 2
  have hcore := zigzag_hurwitz_identity (r := r) hp hodd
  -- Multiply by ∑_{j=0}^{p-1} i^{p-1-j} exp(i j z):
  let S_all : Hur q := fun n =>
    ∑ j ∈ Finset.range p, iG ^ (p - 1 - j) * expMode ((j : GaussMod q) * iG) n
  have htele : hmul (expMode iG - fun n => iG * hone n) S_all =
      expMode ((p : GaussMod q) * iG) - fun n => iG ^ p * hone n := by
    funext n
    have hhmul_sum : ∀ (a : Hur q) (f : ℕ → Hur q) (s : Finset ℕ),
        hmul a (fun m => ∑ j ∈ s, f j m) n = ∑ j ∈ s, hmul a (f j) n := by
      intro a f s
      dsimp only [hmul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hhmul_sum]
    have hterm : ∀ j, j < p →
        hmul (expMode iG - fun m => iG * hone m)
          (fun m => iG ^ (p - 1 - j) * expMode ((j : GaussMod q) * iG) m) n =
        iG ^ (p - 1 - j) * expMode (((j + 1 : ℕ) : GaussMod q) * iG) n -
        iG ^ (p - j) * expMode ((j : GaussMod q) * iG) n := by
      intro j hj
      rw [hmul_smul, sub_hmul, expMode_hmul, smul_hmul, hone_hmul]
      dsimp only [Pi.sub_apply]
      have hadd : iG + (j : GaussMod q) * iG =
          ((j + 1 : ℕ) : GaussMod q) * iG := by push_cast; ring
      have hexp : p - j = (p - 1 - j) + 1 := by omega
      rw [hadd, hexp, pow_succ]
      ring
    rw [Finset.sum_congr rfl (fun j hj => hterm j (Finset.mem_range.mp hj))]
    -- Telescope sum
    have htel : ∀ m, m ≤ p →
        ∑ j ∈ Finset.range m,
          (iG ^ (p - 1 - j) * expMode (((j + 1 : ℕ) : GaussMod q) * iG) n -
           iG ^ (p - j) * expMode ((j : GaussMod q) * iG) n) =
        iG ^ (p - m) * expMode ((m : GaussMod q) * iG) n -
        iG ^ p * expMode 0 n := by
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
    simp [expMode_zero]
  have hleft : hmul (expMode ((p : GaussMod q) * iG) -
        fun n => iG ^ p * hone n)
      (E + fun n => iG * hone n) =
      fun n => (2 : GaussMod q) * S_all n := by
    rw [← htele, hmul_comm _ S_all, hmul_assoc, hcore, hmul_smul, hmul_hone]
  -- Scaled identity for the nilpotent part ε • scale (ε * p) E
  let N : Hur q := fun n => ε * scale (ε * (p : GaussMod q)) E n
  have hnil : hmul (expMode ((p : GaussMod q) * iG) -
        fun n => iG ^ p * hone n)
      (N + fun n => iG * hone n) =
      fun n => (2 * ε) * hone n := by
    have hsc := congrArg (scale (ε * (p : GaussMod q))) hcore
    rw [scale_hmul] at hsc
    have hsc_lhs1 : scale (ε * (p : GaussMod q))
        (expMode iG - fun n => iG * hone n) =
        expMode (ε * (p : GaussMod q) * iG) - fun n => iG * hone n := by
      funext n
      cases n <;> simp [scale, expMode, hone, mul_pow]
    have hsc_lhs2 : scale (ε * (p : GaussMod q))
        (E + fun n => iG * hone n) =
        scale (ε * (p : GaussMod q)) E + fun n => iG * hone n := by
      funext n
      cases n <;> simp [scale, hone]
    have hsc_rhs : scale (ε * (p : GaussMod q)) (fun n => (2 : GaussMod q) * hone n) =
        fun n => (2 : GaussMod q) * hone n := by
      funext n
      cases n <;> simp [scale, hone]
    rw [hsc_lhs1, hsc_lhs2, hsc_rhs] at hsc
    rcases hpmod4 with h1 | h3
    · have hε1 : ε = 1 := by simp [ε, h1]
      have hN : N = scale (ε * (p : GaussMod q)) E := by
        funext n; simp [N, hε1]
      rw [hN, hi_pow]
      simpa [hε1] using hsc
    · have hεm : ε = -1 := by simp [ε, h3]
      have hN : N = fun n => -scale (ε * (p : GaussMod q)) E n := by
        funext n; simp [N, hεm]
      have hmul_i : hmul (fun n => iG * expMode ((p : GaussMod q) * iG) n)
          (expMode (ε * (p : GaussMod q) * iG) - fun n => iG * hone n) =
          expMode ((p : GaussMod q) * iG) - fun n => iG ^ p * hone n := by
        rw [smul_hmul, hmul_sub, expMode_hmul, hmul_smul, hmul_hone, hi_pow]
        funext n
        dsimp only [Pi.sub_apply]
        have hzero : (p : GaussMod q) * iG + ε * (p : GaussMod q) * iG = 0 := by
          rw [hεm]; ring
        rw [hzero, expMode_zero]
        have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
        rw [hεm]
        calc iG * (hone n - iG * expMode ((p : GaussMod q) * iG) n)
            = iG * hone n - (iG * iG) * expMode ((p : GaussMod q) * iG) n := by ring
          _ = expMode ((p : GaussMod q) * iG) n - (-1 * iG) * hone n := by rw [hsq]; ring
      have hstep : hmul (expMode ((p : GaussMod q) * iG) -
            fun n => iG ^ p * hone n)
          (scale (ε * (p : GaussMod q)) E + fun n => iG * hone n) =
          fun n => (2 * iG) * expMode ((p : GaussMod q) * iG) n := by
        rw [← hmul_i, hmul_assoc, hsc, hmul_smul, hmul_hone]
        funext n; ring
      have hdiff : N + (fun n => iG * hone n) =
          (fun n => (2 * iG) * hone n) -
          (scale (ε * (p : GaussMod q)) E + fun n => iG * hone n) := by
        funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hN]; ring
      rw [hdiff, hmul_sub, hstep, hmul_smul, hmul_hone, hi_pow]
      funext n
      dsimp only [Pi.sub_apply]
      have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
      rw [hεm]
      calc 2 * iG * (expMode ((p : GaussMod q) * iG) n -
              (-1 * iG) * hone n) -
            2 * iG * expMode ((p : GaussMod q) * iG) n
          = 2 * (iG * iG) * hone n := by ring
        _ = 2 * (-1) * hone n := by rw [hsq]
  -- Subtract: (exp(i p z) - i^p) ⋆ (E - N) = 2 * S_unit
  let S_unit : Hur q := fun n =>
    ∑ j ∈ Finset.Ico 1 p,
      iG ^ (p - 1 - j) * expMode ((j : GaussMod q) * iG) n
  have hS_split : S_all = (fun n => ε * hone n) + S_unit := by
    funext n
    dsimp only [S_all, S_unit, Pi.add_apply]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp [hi_pow_pred, expMode_zero]
  have hsub_eq : hmul (expMode ((p : GaussMod q) * iG) -
        fun n => iG ^ p * hone n) (E - N) =
      fun n => (2 : GaussMod q) * S_unit n := by
    have hEN : E - N = (E + fun n => iG * hone n) -
        (N + fun n => iG * hone n) := by
      funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hEN, hmul_sub, hleft, hnil, hS_split]
    funext n; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  -- Explicit inverse of (exp(i p z) - i^p) using nilpotency of v = exp(i p z) - 1
  let c0 : GaussMod q := inv2 * (1 + ε * iG)
  have hc0 : c0 * (1 - ε * iG) = 1 := by
    dsimp only [c0]
    have hsq : (iG : GaussMod q) * iG = -1 := by rw [← sq, iG_sq]
    calc inv2 * (1 + ε * iG) * (1 - ε * iG)
        = inv2 * (1 - (ε * ε) * (iG * iG)) := by ring
      _ = inv2 * 2 := by rw [hε_sq, hsq]; ring
      _ = 1 := hinv2
  let v : Hur q := expMode ((p : GaussMod q) * iG) - hone
  let invD : Hur q := fun n =>
    ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * hpow v k n
  have hinvD : hmul invD
      (expMode ((p : GaussMod q) * iG) - fun n => iG ^ p * hone n) =
      hone := by
    have hD_decomp : expMode ((p : GaussMod q) * iG) -
        (fun n => iG ^ p * hone n) =
        (fun n => (1 - ε * iG) * hone n) + v := by
      funext n; dsimp only [v, Pi.add_apply, Pi.sub_apply]; rw [hi_pow]; ring
    rw [hD_decomp, hmul_add]
    have hhmul_sum : ∀ (f : ℕ → Hur q) (s : Finset ℕ) (b : Hur q),
        hmul (fun n => ∑ k ∈ s, f k n) b = fun n => ∑ k ∈ s, hmul (f k) b n := by
      intro f s b
      funext n
      dsimp only [hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hhmul_sum, hhmul_sum]
    funext n
    dsimp only [Pi.add_apply]
    have h1 : ∑ k ∈ Finset.range r,
        hmul (fun m => (c0 * (-c0) ^ k) * hpow v k m)
          (fun m => (1 - ε * iG) * hone m) n =
        ∑ k ∈ Finset.range r, (-c0) ^ k * hpow v k n := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_hmul, hmul_smul, hmul_hone]
      calc c0 * (-c0) ^ k * ((1 - ε * iG) * hpow v k n)
          = (c0 * (1 - ε * iG)) * (-c0) ^ k * hpow v k n := by ring
        _ = (-c0) ^ k * hpow v k n := by rw [hc0, one_mul]
    have h2 : ∑ k ∈ Finset.range r,
        hmul (fun m => (c0 * (-c0) ^ k) * hpow v k m) v n =
        ∑ k ∈ Finset.range r, -((-c0) ^ (k + 1) * hpow v (k + 1) n) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_hmul, ← hpow_succ, pow_succ]
      ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    -- Telescope: ∑_{k=0}^{r-1} (a_k - a_{k+1}) = a_0 - a_r
    have htel : ∀ m, ∑ k ∈ Finset.range m,
        ((-c0) ^ k * hpow v k n + -((-c0) ^ (k + 1) * hpow v (k + 1) n)) =
        hone n - (-c0) ^ m * hpow v m n := by
      intro m
      induction m with
      | zero => simp [hpow]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel r]
    have hvr : hpow v r n = 0 := by
      have hv_comm : v = expMode (iG * (p : GaussMod q)) - hone := by
        dsimp only [v]; rw [mul_comm]
      rw [hv_comm, hpow_expMode_sub_one_eq_zero]
      rfl
    rw [hvr, mul_zero, sub_zero]
  -- Therefore U := E - N = invD ⋆ (2 * S_unit)
  let U : Hur q := E - N
  have hU_eq : U = hmul invD (fun n => (2 : GaussMod q) * S_unit n) := by
    calc U = hmul hone U := (hone_hmul U).symm
      _ = hmul (hmul invD (expMode ((p : GaussMod q) * iG) -
            fun n => iG ^ p * hone n)) U := by rw [hinvD]
      _ = hmul invD (hmul (expMode ((p : GaussMod q) * iG) -
            fun n => iG ^ p * hone n) U) := hmul_assoc _ _ _
      _ = hmul invD (fun n => (2 : GaussMod q) * S_unit n) := by rw [hsub_eq]
  -- Show U is purely periodic with period Q = Fintype.card (GaussMod q)ˣ > 0
  let Q : ℕ := Fintype.card (GaussMod q)ˣ
  have hQpos : 0 < Q := Fintype.card_pos
  have hunit_per : ∀ (α : GaussMod q), IsUnit α → ∀ n, expMode α (n + Q) = expMode α n := by
    intro α hα n
    obtain ⟨u, rfl⟩ := hα
    dsimp only [expMode]
    rw [pow_add]
    have huQ : (u : GaussMod q) ^ Q = 1 := by
      have hcard : u ^ Q = 1 := pow_card_eq_one
      rw [← Units.val_pow_eq_pow_val, hcard]
      rfl
    rw [huQ, mul_one]
  have hU_per : ∀ n, U (n + Q) = U n := by
    intro n
    rw [hU_eq, hmul_smul]
    apply congrArg (fun x => (2 : GaussMod q) * x)
    -- Expand invD ⋆ S_unit into linear combination of unit expModes
    have hhmul_sumL : ∀ (f : ℕ → Hur q) (s : Finset ℕ) (b : Hur q) (m : ℕ),
        hmul (fun x => ∑ k ∈ s, f k x) b m = ∑ k ∈ s, hmul (f k) b m := by
      intro f s b m
      dsimp only [hmul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hhmul_sumR : ∀ (a : Hur q) (f : ℕ → Hur q) (s : Finset ℕ) (m : ℕ),
        hmul a (fun x => ∑ j ∈ s, f j x) m = ∑ j ∈ s, hmul a (f j) m := by
      intro a f s m
      dsimp only [hmul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    change hmul (fun x => ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * hpow v k x) S_unit (n + Q) =
      hmul (fun x => ∑ k ∈ Finset.range r, (c0 * (-c0) ^ k) * hpow v k x) S_unit n
    rw [hhmul_sumL, hhmul_sumL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_hmul]
    apply congrArg (fun x => (c0 * (-c0) ^ k) * x)
    rw [hpow_sub_one_expand ((p : GaussMod q) * iG) k]
    rw [hhmul_sumL, hhmul_sumL]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_hmul]
    apply congrArg (fun x => ((-1 : GaussMod q) ^ (k - m) * (k.choose m : GaussMod q)) * x)
    change hmul (expMode ((m : GaussMod q) * ((p : GaussMod q) * iG)))
      (fun x => ∑ j ∈ Finset.Ico 1 p, iG ^ (p - 1 - j) * expMode ((j : GaussMod q) * iG) x) (n + Q) =
      hmul (expMode ((m : GaussMod q) * ((p : GaussMod q) * iG)))
      (fun x => ∑ j ∈ Finset.Ico 1 p, iG ^ (p - 1 - j) * expMode ((j : GaussMod q) * iG) x) n
    rw [hhmul_sumR, hhmul_sumR]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmul_smul, expMode_hmul]
    apply congrArg (fun x => iG ^ (p - 1 - j) * x)
    have hj_bounds := Finset.mem_Ico.mp hj
    have hcop_jm : Nat.Coprime (m * p + j) q := by
      refine Nat.Coprime.pow_right r ?_
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hdvdj : p ∣ j := (Nat.dvd_add_right (dvd_mul_left p m)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hdvdj
      omega
    have hunit_jm : IsUnit ((m * p + j : ℕ) : GaussMod q) := by
      have hzu : IsUnit ((m * p + j : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime (m * p + j) q).mpr hcop_jm
      simpa [ofZMod_natCast] using hzu.map ofZMod
    have hfreq_eq : (m : GaussMod q) * ((p : GaussMod q) * iG) +
        (j : GaussMod q) * iG =
        ((m * p + j : ℕ) : GaussMod q) * iG := by
      push_cast; ring
    rw [hfreq_eq]
    exact hunit_per _ (hunit_jm.mul isUnit_iG) n
  -- For n ≥ r, N n = 0 so E n = U n
  have hN_zero : ∀ n, r ≤ n → N n = 0 := by
    intro n hnr
    dsimp only [N, scale]
    rw [mul_pow]
    have hp0 : (p : GaussMod q) ^ n = 0 := by
      rw [← Nat.cast_pow, ← ofZMod_natCast]
      have hdvd : q ∣ p ^ n := pow_dvd_pow p hnr
      simp [(ZMod.natCast_eq_zero_iff (p ^ n) q).mpr hdvd]
    rw [hp0, mul_zero, zero_mul, mul_zero]
  have hE_eq_U : ∀ n, r ≤ n → E n = U n := by
    intro n hnr
    have hUdef : U n = E n - N n := rfl
    rw [hUdef, hN_zero n hnr, sub_zero]
  -- Therefore E is eventually periodic from r with period Q
  let S_per : Set ℕ := {s : ℕ | ∃ P, 0 < P ∧ ∀ n, s ≤ n → zigzag (n + P) ≡ zigzag n [MOD q]}
  have hr_mem : r ∈ S_per := by
    refine ⟨Q, hQpos, fun n hnr => ?_⟩
    have hEq : E (n + Q) = E n := by
      rw [hE_eq_U (n + Q) (by omega), hU_per n, ← hE_eq_U n hnr]
    have hre := congrArg re hEq
    dsimp only [E] at hre
    rw [natCast_re, natCast_re] at hre
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mp hre
  -- By preperiod (p^r) ≤ t, E is periodic from t with some period P > 0
  have hpre_mem : preperiod q ∈ S_per := Nat.sInf_mem ⟨r, hr_mem⟩
  obtain ⟨P, hPpos, hPper⟩ := hpre_mem
  have hPper_t : ∀ n, t ≤ n → zigzag (n + P) ≡ zigzag n [MOD q] :=
    fun n hn => hPper n (le_trans hpre hn)
  have hPper_mul : ∀ k, zigzag (t + k * P) ≡ zigzag t [MOD q] := by
    intro k
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (hPper_t (t + k * P) (by omega)).trans ih
  have hU_per_mul : ∀ m n, U (n + m * Q) = U n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [Nat.succ_mul, ← Nat.add_assoc, hU_per, ih]
  -- Evaluate at t + (r * Q) * P
  let K := r * Q
  have hKge : r ≤ t + K * P := by
    have h1 : 1 ≤ Q * P := Nat.mul_pos hQpos hPpos
    have h2 : r ≤ r * (Q * P) := Nat.le_mul_of_pos_right r h1
    dsimp only [K]
    nlinarith
  have hEt_eq_EtKP : E (t + K * P) = E t := by
    have hmod := hPper_mul K
    have hz : (zigzag (t + K * P) : ZMod q) = (zigzag t : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff _ _ q).mpr hmod
    dsimp only [E]
    rw [← ofZMod_natCast, ← ofZMod_natCast, hz]
  have hEtKP_eq_Ut : E (t + K * P) = U t := by
    rw [hE_eq_U (t + K * P) hKge]
    have hcomm : t + K * P = t + (r * P) * Q := by dsimp only [K]; ring
    rw [hcomm, hU_per_mul]
  have hNt_zero : N t = 0 := by
    have hUdef : U t = E t - N t := rfl
    have hEq : E t = E t - N t := by rw [← hUdef, ← hEtKP_eq_Ut, hEt_eq_EtKP]
    exact sub_eq_self.mp hEq.symm
  -- Extract p^(r - t) ∣ zigzag t from N t = 0
  have hptE_zero : (p : GaussMod q) ^ t * (zigzag t : GaussMod q) = 0 := by
    dsimp only [N, scale, E] at hNt_zero
    rw [mul_pow] at hNt_zero
    have hεu : IsUnit ε := ⟨⟨ε, ε, hε_sq, hε_sq⟩, rfl⟩
    have hunit_fac : IsUnit (ε * ε ^ t) := hεu.mul (hεu.pow t)
    have hrearr : (ε * ε ^ t) * ((p : GaussMod q) ^ t * (zigzag t : GaussMod q)) = 0 := by
      calc (ε * ε ^ t) * ((p : GaussMod q) ^ t * (zigzag t : GaussMod q))
          = ε * (ε ^ t * (p : GaussMod q) ^ t * (zigzag t : GaussMod q)) := by ring
        _ = 0 := hNt_zero
    exact hunit_fac.mul_right_eq_zero.mp hrearr
  have hre0 : ((p : GaussMod q) ^ t * (zigzag t : GaussMod q)).re = 0 := by
    have h := congrArg re hptE_zero
    exact h
  have hcast : ((p ^ t * zigzag t : ℕ) : GaussMod q).re = 0 := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hre0
  rw [natCast_re] at hcast
  have hdvd : p ^ r ∣ p ^ t * zigzag t := (ZMod.natCast_eq_zero_iff (p ^ t * zigzag t) (p ^ r)).mp hcast
  have hsplit : p ^ r = p ^ t * p ^ (r - t) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt htr)]
  rw [hsplit] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero t hp.ne_zero)).mp hdvd

end Arxiv260827058H1

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1.H1 :=
  Arxiv260827058H1.H1_proof
