import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1

open Finset
open OMA.S_arxiv_2608_27058
open scoped BigOperators

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1

/-!
# Mod-`p` Hurwitz periodicity, André recurrence, and small-prime / non-consecutive-zero closure

We prove from first principles:
1. **André's combinatorial recurrence** for `zigzag`:
   `2 * zigzag (n + 1) = ∑ k ∈ range (n + 1), n.choose k * zigzag k * zigzag (n - k)` for `n ≥ 1`.
2. **Mod-`p` periodicity via Hurwitz series over `(ZMod p)[i]`**:
   For every odd prime `p` and every `n ≥ 1`, `zigzag (n + lcm (p - 1) 4) ≡ zigzag n [MOD p]`.
   In characteristic `p`, `(exp(ix) - 1)^p = 0` identically in the Hurwitz ring, expressing
   `zigzag n mod p` as a finite linear combination of `(k * i)^n` (`0 ≤ k < p`), which is
   periodic of period `lcm (p - 1) 4` by Fermat's Little Theorem and `i^4 = 1`.
3. **General non-consecutive-zero discharge**: every odd prime `p ≥ 5` having no even index
   `a ∈ [1, lcm (p - 1) 4]` with `p ∣ zigzag a ∧ p ∣ zigzag (a + 1)` automatically satisfies the
   secant-to-tangent `p^2`-separation bound throughout the entire mod-`p^3` window.
4. **Certified mod-`p` recurrence check for all 11 primes `5 ≤ p < 43`**:
   `p ∈ {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}` all have no even-index consecutive mod-`p`
   zeros, discharging every prime `< 43` completely.

This reduces `R1.H3.R1.H1.R1.H2` to the first simultaneous-zero prime `p = 43` (`H1`) and primes
`p ≥ 47` that admit a consecutive even-odd mod-`p` zero pair in the first mod-`p` period (`H2`).
-/

section CombinatorialRecurrence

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

private theorem card_downUp_eq_zigzag (n : ℕ) :
    (Finset.univ.filter (@IsDownUp n)).card = zigzag n := by
  classical
  change (Finset.univ.filter (@IsDownUp n)).card = (Finset.univ.filter (@IsUpDown n)).card
  refine Finset.card_bij (fun σ _ => σ.trans Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i j hij
    have hne : σ i ≠ σ j := fun h => by have := σ.injective h; omega
    have hlt : Fin.rev (σ i) < Fin.rev (σ j) ↔ σ j < σ i := Fin.rev_lt_rev
    have hnot : σ j < σ i ↔ ¬ σ i < σ j :=
      ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    change Fin.rev (σ i) < Fin.rev (σ j) ↔ Even i.val
    rw [hlt, hnot, hσ i j hij, not_not]
  · intro σ₁ _ σ₂ _ h
    refine Equiv.ext fun i => ?_
    have hi := congrArg (fun τ : Equiv.Perm (Fin n) => Fin.rev (τ i)) h
    simpa [Equiv.trans_apply, Fin.revPerm_apply] using hi
  · intro τ hτ
    refine ⟨τ.trans Fin.revPerm, ?_, by ext i; simp [Equiv.trans_apply, Fin.revPerm_apply]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i j hij
    have hne : τ i ≠ τ j := fun h => by have := τ.injective h; omega
    have hlt : Fin.rev (τ i) < Fin.rev (τ j) ↔ τ j < τ i := Fin.rev_lt_rev
    have hnot : τ j < τ i ↔ ¬ τ i < τ j :=
      ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    change Fin.rev (τ i) < Fin.rev (τ j) ↔ ¬ Even i.val
    rw [hlt, hnot, hτ i j hij]

private theorem card_alt_eq_two_mul_zigzag {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (@IsAlt (n + 1))).card = 2 * zigzag (n + 1) := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (@IsUpDown (n + 1)))
      (Finset.univ.filter (@IsDownUp (n + 1))) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h01 := (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
    exact (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mp h01 ⟨0, rfl⟩
  have hunion : Finset.univ.filter (@IsAlt (n + 1)) =
      Finset.univ.filter (@IsUpDown (n + 1)) ∪ Finset.univ.filter (@IsDownUp (n + 1)) := by
    ext σ; simp [IsAlt]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_downUp_eq_zigzag, two_mul]
  rfl

private theorem isAlt_iff_parity_at_max {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) (hk : σ k = Fin.last n) :
    IsAlt σ ↔ ∀ i j : Fin (n + 1), j.val = i.val + 1 → (σ i < σ j ↔ (Even i.val ↔ Odd k.val)) := by
  constructor
  · rintro (hup | hdn)
    · have hodd : Odd k.val := by
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          have h01 := (hup ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
          rw [← hk_eq, hk] at h01
          exact (not_lt.mpr (Fin.le_last _) h01).elim
        · have hkm := hup ⟨k.val - 1, by omega⟩ k (by dsimp; omega)
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            refine lt_of_le_of_ne (Fin.le_last _) ?_
            intro heq
            have := σ.injective (heq.trans hk.symm)
            have : k.val - 1 = k.val := congrArg Fin.val this
            omega
          have hev : Even (k.val - 1) := hkm.mp hlt
          rcases hev with ⟨m, hm⟩
          exact ⟨m, by omega⟩
      intro i j hij
      simp only [hodd, iff_true]
      exact hup i j hij
    · have heven : Even k.val := by
        by_cases hk0 : k.val = 0
        · exact ⟨0, by omega⟩
        · have hkm := hdn ⟨k.val - 1, by omega⟩ k (by dsimp; omega)
          have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
            rw [hk]
            refine lt_of_le_of_ne (Fin.le_last _) ?_
            intro heq
            have := σ.injective (heq.trans hk.symm)
            have : k.val - 1 = k.val := congrArg Fin.val this
            omega
          have hnot : ¬ Even (k.val - 1) := hkm.mp hlt
          rcases Nat.even_or_odd (k.val - 1) with he | ⟨m, hm⟩
          · exact (hnot he).elim
          · exact ⟨m + 1, by omega⟩
      have hnotodd : ¬ Odd k.val := Nat.not_odd_iff_even.mpr heven
      intro i j hij
      simp only [hnotodd, iff_false]
      exact hdn i j hij
  · intro h
    rcases Nat.even_or_odd k.val with he | ho
    · right
      have hno : ¬ Odd k.val := Nat.not_odd_iff_even.mpr he
      intro i j hij
      simpa [hno] using h i j hij
    · left
      intro i j hij
      simpa [ho] using h i j hij

private theorem card_alt_at_pos {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n).card =
      n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
  classical
  let LHS := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n
  let Sets := (Finset.univ : Finset (Fin n)).powersetCard k.val
  let UL := Finset.univ.filter (@IsUpDown k.val)
  let UR := Finset.univ.filter (@IsUpDown (n - k.val))
  have hRHS : (Sets ×ˢ (UL ×ˢ UR)).card = n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    have hUL : UL.card = zigzag k.val := rfl
    have hUR : UR.card = zigzag (n - k.val) := rfl
    rw [hUL, hUR]
    ring
  rw [← hRHS]
  let build : ∀ (p : Finset (Fin n) × Equiv.Perm (Fin k.val) × Equiv.Perm (Fin (n - k.val))),
      p ∈ Sets ×ˢ (UL ×ˢ UR) → Equiv.Perm (Fin (n + 1)) := fun p hp => by
    rcases p with ⟨S, τL, τR⟩
    have hScard : S.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hSccard : Sᶜ.card = n - k.val := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    let eL : Fin k.val ≃o ↥S := S.orderIsoOfFin hScard
    let eR : Fin (n - k.val) ≃o ↥(Sᶜ : Finset (Fin n)) := Sᶜ.orderIsoOfFin hSccard
    let f : Fin (n + 1) → Fin (n + 1) := fun i =>
      if h1 : i.val < k.val then
        Fin.castSucc (eL (τL ⟨k.val - 1 - i.val, by omega⟩)).1
      else if h2 : i.val = k.val then
        Fin.last n
      else
        Fin.castSucc (eR (τR ⟨i.val - k.val - 1, by omega⟩)).1
    have hinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      by_cases hi1 : i.val < k.val
      · by_cases hj1 : j.val < k.val
        · rw [dif_pos hi1, dif_pos hj1] at hij
          have hval := Fin.castSucc_injective n hij
          have heq := τL.injective (eL.injective (Subtype.ext hval))
          have hv : k.val - 1 - i.val = k.val - 1 - j.val := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · by_cases hj2 : j.val = k.val
          · rw [dif_pos hi1, dif_neg hj1, dif_pos hj2] at hij
            exact (Fin.castSucc_ne_last _ hij).elim
          · rw [dif_pos hi1, dif_neg hj1, dif_neg hj2] at hij
            have hval := Fin.castSucc_injective n hij
            have hmemL : (eL (τL ⟨k.val - 1 - i.val, by omega⟩)).1 ∈ S := (eL _).2
            have hmemR : (eR (τR ⟨j.val - k.val - 1, by omega⟩)).1 ∈ Sᶜ := (eR _).2
            rw [hval] at hmemL
            exact (Finset.mem_compl.mp hmemR hmemL).elim
      · by_cases hi2 : i.val = k.val
        · by_cases hj1 : j.val < k.val
          · rw [dif_neg hi1, dif_pos hi2, dif_pos hj1] at hij
            exact (Fin.castSucc_ne_last _ hij.symm).elim
          · by_cases hj2 : j.val = k.val
            · exact Fin.ext (hi2.trans hj2.symm)
            · rw [dif_neg hi1, dif_pos hi2, dif_neg hj1, dif_neg hj2] at hij
              exact (Fin.castSucc_ne_last _ hij.symm).elim
        · by_cases hj1 : j.val < k.val
          · rw [dif_neg hi1, dif_neg hi2, dif_pos hj1] at hij
            have hval := Fin.castSucc_injective n hij
            have hmemL : (eL (τL ⟨k.val - 1 - j.val, by omega⟩)).1 ∈ S := (eL _).2
            have hmemR : (eR (τR ⟨i.val - k.val - 1, by omega⟩)).1 ∈ Sᶜ := (eR _).2
            rw [← hval] at hmemL
            exact (Finset.mem_compl.mp hmemR hmemL).elim
          · by_cases hj2 : j.val = k.val
            · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_pos hj2] at hij
              exact (Fin.castSucc_ne_last _ hij).elim
            · rw [dif_neg hi1, dif_neg hi2, dif_neg hj1, dif_neg hj2] at hij
              have hval := Fin.castSucc_injective n hij
              have heq := τR.injective (eR.injective (Subtype.ext hval))
              have hv : i.val - k.val - 1 = j.val - k.val - 1 := congrArg Fin.val heq
              exact Fin.ext (by omega)
    exact Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  symm
  refine Finset.card_bij build ?_ ?_ ?_
  · rintro ⟨S, τL, τR⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hScard : S.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hSccard : Sᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    have hτL : IsUpDown τL := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).2
    have hτR : IsUpDown τR := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).2
    have hbk : build (S, τL, τR) hp k = Fin.last n := by
      simp [build]
    refine ⟨(isAlt_iff_parity_at_max hn _ k hbk).mpr ?_, hbk⟩
    intro i j hij
    by_cases h1 : j.val < k.val
    · have hi1 : i.val < k.val := by omega
      have hstep : build (S, τL, τR) hp i < build (S, τL, τR) hp j ↔
          τL ⟨k.val - 1 - i.val, by omega⟩ < τL ⟨k.val - 1 - j.val, by omega⟩ := by
        simp only [build, Equiv.ofBijective_apply, hi1, h1, ↓reduceDIte, Fin.castSucc_lt_castSucc_iff]
        exact (S.orderIsoOfFin hScard).lt_iff_lt
      rw [hstep]
      have hne : τL ⟨k.val - 1 - i.val, by omega⟩ ≠ τL ⟨k.val - 1 - j.val, by omega⟩ := fun h => by
        have := congrArg Fin.val (τL.injective h); dsimp at this; omega
      have hflip : τL ⟨k.val - 1 - i.val, by omega⟩ < τL ⟨k.val - 1 - j.val, by omega⟩ ↔
          ¬ τL ⟨k.val - 1 - j.val, by omega⟩ < τL ⟨k.val - 1 - i.val, by omega⟩ :=
        ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne⟩
      rw [hflip, hτL ⟨k.val - 1 - j.val, by omega⟩ ⟨k.val - 1 - i.val, by omega⟩ (by dsimp; omega)]
      dsimp only
      constructor
      · intro hno
        rcases Nat.even_or_odd i.val with ⟨a, ha⟩ | ⟨a, ha⟩
        · have ho : Odd k.val := by
            rcases Nat.even_or_odd k.val with ⟨b, hb⟩ | ho
            · exfalso; apply hno; exact ⟨b - a - 1, by omega⟩
            · exact ho
          simp [ha, ho]
        · have he : Even k.val := by
            rcases Nat.even_or_odd k.val with he | ⟨b, hb⟩
            · exact he
            · exfalso; apply hno; exact ⟨b - a - 1, by omega⟩
          have hni : ¬ Even i.val := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
          have hnk : ¬ Odd k.val := Nat.not_odd_iff_even.mpr he
          simp [hni, hnk]
      · intro hiff ⟨m, hm⟩
        rcases Nat.even_or_odd i.val with ⟨a, ha⟩ | ⟨a, ha⟩
        · have ho : Odd k.val := hiff.mp ⟨a, ha⟩
          rcases ho with ⟨b, hb⟩; omega
        · have hni : ¬ Even i.val := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
          have hnk : ¬ Odd k.val := fun ho => hni (hiff.mpr ho)
          rcases Nat.even_or_odd k.val with ⟨b, hb⟩ | ho
          · omega
          · exact hnk ho
    · by_cases h2 : j.val = k.val
      · have hi1 : i.val < k.val := by omega
        have hlt : build (S, τL, τR) hp i < build (S, τL, τR) hp j := by
          simp only [build, Equiv.ofBijective_apply]
          rw [dif_pos hi1, dif_neg h1, dif_pos h2]
          exact Fin.castSucc_lt_last _
        simp only [hlt, true_iff]
        constructor
        · rintro ⟨a, ha⟩; exact ⟨a, by omega⟩
        · rintro ⟨a, ha⟩; exact ⟨a, by omega⟩
      · by_cases h3 : i.val = k.val
        · have hj1 : ¬ j.val < k.val := by omega
          have hj2 : ¬ j.val = k.val := by omega
          have hi1 : ¬ i.val < k.val := by omega
          have hnot : ¬ build (S, τL, τR) hp i < build (S, τL, τR) hp j := by
            simp only [build, Equiv.ofBijective_apply]
            rw [dif_neg hi1, dif_pos h3, dif_neg hj1, dif_neg hj2]
            exact not_lt.mpr (Fin.le_last _)
          simp only [hnot, false_iff]
          intro hiff
          rcases Nat.even_or_odd k.val with he | ho
          · exact Nat.not_odd_iff_even.mpr he (hiff.mp (h3 ▸ he))
          · exact Nat.not_even_iff_odd.mpr ho (h3 ▸ hiff.mpr ho)
        · have hi1 : ¬ i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hstep : build (S, τL, τR) hp i < build (S, τL, τR) hp j ↔
              τR ⟨i.val - k.val - 1, by omega⟩ < τR ⟨j.val - k.val - 1, by omega⟩ := by
            simp only [build, Equiv.ofBijective_apply, hi1, h3, hj1, h2, ↓reduceDIte,
              Fin.castSucc_lt_castSucc_iff]
            exact (Sᶜ.orderIsoOfFin hSccard).lt_iff_lt
          rw [hstep, hτR ⟨i.val - k.val - 1, by omega⟩ ⟨j.val - k.val - 1, by omega⟩ (by dsimp; omega)]
          dsimp only
          constructor
          · rintro ⟨m, hm⟩
            rcases Nat.even_or_odd i.val with ⟨a, ha⟩ | ⟨a, ha⟩
            · have ho : Odd k.val := ⟨a - m - 1, by omega⟩
              simp [ha, ho]
            · have he : Even k.val := ⟨a - m, by omega⟩
              have hni : ¬ Even i.val := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
              have hnk : ¬ Odd k.val := Nat.not_odd_iff_even.mpr he
              simp [hni, hnk]
          · intro hiff
            rcases Nat.even_or_odd i.val with ⟨a, ha⟩ | ⟨a, ha⟩
            · rcases hiff.mp ⟨a, ha⟩ with ⟨b, hb⟩
              exact ⟨a - b - 1, by omega⟩
            · have hni : ¬ Even i.val := Nat.not_even_iff_odd.mpr ⟨a, ha⟩
              have hnk : ¬ Odd k.val := fun ho => hni (hiff.mpr ho)
              rcases Nat.even_or_odd k.val with ⟨b, hb⟩ | ho
              · exact ⟨a - b, by omega⟩
              · exact (hnk ho).elim
  · rintro ⟨S₁, τL₁, τR₁⟩ hp₁ ⟨S₂, τL₂, τR₂⟩ hp₂ heq
    have hS1 : S₁.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
    have hS2 : S₂.card = k.val := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
    have hSeq : S₁ = S₂ := by
      ext v
      constructor
      · intro hv
        let idx : Fin k.val := τL₁.symm ((S₁.orderIsoOfFin hS1).symm ⟨v, hv⟩)
        let i : Fin (n + 1) := ⟨k.val - 1 - idx.val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i) heq
        simp only [build, Equiv.ofBijective_apply, hi, ↓reduceDIte] at hval
        have hsub : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = idx := Fin.ext (by dsimp [i]; omega)
        rw [hsub] at hval
        have h1 : (S₁.orderIsoOfFin hS1 (τL₁ idx)).1 = v := by simp [idx]
        rw [h1] at hval
        have hv2 := Fin.castSucc_injective n hval
        rw [hv2]
        exact (S₂.orderIsoOfFin hS2 _).2
      · intro hv
        let idx : Fin k.val := τL₂.symm ((S₂.orderIsoOfFin hS2).symm ⟨v, hv⟩)
        let i : Fin (n + 1) := ⟨k.val - 1 - idx.val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i) heq
        simp only [build, Equiv.ofBijective_apply, hi, ↓reduceDIte] at hval
        have hsub : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = idx := Fin.ext (by dsimp [i]; omega)
        rw [hsub] at hval
        have h2 : (S₂.orderIsoOfFin hS2 (τL₂ idx)).1 = v := by simp [idx]
        rw [h2] at hval
        have hv1 := Fin.castSucc_injective n hval
        rw [← hv1]
        exact (S₁.orderIsoOfFin hS1 _).2
    subst hSeq
    have hL : τL₁ = τL₂ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
      have hi : i.val < k.val := by dsimp [i]; omega
      have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i) heq
      simp only [build, Equiv.ofBijective_apply, hi, ↓reduceDIte] at hval
      have hsub : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = j := Fin.ext (by dsimp [i]; omega)
      rw [hsub] at hval
      exact congrArg Fin.val ((S₁.orderIsoOfFin hS1).injective (Subtype.ext (Fin.castSucc_injective n hval)))
    have hR : τR₁ = τR₂ := by
      ext j
      let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
      have hi1 : ¬ i.val < k.val := by dsimp [i]; omega
      have hi2 : ¬ i.val = k.val := by dsimp [i]; omega
      have hval := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ i) heq
      simp only [build, Equiv.ofBijective_apply, hi1, hi2, ↓reduceDIte] at hval
      have hsub : (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val)) = j := Fin.ext (by dsimp [i]; omega)
      rw [hsub] at hval
      have hSccard : S₁ᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hS1]
      exact congrArg Fin.val ((S₁ᶜ.orderIsoOfFin hSccard).injective (Subtype.ext (Fin.castSucc_injective n hval)))
    exact Prod.ext rfl (Prod.ext hL hR)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨halt, hσk⟩
    have hpar := (isAlt_iff_parity_at_max hn σ k hσk).mp halt
    let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => (σ.symm (Fin.castSucc v)).val < k.val
    have hScard : S.card = k.val := by
      let g : Fin k.val → Fin n := fun j =>
        ⟨(σ ⟨j.val, by omega⟩).val, by
          have hne : σ ⟨j.val, by omega⟩ ≠ Fin.last n := fun h => by
            have := congrArg Fin.val (σ.injective (h.trans hσk.symm)); dsimp at this; omega
          have hlt := (σ ⟨j.val, by omega⟩).isLt
          have : (σ ⟨j.val, by omega⟩).val ≠ n := fun h => hne (Fin.ext h)
          omega⟩
      have hg_inj : Function.Injective g := fun a b h => by
        have h0 : (g a).val = (g b).val := congrArg Fin.val h
        have h1 : σ ⟨a.val, by omega⟩ = σ ⟨b.val, by omega⟩ := Fin.ext h0
        have h2 : (⟨a.val, by omega⟩ : Fin (n + 1)) = ⟨b.val, by omega⟩ := σ.injective h1
        exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h2)
      have hSeq : S = Finset.univ.image g := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          refine ⟨⟨(σ.symm (Fin.castSucc v)).val, hv⟩, ?_⟩
          apply Fin.ext
          change (σ (σ.symm (Fin.castSucc v))).val = v.val
          simp
        · rintro ⟨j, rfl⟩
          have hcs : Fin.castSucc (g j) = σ ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [hcs, Equiv.symm_apply_apply]
          exact j.isLt
      rw [hSeq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hSccard : Sᶜ.card = n - k.val := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    let eL : Fin k.val ≃o ↥S := S.orderIsoOfFin hScard
    let eR : Fin (n - k.val) ≃o ↥(Sᶜ : Finset (Fin n)) := Sᶜ.orderIsoOfFin hSccard
    have hleft_mem : ∀ j : Fin k.val,
        (⟨(σ ⟨k.val - 1 - j.val, by omega⟩).val, by
          have hne : σ ⟨k.val - 1 - j.val, by omega⟩ ≠ Fin.last n := fun h => by
            have := congrArg Fin.val (σ.injective (h.trans hσk.symm)); dsimp at this; omega
          have hlt := (σ ⟨k.val - 1 - j.val, by omega⟩).isLt
          have : (σ ⟨k.val - 1 - j.val, by omega⟩).val ≠ n := fun h => hne (Fin.ext h)
          omega⟩ : Fin n) ∈ S := by
      intro j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcs : ∀ h : (σ ⟨k.val - 1 - j.val, by omega⟩).val < n,
          Fin.castSucc (⟨(σ ⟨k.val - 1 - j.val, by omega⟩).val, h⟩ : Fin n) =
          σ ⟨k.val - 1 - j.val, by omega⟩ := fun _ => Fin.ext rfl
      rw [hcs, Equiv.symm_apply_apply]
      dsimp; omega
    have hright_mem : ∀ j : Fin (n - k.val),
        (⟨(σ ⟨k.val + 1 + j.val, by omega⟩).val, by
          have hne : σ ⟨k.val + 1 + j.val, by omega⟩ ≠ Fin.last n := fun h => by
            have := congrArg Fin.val (σ.injective (h.trans hσk.symm)); dsimp at this; omega
          have hlt := (σ ⟨k.val + 1 + j.val, by omega⟩).isLt
          have : (σ ⟨k.val + 1 + j.val, by omega⟩).val ≠ n := fun h => hne (Fin.ext h)
          omega⟩ : Fin n) ∈ Sᶜ := by
      intro j
      simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcs : ∀ h : (σ ⟨k.val + 1 + j.val, by omega⟩).val < n,
          Fin.castSucc (⟨(σ ⟨k.val + 1 + j.val, by omega⟩).val, h⟩ : Fin n) =
          σ ⟨k.val + 1 + j.val, by omega⟩ := fun _ => Fin.ext rfl
      rw [hcs, Equiv.symm_apply_apply]
      dsimp; omega
    let fL : Fin k.val → Fin k.val := fun j => eL.symm ⟨_, hleft_mem j⟩
    let fR : Fin (n - k.val) → Fin (n - k.val) := fun j => eR.symm ⟨_, hright_mem j⟩
    have hfL_inj : Function.Injective fL := fun a b h => by
      have h1 := congrArg (fun x => (eL x).1.val) h
      simp only [fL, OrderIso.apply_symm_apply] at h1
      have h2 := congrArg Fin.val (σ.injective (Fin.ext h1))
      dsimp at h2
      exact Fin.ext (by omega)
    have hfR_inj : Function.Injective fR := fun a b h => by
      have h1 := congrArg (fun x => (eR x).1.val) h
      simp only [fR, OrderIso.apply_symm_apply] at h1
      have h2 := congrArg Fin.val (σ.injective (Fin.ext h1))
      dsimp at h2
      exact Fin.ext (by omega)
    let τL : Equiv.Perm (Fin k.val) := Equiv.ofBijective fL ((Finite.injective_iff_bijective).mp hfL_inj)
    let τR : Equiv.Perm (Fin (n - k.val)) := Equiv.ofBijective fR ((Finite.injective_iff_bijective).mp hfR_inj)
    have hτL_up : IsUpDown τL := by
      intro a b hab
      have hlt : τL a < τL b ↔ σ ⟨k.val - 1 - a.val, by omega⟩ < σ ⟨k.val - 1 - b.val, by omega⟩ := by
        change eL.symm ⟨_, hleft_mem a⟩ < eL.symm ⟨_, hleft_mem b⟩ ↔ _
        rw [OrderIso.lt_iff_lt]
        rfl
      rw [hlt]
      have hne : σ ⟨k.val - 1 - a.val, by omega⟩ ≠ σ ⟨k.val - 1 - b.val, by omega⟩ := fun h => by
        have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      have hflip : σ ⟨k.val - 1 - a.val, by omega⟩ < σ ⟨k.val - 1 - b.val, by omega⟩ ↔
          ¬ σ ⟨k.val - 1 - b.val, by omega⟩ < σ ⟨k.val - 1 - a.val, by omega⟩ :=
        ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) hne⟩
      rw [hflip, hpar ⟨k.val - 1 - b.val, by omega⟩ ⟨k.val - 1 - a.val, by omega⟩ (by dsimp; omega)]
      constructor
      · intro hno
        rcases Nat.even_or_odd a.val with he | ⟨m, hm⟩
        · exact he
        · exfalso; apply hno
          rcases Nat.even_or_odd k.val with ⟨c, hc⟩ | ⟨c, hc⟩
          · have h2 : ¬ Odd k.val := Nat.not_odd_iff_even.mpr ⟨c, hc⟩
            have hodd_sub : ¬ Even (k.val - 1 - b.val) := Nat.not_even_iff_odd.mpr ⟨c - m - 2, by omega⟩
            simp [hodd_sub, h2]
          · have h1 : Even (k.val - 1 - b.val) := ⟨c - m - 1, by omega⟩
            have h2 : Odd k.val := ⟨c, hc⟩
            simp [h1, h2]
      · rintro ⟨m, hm⟩ hiff
        rcases Nat.even_or_odd k.val with ⟨c, hc⟩ | ⟨c, hc⟩
        · have h1 : Even (k.val - 1 - b.val) := ⟨c - m - 1, by omega⟩
          exact Nat.not_odd_iff_even.mpr ⟨c, hc⟩ (hiff.mp h1)
        · have h1 : ¬ Even (k.val - 1 - b.val) := Nat.not_even_iff_odd.mpr ⟨c - m - 1, by omega⟩
          exact h1 (hiff.mpr ⟨c, hc⟩)
    have hτR_up : IsUpDown τR := by
      intro a b hab
      have hlt : τR a < τR b ↔ σ ⟨k.val + 1 + a.val, by omega⟩ < σ ⟨k.val + 1 + b.val, by omega⟩ := by
        change eR.symm ⟨_, hright_mem a⟩ < eR.symm ⟨_, hright_mem b⟩ ↔ _
        rw [OrderIso.lt_iff_lt]
        rfl
      rw [hlt, hpar ⟨k.val + 1 + a.val, by omega⟩ ⟨k.val + 1 + b.val, by omega⟩ (by dsimp; omega)]
      constructor
      · intro hiff
        rcases Nat.even_or_odd k.val with ⟨c, hc⟩ | ⟨c, hc⟩
        · have hno : ¬ Odd k.val := Nat.not_odd_iff_even.mpr ⟨c, hc⟩
          have hne : ¬ Even (k.val + 1 + a.val) := fun he => hno (hiff.mp he)
          rcases Nat.even_or_odd a.val with he | ⟨m, hm⟩
          · exact he
          · exfalso; exact hne ⟨c + m + 1, by omega⟩
        · have he : Even (k.val + 1 + a.val) := hiff.mpr ⟨c, hc⟩
          rcases he with ⟨m, hm⟩
          exact ⟨m - c - 1, by omega⟩
      · rintro ⟨m, hm⟩
        rcases Nat.even_or_odd k.val with ⟨c, hc⟩ | ⟨c, hc⟩
        · have h1 : ¬ Even (k.val + 1 + a.val) := Nat.not_even_iff_odd.mpr ⟨c + m, by omega⟩
          have h2 : ¬ Odd k.val := Nat.not_odd_iff_even.mpr ⟨c, hc⟩
          simp [h1, h2]
        · have h1 : Even (k.val + 1 + a.val) := ⟨c + m + 1, by omega⟩
          have h2 : Odd k.val := ⟨c, hc⟩
          simp [h1, h2]
    have hmem : (S, τL, τR) ∈ Sets ×ˢ (UL ×ˢ UR) := by
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτL_up⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτR_up⟩⟩⟩
    refine ⟨(S, τL, τR), hmem, ?_⟩
    ext i
    simp only [build, Equiv.ofBijective_apply]
    split_ifs with h1 h2
    · change (eL (eL.symm ⟨_, hleft_mem ⟨k.val - 1 - i.val, by omega⟩⟩)).1.val = (σ i).val
      rw [OrderIso.apply_symm_apply]
      have hi_eq : (⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      exact congrArg (fun x => (σ x).val) hi_eq
    · have hik : i = k := Fin.ext h2
      rw [hik, hσk]
    · change (eR (eR.symm ⟨_, hright_mem ⟨i.val - k.val - 1, by omega⟩⟩)).1.val = (σ i).val
      rw [OrderIso.apply_symm_apply]
      have hi_eq : (⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      exact congrArg (fun x => (σ x).val) hi_eq

/-- André's recurrence for Euler zigzag numbers. -/
theorem zigzag_recurrence {n : ℕ} (hn : 1 ≤ n) :
    2 * zigzag (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  classical
  rw [← card_alt_eq_two_mul_zigzag hn]
  have hpart : Finset.univ.filter (@IsAlt (n + 1)) =
      Finset.univ.biUnion fun k : Fin (n + 1) =>
        Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨σ.symm (Fin.last n), h, σ.apply_symm_apply _⟩, fun ⟨_, h, _⟩ => h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1)))
      (fun k => Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n) := by
    intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hab (σ.injective (h1.2.trans h2.2.symm))
  rw [hpart, Finset.card_biUnion hdisj]
  calc ∑ k : Fin (n + 1),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n).card
      = ∑ k : Fin (n + 1), n.choose k.val * zigzag k.val * zigzag (n - k.val) :=
        Finset.sum_congr rfl fun k _ => card_alt_at_pos hn k
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) :=
        Fin.sum_univ_eq_sum_range (fun k => n.choose k * zigzag k * zigzag (n - k)) (n + 1)

end CombinatorialRecurrence

section HurwitzModP

private abbrev GMod (p : ℕ) := ZMod p × ZMod p

private def gmul {p : ℕ} (a b : GMod p) : GMod p :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def gone {p : ℕ} : GMod p := (1, 0)
private def gi {p : ℕ} : GMod p := (0, 1)
private def gnat {p : ℕ} (k : ℕ) : GMod p := ((k : ZMod p), 0)
private def gscal {p : ℕ} (c : ZMod p) : GMod p := (c, 0)

private def gpow {p : ℕ} (a : GMod p) : ℕ → GMod p
  | 0 => gone
  | n + 1 => gmul (gpow a n) a

private theorem gmul_comm {p : ℕ} (a b : GMod p) : gmul a b = gmul b a :=
  Prod.ext (by dsimp [gmul]; ring) (by dsimp [gmul]; ring)

private theorem gmul_assoc {p : ℕ} (a b c : GMod p) : gmul (gmul a b) c = gmul a (gmul b c) :=
  Prod.ext (by dsimp [gmul]; ring) (by dsimp [gmul]; ring)

private theorem gmul_add {p : ℕ} (a b c : GMod p) : gmul a (b + c) = gmul a b + gmul a c :=
  Prod.ext (by dsimp [gmul]; ring) (by dsimp [gmul]; ring)

private theorem add_gmul {p : ℕ} (a b c : GMod p) : gmul (a + b) c = gmul a c + gmul b c := by
  rw [gmul_comm, gmul_add, gmul_comm c a, gmul_comm c b]

private theorem gmul_zero {p : ℕ} (a : GMod p) : gmul a (0 : GMod p) = 0 :=
  Prod.ext (by change a.1 * 0 - a.2 * 0 = 0; ring) (by change a.1 * 0 + a.2 * 0 = 0; ring)

private theorem zero_gmul {p : ℕ} (a : GMod p) : gmul (0 : GMod p) a = 0 := by
  rw [gmul_comm, gmul_zero]

private theorem gmul_gone {p : ℕ} (a : GMod p) : gmul a gone = a :=
  Prod.ext (by change a.1 * 1 - a.2 * 0 = a.1; ring) (by change a.1 * 0 + a.2 * 1 = a.2; ring)

private theorem gone_gmul {p : ℕ} (a : GMod p) : gmul gone a = a := by
  rw [gmul_comm, gmul_gone]

private theorem gmul_neg {p : ℕ} (a b : GMod p) : gmul a (-b) = -gmul a b :=
  Prod.ext (by change a.1 * (-b.1) - a.2 * (-b.2) = -(a.1 * b.1 - a.2 * b.2); ring)
           (by change a.1 * (-b.2) + a.2 * (-b.1) = -(a.1 * b.2 + a.2 * b.1); ring)

private theorem neg_gmul {p : ℕ} (a b : GMod p) : gmul (-a) b = -gmul a b := by
  rw [gmul_comm, gmul_neg, gmul_comm]

private theorem gmul_sum {p : ℕ} {ι : Type*} (s : Finset ι) (a : GMod p) (f : ι → GMod p) :
    gmul a (∑ i ∈ s, f i) = ∑ i ∈ s, gmul a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gmul_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, gmul_add, ih]

private theorem sum_gmul {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → GMod p) (a : GMod p) :
    gmul (∑ i ∈ s, f i) a = ∑ i ∈ s, gmul (f i) a := by
  rw [gmul_comm, gmul_sum]
  exact Finset.sum_congr rfl fun i _ => gmul_comm _ _

private theorem gpow_add {p : ℕ} (a : GMod p) (m n : ℕ) :
    gpow a (m + n) = gmul (gpow a m) (gpow a n) := by
  induction n with
  | zero => simp [gpow, gmul_gone]
  | succ n ih => rw [Nat.add_succ, gpow, gpow, ih, gmul_assoc]

private theorem gpow_mul {p : ℕ} (a : GMod p) (m n : ℕ) :
    gpow a (m * n) = gpow (gpow a m) n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih => rw [Nat.mul_succ, gpow_add, gpow, ih]

private theorem gpow_gmul {p : ℕ} (a b : GMod p) (n : ℕ) :
    gpow (gmul a b) n = gmul (gpow a n) (gpow b n) := by
  induction n with
  | zero => simp [gpow, gmul_gone]
  | succ n ih =>
    rw [gpow, gpow, gpow, ih, gmul_assoc, ← gmul_assoc (gpow b n) a b,
      gmul_comm (gpow b n) a, gmul_assoc, gmul_assoc]

private theorem gpow_gone {p : ℕ} (n : ℕ) : gpow (gone : GMod p) n = gone := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gpow, ih, gmul_gone]

private theorem gpow_zero_succ {p : ℕ} (n : ℕ) : gpow (0 : GMod p) (n + 1) = 0 := by
  rw [gpow, gmul_zero]

private theorem gpow_gi_four {p : ℕ} : gpow (gi : GMod p) 4 = gone :=
  Prod.ext (by dsimp [gpow, gmul, gi, gone]; ring) (by dsimp [gpow, gmul, gi, gone]; ring)

private theorem gnat_one {p : ℕ} : (gnat 1 : GMod p) = gone :=
  Prod.ext (by simp [gnat, gone]) rfl

private theorem gpow_gscal {p : ℕ} (c : ZMod p) (n : ℕ) : gpow (gscal c) n = gscal (c ^ n) := by
  induction n with
  | zero => simp [gpow, gscal, gone]
  | succ n ih =>
    rw [gpow, ih, pow_succ]
    exact Prod.ext (by dsimp [gmul, gscal]; ring) (by dsimp [gmul, gscal]; ring)

private theorem gpow_add_binomial {p : ℕ} (a b : GMod p) (n : ℕ) :
    gpow (a + b) n = ∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (gpow a k) (gpow b (n - k))) := by
  induction n with
  | zero => simp [gpow, gnat_one, gmul_gone]
  | succ n ih =>
    rw [gpow, ih, gmul_add, sum_gmul, sum_gmul]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        gmul (gmul (gnat (n.choose k)) (gmul (gpow a k) (gpow b (n - k)))) a =
          gmul (gnat (n.choose k)) (gmul (gpow a (k + 1)) (gpow b (n - k))) := fun k _ => by
      rw [gmul_assoc, gmul_assoc, gmul_comm (gpow b (n - k)) a, ← gmul_assoc (gpow a k) a, gpow]
    have hsplit2 : ∀ k ∈ Finset.range (n + 1),
        gmul (gmul (gnat (n.choose k)) (gmul (gpow a k) (gpow b (n - k)))) b =
          gmul (gnat (n.choose k)) (gmul (gpow a k) (gpow b (n - k + 1))) := fun k _ => by
      rw [gmul_assoc, gmul_assoc, gpow]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_congr rfl hsplit2]
    rw [Finset.sum_range_succ' (fun k => gmul (gnat ((n + 1).choose k)) (gmul (gpow a k) (gpow b (n + 1 - k))))]
    rw [Finset.sum_range_succ (fun k => gmul (gnat (n.choose k)) (gmul (gpow a (k + 1)) (gpow b (n - k))))]
    rw [Finset.sum_range_succ' (fun k => gmul (gnat (n.choose k)) (gmul (gpow a k) (gpow b (n - k + 1))))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ k ∈ Finset.range n,
          gmul (gnat ((n + 1).choose (k + 1))) (gmul (gpow a (k + 1)) (gpow b (n - k))) =
        (∑ k ∈ Finset.range n, gmul (gnat (n.choose k)) (gmul (gpow a (k + 1)) (gpow b (n - k)))) +
        (∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (gpow a (k + 1)) (gpow b (n - k)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n := Finset.mem_range.mp hk
      have hch : gnat ((n + 1).choose (k + 1)) = (gnat (n.choose k) : GMod p) + gnat (n.choose (k + 1)) := by
        rw [Nat.choose_succ_succ]
        exact Prod.ext (by simp [gnat]) (by simp [gnat])
      rw [hch, add_gmul]
    have hsub_eq : ∀ k ∈ Finset.range n, n - (k + 1) + 1 = n - k := fun k hk => by
      have := Finset.mem_range.mp hk; omega
    have hrew : ∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (gpow a (k + 1)) (gpow b (n - (k + 1) + 1))) =
        ∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (gpow a (k + 1)) (gpow b (n - k))) :=
      Finset.sum_congr rfl fun k hk => by rw [hsub_eq k hk]
    rw [hrew, Finset.sum_range_succ (fun k => gmul (gnat ((n + 1).choose (k + 1))) (gmul (gpow a (k + 1)) (gpow b (n - k)))),
      hmid]
    simp only [Nat.choose_self, Nat.sub_self]
    abel

private abbrev Hu (p : ℕ) := ℕ → GMod p

private def hone {p : ℕ} : Hu p := fun n => if n = 0 then gone else 0
private def hD {p : ℕ} (f : Hu p) : Hu p := fun n => f (n + 1)
private def hsmul {p : ℕ} (c : GMod p) (f : Hu p) : Hu p := fun n => gmul c (f n)
private def hmul {p : ℕ} (f g : Hu p) : Hu p :=
  fun n => ∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (g (n - k)))
private def hpow {p : ℕ} (f : Hu p) : ℕ → Hu p
  | 0 => hone
  | m + 1 => hmul (hpow f m) f
private def expMode {p : ℕ} (α : GMod p) : Hu p := fun n => gpow α n

private theorem hmul_comm {p : ℕ} (f g : Hu p) : hmul f g = hmul g f := by
  funext n
  dsimp [hmul]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, Nat.choose_symm hkn, gmul_comm (f (n - k))]

private theorem hmul_hone {p : ℕ} (f : Hu p) : hmul f hone = f := by
  funext n
  dsimp [hmul, hone]
  rw [Finset.sum_range_succ]
  have h0 : ∑ k ∈ Finset.range n,
      gmul (gnat (n.choose k)) (gmul (f k) (if n - k = 0 then gone else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < n := Finset.mem_range.mp hk
    have hne : n - k ≠ 0 := by omega
    simp [hne, gmul_zero]
  rw [h0, zero_add]
  simp [Nat.choose_self, gnat_one, gone_gmul, gmul_gone]

private theorem hone_hmul {p : ℕ} (f : Hu p) : hmul hone f = f := by
  rw [hmul_comm, hmul_hone]

private theorem hmul_add {p : ℕ} (f g h : Hu p) : hmul f (g + h) = hmul f g + hmul f h := by
  funext n
  change ∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (g (n - k) + h (n - k))) =
    (∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (g (n - k)))) +
    (∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (h (n - k))))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [gmul_add, gmul_add]

private theorem add_hmul {p : ℕ} (f g h : Hu p) : hmul (f + g) h = hmul f h + hmul g h := by
  rw [hmul_comm, hmul_add, hmul_comm h f, hmul_comm h g]

private theorem hmul_neg {p : ℕ} (f g : Hu p) : hmul f (-g) = -hmul f g := by
  funext n
  change ∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (-(g (n - k)))) =
    -∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (g (n - k)))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [gmul_neg, gmul_neg]

private theorem neg_hmul {p : ℕ} (f g : Hu p) : hmul (-f) g = -hmul f g := by
  rw [hmul_comm, hmul_neg, hmul_comm]

private theorem hmul_sub {p : ℕ} (f g h : Hu p) : hmul f (g - h) = hmul f g - hmul f h := by
  rw [sub_eq_add_neg, hmul_add, hmul_neg, ← sub_eq_add_neg]

private theorem sub_hmul {p : ℕ} (f g h : Hu p) : hmul (f - g) h = hmul f h - hmul g h := by
  rw [hmul_comm, hmul_sub, hmul_comm h f, hmul_comm h g]

private theorem hmul_zero {p : ℕ} (f : Hu p) : hmul f 0 = 0 := by
  funext n; change ∑ k ∈ Finset.range (n + 1), gmul _ (gmul (f k) 0) = 0
  simp [gmul_zero]

private theorem zero_hmul {p : ℕ} (f : Hu p) : hmul 0 f = 0 := by
  rw [hmul_comm, hmul_zero]

private theorem hsmul_hmul {p : ℕ} (c : GMod p) (f g : Hu p) :
    hmul (hsmul c f) g = hsmul c (hmul f g) := by
  funext n
  dsimp [hmul, hsmul]
  rw [gmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← gmul_assoc, ← gmul_assoc, gmul_comm (gnat (n.choose k)) c, gmul_assoc, gmul_assoc]

private theorem hmul_hsmul {p : ℕ} (c : GMod p) (f g : Hu p) :
    hmul f (hsmul c g) = hsmul c (hmul f g) := by
  rw [hmul_comm, hsmul_hmul, hmul_comm]

private theorem hmul_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : Hu p) (g : ι → Hu p) :
    hmul f (∑ i ∈ s, g i) = ∑ i ∈ s, hmul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hmul_zero]
  | insert x s hx ih => simp [Finset.sum_insert hx, hmul_add, ih]

private theorem hmul_assoc {p : ℕ} (f g h : Hu p) : hmul (hmul f g) h = hmul f (hmul g h) := by
  funext n
  dsimp [hmul]
  simp_rw [sum_gmul, gmul_sum]
  have hlhs : ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      gmul (gnat (n.choose k)) (gmul (gmul (gnat (k.choose j)) (gmul (f j) (g (k - j)))) (h (n - k))) =
    ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - j + 1),
      gmul (gnat (n.choose (j + m) * (j + m).choose j)) (gmul (f j) (gmul (g m) (h (n - j - m)))) := by
    have h1 : ∀ k ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (k + 1),
        gmul (gnat (n.choose k)) (gmul (gmul (gnat (k.choose j)) (gmul (f j) (g (k - j)))) (h (n - k))) =
        gmul (gnat (n.choose k * k.choose j)) (gmul (f j) (gmul (g (k - j)) (h (n - k)))) := by
      intro k _ j _
      have hprod : gmul (gnat (n.choose k) : GMod p) (gnat (k.choose j)) = gnat (n.choose k * k.choose j) :=
        Prod.ext (by dsimp [gmul, gnat]; push_cast; ring) (by dsimp [gmul, gnat]; ring)
      rw [← hprod, gmul_assoc, gmul_assoc, gmul_assoc]
    calc ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
            gmul (gnat (n.choose k)) (gmul (gmul (gnat (k.choose j)) (gmul (f j) (g (k - j)))) (h (n - k)))
        = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
            gmul (gnat (n.choose k * k.choose j)) (gmul (f j) (gmul (g (k - j)) (h (n - k)))) :=
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => h1 k hk j hj
      _ = ∑ x ∈ (Finset.range (n + 1)).sigma (fun k => Finset.range (k + 1)),
            gmul (gnat (n.choose x.1 * x.1.choose x.2)) (gmul (f x.2) (gmul (g (x.1 - x.2)) (h (n - x.1)))) :=
          (Finset.sum_sigma (Finset.range (n + 1)) (fun k => Finset.range (k + 1))
            (fun x => gmul (gnat (n.choose x.1 * x.1.choose x.2))
              (gmul (f x.2) (gmul (g (x.1 - x.2)) (h (n - x.1)))))).symm
      _ = ∑ y ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (n - j + 1)),
            gmul (gnat (n.choose (y.1 + y.2) * (y.1 + y.2).choose y.1))
              (gmul (f y.1) (gmul (g y.2) (h (n - y.1 - y.2)))) := by
          refine Finset.sum_nbij (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨k, j⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
          · rintro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ h
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
            have hj : j₁ = j₂ := congrArg Sigma.fst h
            have hdiff : k₁ - j₁ = k₂ - j₂ := by
              have := congrArg Sigma.snd h
              simpa [hj] using this
            have hk : k₁ = k₂ := by omega
            exact Sigma.ext hk (by simp [hj])
          · rintro ⟨j, m⟩ hy
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hy
            refine ⟨⟨j + m, j⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
            · exact Sigma.ext rfl (by simp)
          · rintro ⟨k, j⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            have hkj : j + (k - j) = k := by omega
            have hnk : n - j - (k - j) = n - k := by omega
            simp only [hkj, hnk]
      _ = _ := Finset.sum_sigma _ _ _
  rw [hlhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hch : n.choose (j + m) * (j + m).choose j = n.choose j * (n - j).choose m := by
    have h1 := Nat.choose_mul (n := n) (k := j + m) (s := j) (by omega)
    have h2 : j + m - j = m := by omega
    rw [h2] at h1
    exact h1
  have hprod : gmul (gnat (n.choose j) : GMod p) (gnat ((n - j).choose m)) = gnat (n.choose j * (n - j).choose m) :=
    Prod.ext (by dsimp [gmul, gnat]; push_cast; ring) (by dsimp [gmul, gnat]; ring)
  rw [hch, ← hprod, gmul_assoc]
  congr 1
  rw [← gmul_assoc, gmul_comm (gnat ((n - j).choose m)) (f j), gmul_assoc]

private theorem hD_hmul {p : ℕ} (f g : Hu p) :
    hD (hmul f g) = hmul (hD f) g + hmul f (hD g) := by
  funext n
  change ∑ k ∈ Finset.range (n + 2), gmul (gnat ((n + 1).choose k)) (gmul (f k) (g (n + 1 - k))) =
    (∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f (k + 1)) (g (n - k)))) +
    (∑ k ∈ Finset.range (n + 1), gmul (gnat (n.choose k)) (gmul (f k) (g (n - k + 1))))
  rw [Finset.sum_range_succ' (fun k => gmul (gnat ((n + 1).choose k)) (gmul (f k) (g (n + 1 - k))))]
  rw [Finset.sum_range_succ (fun k => gmul (gnat ((n + 1).choose (k + 1))) (gmul (f (k + 1)) (g (n + 1 - (k + 1)))))]
  rw [Finset.sum_range_succ (fun k => gmul (gnat (n.choose k)) (gmul (f (k + 1)) (g (n - k))))]
  rw [Finset.sum_range_succ' (fun k => gmul (gnat (n.choose k)) (gmul (f k) (g (n - k + 1))))]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]
  have hmid : ∑ k ∈ Finset.range n,
        gmul (gnat ((n + 1).choose (k + 1))) (gmul (f (k + 1)) (g (n - k))) =
      (∑ k ∈ Finset.range n, gmul (gnat (n.choose k)) (gmul (f (k + 1)) (g (n - k)))) +
      (∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (f (k + 1)) (g (n - k)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : gnat ((n + 1).choose (k + 1)) = (gnat (n.choose k) : GMod p) + gnat (n.choose (k + 1)) := by
      rw [Nat.choose_succ_succ]
      exact Prod.ext (by simp [gnat]) (by simp [gnat])
    rw [hch, add_gmul]
  have hrew : ∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (f (k + 1)) (g (n - (k + 1) + 1))) =
      ∑ k ∈ Finset.range n, gmul (gnat (n.choose (k + 1))) (gmul (f (k + 1)) (g (n - k))) :=
    Finset.sum_congr rfl fun k hk => by
      have := Finset.mem_range.mp hk
      have : n - (k + 1) + 1 = n - k := by omega
      rw [this]
  rw [hmid, hrew]
  abel

private theorem expMode_hmul {p : ℕ} (α β : GMod p) :
    hmul (expMode α) (expMode β) = expMode (α + β) := by
  funext n
  exact (gpow_add_binomial α β n).symm

private theorem expMode_zero {p : ℕ} : expMode (0 : GMod p) = hone := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [expMode, hone, gpow_zero_succ]

private theorem hD_expMode {p : ℕ} (α : GMod p) :
    hD (expMode α) = hsmul α (expMode α) := by
  funext n
  dsimp [hD, expMode, hsmul]
  rw [gpow, gmul_comm]

private theorem hpow_expMode_sub_one {p : ℕ} (α : GMod p) (m : ℕ) :
    hpow (expMode α - hone) m =
      ∑ j ∈ Finset.range (m + 1),
        hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose j))) (expMode (j • α)) := by
  induction m with
  | zero =>
    simp [hpow, gpow, gnat_one, gmul_gone, expMode_zero]
    funext n; simp [hsmul, gone_gmul]
  | succ m ih =>
    rw [hpow, ih, hmul_comm, hmul_sum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        hmul (expMode α - hone)
          (hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose j))) (expMode (j • α))) =
        hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose j))) (expMode ((j + 1) • α)) +
        hsmul (gmul (gpow (-gone) (m - j + 1)) (gnat (m.choose j))) (expMode (j • α)) := by
      intro j _
      rw [hmul_hsmul, sub_hmul, expMode_hmul, hone_hmul]
      have hja : α + j • α = (j + 1) • α := by rw [add_smul, one_smul, add_comm]
      rw [hja]
      funext n
      dsimp only [hsmul, Pi.add_apply, Pi.sub_apply]
      rw [sub_eq_add_neg, gmul_add, gmul_neg]
      congr 1
      rw [gpow, gmul_neg, gmul_gone, neg_gmul, neg_gmul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun j => hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose j))) (expMode ((j + 1) • α)))]
    rw [Finset.sum_range_succ' (fun j => hsmul (gmul (gpow (-gone) (m - j + 1)) (gnat (m.choose j))) (expMode (j • α)))]
    rw [Finset.sum_range_succ' (fun j => hsmul (gmul (gpow (-gone) (m + 1 - j)) (gnat ((m + 1).choose j))) (expMode (j • α)))]
    rw [Finset.sum_range_succ (fun j => hsmul (gmul (gpow (-gone) (m + 1 - (j + 1))) (gnat ((m + 1).choose (j + 1)))) (expMode ((j + 1) • α)))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ j ∈ Finset.range m,
          hsmul (gmul (gpow (-gone) (m - j)) (gnat ((m + 1).choose (j + 1)))) (expMode ((j + 1) • α)) =
        (∑ j ∈ Finset.range m, hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose j))) (expMode ((j + 1) • α))) +
        (∑ j ∈ Finset.range m, hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose (j + 1)))) (expMode ((j + 1) • α))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      funext n
      dsimp only [hsmul, Pi.add_apply]
      have hch : gnat ((m + 1).choose (j + 1)) = (gnat (m.choose j) : GMod p) + gnat (m.choose (j + 1)) := by
        rw [Nat.choose_succ_succ]; exact Prod.ext (by simp [gnat]) (by simp [gnat])
      rw [hch, gmul_add, add_gmul]
    have hrew : ∑ j ∈ Finset.range m,
          hsmul (gmul (gpow (-gone) (m - (j + 1) + 1)) (gnat (m.choose (j + 1)))) (expMode ((j + 1) • α)) =
        ∑ j ∈ Finset.range m,
          hsmul (gmul (gpow (-gone) (m - j)) (gnat (m.choose (j + 1)))) (expMode ((j + 1) • α)) :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        have : m - (j + 1) + 1 = m - j := by omega
        rw [this]
    rw [hmid, hrew]
    abel

private theorem sum_range_split_first {α : Type*} [AddCommMonoid α] (m : ℕ) (hm : 1 ≤ m) (f : ℕ → α) :
    ∑ j ∈ Finset.range m, f j = f 0 + ∑ j ∈ Finset.range (m - 1), f (j + 1) := by
  cases m with
  | zero => omega
  | succ k => rw [Finset.sum_range_succ', add_comm]; rfl

private theorem gpow_neg_gone_odd {p : ℕ} {m : ℕ} (hm : Odd m) :
    gpow (-gone : GMod p) m = -gone := by
  rcases hm with ⟨k, rfl⟩
  induction k with
  | zero => simp [gpow, gone_gmul]
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hsq : gmul (-gone : GMod p) (-gone) = gone := by
      rw [gmul_neg, neg_gmul, gmul_gone, neg_neg]
    rw [h2, gpow, gpow, ih, hsq, gone_gmul]

private theorem hpow_expMode_sub_one_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (α : GMod p) :
    hpow (expMode α - hone) p = 0 := by
  rw [hpow_expMode_sub_one, Finset.sum_range_succ, sum_range_split_first p hp.one_le]
  have hmid : ∑ j ∈ Finset.range (p - 1),
      hsmul (gmul (gpow (-gone) (p - (j + 1))) (gnat (p.choose (j + 1)))) (expMode ((j + 1) • α)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < p - 1 := Finset.mem_range.mp hj
    have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
    have hz : (gnat (p.choose (j + 1)) : GMod p) = 0 := by
      apply Prod.ext
      · change ((p.choose (j + 1) : ℕ) : ZMod p) = 0
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      · rfl
    funext n
    simp [hsmul, hz, gmul_zero, zero_gmul]
  rw [hmid, add_zero]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpa : p • α = 0 := by
    apply Prod.ext
    · change p • α.1 = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change p • α.2 = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero, zero_smul, hpa,
    gpow_neg_gone_odd hodd]
  funext n
  dsimp only [hsmul, Pi.add_apply, Pi.zero_apply]
  rw [gnat_one, gpow, gmul_gone, gmul_gone, neg_gmul, gone_gmul, neg_add_cancel]

private theorem hpow_hsmul {p : ℕ} (c : GMod p) (f : Hu p) (m : ℕ) :
    hpow (hsmul c f) m = hsmul (gpow c m) (hpow f m) := by
  induction m with
  | zero =>
    funext n; simp [hpow, hsmul, gpow, gone_gmul]
  | succ m ih =>
    rw [hpow, ih, hsmul_hmul, hmul_hsmul]
    funext n
    dsimp only [hsmul]
    rw [gpow, hpow, ← gmul_assoc]

private theorem hpow_neg_eq {p : ℕ} (f : Hu p) (m : ℕ) :
    hpow (-f) m = hsmul (gpow (-gone) m) (hpow f m) := by
  have hneg : -f = hsmul (-gone) f := by
    funext n; change -f n = gmul (-gone) (f n); rw [neg_gmul, gone_gmul]
  rw [hneg, hpow_hsmul]

private theorem hmul_geom_sum {p : ℕ} (w : Hu p) (m : ℕ) :
    hmul (hone + w) (∑ k ∈ Finset.range m, hpow (-w) k) = hone - hpow (-w) m := by
  induction m with
  | zero => simp [hpow, hmul_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, hmul_add, ih, add_hmul, hone_hmul]
    have hstep : hmul w (hpow (-w) m) = -hpow (-w) (m + 1) := by
      rw [hpow, hmul_comm (hpow (-w) m) (-w), neg_hmul, neg_neg]
    rw [hstep]
    abel

private theorem hD_hone {p : ℕ} : hD (hone : Hu p) = 0 := by
  funext n; simp [hD, hone]

private theorem hD_add {p : ℕ} (f g : Hu p) : hD (f + g) = hD f + hD g := rfl
private theorem hD_hsmul {p : ℕ} (c : GMod p) (f : Hu p) : hD (hsmul c f) = hsmul c (hD f) := rfl

private theorem hpow_zero_at_zero {p : ℕ} (f : Hu p) (hf0 : f 0 = 0) :
    ∀ m : ℕ, hpow f (m + 1) 0 = 0 := by
  intro m
  simp [hpow, hmul, hf0, gmul_zero]

private theorem expMode_periodic {p : ℕ} (hp : p.Prime) (j n : ℕ) (hn : 1 ≤ n) :
    expMode (j • (gi : GMod p)) (n + Nat.lcm (p - 1) 4) = expMode (j • (gi : GMod p)) n := by
  have : Fact p.Prime := ⟨hp⟩
  let D := Nat.lcm (p - 1) 4
  have hji : j • (gi : GMod p) = gmul (gnat j) gi := by
    apply Prod.ext
    · change j • (0 : ZMod p) = (j : ZMod p) * 0 - 0 * 1; simp
    · change j • (1 : ZMod p) = (j : ZMod p) * 1 + 0 * 0; simp
  rw [hji]
  by_cases hj : (j : ZMod p) = 0
  · have hz : gmul (gnat j) (gi : GMod p) = 0 := by
      apply Prod.ext
      · change (j : ZMod p) * 0 - 0 * 1 = 0; simp
      · change (j : ZMod p) * 1 + 0 * 0 = 0; simp [hj]
    rw [hz]
    rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
    change gpow (0 : GMod p) (1 + m + D) = gpow (0 : GMod p) (1 + m)
    have h1 : 1 + m + D = (m + D) + 1 := by omega
    have h2 : 1 + m = m + 1 := by omega
    rw [h1, h2, gpow_zero_succ, gpow_zero_succ]
  · have hD1 : p - 1 ∣ D := Nat.dvd_lcm_left (p - 1) 4
    have hD4 : 4 ∣ D := Nat.dvd_lcm_right (p - 1) 4
    rcases hD1 with ⟨q1, hq1⟩
    rcases hD4 with ⟨q4, hq4⟩
    have hjD : gpow (gnat j : GMod p) D = gone := by
      have hf : (j : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hj
      change gpow (gscal (j : ZMod p)) D = gone
      rw [gpow_gscal, hq1, pow_mul, hf, one_pow]; rfl
    have hiD : gpow (gi : GMod p) D = gone := by
      rw [hq4, gpow_mul, gpow_gi_four, gpow_gone]
    change gpow (gmul (gnat j) gi) (n + D) = gpow (gmul (gnat j) gi) n
    rw [gpow_add, gpow_gmul (gnat j) gi D, hjD, hiD, gmul_gone, gmul_gone]

/-- Mod-`p` periodicity of the Euler zigzag numbers for every odd prime `p`. -/
theorem zigzag_mod_prime_periodic {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ n : ℕ, 1 ≤ n → zigzag (n + Nat.lcm (p - 1) 4) ≡ zigzag n [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let inv2 : ZMod p := (((p + 1) / 2 : ℕ) : ZMod p)
  have h2inv : (2 : ZMod p) * inv2 = 1 := by
    have hnat : 2 * ((p + 1) / 2) = p + 1 := by rcases hodd with ⟨m, rfl⟩; omega
    have hcast : ((2 * ((p + 1) / 2) : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := congrArg Nat.cast hnat
    simpa [inv2, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hcast
  let c : GMod p := gmul (gscal inv2) (gone + gi)
  let cbar : GMod p := gmul (gscal inv2) (gone - gi)
  have h1ic : gmul (gone + gi) c = gi := by
    apply Prod.ext
    · change (1 + 0) * (inv2 * (1 + 0) - 0 * (0 + 1)) - (0 + 1) * (inv2 * (0 + 1) + 0 * (1 + 0)) = 0
      ring
    · change (1 + 0) * (inv2 * (0 + 1) + 0 * (1 + 0)) + (0 + 1) * (inv2 * (1 + 0) - 0 * (0 + 1)) = 1
      linear_combination h2inv
  have h1icbar : gmul (gone + gi) cbar = gone := by
    apply Prod.ext
    · change (1 + 0) * (inv2 * (1 - 0) - 0 * (0 - 1)) - (0 + 1) * (inv2 * (0 - 1) + 0 * (1 - 0)) = 1
      linear_combination h2inv
    · change (1 + 0) * (inv2 * (0 - 1) + 0 * (1 - 0)) + (0 + 1) * (inv2 * (1 - 0) - 0 * (0 - 1)) = 0
      ring
  have h2gicbar : gmul (gmul (gnat 2) gi) cbar = gone + gi := by
    apply Prod.ext
    · change (2 * 0 - 0 * 1) * (inv2 * (1 - 0) - 0 * (0 - 1)) -
        (2 * 1 + 0 * 0) * (inv2 * (0 - 1) + 0 * (1 - 0)) = 1 + 0
      linear_combination h2inv
    · change (2 * 0 - 0 * 1) * (inv2 * (0 - 1) + 0 * (1 - 0)) +
        (2 * 1 + 0 * 0) * (inv2 * (1 - 0) - 0 * (0 - 1)) = 0 + 1
      linear_combination h2inv
  let w : Hu p := hsmul c (expMode gi - hone)
  let u : Hu p := hone + hsmul gi (expMode gi)
  have hu_factor : u = hsmul (gone + gi) (hone + w) := by
    funext n
    change hone n + gmul gi (expMode gi n) =
      gmul (gone + gi) (hone n + gmul c (expMode gi n - hone n))
    rw [gmul_add, ← gmul_assoc, h1ic, sub_eq_add_neg, gmul_add, gmul_neg, add_gmul, gone_gmul]
    abel
  let S : Hu p := ∑ m ∈ Finset.range p, hpow (-w) m
  have hwp : hpow (-w) p = 0 := by
    rw [hpow_neg_eq, hpow_hsmul, hpow_expMode_sub_one_prime hp hp2]
    funext n; simp [hsmul, gmul_zero]
  have hinv_w : hmul (hone + w) S = hone := by
    rw [hmul_geom_sum, hwp, sub_zero]
  let uinv : Hu p := hsmul cbar S
  have hu_inv : hmul u uinv = hone := by
    rw [hu_factor, hsmul_hmul, hmul_hsmul, hinv_w]
    funext n
    dsimp only [hsmul]
    rw [← gmul_assoc, h1icbar, gone_gmul]
  let E : Hu p := hsmul (-gi) hone + hsmul (gmul (gnat 2) gi) uinv
  have hE0 : E 0 = gone := by
    have hw0 : w 0 = 0 := by
      change gmul c (gpow gi 0 - gone) = 0
      simp [gpow, gmul_zero]
    have hS0 : S 0 = gone := by
      change (∑ m ∈ Finset.range p, hpow (-w) m) 0 = gone
      rw [Finset.sum_apply, sum_range_split_first p hp.one_le]
      have hrest : ∑ m ∈ Finset.range (p - 1), hpow (-w) (m + 1) 0 = 0 :=
        Finset.sum_eq_zero fun m _ => hpow_zero_at_zero (-w) (by simp [hw0]) m
      rw [hrest, add_zero]; rfl
    change gmul (-gi) gone + gmul (gmul (gnat 2) gi) (gmul cbar (S 0)) = gone
    rw [hS0, gmul_gone, ← gmul_assoc, h2gicbar, gmul_gone]
    abel
  have hDu : hD u = hsmul gi (u - hone) := by
    have h1 : hD u = hsmul gi (hsmul gi (expMode gi)) := by
      rw [hD_add, hD_hone, zero_add, hD_hsmul, hD_expMode]
    rw [h1]
    funext n
    dsimp only [hsmul, u, Pi.add_apply, Pi.sub_apply]
    rw [add_sub_cancel_left]
  have hDuinv : hD uinv = hsmul (-gi) (uinv - hmul uinv uinv) := by
    have hd1 : hmul (hD u) uinv + hmul u (hD uinv) = 0 := by
      have := congrArg hD hu_inv
      rw [hD_hmul, hD_hone] at this
      exact this
    have hd2 : hmul uinv (hmul (hD u) uinv + hmul u (hD uinv)) = 0 := by
      rw [hd1, hmul_zero]
    rw [hmul_add, ← hmul_assoc uinv u, hmul_comm uinv u, hu_inv, hone_hmul] at hd2
    have hterm : hmul uinv (hmul (hD u) uinv) = hsmul gi (uinv - hmul uinv uinv) := by
      calc hmul uinv (hmul (hD u) uinv)
          = hmul uinv (hmul (hsmul gi (u - hone)) uinv) := by rw [hDu]
        _ = hsmul gi (hmul uinv (hmul (u - hone) uinv)) := by
            rw [hsmul_hmul gi (u - hone) uinv, hmul_hsmul gi uinv (hmul (u - hone) uinv)]
        _ = hsmul gi (hmul uinv (hmul u uinv - hmul hone uinv)) := by rw [sub_hmul]
        _ = hsmul gi (hmul uinv (hone - uinv)) := by rw [hu_inv, hone_hmul]
        _ = hsmul gi (uinv - hmul uinv uinv) := by rw [hmul_sub, hmul_hone]
    rw [hterm] at hd2
    funext n
    have hn := congrFun hd2 n
    change gmul gi (uinv n - hmul uinv uinv n) + hD uinv n = 0 at hn
    change hD uinv n = gmul (-gi) (uinv n - hmul uinv uinv n)
    rw [neg_gmul]
    exact eq_neg_of_add_eq_zero_right hn
  have hDE : hsmul (gnat 2) (hD E) = hmul E E + hone := by
    have hD_E : hD E = hsmul (gnat 2) (uinv - hmul uinv uinv) := by
      dsimp only [E]
      rw [hD_add, hD_hsmul, hD_hone, hD_hsmul, hDuinv]
      funext n
      change gmul (-gi) 0 + gmul (gmul (gnat 2) gi) (gmul (-gi) (uinv n - hmul uinv uinv n)) =
        gmul (gnat 2) (uinv n - hmul uinv uinv n)
      rw [gmul_zero, zero_add, ← gmul_assoc]
      have hcoeff : gmul (gmul (gnat 2) gi) (-gi) = (gnat 2 : GMod p) :=
        Prod.ext (by dsimp [gmul, gnat, gi]; ring) (by dsimp [gmul, gnat, gi]; ring)
      rw [hcoeff]
    have hEE : hmul E E + hone = hsmul (gnat 4) (uinv - hmul uinv uinv) := by
      dsimp only [E]
      rw [add_hmul, hmul_add, hmul_add, hsmul_hmul, hmul_hsmul, hone_hmul,
        hsmul_hmul, hmul_hsmul, hone_hmul, hsmul_hmul, hmul_hsmul, hmul_hone,
        hsmul_hmul, hmul_hsmul]
      funext n
      dsimp only [hsmul, Pi.add_apply, Pi.sub_apply]
      have hc1 : gmul (-gi) (-gi) = (-gone : GMod p) :=
        Prod.ext (by dsimp [gmul, gi, gone]; ring) (by dsimp [gmul, gi, gone]; ring)
      have hc2 : gmul (gmul (gnat 2) gi) (-gi) = (gnat 2 : GMod p) :=
        Prod.ext (by dsimp [gmul, gnat, gi]; ring) (by dsimp [gmul, gnat, gi]; ring)
      have hc3 : gmul (-gi) (gmul (gnat 2) gi) = (gnat 2 : GMod p) :=
        Prod.ext (by dsimp [gmul, gnat, gi]; ring) (by dsimp [gmul, gnat, gi]; ring)
      have hc4 : gmul (gmul (gnat 2) gi) (gmul (gnat 2) gi) = (-gnat 4 : GMod p) :=
        Prod.ext (by dsimp [gmul, gnat, gi]; norm_num) (by dsimp [gmul, gnat, gi]; ring)
      rw [← gmul_assoc (-gi), hc1, ← gmul_assoc (-gi), hc3,
        ← gmul_assoc (gmul (gnat 2) gi), hc2, ← gmul_assoc (gmul (gnat 2) gi), hc4]
      rw [neg_gmul, gone_gmul, neg_gmul]
      have h22 : (gnat 2 : GMod p) + gnat 2 = gnat 4 :=
        Prod.ext (by dsimp [gnat]; norm_num) (by dsimp [gnat]; ring)
      rw [sub_eq_add_neg, gmul_add, gmul_neg, ← h22, add_gmul, add_gmul]
      abel
    rw [hD_E, hEE]
    funext n
    change gmul (gnat 2) (gmul (gnat 2) (uinv n - hmul uinv uinv n)) =
      gmul (gnat 4) (uinv n - hmul uinv uinv n)
    rw [← gmul_assoc]
    have h22 : gmul (gnat 2 : GMod p) (gnat 2) = gnat 4 :=
      Prod.ext (by dsimp [gmul, gnat]; norm_num) (by dsimp [gmul, gnat]; ring)
    rw [h22]
  let G : Hu p := fun n => gnat (zigzag n)
  have hGE : ∀ n : ℕ, G n = E n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 =>
        dsimp [G]; rw [zigzag_zero, hE0, gnat_one]
      | 1 =>
        have hE1 := congrFun hDE 0
        change gmul (gnat 2) (E 1) = hmul E E 0 + hone 0 at hE1
        have hEE0 : hmul E E 0 = gone := by
          simp [hmul, hE0, gnat_one, gmul_gone]
        rw [hEE0] at hE1
        have h2E1 : gmul (gnat 2) (E 1) = gnat 2 := by
          rw [hE1]; exact Prod.ext (by dsimp [hone, gone, gnat]; norm_num) (by dsimp [hone, gone, gnat]; ring)
        have hcancel : gmul (gscal inv2) (gmul (gnat 2) (E 1)) = gmul (gscal inv2) (gnat 2) :=
          congrArg (gmul (gscal inv2)) h2E1
        have hinv2g : gmul (gscal inv2) (gnat 2) = (gone : GMod p) :=
          Prod.ext (by dsimp [gmul, gscal, gnat, gone]; linear_combination h2inv)
                   (by dsimp [gmul, gscal, gnat, gone]; ring)
        rw [← gmul_assoc, hinv2g, gone_gmul] at hcancel
        dsimp [G]; rw [zigzag_one, hcancel, gnat_one]
      | m + 2 =>
        have hrec := zigzag_recurrence (n := m + 1) (by omega)
        have hGrec : gmul (gnat 2) (G (m + 2)) = hmul G G (m + 1) := by
          have hcast : (gnat (2 * zigzag (m + 2)) : GMod p) =
              gnat (∑ k ∈ Finset.range (m + 2), (m + 1).choose k * zigzag k * zigzag (m + 1 - k)) :=
            congrArg (gnat (p := p)) hrec
          have hlhs : gnat (2 * zigzag (m + 2)) = gmul (gnat 2) (G (m + 2)) :=
            Prod.ext (by dsimp [gnat, gmul, G]; push_cast; ring) (by dsimp [gnat, gmul, G]; ring)
          rw [← hlhs, hcast]
          apply Prod.ext
          · change ((∑ k ∈ Finset.range (m + 2), (m + 1).choose k * zigzag k * zigzag (m + 1 - k) : ℕ) : ZMod p) =
              (∑ k ∈ Finset.range (m + 2), gmul (gnat ((m + 1).choose k)) (gmul (G k) (G (m + 1 - k)))).1
            rw [Nat.cast_sum, Prod.fst_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [gmul, gnat, G]; push_cast; ring
          · change (0 : ZMod p) =
              (∑ k ∈ Finset.range (m + 2), gmul (gnat ((m + 1).choose k)) (gmul (G k) (G (m + 1 - k)))).2
            rw [Prod.snd_sum]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            dsimp [gmul, gnat, G]; ring
        have hGG_eq : hmul G G (m + 1) = hmul E E (m + 1) := by
          dsimp [hmul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < m + 2 := Finset.mem_range.mp hk
          rw [ih k hklt, ih (m + 1 - k) (by omega)]
        have hEm := congrFun hDE (m + 1)
        change gmul (gnat 2) (E (m + 2)) = hmul E E (m + 1) + hone (m + 1) at hEm
        have hhone0 : (hone (m + 1) : GMod p) = 0 := by simp [hone]
        rw [hhone0, add_zero] at hEm
        have h2eq : gmul (gnat 2) (G (m + 2)) = gmul (gnat 2) (E (m + 2)) := by
          rw [hGrec, hGG_eq, ← hEm]
        have hinv2g : gmul (gscal inv2) (gnat 2) = (gone : GMod p) :=
          Prod.ext (by dsimp [gmul, gscal, gnat, gone]; linear_combination h2inv)
                   (by dsimp [gmul, gscal, gnat, gone]; ring)
        have hcancel := congrArg (gmul (gscal inv2)) h2eq
        rw [← gmul_assoc, ← gmul_assoc, hinv2g, gone_gmul, gone_gmul] at hcancel
        exact hcancel
  intro n hn
  let D := Nat.lcm (p - 1) 4
  have hS_per : S (n + D) = S n := by
    change (∑ m ∈ Finset.range p, hpow (-w) m) (n + D) = (∑ m ∈ Finset.range p, hpow (-w) m) n
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpow_neg_eq, hpow_hsmul, hpow_expMode_sub_one]
    change gmul (gpow (-gone) m) (gmul (gpow c m)
        ((∑ j ∈ Finset.range (m + 1), hsmul _ (expMode (j • gi))) (n + D))) =
      gmul (gpow (-gone) m) (gmul (gpow c m)
        ((∑ j ∈ Finset.range (m + 1), hsmul _ (expMode (j • gi))) n))
    congr 2
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change gmul _ (expMode (j • gi) (n + D)) = gmul _ (expMode (j • gi) n)
    rw [expMode_periodic hp j n hn]
  have hE_per : E (n + D) = E n := by
    have hh1 : (hone (n + D) : GMod p) = 0 := by simp [hone]; omega
    have hh2 : (hone n : GMod p) = 0 := by simp [hone]; omega
    change gmul (-gi) (hone (n + D)) + gmul (gmul (gnat 2) gi) (gmul cbar (S (n + D))) =
      gmul (-gi) (hone n) + gmul (gmul (gnat 2) gi) (gmul cbar (S n))
    rw [hh1, hh2, hS_per]
  have hG_per : G (n + D) = G n := by rw [hGE, hGE, hE_per]
  have hfst : ((zigzag (n + D) : ℕ) : ZMod p) = ((zigzag n : ℕ) : ZMod p) := congrArg Prod.fst hG_per
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hfst

private theorem zigzag_mod_shift_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (a : ℕ) (ha : 1 ≤ a) (j : ℕ) :
    zigzag (a + j * Nat.lcm (p - 1) 4) ≡ zigzag a [MOD p] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (zigzag_mod_prime_periodic hp hp2 (a + j * Nat.lcm (p - 1) 4) (by omega)).trans ih

/-- Non-consecutive-zero discharge: if an odd prime `p` has no even index `a ∈ [1, lcm (p-1) 4]`
with `p ∣ zigzag a ∧ p ∣ zigzag (a + 1)`, then `p^2` never divides both `zigzag (2k)` and
`zigzag (2k + 1)` for any `k ≥ 1`. -/
theorem no_secTan_of_no_even_zero_pair {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hno : ∀ a : ℕ, 1 ≤ a → a ≤ Nat.lcm (p - 1) 4 → Even a →
      ¬ (p ∣ zigzag a ∧ p ∣ zigzag (a + 1))) :
    ∀ k : ℕ, 1 ≤ k → ¬ (p ^ 2 ∣ zigzag (2 * k) ∧ p ^ 2 ∣ zigzag (2 * k + 1)) := by
  intro k hk ⟨h0, h1⟩
  let D := Nat.lcm (p - 1) 4
  have hDpos : 0 < D := Nat.lcm_pos (by have := hp.two_le; omega) (by decide)
  have hDeven : Even D := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (Nat.dvd_lcm_right (p - 1) 4))
  let q := (2 * k - 1) / D
  let r := (2 * k - 1) % D
  let a := r + 1
  have ha1 : 1 ≤ a := by omega
  have haD : a ≤ D := by
    have hlt : r < D := Nat.mod_lt _ hDpos
    omega
  have h2k_eq : 2 * k = a + q * D := by
    have hdiv := Nat.div_add_mod (2 * k - 1) D
    dsimp [a, q, r]
    have hmul : D * ((2 * k - 1) / D) = ((2 * k - 1) / D) * D := Nat.mul_comm _ _
    omega
  have ha_even : Even a := by
    rcases hDeven with ⟨d, hd⟩
    have hmul2 : q * D = 2 * (q * d) := by rw [hd]; ring
    have h2k_eq2 : 2 * k = a + 2 * (q * d) := by rw [← hmul2]; exact h2k_eq
    exact ⟨k - q * d, by omega⟩
  have hc0 : zigzag (2 * k) ≡ zigzag a [MOD p] := by
    rw [h2k_eq]; exact zigzag_mod_shift_mul hp hp2 a ha1 q
  have hc1 : zigzag (2 * k + 1) ≡ zigzag (a + 1) [MOD p] := by
    have h2k1 : 2 * k + 1 = (a + 1) + q * D := by omega
    rw [h2k1]; exact zigzag_mod_shift_mul hp hp2 (a + 1) (by omega) q
  have hp0 : p ∣ zigzag a := by
    have hp0' : p ∣ zigzag (2 * k) := dvd_trans (dvd_pow_self p (by decide)) h0
    exact (Nat.ModEq.dvd_iff hc0 dvd_rfl).mp hp0'
  have hp1 : p ∣ zigzag (a + 1) := by
    have hp1' : p ∣ zigzag (2 * k + 1) := dvd_trans (dvd_pow_self p (by decide)) h1
    exact (Nat.ModEq.dvd_iff hc1 dvd_rfl).mp hp1'
  exact hno a ha1 haD ha_even ⟨hp0, hp1⟩

end HurwitzModP

section CertifiedSmallPrimes

private def nextPascalMod (p : ℕ) (r : List ℕ) : List ℕ :=
  (1 % p) :: ((List.zipWith (fun a b => (a + b) % p) r r.tail) ++ [1 % p])

private def pascalMod (p : ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | n + 1 => nextPascalMod p (pascalMod p n)

private theorem length_nextPascalMod (p : ℕ) (r : List ℕ) (hr : 1 ≤ r.length) :
    (nextPascalMod p r).length = r.length + 1 := by
  cases r with
  | nil => simp at hr
  | cons x xs =>
    simp only [nextPascalMod, List.tail_cons, List.length_cons, List.length_append,
      List.length_zipWith, List.length_nil]
    have hmin : min (xs.length + 1) xs.length = xs.length := Nat.min_eq_right (by omega)
    omega

private theorem length_pascalMod (p n : ℕ) : (pascalMod p n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascalMod, length_nextPascalMod p _ (by omega), ih]

private theorem getD_pascalMod (p n : ℕ) :
    ∀ k ≤ n, (pascalMod p n).getD k 0 = n.choose k % p := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; simp [pascalMod]
  | succ n ih =>
    intro k hk
    have hlen : (pascalMod p n).length = n + 1 := length_pascalMod p n
    cases hpm : pascalMod p n with
    | nil => rw [hpm] at hlen; simp at hlen
    | cons x xs =>
      have hxlen : xs.length = n := by rw [hpm] at hlen; simpa using hlen
      have hget : ∀ j ≤ n, (x :: xs).getD j 0 = n.choose j % p := fun j hj => by
        rw [← hpm]; exact ih j hj
      rw [pascalMod, hpm, nextPascalMod, List.tail_cons]
      have hzlen : (List.zipWith (fun a b => (a + b) % p) (x :: xs) xs).length = n := by
        simp [List.length_zipWith, hxlen]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getD_cons_succ]
        by_cases hkn : k' < n
        · rw [List.getD_eq_getElem _ _ (by simp [hzlen]; omega)]
          rw [List.getElem_append_left (by omega)]
          rw [List.getElem_zipWith]
          have h1 : (x :: xs)[k']'(by simp [hxlen]; omega) = n.choose k' % p := by
            rw [← List.getD_eq_getElem _ 0 (by simp [hxlen]; omega)]
            exact hget k' (by omega)
          have h2 : xs[k']'(by omega) = n.choose (k' + 1) % p := by
            have := hget (k' + 1) (by omega)
            rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)] at this
            exact this
          rw [h1, h2, ← Nat.add_mod, Nat.choose_succ_succ]
        · have hk_eq : k' = n := by omega
          subst hk_eq
          rw [List.getD_eq_getElem _ _ (by simp [hzlen])]
          rw [List.getElem_append_right (by omega)]
          simp [hzlen, Nat.choose_self]

private def foldAndreRow (p : ℕ) (L row : List ℕ) (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl
    (fun acc k => (acc + row.getD k 0 * L.getD k 0 * L.getD (n - k) 0) % p) 0

private theorem foldl_mod_eq (p : ℕ) (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    l.foldl (fun acc k => (acc + f k) % p) (init % p) = (init + (l.map f).sum) % p := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 : (init % p + f x) % p = (init + f x) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, ih (init + f x), Nat.add_assoc]

private theorem list_sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem foldAndreRow_eq_sum (p : ℕ) (L : List ℕ) (n : ℕ) :
    foldAndreRow p L (pascalMod p n) n =
      (∑ k ∈ Finset.range (n + 1), n.choose k * L.getD k 0 * L.getD (n - k) 0) % p := by
  unfold foldAndreRow
  have hfold := foldl_mod_eq p (fun k => (pascalMod p n).getD k 0 * L.getD k 0 * L.getD (n - k) 0)
    (List.range (n + 1)) 0
  simp only [Nat.zero_mod, zero_add] at hfold
  rw [hfold]
  have hsum : ((List.range (n + 1)).map
      (fun k => (pascalMod p n).getD k 0 * L.getD k 0 * L.getD (n - k) 0)).sum =
      ∑ k ∈ Finset.range (n + 1), (pascalMod p n).getD k 0 * L.getD k 0 * L.getD (n - k) 0 :=
    list_sum_map_range _ (n + 1)
  rw [hsum]
  -- Reduce modulo p inside Finset.sum
  have hmod : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ n) →
      (∑ k ∈ s, (pascalMod p n).getD k 0 * L.getD k 0 * L.getD (n - k) 0) % p =
      (∑ k ∈ s, n.choose k * L.getD k 0 * L.getD (n - k) 0) % p := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod]
      have ha_le : a ≤ n := hs a (Finset.mem_insert_self a s)
      have hterm : ((pascalMod p n).getD a 0 * L.getD a 0 * L.getD (n - a) 0) % p =
          (n.choose a * L.getD a 0 * L.getD (n - a) 0) % p := by
        rw [getD_pascalMod p n a ha_le]
        simp [Nat.mul_mod]
      rw [hterm, ih fun k hk => hs k (Finset.mem_insert_of_mem hk), ← Nat.add_mod]
  exact hmod (Finset.range (n + 1)) fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

private def checkAndreRows (p : ℕ) (L : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | steps + 1, n, row =>
    ((2 * L.getD (n + 1) 0) % p == foldAndreRow p L row n) &&
      checkAndreRows p L steps (n + 1) (nextPascalMod p row)

private def checkTable (p D : ℕ) (L : List ℕ) : Bool :=
  (L.getD 0 0 == 1 % p) && (L.getD 1 0 == 1 % p) &&
    checkAndreRows p L D 1 (pascalMod p 1)

private def checkNoEvenZeroPair (D : ℕ) (L : List ℕ) : Bool :=
  (List.range (D / 2)).all fun j =>
    let a := 2 * (j + 1)
    L.getD a 0 != 0 || L.getD (a + 1) 0 != 0

private theorem checkAndreRows_spec (p : ℕ) (L : List ℕ) :
    ∀ steps n, checkAndreRows p L steps n (pascalMod p n) = true →
      ∀ j < steps, (2 * L.getD (n + j + 1) 0) % p = foldAndreRow p L (pascalMod p (n + j)) (n + j) := by
  intro steps
  induction steps with
  | zero => intro _ _ j hj; omega
  | succ steps ih =>
    intro n h j hj
    simp only [checkAndreRows, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hnext := ih (n + 1) (by simpa [pascalMod] using h.2) j' (by omega)
      have heq1 : n + 1 + j' + 1 = n + (j' + 1) + 1 := by omega
      have heq2 : n + 1 + j' = n + (j' + 1) := by omega
      simpa [heq1, heq2] using hnext

private theorem zigzag_mod_eq_of_checkTable {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (L : List ℕ) (hchk : checkTable p D L = true) :
    ∀ i ≤ D + 1, zigzag i % p = L.getD i 0 % p := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [checkTable, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨h0, h1⟩, hrows⟩
  have hspec := checkAndreRows_spec p L D 1 hrows
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [zigzag_zero, h0, Nat.mod_mod]
    | 1 => rw [zigzag_one, h1, Nat.mod_mod]
    | m + 2 =>
      have hmD : m < D := by omega
      have hrow := hspec m hmD
      have hm1 : 1 + m + 1 = m + 2 := by omega
      have hm2 : 1 + m = m + 1 := by omega
      rw [hm1, hm2, foldAndreRow_eq_sum] at hrow
      have hrec := zigzag_recurrence (n := m + 1) (by omega)
      have hsum_eq : (∑ k ∈ Finset.range (m + 2), (m + 1).choose k * zigzag k * zigzag (m + 1 - k)) % p =
          (∑ k ∈ Finset.range (m + 2), (m + 1).choose k * L.getD k 0 * L.getD (m + 1 - k) 0) % p := by
        have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ m + 1) →
            (∑ k ∈ s, (m + 1).choose k * zigzag k * zigzag (m + 1 - k)) % p =
            (∑ k ∈ s, (m + 1).choose k * L.getD k 0 * L.getD (m + 1 - k) 0) % p := by
          intro s hs
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod]
            have ha_le : a ≤ m + 1 := hs a (Finset.mem_insert_self a s)
            have hza : zigzag a % p = L.getD a 0 % p := ih a (by omega) (by omega)
            have hzb : zigzag (m + 1 - a) % p = L.getD (m + 1 - a) 0 % p := ih (m + 1 - a) (by omega) (by omega)
            have ht : ((m + 1).choose a * zigzag a * zigzag (m + 1 - a)) % p =
                ((m + 1).choose a * L.getD a 0 * L.getD (m + 1 - a) 0) % p := by
              rw [Nat.mul_mod, Nat.mul_mod _ (zigzag a), hza, hzb, ← Nat.mul_mod _ (L.getD a 0), ← Nat.mul_mod]
            rw [ht, ihs fun k hk => hs k (Finset.mem_insert_of_mem hk), ← Nat.add_mod]
        exact hgen _ fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h2eq : (2 * zigzag (m + 2)) % p = (2 * L.getD (m + 2) 0) % p := by
        rw [hrec, hsum_eq, ← hrow]
      have hcast : ((2 * zigzag (m + 2) : ℕ) : ZMod p) = ((2 * L.getD (m + 2) 0 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr h2eq
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have hle := Nat.le_of_dvd (by decide) hd
        have hge := hp.two_le
        omega
      push_cast at hcast
      have hz := mul_left_cancel₀ h2ne hcast
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mp hz

private theorem no_secTan_of_cert {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : Nat.lcm (p - 1) 4 = D) (L : List ℕ)
    (hchk : checkTable p D L = true) (hno : checkNoEvenZeroPair D L = true)
    (hLlt : ∀ a ≤ D + 1, L.getD a 0 < p) :
    ∀ k : ℕ, 1 ≤ k → ¬ (p ^ 2 ∣ zigzag (2 * k) ∧ p ^ 2 ∣ zigzag (2 * k + 1)) := by
  apply no_secTan_of_no_even_zero_pair hp hp2
  intro a ha1 haD ha_even ⟨hd0, hd1⟩
  rw [hD] at haD
  rcases ha_even with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m - 1 < D / 2 := by omega
  have hall := List.all_eq_true.mp hno (m - 1) (List.mem_range.mpr hm_lt)
  have ha_eq : 2 * (m - 1 + 1) = a := by omega
  simp only [ha_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hall
  have hmod0 : zigzag a % p = L.getD a 0 := by
    rw [zigzag_mod_eq_of_checkTable hp hp2 L hchk a (by omega), Nat.mod_eq_of_lt (hLlt a (by omega))]
  have hmod1 : zigzag (a + 1) % p = L.getD (a + 1) 0 := by
    rw [zigzag_mod_eq_of_checkTable hp hp2 L hchk (a + 1) (by omega), Nat.mod_eq_of_lt (hLlt (a + 1) (by omega))]
  have hz0 : L.getD a 0 = 0 := by rw [← hmod0]; exact Nat.mod_eq_zero_of_dvd hd0
  have hz1 : L.getD (a + 1) 0 = 0 := by rw [← hmod1]; exact Nat.mod_eq_zero_of_dvd hd1
  rcases hall with h | h
  · exact h hz0
  · exact h hz1

private def checkCert (p D : ℕ) (L : List ℕ) : Bool :=
  checkTable p D L && checkNoEvenZeroPair D L && (List.range (D + 2)).all fun a => L.getD a 0 < p

private theorem no_secTan_of_checkCert {p D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : Nat.lcm (p - 1) 4 = D) (L : List ℕ) (hcert : checkCert p D L = true) :
    ∀ k : ℕ, 1 ≤ k → ¬ (p ^ 2 ∣ zigzag (2 * k) ∧ p ^ 2 ∣ zigzag (2 * k + 1)) := by
  simp only [checkCert, Bool.and_eq_true] at hcert
  refine no_secTan_of_cert hp hp2 hD L hcert.1.1 hcert.1.2 fun a ha => ?_
  have h := List.all_eq_true.mp hcert.2 a (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp h

private def tbl5 : List ℕ := [1, 1, 1, 2, 0, 1]
private def tbl7 : List ℕ := [1, 1, 1, 2, 5, 2, 5, 6, 6, 5, 2, 5, 2, 1]
private def tbl11 : List ℕ := [1, 1, 1, 2, 5, 5, 6, 8, 10, 5, 9, 10, 10, 9, 6, 6, 5, 3, 1, 6, 2, 1]
private def tbl13 : List ℕ := [1, 1, 1, 2, 5, 3, 9, 12, 7, 6, 3, 10, 0, 1]
private def tbl17 : List ℕ := [1, 1, 1, 2, 5, 16, 10, 0, 8, 14, 14, 5, 3, 13, 9, 4, 0, 1]
private def tbl19 : List ℕ := [1, 1, 1, 2, 5, 16, 4, 6, 17, 13, 0, 12, 15, 12, 4, 5, 7, 3, 17, 18, 18, 17, 14, 3, 15, 13, 2, 6, 0, 7, 4, 7, 15, 14, 12, 16, 2, 1]
private def tbl23 : List ℕ := [1, 1, 1, 2, 5, 16, 15, 19, 5, 1, 13, 6, 12, 20, 17, 1, 16, 9, 17, 12, 22, 17, 21, 22, 22, 21, 18, 7, 8, 4, 18, 22, 10, 17, 11, 3, 6, 22, 7, 14, 6, 11, 1, 6, 2, 1]
private def tbl29 : List ℕ := [1, 1, 1, 2, 5, 16, 3, 11, 22, 19, 3, 21, 23, 5, 17, 25, 17, 20, 1, 22, 17, 28, 1, 28, 2, 18, 3, 28, 0, 1]
private def tbl31 : List ℕ := [1, 1, 1, 2, 5, 16, 30, 24, 21, 0, 22, 20, 30, 20, 12, 6, 26, 13, 28, 0, 14, 12, 0, 15, 25, 3, 22, 3, 22, 6, 29, 30, 30, 29, 26, 15, 1, 7, 10, 0, 9, 11, 1, 11, 19, 25, 5, 18, 3, 0, 17, 19, 0, 16, 6, 28, 9, 28, 9, 25, 2, 1]
private def tbl37 : List ℕ := [1, 1, 1, 2, 5, 16, 24, 13, 16, 18, 16, 35, 26, 17, 23, 12, 31, 24, 33, 22, 26, 24, 21, 1, 36, 17, 10, 6, 29, 32, 17, 0, 16, 14, 4, 36, 0, 1]
private def tbl41 : List ℕ := [1, 1, 1, 2, 5, 16, 20, 26, 32, 23, 9, 3, 4, 9, 39, 7, 35, 35, 1, 0, 16, 28, 20, 21, 17, 32, 19, 30, 8, 35, 40, 36, 39, 37, 11, 17, 7, 25, 4, 18, 0, 1]

private theorem cert_5 : checkCert 5 4 tbl5 = true := by decide +kernel
private theorem cert_7 : checkCert 7 12 tbl7 = true := by decide +kernel
private theorem cert_11 : checkCert 11 20 tbl11 = true := by decide +kernel
private theorem cert_13 : checkCert 13 12 tbl13 = true := by decide +kernel
private theorem cert_17 : checkCert 17 16 tbl17 = true := by decide +kernel
private theorem cert_19 : checkCert 19 36 tbl19 = true := by decide +kernel
private theorem cert_23 : checkCert 23 44 tbl23 = true := by decide +kernel
private theorem cert_29 : checkCert 29 28 tbl29 = true := by decide +kernel
private theorem cert_31 : checkCert 31 60 tbl31 = true := by decide +kernel
private theorem cert_37 : checkCert 37 36 tbl37 = true := by decide +kernel
private theorem cert_41 : checkCert 41 40 tbl41 = true := by decide +kernel

private theorem prime_lt_43_cases (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h43 : p < 43) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
    p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 := by
  interval_cases p <;> first | exact absurd hp (by decide) | simp

end CertifiedSmallPrimes

/-- The smallest prime `p = 43` admitting consecutive even-odd mod-`p` zeros (`43 ∣ E_12, E_13`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 * k < 3 + (43 : ℕ) ^ 2 * Nat.lcm (43 - 1) 4 →
    ¬ ((43 : ℕ) ^ 2 ∣ zigzag (2 * k) ∧ (43 : ℕ) ^ 2 ∣ zigzag (2 * k + 1))

/-- Primes `p ≥ 47` admitting a consecutive even-odd mod-`p` zero pair in the first mod-`p` period. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 47 ≤ p →
    (∃ a : ℕ, 1 ≤ a ∧ a ≤ Nat.lcm (p - 1) 4 ∧ Even a ∧ p ∣ zigzag a ∧ p ∣ zigzag (a + 1)) →
    ∀ k : ℕ, 1 ≤ k → 2 * k < 3 + p ^ 2 * Nat.lcm (p - 1) 4 →
      ¬ (p ^ 2 ∣ zigzag (2 * k) ∧ p ^ 2 ∣ zigzag (2 * k + 1))

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1.H2 := by
  intro h43 hge47 p hp h5 k hk hwin
  by_cases hlt43 : p < 43
  · rcases prime_lt_43_cases p hp h5 hlt43 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl5 cert_5 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl7 cert_7 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl11 cert_11 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl13 cert_13 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl17 cert_17 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl19 cert_19 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl23 cert_23 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl29 cert_29 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl31 cert_31 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl37 cert_37 k hk
    · exact no_secTan_of_checkCert hp (by decide) (by decide) tbl41 cert_41 k hk
  · have hge43 : 43 ≤ p := by omega
    rcases eq_or_lt_of_le hge43 with rfl | hgt43
    · exact h43 k hk hwin
    · have h47 : 47 ≤ p := by
        have h44 : p ≠ 44 := fun h => (by decide : ¬ Nat.Prime 44) (h ▸ hp)
        have h45 : p ≠ 45 := fun h => (by decide : ¬ Nat.Prime 45) (h ▸ hp)
        have h46 : p ≠ 46 := fun h => (by decide : ¬ Nat.Prime 46) (h ▸ hp)
        omega
      by_cases hex : ∃ a : ℕ, 1 ≤ a ∧ a ≤ Nat.lcm (p - 1) 4 ∧ Even a ∧ p ∣ zigzag a ∧ p ∣ zigzag (a + 1)
      · exact hge47 p hp h47 hex k hk hwin
      · push Not at hex
        exact no_secTan_of_no_even_zero_pair hp (by omega)
          (fun a ha1 haD hae ⟨hd0, hd1⟩ => hex a ha1 haD hae hd0 hd1) k hk

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1
