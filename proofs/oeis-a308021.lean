import OMAStatements.S_oeis_a308021
import Mathlib
namespace OMA.Aux308021

theorem sum_lb (k : ℕ) (S : Finset ℕ) (h : ∀ v ∈ S, k * (S.filter (· ≤ v)).card ≤ v) :
    k * S.card * (S.card + 1) ≤ 2 * ∑ v ∈ S, v := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have h1 : ∀ v ∈ s, k * (s.filter (· ≤ v)).card ≤ v := by
      intro v hv
      have := h v (Finset.mem_insert_of_mem hv)
      have he : (insert a s).filter (· ≤ v) = s.filter (· ≤ v) := by
        rw [Finset.filter_insert]
        have : ¬ a ≤ v := not_le.mpr (ha v hv)
        simp [this]
      rwa [he] at this
    have h2 := h a (Finset.mem_insert_self a s)
    have he2 : (insert a s).filter (· ≤ a) = insert a s := by
      apply Finset.filter_true_of_mem
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_refl _
      · exact (ha x hx).le
    rw [he2, Finset.card_insert_of_notMem hna] at h2
    rw [Finset.card_insert_of_notMem hna, Finset.sum_insert hna]
    have := ih h1
    nlinarith

/-- positive distinct naturals -/
theorem sum_pos_lb (S : Finset ℕ) (h : ∀ v ∈ S, 1 ≤ v) :
    S.card * (S.card + 1) ≤ 2 * ∑ v ∈ S, v := by
  have := sum_lb 1 S (fun v hv => by
    rw [one_mul]
    calc (S.filter (· ≤ v)).card ≤ (Finset.Icc 1 v).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          simp [h x hx.1, hx.2]
      _ = v := by simp)
  simpa using this

theorem sum_inj_lb (Q : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f Q) (h : ∀ v ∈ Q, 1 ≤ f v) :
    Q.card * (Q.card + 1) ≤ 2 * ∑ v ∈ Q, f v := by
  have := sum_pos_lb (Q.image f) (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact h v hv)
  rwa [Finset.card_image_of_injOn hf, Finset.sum_image hf] at this


theorem gauss (X : ℕ) : 2 * ∑ v ∈ Finset.Icc 1 X, v = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

def Asc (s : ℕ → ℕ) (X : ℕ) : ℕ := ((Finset.Icc 1 X).filter (fun v => v < s v)).card

theorem asc_step (s : ℕ → ℕ) (Y v : ℕ) (hY : Y < v) (hv : v < s v) : Asc s Y + 1 ≤ Asc s v := by
  unfold Asc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, le_refl _⟩, hv⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩

theorem lemma1 (s d : ℕ → ℕ)
    (hs : ∀ v w, 1 ≤ v → 1 ≤ w → s v = s w → v = w)
    (hd : ∀ v w, 1 ≤ v → 1 ≤ w → d v = d w → v = w)
    (hpos : ∀ v, 1 ≤ v → 1 ≤ s v ∧ 1 ≤ d v)
    (hsd : ∀ v, 1 ≤ v → s v = v + d v ∨ s v + d v = v)
    (C : ℕ) (hC : ∀ X, 2 * Asc s X ≤ X + C) : False := by
  -- choose Y0
  obtain ⟨Y0, hY0⟩ : ∃ Y0, ∀ v, Y0 < v → v < s v → C ≤ 2 * Asc s Y0 := by
    by_cases hex : ∃ Y, C ≤ 2 * Asc s Y
    · obtain ⟨Y, hY⟩ := hex
      exact ⟨Y, fun _ _ _ => hY⟩
    · push Not at hex
      have hb : ∃ m, ∀ Z, Asc s Z ≤ m := ⟨C, fun Z => by have := hex Z; omega⟩
      classical
      have hm := Nat.find_spec hb
      by_cases h0 : Nat.find hb = 0
      · refine ⟨0, fun v hv hsv => ?_⟩
        have := asc_step s 0 v hv hsv
        have := hm v
        omega
      · have : ¬ ∀ Z, Asc s Z ≤ Nat.find hb - 1 := Nat.find_min hb (by omega)
        push Not at this
        obtain ⟨Z, hZ⟩ := this
        refine ⟨Z, fun v hv hsv => ?_⟩
        have := asc_step s Z v hv hsv
        have := hm v
        omega
  classical
  set E := ∑ v ∈ Finset.Icc 1 Y0, 2 * d v with hE
  set X := 2 * E + 1 with hX
  set P := (Finset.Icc 1 X).filter (fun v => Y0 < v ∧ v < s v) with hP
  set Q := (Finset.Icc 1 X).filter (fun v => ¬ (Y0 < v ∧ v < s v)) with hQ
  have hpq : P.card + Q.card = X := by
    rw [hP, hQ, Finset.card_filter_add_card_filter_not]; simp
  have hsum : ∑ v ∈ P, v + ∑ v ∈ Q, v = ∑ v ∈ Finset.Icc 1 X, v := by
    rw [hP, hQ, Finset.sum_filter_add_sum_filter_not]
  have hg := gauss X
  -- P bound
  have hPb : 2 * P.card * (P.card + 1) ≤ 2 * ∑ v ∈ P, v := by
    apply sum_lb
    intro v hv
    rw [hP, Finset.mem_filter, Finset.mem_Icc] at hv
    have hc := hY0 v hv.2.1 hv.2.2
    have hAv := hC v
    have hsub : (P.filter (· ≤ v)) ∪ ((Finset.Icc 1 Y0).filter (fun w => w < s w)) ⊆
        (Finset.Icc 1 v).filter (fun w => w < s w) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [hP, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.2.2⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
    have hdis : Disjoint (P.filter (· ≤ v)) ((Finset.Icc 1 Y0).filter (fun w => w < s w)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [hP, Finset.mem_filter, Finset.mem_Icc] at hx hx'
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at this
    unfold Asc at hc hAv
    omega
  -- Q bounds
  have hQpos : ∀ v ∈ Q, 1 ≤ v := by
    intro v hv; simp only [hQ, Finset.mem_filter, Finset.mem_Icc] at hv; exact hv.1.1
  have hT := sum_inj_lb Q s (fun v hv w hw h => hs v w (hQpos v hv) (hQpos w hw) h)
    (fun v hv => (hpos v (hQpos v hv)).1)
  have hU := sum_inj_lb Q d (fun v hv w hw h => hd v w (hQpos v hv) (hQpos w hw) h)
    (fun v hv => (hpos v (hQpos v hv)).2)
  have hQs : ∑ v ∈ Q, (s v + d v) ≤ ∑ v ∈ Q, (v + if v ≤ Y0 then 2 * d v else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    have h1 := hQpos v hv
    simp only [hQ, Finset.mem_filter] at hv
    have h2 := (hpos v h1).2
    rcases hsd v h1 with h | h
    · split_ifs with hy
      · omega
      · exfalso; apply hv.2; omega
    · split_ifs <;> omega
  have hQe : ∑ v ∈ Q, (if v ≤ Y0 then 2 * d v else 0) ≤ E := by
    rw [← Finset.sum_filter, hE]
    apply Finset.sum_le_sum_of_subset
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨hQpos x hx.1, hx.2⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hQs
  have hsq : (P.card + Q.card) ^ 2 ≤ 2 * (P.card ^ 2 + Q.card ^ 2) := by
    zify; nlinarith [sq_nonneg ((P.card : ℤ) - Q.card)]
  rw [hpq] at hsq
  nlinarith

end OMA.Aux308021

namespace OMA.Aux308021
open OMA.S_oeis_a308021

section
variable {R a : ℕ → ℕ} (hW : Walk R a)
include hW

theorem w_pos : ∀ t, 1 ≤ t → 0 < R t := by
  intro t ht
  rcases Nat.lt_or_ge t 2 with h | h
  · have : t = 1 := by omega
    subst this; rw [hW.1]; norm_num
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact ((hW.2 s (by omega)).1.1).1

theorem w_inj : ∀ i t, 1 ≤ i → i < t → R i ≠ R t := by
  intro i t hi hit
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact ((hW.2 s (by omega)).1.1).2.1 i hi (by omega)

theorem w_inj' : ∀ i t, 1 ≤ i → 1 ≤ t → R i = R t → i = t := by
  intro i t hi ht h
  rcases lt_trichotomy i t with h' | h' | h'
  · exact absurd h (w_inj hW i t hi h')
  · exact h'
  · exact absurd h.symm (w_inj hW t i ht h')

theorem w_dinj : ∀ k t, 1 ≤ k → 1 ≤ t → a (R k) = a (R t) → k = t := by
  intro k t hk ht h
  rcases lt_trichotomy k t with h' | h' | h'
  · exact absurd h ((hW.2 t ht).2.2.1 k hk h')
  · exact h'
  · exact absurd h.symm ((hW.2 k hk).2.2.1 t ht h')

theorem w_apos : ∀ t, 1 ≤ t → 0 < a (R t) := fun t ht => (hW.2 t ht).2.1

theorem w_move : ∀ t, 1 ≤ t → (R (t + 1) + a (R t) = R t ∨ R (t + 1) = R t + a (R t)) :=
  fun t ht => (hW.2 t ht).2.2.2

theorem w_greedy : ∀ t, 1 ≤ t → ∀ m d, 0 < m → (∀ i, 1 ≤ i → i ≤ t → R i ≠ m) → 0 < d →
    (∀ k, 1 ≤ k → k < t → a (R k) ≠ d) → (m + d = R t ∨ m = R t + d) → R (t + 1) ≤ m := by
  intro t ht m d hm hv hd hu hmd
  exact (hW.2 t ht).1.2 ⟨hm, hv, d, hd, hu, hmd⟩

theorem w_unbdd : ∀ M, ∃ t, 1 ≤ t ∧ M < R t := by
  intro M
  by_contra hcon
  push Not at hcon
  have : (Finset.Icc 1 (M + 1)).card ≤ (Finset.Icc 1 M).card := by
    apply Finset.card_le_card_of_injOn R
    · intro t ht
      simp only [Finset.coe_Icc, Set.mem_Icc] at ht
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨w_pos hW t ht.1, hcon t ht.1⟩
    · intro i hi t ht h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi ht
      exact w_inj' hW i t hi.1 ht.1 h
  simp at this


theorem w_cover : ∀ n, 1 ≤ n → ∃ t, 1 ≤ t ∧ R t = n := by
  by_contra hcon
  push Not at hcon
  classical
  have hex : ∃ u, 1 ≤ u ∧ ∀ t, 1 ≤ t → R t ≠ u := hcon
  set u := Nat.find hex with hu
  have hu1 : 1 ≤ u := (Nat.find_spec hex).1
  have hu2 : ∀ t, 1 ≤ t → R t ≠ u := (Nat.find_spec hex).2
  have hbelow : ∀ w, 1 ≤ w → w < u → ∃ t, 1 ≤ t ∧ R t = w := by
    intro w hw hwu
    have := Nat.find_min hex hwu
    push Not at this
    exact this hw
  -- T0
  have hT : ∀ n, ∃ T0, ∀ w, 1 ≤ w → w < n → n ≤ u → ∃ t, 1 ≤ t ∧ t ≤ T0 ∧ R t = w := by
    intro n
    induction n with
    | zero => exact ⟨0, fun w _ hw => absurd hw (by omega)⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases hn : n + 1 ≤ u ∧ 1 ≤ n
      · obtain ⟨t, ht1, htn⟩ := hbelow n hn.2 (by omega)
        refine ⟨max T t, fun w hw hwn hnu => ?_⟩
        rcases Nat.lt_or_ge w n with h | h
        · obtain ⟨t', h1, h2, h3⟩ := hT w hw h (by omega)
          exact ⟨t', h1, le_trans h2 (le_max_left _ _), h3⟩
        · exact ⟨t, ht1, le_max_right _ _, by rw [htn]; omega⟩
      · refine ⟨T, fun w hw hwn hnu => ?_⟩
        exact hT w hw (by omega) (by omega)
  obtain ⟨T0, hT0⟩ := hT u
  set B := (Finset.Icc 1 T0).sup (fun k => a (R k)) with hB
  set Mr := (Finset.Icc 1 T0).sup R with hMr
  set M := u + B + Mr with hM
  have hexM := w_unbdd hW M
  set t := Nat.find hexM with ht
  have ht1 : 1 ≤ t := (Nat.find_spec hexM).1
  have htM : M < R t := (Nat.find_spec hexM).2
  have hrec : ∀ i, 1 ≤ i → i < t → R i ≤ M := by
    intro i hi hit
    have := Nat.find_min hexM hit
    push Not at this
    exact this hi
  have hRle : ∀ i, 1 ≤ i → i ≤ T0 → R i ≤ Mr := by
    intro i hi hiT
    exact Finset.le_sup (f := R) (Finset.mem_Icc.mpr ⟨hi, hiT⟩)
  have haleB : ∀ i, 1 ≤ i → i ≤ T0 → a (R i) ≤ B := by
    intro i hi hiT
    exact Finset.le_sup (f := fun k => a (R k)) (Finset.mem_Icc.mpr ⟨hi, hiT⟩)
  have hTt : T0 < t := by
    by_contra h
    have := hRle t ht1 (by omega)
    omega
  -- the difference R t - u was used
  have hused : ∃ k, 1 ≤ k ∧ k < t ∧ a (R k) = R t - u := by
    by_contra hnu
    push Not at hnu
    have hle := w_greedy hW t ht1 u (R t - u) (by omega)
      (fun i hi _ => hu2 i hi) (by omega) (fun k hk hkt => hnu k hk hkt) (Or.inl (by omega))
    have hne : R (t + 1) ≠ u := hu2 (t + 1) (by omega)
    have hp := w_pos hW (t + 1) (by omega)
    obtain ⟨j, hj1, hjT, hjR⟩ := hT0 (R (t + 1)) hp (by omega) le_rfl
    exact w_inj hW j (t + 1) hj1 (by omega) hjR
  obtain ⟨k, hk1, hkt, hka⟩ := hused
  have hmv := w_move hW k hk1
  -- an endpoint is below u
  have hlow : ∃ j, 1 ≤ j ∧ (j = k ∨ j = k + 1) ∧ R j < u := by
    rcases Nat.lt_or_ge (k + 1) t with hk2 | hk2
    · have h1 := hrec k hk1 hkt
      have h2 := hrec (k + 1) (by omega) hk2
      rcases hmv with h | h
      · exact ⟨k + 1, by omega, Or.inr rfl, by omega⟩
      · exact ⟨k, hk1, Or.inl rfl, by omega⟩
    · have hkt' : k + 1 = t := by omega
      have h1 := hrec k hk1 hkt
      rw [hkt'] at hmv
      rcases hmv with h | h
      · omega
      · exfalso; apply hu2 k hk1; omega
  obtain ⟨j, hj1, hjk, hjR⟩ := hlow
  obtain ⟨j', hj'1, hj'T, hj'R⟩ := hT0 (R j) (w_pos hW j hj1) hjR le_rfl
  have hjj : j' = j := w_inj' hW j' j hj'1 hj1 hj'R
  have hkT : k ≤ T0 := by omega
  have := haleB k hk1 hkT
  omega


theorem w_surj : ∀ h, 1 ≤ h → ∃ n, 1 ≤ n ∧ a n = h := by
  intro h hh
  by_contra hno
  push Not at hno
  have hc := w_cover hW
  choose! τ hτ1 hτR using hc
  set s : ℕ → ℕ := fun v => R (τ v + 1) with hs
  have hdinj : ∀ v w, 1 ≤ v → 1 ≤ w → a v = a w → v = w := by
    intro v w hv hw hvw
    rw [← hτR v hv, ← hτR w hw] at hvw ⊢
    rw [w_dinj hW _ _ (hτ1 v hv) (hτ1 w hw) hvw]
  have hfin : Set.Finite {v | 1 ≤ v ∧ a v ≤ h} := by
    apply Set.Finite.of_finite_image (f := a)
    · apply (Set.finite_Iic h).subset
      rintro _ ⟨v, hv, rfl⟩
      exact hv.2
    · intro v hv w hw hvw
      exact hdinj v w hv.1 hw.1 hvw
  obtain ⟨L0, hL0⟩ := hfin.bddAbove
  set L := L0 + 1 with hL
  have hbig : ∀ v, L ≤ v → h < a v := by
    intro v hv
    by_contra hle
    push Not at hle
    have := hL0 ⟨(by omega : 1 ≤ v), hle⟩
    omega
  have hkey : ∀ v, L ≤ v → v < s v → s (v + h) < v + h := by
    intro v hv hvs
    have hv1 : 1 ≤ v := by omega
    set t := τ v with ht
    have ht1 : 1 ≤ t := hτ1 v hv1
    have hRt : R t = v := hτR v hv1
    have hmv := w_move hW t ht1
    rw [hRt] at hmv
    have hav := hbig v hv
    have hsv : s v = R (t + 1) := rfl
    have hup : R (t + 1) = v + a v := by
      rcases hmv with h1 | h1
      · omega
      · exact h1
    have hcl : ∃ i, 1 ≤ i ∧ i < t ∧ R i = v + h := by
      by_contra hn
      push Not at hn
      have := w_greedy hW t ht1 (v + h) h (by omega)
        (fun i hi hit => by
          rcases Nat.lt_or_ge i t with h1 | h1
          · exact hn i hi h1
          · have : i = t := by omega
            subst this; omega)
        (by omega) (fun k hk _ => hno (R k) (w_pos hW k hk)) (Or.inr (by omega))
      omega
    obtain ⟨i, hi1, hit, hRi⟩ := hcl
    have hle := w_greedy hW i hi1 v h (by omega)
      (fun j hj hji hRj => w_inj hW j t hj (by omega) (by rw [hRj, hRt]))
      (by omega) (fun k hk _ => hno (R k) (w_pos hW k hk)) (Or.inl (by omega))
    have hτi : τ (v + h) = i := by
      apply w_inj' hW _ _ (hτ1 (v + h) (by omega)) hi1
      rw [hτR (v + h) (by omega), hRi]
    show R (τ (v + h) + 1) < v + h
    rw [hτi]; omega
  apply lemma1 s a
    (fun v w hv hw hsw => by
      have := w_inj' hW _ _ (by have := hτ1 v hv; omega) (by have := hτ1 w hw; omega) hsw
      rw [← hτR v hv, ← hτR w hw]; congr 1; omega)
    hdinj
    (fun v hv => ⟨w_pos hW _ (by omega), by
      rw [← hτR v hv]; exact w_apos hW _ (hτ1 v hv)⟩)
    (fun v hv => by
      have := w_move hW (τ v) (hτ1 v hv)
      rw [hτR v hv] at this
      show R (τ v + 1) = v + a v ∨ R (τ v + 1) + a v = v
      tauto)
    (h + L)
  intro X
  classical
  set F := (Finset.Icc 1 X).filter (fun v => L ≤ v ∧ v < s v) with hF
  set S1 := (Finset.Icc 1 X).filter (fun v => v < s v) with hS1
  have h1 : S1 ⊆ F ∪ Finset.Icc 1 L := by
    intro x hx
    simp only [hS1, hF, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hx ⊢
    by_cases hxL : L ≤ x
    · exact Or.inl ⟨hx.1, hxL, hx.2⟩
    · exact Or.inr ⟨hx.1.1, by omega⟩
  have h1c := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h2 : S1 ∪ F.image (· + h) ⊆ Finset.Icc 1 (X + h) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hy ⊢; omega
  have hdis : Disjoint S1 (F.image (· + h)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hy
    simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hx
    have := hkey y hy.2.1 hy.2.2
    omega
  have h2c := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_left_injective h)] at h2c
  show 2 * S1.card ≤ X + (h + L)
  simp only [Nat.card_Icc] at h1c h2c
  omega

end
end OMA.Aux308021

theorem OMA.solution : type_of% @OMA.S_oeis_a308021.main := by
  intro R a hW
  refine ⟨OMA.Aux308021.w_cover hW, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨t, ht1, rfl⟩ := OMA.Aux308021.w_cover hW n hn
    exact OMA.Aux308021.w_apos hW t ht1
  · intro n hn m hm hnm
    obtain ⟨t, ht1, rfl⟩ := OMA.Aux308021.w_cover hW n hn
    obtain ⟨t', ht1', rfl⟩ := OMA.Aux308021.w_cover hW m hm
    rw [OMA.Aux308021.w_dinj hW t t' ht1 ht1' hnm]
  · intro m hm
    obtain ⟨n, hn, hnm⟩ := OMA.Aux308021.w_surj hW m hm
    exact ⟨n, hn, hnm⟩
