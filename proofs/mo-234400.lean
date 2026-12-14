import OMAStatements.S_mo_234400
import Mathlib

namespace OMA.Aux234400
open OMA.S_mo_234400 Filter
open scoped ENNReal Classical

section General
variable {G : Type*} [Group G]

noncomputable def wt (μ : G → ℝ≥0∞) (l : List G) : ℝ≥0∞ := (l.map μ).prod

def IsExc (H : Subgroup G) (l : List G) : Prop :=
  l ≠ [] ∧ l.prod ∈ H ∧ ∀ j : ℕ, 0 < j → j < l.length → (l.take j).prod ∉ H

/-! Part A1: list forms -/
omit [Group G] in
theorem p1_tsum_cons (F : List G → ℝ≥0∞) (h : F [] = 0) :
    (∑' l : List G, F l) = ∑' x : G, ∑' t : List G, F (x :: t) := by
  have hinj : Function.Injective (fun p : G × List G => p.1 :: p.2) := by
    intro p q hpq
    simp only [List.cons.injEq] at hpq
    exact Prod.ext hpq.1 hpq.2
  rw [← hinj.tsum_eq]
  · exact ENNReal.tsum_prod' (f := fun p : G × List G => F (p.1 :: p.2))
  · intro l hl
    cases l with
    | nil => exact absurd h hl
    | cons x t => exact ⟨(x, t), rfl⟩

omit [Group G] in
theorem p1_tsum_ofFn (F : List G → ℝ≥0∞) :
    (∑' l : List G, F l) = ∑' n : ℕ, ∑' a : Fin n → G, F (List.ofFn a) := by
  rw [← (List.equivSigmaTuple (α := G)).symm.tsum_eq]
  rw [ENNReal.tsum_sigma' (fun p : (Σ n, Fin n → G) => F (List.equivSigmaTuple.symm p))]
  rfl

theorem walkMass_eq_tsum_list (μ : G → ℝ≥0∞) (n : ℕ) (y : G) :
    walkMass μ n y = ∑' l : List G, if l.length = n ∧ l.prod = y then wt μ l else 0 := by
  induction n generalizing y with
  | zero =>
    rw [tsum_eq_single ([] : List G)]
    · simp only [List.length_nil, List.prod_nil, true_and, walkMass, identityMass, wt, List.map_nil]
      by_cases hy : y = 1
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    · intro l hl
      have : l.length ≠ 0 := fun h0 => hl (List.eq_nil_of_length_eq_zero h0)
      simp [this]
  | succ n ih =>
    rw [p1_tsum_cons]
    · show (∑' x : G, μ x * walkMass μ n (x⁻¹ * y)) = _
      refine tsum_congr fun x => ?_
      rw [ih, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun t => ?_
      have hiff : (t.length = n ∧ t.prod = x⁻¹ * y) ↔ ((x :: t).length = n + 1 ∧ (x :: t).prod = y) := by
        simp only [List.length_cons, List.prod_cons, add_left_inj]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, mul_inv_cancel_left]⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, inv_mul_cancel_left]⟩
      by_cases hc : t.length = n ∧ t.prod = x⁻¹ * y
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        simp [wt]
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero]
    · simp

theorem green_eq_tsum_list (μ : G → ℝ≥0∞) (y : G) :
    (∑' n : ℕ, walkMass μ n y) = ∑' l : List G, if l.prod = y then wt μ l else 0 := by
  simp_rw [walkMass_eq_tsum_list]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  have : ∀ n : ℕ, (if l.length = n ∧ l.prod = y then wt μ l else 0) =
      if n = l.length then (if l.prod = y then wt μ l else 0) else 0 := by
    intro n
    by_cases hn : n = l.length
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  simp_rw [this]
  rw [tsum_ite_eq]

theorem tsum_len_wt (μ : G → ℝ≥0∞) (k : ℕ) :
    (∑' l : List G, if l.length = k then wt μ l else 0) = (∑' x, μ x) ^ k := by
  induction k with
  | zero =>
    rw [tsum_eq_single ([] : List G)]
    · simp [wt]
    · intro l hl
      have : l.length ≠ 0 := fun h0 => hl (List.eq_nil_of_length_eq_zero h0)
      simp [this]
  | succ k ih =>
    rw [p1_tsum_cons, pow_succ', ← ENNReal.tsum_mul_right]
    · refine tsum_congr fun x => ?_
      rw [← ih, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun t => ?_
      by_cases hc : t.length = k
      · simp [hc, wt]
      · simp [hc]
    · simp

theorem firstReturn_eq (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) :
    firstReturn H μ y = ∑' l : List G, if IsExc H l ∧ l.prod = (y : G) then wt μ l else 0 := by
  rw [p1_tsum_ofFn, tsum_eq_zero_add' ENNReal.summable]
  · have h0 : (∑' a : Fin 0 → G, if IsExc H (List.ofFn a) ∧ (List.ofFn a).prod = (y : G)
        then wt μ (List.ofFn a) else 0) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun a => ?_
      have : ¬ IsExc H (List.ofFn a) := fun h => h.1 (by simp)
      rw [if_neg (fun h => this h.1)]
    rw [h0, zero_add]
    unfold firstReturn
    refine tsum_congr fun n => tsum_congr fun a => ?_
    have hiff : ((List.ofFn a).prod = (y : G) ∧
        (∀ j : ℕ, 0 < j → j < n + 1 → ((List.ofFn a).take j).prod ∉ H)) ↔
        (IsExc H (List.ofFn a) ∧ (List.ofFn a).prod = (y : G)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by simp, by rw [h1]; exact y.2, ?_⟩, h1⟩
        intro j hj hjl
        rw [List.length_ofFn] at hjl
        exact h2 j hj hjl
      · rintro ⟨⟨_, _, h3⟩, h1⟩
        refine ⟨h1, fun j hj hjl => h3 j hj ?_⟩
        rw [List.length_ofFn]; exact hjl
    by_cases hc : IsExc H (List.ofFn a) ∧ (List.ofFn a).prod = (y : G)
    · rw [if_pos hc, if_pos (hiff.mpr hc)]
      simp only [wt, List.map_ofFn, List.prod_ofFn, Function.comp_def]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]

theorem returnMass_eq (H : Subgroup G) (μ : G → ℝ≥0∞) :
    returnMass H μ = ∑' l : List G, if IsExc H l then wt μ l else 0 := by
  unfold returnMass
  simp_rw [firstReturn_eq]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  by_cases hl : IsExc H l
  · rw [tsum_eq_single (⟨l.prod, hl.2.1⟩ : H)]
    · simp [hl]
    · intro b hb
      have : l.prod ≠ (b : G) := fun h => hb (Subtype.ext h.symm)
      simp [this]
  · simp [hl]

/-! Part A2: combinatorics of excursions -/
theorem p2_not_proper_prefix (H : Subgroup G) {l a : List G} (hm : IsExc H (l ++ a))
    (hl : l ≠ []) (ha : a ≠ []) (hlH : l.prod ∈ H) : False := by
  have h1 : 0 < l.length := List.length_pos_iff.mpr hl
  have h2 : l.length < (l ++ a).length := by
    simp only [List.length_append]
    have := List.length_pos_iff.mpr ha
    omega
  have := hm.2.2 l.length h1 h2
  simp at this
  exact this hlH

theorem exc_prefix_free (H : Subgroup G) {l m t s : List G} (hl : IsExc H l) (hm : IsExc H m)
    (h : l ++ t = m ++ s) : l = m ∧ t = s := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · by_cases ha : a' = []
    · subst ha; simp at h1 h2; exact ⟨h1.symm, h2⟩
    · subst h1
      exact (p2_not_proper_prefix H hm hl.1 ha hl.2.1).elim
  · by_cases hc : c' = []
    · subst hc; simp at h1 h2; exact ⟨h1, h2.symm⟩
    · subst h1
      exact (p2_not_proper_prefix H hl hm.1 hc hm.2.1).elim

theorem exc_flatten_inj (H : Subgroup G) :
    ∀ Ls Ms : List (List G), (∀ l ∈ Ls, IsExc H l) → (∀ m ∈ Ms, IsExc H m) →
      Ls.flatten = Ms.flatten → Ls = Ms := by
  intro Ls
  induction Ls with
  | nil =>
    intro Ms _ hM h
    cases Ms with
    | nil => rfl
    | cons m Ms =>
      exfalso
      have hm := hM m (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at h
      have : m = [] := by
        have := congrArg List.length h
        simp only [List.length_nil, List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact hm.1 this
  | cons l Ls ih =>
    intro Ms hL hM h
    cases Ms with
    | nil =>
      exfalso
      have hl := hL l (by simp)
      simp only [List.flatten_nil, List.flatten_cons] at h
      have : l = [] := by
        have := congrArg List.length h
        simp only [List.length_nil, List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact hl.1 this
    | cons m Ms =>
      simp only [List.flatten_cons] at h
      obtain ⟨h1, h2⟩ := exc_prefix_free H (hL l (by simp)) (hM m (by simp)) h
      rw [h1, ih Ms (fun x hx => hL x (by simp [hx])) (fun x hx => hM x (by simp [hx])) h2]

theorem exists_decomp (H : Subgroup G) :
    ∀ l : List G, l.prod ∈ H → ∃ Ls : List (List G), (∀ m ∈ Ls, IsExc H m) ∧ Ls.flatten = l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro hl
    by_cases h0 : l = []
    · exact ⟨[], by simp, by simp [h0]⟩
    · have hP : ∃ j, 0 < j ∧ (l.take j).prod ∈ H :=
        ⟨l.length, List.length_pos_iff.mpr h0, by simpa using hl⟩
      classical
      let j := Nat.find hP
      have hj : 0 < j ∧ (l.take j).prod ∈ H := Nat.find_spec hP
      have hjle : j ≤ l.length := Nat.find_min' hP ⟨List.length_pos_iff.mpr h0, by simpa using hl⟩
      have hexc : IsExc H (l.take j) := by
        refine ⟨?_, hj.2, ?_⟩
        · intro he
          rcases List.take_eq_nil_iff.mp he with h | h
          · omega
          · exact h0 h
        · intro k hk hklt
          have hkj : k < j := by simp at hklt; omega
          have := Nat.find_min hP hkj
          simp only [not_and] at this
          rw [List.take_take, Nat.min_eq_left hkj.le]
          exact this hk
      have hdrop : (l.drop j).prod ∈ H := by
        have := List.prod_take_mul_prod_drop l j
        have e : (l.drop j).prod = (l.take j).prod⁻¹ * l.prod := by
          rw [← this]; group
        rw [e]
        exact H.mul_mem (H.inv_mem hj.2) hl
      clear_value j
      have hlen : (l.drop j).length < n := by
        simp only [List.length_drop]; omega
      obtain ⟨Ls, hLs, hfl⟩ := ih _ hlen (l.drop j) rfl hdrop
      refine ⟨l.take j :: Ls, ?_, ?_⟩
      · intro m hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hexc
        · exact hLs m hm
      · simp [hfl]


/-- Version with the symmetry hypothesis (needed: without it the claim is false). -/
theorem returnMass_pos_sym (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : (∑' y, μ y) = 1)
    (hsym : ∀ y : G, μ y⁻¹ = μ y) : 0 < returnMass H μ := by
  rw [returnMass_eq]
  obtain ⟨g, hg⟩ : ∃ g, μ g ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hμ
  by_cases hgH : g ∈ H
  · have hex : IsExc H [g] := ⟨by simp, by simpa using hgH, by
      intro j hj hj'; simp at hj'; omega⟩
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum [g])
    simp [hex, wt, pos_iff_ne_zero, hg]
  · have hex : IsExc H [g, g⁻¹] := ⟨by simp, by simp [H.one_mem], by
      intro j hj hj'
      simp at hj'
      have : j = 1 := by omega
      subst this
      simpa using hgH⟩
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum [g, g⁻¹])
    simp [hex, wt, pos_iff_ne_zero, hg, hsym]

theorem returnMass_le_one (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : (∑' y, μ y) = 1) :
    returnMass H μ ≤ 1 := by
  rw [returnMass_eq, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  set N := s.sup List.length
  have hlen1 : ∀ k, (∑' t : List G, if t.length = k then wt μ t else 0) = 1 := by
    intro k; rw [tsum_len_wt, hμ, one_pow]
  -- the pair function
  let F : List G × List G → ℝ≥0∞ := fun p =>
    if p.1 ∈ s ∧ IsExc H p.1 ∧ p.1.length + p.2.length = N then wt μ p.1 * wt μ p.2 else 0
  have step1 : (∑ l ∈ s, if IsExc H l then wt μ l else 0) = ∑' p, F p := by
    rw [ENNReal.tsum_prod']
    rw [← Finset.tsum_subtype s (fun l => if IsExc H l then wt μ l else 0)]
    symm
    rw [← tsum_subtype_eq_of_support_subset (s := (s : Set (List G)))]
    · apply tsum_congr
      rintro ⟨l, hl⟩
      have hle : l.length ≤ N := Finset.le_sup (f := List.length) hl
      by_cases he : IsExc H l
      · simp only [F, he, true_and, if_true]
        have : ∀ t : List G, (if l.length + t.length = N then wt μ l * wt μ t else 0) =
            wt μ l * (if t.length = N - l.length then wt μ t else 0) := by
          intro t
          by_cases ht : l.length + t.length = N
          · rw [if_pos ht, if_pos (by omega)]
          · rw [if_neg ht, if_neg (by omega), mul_zero]
        have hl' : l ∈ s := hl
        simp only [hl', true_and]
        simp only [this]
        rw [ENNReal.tsum_mul_left, hlen1, mul_one]
      · simp [F, he]
    · intro l hl
      by_contra hns
      have hns' : l ∉ s := by simpa using hns
      apply hl
      simp [F, hns']
  rw [step1]
  let S : Set (List G × List G) := {p | p.1 ∈ s ∧ IsExc H p.1 ∧ p.1.length + p.2.length = N}
  have step2 : (∑' p, F p) = ∑' p : S, wt μ (p.1.1 ++ p.1.2) := by
    rw [← tsum_subtype_eq_of_support_subset (s := S)]
    · apply tsum_congr
      rintro ⟨p, hp⟩
      have hp' : p.1 ∈ s ∧ IsExc H p.1 ∧ p.1.length + p.2.length = N := hp
      simp only [F, wt, List.map_append, List.prod_append]
      rw [if_pos hp']
    · intro p hp
      by_contra hns
      apply hp
      have hns' : ¬ (p.1 ∈ s ∧ IsExc H p.1 ∧ p.1.length + p.2.length = N) := hns
      simp only [F]
      rw [if_neg hns']
  rw [step2]
  let g : List G → ℝ≥0∞ := fun m => if m.length = N then wt μ m else 0
  have hinj : Function.Injective (fun p : S => p.1.1 ++ p.1.2) := by
    rintro ⟨⟨l, t⟩, hp⟩ ⟨⟨m, u⟩, hq⟩ h
    simp only at h
    obtain ⟨h1, h2⟩ := exc_prefix_free H hp.2.1 hq.2.1 h
    subst h1; subst h2; rfl
  calc (∑' p : S, wt μ (p.1.1 ++ p.1.2)) = ∑' p : S, g (p.1.1 ++ p.1.2) := by
        apply tsum_congr
        rintro ⟨p, hp⟩
        simp only [g, List.length_append]
        rw [if_pos hp.2.2]
    _ ≤ ∑' m, g m := ENNReal.tsum_comp_le_tsum_of_injective hinj g
    _ = 1 := hlen1 N

/-! Part A4: decomposition -/
theorem walkMass_mul_const (q : G → ℝ≥0∞) (c : ℝ≥0∞) (n : ℕ) (y : G) :
    walkMass (fun x => c * q x) n y = c ^ n * walkMass q n y := by
  induction n generalizing y with
  | zero => simp [walkMass]
  | succ n ih =>
    show convolution (fun x => c * q x) (walkMass (fun x => c * q x) n) y =
      c ^ (n + 1) * convolution q (walkMass q n) y
    unfold convolution
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [ih]
    ring

theorem p3_wt_append (μ : G → ℝ≥0∞) (a b : List G) : wt μ (a ++ b) = wt μ a * wt μ b := by
  simp [wt, List.map_append, List.prod_append]

theorem p3_wt_cons (μ : G → ℝ≥0∞) (a : G) (b : List G) : wt μ (a :: b) = μ a * wt μ b := by
  simp [wt]

theorem p3_ite_tsum {β : Type*} (P : Prop) [Decidable P] (g : β → ℝ≥0∞) :
    (if P then ∑' b, g b else 0) = ∑' b, if P then g b else 0 := by
  split_ifs <;> simp

theorem p3_wt_eq (H : Subgroup G) (μ : G → ℝ≥0∞) (L : List H) :
    wt (firstReturn H μ) L = ∑' Ls : List (List G),
      if List.Forall₂ (fun (l : List G) (h : H) => IsExc H l ∧ l.prod = (h : G)) Ls L then wt μ Ls.flatten else 0 := by
  induction L with
  | nil =>
    simp only [List.forall₂_nil_right_iff]
    rw [tsum_ite_eq]
    simp [wt]
  | cons h L ih =>
    rw [p3_wt_cons, ih, firstReturn_eq, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod]
    have hinj : Function.Injective (fun p : List G × List (List G) => p.1 :: p.2) := by
      intro p q hpq
      simp only [List.cons.injEq] at hpq
      exact Prod.ext hpq.1 hpq.2
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun p => ?_
      simp only [List.forall₂_cons, List.flatten_cons, p3_wt_append]
      split_ifs <;> simp_all
    · intro Ls hLs
      rcases Ls with _ | ⟨l, Ls⟩
      · simp at hLs
      · exact ⟨(l, Ls), rfl⟩

theorem p3_forall2_imp (H : Subgroup G) :
    ∀ {Ls : List (List G)} {L : List H},
      List.Forall₂ (fun (l : List G) (h : H) => IsExc H l ∧ l.prod = (h : G)) Ls L →
      (∀ l ∈ Ls, IsExc H l) ∧ L.map Subtype.val = Ls.map List.prod := by
  intro Ls L h
  induction h with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hab.1
      · exact ih.1 l hl
    · simp [ih.2, hab.2]

theorem p3_exists_L (H : Subgroup G) :
    ∀ Ls : List (List G), (∀ l ∈ Ls, IsExc H l) →
      ∃ L : List H, List.Forall₂ (fun (l : List G) (h : H) => IsExc H l ∧ l.prod = (h : G)) Ls L := by
  intro Ls
  induction Ls with
  | nil => intro _; exact ⟨[], List.Forall₂.nil⟩
  | cons l Ls ih =>
    intro hall
    obtain ⟨L, hL⟩ := ih (fun m hm => hall m (List.mem_cons_of_mem _ hm))
    have hl : IsExc H l := hall l (List.mem_cons_self ..)
    exact ⟨⟨l.prod, hl.2.1⟩ :: L, List.Forall₂.cons ⟨hl, rfl⟩ hL⟩

theorem p3_inner (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) (Ls : List (List G)) :
    (∑' L : List H, if L.prod = y ∧
        List.Forall₂ (fun (l : List G) (h : H) => IsExc H l ∧ l.prod = (h : G)) Ls L then wt μ Ls.flatten else 0) =
      if (∀ l ∈ Ls, IsExc H l) ∧ Ls.flatten.prod = (y : G) then wt μ Ls.flatten else 0 := by
  by_cases hall : ∀ l ∈ Ls, IsExc H l
  · obtain ⟨L, hL⟩ := p3_exists_L H Ls hall
    have hmap := (p3_forall2_imp H hL).2
    have hprod : ((L.prod : H) : G) = Ls.flatten.prod := by
      rw [Subgroup.val_list_prod, hmap, List.prod_flatten]
    rw [tsum_eq_single L]
    · have : L.prod = y ↔ Ls.flatten.prod = (y : G) := by
        rw [← hprod, Subtype.ext_iff]
      simp only [hL, and_true, this]
      have hiff : Ls.flatten.prod = (y : G) ↔ ((∀ l ∈ Ls, IsExc H l) ∧ Ls.flatten.prod = (y : G)) :=
        ⟨fun h => ⟨hall, h⟩, fun h => h.2⟩
      rw [if_congr hiff rfl rfl]
    · intro L' hL'
      rw [if_neg]
      rintro ⟨_, h2⟩
      apply hL'
      have := (p3_forall2_imp H h2).2
      exact (List.map_injective_iff.mpr Subtype.val_injective) (this.trans hmap.symm)
  · rw [if_neg (fun h => hall h.1)]
    refine ENNReal.tsum_eq_zero.mpr fun L => ?_
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact hall (p3_forall2_imp H h2).1

theorem green_decomp (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) :
    (∑' l : List G, if l.prod = (y : G) then wt μ l else 0) =
      ∑' k : ℕ, walkMass (firstReturn H μ) k y := by
  rw [green_eq_tsum_list (firstReturn H μ) y]
  simp_rw [p3_wt_eq H μ, p3_ite_tsum]
  rw [ENNReal.tsum_comm]
  have hfun : ∀ Ls : List (List G), (∑' L : List H, if L.prod = y then
      (if List.Forall₂ (fun (l : List G) (h : H) => IsExc H l ∧ l.prod = (h : G)) Ls L then wt μ Ls.flatten else 0)
      else 0) =
      if (∀ l ∈ Ls, IsExc H l) ∧ Ls.flatten.prod = (y : G) then wt μ Ls.flatten else 0 := by
    intro Ls
    rw [← p3_inner H μ y Ls]
    refine tsum_congr fun L => ?_
    split_ifs <;> simp_all
  simp_rw [hfun]
  let S : Set (List (List G)) := {Ls | ∀ l ∈ Ls, IsExc H l}
  let F : List G → ℝ≥0∞ := fun l => if l.prod = (y : G) then wt μ l else 0
  have hinj : Function.Injective (fun s : S => s.1.flatten) := by
    intro a b hab
    exact Subtype.ext (exc_flatten_inj H a.1 b.1 a.2 b.2 hab)
  have hsupp : Function.support F ⊆ Set.range (fun s : S => s.1.flatten) := by
    intro l hl
    have hp : l.prod = (y : G) := by
      by_contra hne
      exact hl (by simp [F, hne])
    obtain ⟨Ls, hLs, hfl⟩ := exists_decomp H l (hp ▸ y.2)
    exact ⟨⟨Ls, hLs⟩, hfl⟩
  have h1 := hinj.tsum_eq hsupp
  have h2 : (∑' s : S, F s.1.flatten) = ∑' Ls : List (List G),
      if (∀ l ∈ Ls, IsExc H l) ∧ Ls.flatten.prod = (y : G) then wt μ Ls.flatten else 0 := by
    rw [tsum_subtype S (fun Ls => F Ls.flatten)]
    refine tsum_congr fun Ls => ?_
    simp only [Set.indicator_apply, F, S, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [← h2, h1]

theorem general_part {G : Type*} [Group G] [Countable G] (H : Subgroup G)
    (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) :
    0 < returnMass H μ ∧ returnMass H μ ≤ 1 ∧
      ∀ y : H,
        (∑' n : ℕ, walkMass μ n (y : G)) =
          ∑' n : ℕ, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y := by
  have hpos := returnMass_pos_sym H μ hμ.1 hμ.2.2.1
  have hle := returnMass_le_one H μ hμ.1
  refine ⟨hpos, hle, fun y => ?_⟩
  have hne0 : returnMass H μ ≠ 0 := hpos.ne'
  have hnetop : returnMass H μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hf : firstReturn H μ = fun x => returnMass H μ * conditionedStep H μ x := by
    funext x
    unfold conditionedStep
    rw [ENNReal.mul_div_cancel hne0 hnetop]
  rw [green_eq_tsum_list, green_decomp, hf]
  refine tsum_congr fun n => ?_
  rw [walkMass_mul_const]

end General

/-! Part B: the example -/

-- BEGIN P6

theorem p6_f_inv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
  decide

noncomputable def p6_S : Finset ExampleGroup :=
  {(Multiplicative.ofAdd (1 : ZMod 2), 1), (Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.of 0),
   (Multiplicative.ofAdd (1 : ZMod 2), (FreeGroup.of 0)⁻¹),
   (Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.of 1),
   (Multiplicative.ofAdd (1 : ZMod 2), (FreeGroup.of 1)⁻¹)}

theorem p6_tw (g h : FreeGroup (Fin 2)) (hne : g.toWord ≠ h.toWord) : g ≠ h := fun e => hne (e ▸ rfl)

theorem p6_cond_iff (y : ExampleGroup) :
    (y.1 = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (y.2 = 1 ∨ ∃ i : Fin 2, y.2 = FreeGroup.of i ∨ y.2 = (FreeGroup.of i)⁻¹)) ↔ y ∈ p6_S := by
  obtain ⟨a, g⟩ := y
  simp [p6_S, Fin.exists_fin_two, Prod.ext_iff]
  tauto

theorem p6_law_eq (y : ExampleGroup) : exampleLaw y = if y ∈ p6_S then 1 / 5 else 0 := by
  unfold exampleLaw
  by_cases h : y ∈ p6_S
  · rw [if_pos ((p6_cond_iff y).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((p6_cond_iff y).1 h')), if_neg h]

theorem p6_card : p6_S.card = 5 := by
  have h0 : (FreeGroup.of (0 : Fin 2)).toWord = [(0, true)] := FreeGroup.toWord_of _
  have h1 : (FreeGroup.of (1 : Fin 2)).toWord = [(1, true)] := FreeGroup.toWord_of _
  have h0' : (FreeGroup.of (0 : Fin 2))⁻¹.toWord = [(0, false)] := by
    rw [FreeGroup.toWord_inv, h0]; rfl
  have h1' : (FreeGroup.of (1 : Fin 2))⁻¹.toWord = [(1, false)] := by
    rw [FreeGroup.toWord_inv, h1]; rfl
  have he : (1 : FreeGroup (Fin 2)).toWord = [] := FreeGroup.toWord_one
  unfold p6_S
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, ne_eq,
    not_or]
  all_goals (repeat' apply And.intro)
  all_goals
    intro e
    have := congrArg FreeGroup.toWord e
    simp only [h0, h1, h0', h1', he] at this
    exact absurd this (by decide)

theorem p6_tsum : (∑' y : ExampleGroup, exampleLaw y) = 1 := by
  simp_rw [p6_law_eq]
  rw [tsum_eq_sum (s := p6_S) (fun b hb => if_neg hb)]
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, p6_card]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem p6_mem_supp (y : ExampleGroup) (h : y ∈ p6_S) : y ∈ Function.support exampleLaw := by
  rw [Function.mem_support, p6_law_eq, if_pos h]
  norm_num

theorem ex_isWalkLaw : IsWalkLaw exampleLaw := by
  refine ⟨p6_tsum, ?_, ?_, ?_⟩
  · refine (p6_S.finite_toSet).subset ?_
    intro y hy
    rw [Function.mem_support, p6_law_eq] at hy
    by_contra h
    exact hy (if_neg h)
  · intro y
    have hiff : y⁻¹ ∈ p6_S ↔ y ∈ p6_S := by
      rw [← p6_cond_iff, ← p6_cond_iff]
      obtain ⟨a, g⟩ := y
      simp only [Prod.fst_inv, Prod.snd_inv, inv_eq_one]
      have ha : a⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) ↔ a = Multiplicative.ofAdd (1 : ZMod 2) := by
        rw [inv_eq_iff_eq_inv, p6_f_inv]
      have hg : ∀ i : Fin 2, (g⁻¹ = FreeGroup.of i ∨ g⁻¹ = (FreeGroup.of i)⁻¹) ↔
          (g = FreeGroup.of i ∨ g = (FreeGroup.of i)⁻¹) := by
        intro i
        rw [inv_eq_iff_eq_inv, inv_inj]
        tauto
      simp only [ha, hg]
    simp only [p6_law_eq, hiff]
  · set C := Subgroup.closure (Function.support exampleLaw)
    have mem : ∀ y ∈ p6_S, y ∈ C := fun y hy => Subgroup.subset_closure (p6_mem_supp y hy)
    have hf : (Multiplicative.ofAdd (1 : ZMod 2), (1 : FreeGroup (Fin 2))) ∈ C :=
      mem _ (by simp [p6_S])
    have hof : ∀ i : Fin 2, ((1 : Multiplicative (ZMod 2)), FreeGroup.of i) ∈ C := by
      intro i
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.of i) ∈ C := by
        apply mem
        fin_cases i <;> simp [p6_S]
      have := C.mul_mem (C.inv_mem hf) h2
      convert this using 1
      ext
      · simp only [Prod.fst_mul, Prod.fst_inv, p6_f_inv]
        decide
      · simp
    have hall : ∀ g : FreeGroup (Fin 2), ((1 : Multiplicative (ZMod 2)), g) ∈ C := by
      intro g
      induction g using FreeGroup.induction_on with
      | C1 => exact C.one_mem
      | of i => exact hof i
      | inv_of i _ =>
        have := C.inv_mem (hof i)
        simpa using this
      | mul x y hx hy =>
        have := C.mul_mem hx hy
        simpa using this
    rw [eq_top_iff]
    rintro ⟨a, g⟩ -
    obtain ⟨k, rfl⟩ : ∃ k : ZMod 2, Multiplicative.ofAdd k = a := ⟨a.toAdd, rfl⟩
    have hk : k = 0 ∨ k = 1 := by revert k; decide
    rcases hk with rfl | rfl
    · exact hall g
    · have := C.mul_mem hf (hall g)
      simpa using this

theorem ex_infinite : Infinite (ExampleGroup ⧸ exampleSubgroup) := by
  have hs : Function.Surjective (MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))) :=
    fun g => ⟨(1, g), rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective _ hs
  have hinj : Function.Injective (fun n : ℕ => (FreeGroup.of (0 : Fin 2)) ^ n) := by
    intro m n h
    have := congrArg FreeGroup.norm h
    simpa [FreeGroup.norm_of_pow] using this
  exact Infinite.of_injective (fun n : ℕ => e.symm ((FreeGroup.of (0 : Fin 2)) ^ n))
    (e.symm.injective.comp hinj)

theorem p6_walk_succ (n : ℕ) (y : ExampleGroup) :
    walkMass exampleLaw (n + 1) y = ∑' x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) := rfl

theorem p6_supp (n : ℕ) : ∀ y : ExampleGroup, walkMass exampleLaw n y ≠ 0 →
    y.1 = Multiplicative.ofAdd ((n : ℕ) : ZMod 2) := by
  induction n with
  | zero =>
    intro y hy
    have : y = 1 := by
      by_contra h
      apply hy
      show identityMass y = 0
      unfold identityMass
      exact if_neg h
    subst this
    rfl
  | succ n ih =>
    intro y hy
    rw [p6_walk_succ] at hy
    obtain ⟨x, hx⟩ : ∃ x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (ENNReal.tsum_eq_zero.2 h)
    have hx1 : exampleLaw x ≠ 0 := left_ne_zero_of_mul hx
    have hx2 := ih _ (right_ne_zero_of_mul hx)
    have hxS : x ∈ p6_S := by
      by_contra h
      exact hx1 (by rw [p6_law_eq, if_neg h])
    have hxf := ((p6_cond_iff x).2 hxS).1
    have : y.1 = x.1 * (x⁻¹ * y).1 := by simp
    rw [this, hxf, hx2, ← ofAdd_add]
    congr 1
    push_cast
    ring_nf

theorem p6_lower (n : ℕ) :
    (1 / 5 : ℝ≥0∞) ^ n ≤ walkMass exampleLaw n (Multiplicative.ofAdd ((n : ℕ) : ZMod 2), 1) := by
  induction n with
  | zero =>
    show (1 / 5 : ℝ≥0∞) ^ 0 ≤ identityMass _
    unfold identityMass
    rw [if_pos (by rfl)]
    simp
  | succ n ih =>
    rw [p6_walk_succ]
    refine le_trans ?_ (ENNReal.le_tsum (Multiplicative.ofAdd (1 : ZMod 2), 1))
    have hl : exampleLaw (Multiplicative.ofAdd (1 : ZMod 2), 1) = 1 / 5 := by
      rw [p6_law_eq, if_pos (by simp [p6_S])]
    have hy : (Multiplicative.ofAdd (1 : ZMod 2), (1 : FreeGroup (Fin 2)))⁻¹ *
        (Multiplicative.ofAdd (((n + 1 : ℕ)) : ZMod 2), 1) =
        (Multiplicative.ofAdd ((n : ℕ) : ZMod 2), 1) := by
      ext
      · simp only [Prod.fst_mul, Prod.fst_inv]
        rw [← ofAdd_neg, ← ofAdd_add]
        congr 1
        push_cast
        ring_nf
      · simp
    rw [hl, hy, pow_succ, mul_comm]
    gcongr

theorem p6_le_one (n : ℕ) : ∀ y : ExampleGroup, walkMass exampleLaw n y ≤ 1 := by
  induction n with
  | zero =>
    intro y
    show identityMass y ≤ 1
    unfold identityMass
    split_ifs <;> simp
  | succ n ih =>
    intro y
    rw [p6_walk_succ]
    calc (∑' x, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y))
        ≤ ∑' x, exampleLaw x * 1 := ENNReal.tsum_le_tsum (fun x => by gcongr; exact ih _)
      _ = 1 := by simp only [mul_one]; exact p6_tsum

theorem p6_cast (n : ℕ) : ((n : ℕ) : ZMod 2) = (((n % 2 : ℕ)) : ZMod 2) :=
  (ZMod.natCast_mod n 2).symm

theorem ex_fixed_time (n : ℕ) :
    0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
      walkMass exampleLaw n 1 /
        (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
        (if n % 2 = 0 then 1 else 0) := by
  have hmem : ∀ a : Multiplicative (ZMod 2),
      ((a, (1 : FreeGroup (Fin 2))) : ExampleGroup) ∈ exampleSubgroup := by
    intro a
    exact MonoidHom.mem_ker.2 rfl
  have hpos0 : (0 : ℝ≥0∞) < walkMass exampleLaw n (Multiplicative.ofAdd ((n : ℕ) : ZMod 2), 1) :=
    lt_of_lt_of_le (ENNReal.pow_pos (by norm_num) n) (p6_lower n)
  have hpos : 0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) :=
    lt_of_lt_of_le hpos0
      (ENNReal.le_tsum (f := fun y : exampleSubgroup => walkMass exampleLaw n (y : ExampleGroup))
        ⟨_, hmem _⟩)
  refine ⟨hpos, ?_⟩
  split_ifs with hn
  · have h1 : ((1 : ExampleGroup)) = (Multiplicative.ofAdd ((n : ℕ) : ZMod 2), 1) := by
      rw [p6_cast, hn]; rfl
    have hsum : (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
        walkMass exampleLaw n 1 := by
      rw [tsum_eq_single (⟨1, exampleSubgroup.one_mem⟩ : exampleSubgroup)]
      intro b hb
      by_contra hne
      have h := p6_supp n b hne
      apply hb
      apply Subtype.ext
      have hb2 : (b : ExampleGroup).2 = 1 := by
        exact MonoidHom.mem_ker.1 b.2
      show (b : ExampleGroup) = 1
      rw [h1]
      exact Prod.ext h hb2
    rw [hsum]
    rw [← h1] at hpos0
    exact ENNReal.div_self hpos0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (p6_le_one n _))
  · have h0 : walkMass exampleLaw n 1 = 0 := by
      by_contra hne
      have h := p6_supp n 1 hne
      rw [p6_cast] at h
      have hn1 : n % 2 = 1 := by omega
      rw [hn1] at h
      revert h
      decide
    rw [h0, ENNReal.zero_div]


noncomputable def p4_f (z : ExampleGroup) : ℝ≥0∞ := (1/2 : ℝ≥0∞) ^ FreeGroup.norm z.2

def p4_s : Option (Fin 2 × Bool) → ExampleGroup
  | none => (Multiplicative.ofAdd (1 : ZMod 2), 1)
  | some a => (Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.mk [a])

theorem p4_mk_ne_one (a : Fin 2 × Bool) : (FreeGroup.mk [a] : FreeGroup (Fin 2)) ≠ 1 := by
  intro h
  have := congrArg FreeGroup.toWord h
  simp [FreeGroup.toWord_mk, FreeGroup.toWord_one] at this

theorem p4_s_inj : Function.Injective p4_s := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact absurd (congrArg Prod.snd h).symm (p4_mk_ne_one b)
  · exact absurd (congrArg Prod.snd h) (p4_mk_ne_one a)
  · have h2 := congrArg (fun z : ExampleGroup => FreeGroup.toWord z.2) h
    simp [p4_s, FreeGroup.toWord_mk] at h2
    rw [h2]

theorem p4_of_eq (i : Fin 2) : (FreeGroup.of i : FreeGroup (Fin 2)) = FreeGroup.mk [(i, true)] := rfl

theorem p4_of_inv_eq (i : Fin 2) :
    ((FreeGroup.of i)⁻¹ : FreeGroup (Fin 2)) = FreeGroup.mk [(i, false)] := by
  rw [p4_of_eq, FreeGroup.inv_mk]
  simp [FreeGroup.invRev]

theorem p4_law_s (o : Option (Fin 2 × Bool)) : exampleLaw (p4_s o) = 1/5 := by
  unfold exampleLaw
  rw [if_pos]
  rcases o with _ | ⟨i, b⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · refine ⟨rfl, Or.inr ⟨i, ?_⟩⟩
    cases b
    · right; rw [p4_of_inv_eq]; rfl
    · left; rfl

theorem p4_supp (x : ExampleGroup) (hx : exampleLaw x ≠ 0) : x ∈ Set.range p4_s := by
  unfold exampleLaw at hx
  split_ifs at hx with h
  · obtain ⟨h1, h2⟩ := h
    rcases h2 with h2 | ⟨i, h2 | h2⟩
    · exact ⟨none, Prod.ext h1.symm h2.symm⟩
    · exact ⟨some (i, true), Prod.ext h1.symm (by rw [h2]; rfl)⟩
    · exact ⟨some (i, false), Prod.ext h1.symm (by rw [h2, p4_of_inv_eq]; rfl)⟩
  · exact absurd rfl hx

theorem p4_toWord_mul (w : FreeGroup (Fin 2)) (a : Fin 2 × Bool) :
    (FreeGroup.mk [a] * w).toWord = List.casesOn w.toWord [a] fun hd tl =>
      if a.1 = hd.1 ∧ a.2 = !hd.2 then tl else a :: hd :: tl := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk]
  simp [FreeGroup.reduce_toWord]

theorem p4_card : Fintype.card (Fin 2 × Bool) = 4 := by simp

theorem p4_sum_one :
    (∑ a : Fin 2 × Bool, (1/2 : ℝ≥0∞) ^ FreeGroup.norm (FreeGroup.mk [a] * (1 : FreeGroup (Fin 2)))) =
      4 * (1/2) := by
  have : ∀ a : Fin 2 × Bool, FreeGroup.norm (FreeGroup.mk [a] * (1 : FreeGroup (Fin 2))) = 1 := by
    intro a
    simp [FreeGroup.norm, FreeGroup.toWord_mk]
  simp only [this, pow_one, Finset.sum_const, Finset.card_univ, p4_card, nsmul_eq_mul]
  norm_num

theorem p4_sum_cons (w : FreeGroup (Fin 2)) (hd : Fin 2 × Bool) (tl : List (Fin 2 × Bool))
    (hw : w.toWord = hd :: tl) :
    (∑ a : Fin 2 × Bool, (1/2 : ℝ≥0∞) ^ FreeGroup.norm (FreeGroup.mk [a] * w)) =
      (1/2) ^ tl.length + 3 * (1/2) ^ (tl.length + 2) := by
  have hn : ∀ a : Fin 2 × Bool, FreeGroup.norm (FreeGroup.mk [a] * w) =
      if a = (hd.1, !hd.2) then tl.length else tl.length + 2 := by
    intro a
    unfold FreeGroup.norm
    rw [p4_toWord_mul, hw]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2⟩ := hd
    show (if a1 = h1 ∧ a2 = !h2 then tl else (a1, a2) :: (h1, h2) :: tl).length =
      if (a1, a2) = (h1, !h2) then tl.length else tl.length + 2
    by_cases h : a1 = h1 ∧ a2 = !h2
    · rw [if_pos h, if_pos (by rw [h.1, h.2])]
    · rw [if_neg h, if_neg (by
        intro h'
        simp only [Prod.mk.injEq] at h'
        exact h h')]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (hd.1, !hd.2))]
  rw [hn, if_pos rfl]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => (1/2 : ℝ≥0∞) ^ (tl.length + 2))]
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, p4_card,
      nsmul_eq_mul]
    norm_num
  · intro a ha
    rw [hn, if_neg (Finset.ne_of_mem_erase ha)]

theorem p4_num1 : (1/5 : ℝ≥0∞) * ((1/2) + 1 + 3 * (1/2)^2) = 9/10 * (1/2) := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp (disch := finiteness) [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div,
    ENNReal.toReal_pow]
  norm_num

theorem p4_num2 : (1/5 : ℝ≥0∞) * (1 + 4 * (1/2)) ≤ 9/10 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_div]
  norm_num

theorem p4_step (z : ExampleGroup) :
    (∑' x, exampleLaw x * p4_f (x * z)) ≤ 9/10 * p4_f z := by
  have hsupp : Function.support (fun x => exampleLaw x * p4_f (x * z)) ⊆ Set.range p4_s := by
    intro x hx
    exact p4_supp x (left_ne_zero_of_mul hx)
  rw [← p4_s_inj.tsum_eq hsupp, tsum_fintype, Fintype.sum_option]
  simp only [p4_law_s]
  rw [← Finset.mul_sum, ← mul_add]
  have h0 : p4_f (p4_s none * z) = p4_f z := by
    simp [p4_f, p4_s]
  have h1 : ∀ a, p4_f (p4_s (some a) * z) = (1/2 : ℝ≥0∞) ^ FreeGroup.norm (FreeGroup.mk [a] * z.2) := by
    intro a
    simp [p4_f, p4_s]
  rw [h0]
  simp only [h1]
  rcases hw : z.2.toWord with _ | ⟨hd, tl⟩
  · have hz : z.2 = 1 := FreeGroup.toWord_eq_nil_iff.1 hw
    have hf : p4_f z = 1 := by simp [p4_f, hz]
    rw [hz, p4_sum_one, hf, mul_one]
    exact p4_num2
  · rw [p4_sum_cons z.2 hd tl hw]
    have hf : p4_f z = (1/2) ^ (tl.length + 1) := by
      simp only [p4_f, FreeGroup.norm, hw, List.length_cons]
    rw [hf]
    apply le_of_eq
    calc (1/5 : ℝ≥0∞) * ((1/2) ^ (tl.length + 1) + ((1/2) ^ tl.length + 3 * (1/2) ^ (tl.length + 2)))
        = (1/2) ^ tl.length * ((1/5 : ℝ≥0∞) * ((1/2) + 1 + 3 * (1/2)^2)) := by ring
      _ = (1/2) ^ tl.length * (9/10 * (1/2)) := by rw [p4_num1]
      _ = 9/10 * (1/2) ^ (tl.length + 1) := by ring

theorem p4_phi (n : ℕ) : (∑' z, walkMass exampleLaw n z * p4_f z) ≤ (9/10 : ℝ≥0∞) ^ n := by
  induction n with
  | zero =>
    rw [tsum_eq_single 1]
    · simp [walkMass, identityMass, p4_f]
    · intro z hz
      simp [walkMass, identityMass, hz]
  | succ n ih =>
    have e1 : (∑' y, walkMass exampleLaw (n + 1) y * p4_f y) =
        ∑' z, walkMass exampleLaw n z * ∑' x, exampleLaw x * p4_f (x * z) := by
      simp only [walkMass, convolution]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      have : ∀ x : ExampleGroup, (∑' y, exampleLaw x * walkMass exampleLaw n (x⁻¹ * y) * p4_f y) =
          ∑' z, exampleLaw x * walkMass exampleLaw n z * p4_f (x * z) := by
        intro x
        rw [← (Equiv.mulLeft x).tsum_eq]
        simp
      simp_rw [this]
      rw [ENNReal.tsum_comm]
      congr 1
      ext z
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext x
      ring
    rw [e1]
    calc (∑' z, walkMass exampleLaw n z * ∑' x, exampleLaw x * p4_f (x * z))
        ≤ ∑' z, walkMass exampleLaw n z * (9/10 * p4_f z) :=
          ENNReal.tsum_le_tsum (fun z => by gcongr; exact p4_step z)
      _ = 9/10 * ∑' z, walkMass exampleLaw n z * p4_f z := by
          rw [← ENNReal.tsum_mul_left]
          congr 1
          ext z
          ring
      _ ≤ 9/10 * (9/10) ^ n := by gcongr
      _ = (9/10) ^ (n + 1) := by ring

theorem p4_geom : (∑' n : ℕ, (9/10 : ℝ≥0∞)^n) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric]
  apply ENNReal.inv_ne_top.2
  rw [ne_eq, tsub_eq_zero_iff_le, not_le]
  rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

theorem ex_transient : (∑' n : ℕ, walkMass exampleLaw n 1) ≠ ⊤ := by
  refine ne_top_of_le_ne_top p4_geom (ENNReal.tsum_le_tsum fun n => ?_)
  refine le_trans ?_ (p4_phi n)
  have h := ENNReal.le_tsum (f := fun z => walkMass exampleLaw n z * p4_f z) 1
  have hf : p4_f 1 = 1 := by simp [p4_f]
  simp only [hf, mul_one] at h
  exact h

theorem p5_tsum_two {K : Type*} [Group K] (e : K) (he : e ≠ 1) (hK : ∀ x : K, x = 1 ∨ x = e)
    (f : K → ℝ≥0∞) : (∑' x, f x) = f 1 + f e := by
  rw [tsum_eq_sum (s := {1, e}) (fun b hb => by
    rcases hK b with rfl | rfl <;> simp at hb)]
  rw [Finset.sum_pair he.symm]

theorem p5_inv_e {K : Type*} [Group K] (e : K) (he : e ≠ 1) (hK : ∀ x : K, x = 1 ∨ x = e) :
    e⁻¹ = e := by
  rcases hK (e * e) with h | h
  · exact (eq_inv_of_mul_eq_one_left h).symm
  · exact absurd (mul_left_cancel (h.trans (mul_one e).symm)) he

theorem two_state_limit {K : Type*} [Group K] (e : K) (he : e ≠ 1) (hK : ∀ x : K, x = 1 ∨ x = e)
    (q : K → ℝ≥0∞) (hsum : q 1 + q e = 1) (h1 : 0 < q 1) (h2 : 0 < q e) :
    Tendsto (fun n : ℕ => walkMass q n 1) atTop (nhds (1 / 2 : ℝ≥0∞)) := by
  have hinv := p5_inv_e e he hK
  have hee : e * e = 1 := by
    calc e * e = e * e⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel e
  have hrec : ∀ n, walkMass q (n + 1) 1 = q 1 * walkMass q n 1 + q e * walkMass q n e ∧
      walkMass q (n + 1) e = q 1 * walkMass q n e + q e * walkMass q n 1 := by
    intro n
    constructor
    · show convolution q (walkMass q n) 1 = _
      unfold convolution
      rw [p5_tsum_two e he hK]
      simp [hinv]
    · show convolution q (walkMass q n) e = _
      unfold convolution
      rw [p5_tsum_two e he hK]
      simp [hinv, hee]
  have h0a : walkMass q 0 1 = 1 := by
    show identityMass (1 : K) = 1
    unfold identityMass; simp
  have h0b : walkMass q 0 e = 0 := by
    show identityMass e = 0
    unfold identityMass; simp [he]
  have hab : ∀ n, walkMass q n 1 + walkMass q n e = 1 := by
    intro n
    induction n with
    | zero => rw [h0a, h0b, add_zero]
    | succ n ih =>
      rw [(hrec n).1, (hrec n).2]
      calc q 1 * walkMass q n 1 + q e * walkMass q n e + (q 1 * walkMass q n e + q e * walkMass q n 1)
          = (q 1 + q e) * (walkMass q n 1 + walkMass q n e) := by ring
        _ = 1 := by rw [hsum, ih, one_mul]
  have hfa : ∀ n, walkMass q n 1 ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_self_add).trans (hab n).le)
  have hfb : ∀ n, walkMass q n e ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_add_self).trans (hab n).le)
  have hq1 : q 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hsum.le)
  have hqe : q e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hsum.le)
  set p := (q 1).toReal with hp
  set s := (q e).toReal with hs
  have hps : p + s = 1 := by
    rw [hp, hs, ← ENNReal.toReal_add hq1 hqe, hsum]; simp
  have pp : 0 < p := ENNReal.toReal_pos h1.ne' hq1
  have sp : 0 < s := ENNReal.toReal_pos h2.ne' hqe
  have hAB : ∀ n, (walkMass q n 1).toReal + (walkMass q n e).toReal = 1 := by
    intro n; rw [← ENNReal.toReal_add (hfa n) (hfb n), hab n]; simp
  have hA : ∀ n, (walkMass q (n + 1) 1).toReal =
      p * (walkMass q n 1).toReal + s * (walkMass q n e).toReal := by
    intro n
    rw [(hrec n).1, ENNReal.toReal_add (ENNReal.mul_ne_top hq1 (hfa n))
      (ENNReal.mul_ne_top hqe (hfb n)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hB : ∀ n, (walkMass q (n + 1) e).toReal =
      p * (walkMass q n e).toReal + s * (walkMass q n 1).toReal := by
    intro n
    rw [(hrec n).2, ENNReal.toReal_add (ENNReal.mul_ne_top hq1 (hfb n))
      (ENNReal.mul_ne_top hqe (hfa n)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hD : ∀ n, (walkMass q n 1).toReal - (walkMass q n e).toReal = (p - s) ^ n := by
    intro n
    induction n with
    | zero => rw [h0a, h0b]; simp
    | succ n ih => rw [hA n, hB n, pow_succ, ← ih]; ring
  have hform : ∀ n, walkMass q n 1 = ENNReal.ofReal ((1 + (p - s) ^ n) / 2) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfa n)]
    congr 1
    linarith [hAB n, hD n]
  have habs : |p - s| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hlim : Tendsto (fun n : ℕ => (1 + (p - s) ^ n) / 2) atTop (nhds ((1 + 0) / 2)) :=
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_add 1).div_const 2
  have := ENNReal.tendsto_ofReal hlim
  simp only [hform]
  convert this using 2
  rw [add_zero, ENNReal.ofReal_div_of_pos two_pos]
  simp

theorem tsum_top_of_tendsto (a : ℕ → ℝ≥0∞) (h : Tendsto a atTop (nhds (1 / 2 : ℝ≥0∞))) :
    (∑' n, a n) = ⊤ := by
  by_contra hne
  have h0 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hne
  rw [Nat.cofinite_eq_atTop] at h0
  have := tendsto_nhds_unique h h0
  simp at this

theorem p5_mem_H (x : ExampleGroup) : x ∈ exampleSubgroup ↔ x.2 = 1 := by
  unfold exampleSubgroup
  rw [MonoidHom.mem_ker]
  rfl

noncomputable def p5_e : exampleSubgroup :=
  ⟨(Multiplicative.ofAdd (1 : ZMod 2), 1), (p5_mem_H _).2 rfl⟩

theorem p5_e_ne : p5_e ≠ 1 := by
  intro h
  have h1 := congrArg (fun x : exampleSubgroup => Multiplicative.toAdd (x : ExampleGroup).1) h
  simp [p5_e] at h1

theorem p5_hK : ∀ x : exampleSubgroup, x = 1 ∨ x = p5_e := by
  rintro ⟨⟨u, v⟩, hx⟩
  have hv : v = 1 := (p5_mem_H _).1 hx
  subst hv
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (Multiplicative.toAdd u) with h | h
  · left
    apply Subtype.ext
    show (u, (1 : FreeGroup (Fin 2))) = (1 : ExampleGroup)
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    show u = 1
    rw [← ofAdd_toAdd u, h]; rfl
  · right
    apply Subtype.ext
    show (u, (1 : FreeGroup (Fin 2))) = ((Multiplicative.ofAdd (1 : ZMod 2), 1) : ExampleGroup)
    rw [Prod.ext_iff]
    refine ⟨?_, rfl⟩
    show u = Multiplicative.ofAdd 1
    rw [← ofAdd_toAdd u, h]

theorem p5_law_val (x : ExampleGroup) (h1 : x.1 = Multiplicative.ofAdd (1 : ZMod 2))
    (h2 : x.2 = 1 ∨ ∃ i : Fin 2, x.2 = FreeGroup.of i ∨ x.2 = (FreeGroup.of i)⁻¹) :
    exampleLaw x = 1 / 5 := by
  unfold exampleLaw
  rw [if_pos ⟨h1, h2⟩]

theorem p5_fr_e_ne : firstReturn exampleSubgroup exampleLaw p5_e ≠ 0 := by
  have key : exampleLaw ((Multiplicative.ofAdd (1 : ZMod 2), 1) : ExampleGroup) ≤
      firstReturn exampleSubgroup exampleLaw p5_e := by
    unfold firstReturn
    refine le_trans ?_ (ENNReal.le_tsum 0)
    refine le_trans ?_ (ENNReal.le_tsum (fun _ : Fin 1 =>
      ((Multiplicative.ofAdd (1 : ZMod 2), 1) : ExampleGroup)))
    rw [if_pos]
    · simp
    · refine ⟨?_, fun j hj hj' => by omega⟩
      simp [p5_e]
  have hv := p5_law_val ((Multiplicative.ofAdd (1 : ZMod 2), 1) : ExampleGroup) rfl (Or.inl rfl)
  intro h0
  rw [hv, h0] at key
  simp at key

theorem p5_fr_one_ne : firstReturn exampleSubgroup exampleLaw 1 ≠ 0 := by
  let a : Fin 2 → ExampleGroup := ![(Multiplicative.ofAdd (1 : ZMod 2), FreeGroup.of 0),
    (Multiplicative.ofAdd (1 : ZMod 2), (FreeGroup.of 0)⁻¹)]
  have key : (∏ i : Fin 2, exampleLaw (a i)) ≤ firstReturn exampleSubgroup exampleLaw 1 := by
    unfold firstReturn
    refine le_trans ?_ (ENNReal.le_tsum 1)
    refine le_trans ?_ (ENNReal.le_tsum a)
    rw [if_pos]
    refine ⟨?_, ?_⟩
    · simp only [a, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
      apply Prod.ext
      · show Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd (1 : ZMod 2) * 1) = 1
        rfl
      · simp
    · intro j hj hj'
      have hj1 : j = 1 := by omega
      subst hj1
      rw [p5_mem_H]
      simp [a, List.ofFn_succ]
  have h1 : exampleLaw (a 0) = 1 / 5 := p5_law_val _ rfl (Or.inr ⟨0, Or.inl rfl⟩)
  have h2 : exampleLaw (a 1) = 1 / 5 := p5_law_val _ rfl (Or.inr ⟨0, Or.inr rfl⟩)
  rw [Fin.prod_univ_two, h1, h2] at key
  intro h0
  rw [h0] at key
  simp at key

theorem ex_cond : (∑' n : ℕ, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ ∧
      Tendsto (fun n : ℕ => walkMass (conditionedStep exampleSubgroup exampleLaw) n 1)
        atTop (nhds (1 / 2 : ℝ≥0∞)) := by
  have hμ := ex_isWalkLaw.1
  have hr0 : returnMass exampleSubgroup exampleLaw ≠ 0 :=
    (returnMass_pos_sym exampleSubgroup exampleLaw hμ ex_isWalkLaw.2.2.1).ne'
  have hrt : returnMass exampleSubgroup exampleLaw ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (returnMass_le_one exampleSubgroup exampleLaw hμ)
  have hsum : conditionedStep exampleSubgroup exampleLaw 1 +
      conditionedStep exampleSubgroup exampleLaw p5_e = 1 := by
    unfold conditionedStep
    rw [ENNReal.div_add_div_same, ← p5_tsum_two p5_e p5_e_ne p5_hK]
    exact ENNReal.div_self hr0 hrt
  have hq1 : 0 < conditionedStep exampleSubgroup exampleLaw 1 := by
    unfold conditionedStep
    exact ENNReal.div_pos_iff.2 ⟨p5_fr_one_ne, hrt⟩
  have hqe : 0 < conditionedStep exampleSubgroup exampleLaw p5_e := by
    unfold conditionedStep
    exact ENNReal.div_pos_iff.2 ⟨p5_fr_e_ne, hrt⟩
  have hlim := two_state_limit p5_e p5_e_ne p5_hK _ hsum hq1 hqe
  exact ⟨tsum_top_of_tendsto _ hlim, hlim⟩


theorem solution :
    (∀ {G : Type*} [Group G] [Countable G] (H : Subgroup G)
      (μ : G → ℝ≥0∞), IsWalkLaw μ →
      0 < returnMass H μ ∧ returnMass H μ ≤ 1 ∧
      ∀ y : H,
        (∑' n : ℕ, walkMass μ n (y : G)) =
          ∑' n : ℕ, returnMass H μ ^ n * walkMass (conditionedStep H μ) n y) ∧
    (IsWalkLaw exampleLaw ∧ Infinite (ExampleGroup ⧸ exampleSubgroup) ∧
      (∑' n : ℕ, walkMass exampleLaw n 1) ≠ ⊤ ∧
      (∑' n : ℕ, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ ∧
      Tendsto (fun n : ℕ => walkMass (conditionedStep exampleSubgroup exampleLaw) n 1)
        atTop (nhds (1 / 2 : ℝ≥0∞)) ∧
      ∀ n : ℕ,
        0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
        walkMass exampleLaw n 1 /
          (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
          (if n % 2 = 0 then 1 else 0)) :=
  ⟨fun H μ hμ => general_part H μ hμ, ex_isWalkLaw, ex_infinite, ex_transient, ex_cond.1, ex_cond.2,
    ex_fixed_time⟩

end OMA.Aux234400

theorem OMA.solution : type_of% @OMA.S_mo_234400.main := OMA.Aux234400.solution
