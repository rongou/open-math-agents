import OMAStatements.S_oeis_a157795
import Mathlib

namespace OMA.S_oeis_a157795.Proof

open Finset Filter Real

def q0 (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter (fun u => u.1 + u.2 ≤ n)

lemma q1 {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) : S ⊆ q0 n := by
  intro u hu
  have := h.1 u hu
  simp only [q0, mem_filter, mem_product, mem_range]
  omega

lemma q2 {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) :
    S ⊆ range (n + 1) ×ˢ range (n + 1) :=
  (q1 h).trans (filter_subset _ _)

lemma q3 (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k} := by
  refine ⟨(q0 n).card, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact card_le_card (q1 hS)

lemma q4 {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) : S.card ≤ maximum n :=
  le_csSup (q3 n) ⟨S, h, rfl⟩

lemma q5 (n : ℕ) : ∃ S, Admissible n S ∧ S.card = maximum n := by
  have hne : {k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  exact Nat.sSup_mem hne (q3 n)

/-! ## The value at `n = 2` -/

lemma q6 : Admissible 2 {(1, 0), (2, 0), (0, 1), (0, 2)} := by
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp
  · intro x y r hr h1 h2 h3
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 h3
    omega

lemma q7 : q0 2 = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)} := by decide

lemma q8 {S : Finset (ℕ × ℕ)} (h : Admissible 2 S) : S.card ≤ 4 := by
  have hsub := q1 h
  rw [q7] at hsub
  have key : ∀ T ∈ ({(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)} :
        Finset (ℕ × ℕ)).powerset,
      ¬ (((0, 0) : ℕ × ℕ) ∈ T ∧ ((1, 0) : ℕ × ℕ) ∈ T ∧ ((0, 1) : ℕ × ℕ) ∈ T) →
      ¬ (((1, 0) : ℕ × ℕ) ∈ T ∧ ((2, 0) : ℕ × ℕ) ∈ T ∧ ((1, 1) : ℕ × ℕ) ∈ T) →
      ¬ (((0, 1) : ℕ × ℕ) ∈ T ∧ ((1, 1) : ℕ × ℕ) ∈ T ∧ ((0, 2) : ℕ × ℕ) ∈ T) →
      ¬ (((0, 0) : ℕ × ℕ) ∈ T ∧ ((2, 0) : ℕ × ℕ) ∈ T ∧ ((0, 2) : ℕ × ℕ) ∈ T) → T.card ≤ 4 := by
    decide
  exact key S (mem_powerset.2 hsub)
    (fun ⟨ha, hb, hc⟩ => h.2 0 0 1 one_pos ha hb hc)
    (fun ⟨ha, hb, hc⟩ => h.2 1 0 1 one_pos ha hb hc)
    (fun ⟨ha, hb, hc⟩ => h.2 0 1 1 one_pos ha hb hc)
    (fun ⟨ha, hb, hc⟩ => h.2 0 0 2 two_pos ha hb hc)

lemma q9 : maximum 2 = 4 := by
  obtain ⟨S, hS, hc⟩ := q5 2
  have h1 := q8 hS
  have h2 := q4 q6
  have h3 : ({(1, 0), (2, 0), (0, 1), (0, 2)} : Finset (ℕ × ℕ)).card = 4 := by decide
  omega

/-! ## Density tends to zero -/

def q10 (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  S.filter (fun p => p.1 ≤ c.1 ∧ p.2 ≤ c.2 ∧ (c.1 - p.1, c.2 - p.2) ∈ S)

lemma q11 {n : ℕ} {S : Finset (ℕ × ℕ)} (h : Admissible n S) (c : ℕ × ℕ) :
    IsCornerFree ((q10 S c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x₁ y₁ x₂ y₂ hc
  obtain ⟨h11, h12, h21, hsum⟩ := hc
  simp only [q10, coe_filter, Set.mem_ofPred_eq] at h11 h12 h21
  obtain ⟨h11S, h11a, h11b, h11R⟩ := h11
  obtain ⟨h12S, h12a, h12b, h12R⟩ := h12
  obtain ⟨h21S, h21a, h21b, h21R⟩ := h21
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    have hy : y₂ = y₁ + k := by omega
    subst hy
    exact h.2 x₁ y₁ k (by omega) h11S h21S h12S
  · exact heq
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
    have hy : y₁ = y₂ + k := by omega
    subst hy
    have hcor := h.2 (c.1 - (x₂ + k)) (c.2 - (y₂ + k)) k (by omega) h11R
    have e1 : c.1 - (x₂ + k) + k = c.1 - x₂ := by omega
    have e2 : c.2 - (y₂ + k) + k = c.2 - y₂ := by omega
    rw [e1, e2] at hcor
    exact hcor h21R h12R

lemma q12 (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    #{pq ∈ S ×ˢ S | pq.1 + pq.2 = c} ≤ #(q10 S c) := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro pq hpq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hpq
    obtain ⟨⟨hp, hq⟩, hsum⟩ := hpq
    simp only [q10, coe_filter, Set.mem_ofPred_eq]
    subst hsum
    refine ⟨hp, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using hq
  · intro pq hpq pq' hpq' he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hpq hpq'
    have h1 := hpq.2
    have h2 := hpq'.2
    have hfst : pq.1 = pq'.1 := he
    have hsnd : pq.2 = pq'.2 := by
      rw [← h2, hfst] at h1
      exact add_left_cancel h1
    exact Prod.ext hfst hsnd

lemma q13 {n : ℕ} (S : Finset (ℕ × ℕ)) (hS : S ⊆ range (n + 1) ×ˢ range (n + 1)) :
    ∃ c, ((#S : ℝ) ^ 2 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) ≤ #(q10 S c) := by
  set t := range (2 * n + 1) ×ˢ range (2 * n + 1) with ht
  have hmaps : ∀ pq ∈ S ×ˢ S, pq.1 + pq.2 ∈ t := by
    intro pq hpq
    rw [mem_product] at hpq
    have h1 := hS hpq.1
    have h2 := hS hpq.2
    simp only [mem_product, mem_range] at h1 h2
    simp only [ht, mem_product, mem_range, Prod.fst_add, Prod.snd_add]
    omega
  have htne : t.Nonempty := ⟨(0, 0), by simp [ht]⟩
  have htcard : (#t : ℝ) = ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    simp [ht, card_product, sq]
  have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hb : #t • ((#S : ℝ) ^ 2 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) ≤ (#(S ×ˢ S) : ℝ) := by
    rw [nsmul_eq_mul, htcard, card_product, Nat.cast_mul, mul_div_cancel₀ _ hpos.ne', sq]
  obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps htne hb
  exact ⟨c, hc.trans (by exact_mod_cast q12 S c)⟩

lemma q14 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (maximum n : ℝ) ≤ δ * ((n : ℝ) + 1) ^ 2 := by
  filter_upwards [eventually_ge_atTop (cornersTheoremBound (δ ^ 2 / 4 / 9))] with n hn
  obtain ⟨S, hS, hcard⟩ := q5 n
  have hsub := q2 hS
  obtain ⟨c, hc⟩ := q13 S hsub
  have hBsub : q10 S c ⊆ range (n + 1) ×ˢ range (n + 1) :=
    (filter_subset _ _).trans hsub
  have hfree := q11 hS c
  have hlt : (#(q10 S c) : ℝ) < δ ^ 2 / 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    by_contra hge
    push Not at hge
    exact corners_theorem_nat (by positivity) (by omega) (q10 S c) hBsub hge hfree
  rw [← hcard]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have h2pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have key : (#S : ℝ) ^ 2 < (δ * ((n : ℝ) + 1) ^ 2) ^ 2 := by
    have h1 : (#S : ℝ) ^ 2 < δ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
      have := hc.trans_lt hlt
      push_cast at this ⊢
      rwa [div_lt_iff₀ (by positivity)] at this
    have h2 : ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc (#S : ℝ) ^ 2 < δ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2 := h1
      _ ≤ δ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2 * (4 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = (δ * ((n : ℝ) + 1) ^ 2) ^ 2 := by ring
  have hnn : (0 : ℝ) ≤ δ * ((n : ℝ) + 1) ^ 2 := by positivity
  exact (abs_lt_of_sq_lt_sq' key hnn).2.le

lemma q15 :
    Tendsto (fun n : ℕ => (maximum n : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
  · exact ha.trans_le (by positivity)
  · filter_upwards [q14 (a / 2) (by positivity)] with n hn
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith

/-! ## Behrend lower bound -/

lemma q16 (n : ℕ) :
    ((n / 3 : ℕ) : ℝ) * rothNumberNat (n / 3) ≤ maximum n := by
  obtain ⟨A, hAsub, hAcard, hA⟩ := rothNumberNat_spec (n / 3)
  set L := n / 3 with hL
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 2 * L - 2 * p.2, p.2)
  have hinj : Set.InjOn f ((A ×ˢ range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, y⟩ h1 ⟨a', y'⟩ h2 he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h1 h2
    simp only [f, Prod.mk.injEq] at he
    simp only [Prod.mk.injEq]
    omega
  have hcard : ((A ×ˢ range L).image f).card = A.card * L := by
    rw [card_image_of_injOn hinj, card_product, card_range]
  have hadm : Admissible n ((A ×ˢ range L).image f) := by
    constructor
    · intro u hu
      obtain ⟨⟨a, y⟩, hp, rfl⟩ := mem_image.1 hu
      simp only [mem_product, mem_range] at hp
      have ha := hAsub hp.1
      simp only [mem_range] at ha
      simp only [f]
      omega
    · intro x y r hr h1 h2 h3
      obtain ⟨⟨a1, y1⟩, hp1, he1⟩ := mem_image.1 h1
      obtain ⟨⟨a2, y2⟩, hp2, he2⟩ := mem_image.1 h2
      obtain ⟨⟨a3, y3⟩, hp3, he3⟩ := mem_image.1 h3
      simp only [mem_product, mem_range, f, Prod.mk.injEq] at hp1 hp2 hp3 he1 he2 he3
      have hAP := hA (mem_coe.2 hp1.1) (mem_coe.2 hp2.1) (mem_coe.2 hp3.1) (by omega)
      omega
  have := q4 hadm
  rw [hcard, hAcard] at this
  calc ((L : ℕ) : ℝ) * rothNumberNat L = ((rothNumberNat L * L : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ maximum n := by exact_mod_cast this

lemma q17 (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → Real.log 16 + 4 * √t ≤ ε * t := by
  refine ⟨max (64 / ε ^ 2) (2 * Real.log 16 / ε), fun t ht => ?_⟩
  have ht1 : 64 / ε ^ 2 ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 * Real.log 16 / ε ≤ t := (le_max_right _ _).trans ht
  have htpos : 0 ≤ t := le_trans (by positivity) ht1
  have hsq : 8 / ε ≤ √t := by
    rw [show 8 / ε = √((8 / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_pow]
    norm_num
    exact ht1
  have hst : √t * √t = t := Real.mul_self_sqrt htpos
  have h1 : 4 * √t ≤ ε * t / 2 := by
    have : 8 ≤ ε * √t := by
      rw [div_le_iff₀ hε] at hsq
      linarith
    nlinarith [Real.sqrt_nonneg t]
  have h2 : Real.log 16 ≤ ε * t / 2 := by
    rw [div_le_iff₀ hε] at ht2
    linarith
  linarith

lemma q18 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (2 - ε) ≤ (maximum n : ℝ) := by
  obtain ⟨T, hT⟩ := q17 ε hε
  refine ⟨max 12 ⌈Real.exp T⌉₊, fun n hn => ?_⟩
  have hn12 : 12 ≤ n := (le_max_left _ _).trans hn
  have hnexp : Real.exp T ≤ n := (Nat.ceil_le).1 ((le_max_right _ _).trans hn)
  have hnpos : (0 : ℝ) < n := by
    have : (12 : ℝ) ≤ n := by exact_mod_cast hn12
    linarith
  have hlogn : T ≤ Real.log n := by
    rw [← Real.exp_le_exp, Real.exp_log hnpos]
    exact hnexp
  have hkey := hT _ hlogn
  set L := n / 3 with hL
  have hL4 : (n : ℝ) / 4 ≤ (L : ℝ) := by
    have h3 : n ≤ 3 * L + 2 := by omega
    have h3' : (n : ℝ) ≤ 3 * L + 2 := by exact_mod_cast h3
    have : (12 : ℝ) ≤ n := by exact_mod_cast hn12
    linarith
  have hLn : (L : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL4
  have hroth := Behrend.roth_lower_bound (N := L)
  have hcons := q16 n
  rw [← hL] at hcons
  have hlogL : Real.log L ≤ Real.log n := Real.log_le_log hLpos hLn
  have hexp : Real.exp (-4 * √(Real.log n)) ≤ Real.exp (-4 * √(Real.log L)) := by
    apply Real.exp_le_exp.2
    have := Real.sqrt_le_sqrt hlogL
    linarith
  -- n ^ (2 - ε) = exp ((2 - ε) * log n)
  have hrpow : (n : ℝ) ^ (2 - ε) = Real.exp (2 * Real.log n) * Real.exp (-(ε * Real.log n)) := by
    rw [Real.rpow_def_of_pos hnpos, ← Real.exp_add]
    congr 1
    ring
  have hsq : Real.exp (2 * Real.log n) = (n : ℝ) ^ 2 := by
    rw [show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add, Real.exp_log hnpos, sq]
  have h16 : Real.exp (-(ε * Real.log n)) ≤ Real.exp (-4 * √(Real.log n)) / 16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    have : (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
    rw [this, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  calc (n : ℝ) ^ (2 - ε) = (n : ℝ) ^ 2 * Real.exp (-(ε * Real.log n)) := by rw [hrpow, hsq]
    _ ≤ (n : ℝ) ^ 2 * (Real.exp (-4 * √(Real.log n)) / 16) := by gcongr
    _ = ((n : ℝ) / 4) * ((n : ℝ) / 4) * Real.exp (-4 * √(Real.log n)) := by ring
    _ ≤ (L : ℝ) * (L : ℝ) * Real.exp (-4 * √(Real.log L)) := by gcongr
    _ = (L : ℝ) * ((L : ℝ) * Real.exp (-4 * √(Real.log L))) := by ring
    _ ≤ (L : ℝ) * rothNumberNat L := by gcongr
    _ ≤ maximum n := hcons

end OMA.S_oeis_a157795.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a157795.main := by
  refine ⟨OMA.S_oeis_a157795.Proof.q9, OMA.S_oeis_a157795.Proof.q15, ?_⟩
  exact OMA.S_oeis_a157795.Proof.q18
