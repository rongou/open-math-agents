-- Upstream: statements/mo-249626.lean (declaration OMA.S_mo_249626.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_249626
import Mathlib

open OMA.S_mo_249626

namespace SBmo249626

theorem quad_le (n : ℕ) : ∀ cs : List (ℕ × ℕ), (∀ p ∈ cs, p.2 ≤ n) →
    sumQuad cs ≤ n * sumLinear cs
  | [], _ => by simp [sumQuad, sumLinear]
  | p :: ps, h => by
    have ih := quad_le n ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp : p.2 ≤ n := h p (by simp)
    have hm := Nat.mul_le_mul_left (p.1 * p.2) hp
    simp only [sumQuad, sumLinear, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith

theorem mem_le_lin (cs : List (ℕ × ℕ)) (p : ℕ × ℕ) (hp : p ∈ cs) :
    p.1 * p.2 ≤ sumLinear cs :=
  List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)

theorem nf_p2 (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  obtain ⟨hn, hv, hq, hl⟩ := h
  have hex : ∃ p ∈ cs, n < p.2 := by
    by_contra hc
    push Not at hc
    have h1 := quad_le n cs hc
    have h2 : n * (sumLinear cs + 3) = n * (d * n) := by rw [hl]
    nlinarith
  obtain ⟨p, hp, hpn⟩ := hex
  refine ⟨p, hp, hpn, ?_⟩
  have h1 := mem_le_lin cs p hp
  by_contra hd
  push Not at hd
  have h2 : d * n ≤ p.1 * p.2 := Nat.mul_le_mul hd hpn.le
  omega

theorem nf_conic (d n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesConic d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  obtain ⟨hn, hv, hq, hl⟩ := h
  have hex : ∃ p ∈ cs, n < p.2 := by
    by_contra hc
    push Not at hc
    have h1 := quad_le n cs hc
    have h2 : n * (sumLinear cs + 2) = n * (d * n) := by rw [hl]
    nlinarith
  obtain ⟨p, hp, hpn⟩ := hex
  refine ⟨p, hp, hpn, ?_⟩
  have h1 := mem_le_lin cs p hp
  by_contra hd
  push Not at hd
  have h2 : d * n ≤ p.1 * p.2 := Nat.mul_le_mul hd hpn.le
  omega

theorem filt (n : ℕ) : ∀ cs : List (ℕ × ℕ), validCenters cs →
    (cs.filter (fun p => decide (n < p.2))).length * (n + 1) ≤ sumLinear cs
  | [], _ => by simp [sumLinear]
  | p :: ps, hv => by
    have ih := filt n ps (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have h1 : 1 ≤ p.1 := hv p (by simp)
    simp only [sumLinear] at ih ⊢
    by_cases hp : n < p.2
    · have h2 : 1 * (n + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1 hp
      simp [List.filter_cons, hp]
      nlinarith
    · simp [List.filter_cons, hp]
      nlinarith

theorem rq (d₀ ν₀ ν₁ : ℕ) : ∀ cs : List (ℕ × ℕ), (d₀, ν₀) ∈ cs →
    sumQuad (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ ^ 2 = sumQuad cs + d₀ * ν₁ ^ 2 ∧
    sumLinear (replaceFirst d₀ ν₀ ν₁ cs) + d₀ * ν₀ = sumLinear cs + d₀ * ν₁
  | [], h => by simp at h
  | p :: ps, h => by
    by_cases hp : p = (d₀, ν₀)
    · subst hp
      simp only [replaceFirst, ↓reduceIte, sumQuad, sumLinear, List.map_cons, List.sum_cons]
      exact ⟨by ring, by ring⟩
    · have hm : (d₀, ν₀) ∈ ps := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h'.symm hp
        · exact h'
      obtain ⟨ih1, ih2⟩ := rq d₀ ν₀ ν₁ ps hm
      simp only [replaceFirst, if_neg hp, sumQuad, sumLinear, List.map_cons,
        List.sum_cons] at ih1 ih2 ⊢
      constructor <;> linarith

theorem rv (d₀ ν₀ ν₁ : ℕ) (hd : 1 ≤ d₀) : ∀ cs : List (ℕ × ℕ), validCenters cs →
    validCenters (replaceFirst d₀ ν₀ ν₁ cs)
  | [], _ => by simp [replaceFirst, validCenters]
  | p :: ps, h => by
    have hps : validCenters ps := fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hp : p = (d₀, ν₀)
    · simp only [replaceFirst, if_pos hp]
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hd
      · exact hps q hq
    · simp only [replaceFirst, if_neg hp]
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h _ (by simp)
      · exact rv d₀ ν₀ ν₁ hd ps hps q hq

theorem deg2 (n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 2 n cs) (p : ℕ × ℕ) (hp : p ∈ cs)
    (hpn : n < p.2) : p.1 = 1 := by
  have hv := h.2.1 p hp
  have h1 := mem_le_lin cs p hp
  have hl := h.2.2.2
  by_contra hne
  have h2 : 2 ≤ p.1 := by omega
  have h3 : 2 * p.2 ≤ p.1 * p.2 := Nat.mul_le_mul_right _ h2
  omega

theorem deg3 (n : ℕ) (cs : List (ℕ × ℕ)) (h : satisfiesP2 3 n cs) (p : ℕ × ℕ) (hp : p ∈ cs)
    (hpn : n < p.2) : p.1 = 1 ∨ p.1 = 2 := by
  have hv := h.2.1 p hp
  have h1 := mem_le_lin cs p hp
  have hl := h.2.2.2
  by_contra hne
  have h2 : 3 ≤ p.1 := by omega
  have h3 : 3 * p.2 ≤ p.1 * p.2 := Nat.mul_le_mul_right _ h2
  omega

theorem fold_eq {r : ℕ} (f : Fin r → ℤ) : ∀ (l : List (Fin r)) (a : ℤ),
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [fold_eq f l]
    ring

theorem dp_eq {r : ℕ} (v w : ℤ × (Fin r → ℤ)) :
    dpPair v w = v.1 * w.1 - ∑ i : Fin r, v.2 i * w.2 i := by
  unfold dpPair
  rw [fold_eq (fun i => v.2 i * w.2 i), Fin.sum_univ_def]
  ring

end SBmo249626

open SBmo249626 in
theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  refine ⟨⟨nf_p2, nf_conic⟩, ⟨?_, ?_⟩, ⟨deg2, ?_, ?_, ?_⟩, ⟨deg3, ?_, ?_, ?_⟩, ?_⟩
  · intro n cs h
    obtain ⟨p, hp, -, hlt⟩ := nf_p2 1 n cs h
    have := h.2.1 p hp
    omega
  · intro n cs h
    obtain ⟨p, hp, -, hlt⟩ := nf_conic 1 n cs h
    have := h.2.1 p hp
    omega
  · intro n cs h
    have hf := filt n cs h.2.1
    obtain ⟨p, hp, hpn, -⟩ := nf_p2 2 n cs h
    have hpos : 0 < (cs.filter (fun p => decide (n < p.2))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hp, by simpa using hpn⟩)
    have hl := h.2.2.2
    have hle : (cs.filter (fun p => decide (n < p.2))).length ≤ 1 := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_right (n + 1) hc
      omega
    omega
  · intro n ν
    simp only [bertini2, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  · intro isMobile hcl n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      obtain ⟨p, hp, hpn, -⟩ := nf_p2 2 n cs hs
      have hp1 : p.1 = 1 := deg2 n cs hs p hp hpn
      have hmem : (1, p.2) ∈ cs := by
        have e : (1, p.2) = p := Prod.ext hp1.symm rfl
        rw [e]; exact hp
      obtain ⟨h34, hm'⟩ := hcl n cs hm hs p.2 hmem hpn
      obtain ⟨hn, hv, hQ, hL⟩ := hs
      obtain ⟨hq, hl⟩ := rq 1 p.2 (4 * n - 3 * p.2) cs hmem
      obtain ⟨a, ha⟩ : ∃ a, a + 3 * p.2 = 4 * n := ⟨4 * n - 3 * p.2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, b + 2 * p.2 = 3 * n := ⟨3 * n - 2 * p.2, by omega⟩
      have e1 : 4 * n - 3 * p.2 = a := by omega
      have e2 : 3 * n - 2 * p.2 = b := by omega
      rw [e1, e2] at hm'
      rw [e1] at hq hl
      have hii : sumQuad (replaceFirst 1 p.2 a cs) + 1 = 2 * b ^ 2 := by
        zify at hq hQ ha hb ⊢
        have ha' : (a : ℤ) = 4 * n - 3 * p.2 := by linarith
        have hb' : (b : ℤ) = 3 * n - 2 * p.2 := by linarith
        linear_combination hq + hQ + ((a : ℤ) + 4 * n - 3 * p.2) * ha' -
          2 * ((b : ℤ) + 3 * n - 2 * p.2) * hb'
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · subst h0; simp at hii
        · exact h0
      exact ih b (by omega) _ hm' ⟨hb1, rv 1 p.2 a le_rfl cs hv, hii, by omega⟩
  · intro n ν
    simp only [geiser3, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  · intro n ν
    simp only [bertini3, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  · intro isMobile hcl n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro cs hm hs
      obtain ⟨p, hp, hpn, -⟩ := nf_p2 3 n cs hs
      obtain ⟨hc1, hc2⟩ := hcl n cs hm hs
      rcases deg3 n cs hs p hp hpn with hp1 | hp1
      · have hmem : (1, p.2) ∈ cs := by
          have e : (1, p.2) = p := Prod.ext hp1.symm rfl
          rw [e]; exact hp
        obtain ⟨h34, hm'⟩ := hc1 p.2 hmem hpn
        obtain ⟨hn, hv, hQ, hL⟩ := hs
        obtain ⟨hq, hl⟩ := rq 1 p.2 (3 * n - 2 * p.2) cs hmem
        obtain ⟨a, ha⟩ : ∃ a, a + 2 * p.2 = 3 * n := ⟨3 * n - 2 * p.2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, b + p.2 = 2 * n := ⟨2 * n - p.2, by omega⟩
        have e1 : 3 * n - 2 * p.2 = a := by omega
        have e2 : 2 * n - p.2 = b := by omega
        rw [e1, e2] at hm'
        rw [e1] at hq hl
        have hii : sumQuad (replaceFirst 1 p.2 a cs) + 1 = 3 * b ^ 2 := by
          zify at hq hQ ha hb ⊢
          have ha' : (a : ℤ) = 3 * n - 2 * p.2 := by linarith
          have hb' : (b : ℤ) = 2 * n - p.2 := by linarith
          linear_combination hq + hQ + ((a : ℤ) + 3 * n - 2 * p.2) * ha' -
            3 * ((b : ℤ) + 2 * n - p.2) * hb'
        have hb1 : 1 ≤ b := by
          rcases Nat.eq_zero_or_pos b with h0 | h0
          · subst h0; simp at hii
          · exact h0
        exact ih b (by omega) _ hm' ⟨hb1, rv 1 p.2 a le_rfl cs hv, hii, by omega⟩
      · have hmem : (2, p.2) ∈ cs := by
          have e : (2, p.2) = p := Prod.ext hp1.symm rfl
          rw [e]; exact hp
        obtain ⟨h56, hm'⟩ := hc2 p.2 hmem hpn
        obtain ⟨hn, hv, hQ, hL⟩ := hs
        obtain ⟨hq, hl⟩ := rq 2 p.2 (6 * n - 5 * p.2) cs hmem
        obtain ⟨a, ha⟩ : ∃ a, a + 5 * p.2 = 6 * n := ⟨6 * n - 5 * p.2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, b + 4 * p.2 = 5 * n := ⟨5 * n - 4 * p.2, by omega⟩
        have e1 : 6 * n - 5 * p.2 = a := by omega
        have e2 : 5 * n - 4 * p.2 = b := by omega
        rw [e1, e2] at hm'
        rw [e1] at hq hl
        have hii : sumQuad (replaceFirst 2 p.2 a cs) + 1 = 3 * b ^ 2 := by
          zify at hq hQ ha hb ⊢
          have ha' : (a : ℤ) = 6 * n - 5 * p.2 := by linarith
          have hb' : (b : ℤ) = 5 * n - 4 * p.2 := by linarith
          linear_combination hq + hQ + 2 * ((a : ℤ) + 6 * n - 5 * p.2) * ha' -
            3 * ((b : ℤ) + 5 * n - 4 * p.2) * hb'
        have hb1 : 1 ≤ b := by
          rcases Nat.eq_zero_or_pos b with h0 | h0
          · subst h0; simp at hii
          · exact h0
        exact ih b (by omega) _ hm' ⟨hb1, rv 2 p.2 a (by norm_num) cs hv, hii, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨le_rfl, ?_, by simp [sumQuad], by simp [sumLinear]⟩
      intro p hp
      simp at hp
      subst hp
      norm_num
    · refine ⟨by norm_num, ?_, by simp [sumQuad], by simp [sumLinear]⟩
      intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · rw [dp_eq]; simp [dpCanonical]
    · rw [dp_eq]; simp [dpCanonical]
    · rw [dp_eq]; simp [dpCanonical]
    · intro r k
      rw [dp_eq, dp_eq]
      simp [dpExceptional, dpCanonical]
    · intro v w
      constructor
      · rw [dp_eq, dp_eq, Fin.sum_univ_castSucc (n := 6)]
        simp [dpBlowUp67]
      · rw [dp_eq]
        have hs : ∀ i : Fin 7, (dpBlowUp67 v).2 i * (dpExceptional (r := 7) ⟨6, by omega⟩).2 i = 0 := by
          intro i
          simp only [dpBlowUp67, dpExceptional]
          by_cases h : i.val < 6
          · have h7 : i ≠ 6 := fun e => by rw [e] at h; simp at h
            simp [h, h7]
          · simp [h]
        simp only [hs, Finset.sum_const_zero]
        simp [dpExceptional]
    · refine Prod.ext rfl (funext fun i => ?_)
      simp only [dpBlowUp67, dpCanonical, dpExceptional]
      by_cases h : i.val < 6
      · have h6 : i.val ≠ 6 := by omega
        simp [h, h6, Fin.ext_iff]
      · have h6 : i.val = 6 := by omega
        simp [h, h6, Fin.ext_iff]
