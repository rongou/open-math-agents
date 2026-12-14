import OMAStatements.S_mo_202089
import Mathlib

namespace OMA.W245

open Finset

theorem colcard {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (c : β) :
    (E.filter (fun p => p.2 = c)).card = (univ.filter (fun a : α => (a, c) ∈ E)).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [mem_filter, mem_univ, true_and]
    rw [← h2]
    exact h1
  · intro p hp q hq e
    simp only [mem_filter] at hp hq
    exact Prod.ext e (hp.2.trans hq.2.symm)
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    exact ⟨(a, c), by simp [ha], rfl⟩

theorem dc {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (s t : ℕ)
    (h : ∀ (A : Finset α) (B : Finset β), A.card = s → B.card = t → ¬ A ×ˢ B ⊆ E) :
    ∑ c : β, ((E.filter (fun p => p.2 = c)).card).choose s ≤
      (t - 1) * (Fintype.card α).choose s := by
  have key : ∀ c : β, ((E.filter (fun p => p.2 = c)).card).choose s =
      (((univ : Finset α).powersetCard s).filter (fun A => ∀ a ∈ A, (a, c) ∈ E)).card := by
    intro c
    rw [colcard, ← Finset.card_powersetCard]
    congr 1
    ext A
    simp [Finset.mem_powersetCard, Finset.subset_iff, and_comm]
  simp_rw [key, Finset.card_filter]
  rw [Finset.sum_comm]
  have hb : ∀ A ∈ (univ : Finset α).powersetCard s,
      (∑ c : β, if (∀ a ∈ A, (a, c) ∈ E) then 1 else 0) ≤ t - 1 := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [← Finset.card_filter]
    by_contra hc
    rw [not_le] at hc
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset β).filter (fun c => ∀ a ∈ A, (a, c) ∈ E)) (n := t) (by omega)
    apply h A B hA.2 hBc
    intro p hp
    rw [Finset.mem_product] at hp
    have := hB hp.2
    simp only [mem_filter, mem_univ, true_and] at this
    exact this p.1 hp.1
  calc _ ≤ ∑ A ∈ (univ : Finset α).powersetCard s, (t - 1) := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]


theorem kst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h : ∀ (A : Finset α) (B : Finset β), A.card = s → B.card = t → ¬ A ×ˢ B ⊆ E) :
    (E.card : ℝ) ≤ ((t:ℝ) - 1) ^ (1 / (s:ℝ)) * (Fintype.card α : ℝ) *
      (Fintype.card β : ℝ) ^ (1 - 1 / (s:ℝ)) + ((s:ℝ) - 1) * (Fintype.card β : ℝ) := by
  set m := Fintype.card α
  set n := Fintype.card β
  set d : β → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  have hE : E.card = ∑ c : β, d c := card_eq_sum_card_fiberwise (by intro p _; simp)
  have hdc := dc E s t h
  have ht1 : (0:ℝ) ≤ (t:ℝ) - 1 := by
    have : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  set x : β → ℝ := fun c => max ((d c : ℝ) - ((s:ℝ) - 1)) 0 with hx
  have hx0 : ∀ c, 0 ≤ x c := fun c => le_max_right _ _
  have hx1 : ∀ c, x c ^ s ≤ (s.factorial : ℝ) * ((d c).choose s : ℝ) := by
    intro c
    by_cases hc : s ≤ d c
    · have e1 : x c = ((d c + 1 - s : ℕ) : ℝ) := by
        simp only [hx]
        rw [max_eq_left]
        · rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        · have : (s:ℝ) ≤ d c := by exact_mod_cast hc
          linarith
      rw [e1, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.pow_sub_le_descFactorial _ _
    · have e1 : x c = 0 := by
        simp only [hx]
        rw [max_eq_right]
        have : (d c : ℝ) + 1 ≤ s := by exact_mod_cast (show d c + 1 ≤ s by omega)
        linarith
      rw [e1, zero_pow (by omega)]
      positivity
  have hm : (s.factorial : ℝ) * (m.choose s : ℝ) ≤ (m:ℝ) ^ s := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hsum : ∑ c, x c ^ s ≤ ((t:ℝ) - 1) * (m:ℝ) ^ s := by
    have hdcR : (∑ c, ((d c).choose s : ℝ)) ≤ ((t:ℝ) - 1) * (m.choose s : ℝ) := by
      have h2 : ((∑ c : β, (d c).choose s : ℕ) : ℝ) ≤ (((t - 1) * m.choose s : ℕ) : ℝ) := by
        exact_mod_cast hdc
      rw [Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sum] at h2
      simpa using h2
    calc ∑ c, x c ^ s ≤ ∑ c, (s.factorial : ℝ) * ((d c).choose s : ℝ) :=
          Finset.sum_le_sum (fun c _ => hx1 c)
      _ = (s.factorial : ℝ) * ∑ c, ((d c).choose s : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (s.factorial : ℝ) * (((t:ℝ) - 1) * (m.choose s : ℝ)) := by gcongr
      _ = ((t:ℝ) - 1) * ((s.factorial : ℝ) * (m.choose s : ℝ)) := by ring
      _ ≤ ((t:ℝ) - 1) * (m:ℝ) ^ s := by gcongr
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hpm : (∑ c, x c) ^ (k + 1) ≤ (n:ℝ) ^ k * ∑ c, x c ^ (k + 1) := by
    have := pow_sum_le_card_mul_sum_pow (s := (univ : Finset β)) (f := x) (fun c _ => hx0 c) k
    simpa [n] using this
  have hlow : (E.card : ℝ) - (((k+1:ℕ):ℝ) - 1) * n ≤ ∑ c, x c := by
    have h3 : ∀ c, (d c : ℝ) - (((k+1:ℕ):ℝ) - 1) ≤ x c := fun c => le_max_left _ _
    have h4 := Finset.sum_le_sum (fun c (_ : c ∈ (univ : Finset β)) => h3 c)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    rw [hE, Nat.cast_sum]
    linarith
  set R := ((t:ℝ) - 1) ^ (1 / ((k+1:ℕ):ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / ((k+1:ℕ):ℝ)) with hR
  have hR0 : 0 ≤ R := by
    have := Real.rpow_nonneg ht1 (1 / ((k+1:ℕ):ℝ))
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (1 - 1 / ((k+1:ℕ):ℝ))
    positivity
  have hRpow : R ^ (k+1) = ((t:ℝ) - 1) * (m:ℝ)^(k+1) * (n:ℝ)^k := by
    have e1 : (((t:ℝ) - 1) ^ (1 / ((k+1:ℕ):ℝ))) ^ (k+1) = (t:ℝ) - 1 := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow ht1 (by omega)
    have e2 : ((n:ℝ) ^ (1 - 1 / ((k+1:ℕ):ℝ))) ^ (k+1) = (n:ℝ)^k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have : (1 - 1 / ((k+1:ℕ):ℝ)) * ((k+1 : ℕ) : ℝ) = (k:ℝ) := by
        push_cast
        field_simp
        ring
      rw [this, Real.rpow_natCast]
    rw [hR, mul_pow, mul_pow, e1, e2]
  have hSR : ∑ c, x c ≤ R := by
    rw [← pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun c _ => hx0 c)) hR0 (by omega : k + 1 ≠ 0),
      hRpow]
    calc _ ≤ _ := hpm
      _ ≤ (n:ℝ)^k * (((t:ℝ) - 1) * (m:ℝ)^(k+1)) := by gcongr
      _ = _ := by ring
  linarith


theorem reiman (m n : ℕ) (hn : 0 < n) (E : Finset (Fin m × Fin n))
    (h : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), A.card = 2 → B.card = 2 → ¬ A ×ˢ B ⊆ E) :
    (E.card : ℝ) ≤
      ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  have h2 := dc E 2 2 h
  simp only [Fintype.card_fin] at h2
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  have hEc : E.card = ∑ c : Fin n, d c := card_eq_sum_card_fiberwise (by intro p _; simp)
  have hR : (∑ c, ((d c:ℝ) * (d c - 1) / 2)) ≤ (m:ℝ) * (m - 1) / 2 := by
    have h3 : ((∑ c : Fin n, (d c).choose 2 : ℕ) : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa using h2)
    rw [Nat.cast_sum] at h3
    simpa only [Nat.cast_choose_two] using h3
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun c => (d c : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  set e := (E.card : ℝ) with he0
  have he : e = ∑ c, (d c : ℝ) := by rw [he0, hEc, Nat.cast_sum]
  have hsq : ∑ c, (d c : ℝ) ^ 2 - e ≤ (m:ℝ) * (m - 1) := by
    have : ∑ c, ((d c:ℝ) * (d c - 1) / 2) = (∑ c, (d c : ℝ) ^ 2 - ∑ c, (d c : ℝ)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      ext c
      ring
    rw [this] at hR
    rw [he]
    linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have key : e ^ 2 ≤ (n:ℝ) * ((m:ℝ) * (m - 1) + e) := by
    rw [he] at hsq ⊢
    nlinarith
  have hy : (2 * e / n - 1) ^ 2 ≤ 1 + 4 * (m:ℝ) * ((m:ℝ) - 1) / n := by
    have q1 : (2 * e / n - 1) ^ 2 = (4 * e ^ 2 - 4 * e * n + n ^ 2) / n ^ 2 := by
      field_simp
      ring
    have q2 : 1 + 4 * (m:ℝ) * ((m:ℝ) - 1) / n = (n ^ 2 + 4 * m * (m - 1) * n) / n ^ 2 := by
      field_simp
    rw [q1, q2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h5 := Real.abs_le_sqrt hy
  have h6 := le_abs_self (2 * e / n - 1)
  have q3 : e = (n:ℝ) / 2 * (1 + (2 * e / n - 1)) := by
    field_simp
    ring
  rw [q3]
  gcongr
  linarith

def fano : Finset (Fin 7 × Fin 7) :=
  {(0,0),(0,1),(0,2),(1,0),(1,3),(1,4),(2,0),(2,5),(2,6),(3,1),(3,3),(3,5),
   (4,1),(4,4),(4,6),(5,2),(5,3),(5,6),(6,2),(6,4),(6,5)}

theorem fano_card : fano.card = 21 := by decide +kernel

theorem fano_key : ∀ a1 a2 b1 b2 : Fin 7, a1 ≠ a2 → b1 ≠ b2 →
    ¬ ((a1, b1) ∈ fano ∧ (a1, b2) ∈ fano ∧ (a2, b1) ∈ fano ∧ (a2, b2) ∈ fano) := by
  decide +kernel

end OMA.W245

theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n t ht htn
    constructor
    · intro E hE
      obtain ⟨r, -, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := E) (t := (Finset.univ : Finset (Fin m))) (f := Prod.fst) (n := t - 1)
        (by intro _ _; exact Finset.mem_univ _) (by simpa using hE)
      have hinj : Set.InjOn Prod.snd (E.filter (fun x => x.1 = r) : Set (Fin m × Fin n)) := by
        intro p hp q hq e
        have hp := Finset.mem_coe.mp hp
        have hq := Finset.mem_coe.mp hq
        rw [Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) e
      obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq
        (s := (E.filter (fun x => x.1 = r)).image Prod.snd) (n := t)
        (by rw [Finset.card_image_of_injOn hinj]; omega)
      refine ⟨{r}, F, Finset.card_singleton r, hFc, ?_⟩
      intro p hp
      rw [Finset.mem_product, Finset.mem_singleton] at hp
      obtain ⟨q, hq, hq2⟩ := Finset.mem_image.mp (hF hp.2)
      rw [Finset.mem_filter] at hq
      have : q = p := Prod.ext (hq.2.trans hp.1.symm) hq2
      rw [← this]
      exact hq.1
    · obtain ⟨B0, -, hB0⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin n))) (n := t - 1) (by simp; omega)
      refine ⟨Finset.univ ×ˢ B0, by simp [hB0], ?_⟩
      rintro ⟨A, B, hA, hB, hsub⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
      have hBB : B ⊆ B0 := fun b hb =>
        (Finset.mem_product.mp (hsub ((Finset.mem_product (p := (a, b))).mpr ⟨Finset.mem_singleton_self a, hb⟩))).2
      have := Finset.card_le_card hBB
      omega
  · intro m n s t hs ht E hE
    have h : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), A.card = s → B.card = t →
        ¬ A ×ˢ B ⊆ E := fun A B hA hB hsub => hE ⟨A, B, hA, hB, hsub⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using OMA.W245.dc E s t h
    · simpa using OMA.W245.kst E s t hs ht h
    · have h' : ∀ (A : Finset (Fin n)) (B : Finset (Fin m)), A.card = t → B.card = s →
          ¬ A ×ˢ B ⊆ E.image Prod.swap := by
        intro A B hA hB hsub
        apply h B A hB hA
        intro p hp
        rw [Finset.mem_product] at hp
        have := hsub ((Finset.mem_product (p := (p.2, p.1))).mpr ⟨hp.2, hp.1⟩)
        obtain ⟨q, hq, hq2⟩ := Finset.mem_image.mp this
        have : q = p := by
          rw [← Prod.swap_swap q, hq2]
          rfl
        rw [← this]
        exact hq
      have := OMA.W245.kst (E.image Prod.swap) t s ht hs h'
      rw [Finset.card_image_of_injective _ Prod.swap_injective] at this
      simpa using this
  · intro m n hn E hE
    exact OMA.W245.reiman m n hn E (fun A B hA hB hsub => hE ⟨A, B, hA, hB, hsub⟩)
  · intro E hE
    by_contra hne
    have := OMA.W245.reiman 7 7 (by norm_num) E (fun A B hA hB hsub => hne ⟨A, B, hA, hB, hsub⟩)
    have h22 : (22:ℝ) ≤ E.card := by exact_mod_cast hE
    rw [show (1 + 4 * ((7:ℕ):ℝ) * (((7:ℕ):ℝ) - 1) / ((7:ℕ):ℝ)) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at this
    norm_num at this
    linarith
  · refine ⟨OMA.W245.fano, OMA.W245.fano_card, ?_⟩
    rintro ⟨A, B, hA, hB, hsub⟩
    obtain ⟨a1, a2, ha, rfl⟩ := Finset.card_eq_two.mp hA
    obtain ⟨b1, b2, hb, rfl⟩ := Finset.card_eq_two.mp hB
    apply OMA.W245.fano_key a1 a2 b1 b2 ha hb
    refine ⟨hsub ?_, hsub ?_, hsub ?_, hsub ?_⟩ <;> simp
