import OMAStatements.S_mo_228427
import Mathlib

open Finset

def cnt : ℕ → ℤ → ℤ → ℕ
  | 0, s, q => if s = 0 ∧ q = 0 then 1 else 0
  | n+1, s, q => if q < s ∨ q < -s then 0 else
      cnt n (s+1) (q-1) + cnt n s q + cnt n (s-1) (q-1) + cnt n (s-2) (q-4) + cnt n (s-3) (q-9)

lemma cnt_neg (n : ℕ) (s q : ℤ) (hq : q < s ∨ q < -s) : cnt n s q = 0 := by
  cases n with
  | zero => simp only [cnt]; rw [if_neg]; omega
  | succ n => simp only [cnt]; rw [if_pos hq]

lemma sum_le_sq {n : ℕ} (b : Fin n → ℤ) : ∑ i, b i ≤ ∑ i, b i ^ 2 ∧ -∑ i, b i ≤ ∑ i, b i ^ 2 := by
  constructor
  · exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (b i - 1)])
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (b i + 1)])

lemma key (n : ℕ) : ∀ s q : ℤ,
    ((Fintype.piFinset fun _ : Fin n => Icc (-1:ℤ) 3).filter
      (fun b => ∑ i, b i = s ∧ ∑ i, b i ^ 2 = q)).card = cnt n s q := by
  induction n with
  | zero =>
    intro s q
    simp only [Finset.univ_eq_empty, Finset.sum_empty, cnt]
    by_cases h : s = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb
      exact h ⟨hb.1.symm, hb.2.symm⟩
  | succ n ih =>
    intro s q
    have hmap := Finset.card_map (f := (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).symm.toEmbedding) (s :=
      ((Fintype.piFinset fun _ : Fin (n+1) => Icc (-1:ℤ) 3).filter
      (fun b => ∑ i, b i = s ∧ ∑ i, b i ^ 2 = q)))
    rw [← hmap]
    have hset : ((Fintype.piFinset fun _ : Fin (n+1) => Icc (-1:ℤ) 3).filter
      (fun b => ∑ i, b i = s ∧ ∑ i, b i ^ 2 = q)).map
        (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).symm.toEmbedding =
        (Icc (-1:ℤ) 3 ×ˢ Fintype.piFinset fun _ : Fin n => Icc (-1:ℤ) 3).filter
          (fun p => p.1 + ∑ i, p.2 i = s ∧ p.1 ^ 2 + ∑ i, p.2 i ^ 2 = q) := by
      ext ⟨x, t⟩
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_product,
        Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fintype.mem_piFinset, Fin.forall_fin_succ]
    rw [hset, Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter]
    have e : ∀ x : ℤ, ((Fintype.piFinset fun _ : Fin n => Icc (-1:ℤ) 3).filter
        (fun i => x + ∑ j, i j = s ∧ x ^ 2 + ∑ j, i j ^ 2 = q)) =
        ((Fintype.piFinset fun _ : Fin n => Icc (-1:ℤ) 3).filter
        (fun i => ∑ j, i j = s - x ∧ ∑ j, i j ^ 2 = q - x ^ 2)) := by
      intro x
      apply Finset.filter_congr
      intro i _
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [Finset.sum_congr rfl (fun x _ => by rw [e x, ih])]
    rw [show Icc (-1:ℤ) 3 = {-1, 0, 1, 2, 3} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [cnt]
    split_ifs with hq
    · rw [← ih, ← ih, ← ih, ← ih, ← ih]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, add_eq_zero_iff_of_nonneg,
        Nat.zero_le]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · intro b _ hb
        have := sum_le_sq b
        omega
    · norm_num
      ring

open OMA.S_mo_228427 in
lemma exc_iff (D : ℤ × (Fin 8 → ℤ)) :
    D ∈ Exc ↔ ∑ i, D.2 i = 3 * D.1 - 1 ∧ ∑ i, D.2 i ^ 2 = D.1 ^ 2 + 1 := by
  simp only [Exc, Set.mem_ofPred_eq, ip, K, mul_neg, mul_one, Finset.sum_neg_distrib, sq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma bounds (a : ℤ) (b : Fin 8 → ℤ) (h1 : ∑ i, b i = 3 * a - 1)
    (h2 : ∑ i, b i ^ 2 = a ^ 2 + 1) : a ∈ Icc (-1:ℤ) 7 ∧ ∀ i, b i ∈ Icc (-1:ℤ) 3 := by
  constructor
  · have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 8))) (f := b)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at cs
    rw [h1, h2] at cs
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  · intro i
    have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ.erase i : Finset (Fin 8))) (f := b)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at cs
    simp only [Finset.card_univ, Fintype.card_fin] at cs
    have e1 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
    have e2 := Finset.add_sum_erase Finset.univ (fun j => b j ^ 2) (Finset.mem_univ i)
    have hq : ∑ j ∈ Finset.univ.erase i, b j = 3 * a - 1 - b i := by linarith
    have hr : ∑ j ∈ Finset.univ.erase i, b j ^ 2 = a ^ 2 + 1 - b i ^ 2 := by linarith
    rw [hq, hr] at cs
    norm_num at cs
    have key2 : (b i - 3) * (b i + 1) ≤ 0 := by nlinarith [sq_nonneg (2 * a - 3 * b i - 3)]
    rw [Finset.mem_Icc]
    constructor <;> nlinarith

open OMA.S_mo_228427 in
lemma exc_eq : Exc = ↑((Icc (-1:ℤ) 7 ×ˢ Fintype.piFinset fun _ : Fin 8 => Icc (-1:ℤ) 3).filter
    (fun D => ∑ i, D.2 i = 3 * D.1 - 1 ∧ ∑ i, D.2 i ^ 2 = D.1 ^ 2 + 1)) := by
  ext D
  rw [exc_iff]
  simp only [Finset.coe_filter, Finset.mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨bounds D.1 D.2 h1 h2, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩

set_option maxHeartbeats 4000000 in
lemma cnt_sum : ∑ a ∈ Icc (-1:ℤ) 7, cnt 8 (3 * a - 1) (a ^ 2 + 1) = 240 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_228427.main := by
  constructor
  · rw [exc_eq, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter, key]
    exact cnt_sum
  · refine ⟨?_, ?_, ?_⟩
    · rintro D ⟨h1, h2⟩
      simp only [OMA.S_mo_228427.ip, OMA.S_mo_228427.K, OMA.S_mo_228427.Roots, Set.mem_ofPred_eq, Fin.sum_univ_eight, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h1 h2 ⊢
      constructor
      · linear_combination h1 + 2 * h2
      · linear_combination h2
    · intro D _ E _ h
      exact add_right_cancel h
    · rintro v ⟨h1, h2⟩
      refine ⟨v - OMA.S_mo_228427.K, ?_, sub_add_cancel v _⟩
      simp only [OMA.S_mo_228427.ip, OMA.S_mo_228427.K, OMA.S_mo_228427.Exc, Set.mem_ofPred_eq, Fin.sum_univ_eight, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at h1 h2 ⊢
      constructor
      · linear_combination h1 - 2 * h2
      · linear_combination h2
