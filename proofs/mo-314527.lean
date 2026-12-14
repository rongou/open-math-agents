import OMAStatements.S_mo_314527
open Finset

open scoped BigOperators
open OMA.S_mo_314527

namespace OMA.P314527

lemma relabel_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) :
    (relabelPair σ p).val = p.val.map σ := rfl

lemma relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Pair n) :
    relabelPair (σ * τ) p = relabelPair σ (relabelPair τ p) := by
  apply Subtype.ext
  simp only [relabel_val, Sym2.map_map]
  rfl

lemma relabel_one {n : ℕ} (p : Pair n) : relabelPair 1 p = p := by
  apply Subtype.ext
  simp [relabel_val, Equiv.Perm.coe_one, Sym2.map_id]

lemma relabel_trans {n : ℕ} (p q : Pair n) : ∃ τ : Equiv.Perm (Fin n), relabelPair τ p = q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  induction p using Sym2.ind with
  | _ a b =>
  induction q using Sym2.ind with
  | _ c d =>
  have hab : a ≠ b := fun h => hp (by simp [h])
  have hcd : c ≠ d := fun h => hq (by simp [h])
  refine ⟨Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c, ?_⟩
  apply Subtype.ext
  simp only [relabel_val, Sym2.map_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_left]
  have h1 : c ≠ Equiv.swap a c b := by
    intro h
    have := congrArg (Equiv.swap a c) h
    simp at this
    exact hab this
  rw [Equiv.swap_apply_of_ne_of_ne h1 hcd]

noncomputable def relabelEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pair n ≃ Pair n where
  toFun := relabelPair σ
  invFun := relabelPair σ⁻¹
  left_inv p := by rw [← relabel_mul, inv_mul_cancel, relabel_one]
  right_inv p := by rw [← relabel_mul, mul_inv_cancel, relabel_one]

lemma sum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Pair n → ℝ) :
    ∑ p, f (relabelPair σ p) = ∑ p, f p :=
  Fintype.sum_equiv (relabelEquiv σ) _ _ (fun _ => rfl)

lemma orbit_sum_const {n : ℕ} (f : Pair n → ℝ) (p p' : Pair n) :
    ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) =
      ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p') := by
  obtain ⟨τ, hτ⟩ := relabel_trans p' p
  subst hτ
  simp_rw [← relabel_mul]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

lemma card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  unfold Pair
  convert Sym2.card_subtype_not_diag (α := Fin n)
  simp

lemma orbit_sum {n : ℕ} (f : Pair n → ℝ) (p : Pair n) :
    (n.choose 2 : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ q, f q := by
  have h1 : ∑ p' : Pair n, ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p') =
      (n.choose 2 : ℝ) * ∑ σ : Equiv.Perm (Fin n), f (relabelPair σ p) := by
    simp_rw [orbit_sum_const f _ p]
    rw [sum_const, card_univ, card_pair, nsmul_eq_mul]
  rw [← h1, sum_comm]
  simp_rw [sum_relabel]
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma expected_eq {n : ℕ} (hn : 2 ≤ n) (f g : Pair n → ℝ) :
    expectedRevenue f g = (∑ p, f p) * (∑ p, g p) / (n.choose 2 : ℝ) := by
  have hN : (n.choose 2 : ℝ) ≠ 0 := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    positivity
  have hP : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    positivity
  unfold expectedRevenue
  rw [sum_comm]
  simp_rw [← mul_sum]
  have : ∀ p : Pair n, f p * ∑ σ : Equiv.Perm (Fin n), g (relabelPair σ p) =
      f p * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ q, g q) / (n.choose 2 : ℝ)) := by
    intro p
    congr 1
    rw [eq_div_iff hN, ← orbit_sum g p, mul_comm]
  simp_rw [this, ← sum_mul]
  field_simp

lemma sum_edgeIndicator {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ p, edgeIndicator G p = (G.edgeSet.ncard : ℝ) := by
  classical
  unfold edgeIndicator
  rw [sum_boole]
  norm_cast
  rw [← Fintype.card_subtype, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun e => ⟨⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩, e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma pair_sum_double {n : ℕ} (F : Sym2 (Fin n) → ℝ) :
    2 * ∑ p : Pair n, F p.val =
      ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then F s(a, b) else 0 := by
  have h1 : ∑ p : Pair n, F p.val =
      ∑ x ∈ (univ.offDiag : Finset (Fin n × Fin n)) with x.1 < x.2, F s(x.1, x.2) := by
    rw [← sum_sym2_filter_not_isDiag]
    symm
    apply sum_subtype
    intro x
    simp
  have h2 : ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then F s(a, b) else 0) =
      ∑ x ∈ (univ.offDiag : Finset (Fin n × Fin n)), F s(x.1, x.2) := by
    rw [show (univ.offDiag : Finset (Fin n × Fin n)) =
        (univ ×ˢ univ).filter (fun x => x.1 ≠ x.2) from by ext x; simp,
      sum_filter, sum_product]
  have h3 : ∑ x ∈ (univ.offDiag : Finset (Fin n × Fin n)) with ¬ x.1 < x.2, F s(x.1, x.2) =
      ∑ x ∈ (univ.offDiag : Finset (Fin n × Fin n)) with x.1 < x.2, F s(x.1, x.2) := by
    apply sum_nbij' Prod.swap Prod.swap
    · intro x hx
      simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hx ⊢
      refine ⟨fun h => hx.1 h.symm, ?_⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact lt_of_le_of_ne (not_lt.mp hx.2) (fun h => hx.1 h.symm)
    · intro x hx
      simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hx ⊢
      refine ⟨fun h => hx.1 h.symm, ?_⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact not_lt.mpr hx.2.le
    · intro x _; rfl
    · intro x _; rfl
    · intro x _
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact congrArg F Sym2.eq_swap
  rw [h2, ← sum_filter_add_sum_filter_not _ (fun x : Fin n × Fin n => x.1 < x.2), h3, h1]
  ring

def sz {n k : ℕ} (c : Fin n → Fin k) (i : Fin k) : ℕ :=
  (univ.filter (fun x => c x = i)).card

lemma mono_double {n k : ℕ} (c : Fin n → Fin k) :
    2 * ∑ p : Pair n, monoIndicator c p = ∑ i, (sz c i : ℝ) ^ 2 - n := by
  have := pair_sum_double (fun e : Sym2 (Fin n) => if (e.map c).IsDiag then (1 : ℝ) else 0)
  unfold monoIndicator
  rw [this]
  have hpt : ∀ a b : Fin n, (if a ≠ b then (if (s(a, b).map c).IsDiag then (1 : ℝ) else 0) else 0)
      = (if c b = c a then 1 else 0) - (if a = b then 1 else 0) := by
    intro a b
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, ne_eq, not_false_eq_true, if_true, if_false, sub_zero]
      by_cases h' : c a = c b
      · simp [h', h]
      · simp [h', Ne.symm h']
  simp_rw [hpt, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_boole]
  congr 1
  rw [← sum_fiberwise univ c (fun a => ((univ.filter fun b => c b = c a).card : ℝ))]
  apply sum_congr rfl
  intro i _
  rw [sq]
  rw [sum_congr rfl (g := fun _ => (sz c i : ℝ))]
  · rw [sum_const, nsmul_eq_mul]
    rfl
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    rw [ha]
    rfl

lemma sz_sum {n k : ℕ} (c : Fin n → Fin k) : ∑ i, (sz c i : ℝ) = n := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
    (t := (univ : Finset (Fin k))) (f := c) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at this
  unfold sz
  exact_mod_cast this.symm

lemma part1 {n k : ℕ} (hk : 0 < k) (i : Fin k) :
    Fintype.card {x : Fin n // color hk x = i} = n / k + if i.val < n % k then 1 else 0 := by
  have hcol : ∀ x : Fin n, color hk x = i ↔ x.val ≡ i.val [MOD k] := by
    intro x
    simp [color, Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt i.2]
  have h := Nat.count_modEq_card (b := n) hk i.val
  rw [Nat.mod_eq_of_lt i.2] at h
  rw [← h, Nat.count_eq_card_filter_range, Fintype.card_subtype]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_range] at hx ⊢
    exact ⟨x.2, (hcol x).1 hx⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    exact ⟨⟨y, hy.1⟩, by simpa using (hcol ⟨y, hy.1⟩).2 hy.2, rfl⟩

lemma sq_bound (s q : ℕ) : (2 * (q : ℝ) + 1) * s - q * (q + 1) ≤ (s : ℝ) ^ 2 := by
  rcases le_or_gt s q with h | h
  · have : (s : ℝ) ≤ q := by exact_mod_cast h
    nlinarith
  · have : (q : ℝ) + 1 ≤ s := by exact_mod_cast h
    nlinarith

lemma mono_le {n k : ℕ} (hk : 0 < k) (c : Fin n → Fin k) :
    ∑ p : Pair n, monoIndicator (color hk) p ≤ ∑ p : Pair n, monoIndicator c p := by
  suffices h : ∑ i, (sz (color (n := n) hk) i : ℝ) ^ 2 ≤ ∑ i, (sz c i : ℝ) ^ 2 by
    have h1 := mono_double (color (n := n) hk)
    have h2 := mono_double c
    linarith
  set q := n / k
  have hcol : ∀ i, (sz (color (n := n) hk) i : ℝ) ^ 2 =
      (2 * (q : ℝ) + 1) * sz (color (n := n) hk) i - q * (q + 1) := by
    intro i
    have : sz (color (n := n) hk) i = q + if i.val < n % k then 1 else 0 := by
      rw [← part1 hk i]
      unfold sz
      rw [Fintype.card_subtype]
    rw [this]
    split_ifs <;> push_cast <;> ring
  calc ∑ i, (sz (color (n := n) hk) i : ℝ) ^ 2
      = ∑ i, ((2 * (q : ℝ) + 1) * sz (color (n := n) hk) i - q * (q + 1)) :=
        sum_congr rfl (fun i _ => hcol i)
    _ = ∑ i, ((2 * (q : ℝ) + 1) * sz c i - q * (q + 1)) := by
        simp only [sum_sub_distrib, ← mul_sum, sz_sum]
    _ ≤ ∑ i, (sz c i : ℝ) ^ 2 := sum_le_sum (fun i _ => sq_bound _ _)

end OMA.P314527

open OMA.P314527
theorem OMA.solution : type_of% @OMA.S_mo_314527.main := by
  intro n k m hk hkn hnm
  have hn : 2 ≤ n := by omega
  have hN : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hrev : ∀ c : Fin n → Fin k, ∑ p : Pair n, edgeRevenue c p =
      2 * (∑ p : Pair n, monoIndicator c p) - (n.choose 2 : ℝ) := by
    intro c
    unfold edgeRevenue
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, card_pair,
      nsmul_eq_mul, mul_one]
  refine ⟨fun i => part1 hk i, ?_, ?_⟩
  · intro G hG
    rw [expected_eq hn, sum_edgeIndicator, hG, hrev]
    unfold gameValue
    field_simp
  · intro G hG c
    rw [expected_eq hn, sum_edgeIndicator, hG, hrev]
    unfold gameValue
    have hle := mono_le (n := n) hk c
    have hm : (0 : ℝ) ≤ m := by positivity
    rw [show (2 * (∑ p : Pair n, monoIndicator c p) - (n.choose 2 : ℝ)) * m / (n.choose 2 : ℝ) =
        (m : ℝ) * (2 * (∑ p : Pair n, monoIndicator c p) / (n.choose 2 : ℝ) - 1) by
      field_simp]
    gcongr
