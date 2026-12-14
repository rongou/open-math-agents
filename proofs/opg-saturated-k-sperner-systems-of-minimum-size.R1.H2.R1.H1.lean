import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1.H1`:
exponential lower bound `(2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card` with `d = 33 / 32 > 1`
and `R = 40` in the linear ground-set regime `2 * r + 1 ≤ n ≤ 4 * r`.

Every `k`-subset (`k = n / 2`) of `Fin n` is covered either by some `P ∈ 𝓟` (`P ⊆ T`)
or by some `Q ∈ 𝓠` (`Disjoint Q T`), yielding the middle-layer double-counting bound
`n.choose k ≤ (𝓟.card + 𝓠.card) * (n - r).choose k`. Cancelling `n.choose k` via the
exact binomial product identity gives `∏_{j < r} (n - j) ≤ (𝓟.card + 𝓠.card) * ∏_{j < r} (n - k - j)`,
and bounding the upper half of the factors by `9 / 4` yields `(2 : ℝ) ^ ((33 / 32) * r) ≤ 𝓟.card + 𝓠.card`.
-/

namespace OMA.Proof_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H1

private lemma card_sdiff_univ {n : ℕ} (A : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n)) \ A).card = n - A.card := by
  have hun := Finset.card_union_of_disjoint (s := Finset.univ \ A) (t := A) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ A), Finset.card_fin] at hun
  omega

private lemma choose_sub_sub_le (n k : ℕ) (hkn : k ≤ n) :
    ∀ r m : ℕ, r ≤ m → m ≤ k → (n - m).choose (k - m) ≤ (n - r).choose (k - r) := by
  intro r m hrm hmk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (n - (r + (d + 1))).choose (k - (r + (d + 1))) ≤
        (n - (r + d)).choose (k - (r + d)) := by
      have ha : n - (r + d) = (n - (r + (d + 1))) + 1 := by omega
      have hb : k - (r + d) = (k - (r + (d + 1))) + 1 := by omega
      rw [ha, hb, Nat.choose_succ_succ]
      omega
    exact h1.trans (ih (by omega) (by omega))

private lemma choose_sub_mul_prod (n k : ℕ) :
    ∀ r : ℕ, k + r ≤ n →
      (n - r).choose k * ∏ j ∈ Finset.range r, (n - j) =
        n.choose k * ∏ j ∈ Finset.range r, (n - k - j) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hkr
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (n - (r + 1)).choose k * (n - r) = (n - r).choose k * (n - k - r) := by
      set m := n - (r + 1)
      have hm1 : n - r = m + 1 := by omega
      have hkm : k ≤ m := by omega
      have hsub : n - k - r = (m - k) + 1 := by omega
      rw [hm1, hsub]
      have hf1 := Nat.choose_mul_factorial_mul_factorial hkm
      have hf2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
      have hsub_eq : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub_eq, Nat.factorial_succ (m - k), Nat.factorial_succ m] at hf2
      have hfac_pos : 0 < k.factorial * (m - k).factorial := by positivity
      have hmul : (m.choose k * (m + 1)) * (k.factorial * (m - k).factorial) =
          ((m + 1).choose k * (m - k + 1)) * (k.factorial * (m - k).factorial) := by
        calc (m.choose k * (m + 1)) * (k.factorial * (m - k).factorial)
            = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by ring
          _ = (m + 1) * m.factorial := by rw [hf1]
          _ = (m + 1).choose k * k.factorial * ((m - k + 1) * (m - k).factorial) := hf2.symm
          _ = ((m + 1).choose k * (m - k + 1)) * (k.factorial * (m - k).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
    calc (n - (r + 1)).choose k * ((∏ j ∈ Finset.range r, (n - j)) * (n - r))
        = ((n - (r + 1)).choose k * (n - r)) * ∏ j ∈ Finset.range r, (n - j) := by ring
      _ = ((n - r).choose k * (n - k - r)) * ∏ j ∈ Finset.range r, (n - j) := by rw [hstep]
      _ = ((n - r).choose k * ∏ j ∈ Finset.range r, (n - j)) * (n - k - r) := by ring
      _ = (n.choose k * ∏ j ∈ Finset.range r, (n - k - j)) * (n - k - r) := by
          rw [ih (by omega)]
      _ = n.choose k * ((∏ j ∈ Finset.range r, (n - k - j)) * (n - k - r)) := by ring

private lemma choose_sub_sub_le_choose_sub (n k r : ℕ)
    (h1 : r ≤ k) (h2 : k ≤ n - k) :
    (n - r).choose (k - r) ≤ (n - r).choose k := by
  have hkn : k ≤ n := by omega
  have hkr : k + r ≤ n := by omega
  have hsym_nr : (n - r).choose (k - r) = (n - r).choose (n - k) := by
    have h := Nat.choose_symm (show k - r ≤ n - r by omega)
    rw [show n - r - (k - r) = n - k by omega] at h
    exact h.symm
  have hsym_n : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
  have hid1 := choose_sub_mul_prod n (n - k) r (by omega)
  rw [← hsym_nr, hsym_n] at hid1
  have hid2 := choose_sub_mul_prod n k r hkr
  have hprod_le : ∏ j ∈ Finset.range r, (n - (n - k) - j) ≤
      ∏ j ∈ Finset.range r, (n - k - j) := by
    refine Finset.prod_le_prod' fun j _ => ?_
    omega
  have hprod_pos : 0 < ∏ j ∈ Finset.range r, (n - j) :=
    Finset.prod_pos fun j hj => by
      have := Finset.mem_range.mp hj
      omega
  have hmul_le : (n - r).choose (k - r) * ∏ j ∈ Finset.range r, (n - j) ≤
      (n - r).choose k * ∏ j ∈ Finset.range r, (n - j) := by
    rw [hid1, hid2]
    exact Nat.mul_le_mul_left _ hprod_le
  exact Nat.le_of_mul_le_mul_right hmul_le hprod_pos

private lemma card_filter_subset_le {n k r : ℕ} (_hrk : r ≤ k) (hkn : k ≤ n)
    (P : Finset (Fin n)) (hPr : r ≤ P.card) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => P ⊆ T)).card ≤
      (n - r).choose (k - r) := by
  classical
  by_cases hPk : P.card ≤ k
  · have hle : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => P ⊆ T)).card ≤
        (((Finset.univ : Finset (Fin n)) \ P).powersetCard (k - P.card)).card := by
      refine Finset.card_le_card_of_injOn (fun T => T \ P) ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTcard, hPT⟩
        have hTc : T.card = k := (Finset.mem_powersetCard.mp hTcard).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · rw [Finset.card_sdiff_of_subset hPT, hTc]
      · intro T₁ hT₁ T₂ hT₂ heq
        dsimp only at heq
        have hP1 : P ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
        have hP2 : P ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
        calc T₁ = (T₁ \ P) ∪ P := (Finset.sdiff_union_of_subset hP1).symm
          _ = (T₂ \ P) ∪ P := by rw [heq]
          _ = T₂ := Finset.sdiff_union_of_subset hP2
    rw [Finset.card_powersetCard, card_sdiff_univ P] at hle
    exact hle.trans (choose_sub_sub_le n k hkn r P.card hPr hPk)
  · have hempty : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => P ⊆ T)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hPT
      have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2
      have := Finset.card_le_card hPT
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma card_filter_disjoint_le {n k r : ℕ}
    (Q : Finset (Fin n)) (hQr : r ≤ Q.card) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => Disjoint Q T)).card ≤
      (n - r).choose k := by
  classical
  have hsub : (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => Disjoint Q T)) ⊆
      ((Finset.univ : Finset (Fin n)) \ Q).powersetCard k := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTk, hdisj⟩
    have hTc : T.card = k := (Finset.mem_powersetCard.mp hTk).2
    refine Finset.mem_powersetCard.mpr ⟨?_, hTc⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
  calc (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T => Disjoint Q T)).card
      ≤ (((Finset.univ : Finset (Fin n)) \ Q).powersetCard k).card := Finset.card_le_card hsub
    _ = (n - Q.card).choose k := by rw [Finset.card_powersetCard, card_sdiff_univ Q]
    _ ≤ (n - r).choose k := Nat.choose_le_choose k (by omega)

private lemma middle_layer_bound {r n : ℕ} (hn_lo : 2 * r + 1 ≤ n)
    (𝓟 𝓠 : Finset (Finset (Fin n)))
    (hcov : ∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T))
    (hP_card : ∀ P ∈ 𝓟, r ≤ P.card) (hQ_card : ∀ Q ∈ 𝓠, r ≤ Q.card) :
    n.choose (n / 2) ≤ (𝓟.card + 𝓠.card) * (n - r).choose (n / 2) := by
  classical
  set k := n / 2
  have hrk : r ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hkle : k ≤ n - k := by omega
  set S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : S ⊆ (𝓟.biUnion (fun P => S.filter (fun T => P ⊆ T))) ∪
      (𝓠.biUnion (fun Q => S.filter (fun T => Disjoint Q T))) := by
    intro T hT
    rcases hcov T with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hT, hPT⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_filter.mpr ⟨hT, hQT⟩⟩)
  have hS_card : S.card = n.choose k := by
    dsimp only [S]
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hP_bd : (𝓟.biUnion (fun P => S.filter (fun T => P ⊆ T))).card ≤
      𝓟.card * (n - r).choose k := by
    calc (𝓟.biUnion (fun P => S.filter (fun T => P ⊆ T))).card
        ≤ ∑ P ∈ 𝓟, (S.filter (fun T => P ⊆ T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ 𝓟, (n - r).choose k := by
          refine Finset.sum_le_sum fun P hP => ?_
          exact (card_filter_subset_le hrk hkn P (hP_card P hP)).trans
            (choose_sub_sub_le_choose_sub n k r hrk hkle)
      _ = 𝓟.card * (n - r).choose k := by rw [Finset.sum_const, smul_eq_mul]
  have hQ_bd : (𝓠.biUnion (fun Q => S.filter (fun T => Disjoint Q T))).card ≤
      𝓠.card * (n - r).choose k := by
    calc (𝓠.biUnion (fun Q => S.filter (fun T => Disjoint Q T))).card
        ≤ ∑ Q ∈ 𝓠, (S.filter (fun T => Disjoint Q T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ 𝓠, (n - r).choose k := by
          refine Finset.sum_le_sum fun Q hQ => card_filter_disjoint_le Q (hQ_card Q hQ)
      _ = 𝓠.card * (n - r).choose k := by rw [Finset.sum_const, smul_eq_mul]
  calc n.choose k = S.card := hS_card.symm
    _ ≤ ((𝓟.biUnion (fun P => S.filter (fun T => P ⊆ T))) ∪
          (𝓠.biUnion (fun Q => S.filter (fun T => Disjoint Q T)))).card := Finset.card_le_card hsub
    _ ≤ (𝓟.biUnion (fun P => S.filter (fun T => P ⊆ T))).card +
          (𝓠.biUnion (fun Q => S.filter (fun T => Disjoint Q T))).card := Finset.card_union_le _ _
    _ ≤ 𝓟.card * (n - r).choose k + 𝓠.card * (n - r).choose k := Nat.add_le_add hP_bd hQ_bd
    _ = (𝓟.card + 𝓠.card) * (n - r).choose k := by ring

private lemma prod_ratio_bound {r n M : ℕ} (hr : 40 ≤ r) (hn_lo : 2 * r + 1 ≤ n)
    (hn_hi : n ≤ 4 * r)
    (hprod : ∏ j ∈ Finset.range r, (n - j) ≤ M * ∏ j ∈ Finset.range r, (n - n / 2 - j)) :
    2 ^ (33 * r) ≤ M ^ 32 := by
  set k := n / 2
  set m := (r + 1) / 2
  have hm_lo : 1 ≤ m := by omega
  have hm_hi : m ≤ r := by omega
  let a : ℕ → ℕ := fun j => if j = 0 then 1 else if j < m then 2 else 9
  let b : ℕ → ℕ := fun j => if j < m then 1 else 4
  have hpt : ∀ j ∈ Finset.range r, a j * (n - k - j) ≤ b j * (n - j) := by
    intro j hj
    have hjr : j < r := Finset.mem_range.mp hj
    have h2nk : 2 * (n - k) ≤ n + 1 := by omega
    dsimp only [a, b]
    split_ifs with h0 hjm hjm'
    · omega
    · omega
    · omega
    · have h2j : r ≤ 2 * j := by omega
      omega
  have hprod_ab : (∏ j ∈ Finset.range r, a j) * (∏ j ∈ Finset.range r, (n - k - j)) ≤
      (∏ j ∈ Finset.range r, b j) * (∏ j ∈ Finset.range r, (n - j)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' hpt
  have hden_pos : 0 < ∏ j ∈ Finset.range r, (n - k - j) :=
    Finset.prod_pos fun j hj => by
      have := Finset.mem_range.mp hj
      omega
  have hab_M : ∏ j ∈ Finset.range r, a j ≤ (∏ j ∈ Finset.range r, b j) * M := by
    have hmul : (∏ j ∈ Finset.range r, a j) * (∏ j ∈ Finset.range r, (n - k - j)) ≤
        ((∏ j ∈ Finset.range r, b j) * M) * (∏ j ∈ Finset.range r, (n - k - j)) := by
      calc (∏ j ∈ Finset.range r, a j) * (∏ j ∈ Finset.range r, (n - k - j))
          ≤ (∏ j ∈ Finset.range r, b j) * (∏ j ∈ Finset.range r, (n - j)) := hprod_ab
        _ ≤ (∏ j ∈ Finset.range r, b j) * (M * ∏ j ∈ Finset.range r, (n - k - j)) :=
            Nat.mul_le_mul_left _ hprod
        _ = ((∏ j ∈ Finset.range r, b j) * M) * (∏ j ∈ Finset.range r, (n - k - j)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_pos
  have ha_eval : ∏ j ∈ Finset.range r, a j = 2 ^ (m - 1) * 9 ^ (r - m) := by
    have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m r) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := Finset.mem_range.mp h1
      have := (Finset.mem_Ico.mp h2).1
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ j ∈ Finset.range m, a j = 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [Finset.prod_range_succ']
      have ha0 : a 0 = 1 := by simp [a]
      rw [ha0, mul_one]
      have hcongr : ∀ j ∈ Finset.range (m - 1), a (j + 1) = 2 := by
        intro j hj
        have := Finset.mem_range.mp hj
        have h2 : j + 1 < m := by omega
        simp [a, h2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
    have hright : ∏ j ∈ Finset.Ico m r, a j = 9 ^ (r - m) := by
      have hcongr : ∀ j ∈ Finset.Ico m r, a j = 9 := by
        intro j hj
        have h1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
        have h2 : ¬ j < m := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [a, h1, h2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico]
    rw [hleft, hright]
  have hb_eval : ∏ j ∈ Finset.range r, b j = 4 ^ (r - m) := by
    have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m r) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := Finset.mem_range.mp h1
      have := (Finset.mem_Ico.mp h2).1
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ j ∈ Finset.range m, b j = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have := Finset.mem_range.mp hj
      simp [b, this]
    have hright : ∏ j ∈ Finset.Ico m r, b j = 4 ^ (r - m) := by
      have hcongr : ∀ j ∈ Finset.Ico m r, b j = 4 := by
        intro j hj
        have h2 : ¬ j < m := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [b, h2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico]
    rw [hleft, one_mul, hright]
  rw [ha_eval, hb_eval] at hab_M
  have hpow32 : (2 ^ (m - 1) * 9 ^ (r - m)) ^ 32 ≤ (4 ^ (r - m) * M) ^ 32 :=
    Nat.pow_le_pow_left hab_M 32
  have h9_8 : 2 ^ 25 ≤ 9 ^ 8 := by decide
  have h9_bd : 2 ^ (100 * (r - m)) ≤ 9 ^ (32 * (r - m)) := by
    calc 2 ^ (100 * (r - m))
        = (2 ^ 25) ^ (4 * (r - m)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (9 ^ 8) ^ (4 * (r - m)) := Nat.pow_le_pow_left h9_8 _
      _ = 9 ^ (32 * (r - m)) := by rw [← pow_mul]; congr 1; ring
  have hlhs_ge : 2 ^ (32 * (m - 1) + 100 * (r - m)) ≤ (2 ^ (m - 1) * 9 ^ (r - m)) ^ 32 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (m - 1) 32, mul_comm (r - m) 32]
    exact Nat.mul_le_mul_left _ h9_bd
  have hrhs_eq : (4 ^ (r - m) * M) ^ 32 = 2 ^ (64 * (r - m)) * M ^ 32 := by
    rw [mul_pow]
    congr 1
    calc (4 ^ (r - m)) ^ 32 = ((2 ^ 2) ^ (r - m)) ^ 32 := by norm_num
      _ = 2 ^ (64 * (r - m)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hexp_le : 33 * r + 64 * (r - m) ≤ 32 * (m - 1) + 100 * (r - m) := by omega
  have hmul_2 : 2 ^ (64 * (r - m)) * 2 ^ (33 * r) ≤ 2 ^ (64 * (r - m)) * M ^ 32 := by
    calc 2 ^ (64 * (r - m)) * 2 ^ (33 * r)
        = 2 ^ (33 * r + 64 * (r - m)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (32 * (m - 1) + 100 * (r - m)) := Nat.pow_le_pow_right (by omega) hexp_le
      _ ≤ (2 ^ (m - 1) * 9 ^ (r - m)) ^ 32 := hlhs_ge
      _ ≤ (4 ^ (r - m) * M) ^ 32 := hpow32
      _ = 2 ^ (64 * (r - m)) * M ^ 32 := hrhs_eq
  exact Nat.le_of_mul_le_mul_left hmul_2 (by positivity)

end OMA.Proof_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H1

open OMA.Proof_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1.H1 := by
  refine ⟨33 / 32, by norm_num, 40, ?_⟩
  intro r n hr hn_lo hn_hi 𝓟 𝓠 _hcross hcov hP_card hQ_card
  set k := n / 2
  have hmid := middle_layer_bound hn_lo 𝓟 𝓠 hcov hP_card hQ_card
  have hkr : k + r ≤ n := by omega
  have hid := choose_sub_mul_prod n k r hkr
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hprod : ∏ j ∈ Finset.range r, (n - j) ≤
      (𝓟.card + 𝓠.card) * ∏ j ∈ Finset.range r, (n - k - j) := by
    have hmul : n.choose k * ∏ j ∈ Finset.range r, (n - j) ≤
        n.choose k * ((𝓟.card + 𝓠.card) * ∏ j ∈ Finset.range r, (n - k - j)) := by
      calc n.choose k * ∏ j ∈ Finset.range r, (n - j)
          ≤ ((𝓟.card + 𝓠.card) * (n - r).choose k) * ∏ j ∈ Finset.range r, (n - j) :=
            Nat.mul_le_mul_right _ hmid
        _ = (𝓟.card + 𝓠.card) * ((n - r).choose k * ∏ j ∈ Finset.range r, (n - j)) := by ring
        _ = (𝓟.card + 𝓠.card) * (n.choose k * ∏ j ∈ Finset.range r, (n - k - j)) := by rw [hid]
        _ = n.choose k * ((𝓟.card + 𝓠.card) * ∏ j ∈ Finset.range r, (n - k - j)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hchoose_pos
  have hpow_nat : 2 ^ (33 * r) ≤ (𝓟.card + 𝓠.card) ^ 32 :=
    prod_ratio_bound hr hn_lo hn_hi hprod
  have hpow_real : ((2 : ℝ) ^ (33 * r)) ≤ (((𝓟.card : ℝ) + (𝓠.card : ℝ))) ^ 32 := by
    exact_mod_cast hpow_nat
  have hrpow_32 : ((2 : ℝ) ^ ((33 / 32 : ℝ) * (r : ℝ))) ^ 32 = (2 : ℝ) ^ (33 * r) := by
    rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (33 / 32 : ℝ) * (r : ℝ) * ((32 : ℕ) : ℝ) = ((33 * r : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast 2 (33 * r)
  have hle_32 : ((2 : ℝ) ^ ((33 / 32 : ℝ) * (r : ℝ))) ^ 32 ≤
      ((𝓟.card : ℝ) + (𝓠.card : ℝ)) ^ 32 := by
    rw [hrpow_32]
    exact hpow_real
  exact le_of_pow_le_pow_left₀ (by norm_num : 32 ≠ 0) (by positivity) hle_32
