import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H1_R1

/-! Take `N = L + 2 * q * (d * k)` and, if `N < q * r k N`, an extremal `k`-AP-free `A ⊆ [1, N]` with
`|A| = r k N`. For a shift `t` let `S_t = {x : [k]^d | t + ∑ i, x i ∈ A}`. Each word `x` has digit sum at
most `d * k`, so it lies in `S_t` for at least `|A| - d * k` shifts `t ∈ [0, N]`; averaging over the `N + 1`
shifts gives a `t` with `k ^ d ≤ 2 * q * |S_t|`. A combinatorial line with active set `I` has digit sums
`c + |I| * a`, so a line in `S_t` would put the `k`-AP `t + c + |I| * a` in `A`.
`noapk` and `extremal` are from proverW31's earlier Erdos142 proofs (same workspace, claude-code). -/

open Erdos142 Finset

namespace OMA.ProverW35

theorem noapk (S : Set ℕ) (k : ℕ) (hk : 2 ≤ k) (hS : S.IsAPOfLengthFree (k : ℕ∞))
    (a d : ℕ) (hd : 0 < d) (h : ∀ n, n < k → a + n * d ∈ S) : False := by
  set t : Set ℕ := {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} with ht
  have htF : t = ↑((Finset.range k).image (fun n => a + n * d)) := by
    ext x
    simp only [ht, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt, exists_prop]
  have hsub : t ⊆ S := by
    intro x hx
    rw [htF] at hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact h n hn
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    simp only at hmn
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hap : t.IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_, rfl⟩
    show Set.encard t = _
    rw [htF, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  have h1 := hS t hsub hap
  have : (k : ℕ∞) ≤ (1 : ℕ) := by exact_mod_cast h1
  have := Nat.cast_le.mp this
  omega

theorem extremal (k N : ℕ) (hk : 1 ≤ k) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = r k N := by
  have hne : ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    rw [Finset.coe_empty, Set.subset_empty_iff] at ht
    subst ht
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast hk))
  have hbdd : BddAbove ({x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
      ∃ (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)), S.card = x} : Set ℕ) := by
    refine ⟨N, ?_⟩
    rintro x ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS1, hS2, hS3⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS1, hS2, hS3⟩

/-- digit sum of a word -/
def dsum (d k : ℕ) (x : Fin d → Fin k) : ℕ := ∑ i, (x i).val

theorem dsum_le (d k : ℕ) (x : Fin d → Fin k) : dsum d k x ≤ d * k := by
  unfold dsum
  calc ∑ i, (x i).val ≤ ∑ _i : Fin d, k := Finset.sum_le_sum (fun i _ => (x i).isLt.le)
    _ = d * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem dsum_line (d k : ℕ) (I : Finset (Fin d)) (w : Fin d → Fin k) :
    ∃ c : ℕ, ∀ a : Fin k, dsum d k (fun i => if i ∈ I then a else w i) = c + I.card * a.val := by
  refine ⟨∑ i, (if i ∈ I then 0 else (w i).val), fun a => ?_⟩
  unfold dsum
  have h : ∀ i, ((fun i => if i ∈ I then a else w i) i).val =
      (if i ∈ I then 0 else (w i).val) + (if i ∈ I then a.val else 0) := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

theorem perx (A : Finset ℕ) (N p : ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    A.card ≤ ((Finset.range (N + 1)).filter (fun t => t + p ∈ A)).card + p := by
  have hsub : A ⊆ ((Finset.range (N + 1)).filter (fun t => t + p ∈ A)).image (fun t => t + p) ∪
      Finset.range p := by
    intro a ha
    by_cases h : a < p
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr h)
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      have hb := Finset.mem_Icc.mp (hA ha)
      refine ⟨a - p, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]
      · show a - p + p = a
        omega
  calc A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      rw [Finset.card_range]
      exact Nat.add_le_add_right Finset.card_image_le _

theorem dcount (d k N : ℕ) (A : Finset ℕ) :
    ∑ t ∈ Finset.range (N + 1), ((Finset.univ : Finset (Fin d → Fin k)).filter
        (fun x => t + dsum d k x ∈ A)).card =
      ∑ x : Fin d → Fin k, ((Finset.range (N + 1)).filter (fun t => t + dsum d k x ∈ A)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem arith (K a m N q D : ℕ) (h1 : K * a ≤ (N + 1) * m + K * D) (h2 : N + 1 ≤ q * a)
    (h3 : 2 * q * D ≤ N + 1) : K ≤ 2 * q * m := by
  have e1 : K * (N + 1) ≤ K * (q * a) := Nat.mul_le_mul_left K h2
  have e2 : 2 * q * (K * a) ≤ 2 * q * ((N + 1) * m + K * D) := Nat.mul_le_mul_left _ h1
  have e3 : K * (2 * q * D) ≤ K * (N + 1) := Nat.mul_le_mul_left K h3
  have e4 : K * (N + 1) ≤ 2 * q * m * (N + 1) := by nlinarith [e1, e2, e3]
  exact Nat.le_of_mul_le_mul_right e4 (Nat.succ_pos N)

theorem transfer : ∀ k q d L : ℕ, 3 ≤ k → 0 < q → ∃ N : ℕ, L ≤ N ∧
    (N < q * r k N → ∃ S : Finset (Fin d → Fin k),
      k ^ d ≤ (2 * q) * S.card ∧
      ∀ (I : Finset (Fin d)) (w : Fin d → Fin k), I.Nonempty →
        ¬ ∀ a : Fin k, (fun i => if i ∈ I then a else w i) ∈ S) := by
  intro k q d L hk hq
  refine ⟨L + 2 * q * (d * k), Nat.le_add_right _ _, ?_⟩
  intro hN
  set N := L + 2 * q * (d * k) with hNdef
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := extremal k N (by omega)
  set f : ℕ → ℕ := fun t => ((Finset.univ : Finset (Fin d → Fin k)).filter
      (fun x => t + dsum d k x ∈ A)).card with hf
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨(Finset.univ : Finset (Fin d → Fin k)).filter (fun x => t0 + dsum d k x ∈ A), ?_, ?_⟩
  · -- density
    have hsum : ∑ t ∈ Finset.range (N + 1), f t ≤ (N + 1) * f t0 := by
      have := Finset.sum_le_card_nsmul (Finset.range (N + 1)) f (f t0) hmax
      rwa [Finset.card_range, smul_eq_mul] at this
    have hK : (Finset.univ : Finset (Fin d → Fin k)).card = k ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : k ^ d * A.card ≤ (N + 1) * f t0 + k ^ d * (d * k) := by
      calc k ^ d * A.card = ∑ _x : Fin d → Fin k, A.card := by
              rw [Finset.sum_const, hK, smul_eq_mul]
        _ ≤ ∑ x : Fin d → Fin k, (((Finset.range (N + 1)).filter
              (fun t => t + dsum d k x ∈ A)).card + dsum d k x) :=
            Finset.sum_le_sum (fun x _ => perx A N (dsum d k x) hAsub)
        _ = (∑ x : Fin d → Fin k, ((Finset.range (N + 1)).filter
              (fun t => t + dsum d k x ∈ A)).card) + ∑ x : Fin d → Fin k, dsum d k x :=
            Finset.sum_add_distrib
        _ ≤ (∑ x : Fin d → Fin k, ((Finset.range (N + 1)).filter
              (fun t => t + dsum d k x ∈ A)).card) + ∑ _x : Fin d → Fin k, d * k :=
            Nat.add_le_add_left (Finset.sum_le_sum (fun x _ => dsum_le d k x)) _
        _ = (∑ t ∈ Finset.range (N + 1), f t) + k ^ d * (d * k) := by
            rw [← dcount d k N A, Finset.sum_const, hK, smul_eq_mul]
        _ ≤ (N + 1) * f t0 + k ^ d * (d * k) := Nat.add_le_add_right hsum _
    have h2 : N + 1 ≤ q * A.card := by rw [hAcard]; exact hN
    have h3 : 2 * q * (d * k) ≤ N + 1 := by rw [hNdef]; omega
    exact arith (k ^ d) A.card (f t0) N q (d * k) h1 h2 h3
  · -- no combinatorial line
    intro I w hI hall
    obtain ⟨c, hc⟩ := dsum_line d k I w
    have hIpos : 0 < I.card := Finset.card_pos.mpr hI
    refine noapk (A : Set ℕ) k (by omega) hAfree (t0 + c) I.card hIpos ?_
    intro n hn
    have hm := hall ⟨n, hn⟩
    rw [Finset.mem_filter, hc] at hm
    have he : t0 + c + n * I.card = t0 + (c + I.card * (⟨n, hn⟩ : Fin k).val) := by
      show t0 + c + n * I.card = t0 + (c + I.card * n)
      ring
    rw [he]
    exact_mod_cast hm.2

end OMA.ProverW35

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.ProverW35.transfer
