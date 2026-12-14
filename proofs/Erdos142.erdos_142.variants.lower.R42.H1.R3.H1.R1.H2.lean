import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H1.R3.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H1.R3.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R42.H1.R3.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R42.H1.R3.H1.R2.H2.lean

/-! Reciprocal sums via dyadic shells. The cardinality lemmas come from R7.H1.R1.H2. -/
namespace A

open Erdos142 Finset

lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

lemma em {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (af hk).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cr {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

lemma rm {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, zc⟩ := em hk M
  rw [zc]
  exact cr (hS.trans (Icc_subset_Icc_right hMN)) hf

lemma ra {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  classical
  obtain ⟨S, hS, hf, zc⟩ := em hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply cr
    · intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.1 hx
      exact mem_Icc.2 ⟨(mem_Icc.1 (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply cr (filter_subset _ _)
    rw [af hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    have hm := (mem_filter.1 (h i hi)).2
    simpa [Nat.add_assoc] using hm
  have hRU : R.card ≤ U.card := by
    have hinj : Set.InjOn (fun x : ℕ => x - M) (R : Set ℕ) := by
      intro x hx y hy hxy
      dsimp at hxy
      have hxM : ¬ x ≤ M := (mem_filter.1 hx).2
      have hyM : ¬ y ≤ M := (mem_filter.1 hy).2
      omega
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro z hz
    obtain ⟨x, hxR, rfl⟩ := mem_image.1 hz
    obtain ⟨hxS, hxM⟩ := mem_filter.1 hxR
    have hxI := mem_Icc.1 (hS hxS)
    refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have hadd : M + (x - M) = x := by omega
    rwa [hadd]
  have zp : S.card = L.card + R.card :=
    (card_filter_add_card_filter_not (· ≤ M)).symm
  omega

theorem rl {k q M N : ℕ} (hk : 2 ≤ k) (hN : N ≤ q * M) :
    r k N ≤ q * r k M := by
  have hk1 : 1 < k := by omega
  have zq : ∀ m : ℕ, r k (m * M) ≤ m * r k M := by
    intro m
    induction m with
    | zero =>
      simp
      obtain ⟨S, hS, -, zc⟩ := em hk1 0
      have hemp : S = ∅ := by
        ext x
        simp only [notMem_empty, iff_false]
        intro hx
        have := mem_Icc.1 (hS hx)
        omega
      rw [zc, hemp]
      rfl
    | succ m ih =>
      calc
        r k ((m + 1) * M) = r k (m * M + M) := by ring
        _ ≤ r k (m * M) + r k M := ra hk1 (m * M) M
        _ ≤ m * r k M + r k M := Nat.add_le_add_right ih _
        _ = (m + 1) * r k M := by ring
  exact (rm hk1 hN).trans (zq q)

end A

open Finset Erdos142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1.H2 := by
  classical
  intro k hk S hf
  let F := fun n : ℕ => ∑ x ∈ S.filter (· < n), (x : ℝ)⁻¹
  have shell (M q : ℕ) (hM : 0 < M) (hq : 0 < q) :
      F (q*M + q*M) ≤ F (q*M) + (r k M : ℝ) / M := by
    let N := q*M
    have hN : 0 < N := Nat.mul_pos hq hM
    let B := (S.filter (· < N+N)).filter (fun x => ¬ x < N)
    let U := (Icc 1 N).filter (fun x => (N-1)+x ∈ S)
    have hu : U.card ≤ r k N := by
      apply A.cr (filter_subset _ _)
      rw [A.af (by omega : 1 < k)] at hf ⊢
      rintro ⟨a,d,hd,h⟩
      exact hf ⟨(N-1)+a,d,hd, fun i hi => by simpa [Nat.add_assoc] using (mem_filter.1 (h i hi)).2⟩
    have hb : B.card ≤ U.card := by
      apply card_le_card_of_injOn (fun x => x-(N-1))
      · intro x hx
        obtain ⟨hx,hgt⟩ := mem_filter.1 hx
        obtain ⟨hs,hle⟩ := mem_filter.1 hx
        change x-(N-1) ∈ U
        exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega,by omega⟩, by rwa [show (N-1)+(x-(N-1))=x by omega]⟩
      · intro x hx y hy he
        have := (mem_filter.1 hx).2
        have := (mem_filter.1 hy).2
        dsimp at he
        omega
    have bc : (B.card : ℝ) ≤ (q : ℝ) * r k M := by
      exact_mod_cast hb.trans (hu.trans (A.rl (by omega) (le_refl (q*M))))
    have split : F (N+N) = F N + ∑ x ∈ B, (x : ℝ)⁻¹ := by
      have e : (S.filter (· < N+N)).filter (· < N) = S.filter (· < N) := by
        ext x
        simp only [mem_filter]
        constructor <;> rintro ⟨h, hlt⟩
        · exact ⟨h.1, hlt⟩
        · exact ⟨⟨h, by omega⟩, hlt⟩
      exact (sum_filter_add_sum_filter_not (S.filter (· < N+N)) (· < N)
        (fun x : ℕ => (x : ℝ)⁻¹)).symm.trans (by rw [e])
    change F (N+N) ≤ _
    rw [split]
    apply add_le_add_right
    calc
      _ ≤ ∑ _x ∈ B, (N : ℝ)⁻¹ := sum_le_sum fun x hx => by
        apply inv_anti₀ (by exact_mod_cast hN)
        exact_mod_cast (show N ≤ x by have := (mem_filter.1 hx).2; omega)
      _ = (B.card : ℝ) * (N : ℝ)⁻¹ := by simp
      _ ≤ ((q : ℝ) * r k M) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right bc (by positivity)
      _ = _ := by dsimp [N]; push_cast; field_simp
  have block (M t : ℕ) (hM : 0 < M) :
      F (2^t*M) ≤ F M + (t : ℝ) * ((r k M : ℝ)/M) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := shell M (2^t) hM (by positivity)
      rw [pow_succ, show 2^t*2*M = 2^t*M+2^t*M by ring]
      push_cast
      linarith
  let D := fun j : ℕ => (2 : ℝ)^j * ((r k (2^(2^j)) : ℝ)/(2 : ℝ)^(2^j : ℕ))
  have bound (n : ℕ) : F (2^(2^n)) ≤ 1 + ∑ j ∈ range n, D j := by
    induction n with
    | zero =>
      have e : S.filter (· < 2) ⊆ range 2 := by intro x hx; exact mem_range.2 (mem_filter.1 hx).2
      have h := sum_le_sum_of_subset_of_nonneg e (f := fun x : ℕ => (x : ℝ)⁻¹) (by intros; positivity)
      norm_num [F, sum_range_succ] at h ⊢
      exact h
    | succ n ih =>
      rw [pow_succ, Nat.mul_two, pow_add, sum_range_succ]
      have h := block (2^(2^n)) (2^n) (by positivity)
      push_cast at h
      dsimp [D]
      linarith
  let n := S.sup id + 1
  have he : S.filter (· < 2^(2^n)) = S := by
    apply filter_eq_self.2
    intro x hx
    have h : x ≤ S.sup id := le_sup (f := id) hx
    have h1 : n < 2^n := Nat.lt_two_pow_self
    have h2 : 2^n < 2^(2^n) := Nat.lt_two_pow_self
    change x < 2^(2^n)
    have : x < n := by dsimp [n]; omega
    omega
  refine ⟨n, ?_⟩
  simpa only [F, he, D] using bound n
