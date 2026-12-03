import OMAStatements.S_oeis_a258672

namespace A258672P
open Finset

def Tc {n : ℕ} (c : Fin n → ℕ) (k : Fin n) : ℕ := ∑ i ∈ Iic k, c i

def dif {n : ℕ} (y : Fin n → ℕ) (i : Fin n) : ℕ :=
  y i - (if h : (i:ℕ) = 0 then 0 else y ⟨i - 1, by omega⟩)

def Bc {n : ℕ} (c : Fin n → ℕ) : Multiset ℕ := ∑ i : Fin n, Multiset.replicate (c i) (n - i)

lemma L1 {n : ℕ} (c : Fin n → ℕ) : ∑ k, Tc c k = ∑ i, (n - i) * c i := by
  unfold Tc
  have : ∀ k : Fin n, ∑ i ∈ Iic k, c i = ∑ i, if i ≤ k then c i else 0 := by
    intro k; rw [← Finset.sum_filter]; congr 1; ext; simp
  simp_rw [this]
  rw [Finset.sum_comm]
  congr 1; ext i
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (univ.filter fun k : Fin n => i ≤ k) = Ici i := Finset.ext fun x => by simp
  rw [this, Fin.card_Ici]

lemma L0a {n : ℕ} (c : Fin n → ℕ) (i : Fin n) (hi : (i:ℕ) = 0) : Tc c i = c i := by
  unfold Tc
  have : Iic i = {i} := Finset.ext fun x => by
    simp only [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [this, sum_singleton]

lemma L0b {n : ℕ} (c : Fin n → ℕ) (i j : Fin n) (h : (j:ℕ) = i + 1) :
    Tc c j = Tc c i + c j := by
  unfold Tc
  have : Iic j = insert j (Iic i) := Finset.ext fun x => by
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff]; omega
  rw [this, sum_insert (by simp only [mem_Iic, Fin.le_def]; omega)]; ring

lemma L2 {n : ℕ} (y : Fin n → ℕ) (hy : Monotone y) : Tc (dif y) = y := by
  funext k
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => rw [L0a _ _ (show ((⟨0, hk⟩ : Fin n) : ℕ) = 0 from rfl)]; simp [dif]
  | succ j ih =>
    rw [L0b _ ⟨j, by omega⟩ _ rfl, ih (by omega)]
    have := hy (show (⟨j, by omega⟩ : Fin n) ≤ ⟨j+1, hk⟩ by simp [Fin.le_def])
    simp [dif]; omega

lemma L3 {n : ℕ} (c : Fin n → ℕ) : dif (Tc c) = c := by
  funext k
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => simp [dif, L0a _ (⟨0, hk⟩ : Fin n) rfl]
  | succ j =>
    simp only [dif]
    rw [L0b _ ⟨j, by omega⟩ _ rfl]
    simp

lemma Tc_mono {n : ℕ} (c : Fin n → ℕ) : Monotone (Tc c) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h)

lemma L4 {n : ℕ} (c : Fin n → ℕ) (j : Fin n) : (Bc c).count (n - j) = c j := by
  unfold Bc
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; apply hb; ext; have := b.2; have := j.2; omega
  · simp

lemma L4s {n : ℕ} (c : Fin n → ℕ) : (Bc c).sum = ∑ i, (n - i) * c i := by
  unfold Bc
  rw [Multiset.sum_sum]
  congr 1; ext i; simp [mul_comm]

lemma L4m {n : ℕ} (c : Fin n → ℕ) (x : ℕ) (hx : x ∈ Bc c) : 1 ≤ x ∧ x ≤ n := by
  unfold Bc at hx
  rw [Multiset.mem_sum] at hx
  obtain ⟨i, _, hi⟩ := hx
  have := Multiset.eq_of_mem_replicate hi
  have := i.2
  omega

lemma L5 {n m : ℕ} (p : Nat.Partition m) (hp : ∀ x ∈ p.parts, x ≤ n) :
    p.parts = Bc (fun i : Fin n => p.parts.count (n - i)) := by
  ext a
  unfold Bc
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · rw [Finset.sum_eq_single ⟨n - a, by omega⟩]
    · have e : n - (n - a) = a := by omega
      simp [e]
    · intro b _ hb; rw [if_neg]; intro h; apply hb; ext; simp; have := b.2; omega
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [Multiset.count_eq_zero]
      intro hm
      have := p.parts_pos hm
      have := hp a hm
      omega
    · intro i _; rw [if_neg]; have := i.2; omega


lemma card_tuples (k M : ℕ) :
    Finset.card (piAntidiag (univ : Finset (Fin (k+1))) M) = (M + k).choose k := by
  have h : Finset.card (piAntidiag (univ : Finset (Fin (k+1))) M) = Finset.card ((univ : Finset (Fin (k+1))).finsuppAntidiag M) := by
    apply Finset.card_nbij' (fun f => Finsupp.equivFunOnFinite.symm f) (fun g => ⇑g)
    · intro f hf; simp at hf ⊢; simpa using hf
    · intro g hg; simp at hg ⊢; simpa using hg
    · intro f _; simp
    · intro g _; simp
  rw [h, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]
  rw [show k + 1 + M - 1 = M + k by omega, Nat.choose_symm_add]

abbrev PP (n m : ℕ) := { p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ n }

def cp {n m : ℕ} (p : PP n m) : Fin n → ℕ := fun i => p.1.parts.count (n - i)

lemma cp_sum {n m : ℕ} (p : PP n m) : ∑ i, (n - i) * cp p i = m := by
  rw [← L4s]
  show (Bc fun i : Fin n => p.1.parts.count (n - i)).sum = m
  rw [← L5 p.1 p.2, p.1.parts_sum]

lemma lower_card (n m : ℕ) :
    Finset.card (piAntidiag (univ : Finset (Fin n)) m) ≤ Fintype.card (PP n m) * n.factorial := by
  have hs : Finset.card (univ : Finset (PP n m × Equiv.Perm (Fin n))) = Fintype.card (PP n m) * n.factorial := by
    rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [← hs]
  apply Finset.card_le_card_of_surjOn (fun q : PP n m × Equiv.Perm (Fin n) => Tc (cp q.1) ∘ q.2)
  intro x hx
  rw [mem_coe, mem_piAntidiag] at hx
  have hxs : ∑ i, x i = m := by simpa using hx.1
  set τ := Tuple.sort x
  set y := x ∘ τ
  have hy : Monotone y := Tuple.monotone_sort x
  set c := dif y
  have hc : ∑ i, (n - i) * c i = m := by
    rw [← L1, L2 y hy, ← hxs]; exact Equiv.sum_comp τ x
  obtain ⟨p, hp⟩ : ∃ p : Nat.Partition m, p.parts = Bc c :=
    ⟨⟨Bc c, fun {a} ha => (L4m c a ha).1, by rw [L4s, hc]⟩, rfl⟩
  have hpb : ∀ a ∈ p.parts, a ≤ n := fun a ha => (L4m c a (hp ▸ ha)).2
  refine ⟨(⟨p, hpb⟩, τ⁻¹), mem_coe.mpr (mem_univ _), ?_⟩
  have hcp : cp (⟨p, hpb⟩ : PP n m) = c := by
    funext j; show p.parts.count (n - j) = c j; rw [hp]; exact L4 c j
  simp only [hcp]
  rw [L2 y hy]
  funext j; simp [y]

lemma upper_card (n m : ℕ) :
    Fintype.card (PP n m) * n.factorial ≤
      Finset.card (piAntidiag (univ : Finset (Fin n)) (m + ∑ i : Fin n, (i : ℕ))) := by
  have hs : Finset.card (univ : Finset (PP n m × Equiv.Perm (Fin n))) = Fintype.card (PP n m) * n.factorial := by
    rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [← hs]
  apply Finset.card_le_card_of_injOn
    (fun q : PP n m × Equiv.Perm (Fin n) => fun j => Tc (cp q.1) (q.2 j) + (q.2 j : ℕ))
  · intro q _
    rw [mem_coe, mem_piAntidiag]
    refine ⟨?_, fun i _ => mem_univ i⟩
    rw [sum_add_distrib, Equiv.sum_comp q.2 (Tc (cp q.1)),
      Equiv.sum_comp q.2 (fun i : Fin n => (i : ℕ)), L1, cp_sum]
  · have key : ∀ (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
        σ⁻¹ = Tuple.sort (fun j => Tc c (σ j) + (σ j : ℕ)) := by
      intro c σ
      have hinv : ∀ i, σ (σ⁻¹ i) = i := fun i => σ.apply_symm_apply i
      rw [Tuple.eq_sort_iff]
      have hsm : StrictMono (fun i => Tc c i + (i : ℕ)) := by
        intro i j h
        have := Tc_mono c h.le
        have : (i : ℕ) < j := h
        show Tc c i + (i:ℕ) < Tc c j + j
        omega
      constructor
      · intro i j h
        show Tc c (σ (σ⁻¹ i)) + (σ (σ⁻¹ i) : ℕ) ≤ Tc c (σ (σ⁻¹ j)) + (σ (σ⁻¹ j) : ℕ)
        rw [hinv, hinv]
        exact hsm.monotone h
      · intro i j h he
        simp only [hinv] at he
        exact absurd he (hsm h).ne
    rintro ⟨p, σ⟩ _ ⟨q, τ⟩ _ he
    simp only at he
    have h1 : σ = τ := by
      have := key (cp p) σ
      rw [he, ← key (cp q) τ] at this
      exact inv_inj.mp this
    subst h1
    have h2 : Tc (cp p) = Tc (cp q) := by
      funext i
      have := congrFun he (σ⁻¹ i)
      simp only [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
      omega
    have h3 : cp p = cp q := by rw [← L3 (cp p), h2, L3]
    have h4 : p = q := by
      apply Subtype.ext; apply Nat.Partition.ext
      rw [L5 p.1 p.2, L5 q.1 q.2]
      exact congrArg Bc h3
    rw [h4]


lemma lowerR (k m : ℕ) :
    ((m : ℝ) ^ k / k.factorial) ≤ (Fintype.card (PP (k+1) m) : ℝ) * (k+1).factorial := by
  have h1 := lower_card (k+1) m
  rw [card_tuples] at h1
  have h2 : (((m + k + 1 - k : ℕ) : ℝ) ^ k) / k.factorial ≤ ((m + k).choose k : ℝ) :=
    Nat.pow_le_choose k (m + k)
  rw [show m + k + 1 - k = m + 1 by omega] at h2
  have h3 : ((m + k).choose k : ℝ) ≤ (Fintype.card (PP (k+1) m) : ℝ) * (k+1).factorial := by
    exact_mod_cast h1
  have h4 : (m : ℝ) ^ k / k.factorial ≤ ((m + 1 : ℕ) : ℝ) ^ k / k.factorial := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity); push_cast; linarith
  linarith

lemma upperR (k m : ℕ) :
    (Fintype.card (PP (k+1) m) : ℝ) * (k+1).factorial ≤
      ((m : ℝ) + ((k:ℝ)+1)^2) ^ k / k.factorial := by
  have h1 := upper_card (k+1) m
  rw [card_tuples] at h1
  set S := ∑ i : Fin (k+1), (i : ℕ)
  have hS : S ≤ (k+1) * k := by
    have : ∀ i ∈ (univ : Finset (Fin (k+1))), (i : ℕ) ≤ k := fun i _ => by have := i.2; omega
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa using this
  have h2 : ((m + S + k).choose k : ℝ) ≤ ((m + S + k : ℕ) : ℝ) ^ k / k.factorial :=
    Nat.choose_le_pow_div k _
  have h3 : (Fintype.card (PP (k+1) m) : ℝ) * (k+1).factorial ≤ ((m + S + k).choose k : ℝ) := by
    exact_mod_cast h1
  have h4 : ((m + S + k : ℕ) : ℝ) ^ k / k.factorial ≤ ((m : ℝ) + ((k:ℝ)+1)^2) ^ k / k.factorial := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : ((S : ℕ) : ℝ) ≤ ((k+1)*k : ℕ) := by exact_mod_cast hS
    push_cast at this ⊢; nlinarith
  linarith

lemma ratio_bounds (n m : ℕ) (hn : 1 ≤ n) (hm : 0 < m) :
    1 ≤ (OMA.S_oeis_a258672.partitionsAtMost n m : ℝ) /
          (((m : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))) ∧
    (OMA.S_oeis_a258672.partitionsAtMost n m : ℝ) /
          (((m : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ)))
      ≤ Real.exp ((n : ℝ) ^ 3 / m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hP : OMA.S_oeis_a258672.partitionsAtMost (k+1) m = Fintype.card (PP (k+1) m) := rfl
  rw [hP]
  set P : ℝ := (Fintype.card (PP (k+1) m) : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hf1 : (0 : ℝ) < (k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf2 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have hL := lowerR k m
  have hU := upperR k m
  have eq : P / ((m : ℝ) ^ k / ((k+1).factorial * k.factorial)) =
      (P * (k+1).factorial) * k.factorial / (m : ℝ) ^ k := by
    field_simp
  rw [eq]
  constructor
  · rw [le_div_iff₀ hmk]
    rw [div_le_iff₀ hf2] at hL
    linarith
  · rw [div_le_iff₀ hmk]
    rw [le_div_iff₀ hf2] at hU
    have hU' : P * (k+1).factorial * k.factorial ≤ ((m : ℝ) + ((k:ℝ)+1)^2) ^ k := by linarith
    refine hU'.trans ?_
    have hb : (m : ℝ) + ((k:ℝ)+1)^2 = m * (1 + ((k:ℝ)+1)^2 / m) := by field_simp
    rw [hb, mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hmk.le
    have he : 1 + ((k:ℝ)+1)^2 / m ≤ Real.exp (((k:ℝ)+1)^2 / m) := by
      have := Real.add_one_le_exp (((k:ℝ)+1)^2 / m); linarith
    calc (1 + ((k:ℝ)+1)^2 / m) ^ k ≤ (Real.exp (((k:ℝ)+1)^2 / m)) ^ k :=
          pow_le_pow_left₀ (by positivity) he k
      _ = Real.exp (k * (((k:ℝ)+1)^2 / m)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (((k + 1 : ℕ) : ℝ) ^ 3 / m) := by
          apply Real.exp_le_exp.mpr
          push_cast
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hmR]
          have : (0:ℝ) ≤ k := by positivity
          nlinarith

theorem part1 (f : ℕ → ℕ) (hf : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) :
    Filter.Tendsto
        (fun n => (OMA.S_oeis_a258672.partitionsAtMost n (f n) : ℝ) /
          (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
        Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, N, hN⟩ := hf
  have hg : Filter.Tendsto (fun n : ℕ => Real.exp ((1 / c) / n)) Filter.atTop (nhds 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (1 / c))
    rw [Real.exp_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have h1 : 1 ≤ n := le_of_max_le_right hn
    have hfn := hN n (le_of_max_le_left hn)
    have hnR : (0:ℝ) < n := by exact_mod_cast h1
    have hfR : (0:ℝ) < f n := lt_of_lt_of_le (by positivity) hfn
    have hpos : 0 < f n := by exact_mod_cast hfR
    exact (ratio_bounds n (f n) h1 hpos).1
  · filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have h1 : 1 ≤ n := le_of_max_le_right hn
    have hfn := hN n (le_of_max_le_left hn)
    have hnR : (0:ℝ) < n := by exact_mod_cast h1
    have hfR : (0:ℝ) < f n := lt_of_lt_of_le (by positivity) hfn
    have hpos : 0 < f n := by exact_mod_cast hfR
    refine (ratio_bounds n (f n) h1 hpos).2.trans ?_
    apply Real.exp_le_exp.mpr
    rw [div_div, div_le_div_iff₀ hfR (by positivity)]
    nlinarith

lemma cube_le (n : ℕ) (h : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    have : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (k*k) hk, Nat.mul_le_mul_right k hk]
    omega

theorem part2 :
    Filter.Tendsto
      (fun n => (OMA.S_oeis_a258672.a258672 n : ℝ) /
        (((n : ℝ) ^ n * (2 : ℝ) ^ (n * (n - 1))) / ((Nat.factorial n : ℝ) ^ 2)))
      Filter.atTop (nhds 1) := by
  have h := part1 (fun n => n * 2 ^ n) ⟨1, one_pos, 10, fun n hn => by
    have := cube_le n hn
    have : ((n ^ 3 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    have : (0:ℝ) ≤ n := by positivity
    nlinarith⟩
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  show _ / _ = (OMA.S_oeis_a258672.partitionsAtMost (k+1) ((k+1) * 2 ^ (k+1)) : ℝ) / _
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_pow, ← pow_mul, pow_succ ((k:ℝ)+1) k]
  have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

end A258672P

theorem OMA.solution : type_of% @OMA.S_oeis_a258672.main := by
  exact ⟨A258672P.part1, A258672P.part2⟩
