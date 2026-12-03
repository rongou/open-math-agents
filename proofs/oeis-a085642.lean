import OMAStatements.S_oeis_a085642

-- Problem: OEIS A085642: zero-sum columns of the character table of S_n and parts congruent to 2 mod 4
-- Upstream: formal-conjectures statements/oeis-a085642.lean:0 (declaration OMA.S_oeis_a085642.main)
-- Credit: @catyeo18
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a085642

open Equiv Equiv.Perm Finset OMA.S_oeis_a085642
open scoped Matrix

/-! ### Part 1: Cycle types, conjugacy classes, square roots in `S_n`, and Glaisher bijection -/

def y1 (k : ℕ) : Perm (Fin k) :=
  match k with
  | 0 => 1
  | m + 1 =>
    { toFun := fun i => ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i => ⟨(i.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i => by
        ext
        simp only [Nat.mod_add_mod]
        have hi : i.val < m + 1 := i.isLt
        have : i.val + 1 + m = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext
        simp only [Nat.mod_add_mod]
        have hi : i.val < m + 1 := i.isLt
        have : i.val + m + 1 = i.val + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }

lemma y2 (m : ℕ) (i : Fin (m + 1)) :
    (y1 (m + 1) i).val = (i.val + 1) % (m + 1) := rfl

lemma y3 (m t : ℕ) (i : Fin (m + 1)) :
    ((y1 (m + 1) ^ t) i).val = (i.val + t) % (m + 1) := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, y2, ih, Nat.mod_add_mod]
    congr 1

lemma y4 (k t : ℕ) (hk : 0 < k) (i : Fin k) :
    ((y1 k ^ t) i).val = (i.val + t) % k := by
  cases k with
  | zero => omega
  | succ m => exact y3 m t i

lemma y5 : y1 1 = 1 := by
  ext i
  fin_cases i
  rfl

lemma y6 (k : ℕ) (hk : 2 ≤ k) : (y1 k).IsCycle := by
  cases k with
  | zero => omega
  | succ m =>
    refine ⟨⟨0, Nat.succ_pos m⟩, ?_, ?_⟩
    · intro h
      have hv := congr_arg Fin.val h
      simp only [y2, Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · intro x _
      refine ⟨x.val, ?_⟩
      rw [zpow_natCast]
      ext
      rw [y3]
      simp [Nat.mod_eq_of_lt x.isLt]

lemma y7 (k : ℕ) (hk : 2 ≤ k) : (y1 k).support = Finset.univ := by
  cases k with
  | zero => omega
  | succ m =>
    ext i
    simp only [mem_support, mem_univ, iff_true]
    intro h
    have hv := congr_arg Fin.val h
    simp only [y2] at hv
    have hi : i.val < m + 1 := i.isLt
    by_cases hlast : i.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = m + 1 := by omega
      rw [this, Nat.mod_self] at hv; omega

lemma y8 (k : ℕ) :
    (y1 k).cycleType = if 2 ≤ k then {k} else 0 := by
  by_cases hk : 2 ≤ k
  · rw [if_pos hk, (y6 k hk).cycleType, y7 k hk, card_univ,
      Fintype.card_fin]
  · rw [if_neg hk]
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact cycleType_one
    · rw [y5]; exact cycleType_one

lemma y9 (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    (y1 k ^ 2).IsCycle := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨t, ht⟩ := hodd
    refine ⟨⟨0, Nat.succ_pos m⟩, ?_, ?_⟩
    · intro h
      have hv := congr_arg Fin.val h
      rw [y3] at hv
      simp only [Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · intro x _
      have hinv : (t + 1) * 2 ≡ 1 [MOD m + 1] := by
        change (t + 1) * 2 % (m + 1) = 1 % (m + 1)
        have h1 : (t + 1) * 2 = 1 + (m + 1) := by omega
        rw [h1, Nat.add_mod_right]
      let d := (x.val * (t + 1)) % (m + 1)
      refine ⟨d, ?_⟩
      rw [zpow_natCast, ← pow_mul]
      ext
      rw [y3]
      simp only [Nat.zero_add]
      have h2d : 2 * d ≡ x.val [MOD m + 1] := by
        change (2 * ((x.val * (t + 1)) % (m + 1))) % (m + 1) = x.val % (m + 1)
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hmul : 2 * (x.val * (t + 1)) = x.val * ((t + 1) * 2) := by ring
        rw [hmul, Nat.mul_mod, hinv, ← Nat.mul_mod, mul_one]
      change (2 * d) % (m + 1) = x.val
      rw [h2d, Nat.mod_eq_of_lt x.isLt]

lemma y10 (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    (y1 k ^ 2).support = Finset.univ := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨t, ht⟩ := hodd
    ext i
    simp only [mem_support, mem_univ, iff_true]
    intro h
    have hv := congr_arg Fin.val h
    rw [y3] at hv
    have hi : i.val < m + 1 := i.isLt
    by_cases h1 : i.val + 2 < m + 1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have : i.val + 2 = (i.val + 2 - (m + 1)) + (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
      omega

lemma y11 (k : ℕ) (hodd : Odd k) :
    (y1 k ^ 2).cycleType = if 2 ≤ k then {k} else 0 := by
  by_cases hk : 2 ≤ k
  · rw [if_pos hk, (y9 k hk hodd).cycleType,
      y10 k hk hodd, card_univ, Fintype.card_fin]
  · rw [if_neg hk]
    have : k = 1 := by obtain ⟨t, ht⟩ := hodd; omega
    subst this
    rw [y5, one_pow]
    exact cycleType_one

lemma y12 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm
  have heq : e.permCongr σ = σ.extendDomain f := by
    ext b
    simp [f, Equiv.Perm.extendDomain_apply_subtype]
  rw [heq, cycleType_extendDomain]

lemma y13 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  have hmul : Perm.sumCongr σ τ = Perm.sumCongr σ (1 : Perm β) * Perm.sumCongr (1 : Perm α) τ := by
    ext x; cases x <;> simp
  have hdisj : Disjoint (Perm.sumCongr σ (1 : Perm β)) (Perm.sumCongr (1 : Perm α) τ) := by
    intro x
    cases x with
    | inl a => right; simp
    | inr b => left; simp
  rw [hmul, hdisj.cycleType_mul]
  let fL : α ≃ {x : α ⊕ β // x.isLeft = true} :=
    { toFun := fun a => ⟨.inl a, rfl⟩
      invFun := fun ⟨x, hx⟩ => match x, hx with | .inl a, _ => a
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x <;> simp at hx ⊢ }
  let fR : β ≃ {x : α ⊕ β // x.isRight = true} :=
    { toFun := fun b => ⟨.inr b, rfl⟩
      invFun := fun ⟨x, hx⟩ => match x, hx with | .inr b, _ => b
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by cases x <;> simp at hx ⊢ }
  have h1 : Perm.sumCongr σ (1 : Perm β) = σ.extendDomain fL := by
    ext x
    cases x with
    | inl a =>
      have := Equiv.Perm.extendDomain_apply_image σ fL a
      simpa [fL] using this.symm
    | inr b =>
      have hx : ¬ ((Sum.inr b : α ⊕ β).isLeft = true) := by simp
      have := Equiv.Perm.extendDomain_apply_not_subtype σ fL (b := Sum.inr b) hx
      simpa using this.symm
  have h2 : Perm.sumCongr (1 : Perm α) τ = τ.extendDomain fR := by
    ext x
    cases x with
    | inl a =>
      have hx : ¬ ((Sum.inl a : α ⊕ β).isRight = true) := by simp
      have := Equiv.Perm.extendDomain_apply_not_subtype τ fR (b := Sum.inl a) hx
      simpa using this.symm
    | inr b =>
      have := Equiv.Perm.extendDomain_apply_image τ fR b
      simpa [fR] using this.symm
  rw [h1, h2, cycleType_extendDomain, cycleType_extendDomain]

lemma y14 (m : ℕ) :
    (y1 (2 * m) ^ 2).cycleType = if 2 ≤ m then {m, m} else 0 := by
  cases m with
  | zero => simp [y1]
  | succ m' =>
    let m := m' + 1
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := fun x => match x with
          | .inl i => ⟨2 * i.val, by omega⟩
          | .inr i => ⟨2 * i.val + 1, by omega⟩
        invFun := fun j =>
          if h : j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩
          else .inr ⟨j.val / 2, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp
          | inr i =>
            have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
            simp only [hmod, ↓reduceDIte, Sum.inr.injEq]
            ext; simp; omega
        right_inv := fun j => by
          by_cases h : j.val % 2 = 0
          · simp only [h, ↓reduceDIte]; ext; simp; omega
          · simp only [h, ↓reduceDIte]; ext; simp; omega }
    have hconj : y1 (2 * m) ^ 2 = e.permCongr (Perm.sumCongr (y1 m) (y1 m)) := by
      ext j
      by_cases h : j.val % 2 = 0
      · have hjlt : j.val < 2 * m := j.isLt
        have hstep : (e.permCongr (Perm.sumCongr (y1 m) (y1 m)) j).val =
            2 * ((j.val / 2 + 1) % m) := by
          simp [e, h, y2, m]
        rw [hstep, y4 (2 * m) 2 (by omega) j]
        by_cases hlast : j.val / 2 + 1 < m
        · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : j.val / 2 + 1 = m := by omega
          have h2 : j.val + 2 = 2 * m := by omega
          rw [h1, Nat.mod_self, h2, Nat.mod_self]
      · have hjlt : j.val < 2 * m := j.isLt
        have hstep : (e.permCongr (Perm.sumCongr (y1 m) (y1 m)) j).val =
            2 * ((j.val / 2 + 1) % m) + 1 := by
          simp [e, h, y2, m]
        rw [hstep, y4 (2 * m) 2 (by omega) j]
        by_cases hlast : j.val / 2 + 1 < m
        · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : j.val / 2 + 1 = m := by omega
          have h2 : j.val + 2 = 1 + 2 * m := by omega
          rw [h1, Nat.mod_self, h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hconj, y12, y13, y8]
    by_cases hm2 : 2 ≤ m
    · rw [if_pos hm2]
      change ({m} : Multiset ℕ) + {m} = if 2 ≤ m then {m, m} else 0
      rw [if_pos hm2]; rfl
    · rw [if_neg hm2]
      change (0 : Multiset ℕ) + 0 = if 2 ≤ m then {m, m} else 0
      rw [if_neg hm2]; simp

def y15 : (L : List ℕ) → Perm (Fin L.sum)
  | [] => 1
  | k :: ks => finSumFinEquiv.permCongr (Perm.sumCongr (y1 k) (y15 ks))

lemma y16 : ∀ L : List ℕ,
    (y15 L).cycleType = (L.filter (fun k => decide (2 ≤ k)) : Multiset ℕ)
  | [] => by exact cycleType_one
  | k :: ks => by
    change (finSumFinEquiv.permCongr (Perm.sumCongr (y1 k) (y15 ks))).cycleType = _
    rw [y12, y13, y8, y16 ks,
      List.filter_cons]
    by_cases hk : 2 ≤ k
    · simp [hk]
    · simp [hk]

lemma y17 : ∀ L : List ℕ,
    (y15 L ^ 2).cycleType =
      (L.flatMap (fun k =>
        if Even k then (if 2 ≤ k / 2 then [k / 2, k / 2] else [])
        else (if 2 ≤ k then [k] else [])) : Multiset ℕ)
  | [] => by simp only [y15, one_pow]; exact cycleType_one
  | k :: ks => by
    have hpow : y15 (k :: ks) ^ 2 =
        finSumFinEquiv.permCongr (Perm.sumCongr (y1 k ^ 2) (y15 ks ^ 2)) := by
      rw [sq]
      change finSumFinEquiv.permCongr (Perm.sumCongr (y1 k) (y15 ks)) *
          finSumFinEquiv.permCongr (Perm.sumCongr (y1 k) (y15 ks)) = _
      rw [← Equiv.permCongr_mul]
      congr 1
      ext x; cases x <;> simp [sq]
    have hcyc : (y15 (k :: ks) ^ 2).cycleType =
        (finSumFinEquiv.permCongr (Perm.sumCongr (y1 k ^ 2) (y15 ks ^ 2))).cycleType :=
      congr_arg Equiv.Perm.cycleType hpow
    rw [hcyc, y12, y13, y17 ks]
    simp only [List.flatMap_cons, ← Multiset.coe_add]
    congr 1
    by_cases he : Even k
    · rw [if_pos he]
      obtain ⟨m, rfl⟩ := he
      have h2m : m + m = 2 * m := by omega
      rw [h2m, y14, Nat.mul_div_right m (by omega)]
      by_cases hm2 : 2 ≤ m
      · rw [if_pos hm2, if_pos hm2]; rfl
      · rw [if_neg hm2, if_neg hm2]; rfl
    · rw [if_neg he]
      have hodd : Odd k := Nat.not_even_iff_odd.mp he
      rw [y11 k hodd]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2, if_pos hk2]; rfl
      · rw [if_neg hk2, if_neg hk2]; rfl

def y18 {n : ℕ} (σ : Perm (Fin n)) : Nat.Partition n :=
  ⟨σ.partition.parts, σ.partition.parts_pos, by rw [σ.partition.parts_sum, Fintype.card_fin]⟩

lemma y19 {n : ℕ} (σ : Perm (Fin n)) :
    (y18 σ).parts = σ.partition.parts := rfl

lemma y20 {n : ℕ} {σ τ : Perm (Fin n)} :
    IsConj σ τ ↔ y18 σ = y18 τ := by
  rw [Equiv.Perm.partition_eq_of_isConj]
  constructor
  · intro h; ext k; exact congr_arg (fun p => p.parts.count k) h
  · intro h; ext k; exact congr_arg (fun p => p.parts.count k) h

lemma y21 (n : ℕ) (p : Nat.Partition n) :
    ∃ σ : Perm (Fin n), y18 σ = p := by
  let L := p.parts.toList
  have hLsum : L.sum = n := by
    rw [← Multiset.sum_coe, Multiset.coe_toList]
    exact p.parts_sum
  let σ : Perm (Fin n) := (finCongr hLsum).permCongr (y15 L)
  refine ⟨σ, ?_⟩
  ext k
  have hcyc : σ.cycleType = (L.filter (fun m => decide (2 ≤ m)) : Multiset ℕ) := by
    rw [y12, y16]
  have hLcoe : (L : Multiset ℕ) = p.parts := Multiset.coe_toList p.parts
  rw [y19, Equiv.Perm.parts_partition, Fintype.card_fin]
  have hpos : ∀ m ∈ p.parts, 1 ≤ m := fun m hm => p.parts_pos hm
  by_cases hk1 : k = 1
  · subst hk1
    have hnot1 : 1 ∉ σ.cycleType := fun h => by
      have := two_le_of_mem_cycleType h; omega
    have hcnt0 : Multiset.count 1 σ.cycleType = 0 := Multiset.count_eq_zero.mpr hnot1
    have hsplit : p.parts = (p.parts.filter (fun m => 2 ≤ m)) +
        Multiset.replicate (p.parts.count 1) 1 := by
      ext m
      by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : m ∈ p.parts → 2 ≤ m := fun h => by have := hpos m h; omega
        rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hm1), add_zero]
        by_cases hmem : m ∈ p.parts
        · rw [Multiset.count_filter_of_pos (hm2 hmem)]
        · rw [Multiset.count_eq_zero.mpr hmem, Multiset.count_eq_zero.mpr (fun h =>
            hmem (Multiset.mem_of_mem_filter h))]
    have hfilt : σ.cycleType = p.parts.filter (fun m => 2 ≤ m) := by
      rw [hcyc, ← hLcoe]
      simp [Multiset.filter_coe]
    have hsum_eq : σ.cycleType.sum + p.parts.count 1 = n := by
      have := congr_arg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, ← hfilt] at this
      exact this.symm
    have hsupp : σ.cycleType.sum = #σ.support := sum_cycleType σ
    rw [Multiset.count_add, hcnt0, zero_add, Multiset.count_replicate_self]
    omega
  · by_cases hk0 : k = 0
    · subst hk0
      have hnot0 : 0 ∉ σ.cycleType := fun h => by
        have := two_le_of_mem_cycleType h; omega
      have hnotp : 0 ∉ p.parts := fun h => by have := p.parts_pos h; omega
      simp [Multiset.count_eq_zero.mpr hnot0, Multiset.count_eq_zero.mpr hnotp,
        Multiset.count_replicate]
    · have hk2 : 2 ≤ k := by omega
      rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hk1), add_zero]
      rw [hcyc, ← hLcoe, Multiset.coe_count, Multiset.coe_count, List.count_filter]
      simp [hk2]

noncomputable def y22 (n : ℕ) :
    ConjClasses (Perm (Fin n)) ≃ Nat.Partition n :=
  Equiv.ofBijective
    (Quotient.lift (fun σ : Perm (Fin n) => y18 σ)
      (fun _ _ h => y20.mp h))
    ⟨fun c1 c2 h => by
      refine Quotient.inductionOn₂ c1 c2 (fun σ τ h => ?_) h
      change y18 σ = y18 τ at h
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (y20.mpr h),
     fun p => by
      obtain ⟨σ, hσ⟩ := y21 n p
      exact ⟨ConjClasses.mk σ, hσ⟩⟩

lemma y23 {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) (hm : 2 ≤ m) :
    (y18 σ).parts.count m = σ.cycleType.count m := by
  rw [y19, Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_replicate,
    if_neg (by omega), add_zero]

lemma y24 {α β : Type*} (L : List α) (f : α → List β) :
    ((L.flatMap f : List β) : Multiset β) = (L : Multiset α).bind (fun a => (f a : Multiset β)) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    change (f a : Multiset β) + (as : Multiset α).bind _ = (a ::ₘ (as : Multiset α)).bind _
    rw [Multiset.cons_bind]

lemma y25 {n : ℕ} (g : Perm (Fin n)) :
    (∃ x : Perm (Fin n), x * x = g) ↔
      ∀ m : ℕ, Even m → Even ((y18 g).parts.count m) := by
  constructor
  · rintro ⟨x, rfl⟩ m hm
    by_cases hm0 : m = 0
    · subst hm0
      have : 0 ∉ (y18 (x * x)).parts := fun h => by
        have := (y18 (x * x)).parts_pos h; omega
      rw [Multiset.count_eq_zero.mpr this]
      exact Even.zero
    · have hm2 : 2 ≤ m := by obtain ⟨t, ht⟩ := hm; omega
      rw [y23 _ m hm2]
      let L := (y18 x).parts.toList
      have hLsum : L.sum = n := by
        rw [← Multiset.sum_coe, Multiset.coe_toList]; exact (y18 x).parts_sum
      let x0 : Perm (Fin n) := (finCongr hLsum).permCongr (y15 L)
      have hx0_part : y18 x0 = y18 x := by
        ext k
        have hcyc : x0.cycleType = (L.filter (fun r => decide (2 ≤ r)) : Multiset ℕ) := by
          rw [y12, y16]
        have hLcoe : (L : Multiset ℕ) = (y18 x).parts := Multiset.coe_toList _
        rw [y19, Equiv.Perm.parts_partition, Fintype.card_fin]
        by_cases hk1 : k = 1
        · subst hk1
          have hnot1 : 1 ∉ x0.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
          have hfilt : x0.cycleType = (y18 x).parts.filter (fun r => 2 ≤ r) := by
            rw [hcyc, ← hLcoe]; simp [Multiset.filter_coe]
          have hfilt_x : x.cycleType = (y18 x).parts.filter (fun r => 2 ≤ r) := by
            rw [y19, Equiv.Perm.parts_partition]
            ext r
            by_cases hr2 : 2 ≤ r
            · rw [Multiset.count_filter_of_pos hr2, Multiset.count_add, Multiset.count_replicate,
                if_neg (by omega), add_zero]
            · rw [Multiset.count_filter_of_neg hr2]
              exact Multiset.count_eq_zero.mpr (fun h => by have := two_le_of_mem_cycleType h; omega)
          have hsupp : #x0.support = #x.support := by
            rw [← sum_cycleType, ← sum_cycleType, hfilt, hfilt_x]
          rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot1, zero_add,
            Multiset.count_replicate_self, hsupp, y19, Equiv.Perm.parts_partition,
            Fintype.card_fin, Multiset.count_add,
            Multiset.count_eq_zero.mpr (fun h => by have := two_le_of_mem_cycleType h; omega),
            zero_add, Multiset.count_replicate_self]
        · by_cases hk0 : k = 0
          · subst hk0
            have hnot0 : 0 ∉ x0.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
            have hnotp : 0 ∉ (y18 x).parts := fun h => by
              have := (y18 x).parts_pos h; omega
            simp [Multiset.count_eq_zero.mpr hnot0, Multiset.count_eq_zero.mpr hnotp,
              Multiset.count_replicate]
          · have hk2 : 2 ≤ k := by omega
            rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hk1), add_zero]
            rw [hcyc, ← hLcoe, Multiset.coe_count, Multiset.coe_count, List.count_filter]
            simp [hk2]
      have hconj : IsConj x0 x := y20.mpr hx0_part
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have hsq_conj : IsConj (x0 ^ 2) (x * x) := by
        rw [isConj_iff]
        refine ⟨c, ?_⟩
        calc c * x0 ^ 2 * c⁻¹ = (c * x0 * c⁻¹) * (c * x0 * c⁻¹) := by rw [sq]; group
          _ = x * x := by rw [hc]
      have hcyc_eq : (x * x).cycleType = (y15 L ^ 2).cycleType := by
        rw [← Equiv.Perm.isConj_iff_cycleType_eq.mp hsq_conj]
        have : x0 ^ 2 = (finCongr hLsum).permCongr (y15 L ^ 2) := by
          simp [x0, sq]
        rw [this, y12]
      rw [hcyc_eq, y17]
      clear hx0_part hconj hc hsq_conj hcyc_eq x0 hLsum
      induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add]
        apply Even.add _ ih
        by_cases hae : Even a
        · rw [if_pos hae]
          by_cases ha2 : 2 ≤ a / 2
          · rw [if_pos ha2]
            change Even (Multiset.count m ([a / 2, a / 2] : List ℕ))
            by_cases hma : m = a / 2
            · subst hma; simp
            · simp [hma]
          · rw [if_neg ha2]; simp
        · rw [if_neg hae]
          by_cases ha2 : 2 ≤ a
          · rw [if_pos ha2]
            have hne : m ≠ a := by rintro rfl; exact hae hm
            change Even (Multiset.count m ([a] : List ℕ))
            simp [hne]
          · rw [if_neg ha2]; simp
  · intro heven
    let oddParts : Multiset ℕ := (y18 g).parts.filter (fun m => Odd m)
    let evenParts : Multiset ℕ := (y18 g).parts.filter (fun m => Even m)
    let pairedParts : Multiset ℕ :=
      (evenParts.toFinset.val).bind (fun m => Multiset.replicate ((y18 g).parts.count m / 2) (2 * m))
    let M : Multiset ℕ := oddParts + pairedParts
    have hMsum : M.sum = n := by
      have hsplit : (y18 g).parts = oddParts + evenParts := by
        ext m
        rw [Multiset.count_add]
        by_cases h : Even m
        · have ho : ¬ Odd m := Nat.not_odd_iff_even.mpr h
          simp [oddParts, evenParts, h, ho]
        · have ho : Odd m := Nat.not_even_iff_odd.mp h
          simp [oddParts, evenParts, h, ho]
      have heven_sum : pairedParts.sum = evenParts.sum := by
        have h1 : pairedParts.sum = ∑ m ∈ evenParts.toFinset, ((y18 g).parts.count m / 2) * (2 * m) := by
          simp only [pairedParts, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul]
          rfl
        have h2 : evenParts.sum = ∑ m ∈ evenParts.toFinset, evenParts.count m * m := by
          simpa only [smul_eq_mul] using Finset.sum_multiset_count evenParts
        rw [h1, h2]
        apply Finset.sum_congr rfl
        intro m hm
        have hme : Even m := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hm)).2
        have hcnt : evenParts.count m = (y18 g).parts.count m := by
          simp [evenParts, hme]
        obtain ⟨t, ht⟩ := heven m hme
        rw [hcnt]
        have : (y18 g).parts.count m / 2 = t := by omega
        rw [this, ht]; ring
      rw [← (y18 g).parts_sum, hsplit, Multiset.sum_add]
      rw [Multiset.sum_add, heven_sum]
    let L := M.toList
    have hLsum : L.sum = n := by rw [← Multiset.sum_coe, Multiset.coe_toList]; exact hMsum
    let x0 : Perm (Fin n) := (finCongr hLsum).permCongr (y15 L)
    have hsq_cyc : (x0 ^ 2).cycleType = g.cycleType := by
      have hx0sq : x0 ^ 2 = (finCongr hLsum).permCongr (y15 L ^ 2) := by simp [x0, sq]
      rw [hx0sq, y12, y17]
      have hbind : ((L.flatMap (fun k =>
          if Even k then (if 2 ≤ k / 2 then [k / 2, k / 2] else [])
          else (if 2 ≤ k then [k] else []))) : Multiset ℕ) =
          M.bind (fun k =>
            if Even k then (if 2 ≤ k / 2 then {k / 2, k / 2} else 0)
            else (if 2 ≤ k then {k} else 0)) := by
        rw [y24, show (L : Multiset ℕ) = M from Multiset.coe_toList M]
        apply Multiset.bind_congr
        intro k _
        split_ifs <;> rfl
      rw [hbind]
      ext m
      by_cases hm2 : 2 ≤ m
      · rw [← y23 g m hm2]
        dsimp only [M]
        rw [Multiset.add_bind, Multiset.count_add]
        by_cases hme : Even m
        · have hodd_zero : Multiset.count m (oddParts.bind (fun k =>
              if Even k then (if 2 ≤ k / 2 then {k / 2, k / 2} else 0)
              else (if 2 ≤ k then {k} else 0))) = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_bind]
            rintro ⟨k, hk, hmk⟩
            have hko : Odd k := (Multiset.mem_filter.mp hk).2
            rw [if_neg (Nat.not_even_iff_odd.mpr hko)] at hmk
            split_ifs at hmk with hk2
            · simp only [Multiset.mem_singleton] at hmk
              subst hmk; exact (Nat.not_odd_iff_even.mpr hme) hko
            · simp at hmk
          rw [hodd_zero, zero_add]
          rw [Multiset.count_bind]
          have hpair_eq : (pairedParts.map (fun k => Multiset.count m
              (if Even k then (if 2 ≤ k / 2 then {k / 2, k / 2} else 0)
              else (if 2 ≤ k then {k} else 0)))).sum =
              2 * ((y18 g).parts.count m / 2) := by
            simp only [pairedParts, Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
              Multiset.sum_replicate, smul_eq_mul]
            change ∑ r ∈ evenParts.toFinset, ((y18 g).parts.count r / 2) * _ = _
            by_cases hmem : m ∈ evenParts.toFinset
            · rw [Finset.sum_eq_single m]
              · have he2m : Even (2 * m) := ⟨m, by ring⟩
                have hdiv : 2 * m / 2 = m := by omega
                rw [if_pos he2m, hdiv, if_pos hm2]
                have hc : Multiset.count m ({m, m} : Multiset ℕ) = 2 := by simp
                rw [hc]; ring
              · intro r _ hrm
                have he2r : Even (2 * r) := ⟨r, by ring⟩
                have hdiv : 2 * r / 2 = r := by omega
                rw [if_pos he2r, hdiv]
                split_ifs with hr2
                · have hc : Multiset.count m ({r, r} : Multiset ℕ) = 0 := by
                    simp [hrm.symm]
                  rw [hc, mul_zero]
                · simp
              · intro hm'; exact absurd hmem hm'
            · have hcnt0 : (y18 g).parts.count m = 0 := by
                rw [Multiset.count_eq_zero]
                intro hmp
                exact hmem (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hmp, hme⟩))
              rw [hcnt0, Nat.zero_div, mul_zero]
              apply Finset.sum_eq_zero
              intro r hr
              have hrm : r ≠ m := fun h => hmem (h ▸ hr)
              have he2r : Even (2 * r) := ⟨r, by ring⟩
              have hdiv : 2 * r / 2 = r := by omega
              rw [if_pos he2r, hdiv]
              split_ifs with hr2
              · have hc : Multiset.count m ({r, r} : Multiset ℕ) = 0 := by
                  simp [hrm.symm]
                rw [hc, mul_zero]
              · simp
          rw [hpair_eq]
          obtain ⟨t, ht⟩ := heven m hme
          omega
        · have hmo : Odd m := Nat.not_even_iff_odd.mp hme
          have hpair_zero : Multiset.count m (pairedParts.bind (fun k =>
              if Even k then (if 2 ≤ k / 2 then {k / 2, k / 2} else 0)
              else (if 2 ≤ k then {k} else 0))) = 0 := by
            rw [Multiset.count_eq_zero, Multiset.mem_bind]
            rintro ⟨k, hk, hmk⟩
            rw [Multiset.mem_bind] at hk
            rcases hk with ⟨r, hr, hkr⟩
            change r ∈ evenParts.toFinset at hr
            have hre : Even r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
            have hk_eq : k = 2 * r := Multiset.eq_of_mem_replicate hkr
            subst hk_eq
            have he2r : Even (2 * r) := ⟨r, by ring⟩
            have hdiv : 2 * r / 2 = r := by omega
            rw [if_pos he2r, hdiv] at hmk
            split_ifs at hmk with hr2
            · have hmr : m = r := by
                simpa using hmk
              subst hmr
              exact hme hre
            · simp at hmk
          rw [hpair_zero, add_zero]
          have hodd_eq : oddParts.bind (fun k =>
              if Even k then (if 2 ≤ k / 2 then {k / 2, k / 2} else 0)
              else (if 2 ≤ k then {k} else 0)) =
              oddParts.filter (fun k => 2 ≤ k) := by
            have : ∀ k ∈ oddParts,
                (if Even k then (if 2 ≤ k / 2 then ({k / 2, k / 2} : Multiset ℕ) else 0)
                else (if 2 ≤ k then {k} else 0)) = (if 2 ≤ k then {k} else 0) := by
              intro k hk
              have hko : Odd k := (Multiset.mem_filter.mp hk).2
              rw [if_neg (Nat.not_even_iff_odd.mpr hko)]
            rw [Multiset.bind_congr this]
            clear this
            generalize oddParts = t
            induction t using Multiset.induction with
            | empty => simp
            | cons a s ih =>
              rw [Multiset.cons_bind, Multiset.filter_cons, ih]
          rw [hodd_eq, Multiset.count_filter_of_pos hm2]
          simp [oddParts, hmo]
      · have hnotg : m ∉ g.cycleType := fun h => by have := two_le_of_mem_cycleType h; omega
        rw [Multiset.count_eq_zero.mpr hnotg]
        rw [Multiset.count_eq_zero, Multiset.mem_bind]
        rintro ⟨k, _, hmk⟩
        split_ifs at hmk with h1 h2 h3
        · have : m = k / 2 := by simpa using hmk
          omega
        · simp at hmk
        · have : m = k := by simpa using hmk
          omega
        · simp at hmk
    obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hsq_cyc)
    refine ⟨c * x0 * c⁻¹, ?_⟩
    calc (c * x0 * c⁻¹) * (c * x0 * c⁻¹) = c * x0 ^ 2 * c⁻¹ := by rw [sq]; group
      _ = g := hc

/-! ### Glaisher bijection on `Nat.Partition n` -/

def y26 (n : ℕ) (p : {p : Nat.Partition n // ∀ m, Even m → Even (p.parts.count m)}) :
    {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2} :=
  let oddP := p.1.parts.filter (fun m => Odd m)
  let evenP := p.1.parts.filter (fun m => Even m)
  let doubled := (evenP.toFinset.val).bind
    (fun m => Multiset.replicate (p.1.parts.count m / 2) (2 * m))
  ⟨⟨oddP + doubled,
    by
      intro i hi
      rcases Multiset.mem_add.mp hi with h1 | h2
      · exact p.1.parts_pos (Multiset.mem_of_mem_filter h1)
      · rw [Multiset.mem_bind] at h2
        rcases h2 with ⟨m, hm, him⟩
        have hm_mem : m ∈ p.1.parts := Multiset.mem_of_mem_filter (Multiset.mem_toFinset.mp hm)
        have := Multiset.eq_of_mem_replicate him
        have := p.1.parts_pos hm_mem
        omega,
    by
      have hsplit : p.1.parts = oddP + evenP := by
        ext m; rw [Multiset.count_add]
        by_cases h : Even m
        · simp [oddP, evenP, h, Nat.not_odd_iff_even.mpr h]
        · simp [oddP, evenP, h, Nat.not_even_iff_odd.mp h]
      have hsum : doubled.sum = evenP.sum := by
        have h1 : doubled.sum = ∑ m ∈ evenP.toFinset, (p.1.parts.count m / 2) * (2 * m) := by
          simp only [doubled, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul]
          rfl
        have h2 : evenP.sum = ∑ m ∈ evenP.toFinset, evenP.count m * m := by
          simpa only [smul_eq_mul] using Finset.sum_multiset_count evenP
        rw [h1, h2]
        apply Finset.sum_congr rfl
        intro m hm
        have hme : Even m := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hm)).2
        have hcnt : evenP.count m = p.1.parts.count m := by simp [evenP, hme]
        obtain ⟨t, ht⟩ := p.2 m hme
        rw [hcnt]
        have : p.1.parts.count m / 2 = t := by omega
        rw [this, ht]; ring
      rw [Multiset.sum_add, hsum, ← Multiset.sum_add, ← hsplit, p.1.parts_sum]⟩,
    by
      intro m hm
      rcases Multiset.mem_add.mp hm with h1 | h2
      · obtain ⟨t, ht⟩ := (Multiset.mem_filter.mp h1).2
        omega
      · rw [Multiset.mem_bind] at h2
        rcases h2 with ⟨r, hr, hmr⟩
        obtain ⟨t, ht⟩ := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
        have := Multiset.eq_of_mem_replicate hmr
        omega⟩

def y27 (n : ℕ) (q : {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2}) :
    {p : Nat.Partition n // ∀ m, Even m → Even (p.parts.count m)} :=
  let oddQ := q.1.parts.filter (fun m => Odd m)
  let evenQ := q.1.parts.filter (fun m => Even m)
  let halved := evenQ.bind (fun m => Multiset.replicate 2 (m / 2))
  ⟨⟨oddQ + halved,
    by
      intro i hi
      rcases Multiset.mem_add.mp hi with h1 | h2
      · exact q.1.parts_pos (Multiset.mem_of_mem_filter h1)
      · rw [Multiset.mem_bind] at h2
        rcases h2 with ⟨m, hm, him⟩
        have hm_mem : m ∈ q.1.parts := Multiset.mem_of_mem_filter hm
        have hm4 : m % 4 ≠ 2 := q.2 m hm_mem
        have hme : Even m := (Multiset.mem_filter.mp hm).2
        have hmpos : 0 < m := q.1.parts_pos hm_mem
        have := Multiset.eq_of_mem_replicate him
        obtain ⟨t, ht⟩ := hme
        omega,
    by
      have hsplit : q.1.parts = oddQ + evenQ := by
        ext m; rw [Multiset.count_add]
        by_cases h : Even m
        · simp [oddQ, evenQ, h, Nat.not_odd_iff_even.mpr h]
        · simp [oddQ, evenQ, h, Nat.not_even_iff_odd.mp h]
      have hsum : halved.sum = evenQ.sum := by
        simp only [halved, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul]
        have : evenQ.map (fun m => 2 * (m / 2)) = evenQ := by
          nth_rw 2 [← Multiset.map_id' evenQ]
          apply Multiset.map_congr rfl
          intro m hm
          obtain ⟨t, ht⟩ := (Multiset.mem_filter.mp hm).2
          omega
        rw [this]
      rw [Multiset.sum_add, hsum, ← Multiset.sum_add, ← hsplit, q.1.parts_sum]⟩,
    by
      intro m hme
      rw [Multiset.count_add]
      have hodd0 : oddQ.count m = 0 := by
        rw [Multiset.count_eq_zero]
        intro h
        exact (Nat.not_odd_iff_even.mpr hme) (Multiset.mem_filter.mp h).2
      rw [hodd0, zero_add, Multiset.count_bind]
      have : (evenQ.map (fun r => (Multiset.replicate 2 (r / 2)).count m)).sum =
          2 * (evenQ.filter (fun r => r / 2 = m)).card := by
        clear hodd0
        induction evenQ using Multiset.induction with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
          by_cases h : a / 2 = m
          · rw [if_pos h, Multiset.card_add, Multiset.card_singleton, h, Multiset.count_replicate_self]
            ring
          · rw [if_neg h, Multiset.count_replicate, if_neg h, zero_add, zero_add]
      rw [this]
      exact ⟨_, by ring⟩⟩

lemma y28 (n : ℕ) (p : {p : Nat.Partition n // ∀ m, Even m → Even (p.parts.count m)}) :
    y27 n (y26 n p) = p := by
  apply Subtype.ext
  apply Nat.Partition.ext
  ext m
  simp only [y27, y26, Multiset.count_add]
  by_cases hme : Even m
  · have hmo : ¬ Odd m := Nat.not_odd_iff_even.mpr hme
    have h1 : ∀ s : Multiset ℕ, Multiset.count m (Multiset.filter (fun k => Odd k) s) = 0 := by
      intro s; rw [Multiset.count_eq_zero]; intro h; exact hmo (Multiset.mem_filter.mp h).2
    rw [h1, zero_add, Multiset.count_bind]
    have heven_filt : Multiset.filter (fun k => Even k)
        (Multiset.filter (fun k => Odd k) p.1.parts +
          (Multiset.filter (fun k => Even k) p.1.parts).toFinset.val.bind
            (fun r => Multiset.replicate (p.1.parts.count r / 2) (2 * r))) =
        (Multiset.filter (fun k => Even k) p.1.parts).toFinset.val.bind
          (fun r => Multiset.replicate (p.1.parts.count r / 2) (2 * r)) := by
      rw [Multiset.filter_add]
      have hz : Multiset.filter (fun k => Even k) (Multiset.filter (fun k => Odd k) p.1.parts) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro k hk; exact Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp hk).2
      rw [hz, zero_add]
      apply Multiset.filter_eq_self.mpr
      intro k hk
      rw [Multiset.mem_bind] at hk
      rcases hk with ⟨r, _, hkr⟩
      rw [Multiset.eq_of_mem_replicate hkr]
      exact ⟨r, by ring⟩
    rw [heven_filt, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
    change ∑ r ∈ (p.1.parts.filter (fun k => Even k)).toFinset, _ = p.1.parts.count m
    by_cases hmem : m ∈ (p.1.parts.filter (fun k => Even k)).toFinset
    · rw [Finset.sum_eq_single m]
      · have hdiv : 2 * m / 2 = m := by omega
        rw [hdiv, Multiset.count_replicate_self]
        obtain ⟨t, ht⟩ := p.2 m hme
        omega
      · intro r _ hrm
        have hdiv : 2 * r / 2 = r := by omega
        rw [hdiv, Multiset.count_replicate, if_neg hrm, mul_zero]
      · intro hm'; exact absurd hmem hm'
    · have hcnt0 : p.1.parts.count m = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmp
        exact hmem (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hmp, hme⟩))
      rw [hcnt0]
      apply Finset.sum_eq_zero
      intro r hr
      have hrm : r ≠ m := fun h => hmem (h ▸ hr)
      have hdiv : 2 * r / 2 = r := by omega
      rw [hdiv, Multiset.count_replicate, if_neg hrm, mul_zero]
  · have hmo : Odd m := Nat.not_even_iff_odd.mp hme
    have h2 : Multiset.count m ((Multiset.filter (fun k => Even k)
        (Multiset.filter (fun k => Odd k) p.1.parts +
          (Multiset.filter (fun k => Even k) p.1.parts).toFinset.val.bind
            (fun r => Multiset.replicate (p.1.parts.count r / 2) (2 * r)))).bind
        (fun r => Multiset.replicate 2 (r / 2))) = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_bind]
      rintro ⟨k, hk, hmk⟩
      have hk_in := Multiset.mem_of_mem_filter hk
      rcases Multiset.mem_add.mp hk_in with hodd | hbind
      · exact (Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp hodd).2) (Multiset.mem_filter.mp hk).2
      · rw [Multiset.mem_bind] at hbind
        rcases hbind with ⟨r, hr, hkr⟩
        have hre : Even r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
        have hm_eq : m = r := by
          have h1 := Multiset.eq_of_mem_replicate hmk
          have h2 := Multiset.eq_of_mem_replicate hkr
          omega
        subst hm_eq; exact hme hre
    rw [h2, add_zero, Multiset.count_filter_of_pos hmo, Multiset.count_add]
    have h3 : Multiset.count m ((Multiset.filter (fun k => Even k) p.1.parts).toFinset.val.bind
        (fun r => Multiset.replicate (p.1.parts.count r / 2) (2 * r))) = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_bind]
      rintro ⟨r, _, hmr⟩
      have := Multiset.eq_of_mem_replicate hmr
      exact hme ⟨r, by omega⟩
    rw [h3, add_zero, Multiset.count_filter_of_pos hmo]

lemma y29 (n : ℕ) (q : {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2}) :
    y26 n (y27 n q) = q := by
  apply Subtype.ext
  apply Nat.Partition.ext
  ext m
  simp only [y26, y27, Multiset.count_add]
  by_cases hme : Even m
  · have hmo : ¬ Odd m := Nat.not_odd_iff_even.mpr hme
    have h1 : ∀ s : Multiset ℕ, Multiset.count m (Multiset.filter (fun k => Odd k) s) = 0 := by
      intro s; rw [Multiset.count_eq_zero]; intro h; exact hmo (Multiset.mem_filter.mp h).2
    rw [h1, zero_add]
    by_cases hm4 : m % 4 = 2
    · have hnotq : m ∉ q.1.parts := fun h => q.2 m h hm4
      rw [Multiset.count_eq_zero.mpr hnotq]
      rw [Multiset.count_eq_zero, Multiset.mem_bind]
      rintro ⟨r, hr, hmr⟩
      have hre : Even r := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)).2
      have hm_eq := Multiset.eq_of_mem_replicate hmr
      obtain ⟨t, ht⟩ := hre
      omega
    · have hm4_0 : m % 4 = 0 := by obtain ⟨t, ht⟩ := hme; omega
      let r0 := m / 2
      have hr0_even : Even r0 := ⟨m / 4, by omega⟩
      have h2r0 : 2 * r0 = m := by omega
      rw [Multiset.count_bind]
      set p := (y27 n q).1
      change ∑ r ∈ (p.parts.filter (fun k => Even k)).toFinset, _ = q.1.parts.count m
      have hp_cnt : ∀ r : ℕ, Even r → p.parts.count r = 2 * q.1.parts.count (2 * r) := by
        intro r hre
        change (Multiset.filter (fun k => Odd k) q.1.parts +
          (Multiset.filter (fun k => Even k) q.1.parts).bind (fun k => Multiset.replicate 2 (k / 2))).count r = _
        rw [Multiset.count_add]
        have ho0 : (Multiset.filter (fun k => Odd k) q.1.parts).count r = 0 := by
          rw [Multiset.count_eq_zero]; intro h
          exact (Nat.not_odd_iff_even.mpr hre) (Multiset.mem_filter.mp h).2
        rw [ho0, zero_add, Multiset.count_bind]
        have hsum_eq : ∀ s : Multiset ℕ, (∀ k ∈ s, Even k) →
            (s.map (fun k => (Multiset.replicate 2 (k / 2)).count r)).sum =
              2 * s.count (2 * r) := by
          intro s hs
          induction s using Multiset.induction with
          | empty => simp
          | cons a t ih =>
            have hae : Even a := hs a (Multiset.mem_cons_self a t)
            have iht := ih (fun k hk => hs k (Multiset.mem_cons_of_mem hk))
            rw [Multiset.map_cons, Multiset.sum_cons, iht, Multiset.count_cons]
            by_cases ha : a = 2 * r
            · subst ha
              have hdiv : 2 * r / 2 = r := by omega
              rw [if_pos rfl, hdiv, Multiset.count_replicate_self]; ring
            · have hne : a / 2 ≠ r := by obtain ⟨u, hu⟩ := hae; omega
              rw [if_neg (Ne.symm ha), Multiset.count_replicate, if_neg hne, zero_add, add_zero]
        rw [hsum_eq _ (fun k hk => (Multiset.mem_filter.mp hk).2)]
        rw [Multiset.count_filter_of_pos ⟨r, by ring⟩]
      by_cases hmem : r0 ∈ (p.parts.filter (fun k => Even k)).toFinset
      · rw [Finset.sum_eq_single r0]
        · rw [h2r0, Multiset.count_replicate_self, ← Multiset.count_add]
          have h := hp_cnt r0 hr0_even
          rw [h2r0] at h
          change p.parts.count r0 / 2 = q.1.parts.count m
          omega
        · intro r _ hrr0
          rw [Multiset.count_replicate, if_neg (by omega)]
        · intro h'; exact absurd hmem h'
      · have hcnt0 : p.parts.count r0 = 0 := by
          rw [Multiset.count_eq_zero]
          intro hr0p
          exact hmem (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hr0p, hr0_even⟩))
        have hq0 : q.1.parts.count m = 0 := by
          have := hp_cnt r0 hr0_even
          rw [h2r0, hcnt0] at this
          omega
        rw [hq0]
        apply Finset.sum_eq_zero
        intro r hr
        have hrr0 : r ≠ r0 := fun h => hmem (h ▸ hr)
        rw [Multiset.count_replicate, if_neg (by omega)]
  · have hmo : Odd m := Nat.not_even_iff_odd.mp hme
    have h2 : ∀ (s : Multiset ℕ) (f : ℕ → ℕ),
        Multiset.count m (s.bind (fun r => Multiset.replicate (f r) (2 * r))) = 0 := by
      intro s f
      rw [Multiset.count_eq_zero, Multiset.mem_bind]
      rintro ⟨r, _, hmr⟩
      have := Multiset.eq_of_mem_replicate hmr
      exact hme ⟨r, by omega⟩
    rw [h2, add_zero, Multiset.count_filter_of_pos hmo, Multiset.count_add]
    have h3 : Multiset.count m ((Multiset.filter (fun k => Even k) q.1.parts).bind
        (fun k => Multiset.replicate 2 (k / 2))) = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_bind]
      rintro ⟨k, hk, hmk⟩
      have hk_mem := Multiset.mem_of_mem_filter hk
      have hke : Even k := (Multiset.mem_filter.mp hk).2
      have hk4 : k % 4 ≠ 2 := q.2 k hk_mem
      have hm_eq := Multiset.eq_of_mem_replicate hmk
      obtain ⟨t, ht⟩ := hke
      obtain ⟨u, hu⟩ := hmo
      omega
    rw [h3, add_zero, Multiset.count_filter_of_pos hmo]

def y30 (n : ℕ) :
    {p : Nat.Partition n // ∀ m, Even m → Even (p.parts.count m)} ≃
    {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2} where
  toFun := y26 n
  invFun := y27 n
  left_inv := y28 n
  right_inv := y29 n

lemma y31 (n : ℕ) :
    Nat.card {c : ConjClasses (Perm (Fin n)) // ∀ g ∈ c.carrier, ¬ ∃ x : Perm (Fin n), x * x = g} =
      Nat.card {p : Nat.Partition n // ∃ i ∈ p.parts, i % 4 = 2} := by
  classical
  let e := y22 n
  have hiff : ∀ c : ConjClasses (Perm (Fin n)),
      (∀ g ∈ c.carrier, ¬ ∃ x : Perm (Fin n), x * x = g) ↔
      ¬ (∀ m, Even m → Even ((e c).parts.count m)) := by
    intro c
    refine Quotient.inductionOn c (fun σ => ?_)
    have heσ : e (ConjClasses.mk σ) = y18 σ := rfl
    change (∀ g ∈ (ConjClasses.mk σ).carrier, ¬ ∃ x : Perm (Fin n), x * x = g) ↔
      ¬ (∀ m, Even m → Even ((e (ConjClasses.mk σ)).parts.count m))
    rw [heσ, ← y25 σ]
    constructor
    · intro h hx
      exact h σ ConjClasses.mem_carrier_mk hx
    · intro h g hg ⟨x, hx⟩
      have hconj : IsConj σ g := by
        have hmk : ConjClasses.mk g = ConjClasses.mk σ :=
          (ConjClasses.mem_carrier_iff_mk_eq).mp hg
        exact (ConjClasses.mk_eq_mk_iff_isConj.mp hmk).symm
      obtain ⟨c0, hc0⟩ := isConj_iff.mp hconj
      apply h
      refine ⟨c0⁻¹ * x * c0, ?_⟩
      calc (c0⁻¹ * x * c0) * (c0⁻¹ * x * c0) = c0⁻¹ * (x * x) * c0 := by group
        _ = c0⁻¹ * g * c0 := by rw [hx]
        _ = σ := by rw [← hc0]; group
  have h1 : Nat.card {c : ConjClasses (Perm (Fin n)) //
      ∀ g ∈ c.carrier, ¬ ∃ x : Perm (Fin n), x * x = g} =
      Nat.card {p : Nat.Partition n // ¬ (∀ m, Even m → Even (p.parts.count m))} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e (fun c => hiff c)
  rw [h1]
  have hA : Nat.card {p : Nat.Partition n // ∀ m, Even m → Even (p.parts.count m)} =
      Nat.card {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2} :=
    Nat.card_congr (y30 n)
  let _ : Fintype (Nat.Partition n) := Fintype.ofFinite _
  have hcard_compl : ∀ P : Nat.Partition n → Prop,
      Nat.card {p : Nat.Partition n // P p} + Nat.card {p : Nat.Partition n // ¬ P p} =
      Fintype.card (Nat.Partition n) := by
    intro P
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have hle : Fintype.card {p : Nat.Partition n // P p} ≤ Fintype.card (Nat.Partition n) :=
      Fintype.card_subtype_le P
    omega
  have htot1 := hcard_compl (fun p => ∀ m, Even m → Even (p.parts.count m))
  have htot2 : Nat.card {q : Nat.Partition n // ∀ m ∈ q.parts, m % 4 ≠ 2} +
      Nat.card {p : Nat.Partition n // ∃ i ∈ p.parts, i % 4 = 2} =
      Fintype.card (Nat.Partition n) := by
    have heq : Nat.card {p : Nat.Partition n // ∃ i ∈ p.parts, i % 4 = 2} =
        Nat.card {q : Nat.Partition n // ¬ (∀ m ∈ q.parts, m % 4 ≠ 2)} := by
      apply Nat.card_congr
      refine Equiv.subtypeEquiv (Equiv.refl _) (fun p => ?_)
      simp
    rw [heq]
    exact hcard_compl (fun q => ∀ m ∈ q.parts, m % 4 ≠ 2)
  omega

/-! ### Part 2: Real irreducible representations have Frobenius-Schur indicator 1 -/

noncomputable def y32 {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ (g * g)

noncomputable def y33 {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ G (Fin d → ℂ) where
  toFun g := Matrix.toLin' (M g)
  map_one' := by simp; rfl
  map_mul' g h := by simp [Matrix.toLin'_mul]; rfl

lemma y34 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' A) = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma y35 {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (y33 M).character g = (M g).trace := by
  exact y34 (M g)

noncomputable def y36 {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℝ) : G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := (M g).map Complex.ofReal
  map_one' := by ext i j; simp only [map_one, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  map_mul' g h := by
    rw [map_mul]
    ext i j
    simp [Matrix.mul_apply]

lemma y37 {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℝ)
    (hirr : (y33 (y36 M)).IsIrreducible) :
    y32 (y33 (y36 M)).character = 1 := by
  let Mℂ := y36 M
  let ρ := y33 Mℂ
  have _ : ρ.IsIrreducible := hirr
  have hd_ne : (d : ℂ) ≠ 0 := by
    intro hd0
    have hd : d = 0 := Nat.cast_eq_zero.mp hd0
    subst hd
    have hbot_top : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v
      have hv : v = 0 := Subsingleton.elim v 0
      exact ⟨fun _ => trivial, fun _ => by rw [hv]; exact Submodule.zero_mem _⟩
    exact bot_ne_top hbot_top
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Real symmetric positive-definite invariant matrix S
  let S : Matrix (Fin d) (Fin d) ℝ := ∑ g : G, (M g)ᵀ * M g
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.transpose_sum, Matrix.transpose_mul]
  have hS_det : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv0, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hdot0 : v ⬝ᵥ (S *ᵥ v) = 0 := by rw [hSv, dotProduct_zero]
    have hdot_eq : v ⬝ᵥ (S *ᵥ v) = ∑ g : G, ∑ i : Fin d, ((M g *ᵥ v) i) ^ 2 := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    rw [hdot_eq] at hdot0
    have hterm0 : ∀ g ∈ (Finset.univ : Finset G), ∑ i : Fin d, ((M g *ᵥ v) i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun g _ =>
        Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp hdot0
    have h1 := hterm0 1 (Finset.mem_univ 1)
    simp only [map_one, Matrix.one_mulVec] at h1
    have hvi : ∀ i ∈ (Finset.univ : Finset (Fin d)), (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h1
    apply hv0
    ext i
    exact sq_eq_zero_iff.mp (hvi i (Finset.mem_univ i))
  have hS_inv_l : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_inv_r : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_prop : ∀ h : G, (M h)ᵀ * S * M h = S := by
    intro h
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    have hrew : ∀ g : G, (M h)ᵀ * ((M g)ᵀ * M g) * M h = (M (g * h))ᵀ * M (g * h) := by
      intro g
      rw [map_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hrew]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  have hS_trans : ∀ h : G, (M h)ᵀ = S * M h⁻¹ * S⁻¹ := by
    intro h
    have h1 := congr_arg (fun X => X * M h⁻¹ * S⁻¹) (hS_inv_prop h)
    simp only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, hS_inv_r] at h1
    simpa only [Matrix.mul_assoc] using h1
  let Sℂ : Matrix (Fin d) (Fin d) ℂ := S.map Complex.ofReal
  let Sℂinv : Matrix (Fin d) (Fin d) ℂ := S⁻¹.map Complex.ofReal
  have hmap_mul : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hmap_one : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofReal = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hSℂ_mul : Sℂ * Sℂinv = 1 := by
    rw [← hmap_mul, hS_inv_r, hmap_one]
  have hSℂ_symm : ∀ i j : Fin d, Sℂ i j = Sℂ j i := by
    intro i j
    have := congr_fun (congr_fun hS_symm i) j
    simpa [Sℂ] using congr_arg Complex.ofReal this.symm
  have hMℂ_trans : ∀ h : G, (Mℂ h)ᵀ = Sℂ * Mℂ h⁻¹ * Sℂinv := by
    intro h
    have := congr_arg (Matrix.map · Complex.ofReal) (hS_trans h)
    rw [hmap_mul, hmap_mul] at this
    exact this
  -- Schur's lemma on averaged matrices
  have hSchur : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      (Nat.card G : ℂ)⁻¹ • ∑ g : G, Mℂ g * A * Mℂ g⁻¹ = (A.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro A
    let P : Matrix (Fin d) (Fin d) ℂ := (Nat.card G : ℂ)⁻¹ • ∑ g : G, Mℂ g * A * Mℂ g⁻¹
    have hcomm : ∀ h : G, Mℂ h * P = P * Mℂ h := by
      intro h
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      have hterm : ∀ g : G, Mℂ h * (Mℂ g * A * Mℂ g⁻¹) =
          (Mℂ (h * g) * A * Mℂ (h * g)⁻¹) * Mℂ h := by
        intro g
        simp only [Matrix.mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
        rw [← Matrix.mul_assoc (Mℂ h) (Mℂ g), ← map_mul]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
    let f : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := Matrix.toLin' P
        isIntertwining' := fun h => by
          ext v
          simp only [LinearMap.comp_apply, ρ, y33, MonoidHom.coe_mk, OneHom.coe_mk,
            ← Matrix.toLin'_mul, hcomm h] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f
    have hP_eq : P = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j
      have hvec : (algebraMap ℂ (Representation.IntertwiningMap ρ ρ) c) (Pi.single j 1) i =
          f (Pi.single j 1) i := by rw [hc]
      simpa [f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hvec.symm
    have htrP : P.trace = A.trace := by
      simp only [P, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      have htr_term : ∀ g : G, (Mℂ g * A * Mℂ g⁻¹).trace = A.trace := by
        intro g
        rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
      simp_rw [htr_term]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        ← mul_assoc, inv_mul_cancel₀ hG_ne, one_mul]
    have htr_rhs : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = c * (d : ℂ) := by
      simp [Matrix.trace, mul_comm]
    have hc_eq : c = A.trace / (d : ℂ) := by
      rw [hP_eq, htr_rhs] at htrP
      exact eq_div_of_mul_eq hd_ne htrP
    change P = _
    rw [hP_eq, hc_eq]
  -- Evaluate at E = Matrix.single j i 1 * Sℂ, multiply on right by Sℂinv, take (i,j) entry, sum over i,j
  have hentry : ∀ i j : Fin d,
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, Mℂ g i j * Mℂ g j i =
        (Sℂ j i * Sℂinv i j) / (d : ℂ) := by
    intro i j
    let E : Matrix (Fin d) (Fin d) ℂ := Matrix.single j i 1
    have h1 := congr_arg (fun X => (X * Sℂinv) i j) (hSchur (E * Sℂ))
    have hlhs : (((Nat.card G : ℂ)⁻¹ • ∑ g : G, Mℂ g * (E * Sℂ) * Mℂ g⁻¹) * Sℂinv) i j =
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, Mℂ g i j * Mℂ g j i := by
      rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      have hassoc : Mℂ g * (E * Sℂ) * Mℂ g⁻¹ * Sℂinv = Mℂ g * E * (Mℂ g)ᵀ := by
        rw [hMℂ_trans g]; simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ ha
        rw [Finset.sum_eq_zero]
        · simp
        · intro b _; simp [ha.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : ((((E * Sℂ).trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) * Sℂinv) i j =
        (Sℂ j i * Sℂinv i j) / (d : ℂ) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      have htr : (E * Sℂ).trace = Sℂ j i := by
        simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp [hSℂ_symm i j]
          · intro b _ hb; simp [hb.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro a _ ha
          rw [Finset.sum_eq_zero]
          intro b _; simp [ha.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [htr, div_mul_eq_mul_div]
    rw [hlhs, hrhs] at h1
    exact h1
  have hsum : ∑ i : Fin d, ∑ j : Fin d, (Nat.card G : ℂ)⁻¹ * ∑ g : G, Mℂ g i j * Mℂ g j i =
      ∑ i : Fin d, ∑ j : Fin d, (Sℂ j i * Sℂinv i j) / (d : ℂ) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    exact hentry i j
  have hlhs_sum : ∑ i : Fin d, ∑ j : Fin d, (Nat.card G : ℂ)⁻¹ * ∑ g : G, Mℂ g i j * Mℂ g j i =
      y32 ρ.character := by
    simp_rw [← Finset.mul_sum]
    rw [y32]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [y35, map_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have hrhs_sum : ∑ i : Fin d, ∑ j : Fin d, (Sℂ j i * Sℂinv i j) / (d : ℂ) = 1 := by
    simp_rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have hnum : ∑ j : Fin d, ∑ i : Fin d, Sℂ j i * Sℂinv i j = (d : ℂ) := by
      have : ∀ j : Fin d, ∑ i : Fin d, Sℂ j i * Sℂinv i j = (Sℂ * Sℂinv) j j := fun j => rfl
      simp_rw [this, hSℂ_mul, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hnum, div_self hd_ne]
  rw [hlhs_sum, hrhs_sum] at hsum
  exact hsum

/-! ### Part 3: Young symmetrizers and real irreducible representations of `S_n` -/

def y38 {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.sort (· ≥ ·)

lemma y39 {n : ℕ} (p : Nat.Partition n) : (y38 p).sum = n := by
  rw [← Multiset.sum_coe, y38, Multiset.sort_eq, p.parts_sum]

lemma y40 {n : ℕ} (p : Nat.Partition n) :
    (y38 p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.parts (· ≥ ·)

lemma y41 {n : ℕ} (p : Nat.Partition n) {a : ℕ} (ha : a ∈ y38 p) : 0 < a := by
  have : a ∈ p.parts := by
    rw [← Multiset.sort_eq p.parts (· ≥ ·)]
    exact Multiset.mem_coe.mpr ha
  exact p.parts_pos this

lemma y42 {n : ℕ} (p : Nat.Partition n) {r1 r2 : ℕ} (h12 : r1 ≤ r2) :
    (y38 p).getD r2 0 ≤ (y38 p).getD r1 0 := by
  by_cases h2 : r2 < (y38 p).length
  · have h1 : r1 < (y38 p).length := lt_of_le_of_lt h12 h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some]
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (y40 p) r1 r2 h1 h2 hlt
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h2), Option.getD_none]
    exact Nat.zero_le _

lemma y43 {n : ℕ} {p q : Nat.Partition n}
    (h : ∀ r : ℕ, (y38 p).getD r 0 = (y38 q).getD r 0) : p = q := by
  have hlen : (y38 p).length = (y38 q).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq : 0 < (y38 q)[(y38 p).length] :=
        y41 q (List.getElem_mem hlt)
      have heq := h (y38 p).length
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl,
        List.getElem?_eq_getElem hlt, Option.getD_none, Option.getD_some] at heq
      omega
    · have hp : 0 < (y38 p)[(y38 q).length] :=
        y41 p (List.getElem_mem hgt)
      have heq := h (y38 q).length
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl,
        List.getElem?_eq_getElem hgt, Option.getD_none, Option.getD_some] at heq
      omega
  have hlist : y38 p = y38 q := by
    apply List.ext_getElem hlen
    intro r hr1 hr2
    have heq := h r
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1,
      List.getElem?_eq_getElem hr2, Option.getD_some] at heq
    exact heq
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·)]
  exact congr_arg ((↑) : List ℕ → Multiset ℕ) hlist

def y44 : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | r, len :: rest => (List.range len).map (fun c => (r, c)) ++ y44 (r + 1) rest

lemma y45 : ∀ r L, (y44 r L).length = L.sum
  | _, [] => rfl
  | r, len :: rest => by
    simp [y44, y45 (r + 1) rest]

lemma y46 : ∀ r L (x : ℕ × ℕ),
    x ∈ y44 r L ↔ r ≤ x.1 ∧ x.2 < L.getD (x.1 - r) 0
  | r, [], x => by simp [y44]
  | r, len :: rest, x => by
    simp only [y44, List.mem_append, List.mem_map, List.mem_range,
      y46 (r + 1) rest]
    constructor
    · rintro (⟨c, hc, hxc⟩ | ⟨hr, hrest⟩)
      · rw [← hxc]; simp [hc]
      · refine ⟨by omega, ?_⟩
        have hsub : x.1 - r = (x.1 - (r + 1)) + 1 := by omega
        rw [hsub]; exact hrest
    · rintro ⟨hr, hlt⟩
      by_cases heq : x.1 = r
      · left
        rw [heq, Nat.sub_self] at hlt
        exact ⟨x.2, hlt, by ext <;> simp [heq]⟩
      · right
        have hgt : r + 1 ≤ x.1 := by omega
        refine ⟨hgt, ?_⟩
        have hsub : x.1 - r = (x.1 - (r + 1)) + 1 := by omega
        rw [hsub] at hlt
        exact hlt

lemma y47 : ∀ r L, (y44 r L).Nodup
  | _, [] => List.nodup_nil
  | r, len :: rest => by
    rw [y44, List.nodup_append]
    refine ⟨(List.nodup_range).map (fun a b h => by injection h),
      y47 (r + 1) rest, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨c, _, rfl⟩
    rw [y46] at hy
    omega

def y48 {n : ℕ} (p : Nat.Partition n) : List (ℕ × ℕ) :=
  y44 0 (y38 p)

lemma y49 {n : ℕ} (p : Nat.Partition n) : (y48 p).length = n := by
  rw [y48, y45, y39]

lemma y50 {n : ℕ} (p : Nat.Partition n) (x : ℕ × ℕ) :
    x ∈ y48 p ↔ x.2 < (y38 p).getD x.1 0 := by
  rw [y48, y46]
  simp

lemma y51 {n : ℕ} (p : Nat.Partition n) : (y48 p).Nodup :=
  y47 0 (y38 p)

def y52 {n : ℕ} (p : Nat.Partition n) (i : Fin n) : ℕ × ℕ :=
  (y48 p)[i.val]'(by rw [y49]; exact i.isLt)

def y53 {n : ℕ} (p : Nat.Partition n) (i : Fin n) : ℕ := (y52 p i).1
def y54 {n : ℕ} (p : Nat.Partition n) (i : Fin n) : ℕ := (y52 p i).2

lemma y55 {n : ℕ} (p : Nat.Partition n) : Function.Injective (y52 p) := by
  intro i j h
  have := (List.Nodup.getElem_inj_iff (y51 p)).mp h
  exact Fin.ext this

lemma y56 {n : ℕ} (p : Nat.Partition n) (i : Fin n) :
    y54 p i < (y38 p).getD (y53 p i) 0 := by
  change (y52 p i).2 < (y38 p).getD (y52 p i).1 0
  rw [← y50]
  exact List.getElem_mem _

lemma y57 {n : ℕ} (p : Nat.Partition n) (r c : ℕ)
    (hc : c < (y38 p).getD r 0) :
    ∃ i : Fin n, y53 p i = r ∧ y54 p i = c := by
  have hmem : (r, c) ∈ y48 p := (y50 p (r, c)).mpr hc
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hkn : k < n := by rwa [y49] at hk
  refine ⟨⟨k, hkn⟩, ?_, ?_⟩
  · exact congr_arg Prod.fst hget
  · exact congr_arg Prod.snd hget

lemma y58 {n : ℕ} (p : Nat.Partition n) (r : ℕ) :
    (Finset.univ.filter (fun i : Fin n => y53 p i = r)).card = (y38 p).getD r 0 := by
  have hbij : Finset.card (Finset.univ.filter (fun i : Fin n => y53 p i = r)) =
      Finset.card (Finset.range ((y38 p).getD r 0)) := by
    refine Finset.card_bij (fun i _ => y54 p i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range, ← hi]
      exact y56 p i
    · intro i hi j hj hcol
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact y55 p (Prod.ext (hi.trans hj.symm) hcol)
    · intro c hc
      simp only [Finset.mem_range] at hc
      obtain ⟨i, hr, hci⟩ := y57 p r c hc
      exact ⟨i, by simp [hr], hci⟩
  rw [hbij, Finset.card_range]

lemma y59 {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)).card =
      ∑ r ∈ Finset.range (k + 1), (y38 p).getD r 0 := by
  have hpart : Finset.card (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)) =
      ∑ r ∈ Finset.range (k + 1),
        Finset.card ((Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)).filter
          (fun i => y53 p i = r)) := by
    refine Finset.card_eq_sum_card_fiberwise (f := y53 p) ?_
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hpart]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  have hfilt : (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)).filter (fun i => y53 p i = r) =
      Finset.univ.filter (fun i : Fin n => y53 p i = r) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [hfilt, y58]

lemma y60 {n : ℕ} (q : Nat.Partition n) (k c : ℕ) :
    (Finset.univ.filter (fun x : Fin n => y54 q x = c ∧ y53 q x ≤ k)).card =
      min (k + 1) (Finset.univ.filter (fun x : Fin n => y54 q x = c)).card := by
  set H := (Finset.univ.filter (fun x : Fin n => y54 q x = c)).card
  have hcol_iff : ∀ r : ℕ, c < (y38 q).getD r 0 ↔ r < H := by
    have hbij : Finset.card (Finset.univ.filter (fun x : Fin n => y54 q x = c)) =
        Finset.card ((Finset.range (y38 q).length).filter (fun r => c < (y38 q).getD r 0)) := by
      refine Finset.card_bij (fun x _ => y53 q x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt := y56 q x
        rw [hx] at hlt
        have hrlen : y53 q x < (y38 q).length := by
          by_contra hge
          have h0 : (y38 q).getD (y53 q x) 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)]
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlen, hlt⟩
      · intro x hx y hy hrow
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact y55 q (Prod.ext hrow (hx.trans hy.symm))
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨x, hxr, hxc⟩ := y57 q r c hr.2
        exact ⟨x, by simp [hxc], hxr⟩
    have hdown : ∀ r1 r2, r1 ≤ r2 → c < (y38 q).getD r2 0 → c < (y38 q).getD r1 0 :=
      fun r1 r2 h12 h2 => lt_of_lt_of_le h2 (y42 q h12)
    have hset : (Finset.range (y38 q).length).filter (fun r => c < (y38 q).getD r 0) =
        Finset.range H := by
      have hcard_eq : ((Finset.range (y38 q).length).filter
          (fun r => c < (y38 q).getD r 0)).card = H := hbij.symm
      set S := (Finset.range (y38 q).length).filter (fun r => c < (y38 q).getD r 0)
      have hsub : ∀ r ∈ S, ∀ r' ≤ r, r' ∈ S := by
        intro r hr r' hle
        simp only [S, Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨lt_of_le_of_lt hle hr.1, hdown r' r hle hr.2⟩
      have hS_sub : S ⊆ Finset.range H := by
        intro r hr
        rw [Finset.mem_range]
        have hinc : Finset.range (r + 1) ⊆ S := by
          intro r' hr'
          rw [Finset.mem_range] at hr'
          exact hsub r hr r' (by omega)
        have := Finset.card_le_card hinc
        rw [Finset.card_range, hcard_eq] at this
        omega
      exact Finset.eq_of_subset_of_card_le hS_sub (by rw [Finset.card_range, hcard_eq])
    intro r
    constructor
    · intro hlt
      have hrlen : r < (y38 q).length := by
        by_contra hge
        have h0 : (y38 q).getD r 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)]
        omega
      have : r ∈ Finset.range H := by
        rw [← hset]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlen, hlt⟩
      exact Finset.mem_range.mp this
    · intro hrH
      have : r ∈ (Finset.range (y38 q).length).filter (fun r => c < (y38 q).getD r 0) := by
        rw [hset]; exact Finset.mem_range.mpr hrH
      exact (Finset.mem_filter.mp this).2
  have hbij2 : (Finset.univ.filter (fun x : Fin n => y54 q x = c ∧ y53 q x ≤ k)).card =
      (Finset.range (min (k + 1) H)).card := by
    refine Finset.card_bij (fun x _ => y53 q x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range, lt_min_iff]
      refine ⟨by omega, (hcol_iff (y53 q x)).mp ?_⟩
      rw [← hx.1]; exact y56 q x
    · intro x hx y hy hrow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact y55 q (Prod.ext hrow (hx.1.trans hy.1.symm))
    · intro r hr
      rw [Finset.mem_range, lt_min_iff] at hr
      obtain ⟨x, hxr, hxc⟩ := y57 q r c ((hcol_iff r).mpr hr.2)
      exact ⟨x, by simp [hxr, hxc]; omega, hxr⟩
  rw [hbij2, Finset.card_range]

lemma y61 {n : ℕ} (q : Nat.Partition n) (x : Fin n) : y54 q x < n := by
  have hlt := y56 q x
  have hle : (y38 q).getD (y53 q x) 0 ≤ (y38 q).sum := by
    by_cases hr : y53 q x < (y38 q).length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.le_sum_of_mem (List.getElem_mem hr)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr), Option.getD_none]
      exact Nat.zero_le _
  rw [y39] at hle
  omega

lemma y62 {n : ℕ} (p q : Nat.Partition n) (h : Perm (Fin n))
    (hnocoll : ∀ i j : Fin n, i ≠ j → y53 p i = y53 p j → y54 q (h i) ≠ y54 q (h j))
    (k c : ℕ) :
    (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).card ≤
      min (k + 1) (Finset.univ.filter (fun x : Fin n => y54 q x = c)).card := by
  rw [le_min_iff]
  constructor
  · calc (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).card
        = ((Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).image
            (y53 p)).card := by
          symm
          apply Finset.card_image_of_injOn
          intro i hi j hj hrow
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          by_contra hne
          exact hnocoll i j hne hrow (hi.2.trans hj.2.symm)
      _ ≤ (Finset.range (k + 1)).card := by
          apply Finset.card_le_card
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]; omega
      _ = k + 1 := Finset.card_range _
  · calc (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).card
        = ((Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).image h).card := by
          symm; exact Finset.card_image_of_injective _ h.injective
      _ ≤ (Finset.univ.filter (fun x : Fin n => y54 q x = c)).card := by
          apply Finset.card_le_card
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.2

def y63 {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∃ k : ℕ, (∀ r < k, (y38 p).getD r 0 = (y38 q).getD r 0) ∧
    (y38 q).getD k 0 < (y38 p).getD k 0

lemma y64 {n : ℕ} (p q : Nat.Partition n) (hne : p ≠ q) :
    y63 p q ∨ y63 q p := by
  have hex : ∃ r, (y38 p).getD r 0 ≠ (y38 q).getD r 0 := by
    by_contra hall
    push Not at hall
    exact hne (y43 hall)
  classical
  let k := Nat.find hex
  have hk_ne : (y38 p).getD k 0 ≠ (y38 q).getD k 0 := Nat.find_spec hex
  have hk_min : ∀ r < k, (y38 p).getD r 0 = (y38 q).getD r 0 := by
    intro r hr; by_contra hne'; exact Nat.find_min hex hr hne'
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · right; exact ⟨k, fun r hr => (hk_min r hr).symm, hlt⟩
  · left; exact ⟨k, hk_min, hgt⟩

lemma y65 {n : ℕ} {p q : Nat.Partition n} (hgt : y63 p q)
    (h : Perm (Fin n)) :
    ∃ i j : Fin n, i ≠ j ∧ y53 p i = y53 p j ∧ y54 q (h i) = y54 q (h j) := by
  by_contra hnocoll
  push Not at hnocoll
  obtain ⟨k, heq, hlt⟩ := hgt
  have hsum_le : ∑ r ∈ Finset.range (k + 1), (y38 p).getD r 0 ≤
      ∑ r ∈ Finset.range (k + 1), (y38 q).getD r 0 := by
    rw [← y59 p k, ← y59 q k]
    have hL : (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)).card =
        ∑ c ∈ Finset.range n,
          (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 q (h i) = c)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun i : Fin n => y53 p i ≤ k))
        (t := Finset.range n) (f := fun i => y54 q (h i))
        (fun i _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact y61 q (h i))
      rw [h1]
      apply Finset.sum_congr rfl
      intro c _
      congr 1; ext i; simp
    have hR : (Finset.univ.filter (fun x : Fin n => y53 q x ≤ k)).card =
        ∑ c ∈ Finset.range n,
          (Finset.univ.filter (fun x : Fin n => y54 q x = c ∧ y53 q x ≤ k)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun x : Fin n => y53 q x ≤ k))
        (t := Finset.range n) (f := y54 q)
        (fun x _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact y61 q x)
      rw [h1]
      apply Finset.sum_congr rfl
      intro c _
      congr 1; ext x; simp [and_comm]
    rw [hL, hR]
    apply Finset.sum_le_sum
    intro c _
    rw [y60 q k c]
    exact y62 p q h hnocoll k c
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum_le
  have hprefix : ∑ r ∈ Finset.range k, (y38 p).getD r 0 =
      ∑ r ∈ Finset.range k, (y38 q).getD r 0 :=
    Finset.sum_congr rfl (fun r hr => heq r (Finset.mem_range.mp hr))
  omega

def y66 {n : ℕ} (p : Nat.Partition n) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, y53 p (σ i) = y53 p i}
  one_mem' := fun _ => rfl
  mul_mem' := fun h1 h2 i => by rw [Perm.mul_apply, h1, h2]
  inv_mem' := fun {σ} h i => by
    have := h (σ⁻¹ i)
    simpa using this.symm

def y67 {n : ℕ} (p : Nat.Partition n) : Subgroup (Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, y54 p (σ i) = y54 p i}
  one_mem' := fun _ => rfl
  mul_mem' := fun h1 h2 i => by rw [Perm.mul_apply, h1, h2]
  inv_mem' := fun {σ} h i => by
    have := h (σ⁻¹ i)
    simpa using this.symm

lemma y68 {n : ℕ} (p : Nat.Partition n) {σ : Perm (Fin n)}
    (hr : σ ∈ y66 p) (hc : σ ∈ y67 p) : σ = 1 := by
  ext i
  exact congr_arg Fin.val (y55 p (Prod.ext (hr i) (hc i)))

lemma y69 {n : ℕ} (p : Nat.Partition n) {i j : Fin n} (h : y53 p i = y53 p j) :
    Equiv.swap i j ∈ y66 p := by
  intro x
  by_cases hx1 : x = i
  · subst hx1; simp [h]
  · by_cases hx2 : x = j
    · subst hx2; simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]

lemma y70 {n : ℕ} (p : Nat.Partition n) {i j : Fin n} (h : y54 p i = y54 p j) :
    Equiv.swap i j ∈ y67 p := by
  intro x
  by_cases hx1 : x = i
  · subst hx1; simp [h]
  · by_cases hx2 : x = j
    · subst hx2; simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2]

lemma y71 {n : ℕ} (p : Nat.Partition n) (h : Perm (Fin n))
    (hnocoll : ∀ i j : Fin n, i ≠ j → y53 p i = y53 p j → y54 p (h i) ≠ y54 p (h j)) :
    ∃ r ∈ y66 p, ∃ c ∈ y67 p, h = c * r := by
  have hfib_eq : ∀ k c : ℕ, c < n →
      (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 p (h i) = c)).card =
        min (k + 1) (Finset.univ.filter (fun x : Fin n => y54 p x = c)).card := by
    intro k c hc
    have hsum_eq : ∑ c' ∈ Finset.range n,
        (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 p (h i) = c')).card =
        ∑ c' ∈ Finset.range n,
          min (k + 1) (Finset.univ.filter (fun x : Fin n => y54 p x = c')).card := by
      have hL : (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k)).card =
          ∑ c' ∈ Finset.range n,
            (Finset.univ.filter (fun i : Fin n => y53 p i ≤ k ∧ y54 p (h i) = c')).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun i : Fin n => y53 p i ≤ k))
          (t := Finset.range n) (f := fun i => y54 p (h i))
          (fun i _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact y61 p (h i))
        rw [h1]; apply Finset.sum_congr rfl; intro c' _; congr 1; ext i; simp
      have hR : (Finset.univ.filter (fun x : Fin n => y53 p x ≤ k)).card =
          ∑ c' ∈ Finset.range n,
            min (k + 1) (Finset.univ.filter (fun x : Fin n => y54 p x = c')).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun x : Fin n => y53 p x ≤ k))
          (t := Finset.range n) (f := y54 p)
          (fun x _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact y61 p x)
        rw [h1]; apply Finset.sum_congr rfl; intro c' _
        rw [← y60 p k c']; congr 1; ext x; simp [and_comm]
      rw [← hL, ← hR]
    exact (Finset.sum_eq_sum_iff_of_le (fun c' _ => y62 p p h hnocoll k c')).mp
      hsum_eq c (Finset.mem_range.mpr hc)
  have hcell : ∀ i : Fin n, y54 p (h i) < (y38 p).getD (y53 p i) 0 := by
    intro i
    generalize hr_def : y53 p i = r
    set c := y54 p (h i)
    have hcn : c < n := y61 p (h i)
    set H := (Finset.univ.filter (fun x : Fin n => y54 p x = c)).card
    have hle_r := hfib_eq r c hcn
    have hpos_diff : 0 < (Finset.univ.filter (fun j : Fin n => y53 p j = r ∧ y54 p (h j) = c)).card :=
      Finset.card_pos.mpr ⟨i, by simp [hr_def, c]⟩
    have hr_lt_H : r < H := by
      cases r with
      | zero =>
        rw [Nat.zero_add] at hle_r
        have hle1 : (Finset.univ.filter (fun j : Fin n => y53 p j = 0 ∧ y54 p (h j) = c)).card ≤
            (Finset.univ.filter (fun j : Fin n => y53 p j ≤ 0 ∧ y54 p (h j) = c)).card :=
          Finset.card_le_card (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨by omega, hj.2⟩)
        omega
      | succ r' =>
        have hle_r' := hfib_eq r' c hcn
        have hsplit : (Finset.univ.filter (fun j : Fin n => y53 p j ≤ r' + 1 ∧ y54 p (h j) = c)).card =
            (Finset.univ.filter (fun j : Fin n => y53 p j ≤ r' ∧ y54 p (h j) = c)).card +
            (Finset.univ.filter (fun j : Fin n => y53 p j = r' + 1 ∧ y54 p (h j) = c)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
        omega
    -- Since r < H and column c has H cells (0, c), ..., (H-1, c), (r, c) is a cell of p
    have hcard_eq : (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x ≤ r)).card = r + 1 := by
      rw [y60 p r c]; omega
    have hcard_prev : (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x < r)).card ≤ r := by
      calc (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x < r)).card
          = ((Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x < r)).image (y53 p)).card := by
            symm; apply Finset.card_image_of_injOn
            intro x hx y hy hrow
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            exact y55 p (Prod.ext hrow (hx.1.trans hy.1.symm))
        _ ≤ (Finset.range r).card := by
            apply Finset.card_le_card; intro t ht
            rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_range.mpr hx.2
        _ = r := Finset.card_range r
    have hsplit2 : (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x ≤ r)).card =
        (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x < r)).card +
        (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x = r)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    have hex : (Finset.univ.filter (fun x : Fin n => y54 p x = c ∧ y53 p x = r)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx.1, ← hx.2]
    exact y56 p x
  choose rf hrf_row hrf_col using fun i : Fin n => y57 p (y53 p i) (y54 p (h i)) (hcell i)
  have hrf_inj : Function.Injective rf := by
    intro i j hij
    have hrow : y53 p i = y53 p j := (hrf_row i).symm.trans ((congr_arg (y53 p) hij).trans (hrf_row j))
    have hcol : y54 p (h i) = y54 p (h j) := (hrf_col i).symm.trans ((congr_arg (y54 p) hij).trans (hrf_col j))
    by_contra hne
    exact hnocoll i j hne hrow hcol
  let r : Perm (Fin n) := Equiv.ofBijective rf (Finite.injective_iff_bijective.mp hrf_inj)
  have hr_mem : r ∈ y66 p := fun i => hrf_row i
  let c : Perm (Fin n) := h * r⁻¹
  have hc_mem : c ∈ y67 p := by
    intro j
    obtain ⟨i, rfl⟩ := r.surjective j
    have hri : (r⁻¹) (r i) = i := r.symm_apply_apply i
    simp only [c, Perm.mul_apply, hri]
    exact (hrf_col i).symm
  exact ⟨r, hr_mem, c, hc_mem, by simp [c]⟩

/-! ### Part 3b: Young symmetrizers in `ℝ[S_n]` and `ℂ[S_n]` -/

open scoped MonoidAlgebra

noncomputable def y72 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n) : k[Perm (Fin n)] := by
  classical
  exact ∑ r ∈ (Finset.univ : Finset (Perm (Fin n))).filter (· ∈ y66 p), MonoidAlgebra.single r 1

noncomputable def y73 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n) : k[Perm (Fin n)] := by
  classical
  exact ∑ c ∈ (Finset.univ : Finset (Perm (Fin n))).filter (· ∈ y67 p),
    MonoidAlgebra.single c ((Perm.sign c : ℤ) : k)

noncomputable def y74 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n) : k[Perm (Fin n)] :=
  y72 k p * y73 k p

lemma y75 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n)
    {t : Perm (Fin n)} (ht : t ∈ y66 p) :
    y72 k p * MonoidAlgebra.single t 1 = y72 k p := by
  classical
  simp only [y72, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
  refine Finset.sum_bij (fun r _ => r * t) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (y66 p).mul_mem hr ht
  · intro r1 _ r2 _ h; exact mul_right_cancel h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨r * t⁻¹, by simp [(y66 p).mul_mem hr ((y66 p).inv_mem ht)], by group⟩
  · intro _ _; rfl

lemma y76 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n)
    {s : Perm (Fin n)} (hs : s ∈ y67 p) :
    MonoidAlgebra.single s 1 * y73 k p = ((Perm.sign s : ℤ) : k) • y73 k p := by
  classical
  simp only [y73, Finset.mul_sum, Finset.smul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.smul_single, smul_eq_mul]
  refine Finset.sum_bij (fun c _ => s * c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (y67 p).mul_mem hs hc
  · intro c1 _ c2 _ h; exact mul_left_cancel h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨s⁻¹ * c, by simp [(y67 p).mul_mem ((y67 p).inv_mem hs) hc], by group⟩
  · intro c _
    congr 1
    have hsq : ((Perm.sign s : ℤ) : k) * ((Perm.sign s : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign s) with h | h <;> simp [h]
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, hsq, one_mul]

lemma y77 (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (p q : Nat.Partition n) (g : Perm (Fin n))
    (hcoll : ∃ i j : Fin n, i ≠ j ∧ y53 p i = y53 p j ∧ y54 q (g⁻¹ i) = y54 q (g⁻¹ j)) :
    y72 k p * MonoidAlgebra.single g 1 * y73 k q = 0 := by
  obtain ⟨i, j, hij, hrow, hcol⟩ := hcoll
  let t : Perm (Fin n) := Equiv.swap i j
  let s : Perm (Fin n) := Equiv.swap (g⁻¹ i) (g⁻¹ j)
  have ht : t ∈ y66 p := y69 p hrow
  have hs : s ∈ y67 q := y70 q hcol
  have htg : t * g = g * s := by
    ext x
    simp only [Perm.mul_apply, t, s]
    by_cases hx1 : x = g⁻¹ i
    · subst hx1; simp
    · by_cases hx2 : x = g⁻¹ j
      · subst hx2; simp
      · have hgx1 : g x ≠ i := fun h => hx1 (by rw [← h]; exact (g.symm_apply_apply x).symm)
        have hgx2 : g x ≠ j := fun h => hx2 (by rw [← h]; exact (g.symm_apply_apply x).symm)
        rw [Equiv.swap_apply_of_ne_of_ne hgx1 hgx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hs_sign : ((Perm.sign s : ℤ) : k) = -1 := by
    have hne : g⁻¹ i ≠ g⁻¹ j := fun h => hij (g⁻¹.injective h)
    rw [show s = Equiv.swap (g⁻¹ i) (g⁻¹ j) from rfl, Perm.sign_swap hne]
    simp
  have hneg : y72 k p * MonoidAlgebra.single g 1 * y73 k q =
      -(y72 k p * MonoidAlgebra.single g 1 * y73 k q) := by
    have hmul_gs : MonoidAlgebra.single (g * s) (1 : k) =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single s 1 := by
      rw [MonoidAlgebra.single_mul_single, mul_one]
    calc y72 k p * MonoidAlgebra.single g 1 * y73 k q
        = (y72 k p * MonoidAlgebra.single t 1) * MonoidAlgebra.single g 1 * y73 k q := by
          rw [y75 k p ht]
      _ = y72 k p * MonoidAlgebra.single (t * g) 1 * y73 k q := by
          simp [mul_assoc]
      _ = y72 k p * MonoidAlgebra.single (g * s) 1 * y73 k q := by
          rw [htg]
      _ = y72 k p * MonoidAlgebra.single g 1 * (MonoidAlgebra.single s 1 * y73 k q) := by
          rw [hmul_gs]; simp only [mul_assoc]
      _ = y72 k p * MonoidAlgebra.single g 1 * (((Perm.sign s : ℤ) : k) • y73 k q) := by
          rw [y76 k q hs]
      _ = -(y72 k p * MonoidAlgebra.single g 1 * y73 k q) := by
          rw [hs_sign, neg_one_smul, mul_neg]
  have h2 : (2 : k) • (y72 k p * MonoidAlgebra.single g 1 * y73 k q) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma y78 {k G : Type*} [Field k] [Fintype G] (x : k[G]) :
    x = ∑ g : G, (x.coeff g) • MonoidAlgebra.single g 1 := by
  ext g
  simp

lemma y79 (k : Type*) [Field k] [CharZero k] {n : ℕ}
    {p q : Nat.Partition n} (hgt : y63 p q) (x : k[Perm (Fin n)]) :
    y74 k p * x * y74 k q = 0 := by
  have hassoc : y74 k p * x * y74 k q =
      y72 k p * (y73 k p * x * y72 k q) * y73 k q := by
    simp only [y74, mul_assoc]
  rw [hassoc]
  set y := y73 k p * x * y72 k q
  rw [y78 y, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro g _
  rw [mul_smul_comm, smul_mul_assoc,
    y77 k p q g (y65 hgt g⁻¹), smul_zero]

lemma y80 (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (p : Nat.Partition n) (x : k[Perm (Fin n)]) :
    ∃ α : k, y74 k p * x * y74 k p = α • y74 k p := by
  have hassoc : y74 k p * x * y74 k p =
      y72 k p * (y73 k p * x * y72 k p) * y73 k p := by
    simp only [y74, mul_assoc]
  rw [hassoc]
  set y := y73 k p * x * y72 k p
  have hsingle : ∀ g : Perm (Fin n),
      ∃ β : k, y72 k p * MonoidAlgebra.single g 1 * y73 k p = β • y74 k p := by
    intro g
    by_cases hcoll : ∃ i j : Fin n, i ≠ j ∧ y53 p i = y53 p j ∧ y54 p (g⁻¹ i) = y54 p (g⁻¹ j)
    · exact ⟨0, by rw [y77 k p p g hcoll, zero_smul]⟩
    · push Not at hcoll
      obtain ⟨r, hr, c, hc, hfac⟩ := y71 p g⁻¹ hcoll
      have hg : g = r⁻¹ * c⁻¹ := by
        have := congr_arg Inv.inv hfac
        simpa [mul_inv_rev] using this
      have hmul_rc : MonoidAlgebra.single (r⁻¹ * c⁻¹) (1 : k) =
          MonoidAlgebra.single r⁻¹ 1 * MonoidAlgebra.single c⁻¹ 1 := by
        rw [MonoidAlgebra.single_mul_single, mul_one]
      refine ⟨((Perm.sign c⁻¹ : ℤ) : k), ?_⟩
      calc y72 k p * MonoidAlgebra.single g 1 * y73 k p
          = (y72 k p * MonoidAlgebra.single r⁻¹ 1) * (MonoidAlgebra.single c⁻¹ 1 * y73 k p) := by
            rw [hg, hmul_rc]; simp only [mul_assoc]
        _ = y72 k p * (((Perm.sign c⁻¹ : ℤ) : k) • y73 k p) := by
            rw [y75 k p ((y66 p).inv_mem hr),
              y76 k p ((y67 p).inv_mem hc)]
        _ = ((Perm.sign c⁻¹ : ℤ) : k) • y74 k p := by
            rw [mul_smul_comm, y74]
  choose β hβ using hsingle
  refine ⟨∑ g : Perm (Fin n), y.coeff g * β g, ?_⟩
  conv_lhs => rw [y78 y]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_smul_comm, smul_mul_assoc, hβ g, smul_smul]

lemma y81 (k : Type*) [Field k] {n : ℕ} (p : Nat.Partition n) :
    (y74 k p).coeff 1 = 1 := by
  classical
  rw [y74, y72, y73, Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [Finset.sum_eq_single (1 : Perm (Fin n))]
    · simp
    · intro c _ hc1; simp [hc1]
    · intro h1; exact absurd (by simp [(y67 p).one_mem]) h1
  · intro r hr hr1
    rw [Finset.sum_eq_zero]
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
    have hne : r * c ≠ 1 := by
      intro hrc
      have hcr : c = r⁻¹ := eq_inv_of_mul_eq_one_right hrc
      have hr_col : r ∈ y67 p := by
        have := (y67 p).inv_mem hc
        rwa [hcr, inv_inv] at this
      exact hr1 (y68 p hr hr_col)
    simp [hne]
  · intro h1; exact absurd (by simp [(y66 p).one_mem]) h1

lemma y82 {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V) (hsq : f.comp f = 0) :
    LinearMap.trace ℝ V f = 0 := by
  classical
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let e : ((LinearMap.ker f) × W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl _ _ hcompl
  let bK := Module.finBasis ℝ (LinearMap.ker f)
  let bW := Module.finBasis ℝ W
  let b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.ker f)) ⊕ Fin (Module.finrank ℝ W)) ℝ V :=
    (bK.prod bW).map e
  rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  cases i with
  | inl a =>
    have hfa : f (b (Sum.inl a)) = 0 := by
      have : b (Sum.inl a) = (bK a : V) := by simp [b, e]
      rw [this]
      exact (bK a).2
    rw [hfa, map_zero, Finsupp.zero_apply]
  | inr a =>
    have hker : f (b (Sum.inr a)) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      have := LinearMap.congr_fun hsq (b (Sum.inr a))
      simpa using this
    have hsymm : e.symm (f (b (Sum.inr a))) = (⟨f (b (Sum.inr a)), hker⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      simp [e]
    have hrepr : (b.repr (f (b (Sum.inr a)))) (Sum.inr a) = 0 := by
      have h1 : (b.repr (f (b (Sum.inr a)))) (Sum.inr a) =
          (bW.repr (e.symm (f (b (Sum.inr a)))).2) a := by
        simp [b]
      rw [h1, hsymm]
      simp
    exact hrepr

lemma y83 {n : ℕ} (p : Nat.Partition n) :
    ∃ m : ℝ, m ≠ 0 ∧ y74 ℝ p * y74 ℝ p = m • y74 ℝ p := by
  obtain ⟨m, hm⟩ := y80 ℝ p 1
  rw [mul_one] at hm
  refine ⟨m, ?_, hm⟩
  intro hm0
  rw [hm0, zero_smul] at hm
  let R : ℝ[Perm (Fin n)] →ₗ[ℝ] ℝ[Perm (Fin n)] :=
    { toFun := fun x => x * y74 ℝ p
      map_add' := fun x y => add_mul x y _
      map_smul' := fun r x => smul_mul_assoc r x _ }
  have hRsq : R.comp R = 0 := by
    ext x
    simp [R, hm]
  have htr0 : LinearMap.trace ℝ ℝ[Perm (Fin n)] R = 0 :=
    y82 R hRsq
  let b := MonoidAlgebra.basis (Perm (Fin n)) ℝ
  have htr_pos : LinearMap.trace ℝ ℝ[Perm (Fin n)] R = (Fintype.card (Perm (Fin n)) : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b R, Matrix.trace]
    have hdiag : ∀ g : Perm (Fin n), (LinearMap.toMatrix b b R) g g = 1 := by
      intro g
      rw [LinearMap.toMatrix_apply]
      have hbg : b g = MonoidAlgebra.single g 1 := by simp [b, MonoidAlgebra.basis]
      have hrepr : ∀ y : ℝ[Perm (Fin n)], b.repr y g = y.coeff g := fun y => rfl
      rw [hrepr, hbg]
      change (MonoidAlgebra.single g 1 * y74 ℝ p).coeff g = 1
      rw [MonoidAlgebra.coeff_single_mul_apply, inv_mul_cancel, one_mul, y81]
    simp [Matrix.diag_apply, hdiag]
  rw [htr_pos] at htr0
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htr0

noncomputable def y84 {G : Type*} [Group G] : ℝ[G] →+* ℂ[G] :=
  MonoidAlgebra.mapRingHom (M := G) (algebraMap ℝ ℂ)

lemma y85 {G : Type*} [Group G] (x : ℝ[G]) (g : G) :
    (y84 x).coeff g = (x.coeff g : ℂ) := by
  simp [y84]

lemma y86 {G : Type*} [Group G] (g : G) (r : ℝ) :
    y84 (MonoidAlgebra.single g r) = MonoidAlgebra.single g (r : ℂ) := by
  ext h
  simp [y84]

lemma y87 {G : Type*} [Group G] (r : ℝ) (x : ℝ[G]) :
    y84 (r • x) = (r : ℂ) • y84 x := by
  ext g; simp [y84]

lemma y88 {n : ℕ} (p : Nat.Partition n) :
    y84 (y74 ℝ p) = y74 ℂ p := by
  simp only [y74, map_mul, y72, y73, map_sum, y86]
  simp

noncomputable def y89 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) : ℝ[G] :=
  ∑ g : G, MonoidAlgebra.single g (z.coeff g).re

noncomputable def y90 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) : ℝ[G] :=
  ∑ g : G, MonoidAlgebra.single g (z.coeff g).im

lemma y91 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) (g : G) :
    (y89 z).coeff g = (z.coeff g).re := by
  classical
  simp [y89, Finsupp.single_apply]

lemma y92 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) (g : G) :
    (y90 z).coeff g = (z.coeff g).im := by
  classical
  simp [y90, Finsupp.single_apply]

lemma y93 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) :
    z = y84 (y89 z) + Complex.I • y84 (y90 z) := by
  ext g
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, y85, y91, y92]
  change z.coeff g = ((z.coeff g).re : ℂ) + Complex.I * ((z.coeff g).im : ℂ)
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (z.coeff g)).symm

lemma y94 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) (r : ℝ[G]) :
    y89 (z * y84 r) = y89 z * r := by
  classical
  ext g
  rw [y91, MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left]
  simp only [Finsupp.sum, Complex.re_sum, Complex.mul_re, y85,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, y91]
  trans ∑ x : G, (z.coeff x).re * r.coeff (x⁻¹ * g)
  · rw [Finset.sum_subset (Finset.subset_univ _)]
    intro x _ hx
    have h0 : z.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [h0]
  · symm
    rw [Finset.sum_subset (Finset.subset_univ _)]
    intro x _ hx
    have h0 : (y89 z).coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    rw [y91] at h0
    simp [h0]

lemma y95 {G : Type*} [Group G] [Fintype G] (z : ℂ[G]) (r : ℝ[G]) :
    y90 (z * y84 r) = y90 z * r := by
  classical
  ext g
  rw [y92, MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left]
  simp only [Finsupp.sum, Complex.im_sum, Complex.mul_im, y85,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, y92]
  trans ∑ x : G, (z.coeff x).im * r.coeff (x⁻¹ * g)
  · rw [Finset.sum_subset (Finset.subset_univ _)]
    intro x _ hx
    have h0 : z.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [h0]
  · symm
    rw [Finset.sum_subset (Finset.subset_univ _)]
    intro x _ hx
    have h0 : (y90 z).coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    rw [y92] at h0
    simp [h0]

noncomputable def y96 {n : ℕ} (p : Nat.Partition n) : ℝ :=
  (y83 p).choose

lemma y97 {n : ℕ} (p : Nat.Partition n) : y96 p ≠ 0 :=
  (y83 p).choose_spec.1

lemma y98 {n : ℕ} (p : Nat.Partition n) :
    y74 ℝ p * y74 ℝ p = y96 p • y74 ℝ p :=
  (y83 p).choose_spec.2

noncomputable def y99 {n : ℕ} (p : Nat.Partition n) : ℝ[Perm (Fin n)] :=
  (y96 p)⁻¹ • y74 ℝ p

noncomputable def y100 {n : ℕ} (p : Nat.Partition n) : ℂ[Perm (Fin n)] :=
  y84 (y99 p)

lemma y101 {n : ℕ} (p : Nat.Partition n) :
    y99 p * y99 p = y99 p := by
  simp only [y99, smul_mul_assoc, mul_smul_comm, y98, smul_smul]
  rw [inv_mul_cancel₀ (y97 p), mul_one]

lemma y102 {n : ℕ} (p : Nat.Partition n) :
    y100 p * y100 p = y100 p := by
  rw [y100, ← map_mul, y101]

lemma y103 {n : ℕ} (p : Nat.Partition n) : y100 p ≠ 0 := by
  intro h
  have hc := congr_arg (fun x : ℂ[Perm (Fin n)] => x.coeff 1) h
  simp only [y100, y99, y87, y88, MonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, y81, mul_one,
    MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact inv_ne_zero (y97 p) (Complex.ofReal_eq_zero.mp hc)

lemma y104 {n : ℕ} (p : Nat.Partition n) (x : ℂ[Perm (Fin n)]) :
    ∃ α : ℂ, y100 p * x * y100 p = α • y100 p := by
  obtain ⟨β, hβ⟩ := y80 ℂ p x
  have h1 : y100 p = ((y96 p : ℂ)⁻¹) • y74 ℂ p := by
    simp [y100, y99, y87, y88]
  refine ⟨(y96 p : ℂ)⁻¹ * β, ?_⟩
  rw [h1, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hβ]
  simp only [smul_smul]
  congr 1
  ring

lemma y105 {n : ℕ} {p q : Nat.Partition n} (hgt : y63 p q)
    (x : ℂ[Perm (Fin n)]) :
    y100 p * x * y100 q = 0 := by
  have hp : y100 p = ((y96 p : ℂ)⁻¹) • y74 ℂ p := by
    simp [y100, y99, y87, y88]
  have hq : y100 q = ((y96 q : ℂ)⁻¹) • y74 ℂ q := by
    simp [y100, y99, y87, y88]
  rw [hp, hq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    y79 ℂ hgt x, smul_zero, smul_zero]

noncomputable def y106 {n : ℕ} (p : Nat.Partition n) : Submodule ℝ ℝ[Perm (Fin n)] where
  carrier := {x | x * y99 p = x}
  add_mem' := fun {a b} ha hb => by
    change (a + b) * y99 p = a + b
    change a * y99 p = a at ha
    change b * y99 p = b at hb
    rw [add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' := fun r {x} hx => by
    change (r • x) * y99 p = r • x
    change x * y99 p = x at hx
    rw [smul_mul_assoc, hx]

noncomputable def y107 {n : ℕ} (p : Nat.Partition n) : Submodule ℂ[Perm (Fin n)] ℂ[Perm (Fin n)] where
  carrier := {x | x * y100 p = x}
  add_mem' := fun {a b} ha hb => by
    change (a + b) * y100 p = a + b
    change a * y100 p = a at ha
    change b * y100 p = b at hb
    rw [add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' := fun r {x} hx => by
    change (r * x) * y100 p = r * x
    change x * y100 p = x at hx
    rw [mul_assoc, hx]

noncomputable def y108 {n : ℕ} (p : Nat.Partition n) : ℕ :=
  Module.finrank ℝ (y106 p)

noncomputable def y109 {n : ℕ} (p : Nat.Partition n) (g : Perm (Fin n)) :
    y106 p →ₗ[ℝ] y106 p where
  toFun x := ⟨MonoidAlgebra.single g 1 * x.1, by
    change (MonoidAlgebra.single g 1 * x.1) * y99 p = MonoidAlgebra.single g 1 * x.1
    rw [mul_assoc, show x.1 * y99 p = x.1 from x.2]⟩
  map_add' x y := Subtype.ext (mul_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (mul_smul_comm r _ x.1)

noncomputable def y110 {n : ℕ} (p : Nat.Partition n) :
    Perm (Fin n) →* Matrix (Fin (y108 p)) (Fin (y108 p)) ℝ :=
  let b := Module.finBasis ℝ (y106 p)
  { toFun := fun g => LinearMap.toMatrix b b (y109 p g)
    map_one' := by
      have hid : y109 p 1 = LinearMap.id := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        change MonoidAlgebra.single (1 : Perm (Fin n)) (1 : ℝ) * x = x
        rw [← MonoidAlgebra.one_def, one_mul]
      rw [hid, LinearMap.toMatrix_id]
      rfl
    map_mul' := fun g h => by
      have hcomp : y109 p (g * h) = (y109 p g).comp (y109 p h) := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        change MonoidAlgebra.single (g * h) (1 : ℝ) * x =
          MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * x)
        rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      rw [hcomp, LinearMap.toMatrix_comp b b b]
      rfl }

noncomputable def y111 {n : ℕ} (p : Nat.Partition n) :
    Representation ℂ (Perm (Fin n)) (Fin (y108 p) → ℂ) :=
  y33 (y36 (y110 p))

noncomputable def y112 {n : ℕ} (p : Nat.Partition n) :
    Representation ℂ (Perm (Fin n)) (y107 p) where
  toFun g :=
    { toFun := fun x => ⟨MonoidAlgebra.single g 1 * x.1, by
        change (MonoidAlgebra.single g 1 * x.1) * y100 p = MonoidAlgebra.single g 1 * x.1
        rw [mul_assoc, show x.1 * y100 p = x.1 from x.2]⟩
      map_add' := fun x y => Subtype.ext (mul_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        change MonoidAlgebra.single g 1 * (c • x.1) = c • (MonoidAlgebra.single g 1 * x.1)
        rw [mul_smul_comm]) }
  map_one' := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    change MonoidAlgebra.single (1 : Perm (Fin n)) (1 : ℂ) * x = x
    rw [← MonoidAlgebra.one_def, one_mul]
  map_mul' g h := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    change MonoidAlgebra.single (g * h) (1 : ℂ) * x =
      MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * x)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]

lemma y113 {n : ℕ} (p : Nat.Partition n) :
    Nonempty (Representation.Equiv (y111 p) (y112 p)) := by
  let b := Module.finBasis ℝ (y106 p)
  let Φlin : (Fin (y108 p) → ℂ) →ₗ[ℂ] y107 p :=
    { toFun := fun v => ⟨∑ i : Fin (y108 p), v i • y84 (b i).1, by
        change (∑ i, v i • y84 (b i).1) * y100 p = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_mul_assoc, y100, ← map_mul, show (b i).1 * y99 p = (b i).1 from (b i).2]⟩
      map_add' := fun u v => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c v => Subtype.ext (by
        change ∑ i, (c * v i) • y84 (b i).1 = c • ∑ i, v i • y84 (b i).1
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]) }
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : ∑ i : Fin (y108 p), v i • y84 (b i).1 = 0 := congr_arg Subtype.val hv
    have hre : ∑ i : Fin (y108 p), (v i).re • (b i).1 = 0 := by
      ext g
      have hg := congr_arg (fun z : ℂ[Perm (Fin n)] => (z.coeff g).re) hv1
      simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, y85,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, Complex.zero_re] at hg ⊢
      exact hg
    have him : ∑ i : Fin (y108 p), (v i).im • (b i).1 = 0 := by
      ext g
      have hg := congr_arg (fun z : ℂ[Perm (Fin n)] => (z.coeff g).im) hv1
      simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im, y85,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, Complex.zero_im] at hg ⊢
      exact hg
    have hre_sub : ∑ i : Fin (y108 p), (v i).re • b i = 0 :=
      Subtype.ext (by simpa using hre)
    have him_sub : ∑ i : Fin (y108 p), (v i).im • b i = 0 :=
      Subtype.ext (by simpa using him)
    have hre0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (v i).re) hre_sub
    have him0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (v i).im) him_sub
    ext i
    apply Complex.ext
    · exact hre0 i
    · exact him0 i
  have hΦ_surj : Function.Surjective Φlin := by
    rintro ⟨z, hz⟩
    have hx_mem : y89 z ∈ y106 p := by
      change y89 z * y99 p = y89 z
      rw [← y94 z (y99 p)]
      exact congr_arg y89 hz
    have hy_mem : y90 z ∈ y106 p := by
      change y90 z * y99 p = y90 z
      rw [← y95 z (y99 p)]
      exact congr_arg y90 hz
    let a := b.repr ⟨y89 z, hx_mem⟩
    let c := b.repr ⟨y90 z, hy_mem⟩
    refine ⟨fun i => (a i : ℂ) + Complex.I * (c i : ℂ), ?_⟩
    apply Subtype.ext
    change ∑ i, ((a i : ℂ) + Complex.I * (c i : ℂ)) • y84 (b i).1 = z
    have hax : ∑ i, a i • (b i).1 = y89 z := by
      have h := congr_arg Subtype.val (b.sum_repr ⟨y89 z, hx_mem⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      exact h
    have hcy : ∑ i, c i • (b i).1 = y90 z := by
      have h := congr_arg Subtype.val (b.sum_repr ⟨y90 z, hy_mem⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      exact h
    calc ∑ i, ((a i : ℂ) + Complex.I * (c i : ℂ)) • y84 (b i).1
        = ∑ i, (a i : ℂ) • y84 (b i).1 + Complex.I • ∑ i, (c i : ℂ) • y84 (b i).1 := by
          simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      _ = y84 (∑ i, a i • (b i).1) + Complex.I • y84 (∑ i, c i • (b i).1) := by
          simp only [map_sum, y87]
      _ = y84 (y89 z) + Complex.I • y84 (y90 z) := by rw [hax, hcy]
      _ = z := (y93 z).symm
  let Φeq : (Fin (y108 p) → ℂ) ≃ₗ[ℂ] y107 p :=
    LinearEquiv.ofBijective Φlin ⟨hΦ_inj, hΦ_surj⟩
  refine ⟨{ toLinearEquiv := Φeq, isIntertwining' := fun g => ?_ }⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ∑ i, ((y36 (y110 p) g) *ᵥ v) i • y84 (b i).1 =
    MonoidAlgebra.single g 1 * ∑ j, v j • y84 (b j).1
  rw [Finset.mul_sum]
  have hcol : ∀ j : Fin (y108 p),
      MonoidAlgebra.single g 1 * y84 (b j).1 =
        ∑ i : Fin (y108 p), ((y110 p g i j : ℝ) : ℂ) • y84 (b i).1 := by
    intro j
    have hreal : MonoidAlgebra.single g 1 * (b j).1 =
        ∑ i : Fin (y108 p), y110 p g i j • (b i).1 := by
      have hrepr := congr_arg Subtype.val (b.sum_repr (y109 p g (b j))).symm
      rw [AddSubmonoidClass.coe_finsetSum] at hrepr
      change (y109 p g (b j)).1 =
        ∑ i : Fin (y108 p), LinearMap.toMatrix b b (y109 p g) i j • (b i).1
      rw [hrepr]
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_smul_of_tower]
      exact congr_arg (· • (b i).1) (LinearMap.toMatrix_apply b b (y109 p g) i j).symm
    have hlift := congr_arg y84 hreal
    rw [map_mul, y86, Complex.ofReal_one, map_sum] at hlift
    simpa only [y87] using hlift
  simp_rw [mul_smul_comm, hcol, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec, dotProduct, y36, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.map_apply, Finset.sum_smul, mul_comm (v _)]

lemma y114 {n : ℕ} (p : Nat.Partition n) :
    IsSimpleModule ℂ[Perm (Fin n)] (y107 p) := by
  have _ : Nontrivial (y107 p) := ⟨⟨⟨y100 p, y102 p⟩, 0,
    fun h => y103 p (congr_arg Subtype.val h)⟩⟩
  have hEnd : ∀ φ : y107 p →ₗ[ℂ[Perm (Fin n)]] y107 p,
      ∃ α : ℂ, ∀ x : y107 p, φ x = α • x := by
    intro φ
    set e0 : y107 p := ⟨y100 p, y102 p⟩
    set w : ℂ[Perm (Fin n)] := (φ e0).1
    have h1 : y100 p * w = w := by
      have := congr_arg Subtype.val (φ.map_smul (y100 p) e0)
      have he0 : (y100 p) • e0 = e0 := Subtype.ext (y102 p)
      rw [he0] at this
      exact this.symm
    have h2 : w * y100 p = w := (φ e0).2
    have h3 : y100 p * w * y100 p = w := by rw [h1, h2]
    obtain ⟨α, hα⟩ := y104 p w
    rw [h3] at hα
    refine ⟨α, fun ⟨x, hx⟩ => ?_⟩
    have hx_eq : (⟨x, hx⟩ : y107 p) = x • e0 := Subtype.ext hx.symm
    rw [hx_eq, φ.map_smul]
    apply Subtype.ext
    change x * w = α • (x * y100 p)
    rw [hα, mul_smul_comm]
  rw [isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun N => ?_ }
  have _ : Invertible (Nat.card (Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have _ : IsSemisimpleModule ℂ[Perm (Fin n)] (y107 p) := inferInstance
  obtain ⟨N', hcompl⟩ := exists_isCompl N
  let proj : y107 p →ₗ[ℂ[Perm (Fin n)]] y107 p :=
    N.subtype.comp (Submodule.projectionOnto N N' hcompl)
  obtain ⟨α, hα⟩ := hEnd proj
  set e0 : y107 p := ⟨y100 p, y102 p⟩
  have hproj_idem : proj (proj e0) = proj e0 := by
    have hmem : proj e0 ∈ N := (Submodule.projectionOnto N N' hcompl e0).2
    have := Submodule.projectionOnto_apply_left hcompl ⟨proj e0, hmem⟩
    exact congr_arg N.subtype this
  rw [hα (proj e0), hα e0, smul_smul] at hproj_idem
  have hsub : (α * α - α) • y100 p = 0 := by
    have h0 : (α * α) • y100 p - α • y100 p = 0 :=
      sub_eq_zero.mpr (congr_arg Subtype.val hproj_idem)
    rwa [← sub_smul] at h0
  have hα2 : α * α - α = 0 := (smul_eq_zero.mp hsub).resolve_right (y103 p)
  have hα01 : α = 0 ∨ α = 1 := by
    have : α * (α - 1) = 0 := by linear_combination hα2
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  rcases hα01 with rfl | rfl
  · left
    rw [eq_bot_iff]
    intro x hx
    have hpx : proj x = x :=
      congr_arg N.subtype (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)
    rw [hα x, zero_smul] at hpx
    rw [Submodule.mem_bot]
    exact hpx.symm
  · right
    rw [eq_top_iff]
    intro x _
    have hpx : proj x ∈ N := (Submodule.projectionOnto N N' hcompl x).2
    rwa [hα x, one_smul] at hpx

lemma y115 {n : ℕ} (p : Nat.Partition n) :
    (y112 p).IsIrreducible := by
  have hsimp := y114 p
  have : Nontrivial (y107 p) := ⟨⟨⟨y100 p, y102 p⟩, 0,
    fun h => y103 p (congr_arg Subtype.val h)⟩⟩
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun N => ?_ }
  · refine ⟨⊥, ⊤, fun h => ?_⟩
    have hmem : (⟨y100 p, y102 p⟩ : y107 p) ∈ (⊥ : Subrepresentation (y112 p)) := by
      rw [h]; trivial
    exact y103 p (congr_arg Subtype.val hmem)
  · let M : Submodule ℂ[Perm (Fin n)] (y107 p) :=
      { carrier := (N.toSubmodule : Set (y107 p))
        add_mem' := N.toSubmodule.add_mem'
        zero_mem' := N.toSubmodule.zero_mem'
        smul_mem' := fun r x hx => by
          rw [y78 r, Finset.sum_smul]
          apply N.toSubmodule.sum_mem
          intro g _
          have hgx : (y112 p g) x ∈ N.toSubmodule := N.apply_mem_toSubmodule g hx
          have hsmul : (r.coeff g • MonoidAlgebra.single g (1 : ℂ)) • x =
              r.coeff g • (y112 p g) x := by
            apply Subtype.ext
            change (r.coeff g • MonoidAlgebra.single g 1) * x.1 =
              r.coeff g • (MonoidAlgebra.single g 1 * x.1)
            rw [smul_mul_assoc]
          rw [hsmul]
          exact N.toSubmodule.smul_mem (r.coeff g) hgx }
    rcases (isSimpleModule_iff ℂ[Perm (Fin n)] (y107 p)).mp hsimp |>.eq_bot_or_eq_top M with hbot | htop
    · left
      ext x
      have : x ∈ M ↔ x = 0 := by rw [hbot, Submodule.mem_bot]
      exact this
    · right
      ext x
      have : x ∈ M := by rw [htop]; trivial
      exact ⟨fun _ => trivial, fun _ => this⟩

lemma y116 {n : ℕ} (p : Nat.Partition n) :
    (y111 p).IsIrreducible := by
  obtain ⟨e⟩ := y113 p
  have hmod := y115 p
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun N => ?_ }
  · refine ⟨⊥, ⊤, fun h => ?_⟩
    have hbot_ne : (⊥ : Subrepresentation (y112 p)) ≠ ⊤ := hmod.bot_ne_top
    apply hbot_ne
    ext w
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hv : e.toLinearEquiv.symm w ∈ (⊥ : Subrepresentation (y111 p)) := by
      rw [h]; trivial
    have hw : w = 0 := by
      have h0 : e.toLinearEquiv.symm w = 0 := hv
      rw [← e.toLinearEquiv.apply_symm_apply w, h0, map_zero]
    rw [hw]; exact Submodule.zero_mem _
  · let M : Subrepresentation (y112 p) :=
      { toSubmodule := N.toSubmodule.map e.toLinearEquiv.toLinearMap
        apply_mem_toSubmodule := fun g w hw => by
          rcases hw with ⟨v, hv, rfl⟩
          refine ⟨y111 p g v, N.apply_mem_toSubmodule g hv, ?_⟩
          exact LinearMap.congr_fun (e.isIntertwining' g) v }
    rcases hmod.eq_bot_or_eq_top M with hbot | htop
    · left
      ext v
      constructor
      · intro hv
        have : e.toLinearEquiv v ∈ M := ⟨v, hv, rfl⟩
        rw [hbot] at this
        exact e.toLinearEquiv.injective (this.trans (map_zero e.toLinearEquiv).symm)
      · intro hv
        have h0 : v = 0 := hv
        rw [h0]; exact N.toSubmodule.zero_mem
    · right
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : e.toLinearEquiv v ∈ M := by rw [htop]; trivial
      rcases this with ⟨u, hu, huv⟩
      rwa [e.toLinearEquiv.injective huv] at hu

lemma y117 {n : ℕ} {p q : Nat.Partition n} (hne : p ≠ q) :
    IsEmpty (Representation.Equiv (y111 p) (y111 q)) := by
  have hnot_gt : ∀ a b : Nat.Partition n, y63 a b →
      IsEmpty (Representation.Equiv (y111 a) (y111 b)) := by
    intro a b hgt
    refine ⟨fun ψ => ?_⟩
    obtain ⟨ea⟩ := y113 a
    obtain ⟨eb⟩ := y113 b
    let φ : Representation.Equiv (y112 a) (y112 b) :=
      ea.symm.trans (ψ.trans eb)
    set e0 : y107 a := ⟨y100 a, y102 a⟩
    have hf_alg : ∀ r : ℂ[Perm (Fin n)], ∀ x : y107 a,
        (φ (r • x)).1 = r * (φ x).1 := by
      intro r x
      rw [y78 r, Finset.sum_smul, map_sum, Finset.sum_mul]
      simp only [AddSubmonoidClass.coe_finsetSum]
      apply Finset.sum_congr rfl
      intro g _
      have hsmul : (r.coeff g • MonoidAlgebra.single g (1 : ℂ)) • x =
          r.coeff g • (y112 a g) x := by
        apply Subtype.ext
        change (r.coeff g • MonoidAlgebra.single g 1) * x.1 =
          r.coeff g • (MonoidAlgebra.single g 1 * x.1)
        rw [smul_mul_assoc]
      rw [hsmul, map_smul, smul_mul_assoc]
      change r.coeff g • (φ ((y112 a g) x)).1 = _
      congr 1
      have hint := LinearMap.congr_fun (φ.isIntertwining' g) x
      exact congr_arg Subtype.val hint
    set w : ℂ[Perm (Fin n)] := (φ e0).1
    have h1 : y100 a * w = w := by
      have := hf_alg (y100 a) e0
      have he0 : y100 a • e0 = e0 := Subtype.ext (y102 a)
      rw [he0] at this
      exact this.symm
    have h2 : w * y100 b = w := (φ e0).2
    have hw0 : w = 0 := by
      rw [← h2, ← h1, y105 hgt w]
    have he0_zero : φ e0 = 0 := Subtype.ext hw0
    have := φ.toLinearEquiv.injective (he0_zero.trans (map_zero φ.toLinearEquiv).symm)
    exact y103 a (congr_arg Subtype.val this)
  rcases y64 p q hne with hgt | hlt
  · exact hnot_gt p q hgt
  · exact ⟨fun ψ => (hnot_gt q p hlt).false ψ.symm⟩

/-! ### Part 4: Class functions, completeness of Specht characters, and final proof -/

def y118 (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  add_mem' := fun hf1 hf2 g h => by simp [hf1 g h, hf2 g h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf g h => by simp [hf g h]

noncomputable def y119 (G : Type*) [Group G] :
    y118 G ≃ₗ[ℂ] (ConjClasses G → ℂ) where
  toFun f := Quotient.lift f.1 (fun a b hab => by
    obtain ⟨h, hh⟩ := isConj_iff.mp hab
    rw [← hh]
    exact (f.2 a h).symm)
  invFun φ := ⟨fun g => φ (ConjClasses.mk g), fun g h =>
    congr_arg φ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm)⟩
  map_add' _ _ := by ext c; refine Quotient.inductionOn c (fun _ => rfl)
  map_smul' _ _ := by ext c; refine Quotient.inductionOn c (fun _ => rfl)
  left_inv f := by ext g; rfl
  right_inv φ := by ext c; refine Quotient.inductionOn c (fun _ => rfl)

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      ∃ X : Finset (Perm (Fin n) → ℂ), (∀ χ, χ ∈ X ↔ IsIrrChar χ) ∧
        Nat.card {c : ConjClasses (Perm (Fin n)) // ∀ g ∈ c.carrier, ∑ χ ∈ X, χ g = 0} =
          Nat.card {p : Nat.Partition n // ∃ i ∈ p.parts, i % 4 = 2} := by
  intro n _
  classical
  let _ : Fintype (Nat.Partition n) := Fintype.ofFinite _
  let _ : Nonempty (Nat.Partition n) := ⟨y18 (1 : Perm (Fin n))⟩
  have _ : Invertible (Nat.card (Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have _ : ∀ p : Nat.Partition n, (y111 p).IsIrreducible := y116
  have hortho : ∀ p q : Nat.Partition n,
      (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
        ∑ g : Perm (Fin n), (y111 p).character g * (y111 q).character g⁻¹ =
        if p = q then 1 else 0 := by
    intro p q
    rw [Representation.char_orthonormal (y111 p) (y111 q)]
    by_cases hpq : p = q
    · subst hpq; simp [Nonempty.intro (Representation.Equiv.refl _)]
    · have _ : IsEmpty (Representation.Equiv (y111 q) (y111 p)) :=
        y117 (Ne.symm hpq)
      simp [hpq, not_nonempty_iff.mpr inferInstance]
  have hchar_inj : Function.Injective (fun p : Nat.Partition n => (y111 p).character) := by
    intro p q h
    dsimp only at h
    by_contra hne
    have h1 := hortho p p
    have h2 := hortho p q
    rw [if_pos rfl] at h1
    rw [if_neg hne, ← h] at h2
    rw [h1] at h2
    exact one_ne_zero h2
  let χVec : Nat.Partition n → y118 (Perm (Fin n)) :=
    fun p => ⟨(y111 p).character, fun g h => (y111 p).char_conj g h⟩
  have hli : LinearIndependent ℂ χVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hfun := congr_arg Subtype.val hc
    have hsum0 : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
        ∑ g : Perm (Fin n), (∑ p : Nat.Partition n, c p • (y111 p).character) g *
          (y111 q).character g⁻¹ = 0 := by
      have h0 : (∑ p : Nat.Partition n, c p • (y111 p).character) = 0 := by
        simpa [χVec] using hfun
      rw [h0]
      simp
    have hswap : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
        ∑ g : Perm (Fin n), (∑ p : Nat.Partition n, c p • (y111 p).character) g *
          (y111 q).character g⁻¹ = c q := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ p : Nat.Partition n,
          (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
            ∑ g : Perm (Fin n), c p * (y111 p).character g * (y111 q).character g⁻¹ =
            if p = q then c p else 0 := by
        intro p
        have : ∑ g : Perm (Fin n), c p * (y111 p).character g * (y111 q).character g⁻¹ =
            c p * ∑ g : Perm (Fin n), (y111 p).character g * (y111 q).character g⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; ring
        rw [this, mul_left_comm, hortho p q]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [hswap] at hsum0
    exact hsum0
  have hfinrank : Module.finrank ℂ (y118 (Perm (Fin n))) = Fintype.card (Nat.Partition n) := by
    let _ : Fintype (ConjClasses (Perm (Fin n))) := Fintype.ofEquiv _ (y22 n).symm
    rw [LinearEquiv.finrank_eq (y119 (Perm (Fin n))), Module.finrank_pi,
      Fintype.card_congr (y22 n)]
  let B : Module.Basis (Nat.Partition n) ℂ (y118 (Perm (Fin n))) :=
    basisOfLinearIndependentOfCardEqFinrank hli hfinrank.symm
  let X : Finset (Perm (Fin n) → ℂ) := Finset.univ.image (fun p : Nat.Partition n => (y111 p).character)
  refine ⟨X, ?_, ?_⟩
  · intro χ
    constructor
    · intro hχ
      rcases Finset.mem_image.mp hχ with ⟨p, _, rfl⟩
      exact ⟨y108 p, y111 p, y116 p, rfl⟩
    · rintro ⟨d, ρ, hirr, rfl⟩
      have _ : ρ.IsIrreducible := hirr
      by_contra hnot
      have hne : ∀ p : Nat.Partition n, IsEmpty (Representation.Equiv ρ (y111 p)) := by
        intro p
        refine ⟨fun e => hnot ?_⟩
        rw [Representation.char_iso e]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      let ρCF : y118 (Perm (Fin n)) := ⟨ρ.character, fun g h => ρ.char_conj g h⟩
      have hexp : ρ.character = ∑ p : Nat.Partition n, (B.repr ρCF p) • (y111 p).character := by
        have := congr_arg Subtype.val (B.sum_repr ρCF).symm
        simpa [B, χVec] using this
      have hnorm : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
          ∑ g : Perm (Fin n), ρ.character g * ρ.character g⁻¹ = 1 := by
        rw [Representation.char_orthonormal ρ ρ]
        simp [Nonempty.intro (Representation.Equiv.refl _)]
      have hzero : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
          ∑ g : Perm (Fin n), ρ.character g * ρ.character g⁻¹ = 0 := by
        conv_lhs =>
          arg 2; arg 2; ext g; arg 1
          rw [hexp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_eq_zero
        intro p _
        have : ∑ g : Perm (Fin n), B.repr ρCF p * (y111 p).character g * ρ.character g⁻¹ =
            B.repr ρCF p * ∑ g : Perm (Fin n), (y111 p).character g * ρ.character g⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; ring
        rw [this, mul_left_comm, Representation.char_orthonormal (y111 p) ρ]
        have _ := hne p
        simp [not_nonempty_iff.mpr inferInstance]
      rw [hnorm] at hzero
      exact one_ne_zero hzero
  · -- Expand sqRootCount in the basis of irreducible characters
    let f : Perm (Fin n) → ℂ :=
      fun g => ((Finset.univ.filter (fun x : Perm (Fin n) => x * x = g)).card : ℂ)
    have hf_cf : ∀ g h : Perm (Fin n), f (h * g * h⁻¹) = f g := by
      intro g h
      simp only [f]
      congr 1
      refine Finset.card_bij (fun x _ => h⁻¹ * x * h) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        calc (h⁻¹ * x * h) * (h⁻¹ * x * h) = h⁻¹ * (x * x) * h := by group
          _ = h⁻¹ * (h * g * h⁻¹) * h := by rw [hx]
          _ = g := by group
      · intro x1 _ x2 _ heq
        have := congr_arg (fun y => h * y * h⁻¹) heq
        simpa [mul_assoc] using this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨h * y * h⁻¹, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        calc (h * y * h⁻¹) * (h * y * h⁻¹) = h * (y * y) * h⁻¹ := by group
          _ = h * g * h⁻¹ := by rw [hy]
    let fCF : y118 (Perm (Fin n)) := ⟨f, hf_cf⟩
    have hf_exp : f = ∑ p : Nat.Partition n, (B.repr fCF p) • (y111 p).character := by
      have := congr_arg Subtype.val (B.sum_repr fCF).symm
      simpa [B, χVec] using this
    have hcoeff : ∀ q : Nat.Partition n, B.repr fCF q = 1 := by
      intro q
      have h1 : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
          ∑ g : Perm (Fin n), f g * (y111 q).character g⁻¹ = B.repr fCF q := by
        conv_lhs =>
          arg 2; arg 2; ext g
          rw [hf_exp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        have hterm : ∀ p : Nat.Partition n,
            (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
              ∑ g : Perm (Fin n), B.repr fCF p * (y111 p).character g * (y111 q).character g⁻¹ =
              if p = q then B.repr fCF p else 0 := by
          intro p
          have : ∑ g : Perm (Fin n), B.repr fCF p * (y111 p).character g * (y111 q).character g⁻¹ =
              B.repr fCF p * ∑ g : Perm (Fin n), (y111 p).character g * (y111 q).character g⁻¹ := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; ring
          rw [this, mul_left_comm, hortho p q]
          split_ifs <;> simp
        simp_rw [hterm]
        simp
      have h2 : (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
          ∑ g : Perm (Fin n), f g * (y111 q).character g⁻¹ =
          y32 (y111 q).character := by
        rw [y32]
        congr 1
        have hsum_f : ∑ g : Perm (Fin n), f g * (y111 q).character g⁻¹ =
            ∑ x : Perm (Fin n), (y111 q).character (x * x)⁻¹ := by
          have hrew : ∀ g : Perm (Fin n),
              f g * (y111 q).character g⁻¹ =
                ∑ x ∈ Finset.univ.filter (fun x : Perm (Fin n) => x * x = g),
                  (y111 q).character (x * x)⁻¹ := by
            intro g
            have : ∑ x ∈ Finset.univ.filter (fun x : Perm (Fin n) => x * x = g),
                (y111 q).character (x * x)⁻¹ =
                ∑ _x ∈ Finset.univ.filter (fun x : Perm (Fin n) => x * x = g),
                  (y111 q).character g⁻¹ :=
              Finset.sum_congr rfl (fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx])
            rw [this, Finset.sum_const, nsmul_eq_mul]
          simp_rw [hrew]
          exact Finset.sum_fiberwise (Finset.univ) (fun x : Perm (Fin n) => x * x) _
        rw [hsum_f]
        refine Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ (fun x => ?_)
        simp [mul_inv_rev]
      rw [← h1, h2]
      exact y37 (y110 q) (y116 q)
    have hsum_eq_f : ∀ g : Perm (Fin n), ∑ χ ∈ X, χ g = f g := by
      intro g
      rw [Finset.sum_image (fun p _ q _ h => hchar_inj h)]
      have hg := congr_fun hf_exp g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff, one_mul] at hg
      exact hg.symm
    have hzero_iff : ∀ g : Perm (Fin n), (∑ χ ∈ X, χ g = 0) ↔ ¬ ∃ x : Perm (Fin n), x * x = g := by
      intro g
      rw [hsum_eq_f g]
      simp only [f, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies, not_exists]
    rw [← y31 n]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.refl _) (fun c => ?_)
    exact forall_congr' (fun g => imp_congr_right (fun _ => hzero_iff g))

end OMA.P_oeis_a085642

theorem OMA.solution : type_of% @OMA.S_oeis_a085642.main :=
  OMA.P_oeis_a085642.main_proof
