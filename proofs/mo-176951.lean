import OMAStatements.S_mo_176951

namespace OMA.S_mo_176951

open Finset Matrix

lemma card_boundedMatrices (k B : ℕ) :
    (boundedMatrices k B).card = (2 * B + 1) ^ (k ^ 2) := by
  unfold boundedMatrices
  rw [Finset.card_map, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h2 : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by
    have h3 : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h3, Int.toNat_natCast]
  rw [h2, ← pow_mul]
  congr 1
  ring
lemma det_apply_row {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    M.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ)) * ∏ i, M i (σ i) := by
  rw [Matrix.det_apply']
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact (Equiv.prod_comp σ (fun i => M (σ⁻¹ i) i)).symm.trans (by simp)

lemma sum_Icc_cast_eq_zero (B : ℕ) :
    ∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) = 0 := by
  apply Finset.sum_involution (fun x _ => -x)
  case hg₁ =>
    intro x _
    simp
  case hg₃ =>
    intro x _ hx h
    apply hx
    have h' : -(x : ℚ) = (x : ℚ) := by exact_mod_cast h
    linarith
  case g_mem =>
    intro x hx
    have h := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  case hg₄ =>
    intro x _
    simp

lemma sum_Icc_sq_cast (B : ℕ) :
    ∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2 =
      (2 * (B : ℚ) + 1) * ((B : ℚ) * ((B : ℚ) + 1) / 3) := by
  induction B with
  | zero => simp
  | succ B ih =>
      have hset : Finset.Icc (-((B + 1 : ℕ) : ℤ)) ((B + 1 : ℕ) : ℤ) =
          insert ((B + 1 : ℕ) : ℤ) (insert (-((B + 1 : ℕ) : ℤ))
            (Finset.Icc (-(B : ℤ)) B)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro h
          by_cases hx : x = ((B + 1 : ℕ) : ℤ)
          · exact Or.inl hx
          · right
            by_cases hy : x = -((B + 1 : ℕ) : ℤ)
            · exact Or.inl hy
            · right
              constructor <;> omega
        · intro h
          rcases h with rfl | rfl | h
          · constructor <;> omega
          · constructor <;> omega
          · constructor <;> omega
      have htop : ((B + 1 : ℕ) : ℤ) ∉
          insert (-((B + 1 : ℕ) : ℤ)) (Finset.Icc (-(B : ℤ)) B) := by
        simp only [Finset.mem_insert, Finset.mem_Icc, not_or]
        constructor
        · omega
        · intro h
          omega
      have hbot : -((B + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(B : ℤ)) B := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert htop, Finset.sum_insert hbot, ih]
      push_cast
      ring

lemma card_Icc_cast (B : ℕ) :
    ((Finset.Icc (-(B : ℤ)) B).card : ℚ) = 2 * (B : ℚ) + 1 := by
  rw [Int.card_Icc]
  have h : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.toNat_natCast]
  push_cast
  ring

lemma row_sum (k B : ℕ) (a b : Fin k) :
    ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
        (row a : ℚ) * (row b : ℚ) =
      if a = b then
        (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2) *
          ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1)
      else 0 := by
  by_cases hab : a = b
  · subst b
    let h : Fin k → ℤ → ℚ := fun c x => if c = a then (x : ℚ) ^ 2 else 1
    have hprod : ∀ row : Fin k → ℤ, (row a : ℚ) * (row a : ℚ) = ∏ c, h c (row c) := by
      intro row
      simp only [h, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      ring
    have hsum : ∀ c : Fin k, ∑ x ∈ Finset.Icc (-(B : ℤ)) B, h c x =
        if c = a then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2)
        else ((Finset.Icc (-(B : ℤ)) B).card : ℚ) := by
      intro c
      by_cases hc : c = a
      · simp only [h, if_pos hc]
      · simp only [h, if_neg hc]
        simp
    calc
      ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
          (row a : ℚ) * (row a : ℚ) =
          ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
            ∏ c, h c (row c) := by
            apply Finset.sum_congr rfl
            intro row _
            exact hprod row
      _ = ∏ c, ∑ x ∈ Finset.Icc (-(B : ℤ)) B, h c x := by
            rw [Finset.sum_prod_piFinset]
      _ = ∏ c, (if c = a then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2)
            else ((Finset.Icc (-(B : ℤ)) B).card : ℚ)) := by
            apply Finset.prod_congr rfl
            intro c _
            exact hsum c
      _ = (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2) *
            ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1) := by
            rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a)]
            simp only [if_true]
            have hcard : (Finset.univ \ {a}).card = k - 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ a)),
                Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
            have hinner : ∏ c ∈ Finset.univ \ {a},
                (if c = a then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2)
                  else ((Finset.Icc (-(B : ℤ)) B).card : ℚ)) =
                ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1) := by
              have hconst : ∀ c ∈ Finset.univ \ {a},
                  (if c = a then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2)
                    else ((Finset.Icc (-(B : ℤ)) B).card : ℚ)) =
                  ((Finset.Icc (-(B : ℤ)) B).card : ℚ) := by
                intro c hc
                have hca : c ≠ a := by
                  intro hh
                  simp [hh] at hc
                simp only [if_neg hca]
              rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]
            rw [hinner]
      _ = if a = a then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2) *
            ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1) else 0 := by simp
  · let h : Fin k → ℤ → ℚ := fun c x => if c = a then (x : ℚ) else if c = b then (x : ℚ) else 1
    have hprod : ∀ row : Fin k → ℤ, (row a : ℚ) * (row b : ℚ) = ∏ c, h c (row c) := by
      intro row
      symm
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a)]
      have hb : b ∈ Finset.univ \ {a} := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact fun hh => hab hh.symm
      have hinner : ∏ c ∈ Finset.univ \ {a}, h c (row c) = (row b : ℚ) := by
        have hc : ∀ c ∈ Finset.univ \ {a}, h c (row c) = if c = b then (row c : ℚ) else 1 := by
          intro c hc
          have hca : c ≠ a := by
            intro hh
            simp [hh] at hc
          simp only [h, if_neg hca]
        rw [Finset.prod_congr rfl hc]
        rw [Finset.prod_ite_eq']
        exact if_pos hb
      have ha : h a (row a) = (row a : ℚ) := by simp [h]
      rw [ha, hinner]
    calc
      ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
          (row a : ℚ) * (row b : ℚ) =
          ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
            ∏ c, h c (row c) := by
            apply Finset.sum_congr rfl
            intro row _
            exact hprod row
      _ = ∏ c, ∑ x ∈ Finset.Icc (-(B : ℤ)) B, h c x := by
            rw [Finset.sum_prod_piFinset]
      _ = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ a)
            simp only [h, if_true]
            exact sum_Icc_cast_eq_zero B
      _ = if a = b then (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2) *
            ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1) else 0 := by simp [hab]

def signMat (k : ℕ) (hk : 0 < k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.diagonal (fun i => if i = ⟨0, hk⟩ then (-1 : ℤ) else 1)

lemma signMat_mul_self (k : ℕ) (hk : 0 < k) :
    signMat k hk * signMat k hk = 1 := by
  unfold signMat
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  by_cases hi : i = ⟨0, hk⟩ <;> simp [hi]

def signFun (k : ℕ) (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  signMat k hk * A

lemma signFun_injective (k : ℕ) (hk : 0 < k) : Function.Injective (signFun k hk) := by
  intro A B h
  have hinv : ∀ M : Matrix (Fin k) (Fin k) ℤ, signMat k hk * (signMat k hk * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, signMat_mul_self, Matrix.one_mul]
  have := congrArg (fun M => signMat k hk * M) h
  simpa [signFun, hinv A, hinv B] using this

lemma signFun_det (k : ℕ) (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℤ) :
    (signFun k hk A).det = -A.det := by
  have hprod : (∏ i : Fin k, if i = ⟨0, hk⟩ then (-1 : ℤ) else 1) = -1 := by
    rw [Finset.prod_eq_single ⟨0, hk⟩]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold signFun signMat
  rw [Matrix.det_mul, Matrix.det_diagonal, hprod, neg_one_mul]

lemma mem_boundedMatrices (k B : ℕ) (A : Matrix (Fin k) (Fin k) ℤ) :
    A ∈ boundedMatrices k B ↔ ∀ i j, A i j ∈ Finset.Icc (-(B : ℤ)) B := by
  unfold boundedMatrices
  simp only [Finset.mem_map, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ i j
    exact hf i j
  · intro h
    exact ⟨fun i j => A i j, h, by ext i j; rfl⟩

lemma signFun_mem (k B : ℕ) (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℤ)
    (hA : A ∈ boundedMatrices k B) : signFun k hk A ∈ boundedMatrices k B := by
  rw [mem_boundedMatrices] at hA ⊢
  intro i j
  have hij := hA i j
  unfold signFun signMat
  rw [Matrix.diagonal_mul]
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    simp only [if_true]
    rw [Finset.mem_Icc] at hij ⊢
    constructor <;> omega
  · simp only [hi, if_false]
    rw [one_mul]
    exact hij

lemma half_bounds (k B C : ℕ) (hk : 0 < k) (hC : 0 < C) :
    (2 * ((boundedMatrices k B).filter (fun A : Matrix (Fin k) (Fin k) ℤ => (C : ℤ) < A.det)).card ≤
        (boundedMatrices k B).card) ∧
      (2 * ∑ A ∈ (boundedMatrices k B).filter (fun A : Matrix (Fin k) (Fin k) ℤ => (C : ℤ) < A.det),
          ((A.det : ℚ) ^ 2) ≤
        ∑ A ∈ boundedMatrices k B, ((A.det : ℚ) ^ 2)) := by
  let S := (boundedMatrices k B).filter (fun A : Matrix (Fin k) (Fin k) ℤ => (C : ℤ) < A.det)
  let T := S.map ⟨signFun k hk, signFun_injective k hk⟩
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro A hAS hAT
    rcases Finset.mem_map.mp hAT with ⟨A0, hA0S, hA0A⟩
    have hA0det : (C : ℤ) < A0.det := (Finset.mem_filter.mp hA0S).2
    have hA_det : A.det = -A0.det := by
      rw [← hA0A]
      change (signFun k hk A0).det = -A0.det
      exact signFun_det k hk A0
    have hASdet : (C : ℤ) < A.det := (Finset.mem_filter.mp hAS).2
    have hC0 : (0 : ℤ) < C := by exact_mod_cast hC
    omega
  have hTsub : T ⊆ boundedMatrices k B := by
    intro A hAT
    rcases Finset.mem_map.mp hAT with ⟨A0, hA0S, hA0A⟩
    rw [← hA0A]
    change signFun k hk A0 ∈ boundedMatrices k B
    exact signFun_mem k B hk A0 (Finset.mem_filter.mp hA0S).1
  have hunion : S ∪ T ⊆ boundedMatrices k B :=
    Finset.union_subset (Finset.filter_subset _ _) hTsub
  have hcardT : T.card = S.card := Finset.card_map _
  have hcardU : (S ∪ T).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcardT]
    ring
  have h2card : 2 * S.card ≤ (boundedMatrices k B).card := by
    have hle := Finset.card_le_card hunion
    rw [hcardU] at hle
    exact hle
  have hsumT : ∑ A ∈ T, ((A.det : ℚ) ^ 2) = ∑ A ∈ S, ((A.det : ℚ) ^ 2) := by
    dsimp [T]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro A _
    change ((signFun k hk A).det : ℚ) ^ 2 = (A.det : ℚ) ^ 2
    rw [signFun_det]
    push_cast
    ring
  have hsumU : ∑ A ∈ S ∪ T, ((A.det : ℚ) ^ 2) = 2 * ∑ A ∈ S, ((A.det : ℚ) ^ 2) := by
    rw [Finset.sum_union hdisj, hsumT]
    ring
  have hsumle : ∑ A ∈ S ∪ T, ((A.det : ℚ) ^ 2) ≤ ∑ A ∈ boundedMatrices k B, ((A.det : ℚ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hunion (fun A _ _ => sq_nonneg _)
  have h2sum : 2 * ∑ A ∈ S, ((A.det : ℚ) ^ 2) ≤ ∑ A ∈ boundedMatrices k B, ((A.det : ℚ) ^ 2) := by
    rw [← hsumU]
    exact hsumle
  exact ⟨h2card, h2sum⟩

lemma sum_det_sq (k B : ℕ) :
    ∑ A ∈ boundedMatrices k B, ((A.det : ℚ) ^ 2) =
      (Nat.factorial k : ℚ) * (2 * (B : ℚ) + 1) ^ (k ^ 2) *
        ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k := by
  unfold boundedMatrices
  simp only [Finset.sum_map, Equiv.toEmbedding_apply]
  let P : Equiv.Perm (Fin k) → (Fin k → Fin k → ℤ) → ℚ :=
    fun σ f => ∏ i, (f i (σ i) : ℚ)
  let Q : ℚ := (∑ x ∈ Finset.Icc (-(B : ℤ)) B, (x : ℚ) ^ 2) *
    ((Finset.Icc (-(B : ℤ)) B).card : ℚ) ^ (k - 1)
  have hdet : ∀ f ∈ Fintype.piFinset (fun _ : Fin k =>
        Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
      ((Matrix.of f).det : ℚ) =
        ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℚ) * P σ f := by
    intro f _
    have hc := congrArg (fun x : ℤ => (x : ℚ)) (det_apply_row (Matrix.of f))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod] at hc
    rw [hc]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [P, Matrix.of_apply]
  have hsq : ∀ f ∈ Fintype.piFinset (fun _ : Fin k =>
        Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
      ((Matrix.of f).det : ℚ) ^ 2 =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
          (P σ f * P τ f) := by
    intro f hf
    rw [pow_two, hdet f hf, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  have hinner : ∀ σ τ : Equiv.Perm (Fin k),
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
          Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
        (P σ f * P τ f) = if σ = τ then Q ^ k else 0 := by
    intro σ τ
    have hprod : ∀ f ∈ Fintype.piFinset (fun _ : Fin k =>
          Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
        P σ f * P τ f = ∏ i, ((f i (σ i) : ℚ) * (f i (τ i) : ℚ)) := by
      intro f _
      simp only [P]
      rw [← Finset.prod_mul_distrib]
    calc
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
          Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
          (P σ f * P τ f) =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
            Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
            ∏ i, ((f i (σ i) : ℚ) * (f i (τ i) : ℚ)) := by
            apply Finset.sum_congr rfl
            intro f hf
            exact hprod f hf
      _ = ∏ i, ∑ row ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B),
            ((row (σ i) : ℚ) * (row (τ i) : ℚ)) := by
            exact Finset.sum_prod_piFinset _
              (fun i (row : Fin k → ℤ) => (row (σ i) : ℚ) * (row (τ i) : ℚ))
      _ = ∏ i, (if σ i = τ i then Q else 0) := by
            apply Finset.prod_congr rfl
            intro i _
            rw [row_sum]
      _ = if σ = τ then Q ^ k else 0 := by
            by_cases hστ : σ = τ
            · subst hστ
              simp only [if_true]
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · have hex : ∃ i, σ i ≠ τ i := by
                by_contra h
                apply hστ
                ext i
                exact congrArg Fin.val (not_not.mp (not_exists.mp h i))
              obtain ⟨i, hi⟩ := hex
              rw [if_neg hστ]
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              simp only [if_neg hi]
  have htotal : ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
        Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
        ((Matrix.of f).det : ℚ) ^ 2 =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
        (if σ = τ then Q ^ k else 0) := by
    calc
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
          Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
          ((Matrix.of f).det : ℚ) ^ 2 =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
            Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
            ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
              (P σ f * P τ f) := by
            apply Finset.sum_congr rfl
            intro f hf
            exact hsq f hf
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), ∑ f ∈ Fintype.piFinset (fun _ : Fin k =>
            Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) B)),
            (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
              (P σ f * P τ f) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro σ _
            rw [Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
            (if σ = τ then Q ^ k else 0) := by
            apply Finset.sum_congr rfl
            intro σ _
            apply Finset.sum_congr rfl
            intro τ _
            rw [← Finset.mul_sum, hinner σ τ]
  rw [htotal]
  have hsign : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hinner2 : ∀ σ : Equiv.Perm (Fin k),
      ∑ τ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) *
        (if σ = τ then Q ^ k else 0) = Q ^ k := by
    intro σ
    rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ)]
    · rw [if_pos rfl, hsign σ, one_mul]
    · intro τ _ hτ
      have hne : σ ≠ τ := fun h => hτ h.symm
      simp only [if_neg hne, mul_zero]
  rw [Finset.sum_congr rfl (fun σ _ => hinner2 σ)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hqk : Q ^ k = (2 * (B : ℚ) + 1) ^ (k ^ 2) * ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k := by
    by_cases hk : k = 0
    · subst hk
      simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hS2 := sum_Icc_sq_cast B
      have hcard := card_Icc_cast B
      have hQ : Q = (2 * (B : ℚ) + 1) ^ k * ((B : ℚ) * ((B : ℚ) + 1) / 3) := by
        dsimp [Q]
        rw [hS2, hcard]
        have : (2 * (B : ℚ) + 1) * (2 * (B : ℚ) + 1) ^ (k - 1) =
            (2 * (B : ℚ) + 1) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hkpos]
        calc
          (2 * (B : ℚ) + 1) * (B * (B + 1) / 3) * (2 * (B : ℚ) + 1) ^ (k - 1) =
              (B * (B + 1) / 3) * ((2 * (B : ℚ) + 1) * (2 * (B : ℚ) + 1) ^ (k - 1)) := by ring
          _ = (B * (B + 1) / 3) * (2 * (B : ℚ) + 1) ^ k := by rw [this]
          _ = (2 * (B : ℚ) + 1) ^ k * (B * (B + 1) / 3) := by ring
      rw [hQ, mul_pow, ← pow_mul]
      congr 1
      · congr 1
        ring
  rw [hqk]
  ring

end OMA.S_mo_176951

theorem Task.claim_holds : OMA.S_mo_176951.Claim := by
  intro k B C hk hB hC hBC
  let S := (OMA.S_mo_176951.boundedMatrices k B).filter
    (fun A : Matrix (Fin k) (Fin k) ℤ => (C : ℤ) < A.det)
  let N : ℚ := (2 * (B : ℚ) + 1) ^ (k ^ 2)
  let X : ℚ := (Nat.factorial k : ℚ) * ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k
  let Y : ℚ := ((C : ℚ) + 1) ^ 2
  have hcardN : ((OMA.S_mo_176951.boundedMatrices k B).card : ℚ) = N := by
    rw [OMA.S_mo_176951.card_boundedMatrices]
    dsimp [N]
    push_cast
    ring
  have hdet_sum := OMA.S_mo_176951.sum_det_sq k B
  obtain ⟨h2card, h2sum⟩ := OMA.S_mo_176951.half_bounds k B C hk hC
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hYpos : 0 < Y := by
    dsimp [Y]
    positivity
  have h1 : (S.card : ℚ) ≤ N / 2 := by
    have hcast : (2 : ℚ) * (S.card : ℚ) ≤ (OMA.S_mo_176951.boundedMatrices k B).card := by
      exact_mod_cast h2card
    rw [hcardN] at hcast
    linarith
  have hlower : (S.card : ℚ) * Y ≤ ∑ A ∈ S, ((A.det : ℚ) ^ 2) := by
    have hdet_lower : ∀ A ∈ S, Y ≤ (A.det : ℚ) ^ 2 := by
      intro A hA
      have hlt : (C : ℤ) < A.det := (Finset.mem_filter.mp hA).2
      have hle : (C : ℤ) + 1 ≤ A.det := hlt
      have hleQ : (C : ℚ) + 1 ≤ (A.det : ℚ) := by exact_mod_cast hle
      dsimp [Y]
      exact pow_le_pow_left₀ (by positivity) hleQ 2
    have hsumconst : ∑ _A ∈ S, Y = (S.card : ℚ) * Y := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hsumconst]
    exact Finset.sum_le_sum hdet_lower
  have h2lower : 2 * ((S.card : ℚ) * Y) ≤ 2 * ∑ A ∈ S, ((A.det : ℚ) ^ 2) :=
    mul_le_mul_of_nonneg_left hlower (by norm_num)
  have hchain : 2 * ((S.card : ℚ) * Y) ≤
      (Nat.factorial k : ℚ) * N * ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k :=
    le_trans h2lower (le_trans h2sum (le_of_eq hdet_sum))
  have h2 : (S.card : ℚ) ≤ N / 2 * (X / Y) := by
    have hRHS : N / 2 * (X / Y) = N * X / (2 * Y) := by ring_nf
    rw [hRHS]
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 * Y)).mpr
    calc
      (S.card : ℚ) * (2 * Y) = 2 * ((S.card : ℚ) * Y) := by ring
      _ ≤ (Nat.factorial k : ℚ) * N * ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k := hchain
      _ = N * X := by
            dsimp [X]
            ring
  change (S.card : ℚ) ≤ N / 2 * min 1 (X / Y)
  have hN2 : 0 ≤ N / 2 := le_of_lt (half_pos hNpos)
  rw [mul_min_of_nonneg _ _ hN2, mul_one]
  exact le_min h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_176951.main := Task.claim_holds
