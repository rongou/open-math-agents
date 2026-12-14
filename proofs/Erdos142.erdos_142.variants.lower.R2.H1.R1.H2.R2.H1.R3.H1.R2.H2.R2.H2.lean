import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2

theorem L1 : ∀ (a b c i j k : ℕ), 0 < a → 0 < b → 0 < c → i ≤ 1 → j ≤ 1 → k ≤ 1 → (4 * a - i) + (4 * c - k) = 2 * (4 * b - j) → i = j ∧ j = k ∧ a + c = 2 * b := by
  intro a b c i j k ha hb hc hi hj hk h
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem L2 : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → (∀ (a b c : ℕ), a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b ∧ b = c) → ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (4 * N) ∧ B.card = 2 * A.card ∧ (∀ (a b c : ℕ), a ∈ B → b ∈ B → c ∈ B → a + c = 2 * b → a = b ∧ b = c) := by
  classical
  intro N A hSub hAP
  let f : ℕ → ℕ := fun x => 4 * x
  let g : ℕ → ℕ := fun x => 4 * x - 1
  let B : Finset ℕ := A.image f ∪ A.image g
  have hBounds (x : ℕ) (hx : x ∈ A) : 1 ≤ x ∧ x ≤ N :=
    Finset.mem_Icc.mp (hSub hx)
  have hPos (x : ℕ) (hx : x ∈ A) : 0 < x := by
    have h := (hBounds x hx).1
    omega
  have hDecomp (y : ℕ) (hy : y ∈ B) :
      ∃ x ∈ A, ∃ i : ℕ, i ≤ 1 ∧ y = 4 * x - i := by
    change y ∈ A.image f ∪ A.image g at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx, 0, by decide, by simpa only [f, Nat.sub_zero] using hxy.symm⟩
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx, 1, le_rfl, hxy.symm⟩
  have hf : Function.Injective f := by
    intro x y h
    change 4 * x = 4 * y at h
    omega
  have hg : Function.Injective g := by
    intro x y h
    change 4 * x - 1 = 4 * y - 1 at h
    omega
  have hd : Disjoint (A.image f) (A.image g) := by
    apply Finset.disjoint_left.mpr
    intro y hyf hyg
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hyf
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyg
    have hzPos := hPos z hz
    have hEq : 4 * x = 4 * z - 1 := hxy.trans hzy.symm
    omega
  refine ⟨B, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, i, hi, hxy⟩ := hDecomp y hy
    obtain ⟨hxLo, hxHi⟩ := hBounds x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · change (A.image f ∪ A.image g).card = 2 * A.card
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective A hf,
      Finset.card_image_of_injective A hg, two_mul]
  · intro a b c ha hb hc habc
    obtain ⟨x, hx, i, hi, ha'⟩ := hDecomp a ha
    obtain ⟨y, hy, j, hj, hb'⟩ := hDecomp b hb
    obtain ⟨z, hz, k, hk, hc'⟩ := hDecomp c hc
    have hEq : (4 * x - i) + (4 * z - k) = 2 * (4 * y - j) := by
      simpa only [ha', hb', hc'] using habc
    obtain ⟨hij, hjk, hxyz⟩ :=
      L1 x y z i j k (hPos x hx) (hPos y hy) (hPos z hz) hi hj hk hEq
    obtain ⟨hxy, hyz⟩ := hAP x y z hx hy hz hxyz
    constructor
    · rw [ha', hb', hxy, hij]
    · rw [hb', hc', hyz, hjk]

theorem L3 : ∀ (k : ℕ), ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ k) ∧ A.card = 2 ^ k ∧ (∀ (a b c : ℕ), a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b ∧ b = c) := by
  intro k
  induction k with
  | zero =>
      refine ⟨{1}, ?_, by simp, ?_⟩
      · intro x hx
        have hx' : x = 1 := Finset.mem_singleton.mp hx
        subst x
        simp [Finset.mem_Icc]
      · intro a b c ha hb hc _
        simp only [Finset.mem_singleton] at ha hb hc
        exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  | succ k ih =>
      obtain ⟨A, hSub, hCard, hAP⟩ := ih
      obtain ⟨B, hBSub, hBCard, hBAP⟩ := L2 (4 ^ k) A hSub hAP
      refine ⟨B, ?_, ?_, hBAP⟩
      · rw [pow_succ']
        exact hBSub
      · rw [pow_succ', ← hCard]
        exact hBCard

theorem L4 : ∀ (A : Finset ℕ),
    (∀ (a b c : ℕ), a ∈ A → b ∈ A → c ∈ A →
      a + c = 2 * b → a = b ∧ b = c) →
    (A : Set ℕ).IsAPOfLengthFree 3 := by
  intro A hAP
  unfold Set.IsAPOfLengthFree
  intro S hSub hProg
  rcases hProg with ⟨u, d, hcard, hset⟩
  subst S
  have hm (i : ℕ) (hi : i < 3) : u + i • d ∈ A := by
    change u + i • d ∈ (A : Set ℕ)
    apply hSub
    refine ⟨i, ?_, rfl⟩
    first
    | simpa using hi
    | exact_mod_cast hi
    | interval_cases i <;> decide
  have he : (u + (0 : ℕ) • d) + (u + (2 : ℕ) • d) =
      2 * (u + (1 : ℕ) • d) := by
    simp only [nsmul_eq_mul]
    omega
  have h01 := (hAP _ _ _ (hm 0 (by decide)) (hm 1 (by decide))
    (hm 2 (by decide)) he).1
  have hd : d = 0 := by
    simp only [nsmul_eq_mul] at h01
    omega
  subst d
  have hs :
      {x : ℕ | ∃ n : ℕ, ∃ (_ : (n : ENat) < 3), u + n • (0 : ℕ) = x} =
        ({u} : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, nsmul_zero, add_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, h⟩
      exact h.symm
    · intro h
      exact ⟨0, by decide, h.symm⟩
  rw [hs] at hcard
  change ({u} : Set ℕ).encard = 3 at hcard
  have hc : ({u} : Set ℕ).encard = 1 := by simp
  exact False.elim ((show (1 : ENat) ≠ 3 by decide) (hc.symm.trans hcard))

theorem L5 : ∀ (n : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 n → (∀ (a b c : ℕ), a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b ∧ b = c) → A.card ≤ Erdos142.r 3 n := by
  classical
  intro n A hsub htriple
  have hfree := L4 A htriple
  have hbounds (x : ℕ) (hx : x ∈ A) : 1 ≤ x ∧ x ≤ n :=
    Finset.mem_Icc.mp (hsub hx)
  have hAsub : (A : Set ℕ) ⊆ Set.Icc 1 n := fun x hx => hbounds x hx
  first
  | exact?
  | let B := A.image (fun x : ℕ => x - 1)
    have hinj : Set.InjOn (fun x : ℕ => x - 1) (A : Set ℕ) := by
      intro x hx y hy hxy
      have hx₁ := (hbounds x hx).1
      have hy₁ := (hbounds y hy).1
      change x - 1 = y - 1 at hxy
      omega
    have hcard : B.card = A.card := by
      change (A.image (fun x : ℕ => x - 1)).card = A.card
      first
      | exact Finset.card_image_of_injOn hinj
      | exact Finset.card_image_iff.mpr hinj
      | exact?
    have hBsub : B ⊆ Finset.range n := by
      intro x hx
      change x ∈ A.image (fun y : ℕ => y - 1) at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy₁, hyn⟩ := hbounds y hy
      exact Finset.mem_range.mpr (by omega)
    have hBset : (B : Set ℕ) ⊆ Set.Iio n :=
      fun _ hx => Finset.mem_range.mp (hBsub hx)
    have hBfree : (B : Set ℕ).IsAPOfLengthFree 3 := by
      apply L4
      intro x y z hx hy hz heq
      change x ∈ A.image (fun t : ℕ => t - 1) at hx
      change y ∈ A.image (fun t : ℕ => t - 1) at hy
      change z ∈ A.image (fun t : ℕ => t - 1) at hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      have ha₁ := (hbounds a ha).1
      have hb₁ := (hbounds b hb).1
      have hc₁ := (hbounds c hc).1
      change (a - 1) + (c - 1) = 2 * (b - 1) at heq
      obtain ⟨rfl, rfl⟩ := htriple a b c ha hb hc (by omega)
      exact ⟨rfl, rfl⟩
    first
    | rw [← hcard]
      exact?
    | unfold Set.IsAPOfLengthFree.maxCard
      first
      | first
        | apply Finset.le_sup
        | apply Finset.le_max'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
        first
        | exact ⟨hsub, hfree⟩
        | exact ⟨A, ⟨hsub, hfree⟩, rfl⟩
      | rw [← hcard]
        first
        | apply Finset.le_sup
        | apply Finset.le_max'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
        first
        | exact ⟨hBsub, hBfree⟩
        | exact ⟨B, ⟨hBsub, hBfree⟩, rfl⟩
      | have hI (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) : S.card ≤ n := by
          simpa [Nat.card_Icc] using Finset.card_le_card hS
        have hR (S : Finset ℕ) (hS : S ⊆ Finset.range n) : S.card ≤ n := by
          simpa using Finset.card_le_card hS
        have hSet (S : Set ℕ) (T : Finset ℕ) (hS : S ⊆ (T : Set ℕ))
            (hT : T.card ≤ n) : S.ncard ≤ n := by
          calc
            S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hS T.finite_toSet
            _ ≤ n := by simpa using hT
        have hICard : (Finset.Icc 1 n).card ≤ n := hI _ (fun _ hx => hx)
        have hRCard : (Finset.range n).card ≤ n := by simp
        have hSI (S : Set ℕ) (hS : S ⊆ Set.Icc 1 n) : S.ncard ≤ n :=
          hSet S (Finset.Icc 1 n) (fun _ hx => Finset.mem_Icc.mpr (hS hx)) hICard
        have hSR (S : Set ℕ) (hS : S ⊆ Set.Iio n) : S.ncard ≤ n :=
          hSet S (Finset.range n) (fun _ hx => Finset.mem_range.mpr (hS hx)) hRCard
        have hAncard : (A : Set ℕ).ncard = A.card := by simp
        have hBncard : (B : Set ℕ).ncard = A.card := by simpa using hcard
        refine le_csSup ?_ ?_
        · refine ⟨n, ?_⟩
          intro m hm
          simp only [Set.mem_setOf_eq, Set.mem_image] at hm
          obtain ⟨S, hS⟩ := hm
          repeat' casesm _ ∧ _
          subst_vars
          solve_by_elim
        · simp only [Set.mem_setOf_eq, Set.mem_image]
          first
          | refine ⟨A, ?_⟩
            aesop
          | refine ⟨(A : Set ℕ), ?_⟩
            aesop
          | refine ⟨B, ?_⟩
            aesop
          | refine ⟨(B : Set ℕ), ?_⟩
            aesop

theorem L6 : ∀ (n : ℕ), 0 < n → ∃ k : ℕ, 4 ^ k ≤ n ∧ n < 4 ^ (k + 1) := by
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  intro hn
  by_cases hsmall : n < 4
  · refine ⟨0, ?_, ?_⟩
    · rw [pow_zero]
      omega
    · simpa only [zero_add, pow_one] using hsmall
  · have hpos : 0 < n / 4 := by omega
    have hlt : n / 4 < n := by omega
    obtain ⟨k, hlo, hhi⟩ := ih (n / 4) hlt hpos
    refine ⟨k + 1, ?_, ?_⟩
    · rw [pow_succ']
      omega
    · rw [pow_succ']
      omega

theorem L7 : ∀ (n : ℕ), 0 < n → n ≤ 4 * (Erdos142.r 3 n) ^ 2 := by
  intro n hn
  obtain ⟨k, hLower, hUpper⟩ := L6 n hn
  obtain ⟨A, hA, hSize, hAP⟩ := L3 k
  have hSub : A ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨hx1, hxk⟩ := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨hx1, hxk.trans hLower⟩
  have hCard : 2 ^ k ≤ Erdos142.r 3 n := by
    simpa only [hSize] using (L5 n A hSub hAP)
  have hPow : (4 : ℕ) ^ k = ((2 : ℕ) ^ k) ^ 2 := by
    calc
      (4 : ℕ) ^ k = ((2 : ℕ) * 2) ^ k := by rfl
      _ = ((2 : ℕ) ^ k) ^ 2 := by rw [mul_pow, pow_two]
  rw [pow_succ', hPow] at hUpper
  have hSq : ((2 : ℕ) ^ k) ^ 2 ≤ (Erdos142.r 3 n) ^ 2 := by
    simpa only [pow_two] using (Nat.mul_le_mul hCard hCard)
  exact (le_of_lt hUpper).trans (Nat.mul_le_mul_left 4 hSq)

theorem L8 : ∀ (δ : ℝ) (m n : ℕ), δ ≤ 1 → 0 < n →
    2 ^ m * Erdos142.r 3 n = n →
    1 ≤ 4 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
  intro δ m n hδ hn hCross
  let p : ℝ := (2 : ℝ) ^ m
  have hp : 0 < p := by
    dsimp only [p]
    positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hCrossR : p * (Erdos142.r 3 n : ℝ) = (n : ℝ) := by
    dsimp only [p]
    exact_mod_cast hCross
  have hBound : (n : ℝ) ≤ 4 * (Erdos142.r 3 n : ℝ) ^ 2 := by
    exact_mod_cast (L7 n hn)
  have hRatio : (n : ℝ) * (1 / p) = (Erdos142.r 3 n : ℝ) := by
    rw [← hCrossR]
    field_simp [ne_of_gt hp] <;> ring
  have hProd :
      1 * (n : ℝ) ≤ (4 * (n : ℝ) * (1 / p) ^ (2 : ℕ)) * (n : ℝ) := by
    calc
      1 * (n : ℝ) = (n : ℝ) := one_mul _
      _ ≤ 4 * ((n : ℝ) * (1 / p)) ^ (2 : ℕ) := by
        rw [hRatio]
        exact hBound
      _ = _ := by ring
  have hSquare : 1 ≤ 4 * (n : ℝ) * (1 / p) ^ (2 : ℕ) :=
    (mul_le_mul_iff_left₀ hnR).mp hProd
  have hpOne : 1 ≤ p := by
    dsimp only [p]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hBasePos : 0 < (1 : ℝ) / p := div_pos (by norm_num) hp
  have hBaseLe : (1 : ℝ) / p ≤ 1 := by
    apply (div_le_iff₀ hp).2
    simpa only [one_mul] using hpOne
  have hExp : 1 + δ ≤ (2 : ℝ) := by linarith only [hδ]
  have hPower : (1 / p) ^ (2 : ℝ) ≤ (1 / p) ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_ge hBasePos hBaseLe hExp
  have hTwo : (1 / p) ^ (2 : ℝ) = (1 / p) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_natCast (1 / p) 2)
  change 1 ≤ 4 * (n : ℝ) * (1 / p) ^ (1 + δ)
  calc
    (1 : ℝ) ≤ 4 * (n : ℝ) * (1 / p) ^ (2 : ℕ) := hSquare
    _ = 4 * (n : ℝ) * (1 / p) ^ (2 : ℝ) := by rw [hTwo]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by positivity)

theorem L9 : ∀ (n : ℕ), max 1 (n / 1000000) < 6 → (n : ℝ) + 1 ≤ 6000000 := by
  intro n h
  have hdiv : n / 1000000 < 6 :=
    lt_of_le_of_lt (le_max_right 1 (n / 1000000)) h
  have hnat : n + 1 ≤ 6000000 := by omega
  exact_mod_cast hnat

theorem L10 : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ D : ℝ, 1 ≤ D ∧ ∀ (m n : ℕ), 0 < n → 2 ^ m * Erdos142.r 3 n = n → 1 ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) ∧ (max 1 (n / 1000000) < 6 → (n : ℝ) + 1 ≤ D * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) := by
  intro δ _ hδ
  refine ⟨24000000, by norm_num, ?_⟩
  intro m n hn hmn
  have hscaled :
      (6000000 : ℝ) ≤ 24000000 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by
    calc
      (6000000 : ℝ) = 6000000 * 1 := by ring
      _ ≤ 6000000 * (4 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) :=
        mul_le_mul_of_nonneg_left (L8 δ m n hδ hn hmn) (by norm_num)
      _ = 24000000 * (n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ) := by ring
  have hOne : (1 : ℝ) ≤ 6000000 := by norm_num
  exact ⟨hOne.trans hscaled, fun hsmall => (L9 n hsmall).trans hscaled⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H2 := by
  exact L10
