import OMAStatements.S_oeis_a353736
import Mathlib

namespace OMA.A353736Proof

open OMA.S_oeis_a353736

/-! ### Part 1: Word representation and bijection with `n`-digit integers -/

/-- Count of digit `d : Fin 10` in a word `w : Fin n → Fin 10`. -/
private def wCount {n : ℕ} (w : Fin n → Fin 10) (d : Fin 10) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => w i = d)).card

/-- Digit condition for all `n`-digit words (allowing leading zero):
odd digits have even count; even digits have count 0 or odd. -/
private def q27 {n : ℕ} (w : Fin n → Fin 10) : Prop :=
  ∀ d : Fin 10, if d.1 % 2 = 1 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)

/-- Digit condition for the `(n-1)`-digit tail after a leading digit `0`:
odd digits and digit `0` have even count; nonzero even digits have count 0 or odd. -/
private def q17 {n : ℕ} (w : Fin n → Fin 10) : Prop :=
  ∀ d : Fin 10,
    if d.1 % 2 = 1 ∨ d.1 = 0 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)

private instance {n : ℕ} (w : Fin n → Fin 10) : Decidable (q27 w) := by
  unfold q27; infer_instance

private instance {n : ℕ} (w : Fin n → Fin 10) : Decidable (q17 w) := by
  unfold q17; infer_instance

private def q18 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 10 => q27 w)).card

private def q6 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 10 => q17 w)).card

/-- Value of a little-endian base-10 word `w : Fin n → Fin 10`. -/
private def wordVal {n : ℕ} (w : Fin n → Fin 10) : ℕ :=
  ∑ i : Fin n, (w i).1 * 10 ^ i.1

private lemma q41 {n : ℕ} (w : Fin n → Fin 10) : wordVal w < 10 ^ n := by
  induction n with
  | zero => simp [wordVal]
  | succ n ih =>
    unfold wordVal
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, (w i.castSucc).1 * 10 ^ (i.castSucc).1 < 10 ^ n := ih (fun i => w i.castSucc)
    have h2 : (w (Fin.last n)).1 ≤ 9 := by have := (w (Fin.last n)).2; omega
    have h3 : (w (Fin.last n)).1 * 10 ^ n ≤ 9 * 10 ^ n := Nat.mul_le_mul_right _ h2
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    rw [pow_succ]
    omega

private lemma q28 {n : ℕ} (w : Fin n → Fin 10) :
    Nat.ofDigits 10 (List.ofFn (fun i : Fin n => (w i).1)) = wordVal w := by
  induction n with
  | zero => simp [wordVal]
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih (fun i => w i.succ)]
    unfold wordVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

private lemma q22 {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 10)
    (hlast : (w ⟨n - 1, by omega⟩).1 ≠ 0) :
    Nat.digits 10 (wordVal w) = List.ofFn (fun i : Fin n => (w i).1) := by
  rw [← q28 w]
  apply Nat.digits_ofDigits 10 (by omega)
  · intro l hl
    rw [List.mem_ofFn] at hl
    rcases hl with ⟨i, rfl⟩
    exact (w i).2
  · intro hne
    rw [List.getLast_eq_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]
    exact hlast

private lemma q39 {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 10)
    (hlast : (w ⟨n - 1, by omega⟩).1 ≠ 0) :
    0 < wordVal w := by
  have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  have hle : (w ⟨n - 1, by omega⟩).1 * 10 ^ (n - 1) ≤ wordVal w :=
    Finset.single_le_sum (f := fun i : Fin n => (w i).1 * 10 ^ i.1) (fun _ _ => Nat.zero_le _) hmem
  have hpos : 0 < (w ⟨n - 1, by omega⟩).1 * 10 ^ (n - 1) :=
    Nat.mul_pos (Nat.pos_of_ne_zero hlast) (by positivity)
  omega

private lemma q19 {n : ℕ} (w : Fin n → Fin 10) (d : Fin 10) :
    (List.ofFn (fun i : Fin n => (w i).1)).count d.1 = wCount w d := by
  induction n with
  | zero => simp [wCount]
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => w i.succ)]
    unfold wCount
    have hsplit : (Finset.univ.filter (fun i : Fin (n + 1) => w i = d)).card =
        (if w 0 = d then 1 else 0) +
        (Finset.univ.filter (fun i : Fin n => w i.succ = d)).card := by
      have h1 : (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) x
      rw [h1, Finset.filter_insert]
      have hnotmem : (0 : Fin (n + 1)) ∉ (Finset.univ.image Fin.succ).filter (fun i => w i = d) := by
        simp
      have hcard_img : ((Finset.univ.image Fin.succ).filter (fun i => w i = d)).card =
          (Finset.univ.filter (fun i : Fin n => w i.succ = d)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.succ_injective n)]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem hnotmem, hcard_img]; omega
      · rw [hcard_img]; omega
    rw [hsplit, add_comm]
    congr 1
    by_cases h0 : w 0 = d
    · subst h0; simp
    · have hne : (w 0).1 ≠ d.1 := fun h => h0 (Fin.ext h)
      simp [h0, hne, beq_false_of_ne]

/-- For `n >= 2`, `a353736 n + q6 (n - 1) = q18 n`. -/
private lemma q24 {n : ℕ} (hn : 2 ≤ n) :
    a353736 n + q6 (n - 1) = q18 n := by
  let S_all := Finset.univ.filter (fun w : Fin n → Fin 10 => q27 w)
  let S_nz := S_all.filter (fun w => (w ⟨n - 1, by omega⟩).1 ≠ 0)
  let S_z := S_all.filter (fun w => (w ⟨n - 1, by omega⟩).1 = 0)
  have hpart : S_nz.card + S_z.card = q18 n := by
    have hdisj : Disjoint S_nz S_z := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [S_nz, S_z, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    have hunion : S_nz ∪ S_z = S_all := by
      ext w
      simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  have hnz : S_nz.card = a353736 n := by
    unfold a353736
    refine Finset.card_bij (fun w _ => wordVal w) ?_ ?_ ?_
    · intro w hw
      simp only [S_nz, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_range]
      have hpos := q39 (by omega) w hw.2
      have hdig := q22 (by omega) w hw.2
      refine ⟨q41 w, ?_, ?_⟩
      · simp [digits10, Nat.ne_of_gt hpos, hdig]
      · intro d hd
        simp only [digits10, Nat.ne_of_gt hpos, ↓reduceIte, hdig]
        have hc := q19 w ⟨d, hd⟩
        simpa [hc] using hw.1 ⟨d, hd⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [S_nz, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h1 := q22 (by omega) w₁ hw₁.2
      have h2 := q22 (by omega) w₂ hw₂.2
      rw [heq] at h1
      have hfn : List.ofFn (fun i : Fin n => (w₁ i).1) = List.ofFn (fun i : Fin n => (w₂ i).1) :=
        h1.symm.trans h2
      funext i
      apply Fin.ext
      have := congrArg (fun l => l[i.1]?) hfn
      simpa using this
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hlt, hlen, hA⟩
      have hm0 : m ≠ 0 := by
        intro h0; subst h0; simp [digits10] at hlen; omega
      unfold IsA353007 at hA
      simp only [digits10, hm0, ↓reduceIte] at hlen hA
      let w : Fin n → Fin 10 := fun i =>
        ⟨(Nat.digits 10 m)[i.1]'(by omega),
          Nat.digits_lt_base (by omega) (List.getElem_mem _)⟩
      have hlast : (w ⟨n - 1, by omega⟩).1 ≠ 0 := by
        have hne : Nat.digits 10 m ≠ [] := by
          intro he; rw [he] at hlen; simp at hlen; omega
        have hgl := Nat.getLast_digit_ne_zero 10 hm0
        rw [List.getLast_eq_getElem] at hgl
        simpa [w, hlen] using hgl
      have hlist : List.ofFn (fun i : Fin n => (w i).1) = Nat.digits 10 m := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2; simp [w]
      have hval : wordVal w = m := by
        rw [← q28 w, hlist, Nat.ofDigits_digits]
      refine ⟨w, ?_, hval⟩
      simp only [S_nz, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hlast⟩
      intro d
      have hc := q19 w d
      rw [hlist] at hc
      simpa [← hc] using hA d.1 d.2
  have hz : S_z.card = q6 (n - 1) := by
    unfold q6
    let dropLast : (Fin n → Fin 10) → (Fin (n - 1) → Fin 10) :=
      fun w i => w ⟨i.1, by omega⟩
    let addZero : (Fin (n - 1) → Fin 10) → (Fin n → Fin 10) :=
      fun w' i => if h : i.1 < n - 1 then w' ⟨i.1, h⟩ else 0
    have hcnt_rel : ∀ w : Fin n → Fin 10, (w ⟨n - 1, by omega⟩).1 = 0 →
        ∀ d : Fin 10, wCount w d = wCount (dropLast w) d + if d.1 = 0 then 1 else 0 := by
      intro w hw0 d
      unfold wCount
      have hlast_eq : w ⟨n - 1, by omega⟩ = 0 := Fin.ext hw0
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert ⟨n - 1, by omega⟩
            ((Finset.univ : Finset (Fin (n - 1))).image (fun i : Fin (n - 1) => ⟨i.1, by omega⟩)) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 < n - 1
        · exact Or.inr ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by have := x.2; dsimp; omega))
      rw [huniv, Finset.filter_insert]
      have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉
          ((Finset.univ : Finset (Fin (n - 1))).image (fun i : Fin (n - 1) => (⟨i.1, by omega⟩ : Fin n))).filter
            (fun i => w i = d) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _
        have := congrArg Fin.val hi
        dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (n - 1) => (⟨i.1, by omega⟩ : Fin n)) := by
        intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hcard_img :
          (((Finset.univ : Finset (Fin (n - 1))).image (fun i : Fin (n - 1) => (⟨i.1, by omega⟩ : Fin n))).filter
            (fun i => w i = d)).card =
          (Finset.univ.filter (fun i : Fin (n - 1) => dropLast w i = d)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      by_cases hd0 : d.1 = 0
      · have hd_eq : d = 0 := Fin.ext hd0
        rw [if_pos (by rw [hlast_eq, hd_eq]), if_pos hd0, Finset.card_insert_of_notMem hnotmem,
          hcard_img]
      · have hd_ne : (0 : Fin 10) ≠ d := fun h => hd0 (congrArg Fin.val h).symm
        rw [if_neg (by rw [hlast_eq]; exact hd_ne), if_neg hd0, hcard_img, add_zero]
    refine Finset.card_bij (fun w _ => dropLast w) ?_ ?_ ?_
    · intro w hw
      simp only [S_z, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro d
      have hcr := hcnt_rel w hw.2 d
      have hwd := hw.1 d
      by_cases hd0 : d.1 = 0
      · rw [if_pos (Or.inr hd0)]
        rw [if_neg (by omega)] at hwd
        rw [if_pos hd0] at hcr
        rcases hwd with h0 | hodd
        · omega
        · rcases hodd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
      · by_cases hodd : d.1 % 2 = 1
        · rw [if_pos (Or.inl hodd)]
          rw [if_pos hodd] at hwd
          rw [if_neg hd0, add_zero] at hcr
          rwa [← hcr]
        · rw [if_neg (by tauto)]
          rw [if_neg hodd] at hwd
          rw [if_neg hd0, add_zero] at hcr
          rwa [← hcr]
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [S_z, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      funext i
      by_cases hi : i.1 < n - 1
      · exact congrFun heq ⟨i.1, hi⟩
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
        rw [hi_eq]
        exact Fin.ext (hw₁.2.trans hw₂.2.symm)
    · intro w' hw'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      refine ⟨addZero w', ?_, ?_⟩
      · simp only [S_z, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast0 : (addZero w' ⟨n - 1, by omega⟩).1 = 0 := by simp [addZero]
        have hdrop : dropLast (addZero w') = w' := by
          funext i; simp [dropLast, addZero, i.2]
        refine ⟨?_, hlast0⟩
        intro d
        have hcr := hcnt_rel (addZero w') hlast0 d
        rw [hdrop] at hcr
        have hwd := hw' d
        by_cases hd0 : d.1 = 0
        · rw [if_neg (by omega)]
          rw [if_pos (Or.inr hd0)] at hwd
          rw [if_pos hd0] at hcr
          rcases hwd with ⟨k, hk⟩
          exact Or.inr ⟨k, by omega⟩
        · by_cases hodd : d.1 % 2 = 1
          · rw [if_pos hodd]
            rw [if_pos (Or.inl hodd)] at hwd
            rw [if_neg hd0, add_zero] at hcr
            rwa [hcr]
          · rw [if_neg hodd]
            rw [if_neg (by tauto)] at hwd
            rw [if_neg hd0, add_zero] at hcr
            rwa [hcr]
      · funext i; simp [dropLast, addZero, i.2]
  rw [← hnz, ← hz, hpart]

/-! ### Part 2: Exact finite exponential-sum identities via character expansion -/

/-- State value `valOf : Fin 3 → ℝ`: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
private def valOf : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

/-- Factor weight for an even-count digit (`cosh` = `(1^c + (-1)^c) / 2`, scaled by 2):
`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`. -/
private def wtEven : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Factor weight for a `0`-or-odd-count digit (`1_{c=0} + (1^c - (-1)^c) / 2`, scaled by 2):
`0 ↦ 2`, `1 ↦ 1`, `2 ↦ -1`. -/
private def q2 : Fin 3 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

private lemma q12 (c : ℕ) :
    ∑ t : Fin 3, wtEven t * (valOf t) ^ c = if Even c then 2 else 0 := by
  rw [Fin.sum_univ_three]
  simp only [wtEven, valOf, zero_mul, zero_add, one_mul, one_pow]
  rcases Nat.even_or_odd c with hc | hc
  · rw [if_pos hc, hc.neg_one_pow]; norm_num
  · rw [if_neg (Nat.not_even_iff_odd.mpr hc), hc.neg_one_pow]; norm_num

private lemma q7 (c : ℕ) :
    ∑ t : Fin 3, q2 t * (valOf t) ^ c = if c = 0 ∨ Odd c then 2 else 0 := by
  rw [Fin.sum_univ_three]
  simp only [q2, valOf, one_mul, one_pow]
  cases c with
  | zero => simp
  | succ c =>
    rw [zero_pow (Nat.succ_ne_zero c), mul_zero, zero_add]
    rcases Nat.even_or_odd (c + 1) with hc | hc
    · rw [if_neg (by simp [Nat.not_odd_iff_even.mpr hc]), hc.neg_one_pow]; norm_num
    · rw [if_pos (Or.inr hc), hc.neg_one_pow]; norm_num

private def weightB (ε : Fin 10 → Fin 3) : ℝ :=
  ∏ d : Fin 10, if d.1 % 2 = 1 then wtEven (ε d) else q2 (ε d)

private def weightG (ε : Fin 10 → Fin 3) : ℝ :=
  ∏ d : Fin 10, if d.1 % 2 = 1 ∨ d.1 = 0 then wtEven (ε d) else q2 (ε d)

private def sumVal (ε : Fin 10 → Fin 3) : ℝ :=
  ∑ d : Fin 10, valOf (ε d)

private lemma q8 {n : ℕ} (w : Fin n → Fin 10) (f : Fin 10 → ℝ) :
    ∏ i : Fin n, f (w i) = ∏ d : Fin 10, (f d) ^ (wCount w d) := by
  have hpart := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := w) (fun _ _ => Finset.mem_univ _) (fun i => f (w i))
  rw [← hpart]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  rfl

private lemma q21 (n : ℕ) :
    (1024 : ℝ) * (q18 n : ℝ) = ∑ ε : Fin 10 → Fin 3, weightB ε * (sumVal ε) ^ n := by
  have h1 : ∀ w : Fin n → Fin 10,
      (if q27 w then (1024 : ℝ) else 0) =
      ∑ ε : Fin 10 → Fin 3, weightB ε * ∏ i : Fin n, valOf (ε (w i)) := by
    intro w
    have hprod : ∑ ε : Fin 10 → Fin 3, weightB ε * ∏ i : Fin n, valOf (ε (w i)) =
        ∏ d : Fin 10, ∑ t : Fin 3,
          (if d.1 % 2 = 1 then wtEven t else q2 t) * (valOf t) ^ (wCount w d) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [q8 w (fun d => valOf (ε d)), weightB, ← Finset.prod_mul_distrib]
    rw [hprod]
    have hterm : ∀ d : Fin 10,
        ∑ t : Fin 3, (if d.1 % 2 = 1 then wtEven t else q2 t) * (valOf t) ^ (wCount w d) =
        if (if d.1 % 2 = 1 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)) then 2 else 0 := by
      intro d
      by_cases hodd : d.1 % 2 = 1
      · simp only [hodd, ↓reduceIte]
        exact q12 (wCount w d)
      · simp only [hodd, ↓reduceIte]
        exact q7 (wCount w d)
    simp_rw [hterm]
    by_cases hv : q27 w
    · rw [if_pos hv]
      have hall : ∀ d : Fin 10,
          (if (if d.1 % 2 = 1 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)) then (2 : ℝ) else 0) = 2 := by
        intro d; exact if_pos (hv d)
      simp_rw [hall]
      norm_num
    · rw [if_neg hv]
      unfold q27 at hv
      push Not at hv
      rcases hv with ⟨d₀, hd₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (if_neg hd₀)).symm
  have hsum : (1024 : ℝ) * (q18 n : ℝ) = ∑ w : Fin n → Fin 10, if q27 w then (1024 : ℝ) else 0 := by
    unfold q18
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sumVal, Fintype.sum_pow]

private lemma q16 (n : ℕ) :
    (1024 : ℝ) * (q6 n : ℝ) = ∑ ε : Fin 10 → Fin 3, weightG ε * (sumVal ε) ^ n := by
  have h1 : ∀ w : Fin n → Fin 10,
      (if q17 w then (1024 : ℝ) else 0) =
      ∑ ε : Fin 10 → Fin 3, weightG ε * ∏ i : Fin n, valOf (ε (w i)) := by
    intro w
    have hprod : ∑ ε : Fin 10 → Fin 3, weightG ε * ∏ i : Fin n, valOf (ε (w i)) =
        ∏ d : Fin 10, ∑ t : Fin 3,
          (if d.1 % 2 = 1 ∨ d.1 = 0 then wtEven t else q2 t) * (valOf t) ^ (wCount w d) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [q8 w (fun d => valOf (ε d)), weightG, ← Finset.prod_mul_distrib]
    rw [hprod]
    have hterm : ∀ d : Fin 10,
        ∑ t : Fin 3, (if d.1 % 2 = 1 ∨ d.1 = 0 then wtEven t else q2 t) * (valOf t) ^ (wCount w d) =
        if (if d.1 % 2 = 1 ∨ d.1 = 0 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)) then 2 else 0 := by
      intro d
      by_cases hcond : d.1 % 2 = 1 ∨ d.1 = 0
      · simp only [hcond, ↓reduceIte]
        exact q12 (wCount w d)
      · simp only [hcond, ↓reduceIte]
        exact q7 (wCount w d)
    simp_rw [hterm]
    by_cases hv : q17 w
    · rw [if_pos hv]
      have hall : ∀ d : Fin 10,
          (if (if d.1 % 2 = 1 ∨ d.1 = 0 then Even (wCount w d) else wCount w d = 0 ∨ Odd (wCount w d)) then (2 : ℝ) else 0) = 2 := by
        intro d; exact if_pos (hv d)
      simp_rw [hall]
      norm_num
    · rw [if_neg hv]
      unfold q17 at hv
      push Not at hv
      rcases hv with ⟨d₀, hd₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (if_neg hd₀)).symm
  have hsum : (1024 : ℝ) * (q6 n : ℝ) = ∑ w : Fin n → Fin 10, if q17 w then (1024 : ℝ) else 0 := by
    unfold q6
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sumVal, Fintype.sum_pow]

/-! ### Part 3: Analyzing the dominant eigenvalues `±10` and `±9` -/

private def q3 : Fin 10 → Fin 3 := fun _ => 1
private def q1 : Fin 10 → Fin 3 := fun _ => 2

private lemma valOf_abs_le_one (t : Fin 3) : |valOf t| ≤ 1 := by
  fin_cases t <;> simp [valOf]

private lemma q23 (t : Fin 3) : valOf t ≤ 1 := by
  fin_cases t <;> simp [valOf]

private lemma q9 (t : Fin 3) : -1 ≤ valOf t := by
  fin_cases t <;> simp [valOf]

private lemma q5 : sumVal q3 = 10 := by
  simp [sumVal, q3, valOf]

private lemma q4 : sumVal q1 = -10 := by
  simp [sumVal, q1, valOf]

private lemma q25 : weightB q3 = 1 := by
  unfold weightB q3
  refine Finset.prod_eq_one fun d _ => ?_
  split_ifs <;> rfl

private lemma q14 : weightB q1 = -1 := by
  unfold weightB q1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_one]
  norm_num [wtEven, q2]

private lemma q26 : weightG q3 = 1 := by
  unfold weightG q3
  refine Finset.prod_eq_one fun d _ => ?_
  split_ifs <;> rfl

private lemma q15 : weightG q1 = 1 := by
  unfold weightG q1
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_one]
  norm_num [wtEven, q2]

private lemma q34 (ε : Fin 10 → Fin 3) : sumVal ε = 10 ↔ ε = q3 := by
  constructor
  · intro h
    funext d
    by_contra hne
    have hlt : valOf (ε d) ≤ 0 := by
      rcases hε : ε d with ⟨v, hv⟩
      interval_cases v
      · simp [valOf]
      · exact absurd hε hne
      · simp [valOf]
    have hsum : sumVal ε = valOf (ε d) + ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      unfold sumVal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : ∑ x ∈ Finset.univ.erase d, valOf (ε x) ≤ 9 := by
      calc ∑ x ∈ Finset.univ.erase d, valOf (ε x)
          ≤ ∑ _x ∈ Finset.univ.erase d, (1 : ℝ) := Finset.sum_le_sum fun x _ => q23 (ε x)
        _ = 9 := by simp
    linarith
  · rintro rfl; exact q5

private lemma q30 (ε : Fin 10 → Fin 3) : sumVal ε = -10 ↔ ε = q1 := by
  constructor
  · intro h
    funext d
    by_contra hne
    have hgt : 0 ≤ valOf (ε d) := by
      rcases hε : ε d with ⟨v, hv⟩
      interval_cases v
      · simp [valOf]
      · simp [valOf]
      · exact absurd hε hne
    have hsum : sumVal ε = valOf (ε d) + ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      unfold sumVal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : -9 ≤ ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      calc (-9 : ℝ) = ∑ _x ∈ Finset.univ.erase d, (-1 : ℝ) := by simp
        _ ≤ ∑ x ∈ Finset.univ.erase d, valOf (ε x) :=
            Finset.sum_le_sum fun x _ => q9 (ε x)
    linarith
  · rintro rfl; exact q4

private lemma q13 {ε : Fin 10 → Fin 3} (h1 : ε ≠ q3) (h2 : ε ≠ q1) :
    |sumVal ε| ≤ 9 := by
  have hle : sumVal ε ≤ 9 := by
    have hne : ∃ d : Fin 10, ε d ≠ 1 := by
      by_contra hall; push Not at hall; exact h1 (funext hall)
    rcases hne with ⟨d, hd⟩
    have hle0 : valOf (ε d) ≤ 0 := by
      rcases hε : ε d with ⟨v, hv⟩
      interval_cases v
      · simp [valOf]
      · exact absurd hε hd
      · simp [valOf]
    have hsum : sumVal ε = valOf (ε d) + ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      unfold sumVal; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : ∑ x ∈ Finset.univ.erase d, valOf (ε x) ≤ 9 := by
      calc ∑ x ∈ Finset.univ.erase d, valOf (ε x)
          ≤ ∑ _x ∈ Finset.univ.erase d, (1 : ℝ) := Finset.sum_le_sum fun x _ => q23 (ε x)
        _ = 9 := by simp
    linarith
  have hge : -9 ≤ sumVal ε := by
    have hne : ∃ d : Fin 10, ε d ≠ 2 := by
      by_contra hall; push Not at hall; exact h2 (funext hall)
    rcases hne with ⟨d, hd⟩
    have hge0 : 0 ≤ valOf (ε d) := by
      rcases hε : ε d with ⟨v, hv⟩
      interval_cases v
      · simp [valOf]
      · simp [valOf]
      · exact absurd hε hd
    have hsum : sumVal ε = valOf (ε d) + ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      unfold sumVal; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
    have hrest : -9 ≤ ∑ x ∈ Finset.univ.erase d, valOf (ε x) := by
      calc (-9 : ℝ) = ∑ _x ∈ Finset.univ.erase d, (-1 : ℝ) := by simp
        _ ≤ ∑ x ∈ Finset.univ.erase d, valOf (ε x) :=
            Finset.sum_le_sum fun x _ => q9 (ε x)
    linarith
  exact abs_le.mpr ⟨hge, hle⟩

/-- Single-zero tuples with `sumVal = +9` and `sumVal = -9`. -/
private def epsPos9 (d₀ : Fin 10) : Fin 10 → Fin 3 := fun d => if d = d₀ then 0 else 1
private def epsNeg9 (d₀ : Fin 10) : Fin 10 → Fin 3 := fun d => if d = d₀ then 0 else 2

private lemma q11 (d₀ : Fin 10) : sumVal (epsPos9 d₀) = 9 := by
  unfold sumVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
  simp only [epsPos9, ↓reduceIte]
  rw [show valOf 0 = 0 from rfl, zero_add]
  have h : ∑ x ∈ Finset.univ.erase d₀, valOf (if x = d₀ then 0 else 1) =
      ∑ _x ∈ Finset.univ.erase d₀, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.mem_erase.mp hx).1]; rfl
  rw [h]; simp

private lemma q10 (d₀ : Fin 10) : sumVal (epsNeg9 d₀) = -9 := by
  unfold sumVal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
  simp only [epsNeg9, ↓reduceIte]
  rw [show valOf 0 = 0 from rfl, zero_add]
  have h : ∑ x ∈ Finset.univ.erase d₀, valOf (if x = d₀ then 0 else 2) =
      ∑ _x ∈ Finset.univ.erase d₀, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.mem_erase.mp hx).1]; rfl
  rw [h]; simp

private lemma q32 (ε : Fin 10 → Fin 3) :
    sumVal ε = 9 ↔ ∃ d₀ : Fin 10, ε = epsPos9 d₀ := by
  constructor
  · intro h
    have hex : ∃ d₀ : Fin 10, ε d₀ ≠ 1 := by
      by_contra hall; push Not at hall
      have : sumVal ε = 10 := (q34 ε).mpr (funext hall)
      linarith
    rcases hex with ⟨d₀, hd₀⟩
    have h0 : ε d₀ = 0 := by
      rcases hv : ε d₀ with ⟨v, hlt⟩
      interval_cases v
      · rfl
      · exact absurd hv hd₀
      · exfalso
        have hsum : sumVal ε = valOf (ε d₀) + ∑ x ∈ Finset.univ.erase d₀, valOf (ε x) := by
          unfold sumVal; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
        have hrest : ∑ x ∈ Finset.univ.erase d₀, valOf (ε x) ≤ 9 := by
          calc ∑ x ∈ Finset.univ.erase d₀, valOf (ε x)
              ≤ ∑ _x ∈ Finset.univ.erase d₀, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => q23 (ε x)
            _ = 9 := by simp
        rw [hv, show valOf ⟨2, hlt⟩ = -1 from rfl] at hsum; linarith
    refine ⟨d₀, funext fun x => ?_⟩
    by_cases hx : x = d₀
    · subst hx; simp [epsPos9, h0]
    · simp only [epsPos9, if_neg hx]
      by_contra hx1
      have hxle : valOf (ε x) ≤ 0 := by
        rcases hεx : ε x with ⟨v, hlt⟩
        interval_cases v
        · simp [valOf]
        · exact absurd hεx hx1
        · simp [valOf]
      have hsum : sumVal ε = valOf (ε d₀) + (valOf (ε x) +
          ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y)) := by
        unfold sumVal
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]
      have hrest : ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y) ≤ 8 := by
        calc ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y)
            ≤ ∑ _y ∈ (Finset.univ.erase d₀).erase x, (1 : ℝ) :=
              Finset.sum_le_sum fun y _ => q23 (ε y)
          _ = 8 := by simp [Finset.card_erase_of_mem, hx]
      rw [h0, show valOf 0 = 0 from rfl] at hsum; linarith
  · rintro ⟨d₀, rfl⟩; exact q11 d₀

private lemma q29 (ε : Fin 10 → Fin 3) :
    sumVal ε = -9 ↔ ∃ d₀ : Fin 10, ε = epsNeg9 d₀ := by
  constructor
  · intro h
    have hex : ∃ d₀ : Fin 10, ε d₀ ≠ 2 := by
      by_contra hall; push Not at hall
      have : sumVal ε = -10 := (q30 ε).mpr (funext hall)
      linarith
    rcases hex with ⟨d₀, hd₀⟩
    have h0 : ε d₀ = 0 := by
      rcases hv : ε d₀ with ⟨v, hlt⟩
      interval_cases v
      · rfl
      · exfalso
        have hsum : sumVal ε = valOf (ε d₀) + ∑ x ∈ Finset.univ.erase d₀, valOf (ε x) := by
          unfold sumVal; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
        have hrest : -9 ≤ ∑ x ∈ Finset.univ.erase d₀, valOf (ε x) := by
          calc (-9 : ℝ) = ∑ _x ∈ Finset.univ.erase d₀, (-1 : ℝ) := by simp
            _ ≤ ∑ x ∈ Finset.univ.erase d₀, valOf (ε x) :=
                Finset.sum_le_sum fun x _ => q9 (ε x)
        rw [hv, show valOf ⟨1, hlt⟩ = 1 from rfl] at hsum; linarith
      · exact absurd hv hd₀
    refine ⟨d₀, funext fun x => ?_⟩
    by_cases hx : x = d₀
    · subst hx; simp [epsNeg9, h0]
    · simp only [epsNeg9, if_neg hx]
      by_contra hx2
      have hxge : 0 ≤ valOf (ε x) := by
        rcases hεx : ε x with ⟨v, hlt⟩
        interval_cases v
        · simp [valOf]
        · simp [valOf]
        · exact absurd hεx hx2
      have hsum : sumVal ε = valOf (ε d₀) + (valOf (ε x) +
          ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y)) := by
        unfold sumVal
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]
      have hrest : -8 ≤ ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y) := by
        calc (-8 : ℝ) = ∑ _y ∈ (Finset.univ.erase d₀).erase x, (-1 : ℝ) := by
              simp [Finset.card_erase_of_mem, hx]
          _ ≤ ∑ y ∈ (Finset.univ.erase d₀).erase x, valOf (ε y) :=
              Finset.sum_le_sum fun y _ => q9 (ε y)
      rw [h0, show valOf 0 = 0 from rfl] at hsum; linarith
  · rintro ⟨d₀, rfl⟩; exact q10 d₀

private lemma q40 (ε : Fin 10 → Fin 3) : ∃ z : ℤ, sumVal ε = (z : ℝ) := by
  have h1 : ∀ t : Fin 3, ∃ z : ℤ, valOf t = (z : ℝ) := by
    intro t; fin_cases t
    · exact ⟨0, by simp [valOf]⟩
    · exact ⟨1, by simp [valOf]⟩
    · exact ⟨-1, by simp [valOf]⟩
  choose f hf using fun d : Fin 10 => h1 (ε d)
  refine ⟨∑ d : Fin 10, f d, ?_⟩
  simp only [sumVal, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ => hf d

private lemma q20 {ε : Fin 10 → Fin 3}
    (h1 : ε ≠ q3) (h2 : ε ≠ q1)
    (h3 : ∀ d₀, ε ≠ epsPos9 d₀) (h4 : ∀ d₀, ε ≠ epsNeg9 d₀) :
    |sumVal ε| ≤ 8 := by
  have h9 := q13 h1 h2
  have hne9 : sumVal ε ≠ 9 := fun h => by
    rcases (q32 ε).mp h with ⟨d₀, hd₀⟩
    exact h3 d₀ hd₀
  have hne_9 : sumVal ε ≠ -9 := fun h => by
    rcases (q29 ε).mp h with ⟨d₀, hd₀⟩
    exact h4 d₀ hd₀
  rcases q40 ε with ⟨z, hz⟩
  rw [hz] at h9 hne9 hne_9 ⊢
  have hz9 : |z| ≤ 9 := by exact_mod_cast h9
  have hzne9 : z ≠ 9 := by intro h; subst h; exact hne9 (by norm_num)
  have hzne_9 : z ≠ -9 := by intro h; subst h; exact hne_9 (by norm_num)
  have hz8 : |z| ≤ 8 := by
    rw [abs_le] at hz9 ⊢; omega
  exact_mod_cast hz8

private lemma q36 (d₀ : Fin 10) :
    weightB (epsPos9 d₀) = if d₀.1 % 2 = 1 then 0 else 2 := by
  unfold weightB
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
  have hrest : ∏ d ∈ Finset.univ.erase d₀,
      (if d.1 % 2 = 1 then wtEven (epsPos9 d₀ d) else q2 (epsPos9 d₀ d)) = 1 := by
    refine Finset.prod_eq_one fun d hd => ?_
    simp only [epsPos9, if_neg (Finset.mem_erase.mp hd).1]
    split_ifs <;> rfl
  rw [hrest, mul_one]
  simp only [epsPos9, ↓reduceIte]
  split_ifs <;> rfl

private lemma q35 (d₀ : Fin 10) :
    weightB (epsNeg9 d₀) = if d₀.1 % 2 = 1 then 0 else 2 := by
  set P : ℝ := ∏ d ∈ Finset.univ.erase d₀,
    (if d.1 % 2 = 1 then wtEven (epsNeg9 d₀ d) else q2 (epsNeg9 d₀ d))
  have hall : weightB q1 = (if d₀.1 % 2 = 1 then wtEven 2 else q2 2) * P := by
    unfold weightB
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
    congr 1
    refine Finset.prod_congr rfl fun d hd => ?_
    simp only [epsNeg9, q1, if_neg (Finset.mem_erase.mp hd).1]
  rw [q14] at hall
  have hcur : weightB (epsNeg9 d₀) = (if d₀.1 % 2 = 1 then wtEven 0 else q2 0) * P := by
    unfold weightB
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
    have h0 : epsNeg9 d₀ d₀ = 0 := by simp [epsNeg9]
    rw [h0]
  rw [hcur]
  by_cases hodd : d₀.1 % 2 = 1
  · rw [if_pos hodd, if_pos hodd]; simp [wtEven]
  · rw [if_neg hodd] at hall
    rw [if_neg hodd, if_neg hodd]
    rw [show q2 2 = -1 from rfl] at hall
    rw [show q2 0 = 2 from rfl]
    linarith

private lemma q38 (d₀ : Fin 10) :
    weightG (epsPos9 d₀) = if d₀.1 % 2 = 1 ∨ d₀.1 = 0 then 0 else 2 := by
  unfold weightG
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
  have hrest : ∏ d ∈ Finset.univ.erase d₀,
      (if d.1 % 2 = 1 ∨ d.1 = 0 then wtEven (epsPos9 d₀ d) else q2 (epsPos9 d₀ d)) = 1 := by
    refine Finset.prod_eq_one fun d hd => ?_
    simp only [epsPos9, if_neg (Finset.mem_erase.mp hd).1]
    split_ifs <;> rfl
  rw [hrest, mul_one]
  simp only [epsPos9, ↓reduceIte]
  split_ifs <;> rfl

private lemma q37 (d₀ : Fin 10) :
    weightG (epsNeg9 d₀) = if d₀.1 % 2 = 1 ∨ d₀.1 = 0 then 0 else -2 := by
  set P : ℝ := ∏ d ∈ Finset.univ.erase d₀,
    (if d.1 % 2 = 1 ∨ d.1 = 0 then wtEven (epsNeg9 d₀ d) else q2 (epsNeg9 d₀ d))
  have hall : weightG q1 = (if d₀.1 % 2 = 1 ∨ d₀.1 = 0 then wtEven 2 else q2 2) * P := by
    unfold weightG
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
    congr 1
    refine Finset.prod_congr rfl fun d hd => ?_
    simp only [epsNeg9, q1, if_neg (Finset.mem_erase.mp hd).1]
  rw [q15] at hall
  have hcur : weightG (epsNeg9 d₀) = (if d₀.1 % 2 = 1 ∨ d₀.1 = 0 then wtEven 0 else q2 0) * P := by
    unfold weightG
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d₀)]
    have h0 : epsNeg9 d₀ d₀ = 0 := by simp [epsNeg9]
    rw [h0]
  rw [hcur]
  by_cases hcond : d₀.1 % 2 = 1 ∨ d₀.1 = 0
  · rw [if_pos hcond, if_pos hcond]; simp [wtEven]
  · rw [if_neg hcond] at hall
    rw [if_neg hcond, if_neg hcond]
    rw [show q2 2 = -1 from rfl] at hall
    rw [show q2 0 = 2 from rfl]
    linarith

/-! ### Part 4: Limits of scaled odd and even subsequences -/

private lemma q33 :
    Filter.Tendsto (fun n : ℕ => (1024 : ℝ) * (a353736 (2 * n + 1) : ℝ) / (10 : ℝ) ^ (2 * n + 1))
      Filter.atTop (nhds (9 / 5)) := by
  -- Express for n >= 1 using q18 (2n+1) - q6 (2n)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1024 : ℝ) * (a353736 (2 * n + 1) : ℝ) / (10 : ℝ) ^ (2 * n + 1) =
      (∑ ε : Fin 10 → Fin 3, weightB ε * (sumVal ε / 10) ^ (2 * n + 1)) -
      (1 / 10) * (∑ ε : Fin 10 → Fin 3, weightG ε * (sumVal ε / 10) ^ (2 * n)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hrel := q24 (n := 2 * n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrel
    have hcast : (1024 : ℝ) * (a353736 (2 * n + 1) : ℝ) =
        (1024 : ℝ) * (q18 (2 * n + 1) : ℝ) - (1024 : ℝ) * (q6 (2 * n) : ℝ) := by
      have : (a353736 (2 * n + 1) : ℝ) + (q6 (2 * n) : ℝ) = (q18 (2 * n + 1) : ℝ) := by
        exact_mod_cast hrel
      linarith
    rw [hcast, q21, q16, sub_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ => ?_
      rw [div_pow, mul_div_assoc]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [pow_succ, div_pow]
      ring
  rw [Filter.tendsto_congr' hev]
  have hB : Filter.Tendsto
      (fun n : ℕ => ∑ ε : Fin 10 → Fin 3, weightB ε * (sumVal ε / 10) ^ (2 * n + 1))
      Filter.atTop (nhds 2) := by
    have hlim : ∀ ε : Fin 10 → Fin 3,
        Filter.Tendsto (fun n : ℕ => weightB ε * (sumVal ε / 10) ^ (2 * n + 1))
          Filter.atTop (nhds (if ε = q3 then 1 else if ε = q1 then 1 else 0)) := by
      intro ε
      by_cases h1 : ε = q3
      · subst h1
        simp only [↓reduceIte, q25, q5, div_self (by norm_num : (10 : ℝ) ≠ 0),
          one_pow, mul_one]
        exact tendsto_const_nhds
      · by_cases h2 : ε = q1
        · subst h2
          simp only [h1, ↓reduceIte, q14, q4]
          have hval : ∀ n : ℕ, (-1 : ℝ) * ((-10 : ℝ) / 10) ^ (2 * n + 1) = 1 := by
            intro n
            rw [show (-10 : ℝ) / 10 = -1 by norm_num, (Odd.neg_one_pow ⟨n, rfl⟩)]
            norm_num
          simp_rw [hval]
          exact tendsto_const_nhds
        · simp only [h1, h2, ↓reduceIte]
          have habs : |sumVal ε / 10| < 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            have := q13 h1 h2
            linarith
          have hpow : Filter.Tendsto (fun n : ℕ => (sumVal ε / 10) ^ (2 * n + 1))
              Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
              (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
          simpa using hpow.const_mul (weightB ε)
    have hsum := tendsto_finsetSum Finset.univ (fun ε _ => hlim ε)
    have hval : ∑ ε : Fin 10 → Fin 3, (if ε = q3 then (1 : ℝ) else if ε = q1 then 1 else 0) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q3)]
      have hne : q1 ≠ q3 := fun h => by
        have := congrFun h 0; simp [q1, q3] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q1⟩)]
      simp only [↓reduceIte, hne]
      have h0 : ∑ x ∈ (Finset.univ.erase q3).erase q1,
          (if x = q3 then (1 : ℝ) else if x = q1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx2 := (Finset.mem_erase.mp hx).1
        have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx1, hx2]
      rw [h0]; norm_num
    rwa [hval] at hsum
  have hG : Filter.Tendsto
      (fun n : ℕ => ∑ ε : Fin 10 → Fin 3, weightG ε * (sumVal ε / 10) ^ (2 * n))
      Filter.atTop (nhds 2) := by
    have hlim : ∀ ε : Fin 10 → Fin 3,
        Filter.Tendsto (fun n : ℕ => weightG ε * (sumVal ε / 10) ^ (2 * n))
          Filter.atTop (nhds (if ε = q3 then 1 else if ε = q1 then 1 else 0)) := by
      intro ε
      by_cases h1 : ε = q3
      · subst h1
        simp only [↓reduceIte, q26, q5, div_self (by norm_num : (10 : ℝ) ≠ 0),
          one_pow, mul_one]
        exact tendsto_const_nhds
      · by_cases h2 : ε = q1
        · subst h2
          simp only [h1, ↓reduceIte, q15, q4]
          have hval : ∀ n : ℕ, (1 : ℝ) * ((-10 : ℝ) / 10) ^ (2 * n) = 1 := by
            intro n
            rw [show (-10 : ℝ) / 10 = -1 by norm_num, (Even.neg_one_pow ⟨n, by omega⟩)]
            norm_num
          simp_rw [hval]
          exact tendsto_const_nhds
        · simp only [h1, h2, ↓reduceIte]
          have habs : |sumVal ε / 10| < 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
            have := q13 h1 h2
            linarith
          have hpow : Filter.Tendsto (fun n : ℕ => (sumVal ε / 10) ^ (2 * n))
              Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
              (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
          simpa using hpow.const_mul (weightG ε)
    have hsum := tendsto_finsetSum Finset.univ (fun ε _ => hlim ε)
    have hval : ∑ ε : Fin 10 → Fin 3, (if ε = q3 then (1 : ℝ) else if ε = q1 then 1 else 0) = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q3)]
      have hne : q1 ≠ q3 := fun h => by
        have := congrFun h 0; simp [q1, q3] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q1⟩)]
      simp only [↓reduceIte, hne]
      have h0 : ∑ x ∈ (Finset.univ.erase q3).erase q1,
          (if x = q3 then (1 : ℝ) else if x = q1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx2 := (Finset.mem_erase.mp hx).1
        have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx1, hx2]
      rw [h0]; norm_num
    rwa [hval] at hsum
  have hcomb := hB.sub (hG.const_mul (1 / 10 : ℝ))
  norm_num at hcomb
  exact hcomb

private lemma q31 :
    Filter.Tendsto (fun n : ℕ => (1024 : ℝ) * (a353736 (2 * n) : ℝ) / (9 : ℝ) ^ (2 * n))
      Filter.atTop (nhds (164 / 9)) := by
  let S_rest : Finset (Fin 10 → Fin 3) := (Finset.univ.erase q3).erase q1
  have hne10 : q1 ≠ q3 := fun h => by
    have := congrFun h 0; simp [q1, q3] at this
  have hcancelB : ∀ n : ℕ,
      ∑ ε : Fin 10 → Fin 3, weightB ε * (sumVal ε) ^ (2 * n) =
      ∑ ε ∈ S_rest, weightB ε * (sumVal ε) ^ (2 * n) := by
    intro n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q3),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ q1⟩)]
    rw [q25, q14, q5, q4]
    have hev : (-10 : ℝ) ^ (2 * n) = (10 : ℝ) ^ (2 * n) := by
      rw [show (-10 : ℝ) = (-1) * 10 by ring, mul_pow, (Even.neg_one_pow ⟨n, by omega⟩), one_mul]
    rw [hev]; ring
  have hcancelG : ∀ n : ℕ, 1 ≤ n →
      ∑ ε : Fin 10 → Fin 3, weightG ε * (sumVal ε) ^ (2 * n - 1) =
      ∑ ε ∈ S_rest, weightG ε * (sumVal ε) ^ (2 * n - 1) := by
    intro n hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q3),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ q1⟩)]
    rw [q26, q15, q5, q4]
    have hodd : (-10 : ℝ) ^ (2 * n - 1) = -((10 : ℝ) ^ (2 * n - 1)) := by
      rw [show (-10 : ℝ) = (-1) * 10 by ring, mul_pow,
        (Odd.neg_one_pow ⟨n - 1, by omega⟩)]; ring
    rw [hodd]; ring
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1024 : ℝ) * (a353736 (2 * n) : ℝ) / (9 : ℝ) ^ (2 * n) =
      (∑ ε ∈ S_rest, weightB ε * (sumVal ε / 9) ^ (2 * n)) -
      (1 / 9) * (∑ ε ∈ S_rest, weightG ε * (sumVal ε / 9) ^ (2 * n - 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hrel := q24 (n := 2 * n) (by omega)
    have hcast : (1024 : ℝ) * (a353736 (2 * n) : ℝ) =
        (1024 : ℝ) * (q18 (2 * n) : ℝ) - (1024 : ℝ) * (q6 (2 * n - 1) : ℝ) := by
      have : (a353736 (2 * n) : ℝ) + (q6 (2 * n - 1) : ℝ) = (q18 (2 * n) : ℝ) := by
        exact_mod_cast hrel
      linarith
    rw [hcast, q21, q16, hcancelB n, hcancelG n hn,
      sub_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun ε _ => ?_
      rw [div_pow, mul_div_assoc]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hpow : (9 : ℝ) ^ (2 * n) = 9 * (9 : ℝ) ^ (2 * n - 1) := by
        rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
      rw [hpow, div_pow]
      ring
  rw [Filter.tendsto_congr' hev]
  let S_pos9 : Finset (Fin 10 → Fin 3) := Finset.univ.image epsPos9
  let S_neg9 : Finset (Fin 10 → Fin 3) := Finset.univ.image epsNeg9
  have hinj_pos9 : Function.Injective epsPos9 := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp [epsPos9, hne] at this
  have hinj_neg9 : Function.Injective epsNeg9 := by
    intro a b hab
    by_contra hne
    have := congrFun hab a
    simp [epsNeg9, hne] at this
  have hdisj9 : Disjoint S_pos9 S_neg9 := by
    rw [Finset.disjoint_left]
    intro ε h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
    have hsum := congrArg sumVal hab
    rw [q11, q10] at hsum; norm_num at hsum
  have hsub9 : S_pos9 ∪ S_neg9 ⊆ S_rest := by
    intro ε hε
    simp only [S_rest, Finset.mem_erase, Finset.mem_univ, and_true]
    have hval : sumVal ε = 9 ∨ sumVal ε = -9 := by
      rcases Finset.mem_union.mp hε with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact Or.inl (q11 a)
      · rcases Finset.mem_image.mp h2 with ⟨a, _, rfl⟩; exact Or.inr (q10 a)
    refine ⟨fun h => by rw [h, q4] at hval; norm_num at hval,
            fun h => by rw [h, q5] at hval; norm_num at hval⟩
  have hB : Filter.Tendsto
      (fun n : ℕ => ∑ ε ∈ S_rest, weightB ε * (sumVal ε / 9) ^ (2 * n))
      Filter.atTop (nhds 20) := by
    have hlim : ∀ ε ∈ S_rest,
        Filter.Tendsto (fun n : ℕ => weightB ε * (sumVal ε / 9) ^ (2 * n))
          Filter.atTop (nhds (if ε ∈ S_pos9 ∪ S_neg9 then weightB ε else 0)) := by
      intro ε hε
      have hne2 := (Finset.mem_erase.mp hε).1
      have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hε).2).1
      by_cases h9 : ε ∈ S_pos9 ∪ S_neg9
      · rw [if_pos h9]
        rcases Finset.mem_union.mp h9 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨d₀, _, rfl⟩
          simp only [q11, div_self (by norm_num : (9 : ℝ) ≠ 0), one_pow, mul_one]
          exact tendsto_const_nhds
        · rcases Finset.mem_image.mp h2 with ⟨d₀, _, rfl⟩
          have hval : ∀ n : ℕ, weightB (epsNeg9 d₀) * (sumVal (epsNeg9 d₀) / 9) ^ (2 * n) =
              weightB (epsNeg9 d₀) := by
            intro n
            rw [q10, show (-9 : ℝ) / 9 = -1 by norm_num,
              (Even.neg_one_pow ⟨n, by omega⟩), mul_one]
          simp_rw [hval]
          exact tendsto_const_nhds
      · rw [if_neg h9]
        have h3 : ∀ d₀, ε ≠ epsPos9 d₀ := fun d₀ h => h9 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, h.symm⟩))
        have h4 : ∀ d₀, ε ≠ epsNeg9 d₀ := fun d₀ h => h9 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, h.symm⟩))
        have habs : |sumVal ε / 9| < 1 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
          have := q20 hne1 hne2 h3 h4
          linarith
        have hpow : Filter.Tendsto (fun n : ℕ => (sumVal ε / 9) ^ (2 * n)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
            (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
        simpa using hpow.const_mul (weightB ε)
    have hsum := tendsto_finsetSum S_rest hlim
    have hval : ∑ ε ∈ S_rest, (if ε ∈ S_pos9 ∪ S_neg9 then weightB ε else 0) = 20 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub9,
        Finset.sum_union hdisj9, Finset.sum_image (fun _ _ _ _ h => hinj_pos9 h),
        Finset.sum_image (fun _ _ _ _ h => hinj_neg9 h)]
      simp_rw [q36, q35]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num
    rwa [hval] at hsum
  have hG : Filter.Tendsto
      (fun n : ℕ => ∑ ε ∈ S_rest, weightG ε * (sumVal ε / 9) ^ (2 * n - 1))
      Filter.atTop (nhds 16) := by
    have hlim : ∀ ε ∈ S_rest,
        Filter.Tendsto (fun n : ℕ => weightG ε * (sumVal ε / 9) ^ (2 * n - 1))
          Filter.atTop (nhds (if ε ∈ S_pos9 then weightG ε else if ε ∈ S_neg9 then -weightG ε else 0)) := by
      intro ε hε
      have hne2 := (Finset.mem_erase.mp hε).1
      have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hε).2).1
      by_cases h1 : ε ∈ S_pos9
      · rw [if_pos h1]
        rcases Finset.mem_image.mp h1 with ⟨d₀, _, rfl⟩
        simp only [q11, div_self (by norm_num : (9 : ℝ) ≠ 0), one_pow, mul_one]
        exact tendsto_const_nhds
      · by_cases h2 : ε ∈ S_neg9
        · rw [if_neg h1, if_pos h2]
          rcases Finset.mem_image.mp h2 with ⟨d₀, _, rfl⟩
          have hev_neg : ∀ᶠ n : ℕ in Filter.atTop,
              weightG (epsNeg9 d₀) * (sumVal (epsNeg9 d₀) / 9) ^ (2 * n - 1) = -weightG (epsNeg9 d₀) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            rw [q10, show (-9 : ℝ) / 9 = -1 by norm_num,
              (Odd.neg_one_pow ⟨n - 1, by omega⟩)]; ring
          exact (tendsto_const_nhds).congr' (hev_neg.mono fun _ h => h.symm)
        · rw [if_neg h1, if_neg h2]
          have h3 : ∀ d₀, ε ≠ epsPos9 d₀ := fun d₀ h => h1 (Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, h.symm⟩)
          have h4 : ∀ d₀, ε ≠ epsNeg9 d₀ := fun d₀ h => h2 (Finset.mem_image.mpr ⟨d₀, Finset.mem_univ _, h.symm⟩)
          have habs : |sumVal ε / 9| < 1 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
            have := q20 hne1 hne2 h3 h4
            linarith
          have hpow : Filter.Tendsto (fun n : ℕ => (sumVal ε / 9) ^ (2 * n - 1)) Filter.atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
              (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩)
          simpa using hpow.const_mul (weightG ε)
    have hsum := tendsto_finsetSum S_rest hlim
    have hval : ∑ ε ∈ S_rest, (if ε ∈ S_pos9 then weightG ε else if ε ∈ S_neg9 then -weightG ε else 0) = 16 := by
      have hrew : ∑ ε ∈ S_rest, (if ε ∈ S_pos9 then weightG ε else if ε ∈ S_neg9 then -weightG ε else 0) =
          (∑ ε ∈ S_rest, if ε ∈ S_pos9 then weightG ε else 0) +
          (∑ ε ∈ S_rest, if ε ∈ S_neg9 then -weightG ε else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ε _ => ?_
        by_cases h1 : ε ∈ S_pos9
        · have h2 : ε ∉ S_neg9 := Finset.disjoint_left.mp hdisj9 h1
          simp [h1, h2]
        · by_cases h2 : ε ∈ S_neg9 <;> simp [h1, h2]
      rw [hrew, ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.subset_union_left.trans hsub9),
        Finset.inter_eq_right.mpr (Finset.subset_union_right.trans hsub9),
        Finset.sum_image (fun _ _ _ _ h => hinj_pos9 h),
        Finset.sum_image (fun _ _ _ _ h => hinj_neg9 h)]
      simp_rw [q38, q37]
      rw [Finset.sum_neg_distrib]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_one]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num
    rwa [hval] at hsum
  have hcomb := hB.sub (hG.const_mul (1 / 9 : ℝ))
  norm_num at hcomb
  exact hcomb

theorem solve :
    Filter.Tendsto (fun n : ℕ => (a353736 (2 * n + 1) : ℝ) / (a353736 (2 * n - 1) : ℝ))
      Filter.atTop (nhds 100) ∧
    Filter.Tendsto (fun n : ℕ => (a353736 (2 * n + 2) : ℝ) / (a353736 (2 * n) : ℝ))
      Filter.atTop (nhds 81) := by
  constructor
  · have hnum := q33
    have hden : Filter.Tendsto
        (fun n : ℕ => (1024 : ℝ) * (a353736 (2 * (n - 1) + 1) : ℝ) / (10 : ℝ) ^ (2 * (n - 1) + 1))
        Filter.atTop (nhds (9 / 5)) :=
      hnum.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun a ha => by omega⟩)
    have hdiv := (hnum.div hden (by norm_num)).mul_const (100 : ℝ)
    norm_num at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hidx : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    rw [hidx]
    have hpow : (10 : ℝ) ^ (2 * n + 1) = 100 * (10 : ℝ) ^ (2 * n - 1) := by
      rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]; ring
    rw [hpow]
    have hp0 : (10 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    field_simp [hp0]
  · have hden := q31
    have hnum : Filter.Tendsto
        (fun n : ℕ => (1024 : ℝ) * (a353736 (2 * (n + 1)) : ℝ) / (9 : ℝ) ^ (2 * (n + 1)))
        Filter.atTop (nhds (164 / 9)) :=
      hden.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hdiv := (hnum.div hden (by norm_num)).mul_const (81 : ℝ)
    norm_num at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hidx]
    have hpow : (9 : ℝ) ^ (2 * n + 2) = 81 * (9 : ℝ) ^ (2 * n) := by
      rw [pow_add]; ring
    rw [hpow]
    have hp0 : (9 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [hp0]

end OMA.A353736Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a353736.main :=
  OMA.A353736Proof.solve
