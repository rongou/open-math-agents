-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_252688

namespace OMA.P_mo_252688

open OMA.S_mo_252688

private lemma card_filter_le_of_imp {α : Type*} (m : Multiset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    (m.filter P).card ≤ (m.filter Q).card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.card_add]
    by_cases hp : P a
    · have hq : Q a := h a hp
      simp only [hp, hq, ↓reduceIte, Multiset.card_singleton]
      omega
    · by_cases hq : Q a
      · simp only [hp, hq, ↓reduceIte, Multiset.card_singleton, Multiset.card_zero]
        omega
      · simp only [hp, hq, ↓reduceIte, Multiset.card_zero]
        omega

private lemma conj_antitone {n : ℕ} (p : Nat.Partition n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    conj p j₂ ≤ conj p j₁ :=
  card_filter_le_of_imp p.parts _ _ (fun _ hx => le_trans h hx)

private lemma conj_le_card {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    conj p j ≤ p.parts.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

private lemma card_le_sum_of_pos (m : Multiset ℕ) (h : ∀ x ∈ m, 1 ≤ x) :
    m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ s.sum := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma card_parts_le {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h := card_le_sum_of_pos p.parts (fun _ hx => p.parts_pos hx)
  rw [p.parts_sum] at h
  exact h

private lemma conj_le_n {n : ℕ} (p : Nat.Partition n) (j : ℕ) : conj p j ≤ n :=
  le_trans (conj_le_card p j) (card_parts_le p)

private lemma conj_eq_zero_of_gt {n : ℕ} (p : Nat.Partition n) {j : ℕ} (hj : n < j) :
    conj p j = 0 := by
  unfold conj
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [Multiset.mem_filter] at hx
  have hle : x ≤ n := Nat.Partition.le_of_mem_parts hx.1
  omega

private lemma card_filter_ge_eq_count_add (m : Multiset ℕ) (j : ℕ) :
    (m.filter (fun x => j ≤ x)).card = m.count j + (m.filter (fun x => j + 1 ≤ x)).card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons, Multiset.card_add]
    by_cases h1 : j ≤ a
    · by_cases h2 : j = a
      · have h3 : ¬ (j + 1 ≤ a) := by omega
        rw [if_pos h1, if_pos h2, if_neg h3]
        simp only [Multiset.card_singleton, Multiset.card_zero]
        omega
      · have h3 : j + 1 ≤ a := by omega
        simp only [h1, h2, h3, ↓reduceIte, Multiset.card_singleton]
        omega
    · have h2 : ¬ (j = a) := by omega
      have h3 : ¬ (j + 1 ≤ a) := by omega
      simp only [h1, h2, h3, ↓reduceIte, Multiset.card_zero]
      omega

private lemma conj_eq_count_add_succ {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    conj p j = p.parts.count j + conj p (j + 1) :=
  card_filter_ge_eq_count_add p.parts j

private lemma partition_eq_of_conj_eq {n : ℕ} {p q : Nat.Partition n}
    (h : ∀ j, 1 ≤ j → conj p j = conj q j) : p = q := by
  apply Nat.Partition.ext
  rw [Multiset.ext]
  intro x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hp0 : 0 ∉ p.parts := fun h0 => (Nat.lt_irrefl 0) (p.parts_pos h0)
    have hq0 : 0 ∉ q.parts := fun h0 => (Nat.lt_irrefl 0) (q.parts_pos h0)
    rw [Multiset.count_eq_zero.mpr hp0, Multiset.count_eq_zero.mpr hq0]
  · have h1 := conj_eq_count_add_succ p x
    have h2 := conj_eq_count_add_succ q x
    have h3 := h x hx
    have h4 := h (x + 1) (by omega)
    omega

private lemma downward_Icc_le_card_iff {N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hanti : ∀ a b, 1 ≤ a → a ≤ b → b ≤ N → P b → P a)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    j ≤ ((Finset.Icc 1 N).filter P).card ↔ P j := by
  constructor
  · intro hle
    by_contra hnp
    have hsub : (Finset.Icc 1 N).filter P ⊆ Finset.Icc 1 (j - 1) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      refine ⟨ht.1.1, ?_⟩
      by_contra hgt
      have hjt : j ≤ t := by omega
      exact hnp (hanti j t hj1 hjt ht.1.2 ht.2)
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    omega
  · intro hpj
    have hsub : Finset.Icc 1 j ⊆ (Finset.Icc 1 N).filter P := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ht.1, le_trans ht.2 hjN⟩, hanti t j ht.1 ht.2 hjN hpj⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    omega

private lemma row_le_n {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  have h := Finset.card_filter_le (Finset.Icc 1 n) (fun j => i ≤ conj p j)
  simp only [Nat.card_Icc] at h
  omega

private lemma le_row_iff {n : ℕ} (p : Nat.Partition n) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    j ≤ row p i ↔ i ≤ conj p j := by
  by_cases hjn : j ≤ n
  · unfold row
    exact downward_Icc_le_card_iff (fun t => i ≤ conj p t)
      (fun a b _ hab _ hb => le_trans hb (conj_antitone p hab)) hj hjn
  · have hr : row p i ≤ n := row_le_n p i
    have hc : conj p j = 0 := conj_eq_zero_of_gt p (by omega)
    omega

private lemma row_antitone {n : ℕ} (p : Nat.Partition n) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    row p i₂ ≤ row p i₁ := by
  unfold row
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, le_trans h hj.2⟩

private lemma hook_pos {n : ℕ} (p : Nat.Partition n) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hjr : j ≤ row p i) : 0 < hook p i j := by
  have hic : i ≤ conj p j := (le_row_iff p hi hj).mp hjr
  unfold hook
  omega

private lemma sum_card_filter_ge (n : ℕ) (m : Multiset ℕ) (hm : ∀ x ∈ m, 1 ≤ x ∧ x ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (m.filter (fun x => j ≤ x)).card = m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := hm a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    have hsplit : ∀ j ∈ Finset.Icc 1 n,
        ((a ::ₘ s).filter (fun x => j ≤ x)).card =
          (if j ≤ a then 1 else 0) + (s.filter (fun x => j ≤ x)).card := by
      intro j _
      by_cases hja : j ≤ a
      · simp only [Multiset.filter_cons, hja, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
      · simp only [Multiset.filter_cons, hja, ↓reduceIte, Multiset.card_add, Multiset.card_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hs, Multiset.sum_cons]
    have ha_sum : ∑ j ∈ Finset.Icc 1 n, (if j ≤ a then 1 else 0) = a := by
      rw [Finset.sum_boole]
      have heq : (Finset.Icc 1 n).filter (fun j => j ≤ a) = Finset.Icc 1 a := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [heq]
      simp only [Nat.card_Icc, Nat.cast_id]
      omega
    rw [ha_sum]

private lemma sum_conj_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ j ∈ Finset.Icc 1 n, conj p j = n :=
  (sum_card_filter_ge n p.parts
    (fun _ hx => ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩)).trans p.parts_sum

private def IsShiftedDouble {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, k ≤ row p k → conj p k = row p k + 1

private instance {n : ℕ} : DecidablePred (@IsShiftedDouble n) := by
  intro p
  unfold IsShiftedDouble
  infer_instance

private lemma isShiftedDouble_apply {n : ℕ} {p : Nat.Partition n} (hp : IsShiftedDouble p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ row p k) : conj p k = row p k + 1 :=
  hp k (Finset.mem_Icc.mpr ⟨hk1, le_trans hkr (row_le_n p k)⟩) hkr

private lemma ratioProd_sq_of_isShiftedDouble {n : ℕ} {p : Nat.Partition n}
    (hp : IsShiftedDouble p) : ratioProd p ^ 2 = 1 := by
  unfold ratioProd
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j hj
  rw [Finset.mem_Icc] at hi hj
  have hpos : 0 < hook p i j := hook_pos p hi.1 hj.1 hj.2
  have hne : (hook p i j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  by_cases hji : j < i
  · have hic : i ≤ conj p j := (le_row_iff p hi.1 hj.1).mp hj.2
    have hjj : j ≤ row p j := (le_row_iff p hj.1 hj.1).mpr (by omega)
    have hcj : conj p j = row p j + 1 := isShiftedDouble_apply hp hj.1 hjj
    have hce : csp p i j = hook p i j := by
      unfold csp hook
      simp only [hji, ↓reduceIte]
      omega
    rw [hce, div_self hne, one_pow]
  · have hii : i ≤ row p i := by omega
    have hci : conj p i = row p i + 1 := isShiftedDouble_apply hp hi.1 hii
    have hce : csp p i j = -hook p i j := by
      unfold csp hook
      simp only [hji, ↓reduceIte]
      omega
    rw [hce, Int.cast_neg, neg_div, div_self hne]
    norm_num

private lemma ratioProd_eq_zero_of_zero_cell {n : ℕ} {p : Nat.Partition n} {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.parts.card) (hj1 : 1 ≤ j) (hj2 : j ≤ row p i)
    (hz : csp p i j = 0) : ratioProd p = 0 := by
  unfold ratioProd
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
  simp [hz]

private lemma ratioProd_eq_zero_of_not_isShiftedDouble {n : ℕ} {p : Nat.Partition n}
    (hp : ¬ IsShiftedDouble p) : ratioProd p = 0 := by
  unfold IsShiftedDouble at hp
  push Not at hp
  obtain ⟨k₀, hk₀_mem, hk₀_le, hk₀_ne⟩ := hp
  rw [Finset.mem_Icc] at hk₀_mem
  rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
  · let A := (Finset.Icc 1 n).filter (fun k => k ≤ row p k ∧ conj p k ≤ row p k)
    have hne : A.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk₀_mem, hk₀_le, by omega⟩⟩
    let k := A.max' hne
    have hk_mem : k ∈ A := Finset.max'_mem A hne
    have hk_max : ∀ x ∈ A, x ≤ k := fun x hx => Finset.le_max' A x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
    obtain ⟨⟨hk1, _⟩, hkr, hck_le⟩ := hk_mem
    have hk_le_ck : k ≤ conj p k := (le_row_iff p hk1 hk1).mp hkr
    have hck_ge1 : 1 ≤ conj p k := by omega
    have hck_le_card : conj p k ≤ p.parts.card := conj_le_card p k
    have hk_le_card : k ≤ p.parts.card := le_trans hk_le_ck hck_le_card
    have hk_le_cck : k ≤ conj p (conj p k) := (le_row_iff p hk1 hck_ge1).mp hck_le
    have hcck_eq : conj p (conj p k) = k := by
      by_contra hne_cck
      have hgt_cck : k + 1 ≤ conj p (conj p k) := by omega
      have hck_gt_k : k + 1 ≤ conj p k := by
        by_contra hle_k
        have heq_k : conj p k = k := by omega
        rw [heq_k] at hgt_cck
        omega
      have hck_le_r : conj p k ≤ row p (k + 1) :=
        (le_row_iff p (by omega) hck_ge1).mpr hgt_cck
      have hk1_le_r : k + 1 ≤ row p (k + 1) := le_trans hck_gt_k hck_le_r
      have hck1_le_r : conj p (k + 1) ≤ row p (k + 1) :=
        le_trans (conj_antitone p (by omega)) hck_le_r
      have hmem1 : k + 1 ∈ A := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, le_trans hk1_le_r (row_le_n p (k + 1))⟩, hk1_le_r, hck1_le_r⟩
      have := hk_max (k + 1) hmem1
      omega
    apply ratioProd_eq_zero_of_zero_cell hk1 hk_le_card hck_ge1 hck_le
    unfold csp
    have hnotlt : ¬ (conj p k < k) := by omega
    simp only [hnotlt, ↓reduceIte]
    omega
  · let B := (Finset.Icc 1 n).filter (fun k => k ≤ row p k ∧ row p k + 2 ≤ conj p k)
    have hne : B.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk₀_mem, hk₀_le, by omega⟩⟩
    let k := B.max' hne
    have hk_mem : k ∈ B := Finset.max'_mem B hne
    have hk_max : ∀ x ∈ B, x ≤ k := fun x hx => Finset.le_max' B x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
    obtain ⟨⟨hk1, _⟩, hkr, hck_ge⟩ := hk_mem
    let i := row p k + 2
    have hi1 : 1 ≤ i := by omega
    have hi_le_card : i ≤ p.parts.card := le_trans hck_ge (conj_le_card p k)
    have hk_le_ri : k ≤ row p i := (le_row_iff p hi1 hk1).mpr hck_ge
    have hri_eq : row p i = k := by
      by_contra hne_ri
      have hgt_ri : k + 1 ≤ row p i := by omega
      have hi_le_ck1 : i ≤ conj p (k + 1) := (le_row_iff p hi1 (by omega)).mp hgt_ri
      have hri_le_rk1 : row p i ≤ row p (k + 1) := row_antitone p (by omega)
      have hk1_le_rk1 : k + 1 ≤ row p (k + 1) := le_trans hgt_ri hri_le_rk1
      have hrk1_le_rk : row p (k + 1) ≤ row p k := row_antitone p (by omega)
      have hck1_ge : row p (k + 1) + 2 ≤ conj p (k + 1) := by omega
      have hmem1 : k + 1 ∈ B := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, le_trans hk1_le_rk1 (row_le_n p (k + 1))⟩, hk1_le_rk1, hck1_ge⟩
      have := hk_max (k + 1) hmem1
      omega
    apply ratioProd_eq_zero_of_zero_cell hi1 hi_le_card hk1 hk_le_ri
    unfold csp
    have hlt_ki : k < i := by omega
    simp only [hlt_ki, ↓reduceIte]
    omega

private lemma S_eq_card_isShiftedDouble (n : ℕ) :
    S n = (((Finset.univ : Finset (Nat.Partition n)).filter IsShiftedDouble).card : ℚ) := by
  unfold S
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : IsShiftedDouble p
  · simp [hp, ratioProd_sq_of_isShiftedDouble hp]
  · simp [hp, ratioProd_eq_zero_of_not_isShiftedDouble hp]

private def durfee {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => k ≤ row p k)).card

private lemma durfee_le_n {n : ℕ} (p : Nat.Partition n) : durfee p ≤ n := by
  unfold durfee
  have h := Finset.card_filter_le (Finset.Icc 1 n) (fun k => k ≤ row p k)
  simp only [Nat.card_Icc] at h
  omega

private lemma le_durfee_iff {n : ℕ} (p : Nat.Partition n) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ durfee p ↔ k ≤ row p k := by
  by_cases hkn : k ≤ n
  · unfold durfee
    exact downward_Icc_le_card_iff (fun t => t ≤ row p t)
      (fun a b _ hab _ hb => le_trans hab (le_trans hb (row_antitone p hab))) hk hkn
  · have hd : durfee p ≤ n := durfee_le_n p
    have hr : row p k ≤ n := row_le_n p k
    omega

private lemma sum_Icc_le_eq (n m : ℕ) (hm : m ≤ n) :
    ((Finset.Icc 1 n).filter (fun t => t ≤ m)).card = m := by
  have heq : (Finset.Icc 1 n).filter (fun t => t ≤ m) = Finset.Icc 1 m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [heq]
  simp only [Nat.card_Icc]
  omega

private lemma sum_Icc_between_eq (n a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ n) :
    ((Finset.Icc 1 n).filter (fun t => a ≤ t ∧ t ≤ b)).card = b + 1 - a := by
  by_cases hab : a ≤ b
  · have heq : (Finset.Icc 1 n).filter (fun t => a ≤ t ∧ t ≤ b) = Finset.Icc a b := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq]
    simp only [Nat.card_Icc]
  · have heq : (Finset.Icc 1 n).filter (fun t => a ≤ t ∧ t ≤ b) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [heq, Finset.card_empty]
    omega

private lemma card_filter_add_neg {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h : ∀ x ∈ s, (if P x then 1 else 0) + (if ¬ P x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : P x <;> simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one]

private lemma frobenius_sum_eq {n : ℕ} (p : Nat.Partition n) :
    ∑ k ∈ Finset.Icc 1 (durfee p), (row p k + 1 - k) +
      ∑ k ∈ Finset.Icc 1 (durfee p), (conj p k - k) = n := by
  let cells := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => c.2 ≤ row p c.1)
  have hcells_card : cells.card = n := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hinner : ∀ j ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 1 n, (if j ≤ row p i then 1 else 0) = conj p j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_boole]
      have hfilt : (Finset.Icc 1 n).filter (fun i => j ≤ row p i) =
          (Finset.Icc 1 n).filter (fun i => i ≤ conj p j) := by
        apply Finset.filter_congr
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact le_row_iff p hi.1 hj.1
      rw [hfilt, Nat.cast_id]
      exact sum_Icc_le_eq n (conj p j) (conj_le_n p j)
    rw [Finset.sum_congr rfl hinner, sum_conj_eq p]
  have hsplit : (cells.filter (fun c => c.1 ≤ c.2)).card +
      (cells.filter (fun c => ¬ (c.1 ≤ c.2))).card = cells.card :=
    card_filter_add_neg cells (fun c => c.1 ≤ c.2)
  have hupper : (cells.filter (fun c => c.1 ≤ c.2)).card =
      ∑ k ∈ Finset.Icc 1 (durfee p), (row p k + 1 - k) := by
    have hfilt : cells.filter (fun c => c.1 ≤ c.2) =
        (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => c.1 ≤ c.2 ∧ c.2 ≤ row p c.1) := by
      ext c
      simp only [cells, Finset.mem_filter]
      tauto
    rw [hfilt, Finset.card_filter, Finset.sum_product]
    have hinner : ∀ i ∈ Finset.Icc 1 n,
        ∑ j ∈ Finset.Icc 1 n, (if i ≤ j ∧ j ≤ row p i then 1 else 0) =
          if i ≤ durfee p then row p i + 1 - i else 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.sum_boole, Nat.cast_id]
      rw [sum_Icc_between_eq n i (row p i) hi.1 (row_le_n p i)]
      by_cases hid : i ≤ durfee p
      · simp [hid]
      · have hlt : row p i < i := by
          have := (le_durfee_iff p hi.1).not.mp hid
          omega
        simp [hid]
        omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hsub : (Finset.Icc 1 n).filter (fun i => i ≤ durfee p) = Finset.Icc 1 (durfee p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := durfee_le_n p
      omega
    rw [hsub]
  have hlower : (cells.filter (fun c => ¬ (c.1 ≤ c.2))).card =
      ∑ k ∈ Finset.Icc 1 (durfee p), (conj p k - k) := by
    have hfilt : cells.filter (fun c => ¬ (c.1 ≤ c.2)) =
        (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => c.2 + 1 ≤ c.1 ∧ c.1 ≤ conj p c.2) := by
      ext ⟨i, j⟩
      simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hjr⟩, hnot⟩
        exact ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, by omega, (le_row_iff p hi1 hj1).mp hjr⟩
      · rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hji, hic⟩
        exact ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, (le_row_iff p hi1 hj1).mpr hic⟩, by omega⟩
    rw [hfilt, Finset.card_filter, Finset.sum_product_right]
    have hinner : ∀ j ∈ Finset.Icc 1 n,
        ∑ i ∈ Finset.Icc 1 n, (if j + 1 ≤ i ∧ i ≤ conj p j then 1 else 0) =
          if j ≤ durfee p then conj p j - j else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_boole, Nat.cast_id]
      rw [sum_Icc_between_eq n (j + 1) (conj p j) (by omega) (conj_le_n p j)]
      by_cases hjd : j ≤ durfee p
      · simp only [hjd, ↓reduceIte]
        omega
      · have hlt : conj p j < j := by
          have h1 := (le_durfee_iff p hj.1).not.mp hjd
          have h2 := (le_row_iff p hj.1 hj.1).not.mp h1
          omega
        simp only [hjd, ↓reduceIte]
        omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hsub : (Finset.Icc 1 n).filter (fun j => j ≤ durfee p) = Finset.Icc 1 (durfee p) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := durfee_le_n p
      omega
    rw [hsub]
  rw [← hupper, ← hlower, hsplit, hcells_card]

private lemma two_mul_sum_of_isShiftedDouble {n : ℕ} {p : Nat.Partition n}
    (hp : IsShiftedDouble p) :
    2 * ∑ k ∈ Finset.Icc 1 (durfee p), (row p k + 1 - k) = n := by
  have hf := frobenius_sum_eq p
  have heq : ∑ k ∈ Finset.Icc 1 (durfee p), (conj p k - k) =
      ∑ k ∈ Finset.Icc 1 (durfee p), (row p k + 1 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkr : k ≤ row p k := (le_durfee_iff p hk.1).mp hk.2
    rw [isShiftedDouble_apply hp hk.1 hkr]
  omega

private lemma not_isShiftedDouble_of_odd {m : ℕ} (p : Nat.Partition (2 * m + 1)) :
    ¬ IsShiftedDouble p := by
  intro hp
  have h := two_mul_sum_of_isShiftedDouble hp
  omega

private lemma strictAnti_Icc_eq_of_image_eq {d₁ d₂ : ℕ} {f₁ f₂ : ℕ → ℕ}
    (h₁ : ∀ a b, 1 ≤ a → a < b → b ≤ d₁ → f₁ b < f₁ a)
    (h₂ : ∀ a b, 1 ≤ a → a < b → b ≤ d₂ → f₂ b < f₂ a)
    (him : (Finset.Icc 1 d₁).image f₁ = (Finset.Icc 1 d₂).image f₂) :
    d₁ = d₂ ∧ ∀ k, 1 ≤ k → k ≤ d₁ → f₁ k = f₂ k := by
  have hinj₁ : Set.InjOn f₁ (Finset.Icc 1 d₁ : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (ne_of_gt (h₁ a b ha.1 hlt hb.2))
    · exact heq
    · exact absurd hab (ne_of_lt (h₁ b a hb.1 hgt ha.2))
  have hinj₂ : Set.InjOn f₂ (Finset.Icc 1 d₂ : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (ne_of_gt (h₂ a b ha.1 hlt hb.2))
    · exact heq
    · exact absurd hab (ne_of_lt (h₂ b a hb.1 hgt ha.2))
  have hd : d₁ = d₂ := by
    have hc := congrArg Finset.card him
    rw [Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂] at hc
    simp only [Nat.card_Icc] at hc
    omega
  subst hd
  refine ⟨rfl, ?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 hkd
    have hle12 : f₁ k ≤ f₂ k := by
      have hmem : f₁ k ∈ (Finset.Icc 1 d₁).image f₂ := by
        rw [← him]
        exact Finset.mem_image_of_mem f₁ (Finset.mem_Icc.mpr ⟨hk1, hkd⟩)
      rw [Finset.mem_image] at hmem
      obtain ⟨r, hr, hfr⟩ := hmem
      rw [Finset.mem_Icc] at hr
      rcases lt_or_ge r k with hlt | hge
      · have hfr1 : f₁ r = f₂ r := ih r hlt hr.1 (le_trans (le_of_lt hlt) hkd)
        have hlt1 : f₁ k < f₁ r := h₁ r k hr.1 hlt hkd
        omega
      · rcases eq_or_lt_of_le hge with rfl | hlt
        · omega
        · have hlt2 : f₂ r < f₂ k := h₂ k r hk1 hlt hr.2
          omega
    have hle21 : f₂ k ≤ f₁ k := by
      have hmem : f₂ k ∈ (Finset.Icc 1 d₁).image f₁ := by
        rw [him]
        exact Finset.mem_image_of_mem f₂ (Finset.mem_Icc.mpr ⟨hk1, hkd⟩)
      rw [Finset.mem_image] at hmem
      obtain ⟨r, hr, hfr⟩ := hmem
      rw [Finset.mem_Icc] at hr
      rcases lt_or_ge r k with hlt | hge
      · have hfr1 : f₁ r = f₂ r := ih r hlt hr.1 (le_trans (le_of_lt hlt) hkd)
        have hlt2 : f₂ k < f₂ r := h₂ r k hr.1 hlt hkd
        omega
      · rcases eq_or_lt_of_le hge with rfl | hlt
        · omega
        · have hlt1 : f₁ r < f₁ k := h₁ k r hk1 hlt hr.2
          omega
    omega

private lemma strictAnti_add_le {d : ℕ} {L : ℕ → ℕ}
    (hanti : ∀ a b, 1 ≤ a → a < b → b ≤ d → L b < L a)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    L b + b ≤ L a + a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hadd : a + (t + 1) = a + t + 1 := by omega
    rw [hadd]
    have hstep : L (a + t + 1) < L (a + t) := hanti (a + t) (a + t + 1) (by omega) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    omega

private lemma card_isShiftedDouble_two_mul (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition (2 * m))).filter IsShiftedDouble).card =
      (Nat.Partition.distincts m).card := by
  let toDist : ∀ p : Nat.Partition (2 * m),
      p ∈ (Finset.univ : Finset (Nat.Partition (2 * m))).filter IsShiftedDouble →
      Nat.Partition m := fun p hp => by
    have hp' : IsShiftedDouble p := (Finset.mem_filter.mp hp).2
    let f : ℕ → ℕ := fun k => row p k + 1 - k
    let S : Finset ℕ := (Finset.Icc 1 (durfee p)).image f
    have hinj : Set.InjOn f (Finset.Icc 1 (durfee p) : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hra : row p b ≤ row p a := row_antitone p (le_of_lt hlt)
        have hrb : b ≤ row p b := (le_durfee_iff p hb.1).mp hb.2
        have hfa : f b < f a := by dsimp only [f]; omega
        exact absurd hab (ne_of_gt hfa)
      · exact heq
      · have hrb : row p a ≤ row p b := row_antitone p (le_of_lt hgt)
        have hra : a ≤ row p a := (le_durfee_iff p ha.1).mp ha.2
        have hfb : f a < f b := by dsimp only [f]; omega
        exact absurd hab (ne_of_lt hfb)
    refine ⟨S.val, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ S := hx
      rw [Finset.mem_image] at hx'
      obtain ⟨k, hk, rfl⟩ := hx'
      rw [Finset.mem_Icc] at hk
      have hkr : k ≤ row p k := (le_durfee_iff p hk.1).mp hk.2
      dsimp only [f]
      omega
    · have hsum : S.val.sum = ∑ x ∈ S, x := (congrArg Multiset.sum (Multiset.map_id' S.val)).symm
      rw [hsum, Finset.sum_image hinj]
      dsimp only [f]
      have h2 := two_mul_sum_of_isShiftedDouble hp'
      omega
  refine Finset.card_bij toDist ?_ ?_ ?_
  · intro p hp
    rw [Nat.Partition.distincts, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.nodup _⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : IsShiftedDouble p₁ := (Finset.mem_filter.mp hp₁).2
    have hp₂' : IsShiftedDouble p₂ := (Finset.mem_filter.mp hp₂).2
    have him : (Finset.Icc 1 (durfee p₁)).image (fun k => row p₁ k + 1 - k) =
        (Finset.Icc 1 (durfee p₂)).image (fun k => row p₂ k + 1 - k) := by
      apply Finset.val_injective
      exact congrArg Nat.Partition.parts heq
    have hanti₁ : ∀ a b, 1 ≤ a → a < b → b ≤ durfee p₁ →
        row p₁ b + 1 - b < row p₁ a + 1 - a := by
      intro a b _ hab hb
      have hr : row p₁ b ≤ row p₁ a := row_antitone p₁ (le_of_lt hab)
      have hrb : b ≤ row p₁ b := (le_durfee_iff p₁ (by omega)).mp hb
      omega
    have hanti₂ : ∀ a b, 1 ≤ a → a < b → b ≤ durfee p₂ →
        row p₂ b + 1 - b < row p₂ a + 1 - a := by
      intro a b _ hab hb
      have hr : row p₂ b ≤ row p₂ a := row_antitone p₂ (le_of_lt hab)
      have hrb : b ≤ row p₂ b := (le_durfee_iff p₂ (by omega)).mp hb
      omega
    obtain ⟨hd, hfk⟩ := strictAnti_Icc_eq_of_image_eq hanti₁ hanti₂ him
    have hrow_diag : ∀ k, 1 ≤ k → k ≤ durfee p₁ → row p₁ k = row p₂ k := by
      intro k hk1 hkd
      have hf := hfk k hk1 hkd
      have h1 : k ≤ row p₁ k := (le_durfee_iff p₁ hk1).mp hkd
      have h2 : k ≤ row p₂ k := (le_durfee_iff p₂ hk1).mp (hd ▸ hkd)
      omega
    have hconj_diag : ∀ k, 1 ≤ k → k ≤ durfee p₁ → conj p₁ k = conj p₂ k := by
      intro k hk1 hkd
      have h1 : k ≤ row p₁ k := (le_durfee_iff p₁ hk1).mp hkd
      have h2 : k ≤ row p₂ k := (le_durfee_iff p₂ hk1).mp (hd ▸ hkd)
      rw [isShiftedDouble_apply hp₁' hk1 h1, isShiftedDouble_apply hp₂' hk1 h2, hrow_diag k hk1 hkd]
    have hcell_iff : ∀ i j, 1 ≤ i → 1 ≤ j → (i ≤ conj p₁ j ↔ i ≤ conj p₂ j) := by
      intro i j hi hj
      by_cases hij : i ≤ j
      · rw [← le_row_iff p₁ hi hj, ← le_row_iff p₂ hi hj]
        constructor
        · intro h1
          have hid : i ≤ durfee p₁ := (le_durfee_iff p₁ hi).mpr (le_trans hij h1)
          rw [← hrow_diag i hi hid]
          exact h1
        · intro h2
          have hid : i ≤ durfee p₁ := hd ▸ ((le_durfee_iff p₂ hi).mpr (le_trans hij h2))
          rw [hrow_diag i hi hid]
          exact h2
      · constructor
        · intro h1
          have hjd : j ≤ durfee p₁ :=
            (le_durfee_iff p₁ hj).mpr ((le_row_iff p₁ hj hj).mpr (by omega))
          rw [← hconj_diag j hj hjd]
          exact h1
        · intro h2
          have hjd : j ≤ durfee p₁ :=
            hd ▸ ((le_durfee_iff p₂ hj).mpr ((le_row_iff p₂ hj hj).mpr (by omega)))
          rw [hconj_diag j hj hjd]
          exact h2
    apply partition_eq_of_conj_eq
    intro j hj
    rcases lt_trichotomy (conj p₁ j) (conj p₂ j) with hlt | hEq | hgt
    · have h2 : conj p₂ j ≤ conj p₁ j := (hcell_iff (conj p₂ j) j (by omega) hj).mpr le_rfl
      omega
    · exact hEq
    · have h1 : conj p₁ j ≤ conj p₂ j := (hcell_iff (conj p₁ j) j (by omega) hj).mp le_rfl
      omega
  · intro q hq
    rw [Nat.Partition.distincts, Finset.mem_filter] at hq
    have hnodup : q.parts.Nodup := hq.2
    let T : Finset ℕ := q.parts.toFinset
    have hTval : T.val = q.parts := by
      simpa [T] using Multiset.dedup_eq_self.mpr hnodup
    let d : ℕ := T.card
    let e : Fin d ≃o T := T.orderIsoOfFin rfl
    let L : ℕ → ℕ := fun k => if h : 1 ≤ k ∧ k ≤ d then (e ⟨d - k, by omega⟩ : ℕ) else 0
    have hL_mem : ∀ k, 1 ≤ k → k ≤ d → L k ∈ T := by
      intro k hk1 hkd
      have hk : 1 ≤ k ∧ k ≤ d := ⟨hk1, hkd⟩
      dsimp only [L]
      rw [dif_pos hk]
      exact (e ⟨d - k, by omega⟩).2
    have hL_pos : ∀ k, 1 ≤ k → k ≤ d → 1 ≤ L k := by
      intro k hk1 hkd
      have hm : L k ∈ q.parts := Multiset.mem_toFinset.mp (hL_mem k hk1 hkd)
      exact q.parts_pos hm
    have hL_le_m : ∀ k, 1 ≤ k → k ≤ d → L k ≤ m := by
      intro k hk1 hkd
      have hm : L k ∈ q.parts := Multiset.mem_toFinset.mp (hL_mem k hk1 hkd)
      exact Nat.Partition.le_of_mem_parts hm
    have hL_anti : ∀ a b, 1 ≤ a → a < b → b ≤ d → L b < L a := by
      intro a b ha hab hb
      have h1 : 1 ≤ a ∧ a ≤ d := ⟨ha, by omega⟩
      have h2 : 1 ≤ b ∧ b ≤ d := ⟨by omega, hb⟩
      dsimp only [L]
      rw [dif_pos h1, dif_pos h2]
      have hfin : (⟨d - b, by omega⟩ : Fin d) < ⟨d - a, by omega⟩ := by
        show d - b < d - a
        omega
      exact e.strictMono hfin
    have hL_add_le : ∀ a b, 1 ≤ a → a ≤ b → b ≤ d → L b + b ≤ L a + a :=
      fun a b ha hab hb => strictAnti_add_le hL_anti ha hab hb
    have hL_bound : ∀ k, 1 ≤ k → k ≤ d → L k + k ≤ 2 * m := by
      intro k hk1 hkd
      have h1 := hL_add_le 1 k le_rfl hk1 hkd
      have h2 := hL_pos 1 le_rfl (by omega)
      have h3 := hL_le_m 1 le_rfl (by omega)
      omega
    have hL_sum : ∑ k ∈ Finset.Icc 1 d, L k = m := by
      have hTsum : ∑ x ∈ T, x = m := by
        have h1 : ∑ x ∈ T, x = T.val.sum := congrArg Multiset.sum (Multiset.map_id' T.val)
        rw [h1, hTval]
        exact q.parts_sum
      rw [← hTsum]
      refine Finset.sum_bij (fun k _ => L k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact hL_mem k hk.1 hk.2
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        rcases lt_trichotomy a b with hlt | hEq | hgt
        · exact absurd hab (ne_of_gt (hL_anti a b ha.1 hlt hb.2))
        · exact hEq
        · exact absurd hab (ne_of_lt (hL_anti b a hb.1 hgt ha.2))
      · intro x hx
        let idx : Fin d := e.symm ⟨x, hx⟩
        refine ⟨d - idx.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have hcond : 1 ≤ d - idx.val ∧ d - idx.val ≤ d := ⟨by omega, by omega⟩
        dsimp only [L]
        rw [dif_pos hcond]
        have hsub : (⟨d - (d - idx.val), by omega⟩ : Fin d) = idx := by
          ext; dsimp; omega
        rw [hsub]
        change (e (e.symm ⟨x, hx⟩) : ℕ) = x
        simp
      · intro _ _; rfl
    let inY : ℕ → ℕ → Prop := fun i j =>
      (i ≤ j ∧ i ≤ d ∧ j + 1 ≤ L i + i) ∨ (j < i ∧ j ≤ d ∧ i ≤ L j + j)
    have hinY_down_j : ∀ i j₁ j₂, 1 ≤ i → 1 ≤ j₁ → j₁ ≤ j₂ → inY i j₂ → inY i j₁ := by
      intro i j₁ j₂ hi hj₁ hj12 h2
      rcases h2 with ⟨hij₂, hid, hj₂b⟩ | ⟨hj₂i, hj₂d, hib⟩
      · by_cases hij₁ : i ≤ j₁
        · exact Or.inl ⟨hij₁, hid, by omega⟩
        · have hj₁d : j₁ ≤ d := by omega
          have hadd := hL_add_le j₁ i hj₁ (by omega) hid
          have hpos := hL_pos i hi hid
          exact Or.inr ⟨by omega, hj₁d, by omega⟩
      · have hj₁d : j₁ ≤ d := by omega
        have hadd := hL_add_le j₁ j₂ hj₁ hj12 hj₂d
        exact Or.inr ⟨by omega, hj₁d, by omega⟩
    have hinY_down_i : ∀ i₁ i₂ j, 1 ≤ i₁ → i₁ ≤ i₂ → 1 ≤ j → inY i₂ j → inY i₁ j := by
      intro i₁ i₂ j hi₁ hi12 hj h2
      rcases h2 with ⟨hi₂j, hi₂d, hjb⟩ | ⟨hji₂, hjd, hi₂b⟩
      · have hi₁d : i₁ ≤ d := by omega
        have hadd := hL_add_le i₁ i₂ hi₁ hi12 hi₂d
        exact Or.inl ⟨by omega, hi₁d, by omega⟩
      · by_cases hji₁ : j < i₁
        · exact Or.inr ⟨hji₁, hjd, by omega⟩
        · have hi₁d : i₁ ≤ d := by omega
          have hadd := hL_add_le i₁ j hi₁ (by omega) hjd
          have hpos := hL_pos j hj hjd
          exact Or.inl ⟨by omega, hi₁d, by omega⟩
    let r : ℕ → ℕ := fun i => ((Finset.Icc 1 (2 * m)).filter (fun j => inY i j)).card
    have hle_r_iff : ∀ i j, 1 ≤ i → i ≤ 2 * m → 1 ≤ j → j ≤ 2 * m → (j ≤ r i ↔ inY i j) := by
      intro i j hi _ hj1 hj2
      exact downward_Icc_le_card_iff (fun t => inY i t)
        (fun a b ha hab _ hb => hinY_down_j i a b hi ha hab hb) hj1 hj2
    have hsum_r : ∑ i ∈ Finset.Icc 1 (2 * m), r i = 2 * m := by
      have hcard : ∑ i ∈ Finset.Icc 1 (2 * m), r i =
          ((Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 (2 * m)).filter (fun c => inY c.1 c.2)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hcard]
      let Y := (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 (2 * m)).filter (fun c => inY c.1 c.2)
      have hsp := card_filter_add_neg Y (fun c => c.1 ≤ c.2)
      have hd_le_2m : d ≤ 2 * m := by
        by_cases hd0 : d = 0
        · omega
        · have := hL_bound d (by omega) le_rfl
          omega
      have hu : (Y.filter (fun c => c.1 ≤ c.2)).card = m := by
        have hfilt : Y.filter (fun c => c.1 ≤ c.2) =
            (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 (2 * m)).filter
              (fun c => c.1 ≤ d ∧ c.1 ≤ c.2 ∧ c.2 ≤ L c.1 + c.1 - 1) := by
          ext ⟨i, j⟩
          simp only [Y, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inY]
          constructor
          · rintro ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, h1 | h2⟩, hij⟩
            · exact ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, h1.2.1, hij, by omega⟩
            · omega
          · rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hid, hij, hjb⟩
            have hpos := hL_pos i hi1 hid
            exact ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, Or.inl ⟨hij, hid, by omega⟩⟩, hij⟩
        rw [hfilt, Finset.card_filter, Finset.sum_product]
        have hinner : ∀ i ∈ Finset.Icc 1 (2 * m),
            ∑ j ∈ Finset.Icc 1 (2 * m), (if i ≤ d ∧ i ≤ j ∧ j ≤ L i + i - 1 then 1 else 0) =
              if i ≤ d then L i else 0 := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          by_cases hid : i ≤ d
          · simp only [hid, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
            have hbd := hL_bound i hi.1 hid
            have hpos := hL_pos i hi.1 hid
            rw [sum_Icc_between_eq (2 * m) i (L i + i - 1) hi.1 (by omega)]
            omega
          · simp [hid]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hsub : (Finset.Icc 1 (2 * m)).filter (fun i => i ≤ d) = Finset.Icc 1 d := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hsub, hL_sum]
      have hl : (Y.filter (fun c => ¬ (c.1 ≤ c.2))).card = m := by
        have hfilt : Y.filter (fun c => ¬ (c.1 ≤ c.2)) =
            (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 (2 * m)).filter
              (fun c => c.2 ≤ d ∧ c.2 + 1 ≤ c.1 ∧ c.1 ≤ L c.2 + c.2) := by
          ext ⟨i, j⟩
          simp only [Y, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inY]
          constructor
          · rintro ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, h1 | h2⟩, hij⟩
            · omega
            · exact ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, h2.2.1, by omega, h2.2.2⟩
          · rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hjd, hji, hib⟩
            exact ⟨⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, Or.inr ⟨by omega, hjd, hib⟩⟩, by omega⟩
        rw [hfilt, Finset.card_filter, Finset.sum_product_right]
        have hinner : ∀ j ∈ Finset.Icc 1 (2 * m),
            ∑ i ∈ Finset.Icc 1 (2 * m), (if j ≤ d ∧ j + 1 ≤ i ∧ i ≤ L j + j then 1 else 0) =
              if j ≤ d then L j else 0 := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          by_cases hjd : j ≤ d
          · simp only [hjd, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
            have hbd := hL_bound j hj.1 hjd
            rw [sum_Icc_between_eq (2 * m) (j + 1) (L j + j) (by omega) hbd]
            omega
          · simp [hjd]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        have hsub : (Finset.Icc 1 (2 * m)).filter (fun j => j ≤ d) = Finset.Icc 1 d := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hsub, hL_sum]
      change Y.card = 2 * m
      omega
    have hms_sum : ((Finset.Icc 1 (2 * m)).val.map r).sum = 2 * m := hsum_r
    let p : Nat.Partition (2 * m) :=
      Nat.Partition.ofSums (2 * m) ((Finset.Icc 1 (2 * m)).val.map r) hms_sum
    have hconj_p : ∀ j, 1 ≤ j → j ≤ 2 * m →
        conj p j = ((Finset.Icc 1 (2 * m)).filter (fun i => inY i j)).card := by
      intro j hj1 hj2
      unfold conj
      have hparts : p.parts = ((Finset.Icc 1 (2 * m)).val.map r).filter (· ≠ 0) := rfl
      rw [hparts, Multiset.filter_filter]
      have hsimp : ∀ x : ℕ, (j ≤ x ∧ x ≠ 0) ↔ j ≤ x := fun x => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      have hf1 : (((Finset.Icc 1 (2 * m)).val.map r).filter (fun x => j ≤ x ∧ x ≠ 0)) =
          ((Finset.Icc 1 (2 * m)).val.map r).filter (fun x => j ≤ x) := by
        apply Multiset.filter_congr
        intro x _
        exact hsimp x
      rw [hf1, Multiset.filter_map, Multiset.card_map]
      change ((Finset.Icc 1 (2 * m)).filter (fun i => j ≤ r i)).card = _
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact hle_r_iff i j hi.1 hi.2 hj1 hj2
    have hle_conj_p : ∀ i j, 1 ≤ i → i ≤ 2 * m → 1 ≤ j → j ≤ 2 * m →
        (i ≤ conj p j ↔ inY i j) := by
      intro i j hi1 hi2 hj1 hj2
      rw [hconj_p j hj1 hj2]
      exact downward_Icc_le_card_iff (fun t => inY t j)
        (fun a b ha hab _ hb => hinY_down_i a b j ha hab hj1 hb) hi1 hi2
    have hrow_p : ∀ i, 1 ≤ i → i ≤ 2 * m → row p i = r i := by
      intro i hi1 hi2
      unfold row
      dsimp only [r]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact hle_conj_p i j hi1 hi2 hj.1 hj.2
    have hdiag_iff : ∀ k, 1 ≤ k → k ≤ 2 * m → (k ≤ row p k ↔ k ≤ d) := by
      intro k hk1 hk2
      rw [hrow_p k hk1 hk2, hle_r_iff k k hk1 hk2 hk1 hk2]
      dsimp only [inY]
      constructor
      · rintro (⟨_, hkd, _⟩ | ⟨hlt, _, _⟩)
        · exact hkd
        · omega
      · intro hkd
        have hpos := hL_pos k hk1 hkd
        exact Or.inl ⟨le_rfl, hkd, by omega⟩
    have hrow_diag : ∀ k, 1 ≤ k → k ≤ d → row p k = L k + k - 1 := by
      intro k hk1 hkd
      have hk2m : k ≤ 2 * m := by
        have := hL_bound k hk1 hkd
        omega
      have hbd := hL_bound k hk1 hkd
      have hpos := hL_pos k hk1 hkd
      rw [hrow_p k hk1 hk2m]
      dsimp only [r]
      have hfilt : (Finset.Icc 1 (2 * m)).filter (fun j => inY k j) =
          Finset.Icc 1 (L k + k - 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, inY]
        constructor
        · rintro ⟨⟨hj1, _⟩, ⟨_, _, hjb⟩ | ⟨hjk, _, _⟩⟩
          · omega
          · omega
        · rintro ⟨hj1, hjb⟩
          refine ⟨⟨hj1, by omega⟩, ?_⟩
          by_cases hkj : k ≤ j
          · exact Or.inl ⟨hkj, hkd, by omega⟩
          · have hadd := hL_add_le j k hj1 (by omega) hkd
            exact Or.inr ⟨by omega, by omega, by omega⟩
      rw [hfilt]
      simp only [Nat.card_Icc]
      omega
    have hconj_diag : ∀ k, 1 ≤ k → k ≤ d → conj p k = L k + k := by
      intro k hk1 hkd
      have hbd := hL_bound k hk1 hkd
      have hk2m : k ≤ 2 * m := by omega
      have hpos := hL_pos k hk1 hkd
      rw [hconj_p k hk1 hk2m]
      have hfilt : (Finset.Icc 1 (2 * m)).filter (fun i => inY i k) =
          Finset.Icc 1 (L k + k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, inY]
        constructor
        · rintro ⟨⟨hi1, _⟩, ⟨hik, _, _⟩ | ⟨_, _, hib⟩⟩
          · omega
          · omega
        · rintro ⟨hi1, hib⟩
          refine ⟨⟨hi1, by omega⟩, ?_⟩
          by_cases hki : k < i
          · exact Or.inr ⟨hki, hkd, hib⟩
          · have hadd := hL_add_le i k hi1 (by omega) hkd
            exact Or.inl ⟨by omega, by omega, by omega⟩
      rw [hfilt]
      simp only [Nat.card_Icc]
      omega
    have hp_sd : IsShiftedDouble p := by
      intro k hk hkr
      rw [Finset.mem_Icc] at hk
      have hkd : k ≤ d := (hdiag_iff k hk.1 hk.2).mp hkr
      have hpos := hL_pos k hk.1 hkd
      rw [hconj_diag k hk.1 hkd, hrow_diag k hk.1 hkd]
      omega
    have hdurfee_p : durfee p = d := by
      unfold durfee
      have hd_le_2m : d ≤ 2 * m := by
        by_cases hd0 : d = 0
        · omega
        · have := hL_bound d (by omega) le_rfl
          omega
      have hfilt : (Finset.Icc 1 (2 * m)).filter (fun k => k ≤ row p k) = Finset.Icc 1 d := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, hk2⟩, hkr⟩
          exact ⟨hk1, (hdiag_iff k hk1 hk2).mp hkr⟩
        · rintro ⟨hk1, hkd⟩
          exact ⟨⟨hk1, le_trans hkd hd_le_2m⟩, (hdiag_iff k hk1 (le_trans hkd hd_le_2m)).mpr hkd⟩
      rw [hfilt]
      simp only [Nat.card_Icc]
      omega
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_sd⟩, ?_⟩
    apply Nat.Partition.ext
    change ((Finset.Icc 1 (durfee p)).image (fun k => row p k + 1 - k)).val = q.parts
    rw [← hTval]
    apply congrArg Finset.val
    rw [hdurfee_p]
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      have hpos := hL_pos k hk1 hkd
      have heq : row p k + 1 - k = L k := by
        rw [hrow_diag k hk1 hkd]
        omega
      rw [heq]
      exact hL_mem k hk1 hkd
    · intro hx
      let idx : Fin d := e.symm ⟨x, hx⟩
      refine ⟨d - idx.val, ⟨by omega, by omega⟩, ?_⟩
      have hpos := hL_pos (d - idx.val) (by omega) (by omega)
      rw [hrow_diag (d - idx.val) (by omega) (by omega)]
      have hL_eq : L (d - idx.val) = x := by
        have hcond : 1 ≤ d - idx.val ∧ d - idx.val ≤ d := ⟨by omega, by omega⟩
        dsimp only [L]
        rw [dif_pos hcond]
        have hsub : (⟨d - (d - idx.val), by omega⟩ : Fin d) = idx := by
          ext; dsimp; omega
        rw [hsub]
        change (e (e.symm ⟨x, hx⟩) : ℕ) = x
        simp
      omega

private lemma card_mod4eq2_two_mul (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition (2 * m))).filter
        (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card =
      ((Finset.univ : Finset (Nat.Partition m)).filter
        (fun p => ∀ x ∈ p.parts, Odd x)).card := by
  let half : ∀ p : Nat.Partition (2 * m),
      p ∈ (Finset.univ : Finset (Nat.Partition (2 * m))).filter
        (fun p => ∀ x ∈ p.parts, x % 4 = 2) → Nat.Partition m := fun p hp => by
    have hmod : ∀ x ∈ p.parts, x % 4 = 2 := (Finset.mem_filter.mp hp).2
    refine ⟨p.parts.map (· / 2), ?_, ?_⟩
    · intro y hy
      rw [Multiset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hmod x hx
      omega
    · have h2 : (p.parts.map (fun x => 2 * (x / 2))).sum = p.parts.sum := by
        congr 1
        have heq : p.parts.map (fun x => 2 * (x / 2)) = p.parts.map id := by
          apply Multiset.map_congr rfl
          intro x hx
          have := hmod x hx
          dsimp
          omega
        simpa using heq
      have hmul : 2 * (p.parts.map (· / 2)).sum = 2 * m := by
        calc 2 * (p.parts.map (· / 2)).sum
            = ((p.parts.map (· / 2)).map (2 * ·)).sum := by
              rw [Multiset.sum_map_mul_left]
              simp
          _ = (p.parts.map (fun x => 2 * (x / 2))).sum := by rw [Multiset.map_map]; rfl
          _ = p.parts.sum := h2
          _ = 2 * m := p.parts_sum
      omega
  refine Finset.card_bij half ?_ ?_ ?_
  · intro p hp
    have hmod : ∀ x ∈ p.parts, x % 4 = 2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro y hy
    change y ∈ p.parts.map (· / 2) at hy
    rw [Multiset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hmod x hx
    exact ⟨x / 4, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hmod₁ : ∀ x ∈ p₁.parts, x % 4 = 2 := (Finset.mem_filter.mp hp₁).2
    have hmod₂ : ∀ x ∈ p₂.parts, x % 4 = 2 := (Finset.mem_filter.mp hp₂).2
    have hparts : p₁.parts.map (· / 2) = p₂.parts.map (· / 2) :=
      congrArg Nat.Partition.parts heq
    have h1 : p₁.parts = (p₁.parts.map (· / 2)).map (2 * ·) := by
      rw [Multiset.map_map]
      symm
      have heq1 : p₁.parts.map ((2 * ·) ∘ (· / 2)) = p₁.parts.map id := by
        apply Multiset.map_congr rfl
        intro x hx
        have := hmod₁ x hx
        dsimp
        omega
      rwa [Multiset.map_id] at heq1
    have h2 : p₂.parts = (p₂.parts.map (· / 2)).map (2 * ·) := by
      rw [Multiset.map_map]
      symm
      have heq2 : p₂.parts.map ((2 * ·) ∘ (· / 2)) = p₂.parts.map id := by
        apply Multiset.map_congr rfl
        intro x hx
        have := hmod₂ x hx
        dsimp
        omega
      rwa [Multiset.map_id] at heq2
    apply Nat.Partition.ext
    rw [h1, h2, hparts]
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hodd : ∀ x ∈ q.parts, Odd x := hq.2
    let p : Nat.Partition (2 * m) := ⟨q.parts.map (2 * ·), by
      intro y hy
      rw [Multiset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := q.parts_pos hx
      omega, by
      rw [Multiset.sum_map_mul_left]
      simp [q.parts_sum]⟩
    have hp_mem : p ∈ (Finset.univ : Finset (Nat.Partition (2 * m))).filter
        (fun p => ∀ x ∈ p.parts, x % 4 = 2) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ p, ?_⟩
      intro y hy
      change y ∈ q.parts.map (2 * ·) at hy
      rw [Multiset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨t, ht⟩ := hodd x hx
      omega
    refine ⟨p, hp_mem, ?_⟩
    apply Nat.Partition.ext
    change (q.parts.map (2 * ·)).map (· / 2) = q.parts
    rw [Multiset.map_map]
    have heq : q.parts.map ((· / 2) ∘ (2 * ·)) = q.parts.map id := by
      apply Multiset.map_congr rfl
      intro x _
      dsimp
      omega
    rwa [Multiset.map_id] at heq

private lemma even_sum_of_all_even (ms : Multiset ℕ) (h : ∀ x ∈ ms, Even x) : Even ms.sum := by
  induction ms using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Even.add (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

private lemma card_mod4eq2_two_mul_add_one (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition (2 * m + 1))).filter
        (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hmod
  have hev : Even p.parts.sum := even_sum_of_all_even p.parts (fun x hx => by
    have := hmod x hx
    exact ⟨x / 2, by omega⟩)
  rw [p.parts_sum] at hev
  obtain ⟨k, hk⟩ := hev
  omega

private lemma card_odds_eq (m : ℕ) :
    ((Finset.univ : Finset (Nat.Partition m)).filter
        (fun p => ∀ x ∈ p.parts, Odd x)).card = (Nat.Partition.odds m).card := by
  unfold Nat.Partition.odds Nat.Partition.restricted
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  constructor
  · intro h x hx
    exact Nat.not_even_iff_odd.mpr (h x hx)
  · intro h x hx
    exact Nat.not_even_iff_odd.mp (h x hx)

private lemma part1 (n : ℕ) :
    S n = ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [S_eq_card_isShiftedDouble, card_isShiftedDouble_two_mul,
      ← Nat.Partition.card_odds_eq_card_distincts, ← card_odds_eq, ← card_mod4eq2_two_mul]
  · rw [S_eq_card_isShiftedDouble, card_mod4eq2_two_mul_add_one]
    have h0 : ((Finset.univ : Finset (Nat.Partition (2 * m + 1))).filter IsShiftedDouble).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      exact not_isShiftedDouble_of_odd p
    rw [h0]

end OMA.P_mo_252688

theorem OMA.solution : type_of% @OMA.S_mo_252688.main := by
  refine ⟨OMA.P_mo_252688.part1, ?_⟩
  intro n
  rw [OMA.P_mo_252688.part1 (2 * n), OMA.P_mo_252688.card_mod4eq2_two_mul n]
