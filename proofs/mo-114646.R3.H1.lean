import OMAReductions.R_mo_114646_R3

/-!
# Proof of mo-114646.R3.H1: Star bound for intersecting families of triangulations

Credit: @bigdegenenergy

We prove `OMA.R_mo_114646_R3.H1`: every family `S` of triangulations of a convex `n`-gon (`n ≥ 4`)
sharing a common diagonal `d` has cardinality at most `catalan (n - 3)`.

The proof has three self-contained parts:
1. **Catalan log-convexity** (`q4`): for `a, b ≥ 1`, `catalan a * catalan b ≤ catalan (a + b - 1)`,
   derived from `(k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k`.
2. **Upper bound on all triangulations** (`q10`): any family of triangulations
   of a convex `n`-gon (`n ≥ 2`) has size at most `catalan (n - 2)`, proved by strong induction
   decomposing each triangulation at the q5 `v ∈ {1, …, n - 2}` of the triangle on edge `(0, n - 1)`.
3. **Diagonal splitting**: any triangulation containing `d = (a, b)` splits injectively into
   sub-triangulations of a `(b - a + 1)`-gon and an `(n - (b - a) + 1)`-gon, giving
   `S.card ≤ catalan (m₁ - 2) * catalan (m₂ - 2) ≤ catalan (n - 3)`.
-/

section

open OMA.S_mo_114646
open Finset

private lemma q0 (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨⟨a, b⟩, habT, hmin⟩ := exists_min_image T (fun d => d.2 - d.1) hne
      have hab : IsDiagonal n (a, b) := hD (a, b) habT
      let k : ℕ := b - a - 1
      have hk : 1 ≤ k ∧ n - k < n ∧ 3 ≤ n - k := by
        simp only [IsDiagonal, k] at hab ⊢
        omega
      let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
      let φ : ℕ × ℕ → ℕ × ℕ := fun d => (g d.1, g d.2)
      let E := T.erase (a, b)
      have hout : ∀ d ∈ E, (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2) := by
        rintro ⟨x, y⟩ hd
        have hd_ne : (x, y) ≠ (a, b) := ne_of_mem_erase hd
        have hdT : (x, y) ∈ T := mem_of_mem_erase hd
        have hdiag := hD (x, y) hdT
        have hnc := hC (a, b) habT (x, y) hdT
        have hspan : b - a ≤ y - x := hmin (x, y) hdT
        simp only [IsDiagonal, Cross, ne_eq, Prod.mk.injEq] at hab hdiag hnc hd_ne hspan ⊢
        omega
      have hinj : Set.InjOn φ E := by
        rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        simp only [φ, g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
        split_ifs at heq <;> omega
      have hφD : ∀ d ∈ E.image φ, IsDiagonal (n - k) d := by
        intro d hd
        obtain ⟨⟨x, y⟩, hxyE, rfl⟩ := mem_image.mp hd
        have ho := hout (x, y) hxyE
        have hne_ab : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
        have hdiag := hD (x, y) (mem_of_mem_erase hxyE)
        simp only [IsDiagonal, φ, g, k, ne_eq, Prod.mk.injEq] at hab hdiag hne_ab ho ⊢
        split_ifs <;> omega
      have hφC : ∀ d ∈ E.image φ, ∀ e ∈ E.image φ, ¬ Cross d e := by
        intro d hd e he hcr
        obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
        obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
        have ho1 := hout (x1, y1) h1
        have ho2 := hout (x2, y2) h2
        have hnc := hC (x1, y1) (mem_of_mem_erase h1) (x2, y2) (mem_of_mem_erase h2)
        apply hnc
        have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
            g u < g v → u < v := by
          intro u v hu hv hlt
          dsimp only [g, k] at hlt
          split_ifs at hlt <;> omega
        rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
            mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
        · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
            mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
      have hcard_img : (E.image φ).card ≤ (n - k) - 3 := ih (n - k) hk.2.1 (E.image φ) hφD hφC
      have hcard_eq : (E.image φ).card = E.card := card_image_of_injOn hinj
      have herase : E.card + 1 = T.card := card_erase_add_one habT
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma q1 (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have h3 := Nat.succ_mul_centralBinom_succ k
  have h4 : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc (k + 1) * ((k + 2) * catalan (k + 1))
        = (k + 1) * (k + 1).centralBinom := by rw [← h1]
      _ = 2 * (2 * k + 1) * k.centralBinom := h3
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← h2]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h4

private lemma q2 {k m : ℕ} (hkm : k ≤ m) :
    catalan (k + 1) * catalan m ≤ catalan k * catalan (m + 1) := by
  have hk := q1 k
  have hm := q1 m
  have hpos : 0 < (k + 2) * (m + 2) := by positivity
  suffices h : catalan (k + 1) * catalan m * ((k + 2) * (m + 2)) ≤
      catalan k * catalan (m + 1) * ((k + 2) * (m + 2)) from
    Nat.le_of_mul_le_mul_right h hpos
  have h1 : catalan (k + 1) * catalan m * ((k + 2) * (m + 2)) =
      (2 * (2 * k + 1) * (m + 2)) * (catalan k * catalan m) := by
    calc catalan (k + 1) * catalan m * ((k + 2) * (m + 2))
        = ((k + 2) * catalan (k + 1)) * catalan m * (m + 2) := by ring
      _ = (2 * (2 * k + 1) * catalan k) * catalan m * (m + 2) := by rw [hk]
      _ = (2 * (2 * k + 1) * (m + 2)) * (catalan k * catalan m) := by ring
  have h2 : catalan k * catalan (m + 1) * ((k + 2) * (m + 2)) =
      (2 * (2 * m + 1) * (k + 2)) * (catalan k * catalan m) := by
    calc catalan k * catalan (m + 1) * ((k + 2) * (m + 2))
        = catalan k * ((m + 2) * catalan (m + 1)) * (k + 2) := by ring
      _ = catalan k * (2 * (2 * m + 1) * catalan m) * (k + 2) := by rw [hm]
      _ = (2 * (2 * m + 1) * (k + 2)) * (catalan k * catalan m) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (by nlinarith)

private lemma q3 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  induction a generalizing b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [catalan_one]
    | succ j =>
      calc catalan (j + 1 + 1) * catalan b
          ≤ catalan (j + 1) * catalan (b + 1) := q2 (by omega)
        _ ≤ catalan (j + 1 + (b + 1) - 1) := ih (by omega) (by omega)
        _ = catalan (j + 1 + 1 + b - 1) := by congr 1; omega

private lemma q4 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  rcases le_total a b with hab | hba
  · exact q3 ha hab
  · rw [mul_comm, add_comm]
    exact q3 hb hba

private def q5 (n : ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (insert 1 ((range (n - 1)).filter (fun w => (0, w) ∈ T))).max' (insert_nonempty _ _)

private lemma q6 {n : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)} (hT : IsTriangulation n T) :
    1 ≤ q5 n T ∧ q5 n T ≤ n - 2 ∧
    (q5 n T = 1 ∨ (0, q5 n T) ∈ T) ∧
    (q5 n T = n - 2 ∨ (q5 n T, n - 1) ∈ T) ∧
    (∀ e ∈ T, e.2 ≤ q5 n T ∨ q5 n T ≤ e.1) := by
  let A := insert 1 ((range (n - 1)).filter (fun w => (0, w) ∈ T))
  have hne : A.Nonempty := insert_nonempty _ _
  have hv_mem : q5 n T ∈ A := max'_mem A hne
  have hv_ge : 1 ≤ q5 n T := le_max' A 1 (mem_insert_self _ _)
  have hv_or : q5 n T = 1 ∨ (0, q5 n T) ∈ T := by
    rcases mem_insert.mp hv_mem with h1 | hf
    · exact Or.inl h1
    · exact Or.inr (mem_filter.mp hf).2
  have hv_le : q5 n T ≤ n - 2 := by
    rcases hv_or with h1 | hmem
    · omega
    · have hdiag := hT.2.1 (0, q5 n T) hmem
      simp only [IsDiagonal, true_and] at hdiag
      omega
  have hzero_le : ∀ w : ℕ, (0, w) ∈ T → w ≤ q5 n T := by
    intro w hw
    have hdiag := hT.2.1 (0, w) hw
    simp only [IsDiagonal, true_and] at hdiag
    have hwA : w ∈ A := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩)
    exact le_max' A w hwA
  have hno_straddle : ∀ e ∈ T, e.2 ≤ q5 n T ∨ q5 n T ≤ e.1 := by
    rintro ⟨x, y⟩ he
    have hdiag := hT.2.1 (x, y) he
    simp only [IsDiagonal] at hdiag
    by_contra h
    push Not at h
    rcases hv_or with hv1 | hvT
    · have hx0 : x = 0 := by omega
      subst hx0
      have := hzero_le y he
      omega
    · by_cases hx0 : x = 0
      · subst hx0
        have := hzero_le y he
        omega
      · have hcr : Cross (0, q5 n T) (x, y) := Or.inl ⟨by omega, h.2, h.1⟩
        exact hT.2.2 (0, q5 n T) hvT (x, y) he hcr
  have hright : q5 n T = n - 2 ∨ (q5 n T, n - 1) ∈ T := by
    by_contra h
    push Not at h
    obtain ⟨hne2, hnotmem⟩ := h
    have hdiag_vn : IsDiagonal n (q5 n T, n - 1) := by
      simp only [IsDiagonal]
      omega
    have hcard_ins : (insert (q5 n T, n - 1) T).card = n - 2 := by
      rw [card_insert_of_notMem hnotmem, hT.1]
      omega
    have hcross_some : ∃ e ∈ T, Cross (q5 n T, n - 1) e := by
      by_contra! hnc
      have hle : (insert (q5 n T, n - 1) T).card ≤ n - 3 := by
        apply q0
        · intro d hd
          rcases mem_insert.mp hd with rfl | hdT
          · exact hdiag_vn
          · exact hT.2.1 d hdT
        · intro d hd e he
          rcases mem_insert.mp hd with rfl | hdT
          · rcases mem_insert.mp he with rfl | heT
            · simp [Cross]
            · exact hnc e heT
          · rcases mem_insert.mp he with rfl | heT
            · intro hcr
              rcases hcr with h1 | h1
              · exact hnc d hdT (Or.inr h1)
              · exact hnc d hdT (Or.inl h1)
            · exact hT.2.2 d hdT e heT
      omega
    obtain ⟨⟨x, y⟩, heT, hcr⟩ := hcross_some
    have hdiag_e := hT.2.1 (x, y) heT
    have hstr := hno_straddle (x, y) heT
    simp only [IsDiagonal, Cross] at hdiag_e hcr
    omega
  exact ⟨hv_ge, hv_le, hv_or, hright, hno_straddle⟩

private def q7 (v : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter (fun e => e.2 ≤ v ∧ e ≠ (0, v))

private def q8 (n v : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (T.filter (fun e => v ≤ e.1 ∧ e ≠ (v, n - 1))).image (fun e => (e.1 - v, e.2 - v))

private lemma q9 {n v : ℕ} (hn : 4 ≤ n) {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) (hv : q5 n T = v) :
    IsTriangulation (v + 1) (q7 v T) ∧
    IsTriangulation (n - v) (q8 n v T) ∧
    T = (if v = 1 then ∅ else {(0, v)}) ∪
        (if v = n - 2 then ∅ else {(v, n - 1)}) ∪
        q7 v T ∪
        (q8 n v T).image (fun e => (e.1 + v, e.2 + v)) := by
  have hp := q6 hn hT
  rw [hv] at hp
  obtain ⟨hv1, hvn2, hLedge, hRedge, hno⟩ := hp
  let EL := q7 v T
  let ER := T.filter (fun e => v ≤ e.1 ∧ e ≠ (v, n - 1))
  let IL : Finset (ℕ × ℕ) := if v = 1 then ∅ else {(0, v)}
  let IR : Finset (ℕ × ℕ) := if v = n - 2 then ∅ else {(v, n - 1)}
  have hEL_D : ∀ d ∈ EL, IsDiagonal (v + 1) d := by
    rintro ⟨x, y⟩ hd
    obtain ⟨hdT, hle, hne⟩ := mem_filter.mp hd
    have hdiag := hT.2.1 (x, y) hdT
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hdiag hne ⊢
    omega
  have hEL_C : ∀ d ∈ EL, ∀ e ∈ EL, ¬ Cross d e := by
    intro d hd e he
    exact hT.2.2 d (mem_filter.mp hd).1 e (mem_filter.mp he).1
  have hEL_le : EL.card ≤ (v + 1) - 3 := q0 (v + 1) EL hEL_D hEL_C
  have hshift_inj : Set.InjOn (fun e : ℕ × ℕ => (e.1 - v, e.2 - v)) ER := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have h1' := mem_filter.mp h1
    have h2' := mem_filter.mp h2
    have hd1 := hT.2.1 (x1, y1) h1'.1
    have hd2 := hT.2.1 (x2, y2) h2'.1
    simp only [IsDiagonal, Prod.mk.injEq] at hd1 hd2 heq ⊢
    omega
  have hR_D : ∀ d ∈ q8 n v T, IsDiagonal (n - v) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hxyT, hge, hne⟩ := mem_filter.mp hxy
    have hdiag := hT.2.1 (x, y) hxyT
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hdiag hne ⊢
    omega
  have hR_C : ∀ d ∈ q8 n v T, ∀ e ∈ q8 n v T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have h1' := mem_filter.mp h1
    have h2' := mem_filter.mp h2
    have hd1 := hT.2.1 (x1, y1) h1'.1
    have hd2 := hT.2.1 (x2, y2) h2'.1
    apply hT.2.2 (x1, y1) h1'.1 (x2, y2) h2'.1
    simp only [IsDiagonal, Cross] at hd1 hd2 hcr ⊢
    omega
  have hR_le : (q8 n v T).card ≤ (n - v) - 3 :=
    q0 (n - v) (q8 n v T) hR_D hR_C
  have hR_card_eq : (q8 n v T).card = ER.card := card_image_of_injOn hshift_inj
  have hER_roundtrip : (q8 n v T).image (fun e => (e.1 + v, e.2 + v)) = ER := by
    ext ⟨x, y⟩
    simp only [q8, mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨x', y'⟩, hxy', hab⟩, hxy⟩
      have hx' := mem_filter.mp hxy'
      have hd' := hT.2.1 (x', y') hx'.1
      simp only [IsDiagonal, Prod.mk.injEq] at hd' hab hxy
      have : (x', y') = (x, y) := by ext <;> omega
      rwa [← this]
    · intro hxy
      have hx := mem_filter.mp hxy
      have hd := hT.2.1 (x, y) hx.1
      simp only [IsDiagonal] at hd
      refine ⟨(x - v, y - v), ⟨(x, y), hxy, rfl⟩, ?_⟩
      ext <;> omega
  have hIL_sub : IL ⊆ T := by
    intro d hd
    dsimp only [IL] at hd
    split_ifs at hd with h1
    · simp at hd
    · rw [mem_singleton.mp hd]
      exact hLedge.resolve_left h1
  have hIR_sub : IR ⊆ T := by
    intro d hd
    dsimp only [IR] at hd
    split_ifs at hd with h2
    · simp at hd
    · rw [mem_singleton.mp hd]
      exact hRedge.resolve_left h2
  have hunion : T = IL ∪ IR ∪ EL ∪ ER := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hdiag := hT.2.1 (x, y) hxy
      simp only [IsDiagonal] at hdiag
      rcases hno (x, y) hxy with hle | hge
      · by_cases heq : (x, y) = (0, v)
        · have hvne1 : v ≠ 1 := by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            omega
          simp [IL, hvne1, heq]
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxy, hle, heq⟩))
      · by_cases heq : (x, y) = (v, n - 1)
        · have hvnen2 : v ≠ n - 2 := by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            omega
          simp [IR, hvnen2, heq]
        · exact mem_union_right _ (mem_filter.mpr ⟨hxy, hge, heq⟩)
    · intro hxy
      rcases mem_union.mp hxy with h1 | hER
      · rcases mem_union.mp h1 with h2 | hEL
        · rcases mem_union.mp h2 with hIL | hIR
          · exact hIL_sub hIL
          · exact hIR_sub hIR
        · exact (mem_filter.mp hEL).1
      · exact (mem_filter.mp hER).1
  have hcard_le_sum : T.card ≤ IL.card + IR.card + EL.card + ER.card := by
    rw [hunion]
    calc (IL ∪ IR ∪ EL ∪ ER).card
        ≤ (IL ∪ IR ∪ EL).card + ER.card := card_union_le _ _
      _ ≤ (IL ∪ IR).card + EL.card + ER.card := by gcongr; exact card_union_le _ _
      _ ≤ IL.card + IR.card + EL.card + ER.card := by gcongr; exact card_union_le _ _
  have hIL_card : IL.card = if v = 1 then 0 else 1 := by
    dsimp only [IL]; split_ifs <;> simp
  have hIR_card : IR.card = if v = n - 2 then 0 else 1 := by
    dsimp only [IR]; split_ifs <;> simp
  have hEL_eq : EL.card = (v + 1) - 3 := by
    have := hT.1
    split_ifs at hIL_card hIR_card <;> omega
  have hR_eq : (q8 n v T).card = (n - v) - 3 := by
    have := hT.1
    split_ifs at hIL_card hIR_card <;> omega
  refine ⟨⟨hEL_eq, hEL_D, hEL_C⟩, ⟨hR_eq, hR_D, hR_C⟩, ?_⟩
  rw [hER_roundtrip]
  exact hunion

private lemma q10 (n : ℕ) (hn : 2 ≤ n)
    (S : Finset (Finset (ℕ × ℕ))) (hS : ∀ T ∈ S, IsTriangulation n T) :
    S.card ≤ catalan (n - 2) := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hn4 : 4 ≤ n
    · have hmaps : ∀ T ∈ S, q5 n T - 1 ∈ range (n - 2) := by
        intro T hT
        have hp := q6 hn4 (hS T hT)
        exact mem_range.mpr (by omega)
      have hcard_sum : S.card = ∑ i ∈ range (n - 2), (S.filter (fun T => q5 n T - 1 = i)).card :=
        card_eq_sum_card_fiberwise hmaps
      have hcat : catalan (n - 2) = ∑ i ∈ range (n - 2), catalan i * catalan (n - 3 - i) := by
        have hsucc := catalan_succ (n - 3)
        rw [show n - 3 + 1 = n - 2 by omega] at hsucc
        rw [hsucc, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - 3 - i)),
          show (n - 3).succ = n - 2 by omega]
      rw [hcard_sum, hcat]
      apply sum_le_sum
      intro i hi
      have hi_lt : i < n - 2 := mem_range.mp hi
      let v : ℕ := i + 1
      let Sv := S.filter (fun T => q5 n T - 1 = i)
      let SL := Sv.image (q7 v)
      let SR := Sv.image (q8 n v)
      have hv_eq : ∀ T ∈ Sv, q5 n T = v := by
        intro T hT
        obtain ⟨hTS, hfi⟩ := mem_filter.mp hT
        have hp := q6 hn4 (hS T hTS)
        omega
      have hSL_tri : ∀ T' ∈ SL, IsTriangulation (v + 1) T' := by
        intro T' hT'
        obtain ⟨T, hTSv, rfl⟩ := mem_image.mp hT'
        exact (q9 hn4 (hS T (mem_filter.mp hTSv).1) (hv_eq T hTSv)).1
      have hSR_tri : ∀ T' ∈ SR, IsTriangulation (n - v) T' := by
        intro T' hT'
        obtain ⟨T, hTSv, rfl⟩ := mem_image.mp hT'
        exact (q9 hn4 (hS T (mem_filter.mp hTSv).1) (hv_eq T hTSv)).2.1
      have hinj : Set.InjOn (fun T => (q7 v T, q8 n v T)) Sv := by
        intro T1 h1 T2 h2 heq
        obtain ⟨hL, hR⟩ := Prod.mk.inj heq
        have hr1 := (q9 hn4 (hS T1 (mem_filter.mp h1).1) (hv_eq T1 h1)).2.2
        have hr2 := (q9 hn4 (hS T2 (mem_filter.mp h2).1) (hv_eq T2 h2)).2.2
        rw [hr1, hr2, hL, hR]
      have hsub : Sv.image (fun T => (q7 v T, q8 n v T)) ⊆ SL ×ˢ SR := by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
      have hSL_le : SL.card ≤ catalan i := by
        have := ih (v + 1) (by omega) (by omega) SL hSL_tri
        rwa [show v + 1 - 2 = i by omega] at this
      have hSR_le : SR.card ≤ catalan (n - 3 - i) := by
        have := ih (n - v) (by omega) (by omega) SR hSR_tri
        rwa [show n - v - 2 = n - 3 - i by omega] at this
      calc Sv.card
          = (Sv.image (fun T => (q7 v T, q8 n v T))).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (SL ×ˢ SR).card := card_le_card hsub
        _ = SL.card * SR.card := card_product SL SR
        _ ≤ catalan i * catalan (n - 3 - i) := Nat.mul_le_mul hSL_le hSR_le
    · have hsub : S ⊆ {∅} := by
        intro T hT
        have hc : T.card = 0 := by
          have := (hS T hT).1
          omega
        exact mem_singleton.mpr (card_eq_zero.mp hc)
      have h1 : S.card ≤ 1 := by
        calc S.card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card := card_le_card hsub
          _ = 1 := by simp
      have hn23 : n = 2 ∨ n = 3 := by omega
      rcases hn23 with rfl | rfl
      · simpa [catalan_zero] using h1
      · simpa [catalan_one] using h1

private def q11 (a b : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((T.erase (a, b)).filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)).image (fun e => (e.1 - a, e.2 - a))

private def q12 (a b : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  let k := b - a - 1
  let g := fun z => if z ≤ a then z else z - k
  ((T.erase (a, b)).filter (fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b))).image (fun e => (g e.1, g e.2))

private lemma q13 {n a b : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : IsTriangulation n T) (habT : (a, b) ∈ T) :
    IsTriangulation (b - a + 1) (q11 a b T) ∧
    IsTriangulation (n - (b - a - 1)) (q12 a b T) ∧
    T = insert (a, b)
      ((q11 a b T).image (fun e => (e.1 + a, e.2 + a)) ∪
       (q12 a b T).image (fun e =>
         (if e.1 ≤ a then e.1 else e.1 + (b - a - 1),
          if e.2 ≤ a then e.2 else e.2 + (b - a - 1)))) := by
  have hab : IsDiagonal n (a, b) := hT.2.1 (a, b) habT
  let k : ℕ := b - a - 1
  let g : ℕ → ℕ := fun z => if z ≤ a then z else z - k
  let ginv : ℕ → ℕ := fun z => if z ≤ a then z else z + k
  let E := T.erase (a, b)
  let E1 := E.filter (fun e => a ≤ e.1 ∧ e.2 ≤ b)
  let E2 := E.filter (fun e => ¬ (a ≤ e.1 ∧ e.2 ≤ b))
  have hE2_out : ∀ e ∈ E2, (e.1 ≤ a ∨ b ≤ e.1) ∧ (e.2 ≤ a ∨ b ≤ e.2) := by
    rintro ⟨x, y⟩ he
    obtain ⟨heE, hnot⟩ := mem_filter.mp he
    have heT : (x, y) ∈ T := mem_of_mem_erase heE
    have hdiag := hT.2.1 (x, y) heT
    have hnc := hT.2.2 (a, b) habT (x, y) heT
    simp only [IsDiagonal, Cross] at hab hdiag hnc ⊢
    omega
  have h1_inj : Set.InjOn (fun e : ℕ × ℕ => (e.1 - a, e.2 - a)) E1 := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    have hd1 := hT.2.1 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
    have hd2 := hT.2.1 (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    simp only [IsDiagonal, Prod.mk.injEq] at hd1 hd2 heq ⊢
    omega
  have h2_inj : Set.InjOn (fun e : ℕ × ℕ => (g e.1, g e.2)) E2 := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    have ho1 := hE2_out (x1, y1) h1
    have ho2 := hE2_out (x2, y2) h2
    simp only [g, k, Prod.mk.injEq] at ho1 ho2 heq ⊢
    split_ifs at heq <;> omega
  have h1_D : ∀ d ∈ q11 a b T, IsDiagonal (b - a + 1) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hxyE, hin⟩ := mem_filter.mp hxy
    have hne : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
    have hdiag := hT.2.1 (x, y) (mem_of_mem_erase hxyE)
    simp only [IsDiagonal, ne_eq, Prod.mk.injEq] at hab hdiag hne hin ⊢
    omega
  have h1_C : ∀ d ∈ q11 a b T, ∀ e ∈ q11 a b T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    have hd1 := hT.2.1 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
    have hd2 := hT.2.1 (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    apply hT.2.2 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
      (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    simp only [IsDiagonal, Cross] at hd1 hd2 hcr ⊢
    omega
  have h2_D : ∀ d ∈ q12 a b T, IsDiagonal (n - k) d := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    have ho := hE2_out (x, y) hxy
    have hxyE := (mem_filter.mp hxy).1
    have hne : (x, y) ≠ (a, b) := ne_of_mem_erase hxyE
    have hdiag := hT.2.1 (x, y) (mem_of_mem_erase hxyE)
    simp only [IsDiagonal, k, ne_eq, Prod.mk.injEq] at hab hdiag hne ho ⊢
    split_ifs <;> omega
  have h2_C : ∀ d ∈ q12 a b T, ∀ e ∈ q12 a b T, ¬ Cross d e := by
    intro d hd e he hcr
    obtain ⟨⟨x1, y1⟩, h1, rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x2, y2⟩, h2, rfl⟩ := mem_image.mp he
    have ho1 := hE2_out (x1, y1) h1
    have ho2 := hE2_out (x2, y2) h2
    apply hT.2.2 (x1, y1) (mem_of_mem_erase (mem_filter.mp h1).1)
      (x2, y2) (mem_of_mem_erase (mem_filter.mp h2).1)
    have mono_reflect : ∀ u v : ℕ, (u ≤ a ∨ b ≤ u) → (v ≤ a ∨ b ≤ v) →
        g u < g v → u < v := by
      intro u v hu hv hlt
      dsimp only [g, k] at hlt
      split_ifs at hlt <;> omega
    rcases hcr with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · exact Or.inl ⟨mono_reflect _ _ ho1.1 ho2.1 c1,
        mono_reflect _ _ ho2.1 ho1.2 c2, mono_reflect _ _ ho1.2 ho2.2 c3⟩
    · exact Or.inr ⟨mono_reflect _ _ ho2.1 ho1.1 c1,
        mono_reflect _ _ ho1.1 ho2.2 c2, mono_reflect _ _ ho2.2 ho1.2 c3⟩
  have h1_le : (q11 a b T).card ≤ (b - a + 1) - 3 :=
    q0 (b - a + 1) (q11 a b T) h1_D h1_C
  have h2_le : (q12 a b T).card ≤ (n - k) - 3 :=
    q0 (n - k) (q12 a b T) h2_D h2_C
  have h1_card : (q11 a b T).card = E1.card := card_image_of_injOn h1_inj
  have h2_card : (q12 a b T).card = E2.card := card_image_of_injOn h2_inj
  have hE_sum : E1.card + E2.card = E.card :=
    card_filter_add_card_filter_not (fun e : ℕ × ℕ => a ≤ e.1 ∧ e.2 ≤ b)
  have hE_card : E.card + 1 = T.card := card_erase_add_one habT
  have h1_eq : (q11 a b T).card = (b - a + 1) - 3 := by
    have := hT.1
    simp only [IsDiagonal] at hab ⊢
    omega
  have h2_eq : (q12 a b T).card = (n - k) - 3 := by
    have := hT.1
    simp only [IsDiagonal, k] at hab ⊢
    omega
  have hrt1 : (q11 a b T).image (fun e => (e.1 + a, e.2 + a)) = E1 := by
    ext ⟨x, y⟩
    simp only [q11, mem_image]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨x', y'⟩, hxy', huv⟩, hxy⟩
      have h' := (mem_filter.mp hxy').2
      have hd' := hT.2.1 (x', y') (mem_of_mem_erase (mem_filter.mp hxy').1)
      simp only [IsDiagonal, Prod.mk.injEq] at hd' huv hxy
      have : (x', y') = (x, y) := by ext <;> omega
      rwa [← this]
    · intro hxy
      have h' := (mem_filter.mp hxy).2
      have hd := hT.2.1 (x, y) (mem_of_mem_erase (mem_filter.mp hxy).1)
      simp only [IsDiagonal] at hd
      refine ⟨(x - a, y - a), ⟨(x, y), hxy, rfl⟩, ?_⟩
      ext <;> omega
  have hrt2 : (q12 a b T).image (fun e => (ginv e.1, ginv e.2)) = E2 := by
    ext ⟨x, y⟩
    simp only [q12, mem_image]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨x', y'⟩, hxy', huv⟩, hxy⟩
      have ho := hE2_out (x', y') hxy'
      simp only [ginv, k, Prod.mk.injEq] at ho huv hxy
      have : (x', y') = (x, y) := by
        ext <;> (split_ifs at huv hxy <;> omega)
      rwa [← this]
    · intro hxy
      have ho := hE2_out (x, y) hxy
      refine ⟨(g x, g y), ⟨(x, y), hxy, rfl⟩, ?_⟩
      simp only [ginv, g, k]
      ext <;> (split_ifs <;> omega)
  refine ⟨⟨h1_eq, h1_D, h1_C⟩, ⟨h2_eq, h2_D, h2_C⟩, ?_⟩
  change T = insert (a, b) ((q11 a b T).image (fun e => (e.1 + a, e.2 + a)) ∪
    (q12 a b T).image (fun e => (ginv e.1, ginv e.2)))
  rw [hrt1, hrt2]
  have hE_union : E1 ∪ E2 = E :=
    filter_union_filter_not_eq (p := fun e : ℕ × ℕ => a ≤ e.1 ∧ e.2 ≤ b) E
  rw [hE_union, insert_erase habT]

end

theorem OMA.solution : OMA.R_mo_114646_R3.H1 := by
  intro n hn S hS ⟨⟨a, b⟩, hd⟩
  open OMA.S_mo_114646 Finset in
  by_cases hne : S.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have hab : IsDiagonal n (a, b) := (hS T₀ hT₀).2.1 (a, b) (hd T₀ hT₀)
    let m1 : ℕ := b - a + 1
    let m2 : ℕ := n - (b - a - 1)
    have hm : 3 ≤ m1 ∧ 3 ≤ m2 ∧ (m1 - 2) + (m2 - 2) - 1 = n - 3 := by
      simp only [IsDiagonal, m1, m2] at hab ⊢
      omega
    let S1 := S.image (q11 a b)
    let S2 := S.image (q12 a b)
    have hS1 : ∀ T' ∈ S1, IsTriangulation m1 T' := by
      intro T' hT'
      obtain ⟨T, hTS, rfl⟩ := mem_image.mp hT'
      exact (q13 (hS T hTS) (hd T hTS)).1
    have hS2 : ∀ T' ∈ S2, IsTriangulation m2 T' := by
      intro T' hT'
      obtain ⟨T, hTS, rfl⟩ := mem_image.mp hT'
      exact (q13 (hS T hTS) (hd T hTS)).2.1
    have hinj : Set.InjOn (fun T => (q11 a b T, q12 a b T)) S := by
      intro T1 h1 T2 h2 heq
      obtain ⟨h1eq, h2eq⟩ := Prod.mk.inj heq
      have hr1 := (q13 (hS T1 h1) (hd T1 h1)).2.2
      have hr2 := (q13 (hS T2 h2) (hd T2 h2)).2.2
      rw [hr1, hr2, h1eq, h2eq]
    have hsub : S.image (fun T => (q11 a b T, q12 a b T)) ⊆ S1 ×ˢ S2 := by
      intro p hp
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
    calc S.card
        = (S.image (fun T => (q11 a b T, q12 a b T))).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (S1 ×ˢ S2).card := card_le_card hsub
      _ = S1.card * S2.card := card_product S1 S2
      _ ≤ catalan (m1 - 2) * catalan (m2 - 2) :=
          Nat.mul_le_mul (q10 m1 (by omega) S1 hS1)
            (q10 m2 (by omega) S2 hS2)
      _ ≤ catalan ((m1 - 2) + (m2 - 2) - 1) := q4 (by omega) (by omega)
      _ = catalan (n - 3) := by rw [hm.2.2]
  · simp [not_nonempty_iff_eq_empty.mp hne]
