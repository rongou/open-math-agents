import OMAReductions.R_oeis_a343419_R2

namespace OMA.P_oeis_a343419_R2_H1

open OMA.S_oeis_a343419

/-! ## Sorted-list missing-difference fingerprint for permutations of `Fin n` -/

private def gapsList (n : ℕ) : List ℕ :=
  (List.range (n - 1)).map (· + 1)

private lemma mem_gapsList {n g : ℕ} : g ∈ gapsList n ↔ 1 ≤ g ∧ g ≤ n - 1 := by
  unfold gapsList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨g - 1, by omega, by omega⟩

private noncomputable def missA (n : ℕ) (σ : Equiv.Perm (Fin n)) : List ℕ :=
  open scoped Classical in
  (gapsList n).filter fun g =>
    decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm w < σ.symm v)

private noncomputable def missB (n : ℕ) (σ : Equiv.Perm (Fin n)) : List ℕ :=
  open scoped Classical in
  (gapsList n).filter fun g =>
    decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm v < σ.symm w)

private noncomputable def fp (n : ℕ) (σ : Equiv.Perm (Fin n)) : List ℕ × List ℕ :=
  (missA n σ, missB n σ)

private lemma mem_missA {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ} :
    g ∈ missA n σ ↔
      1 ≤ g ∧ g ≤ n - 1 ∧ ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm w < σ.symm v := by
  classical
  unfold missA
  rw [List.mem_filter, mem_gapsList, decide_eq_true_eq, and_assoc]

private lemma mem_missB {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ} :
    g ∈ missB n σ ↔
      1 ≤ g ∧ g ≤ n - 1 ∧ ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g → σ.symm v < σ.symm w := by
  classical
  unfold missB
  rw [List.mem_filter, mem_gapsList, decide_eq_true_eq, and_assoc]

private lemma list_filter_ext {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma neg_mem_diffSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ} (hg : 1 ≤ g) :
    (-(g : ℤ)) ∈ diffSet n σ ↔ ∃ v w : Fin n, (w : ℕ) = (v : ℕ) + g ∧ σ.symm v < σ.symm w := by
  simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h⟩
    dsimp only at hij h
    refine ⟨σ i, σ j, ?_, ?_⟩
    · have : ((σ j : ℕ) : ℤ) = ((σ i : ℕ) : ℤ) + (g : ℤ) := by linarith
      exact_mod_cast this
    · simp only [Equiv.symm_apply_apply]
      rcases lt_or_eq_of_le hij with hlt | hEq
      · exact hlt
      · subst hEq; omega
  · rintro ⟨v, w, hw, hlt⟩
    refine ⟨⟨σ.symm v, σ.symm w⟩, le_of_lt hlt, ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega

private lemma pos_mem_diffSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ} (hg : 1 ≤ g) :
    ((g : ℤ)) ∈ diffSet n σ ↔ ∃ v w : Fin n, (w : ℕ) = (v : ℕ) + g ∧ σ.symm w < σ.symm v := by
  simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h⟩
    dsimp only at hij h
    refine ⟨σ j, σ i, ?_, ?_⟩
    · have : ((σ i : ℕ) : ℤ) = ((σ j : ℕ) : ℤ) + (g : ℤ) := by linarith
      exact_mod_cast this
    · simp only [Equiv.symm_apply_apply]
      rcases lt_or_eq_of_le hij with hlt | hEq
      · exact hlt
      · subst hEq; omega
  · rintro ⟨v, w, hw, hlt⟩
    refine ⟨⟨σ.symm w, σ.symm v⟩, le_of_lt hlt, ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega

private lemma mem_missA_iff_notMem {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ}
    (hg1 : 1 ≤ g) (hgn : g ≤ n - 1) :
    g ∈ missA n σ ↔ (-(g : ℤ)) ∉ diffSet n σ := by
  rw [mem_missA, neg_mem_diffSet_iff σ hg1]
  simp only [hg1, hgn, true_and, not_exists, not_and]
  constructor
  · intro h v w hw hlt
    exact lt_asymm hlt (h v w hw)
  · intro h v w hw
    have hne : σ.symm v ≠ σ.symm w := fun he => by
      have := congrArg Fin.val (σ.symm.injective he); omega
    exact lt_of_le_of_ne (le_of_not_gt (h v w hw)) hne.symm

private lemma mem_missB_iff_notMem {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : ℕ}
    (hg1 : 1 ≤ g) (hgn : g ≤ n - 1) :
    g ∈ missB n σ ↔ ((g : ℤ)) ∉ diffSet n σ := by
  rw [mem_missB, pos_mem_diffSet_iff σ hg1]
  simp only [hg1, hgn, true_and, not_exists, not_and]
  constructor
  · intro h v w hw hlt
    exact lt_asymm hlt (h v w hw)
  · intro h v w hw
    have hne : σ.symm v ≠ σ.symm w := fun he => by
      have := congrArg Fin.val (σ.symm.injective he); omega
    exact lt_of_le_of_ne (le_of_not_gt (h v w hw)) hne

private lemma diffSet_eq_iff_fp_eq {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    diffSet n σ₁ = diffSet n σ₂ ↔ fp n σ₁ = fp n σ₂ := by
  classical
  constructor
  · intro h
    apply Prod.ext <;> dsimp only [fp, missA, missB] <;> apply list_filter_ext <;> intro g hg
    · obtain ⟨hg1, hgn⟩ := mem_gapsList.mp hg
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have h1 := mem_missA_iff_notMem σ₁ hg1 hgn
      have h2 := mem_missA_iff_notMem σ₂ hg1 hgn
      rw [mem_missA] at h1 h2
      rw [h] at h1
      tauto
    · obtain ⟨hg1, hgn⟩ := mem_gapsList.mp hg
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      have h1 := mem_missB_iff_notMem σ₁ hg1 hgn
      have h2 := mem_missB_iff_notMem σ₂ hg1 hgn
      rw [mem_missB] at h1 h2
      rw [h] at h1
      tauto
  · intro h
    have hA : missA n σ₁ = missA n σ₂ := congrArg Prod.fst h
    have hB : missB n σ₁ = missB n σ₂ := congrArg Prod.snd h
    have hbound : ∀ σ : Equiv.Perm (Fin n), ∀ z ∈ diffSet n σ,
        -((n - 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((n - 1 : ℕ) : ℤ) := by
      intro σ z hz
      simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨⟨i, j⟩, _, rfl⟩
      have := (σ i).isLt; have := (σ j).isLt; omega
    have hzero : ∀ σ : Equiv.Perm (Fin n), (0 : ℤ) ∈ diffSet n σ := by
      intro σ
      refine Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp, by simp⟩
    ext z
    by_cases hz0 : z = 0
    · subst hz0; simp [hzero]
    · by_cases hzpos : 0 < z
      · by_cases hle : z ≤ ((n - 1 : ℕ) : ℤ)
        · let g := z.toNat
          have hg1 : 1 ≤ g := by omega
          have hgn : g ≤ n - 1 := by omega
          have hzg : (g : ℤ) = z := by omega
          have h1 := mem_missB_iff_notMem σ₁ hg1 hgn
          have h2 := mem_missB_iff_notMem σ₂ hg1 hgn
          rw [hzg, hB] at h1
          rw [hzg] at h2
          tauto
        · constructor <;> intro hz <;> exfalso <;> linarith [(hbound _ z hz).2]
      · by_cases hge : -((n - 1 : ℕ) : ℤ) ≤ z
        · let g := (-z).toNat
          have hg1 : 1 ≤ g := by omega
          have hgn : g ≤ n - 1 := by omega
          have hzg : -(g : ℤ) = z := by omega
          have h1 := mem_missA_iff_notMem σ₁ hg1 hgn
          have h2 := mem_missA_iff_notMem σ₂ hg1 hgn
          rw [hzg, hA] at h1
          rw [hzg] at h2
          tauto
        · constructor <;> intro hz <;> exfalso <;> linarith [(hbound _ z hz).1]

private noncomputable def fpSet (n : ℕ) : Finset (List ℕ × List ℕ) :=
  open scoped Classical in
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fp n)

private lemma a343419_eq_fpSet_card {n : ℕ} (hn : 1 ≤ n) :
    a343419 n = (fpSet n).card := by
  classical
  unfold a343419 fpSet
  refine Finset.card_nbij'
    (fun s => if h : ∃ σ, diffSet n σ = s then fp n (Classical.choose h) else ([], []))
    (fun p => if h : ∃ σ, fp n σ = p then diffSet n (Classical.choose h) else ∅) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
    have hex : ∃ τ, diffSet n τ = diffSet n σ := ⟨σ, rfl⟩
    simp only [dif_pos hex]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, rfl⟩
  · intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    have hex : ∃ τ, fp n τ = fp n σ := ⟨σ, rfl⟩
    simp only [dif_pos hex]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, rfl⟩
  · intro s hs
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
    have h1 : ∃ τ, diffSet n τ = diffSet n σ := ⟨σ, rfl⟩
    simp only [dif_pos h1]
    split_ifs with h2
    · exact ((diffSet_eq_iff_fp_eq hn _ _).mpr (Classical.choose_spec h2)).trans
        (Classical.choose_spec h1)
    · exact absurd ⟨Classical.choose h1, rfl⟩ h2
  · intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    have h1 : ∃ τ, fp n τ = fp n σ := ⟨σ, rfl⟩
    simp only [dif_pos h1]
    split_ifs with h2
    · exact ((diffSet_eq_iff_fp_eq hn _ _).mp (Classical.choose_spec h2)).trans
        (Classical.choose_spec h1)
    · exact absurd ⟨Classical.choose h1, rfl⟩ h2

/-! ## Reversal symmetry and half-set reduction -/

private noncomputable def halfSet (n : ℕ) : Finset (List ℕ × List ℕ) :=
  (fpSet n).filter (fun p => p.1.contains (n - 1))

private lemma fp_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fp n (Fin.revPerm.trans σ) = ((fp n σ).2, (fp n σ).1) := by
  classical
  have hsymm : ∀ v : Fin n, (Fin.revPerm.trans σ).symm v = Fin.rev (σ.symm v) := fun v => rfl
  have hlt : ∀ a b : Fin n, Fin.rev a < Fin.rev b ↔ b < a := fun a b => Fin.rev_lt_rev
  apply Prod.ext <;> dsimp only [fp, missA, missB] <;> apply list_filter_ext <;> intro g _ <;>
    apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq, hsymm, hlt]

private lemma top_mem_xor {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (n - 1 ∈ missA n σ) ↔ (n - 1 ∉ missB n σ) := by
  have hne : σ.symm ⟨0, by omega⟩ ≠ σ.symm ⟨n - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (σ.symm.injective h); simp at this; omega
  have hkey : ∀ v w : Fin n, (w : ℕ) = (v : ℕ) + (n - 1) →
      v = ⟨0, by omega⟩ ∧ w = ⟨n - 1, by omega⟩ := by
    intro v w hw
    have hv := v.isLt; have hw' := w.isLt
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  rw [mem_missA, mem_missB]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · constructor
    · rintro ⟨_, _, h⟩
      exact absurd (h ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp)) (lt_asymm hlt)
    · intro hnot
      exfalso
      apply hnot
      refine ⟨by omega, le_rfl, fun v w hw => ?_⟩
      obtain ⟨rfl, rfl⟩ := hkey v w hw
      exact hlt
  · constructor
    · rintro _ ⟨_, _, h⟩
      exact lt_asymm hgt (h ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp))
    · intro _
      refine ⟨by omega, le_rfl, fun v w hw => ?_⟩
      obtain ⟨rfl, rfl⟩ := hkey v w hw
      exact hgt

private lemma a343419_eq_two_mul_half {n : ℕ} (hn : 2 ≤ n) :
    a343419 n = 2 * (halfSet n).card := by
  classical
  rw [a343419_eq_fpSet_card (by omega)]
  have hswap_mem : ∀ p ∈ fpSet n, p.swap ∈ fpSet n := by
    intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨Fin.revPerm.trans σ, Finset.mem_univ _, fp_revPerm σ⟩
  have hxor : ∀ p ∈ fpSet n, (n - 1 ∈ p.1 ↔ n - 1 ∉ p.2) := by
    intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    exact top_mem_xor hn σ
  have hunion : fpSet n = halfSet n ∪ (halfSet n).image Prod.swap := by
    ext p
    simp only [Finset.mem_union, halfSet, Finset.mem_filter, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hp
      by_cases h1 : n - 1 ∈ p.1
      · exact Or.inl ⟨hp, h1⟩
      · right
        have h2 : n - 1 ∈ p.2 := (hxor p hp).not_left.mp h1
        exact ⟨p.2, p.1, ⟨hswap_mem p hp, h2⟩, rfl⟩
    · rintro (⟨hp, _⟩ | ⟨a, b, ⟨hab, _⟩, rfl⟩)
      · exact hp
      · exact hswap_mem (a, b) hab
  have hdisj : Disjoint (halfSet n) ((halfSet n).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [halfSet, Finset.mem_filter, Finset.mem_image, List.contains_eq_mem,
      decide_eq_true_eq] at hp1 hp2
    obtain ⟨q, ⟨hq, hq1⟩, rfl⟩ := hp2
    exact (hxor q hq).mp hq1 hp1.2
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective]
  omega

/-! ## Algebraic closure properties and top-down pruned DFS upper bound -/

private lemma missA_add {n a b : ℕ} (σ : Equiv.Perm (Fin n))
    (ha : a ∈ missA n σ) (hb : b ∈ missA n σ) (hab : a + b < n) : a + b ∈ missA n σ := by
  obtain ⟨ha1, _, hA⟩ := (mem_missA σ).mp ha
  obtain ⟨hb1, _, hB⟩ := (mem_missA σ).mp hb
  refine (mem_missA σ).mpr ⟨by omega, by omega, fun v w hw => ?_⟩
  have hu : (v : ℕ) + a < n := by omega
  exact lt_trans (hB ⟨v.val + a, hu⟩ w (by simp; omega)) (hA v ⟨v.val + a, hu⟩ (by simp))

private lemma missB_add {n a b : ℕ} (σ : Equiv.Perm (Fin n))
    (ha : a ∈ missB n σ) (hb : b ∈ missB n σ) (hab : a + b < n) : a + b ∈ missB n σ := by
  obtain ⟨ha1, _, hA⟩ := (mem_missB σ).mp ha
  obtain ⟨hb1, _, hB⟩ := (mem_missB σ).mp hb
  refine (mem_missB σ).mpr ⟨by omega, by omega, fun v w hw => ?_⟩
  have hu : (v : ℕ) + a < n := by omega
  exact lt_trans (hA v ⟨v.val + a, hu⟩ (by simp)) (hB ⟨v.val + a, hu⟩ w (by simp; omega))

private lemma missA_missB_disjoint {n g : ℕ} (σ : Equiv.Perm (Fin n))
    (ha : g ∈ missA n σ) (hb : g ∈ missB n σ) : False := by
  obtain ⟨hg1, hgn, hA⟩ := (mem_missA σ).mp ha
  obtain ⟨_, _, hB⟩ := (mem_missB σ).mp hb
  exact lt_asymm (hA ⟨0, by omega⟩ ⟨g, by omega⟩ (by simp))
    (hB ⟨0, by omega⟩ ⟨g, by omega⟩ (by simp))

private lemma missA_missB_sum_ge {n a b : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (ha : a ∈ missA n σ) (hb : b ∈ missB n σ) : n + 1 ≤ a + b := by
  obtain ⟨ha1, han, hA⟩ := (mem_missA σ).mp ha
  obtain ⟨hb1, hbn, hB⟩ := (mem_missB σ).mp hb
  by_contra! hle
  let last : Fin n := ⟨n - 1, by omega⟩
  let x : Fin n := σ last
  have hxlast : σ.symm x = last := Equiv.symm_apply_apply σ last
  by_cases hxa : (x : ℕ) < a
  · let y : Fin n := ⟨(x : ℕ) + b, by omega⟩
    have hlt := hB x y (by simp [y])
    rw [hxlast] at hlt
    have := (σ.symm y).isLt
    exact absurd hlt (by simp [last, Fin.lt_def]; omega)
  · let y : Fin n := ⟨(x : ℕ) - a, by omega⟩
    have hlt := hA y x (by simp [y]; omega)
    rw [hxlast] at hlt
    have := (σ.symm y).isLt
    exact absurd hlt (by simp [last, Fin.lt_def]; omega)

private lemma missA_threeTerm {n a1 a2 b : ℕ} (σ : Equiv.Perm (Fin n))
    (ha1 : a1 ∈ missA n σ) (ha2 : a2 ∈ missA n σ) (hb : b ∈ missB n σ)
    (h1 : b ≤ a1) (h2 : b ≤ a2) (h3 : a1 + a2 - b < n) : a1 + a2 - b ∈ missA n σ := by
  obtain ⟨ha1p, _, hA1⟩ := (mem_missA σ).mp ha1
  obtain ⟨ha2p, _, hA2⟩ := (mem_missA σ).mp ha2
  obtain ⟨hbp, _, hB⟩ := (mem_missB σ).mp hb
  refine (mem_missA σ).mpr ⟨by omega, by omega, fun v w hw => ?_⟩
  let u1 : Fin n := ⟨(v : ℕ) + a2 - b, by omega⟩
  let u2 : Fin n := ⟨(v : ℕ) + a2, by omega⟩
  have s1 : σ.symm w < σ.symm u1 := hA1 u1 w (by dsimp [u1]; omega)
  have s2 : σ.symm u1 < σ.symm u2 := hB u1 u2 (by dsimp [u1, u2]; omega)
  have s3 : σ.symm u2 < σ.symm v := hA2 v u2 rfl
  exact lt_trans (lt_trans s1 s2) s3

private lemma missB_threeTerm {n b1 b2 a : ℕ} (σ : Equiv.Perm (Fin n))
    (hb1 : b1 ∈ missB n σ) (hb2 : b2 ∈ missB n σ) (ha : a ∈ missA n σ)
    (h1 : a ≤ b1) (h2 : a ≤ b2) (h3 : b1 + b2 - a < n) : b1 + b2 - a ∈ missB n σ := by
  have h := missA_threeTerm (Fin.revPerm.trans σ)
    (by have := congrArg Prod.fst (fp_revPerm σ); dsimp only [fp] at this; rwa [this])
    (by have := congrArg Prod.fst (fp_revPerm σ); dsimp only [fp] at this; rwa [this])
    (by have := congrArg Prod.snd (fp_revPerm σ); dsimp only [fp] at this; rwa [this])
    h1 h2 h3
  have := congrArg Prod.fst (fp_revPerm σ)
  dsimp only [fp] at this
  rwa [this] at h

private def natMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else natMem x ys

private lemma natMem_eq_true (x : ℕ) : ∀ l : List ℕ, natMem x l = true ↔ x ∈ l
  | [] => by simp [natMem]
  | y :: ys => by
    unfold natMem
    by_cases hxy : x = y
    · subst hxy; simp [Nat.beq_refl]
    · have hb : Nat.beq x y = false := Bool.eq_false_iff.mpr fun h => hxy (Nat.beq_eq.mp h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hxy, false_or]
      exact natMem_eq_true x ys

private def canAdd (n g : ℕ) (X Y : List ℕ) : Bool :=
  (Nat.ble n (2 * g) || natMem (2 * g) X) &&
  X.all (fun x => Nat.ble n (x + g) || natMem (x + g) X) &&
  Y.all (fun y1 => Y.all (fun y2 => Nat.ble n (y1 + y2 - g) || natMem (y1 + y2 - g) Y))

private def dfsCount (n : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | g + 1, A, B =>
    let g' := g + 1
    let canA := Nat.ble (n + 1) (g' + B.headD 1000)
    let canB := Nat.ble (n + 1) (A.headD 1000 + g')
    if !canA && !canB then 1
    else
      let c0 := dfsCount n g A B
      let c1 := if canA && canAdd n g' A B then dfsCount n g (g' :: A) B else 0
      let c2 := if canB && canAdd n g' B A then dfsCount n g A (g' :: B) else 0
      c0 + c1 + c2

private def dfsList (n : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | 0, A, B => [(A, B)]
  | g + 1, A, B =>
    let g' := g + 1
    let canA := Nat.ble (n + 1) (g' + B.headD 1000)
    let canB := Nat.ble (n + 1) (A.headD 1000 + g')
    if !canA && !canB then [(A, B)]
    else
      dfsList n g A B ++
      (if canA && canAdd n g' A B then dfsList n g (g' :: A) B else []) ++
      (if canB && canAdd n g' B A then dfsList n g A (g' :: B) else [])

private lemma dfsList_length (n : ℕ) : ∀ g A B, (dfsList n g A B).length = dfsCount n g A B
  | 0, A, B => rfl
  | g + 1, A, B => by
    simp only [dfsList, dfsCount]
    split_ifs <;> simp [dfsList_length, add_assoc]

private def hiPart (k : ℕ) (L : List ℕ) : List ℕ :=
  L.filter (fun x => decide (k < x))

private lemma mem_hiPart {k x : ℕ} {L : List ℕ} : x ∈ hiPart k L ↔ x ∈ L ∧ k < x := by
  simp [hiPart]

private lemma hiPart_zero_of_pos {L : List ℕ} (h : ∀ x ∈ L, 1 ≤ x) : hiPart 0 L = L := by
  unfold hiPart
  exact List.filter_eq_self.mpr fun x hx => decide_eq_true (by have := h x hx; omega)

private lemma hiPart_step_gaps {m g : ℕ} {p : ℕ → Bool} (hg : g + 1 ≤ m) :
    hiPart g (((List.range m).map (· + 1)).filter p) =
      if p (g + 1) then
        (g + 1) :: hiPart (g + 1) (((List.range m).map (· + 1)).filter p)
      else
        hiPart (g + 1) (((List.range m).map (· + 1)).filter p) := by
  have haux : ∀ k : ℕ, k ≤ m →
      hiPart g (((List.range k).map (· + 1)).filter p) =
        if g + 1 ≤ k ∧ p (g + 1) = true then
          (g + 1) :: hiPart (g + 1) (((List.range k).map (· + 1)).filter p)
        else
          hiPart (g + 1) (((List.range k).map (· + 1)).filter p) := by
    intro k hk
    induction k with
    | zero => simp [hiPart]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append,
        List.filter_cons, List.filter_nil]
      unfold hiPart at ih ⊢
      rw [List.filter_append, List.filter_append]
      rcases lt_trichotomy (k + 1) (g + 1) with hlt | hEq | hgt
      · have h1 : decide (g < k + 1) = false := decide_eq_false (by omega)
        have h2 : decide (g + 1 < k + 1) = false := decide_eq_false (by omega)
        have h3 : ¬ (g + 1 ≤ k) := by omega
        have h4 : ¬ (g + 1 ≤ k + 1) := by omega
        have ih' := ih (by omega)
        simp only [h3, false_and, ↓reduceIte] at ih'
        simp only [h4, false_and, ↓reduceIte]
        cases hpk : p (k + 1)
        · simp [ih']
        · simp only [ih', List.filter_cons, List.filter_nil, h1, h2, Bool.false_eq_true, ↓reduceIte]
      · have h1 : decide (g < k + 1) = true := decide_eq_true (by omega)
        have h2 : decide (g + 1 < k + 1) = false := decide_eq_false (by omega)
        have h3 : ¬ (g + 1 ≤ k) := by omega
        have h4 : g + 1 ≤ k + 1 := by omega
        have hnil : (((List.range k).map (· + 1)).filter p).filter (fun x => decide (g + 1 < x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [List.mem_filter, List.mem_map] at hx
          rcases hx.1 with ⟨i, hi, rfl⟩
          rw [List.mem_range] at hi
          simp; omega
        have ih' := ih (by omega)
        simp only [h3, false_and, ↓reduceIte, hnil] at ih'
        rw [ih', hnil]
        cases hpk : p (k + 1)
        · have hpg : p (g + 1) = false := by rwa [← hEq]
          simp [hpg]
        · have hpg : p (g + 1) = true := by rwa [← hEq]
          simp only [List.filter_cons, List.filter_nil, h1, h2, ↓reduceIte, Bool.false_eq_true,
            List.nil_append, h4, hpg, and_self]
          rw [hEq]
      · have h1 : decide (g < k + 1) = true := decide_eq_true (by omega)
        have h2 : decide (g + 1 < k + 1) = true := decide_eq_true (by omega)
        have h3 : g + 1 ≤ k := by omega
        have h4 : g + 1 ≤ k + 1 := by omega
        have ih' := ih (by omega)
        simp only [h3, true_and] at ih'
        simp only [h4, true_and]
        rw [ih']
        cases hpk : p (k + 1)
        · simp
        · cases hpg : p (g + 1) <;>
            simp only [↓reduceIte, Bool.false_eq_true, List.filter_cons, List.filter_nil, h1, h2,
              List.cons_append]
  have h := haux m le_rfl
  simpa [hg] using h

private lemma headD_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : l.headD 1000 ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp

private lemma mem_dfsList_aux {n : ℕ} (hn : 2 ≤ n) (hn100 : n ≤ 100) (σ : Equiv.Perm (Fin n)) :
    ∀ g, g ≤ n - 2 →
      fp n σ ∈ dfsList n g (hiPart g (missA n σ)) (hiPart g (missB n σ))
  | 0, _ => by
    have hA : hiPart 0 (missA n σ) = missA n σ :=
      hiPart_zero_of_pos fun x hx => ((mem_missA σ).mp hx).1
    have hB : hiPart 0 (missB n σ) = missB n σ :=
      hiPart_zero_of_pos fun x hx => ((mem_missB σ).mp hx).1
    simp [dfsList, fp, hA, hB]
  | g + 1, hg => by
    set A := hiPart (g + 1) (missA n σ)
    set B := hiPart (g + 1) (missB n σ)
    set g' := g + 1
    set canA := Nat.ble (n + 1) (g' + B.headD 1000)
    set canB := Nat.ble (n + 1) (A.headD 1000 + g')
    have hA_step : hiPart g (missA n σ) = if g' ∈ missA n σ then g' :: A else A := by
      classical
      have h := hiPart_step_gaps (m := n - 1) (g := g)
        (p := fun k => decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + k → σ.symm w < σ.symm v))
        (by omega)
      change hiPart g (missA n σ) =
        if decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm w < σ.symm v) then g' :: A else A at h
      rw [h]
      by_cases hmem : g' ∈ missA n σ
      · have hp : decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm w < σ.symm v) = true :=
          decide_eq_true ((mem_missA σ).mp hmem).2.2
        rw [if_pos hmem, if_pos hp]
      · have hp : decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm w < σ.symm v) = false := by
          apply decide_eq_false
          intro hall
          exact hmem ((mem_missA σ).mpr ⟨by omega, by omega, hall⟩)
        rw [if_neg hmem, hp]; rfl
    have hB_step : hiPart g (missB n σ) = if g' ∈ missB n σ then g' :: B else B := by
      classical
      have h := hiPart_step_gaps (m := n - 1) (g := g)
        (p := fun k => decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + k → σ.symm v < σ.symm w))
        (by omega)
      change hiPart g (missB n σ) =
        if decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm v < σ.symm w) then g' :: B else B at h
      rw [h]
      by_cases hmem : g' ∈ missB n σ
      · have hp : decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm v < σ.symm w) = true :=
          decide_eq_true ((mem_missB σ).mp hmem).2.2
        rw [if_pos hmem, if_pos hp]
      · have hp : decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + g' → σ.symm v < σ.symm w) = false := by
          apply decide_eq_false
          intro hall
          exact hmem ((mem_missB σ).mpr ⟨by omega, by omega, hall⟩)
        rw [if_neg hmem, hp]; rfl
    change fp n σ ∈
      if (!canA && !canB) = true then [(A, B)]
      else
        dfsList n g A B ++
        (if canA && canAdd n g' A B then dfsList n g (g' :: A) B else []) ++
        (if canB && canAdd n g' B A then dfsList n g A (g' :: B) else [])
    by_cases hstop : (!canA && !canB) = true
    · simp only [hstop, ↓reduceIte, List.mem_singleton]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstop
      have hca : g' + B.headD 1000 < n + 1 := by
        by_contra! hge
        have h1 : canA = true := Nat.ble_eq.mpr hge
        rw [hstop.1] at h1; cases h1
      have hcb : A.headD 1000 + g' < n + 1 := by
        by_contra! hge
        have h1 : canB = true := Nat.ble_eq.mpr hge
        rw [hstop.2] at h1; cases h1
      have hBne : B ≠ [] := by intro he; simp [he] at hca; omega
      have hAne : A ≠ [] := by intro he; simp [he] at hcb; omega
      have hb0 : B.headD 1000 ∈ missB n σ := (mem_hiPart.mp (headD_mem_of_ne_nil hBne)).1
      have ha0 : A.headD 1000 ∈ missA n σ := (mem_hiPart.mp (headD_mem_of_ne_nil hAne)).1
      have hAeq : A = missA n σ := by
        unfold A hiPart
        refine List.filter_eq_self.mpr fun x hx => decide_eq_true ?_
        have hsum := missA_missB_sum_ge hn σ hx hb0
        omega
      have hBeq : B = missB n σ := by
        unfold B hiPart
        refine List.filter_eq_self.mpr fun y hy => decide_eq_true ?_
        have hsum := missA_missB_sum_ge hn σ ha0 hy
        omega
      rw [hAeq, hBeq]; rfl
    · simp only [Bool.not_eq_true] at hstop
      simp only [hstop, Bool.false_eq_true, ↓reduceIte, List.mem_append]
      have ih := mem_dfsList_aux hn hn100 σ g (by omega)
      by_cases hgA : g' ∈ missA n σ
      · have hgB : g' ∉ missB n σ := fun hb => missA_missB_disjoint σ hgA hb
        rw [if_pos hgA] at hA_step
        rw [if_neg hgB] at hB_step
        rw [hA_step, hB_step] at ih
        have hcanA : canA = true := by
          unfold canA; rw [Nat.ble_eq]
          by_cases hBne : B = []
          · simp [hBne]; omega
          · exact missA_missB_sum_ge hn σ hgA (mem_hiPart.mp (headD_mem_of_ne_nil hBne)).1
        have haddA : canAdd n g' A B = true := by
          unfold canAdd
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true,
            natMem_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_cases hlt : 2 * g' < n
            · right
              exact mem_hiPart.mpr ⟨by simpa [two_mul] using missA_add σ hgA hgA (by omega), by omega⟩
            · left; omega
          · intro x hx
            obtain ⟨hxA, hxg⟩ := mem_hiPart.mp hx
            by_cases hlt : x + g' < n
            · right; exact mem_hiPart.mpr ⟨missA_add σ hxA hgA hlt, by omega⟩
            · left; omega
          · intro y1 hy1 y2 hy2
            obtain ⟨hy1B, hy1g⟩ := mem_hiPart.mp hy1
            obtain ⟨hy2B, hy2g⟩ := mem_hiPart.mp hy2
            by_cases hlt : y1 + y2 - g' < n
            · right
              exact mem_hiPart.mpr ⟨missB_threeTerm σ hy1B hy2B hgA (by omega) (by omega) hlt, by omega⟩
            · left; omega
        exact Or.inl (Or.inr (by simpa [hcanA, haddA] using ih))
      · by_cases hgB : g' ∈ missB n σ
        · rw [if_neg hgA] at hA_step
          rw [if_pos hgB] at hB_step
          rw [hA_step, hB_step] at ih
          have hcanB : canB = true := by
            unfold canB; rw [Nat.ble_eq]
            by_cases hAne : A = []
            · simp [hAne]; omega
            · exact missA_missB_sum_ge hn σ (mem_hiPart.mp (headD_mem_of_ne_nil hAne)).1 hgB
          have haddB : canAdd n g' B A = true := by
            unfold canAdd
            simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true,
              natMem_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hlt : 2 * g' < n
              · right
                exact mem_hiPart.mpr ⟨by simpa [two_mul] using missB_add σ hgB hgB (by omega), by omega⟩
              · left; omega
            · intro y hy
              obtain ⟨hyB, hyg⟩ := mem_hiPart.mp hy
              by_cases hlt : y + g' < n
              · right; exact mem_hiPart.mpr ⟨missB_add σ hyB hgB hlt, by omega⟩
              · left; omega
            · intro x1 hx1 x2 hx2
              obtain ⟨hx1A, hx1g⟩ := mem_hiPart.mp hx1
              obtain ⟨hx2A, hx2g⟩ := mem_hiPart.mp hx2
              by_cases hlt : x1 + x2 - g' < n
              · right
                exact mem_hiPart.mpr ⟨missA_threeTerm σ hx1A hx2A hgB (by omega) (by omega) hlt, by omega⟩
              · left; omega
          exact Or.inr (by simpa [hcanB, haddB] using ih)
        · rw [if_neg hgA] at hA_step
          rw [if_neg hgB] at hB_step
          rw [hA_step, hB_step] at ih
          exact Or.inl (Or.inl ih)

private lemma hiPart_top_missA {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (htop : n - 1 ∈ missA n σ) : hiPart (n - 2) (missA n σ) = [n - 1] := by
  classical
  have hstep := hiPart_step_gaps (m := n - 1) (g := n - 2)
    (p := fun k => decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + k → σ.symm w < σ.symm v))
    (by omega)
  have hnil : hiPart (n - 1) (missA n σ) = [] := by
    unfold hiPart
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := ((mem_missA σ).mp hx).2.1
    simp; omega
  have hp : decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + (n - 2 + 1) → σ.symm w < σ.symm v) = true := by
    rw [show n - 2 + 1 = n - 1 by omega]
    exact decide_eq_true ((mem_missA σ).mp htop).2.2
  have h1 : hiPart (n - 2) (missA n σ) =
      if decide (∀ v w : Fin n, (w : ℕ) = (v : ℕ) + (n - 2 + 1) → σ.symm w < σ.symm v) then
        (n - 2 + 1) :: hiPart (n - 2 + 1) (missA n σ)
      else hiPart (n - 2 + 1) (missA n σ) := by
    simpa [missA, gapsList] using hstep
  rw [h1, if_pos hp, show n - 2 + 1 = n - 1 by omega, hnil]

private lemma hiPart_top_missB {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (htop : n - 1 ∈ missA n σ) : hiPart (n - 2) (missB n σ) = [] := by
  have hnot : n - 1 ∉ missB n σ := (top_mem_xor hn σ).mp htop
  unfold hiPart
  rw [List.filter_eq_nil_iff]
  intro x hx
  have hle := ((mem_missB σ).mp hx).2.1
  have hne : x ≠ n - 1 := fun he => hnot (he ▸ hx)
  simp; omega

private lemma halfSet_card_le (n : ℕ) (hn : 2 ≤ n) (hn100 : n ≤ 100) :
    (halfSet n).card ≤ dfsCount n (n - 2) [n - 1] [] := by
  rw [← dfsList_length]
  have hsub : halfSet n ⊆ (dfsList n (n - 2) [n - 1] []).toFinset := by
    intro p hp
    simp only [halfSet, Finset.mem_filter, fpSet, Finset.mem_image, List.contains_eq_mem,
      decide_eq_true_eq] at hp
    obtain ⟨⟨σ, _, rfl⟩, htop⟩ := hp
    dsimp only [fp] at htop
    rw [List.mem_toFinset]
    have hmem := mem_dfsList_aux hn hn100 σ (n - 2) le_rfl
    rwa [hiPart_top_missA hn σ htop, hiPart_top_missB hn σ htop] at hmem
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

/-! ## Compact packed-`Nat` witness verification for lower bounds -/

private def decodePos : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, code => (code % 16) :: decodePos k (code / 16)

private lemma decodePos_length : ∀ k code, (decodePos k code).length = k
  | 0, _ => rfl
  | k + 1, code => by simp [decodePos, decodePos_length k]

private def zipGt : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => if Nat.blt b a then zipGt as bs else false
  | _, _ => true

private def zipLt : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => if Nat.blt a b then zipLt as bs else false
  | _, _ => true

private def fpMaskGo (pos : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | c :: rest, bit, acc =>
    let rem := c :: rest
    let acc1 := if zipGt pos rem then acc + bit * 16384 else acc
    let acc2 := if zipLt pos rem then acc1 + bit else acc1
    fpMaskGo pos rest (bit * 2) acc2

private def checkWitsGo (n : ℕ) (rng : List ℕ) (hasPrev : Bool) (prevKey : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (key, code) :: rest =>
    let pos := decodePos n code
    (!hasPrev || Nat.blt prevKey key) &&
    rng.all (fun i => natMem i pos) &&
    zipGt pos (pos.drop (n - 1)) &&
    Nat.beq (fpMaskGo pos pos.tail 2 0) key &&
    checkWitsGo n rng true key rest

private def checkWits (n : ℕ) (ws : List (ℕ × ℕ)) : Bool :=
  checkWitsGo n (List.range n) false 0 ws

private lemma permOfPos_exists {n : ℕ} {pos : List ℕ}
    (hlen : pos.length = n) (hsurj : (List.range n).all (fun i => natMem i pos) = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ v : Fin n, (σ.symm v : ℕ) = pos[v.val]'(by omega) := by
  simp only [List.all_eq_true, List.mem_range, natMem_eq_true] at hsurj
  have hsub : (List.range n).toFinset ⊆ pos.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hsurj x (List.mem_range.mp hx)
  have hr : (List.range n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hcard_le : n ≤ pos.toFinset.card := hr ▸ Finset.card_le_card hsub
  have hcard_eq : pos.toFinset.card = pos.length :=
    le_antisymm (List.toFinset_card_le pos) (by omega)
  have hdedup_len : pos.dedup.length = pos.length := by
    rw [← List.card_toFinset]
    exact hcard_eq
  have hnodup : pos.Nodup :=
    ((List.dedup_sublist pos).eq_of_length hdedup_len) ▸ List.nodup_dedup pos
  have hlt_all : ∀ x ∈ pos, x < n := by
    intro x hx
    by_contra hge
    have hxnot : x ∉ (List.range n).toFinset := by simp [List.mem_range]; omega
    have hss : (List.range n).toFinset ⊂ pos.toFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hxnot (heq ▸ List.mem_toFinset.mpr hx)⟩
    have := Finset.card_lt_card hss
    omega
  let f : Fin n → Fin n := fun v =>
    ⟨pos[v.val]'(by omega), hlt_all _ (List.getElem_mem (by omega))⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : pos[a.val]'(by omega) = pos[b.val]'(by omega) := Fin.ext_iff.mp hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  exact ⟨e.symm, fun v => rfl⟩

private lemma zipGt_eq_true : ∀ (l₁ l₂ : List ℕ),
    zipGt l₁ l₂ = true ↔ ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), l₂[i] < l₁[i]
  | [], _ => by simp [zipGt]
  | _ :: _, [] => by simp [zipGt]
  | a :: as, b :: bs => by
    simp only [zipGt]
    by_cases hba : b < a
    · have hblt : Nat.blt b a = true := Nat.blt_eq.mpr hba
      simp only [hblt, ↓reduceIte, zipGt_eq_true as bs]
      constructor
      · intro h i h1 h2
        cases i with
        | zero => exact hba
        | succ i => exact h i (by simpa using h1) (by simpa using h2)
      · intro h i h1 h2
        exact h (i + 1) (by simpa using h1) (by simpa using h2)
    · have hblt : Nat.blt b a = false := Bool.eq_false_iff.mpr fun h => hba (Nat.blt_eq.mp h)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hba⟩

private lemma zipLt_eq_true : ∀ (l₁ l₂ : List ℕ),
    zipLt l₁ l₂ = true ↔ ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] < l₂[i]
  | [], _ => by simp [zipLt]
  | _ :: _, [] => by simp [zipLt]
  | a :: as, b :: bs => by
    simp only [zipLt]
    by_cases hab : a < b
    · have hblt : Nat.blt a b = true := Nat.blt_eq.mpr hab
      simp only [hblt, ↓reduceIte, zipLt_eq_true as bs]
      constructor
      · intro h i h1 h2
        cases i with
        | zero => exact hab
        | succ i => exact h i (by simpa using h1) (by simpa using h2)
      · intro h i h1 h2
        exact h (i + 1) (by simpa using h1) (by simpa using h2)
    · have hblt : Nat.blt a b = false := Bool.eq_false_iff.mpr fun h => hab (Nat.blt_eq.mp h)
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab⟩

private def listPowSum : List ℕ → ℕ
  | [] => 0
  | g :: gs => 2 ^ g + listPowSum gs

private def fpKey (p : List ℕ × List ℕ) : ℕ :=
  listPowSum p.1 * 16384 + listPowSum p.2

private lemma fp_eq_filter_zip {n : ℕ} {pos : List ℕ} (hlen : pos.length = n)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ v : Fin n, (σ.symm v : ℕ) = pos[v.val]'(by omega)) :
    fp n σ =
      ((gapsList n).filter (fun g => zipGt pos (pos.drop g)),
       (gapsList n).filter (fun g => zipLt pos (pos.drop g))) := by
  classical
  unfold fp missA missB
  apply Prod.ext <;> dsimp only <;> apply list_filter_ext <;> intro g hg <;>
    apply Bool.eq_iff_iff.mpr
  · obtain ⟨hg1, hgn⟩ := mem_gapsList.mp hg
    rw [decide_eq_true_eq, zipGt_eq_true]
    constructor
    · intro h i h1 h2
      rw [List.length_drop] at h2
      have hlt : ((σ.symm ⟨i + g, by omega⟩ : Fin n) : ℕ) < ((σ.symm ⟨i, by omega⟩ : Fin n) : ℕ) :=
        h ⟨i, by omega⟩ ⟨i + g, by omega⟩ (by simp)
      rw [List.getElem_drop]
      have hgi : pos[g + i]'(by omega) = pos[i + g]'(by omega) := by congr 1; omega
      rw [hgi, ← hσ ⟨i, by omega⟩, ← hσ ⟨i + g, by omega⟩]
      exact hlt
    · intro h v w hw
      have hv : v.val < pos.length := by omega
      have hvg : v.val < (pos.drop g).length := by rw [List.length_drop]; have := w.isLt; omega
      have hlt := h v.val hv hvg
      rw [List.getElem_drop] at hlt
      have hgi : pos[g + v.val]'(by omega) = pos[w.val]'(by omega) := by congr 1; omega
      rw [hgi, ← hσ w, ← hσ v] at hlt
      exact hlt
  · obtain ⟨hg1, hgn⟩ := mem_gapsList.mp hg
    rw [decide_eq_true_eq, zipLt_eq_true]
    constructor
    · intro h i h1 h2
      rw [List.length_drop] at h2
      have hlt : ((σ.symm ⟨i, by omega⟩ : Fin n) : ℕ) < ((σ.symm ⟨i + g, by omega⟩ : Fin n) : ℕ) :=
        h ⟨i, by omega⟩ ⟨i + g, by omega⟩ (by simp)
      rw [List.getElem_drop]
      have hgi : pos[g + i]'(by omega) = pos[i + g]'(by omega) := by congr 1; omega
      rw [hgi, ← hσ ⟨i, by omega⟩, ← hσ ⟨i + g, by omega⟩]
      exact hlt
    · intro h v w hw
      have hv : v.val < pos.length := by omega
      have hvg : v.val < (pos.drop g).length := by rw [List.length_drop]; have := w.isLt; omega
      have hlt := h v.val hv hvg
      rw [List.getElem_drop] at hlt
      have hgi : pos[g + v.val]'(by omega) = pos[w.val]'(by omega) := by congr 1; omega
      rw [hgi, ← hσ w, ← hσ v] at hlt
      exact hlt

private lemma fpMaskGo_drop (pos : List ℕ) :
    ∀ (rem : List ℕ) (g acc : ℕ), rem = pos.drop g →
      fpMaskGo pos rem (2 ^ g) acc =
        acc +
        listPowSum ((List.range' g (pos.length - g)).filter (fun k => zipGt pos (pos.drop k))) * 16384 +
        listPowSum ((List.range' g (pos.length - g)).filter (fun k => zipLt pos (pos.drop k)))
  | [], g, acc, hrem => by
    have hle : pos.length ≤ g := by
      have := congrArg List.length hrem
      simp only [List.length_nil, List.length_drop] at this
      omega
    have hsub : pos.length - g = 0 := by omega
    simp [fpMaskGo, listPowSum, hsub]
  | c :: rest, g, acc, hrem => by
    have hlt : g < pos.length := by
      have := congrArg List.length hrem
      simp only [List.length_cons, List.length_drop] at this
      omega
    have hrest : rest = pos.drop (g + 1) := by
      have := congrArg List.tail hrem
      simpa [List.drop_drop, Nat.add_comm] using this
    have hsub : pos.length - g = (pos.length - (g + 1)) + 1 := by omega
    rw [hsub, List.range'_succ]
    simp only [fpMaskGo, List.filter_cons, ← hrem]
    have hpow : 2 ^ g * 2 = 2 ^ (g + 1) := (pow_succ 2 g).symm
    rw [hpow, fpMaskGo_drop pos rest (g + 1) _ hrest]
    cases zipGt pos (c :: rest) <;> cases zipLt pos (c :: rest) <;>
      simp [listPowSum, Nat.add_mul] <;> omega

private lemma gapsList_eq_range' (n : ℕ) : gapsList n = List.range' 1 (n - 1) := by
  unfold gapsList
  rw [List.range'_eq_map_range]
  simp [Nat.add_comm]

private lemma checkWitsGo_spec (n : ℕ) (hn : 2 ≤ n) :
    ∀ (ws : List (ℕ × ℕ)) (hasPrev : Bool) (prevKey : ℕ),
      checkWitsGo n (List.range n) hasPrev prevKey ws = true →
      (ws.map Prod.fst).Nodup ∧
      (hasPrev = true → ∀ k ∈ ws.map Prod.fst, prevKey < k) ∧
      (∀ w ∈ ws, ∃ p ∈ halfSet n, fpKey p = w.1)
  | [], _, _, _ => by simp
  | (key, code) :: rest, hasPrev, prevKey, h => by
    unfold checkWitsGo at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hord, hsurj⟩, htop⟩, hkey⟩, hrest⟩ := h
    obtain ⟨hnodup, hgt, hall⟩ := checkWitsGo_spec n hn rest true key hrest
    have hgt' : ∀ k ∈ rest.map Prod.fst, key < k := hgt rfl
    have hlen : (decodePos n code).length = n := decodePos_length n code
    obtain ⟨σ, hσ⟩ := permOfPos_exists hlen hsurj
    have hfp := fp_eq_filter_zip hlen hσ
    have htail : (decodePos n code).tail = (decodePos n code).drop 1 := by rw [List.drop_one]
    have hmask : fpMaskGo (decodePos n code) (decodePos n code).tail 2 0 = fpKey (fp n σ) := by
      have hm := fpMaskGo_drop (decodePos n code) (decodePos n code).tail 1 0 htail
      simp only [pow_one, zero_add, hlen, ← gapsList_eq_range' n] at hm
      rw [hm, hfp]; rfl
    have hmem_top : n - 1 ∈ (fp n σ).1 := by
      rw [hfp]; dsimp only
      rw [List.mem_filter]
      exact ⟨mem_gapsList.mpr ⟨by omega, le_rfl⟩, htop⟩
    have hmem_half : fp n σ ∈ halfSet n := by
      simp only [halfSet, Finset.mem_filter, fpSet, Finset.mem_image, List.contains_eq_mem,
        decide_eq_true_eq]
      exact ⟨⟨σ, Finset.mem_univ _, rfl⟩, hmem_top⟩
    refine ⟨?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl key (hgt' key hm), hnodup⟩
    · intro hp k hk
      have hpk : prevKey < key := hord.elim (fun h1 => by rw [hp] at h1; cases h1) id
      simp only [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hkr
      · exact hpk
      · exact lt_trans hpk (hgt' k hkr)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact ⟨fp n σ, hmem_half, hmask.symm.trans hkey⟩
      · exact hall w hwr

private lemma halfSet_card_ge_of_checkWits (n : ℕ) (hn : 2 ≤ n) (ws : List (ℕ × ℕ))
    (h : checkWits n ws = true) : ws.length ≤ (halfSet n).card := by
  classical
  obtain ⟨hnodup_keys, _, hall⟩ := checkWitsGo_spec n hn ws false 0 h
  have hsub : (ws.map Prod.fst).toFinset ⊆ (halfSet n).image fpKey := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨w, hw, rfl⟩ := hk
    obtain ⟨p, hp, hpk⟩ := hall w hw
    exact Finset.mem_image.mpr ⟨p, hp, hpk⟩
  calc
    ws.length = (ws.map Prod.fst).length := (List.length_map _).symm
    _ = (ws.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnodup_keys).symm
    _ ≤ ((halfSet n).image fpKey).card := Finset.card_le_card hsub
    _ ≤ (halfSet n).card := Finset.card_image_le

/-! ## Finite upper bounds and packed witness certificates for `2 ≤ n ≤ 15` -/

private def wits2 : List (ℕ × ℕ) := [
  (32768,1)
]

private def wits3 : List (ℕ × ℕ) := [
  (65536,33), (98304,18)
]

private def wits4 : List (ℕ × ℕ) := [
  (131072,561), (196608,306), (229376,291)
]

private def wits5 : List (ℕ × ℕ) := [
  (262144,9025), (262152,147475), (327680,12610), (393216,4930), (458752,4675), (491520,4660)
]

private def wits6 : List (ℕ × ℕ) := [
  (524288,144465), (524308,2429955), (655360,201810), (786432,78930), (786440,1265700),
  (851968,82515), (917504,74835), (983040,74580), (1015808,74565)
]

private def wits7 : List (ℕ × ℕ) := [
  (1048576,2311521), (1048592,69600021), (1048624,55968276), (1179648,3413346), (1179680,38811156),
  (1310720,3229026), (1376256,4280931), (1441792,4269411), (1572864,1262946), (1572880,21377061),
  (1703936,1320291), (1835008,1197411), (1900544,1200996), (1966080,1193316), (2031616,1193061),
  (2064384,1193046)
]

private def wits8 : List (ℕ × ℕ) := [
  (2097152,36984433), (2097236,925242628), (2359296,54613618), (2359360,907036453),
  (2621440,51664498), (2883584,68310643), (3145728,20207218), (3145744,592908358),
  (3145760,896537158), (3145776,611713333), (3276800,21309043), (3407872,21124723),
  (3473408,22176628), (3538944,22165108), (3670016,19158643), (3670032,324469318),
  (3801088,19215988), (3932160,19093108), (3997696,19096693), (4063232,19089013), (4128768,19088758),
  (4161536,19088743)
]

private def wits9 : List (ℕ × ℕ) := [
  (4194304,591751041), (4194376,18657538086), (4194504,18928005141), (4456448,877750146),
  (4456576,19061375286), (4718592,873817986), (4718720,19075852341), (4980736,1158834051),
  (4980864,14496859941), (5242880,826632066), (5373952,1096165251), (5505024,1095919491),
  (5570560,1365406596), (5767168,1092970371), (5898240,1361459076), (6029312,1361274756),
  (6291456,323315586), (6291488,10276050231), (6291520,18927911511), (6291528,10067669046),
  (6291552,14352982086), (6553600,340944771), (6815744,337995651), (7077888,354641796),
  (7340032,306538371), (7340064,9772733271), (7471104,307640196), (7602176,307455876),
  (7667712,308507781), (7733248,308496261), (7864320,305489796), (7995392,305547141),
  (8126464,305424261), (8192000,305427846), (8257536,305420166), (8323072,305419911),
  (8355840,305419896)
]

private def wits10_0 : List (ℕ × ℕ) := [
  (8388608,9468016785), (8912896,14044002450), (8913152,377994252615), (9437184,13981087890),
  (9437440,378497235270), (9568256,18545584275), (9568512,236298787110), (9961472,18541344915),
  (9961728,300667140405), (10485760,13226113170), (10485792,349831431720), (11010048,17534711955),
  (11534336,17487526035), (11665408,21783591060), (12058624,21780396180), (12582912,5173049490),
  (12582944,156087890280), (12583008,156641530710), (12583072,165432873015), (12583104,234226979415),
  (12583136,229655978310), (12845056,5459048595), (12845184,161064849735), (13107200,5455116435),
  (13369344,5740132500), (13631488,5407930515), (13762560,5677463700), (13893632,5677217940),
  (13959168,5946705045), (14155776,5674268820), (14286848,5942757525), (14417920,5942573205),
  (14680064,4904614035), (14680096,212425901640), (14680128,229663384680), (14680160,156373156695),
  (14942208,4922243220), (15204352,4919294100), (15466496,4935940245), (15728640,4887836820),
  (15728672,83073442920), (15859712,4888938645), (15990784,4888754325), (16056320,4889806230),
  (16121856,4889794710), (16252928,4886788245), (16384000,4886845590), (16515072,4886722710),
  (16580608,4886726295), (16646144,4886718615)
]
private def wits10_1 : List (ℕ × ℕ) := [
  (16711680,4886718360), (16744448,4886718345)
]
private def wits10 : List (ℕ × ℕ) := wits10_0 ++ wits10_1

private def wits11_0 : List (ℕ × ℕ) := [
  (16777216,151488268705), (16777488,7122217144840), (16777616,6917131404055),
  (16777800,7294348984375), (16778000,4851754304005), (16778056,6220339703830),
  (16778128,6221548961830), (16778176,6080215265350), (17301504,224782682530),
  (17301760,6842427417880), (17302016,7219881591640), (17302144,5026996697110),
  (17302272,5047129375510), (17825792,224704039330), (17826304,7164544001335),
  (18350080,297982724515), (18350592,6060222616615), (18874368,223697406370),
  (18874880,7164324391255), (19398656,296724433315), (19399168,4948111219255),
  (19922944,296661518755), (19923456,5979151833670), (20447232,369672817060),
  (20447744,4879642364470), (20971520,211617810850), (20971584,2631063835525),
  (21233664,280623221155), (21495808,280618305955), (22020096,280555391395), (22282240,349544090020),
  (22347776,418533053605), (22544384,349540157860), (23068672,279800416675), (23330816,348537457060),
  (23592960,348533524900), (24117248,348486338980), (24379392,417206667685), (24641536,417203718565),
  (25165824,82768791970), (25165888,6827019608185), (25165952,6840339550585),
  (25166016,4907690299480), (25166080,7190652985465), (25166096,4922878267480),
  (25166144,4923796292440), (25166208,6020001825640), (25166224,3756256657735),
  (25166272,4847306879575), (25690112,87344777635)
]
private def wits11_1 : List (ℕ × ℕ) := [
  (25690368,3681063182920), (26214400,87281863075), (26345472,91846359460), (26738688,91842120100),
  (27262976,86526888355), (27787264,90835487140), (28311552,90788301220), (28442624,95084366245),
  (28835840,95081171365), (29360128,78473824675), (29360192,4563839161720), (29360256,4847409763705),
  (29360320,3674782831720), (29622272,78759823780), (29884416,78755891620), (30146560,79040907685),
  (30408704,78708705700), (30539776,78978238885), (30670848,78977993125), (30736384,79247480230),
  (30932992,78975044005), (31064064,79243532710), (31195136,79243348390), (31457280,78205389220),
  (31457344,2501986301305), (31719424,78223018405), (31981568,78220069285), (32243712,78236715430),
  (32505856,78188612005), (32636928,78189713830), (32768000,78189529510), (32833536,78190581415),
  (32899072,78190569895), (33030144,78187563430), (33161216,78187620775), (33292288,78187497895),
  (33357824,78187501480), (33423360,78187493800), (33488896,78187493545), (33521664,78187493530)
]
private def wits11 : List (ℕ × ℕ) := wits11_0 ++ wits11_1

private def wits12_0 : List (ℕ × ℕ) := [
  (33554432,2423812299441), (34603008,3596522920626), (34603520,64258352841366),
  (34604032,115466735069271), (34604288,99196840134951), (34604544,98407137648966),
  (35651584,3595264629426), (35652608,116565802070616), (36700160,4767723592371),
  (36701184,115587258430296), (37748736,3579158502066), (37749760,134497439091561),
  (37749792,80361849641511), (38010880,4747675474611), (38011904,96827524422471),
  (38797312,4747590933171), (38798336,97874275433016), (39845888,4746584300211),
  (39846912,115659244026456), (40108032,5914832902836), (40109056,79235337526071),
  (40894464,5914765073076), (40895488,96826589559366), (41943040,3385884973746),
  (41943104,61670246581671), (41943168,110546822309721), (41943232,90678222657081),
  (42991616,4489892895411), (43122688,5593969015476), (44040192,4488886262451),
  (45088768,5592642525876), (46137344,4476806666931), (46399488,5576604228276),
  (47185920,5576536398516), (47316992,6676317555381), (48234496,5575781423796),
  (48496640,6675310615221), (49283072,6675259497141), (50331648,1324300671666),
  (50331920,90959915855976), (50332096,77496678687576), (50332232,61239423504456),
  (50332432,61139502895176), (50332608,77689972199511), (50855936,1397595085491),
  (50856448,42490170929481), (51380224,1397516442291), (51380736,78688152105576),
  (51904512,1470795127476), (51905024,59992446837336)
]
private def wits12_1 : List (ℕ × ℕ) := [
  (52428800,1396509809331), (52953088,1469536836276), (53477376,1469473921716),
  (54001664,1542485220021), (54525952,1384430213811), (54526016,89557471093416),
  (54788096,1453435624116), (55050240,1453430708916), (55574528,1453367794356),
  (55836672,1522356492981), (55902208,1591345456566), (56098816,1522352560821),
  (56623104,1452612819636), (56885248,1521349860021), (57147392,1521345927861),
  (57671680,1521298741941), (57933824,1590019070646), (58195968,1590016121526),
  (58720256,1255581194931), (58720320,91446451440246), (58720384,91915254245226),
  (58720448,73030150718871), (58720512,96323771831946), (58720528,41279274222441),
  (58720576,58804714669161), (58720640,58869780976761), (58720704,58804983043176),
  (59244544,1260157180596), (59768832,1260094266036), (59899904,1264658762421),
  (60293120,1264654523061), (60817408,1259339291316), (61341696,1263647890101),
  (61865984,1263600704181), (61997056,1267896769206), (62390272,1267893574326),
  (62914560,1251286227636), (62914624,55352364189321), (62914688,58796761302666),
  (62914752,40032216823161), (63176704,1251572226741), (63438848,1251568294581),
  (63700992,1251853310646), (63963136,1251521108661), (64094208,1251790641846),
  (64225280,1251790396086), (64290816,1252059883191), (64487424,1251787446966),
  (64618496,1252055935671), (64749568,1252055751351)
]
private def wits12_2 : List (ℕ × ℕ) := [
  (65011712,1251017792181), (65011776,21266983700106), (65273856,1251035421366),
  (65536000,1251032472246), (65798144,1251049118391), (66060288,1251001014966),
  (66191360,1251002116791), (66322432,1251001932471), (66387968,1251002984376),
  (66453504,1251002972856), (66584576,1250999966391), (66715648,1251000023736),
  (66846720,1250999900856), (66912256,1250999904441), (66977792,1250999896761),
  (67043328,1250999896506), (67076096,1250999896491)
]
private def wits12 : List (ℕ × ℕ) := wits12_0 ++ wits12_1 ++ wits12_2

private def wits13_0 : List (ℕ × ℕ) := [
  (67108864,38780996791233), (67110688,1823798614642728), (67112736,1614663872946198),
  (68157440,57545876679618), (68158464,1576704620049543), (68159488,2446551780115818),
  (68160512,1858244038050648), (69206016,57544366730178), (69207040,2051698655540793),
  (69208064,2445597725177193), (69208576,1887385536977448), (69209088,1858184641495368),
  (70254592,76308994960323), (70255616,1770291156731193), (70256640,2147364072338793),
  (70257664,1558077614367303), (71303168,57524234070978), (71305216,1882575023490138),
  (71565312,76284937022403), (71567360,1028063640275238), (72351744,76284835769283),
  (72353792,1027034133874473), (73400320,76283577478083), (73402368,2147570093376873),
  (74448896,95043927518148), (74450944,1847258047619928), (75497472,57266536033218),
  (75499520,2452139655867513), (76546048,75962713222083), (76548096,1583520496909353),
  (76677120,94658975382468), (76679168,1284616509094968), (77594624,75961454930883),
  (77596672,1864853953940553), (78643200,94657380461508), (78645248,1565786828860488),
  (79691776,75945348803523), (79693824,2149894232525673), (79953920,94637332343748),
  (79955968,1567932087257928), (80740352,94637247802308), (80742400,1285351218326328),
  (81788928,94636241169348), (81790976,1847334984723543), (82837504,113327888509893),
  (82839552,1550521959365703), (83886080,54174159580098), (83886208,2017147563894843),
  (83886336,1717971973310763), (83886464,973877545014438)
]
private def wits13_1 : List (ℕ × ℕ) := [
  (84410368,71839638989763), (84934656,71839544617923), (85983232,71838286326723),
  (86507520,89503498349508), (87031808,89503419706308), (88080384,71822180199363),
  (88342528,89483371588548), (88604672,89483365690308), (89128960,89483287047108),
  (89391104,107144461724613), (89456640,124805636732358), (90177536,89482280414148),
  (90701824,107143198518213), (91226112,107143135603653), (92274688,71628906671043),
  (92798976,89225667652548), (93323264,89225589009348), (93454336,106822339546053),
  (94371840,89224582376388), (94896128,106821075971013), (95420416,106821013056453),
  (95551488,124417495161798), (96468992,89212502780868), (96731136,106804974758853),
  (96993280,106804969843653), (97255424,124397440838598), (97517568,106804906929093),
  (97779712,124397362195398), (98566144,106804151954373), (99090432,124396351630278),
  (99614720,124396304444358), (100663296,21188810746818), (100663424,1030816864347723),
  (100663552,992558633350473), (100663680,1752392581383303), (100663808,2335110140616873),
  (100663936,1291684337430618), (100664064,1856783100753018), (100664192,1486310881821033),
  (100664320,2441333018199963), (100664352,1860529781015418), (100664448,1577905556955258),
  (100664576,1860972085190778), (100664608,1279196812808793), (100664704,1561833504772713),
  (100664832,1861130479223418), (100664864,1562076512264553), (100664960,1559965174088553),
  (100665088,1562041071702633), (100665120,1260912582471768)
]
private def wits13_2 : List (ℕ × ℕ) := [
  (100665216,1541225979126888), (101711872,22361521368003), (101712896,1560276384887913),
  (102760448,22360263076803), (102761472,1259022513324648), (103809024,23532722039748),
  (103810048,1260182153446248), (104857600,22344156949443), (105119744,23512673921988),
  (105906176,23512589380548), (106954752,23511582747588), (107216896,24679831350213),
  (108003328,24679763520453), (109051904,22150883421123), (109052032,427326731401563),
  (110100480,23254891342788), (110231552,24358967462853), (111149056,23253884709828),
  (112197632,24357640973253), (113246208,23241805114308), (113508352,24341602675653),
  (114294784,24341534845893), (114425856,25441316002758), (115343360,24340779871173),
  (115605504,25440309062598), (116391936,25440257944518), (117440512,20089299119043),
  (117440640,1746693411444903), (117440768,1770815371741563), (117440896,1188343180170873),
  (117441024,1541249091843723), (117441152,959572013556858), (117441280,1259813234480778),
  (117441408,1241119671387513), (117964800,20162593532868), (117965312,660463807108218),
  (118489088,20162514889668), (119013376,20235793574853), (119537664,20161508256708),
  (120061952,20234535283653), (120586240,20234472369093), (121110528,20307483667398),
  (121634816,20149428661188), (121896960,20218434071493), (122159104,20218429156293),
  (122683392,20218366241733), (122945536,20287354940358), (123011072,20356343903943),
  (123207680,20287351008198), (123731968,20217611267013)
]
private def wits13_3 : List (ℕ × ℕ) := [
  (123994112,20286348307398), (124256256,20286344375238), (124780544,20286297189318),
  (125042688,20355017518023), (125304832,20355014568903), (125829120,20020579642308),
  (125829248,886875447444858), (125829376,1240987887294363), (125829504,940755428329098),
  (126353408,20025155627973), (126877696,20025092713413), (127008768,20029657209798),
  (127401984,20029652970438), (127926272,20024337738693), (128450560,20028646337478),
  (128974848,20028599151558), (129105920,20032895216583), (129499136,20032892021703),
  (130023424,20016284675013), (130023552,640511711074203), (130285568,20016570674118),
  (130547712,20016566741958), (130809856,20016851758023), (131072000,20016519556038),
  (131203072,20016789089223), (131334144,20016788843463), (131399680,20017058330568),
  (131596288,20016785894343), (131727360,20017054383048), (131858432,20017054198728),
  (132120576,20016016239558), (132382720,20016033868743), (132644864,20016030919623),
  (132907008,20016047565768), (133169152,20015999462343), (133300224,20016000564168),
  (133431296,20016000379848), (133496832,20016001431753), (133562368,20016001420233),
  (133693440,20015998413768), (133824512,20015998471113), (133955584,20015998348233),
  (134021120,20015998351818), (134086656,20015998344138), (134152192,20015998343883),
  (134184960,20015998343868)
]
private def wits13 : List (ℕ × ℕ) := wits13_0 ++ wits13_1 ++ wits13_2 ++ wits13_3

private def wits14_0 : List (ℕ × ℕ) := [
  (134217728,620495948659921), (136314880,920734026874066), (136316928,21520810780435126),
  (136318976,34906618077493576), (136321024,34552303373341801), (138412032,920709867683026),
  (138414080,41877168718272571), (138416128,35014098391239241), (138417152,30480828874971961),
  (138418176,35081224515860041), (140509184,1220943919365331), (140511232,29185647782450266),
  (140513280,25059112463809846), (140515328,29732044397139031), (142606336,920387745135826),
  (142610432,34941496076129386), (144703488,1220557372308691), (144707584,34656887187752506),
  (146800640,1220537239649491), (146804736,39146346822554746), (148897792,1520702840290516),
  (148901888,34393841110599016), (150994944,916264576531666), (150995072,36409489347613291),
  (150999040,20301870874254646), (150999104,30172443102444616), (150999168,25395242916281161),
  (151519232,1215405031603411), (151523328,25623185430117706), (153092096,1215403411553491),
  (153096192,34081785495337576), (155189248,1215383278894291), (155193344,34662190025641066),
  (155713536,1514519440047316), (155717632,25350575013854281), (157286400,1514518087384276),
  (157290496,29628544894925656), (159383552,1215125580856531), (159387648,34431760713108841),
  (159907840,1514197317500116), (159911936,29854114539625561), (161480704,1514195964837076),
  (161484800,29854163755588696), (163577856,1514179858709716), (163581952,34357691120663881),
  (164102144,1813247301434581), (164106240,25053711150459976), (165675008,1813246216158421),
  (165679104,29293412289796951), (167772160,866786553281746)
]
private def wits14_1 : List (ℕ × ℕ) := [
  (167772288,19753592385731461), (167772416,32525460937271881), (167772544,32718006817659736),
  (167772672,20949760487822791), (167772800,28317680686602331), (167772928,33106003861186666),
  (167773056,28017539277719386), (169869312,1149432713886931), (171966464,1149412581227731),
  (174063616,1432054715301076), (176160768,1149154883189971), (176160896,32251660241222236),
  (178257920,1431732592753876), (180355072,1431716486626516), (182452224,1714290169658581),
  (184549376,1146062506736851), (184549504,16156071421823671), (185073664,1427610776812756),
  (186646528,1427609424149716), (188743680,1427593318022356), (189267968,1709137294179541),
  (190840832,1709136208903381), (192937984,1427400044494036), (193462272,1708879596141781),
  (195035136,1708878510865621), (197132288,1708866431270101), (197656576,1990341688999126),
  (199229440,1990340871109846), (201326592,339020971949266), (201326976,25231102172397931),
  (201327232,32487943656706216), (201327488,20662966331512186), (201327648,21001855484044651),
  (201327744,16463635102832731), (201328000,15967579266286921), (201328160,28655073830768761),
  (201328256,15951473411163721), (201328512,24393540898521976), (201328768,34256649511633546),
  (201329024,29507231790727801), (201329280,25270869525803626), (201329536,24726619572749161),
  (201329696,29762840118247546), (201329792,16285247918703226), (201330048,24992439156872041),
  (201330208,24714484317880936), (201330304,20225210432098921), (201330560,24693715075407976),
  (202375168,357785851837651), (202376192,27804727670034871)
]
private def wits14_2 : List (ℕ × ℕ) := [
  (202377216,20761049335948171), (202378240,20172745620595561), (203423744,357784341888211),
  (203425792,29768183577392266), (204472320,376548970118356), (204474368,24964421874627706),
  (205520896,357764209229011), (205522944,20760292258206346), (205783040,376524912180436),
  (205785088,15674950247109226), (206569472,376524810927316), (206571520,20180506625299306),
  (207618048,376523552636116), (207620096,24685273422812266), (208666624,395283902676181),
  (208668672,20161754797233001), (209715200,357506511191251), (210763776,376202688380116),
  (210894848,394898950540501), (211812352,376201430088916), (212860928,394897355619541),
  (213909504,376185323961556), (214171648,394877307501781), (214958080,394877222960341),
  (216006656,394876216327381), (217055232,413567863667926), (218103808,354414134738131),
  (218103936,32417287164241036), (218104064,32570665468077256), (218104192,10581483563792056),
  (218628096,372079614147796), (219152384,372079519775956), (220200960,372078261484756),
  (220725248,389743473507541), (221249536,389743394864341), (222298112,372062155357396),
  (222560256,389723346746581), (222822400,389723340848341), (223346688,389723262205141),
  (223608832,407384436882646), (223674368,425045611890391), (224395264,389722255572181),
  (224919552,407383173676246), (225443840,407383110761686), (226492416,371868881829076),
  (227016704,389465642810581), (227540992,389465564167381), (227672064,407062314704086),
  (228589568,389464557534421), (229113856,407061051129046)
]
private def wits14_3 : List (ℕ × ℕ) := [
  (229638144,407060988214486), (229769216,424657470319831), (230686720,389452477938901),
  (230948864,407044949916886), (231211008,407044945001686), (231473152,424637415996631),
  (231735296,407044882087126), (231997440,424637337353431), (232783872,407044127112406),
  (233308160,424636326788311), (233832448,424636279602391), (234881024,321428785904851),
  (234881152,32200012234758856), (234881280,19061604417115996), (234881408,28475967176448121),
  (234881536,15670034236003996), (234881664,23251203865712491), (234881792,20137401164785051),
  (234881920,15353223101568121), (234882048,10551658825712491), (234882080,20175155380622731),
  (234882176,20174293859050891), (234882304,24679208819246731), (234882432,19874281520371066),
  (234882560,20457244112074651), (234882592,15373038061159546), (234882688,19876733643732346),
  (234882816,24661819288258186), (234882944,19855924827198841), (235929600,322601496526036),
  (235930624,15089703631791226), (236978176,322600238234836), (238026752,323772697197781),
  (239075328,322584132107476), (239337472,323752649080021), (240123904,323752564538581),
  (241172480,323751557905621), (241434624,324919806508246), (242221056,324919738678486),
  (243269632,322390858579156), (243269760,23244465281448556), (244318208,323494866500821),
  (244449280,324598942620886), (245366784,323493859867861), (246415360,324597616131286),
  (247463936,323481780272341), (247726080,324581577833686), (248512512,324581510003926),
  (248643584,325681291160791), (249561088,324580755029206)
]
private def wits14_4 : List (ℕ × ℕ) := [
  (249823232,325680284220631), (250609664,325680233102551), (251658240,320329274277076),
  (251658368,23410298329327516), (251658496,19588680941340346), (251658624,18976049205434491),
  (251658752,20156042647394476), (251658880,10548490417550986), (251659008,19855861477496731),
  (251659136,15052090041845386), (252182528,320402568690901), (252706816,320402490047701),
  (253231104,320475768732886), (253755392,320401483414741), (254279680,320474510441686),
  (254803968,320474447527126), (255328256,320547458825431), (255852544,320389403819221),
  (256114688,320458409229526), (256376832,320458404314326), (256901120,320458341399766),
  (257163264,320527330098391), (257228800,320596319061976), (257425408,320527326166231),
  (257949696,320457586425046), (258211840,320526323465431), (258473984,320526319533271),
  (258998272,320526272347351), (259260416,320594992676056), (259522560,320594989726936),
  (260046848,320260554800341), (260046976,13921714811849356), (260047104,5481878622726316),
  (260047232,10248190611904411), (260571136,320265130786006), (261095424,320265067871446),
  (261226496,320269632367831), (261619712,320269628128471), (262144000,320264312896726),
  (262668288,320268621495511), (263192576,320268574309591), (263323648,320272870374616),
  (263716864,320272867179736), (264241152,320256259833046), (264241280,5444351281096876),
  (264503296,320256545832151), (264765440,320256541899991), (265027584,320256826916056),
  (265289728,320256494714071), (265420800,320256764247256)
]
private def wits14_5 : List (ℕ × ℕ) := [
  (265551872,320256764001496), (265617408,320257033488601), (265814016,320256761052376),
  (265945088,320257029541081), (266076160,320257029356761), (266338304,320255991397591),
  (266600448,320256009026776), (266862592,320256006077656), (267124736,320256022723801),
  (267386880,320255974620376), (267517952,320255975722201), (267649024,320255975537881),
  (267714560,320255976589786), (267780096,320255976578266), (267911168,320255973571801),
  (268042240,320255973629146), (268173312,320255973506266), (268238848,320255973509851),
  (268304384,320255973502171), (268369920,320255973501916), (268402688,320255973501901)
]
private def wits14 : List (ℕ × ℕ) := wits14_0 ++ wits14_1 ++ wits14_2 ++ wits14_3 ++ wits14_4 ++ wits14_5

private lemma valid_len_2 : dfsCount 2 0 [1] [] ≤ 1 := by decide +kernel
private lemma valid_len_3 : dfsCount 3 1 [2] [] ≤ 2 := by decide +kernel
private lemma valid_len_4 : dfsCount 4 2 [3] [] ≤ 4 := by decide +kernel
private lemma valid_len_5 : dfsCount 5 3 [4] [] ≤ 6 := by decide +kernel
private lemma valid_len_6 : dfsCount 6 4 [5] [] ≤ 12 := by decide +kernel
private lemma valid_len_7 : dfsCount 7 5 [6] [] ≤ 17 := by decide +kernel
private lemma valid_len_8 : dfsCount 8 6 [7] [] ≤ 31 := by decide +kernel
private lemma valid_len_9 : dfsCount 9 7 [8] [] ≤ 44 := by decide +kernel
private lemma valid_len_10 : dfsCount 10 8 [9] [] ≤ 74 := by decide +kernel
private lemma valid_len_11 : dfsCount 11 9 [10] [] ≤ 104 := by decide +kernel
private lemma valid_len_12 : dfsCount 12 10 [11] [] ≤ 180 := by decide +kernel
private lemma valid_len_13 : dfsCount 13 11 [12] [] ≤ 233 := by decide +kernel
private lemma valid_len_14 : dfsCount 14 12 [13] [] ≤ 392 := by decide +kernel
private lemma valid_len_15 : dfsCount 15 13 [14] [] ≤ 541 := by decide +kernel

private lemma wits_ok_2 : checkWits 2 wits2 = true ∧ 1 ≤ wits2.length := by decide +kernel
private lemma wits_ok_3 : checkWits 3 wits3 = true ∧ 2 ≤ wits3.length := by decide +kernel
private lemma wits_ok_4 : checkWits 4 wits4 = true ∧ 3 ≤ wits4.length := by decide +kernel
private lemma wits_ok_5 : checkWits 5 wits5 = true ∧ 6 ≤ wits5.length := by decide +kernel
private lemma wits_ok_6 : checkWits 6 wits6 = true ∧ 9 ≤ wits6.length := by decide +kernel
private lemma wits_ok_7 : checkWits 7 wits7 = true ∧ 16 ≤ wits7.length := by decide +kernel
private lemma wits_ok_8 : checkWits 8 wits8 = true ∧ 22 ≤ wits8.length := by decide +kernel
private lemma wits_ok_9 : checkWits 9 wits9 = true ∧ 37 ≤ wits9.length := by decide +kernel
private lemma wits_ok_10 : checkWits 10 wits10 = true ∧ 52 ≤ wits10.length := by decide +kernel
private lemma wits_ok_11 : checkWits 11 wits11 = true ∧ 90 ≤ wits11.length := by decide +kernel
private lemma wits_ok_12 : checkWits 12 wits12 = true ∧ 117 ≤ wits12.length := by decide +kernel
private lemma wits_ok_13 : checkWits 13 wits13 = true ∧ 196 ≤ wits13.length := by decide +kernel
private lemma wits_ok_14 : checkWits 14 wits14 = true ∧ 271 ≤ wits14.length := by decide +kernel

private lemma a343419_zero : a343419 0 = 1 := by
  unfold a343419
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 0))).card = 1 := by simp
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp hcard
  rw [hσ]; simp

private lemma a343419_one : a343419 1 = 1 := by
  unfold a343419
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 1))).card = 1 := by simp
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp hcard
  rw [hσ]; simp

private lemma step_le {n m g u l : ℕ} (hm : m = n - 1) (hg : g = n - 2)
    (hn3 : 3 ≤ n) (hn100 : n ≤ 100)
    (hu : dfsCount n g [m] [] ≤ u)
    (ws : List (ℕ × ℕ)) (hw : checkWits m ws = true ∧ l ≤ ws.length)
    (hul : u ≤ 2 * l) : a343419 n ≤ 2 * a343419 (n - 1) := by
  have hu' : dfsCount n (n - 2) [n - 1] [] ≤ u := by rwa [← hg, ← hm]
  have h1 : (halfSet n).card ≤ u := (halfSet_card_le n (by omega) hn100).trans hu'
  have h2 : l ≤ (halfSet m).card :=
    hw.2.trans (halfSet_card_ge_of_checkWits m (by omega) ws hw.1)
  rw [← hm, a343419_eq_two_mul_half (n := n) (by omega),
      a343419_eq_two_mul_half (n := m) (by omega)]
  omega

theorem main_proof : OMA.R_oeis_a343419_R2.H1 := by
  intro n hn1 hn15
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a343419_one, show (1 - 1 : ℕ) = 0 by rfl, a343419_zero]; omega
  · have hu : (halfSet 2).card ≤ 1 := by
      have h0 := halfSet_card_le 2 (by decide) (by decide)
      have h1 : dfsCount 2 (2 - 2) [2 - 1] [] ≤ 1 := valid_len_2
      exact h0.trans h1
    rw [a343419_eq_two_mul_half (n := 2) (by decide), show (2 - 1 : ℕ) = 1 by rfl, a343419_one]
    omega
  · exact step_le (n := 3) (m := 2) (g := 1) (u := 2) (l := 1) rfl rfl (by decide) (by decide) valid_len_3 wits2 wits_ok_2 (by decide)
  · exact step_le (n := 4) (m := 3) (g := 2) (u := 4) (l := 2) rfl rfl (by decide) (by decide) valid_len_4 wits3 wits_ok_3 (by decide)
  · exact step_le (n := 5) (m := 4) (g := 3) (u := 6) (l := 3) rfl rfl (by decide) (by decide) valid_len_5 wits4 wits_ok_4 (by decide)
  · exact step_le (n := 6) (m := 5) (g := 4) (u := 12) (l := 6) rfl rfl (by decide) (by decide) valid_len_6 wits5 wits_ok_5 (by decide)
  · exact step_le (n := 7) (m := 6) (g := 5) (u := 17) (l := 9) rfl rfl (by decide) (by decide) valid_len_7 wits6 wits_ok_6 (by decide)
  · exact step_le (n := 8) (m := 7) (g := 6) (u := 31) (l := 16) rfl rfl (by decide) (by decide) valid_len_8 wits7 wits_ok_7 (by decide)
  · exact step_le (n := 9) (m := 8) (g := 7) (u := 44) (l := 22) rfl rfl (by decide) (by decide) valid_len_9 wits8 wits_ok_8 (by decide)
  · exact step_le (n := 10) (m := 9) (g := 8) (u := 74) (l := 37) rfl rfl (by decide) (by decide) valid_len_10 wits9 wits_ok_9 (by decide)
  · exact step_le (n := 11) (m := 10) (g := 9) (u := 104) (l := 52) rfl rfl (by decide) (by decide) valid_len_11 wits10 wits_ok_10 (by decide)
  · exact step_le (n := 12) (m := 11) (g := 10) (u := 180) (l := 90) rfl rfl (by decide) (by decide) valid_len_12 wits11 wits_ok_11 (by decide)
  · exact step_le (n := 13) (m := 12) (g := 11) (u := 233) (l := 117) rfl rfl (by decide) (by decide) valid_len_13 wits12 wits_ok_12 (by decide)
  · exact step_le (n := 14) (m := 13) (g := 12) (u := 392) (l := 196) rfl rfl (by decide) (by decide) valid_len_14 wits13 wits_ok_13 (by decide)
  · exact step_le (n := 15) (m := 14) (g := 13) (u := 541) (l := 271) rfl rfl (by decide) (by decide) valid_len_15 wits14 wits_ok_14 (by decide)

end OMA.P_oeis_a343419_R2_H1

theorem OMA.solution : OMA.R_oeis_a343419_R2.H1 :=
  OMA.P_oeis_a343419_R2_H1.main_proof
