import OMAStatements.S_oeis_a380962

open scoped BigOperators

namespace A380962

open OMA.S_oeis_a380962

private abbrev placement (n : ℕ) := {f : Fin 8 → ℕ // IsPlacement n f}

private theorem placement_bound {n : ℕ} (f : placement n) (i : Fin 8) :
    f.val i ≤ n := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := f.property
  fin_cases i <;>
    first | (change f.val 0 ≤ n; omega) | (change f.val 1 ≤ n; omega) |
      (change f.val 2 ≤ n; omega) | (change f.val 3 ≤ n; omega) |
      (change f.val 4 ≤ n; omega) | (change f.val 5 ≤ n; omega) |
      (change f.val 6 ≤ n; omega) | (change f.val 7 ≤ n; omega)

private instance placementFinite (n : ℕ) : Finite (placement n) :=
  Finite.of_injective (fun f => fun i => (⟨f.val i, by have := placement_bound f i; omega⟩ :
    Fin (n + 1))) (by
      intro f g h
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun h i))

private def labels (x y z p q : ℤ) : Fin 8 → ℤ :=
  ![x, y, x + p, y + q, z + p + q, z + q, z, z + p]

private structure Parameters where
  x : ℤ
  y : ℤ
  z : ℤ
  p : ℤ
  q : ℤ

private def admissible (t : Parameters) : Prop :=
  0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧ 0 < t.p ∧ t.p < t.q

private def weight (t : Parameters) : ℤ := t.x + t.y + t.z + t.p + t.q

private def Good (t : Parameters) : Prop :=
  Function.Injective (labels t.x t.y t.z t.p t.q)

private abbrev canonical (n : ℕ) :=
  {t : Parameters // admissible t ∧ Good t ∧ weight t = n}

private def normalized (f : Fin 8 → ℕ) : Prop :=
  f 0 < f 2 ∧ f 1 < f 3 ∧ f 2 - f 0 < f 3 - f 1

private abbrev orderedPlacement (n : ℕ) := {f : placement n // normalized f.val}

private def canonicalParameters (g : Fin 8 → ℕ) : Parameters :=
  ⟨g 0, g 1, g 6, (g 2 : ℤ) - g 0, (g 3 : ℤ) - g 1⟩

private theorem recover_labels {n : ℕ} (f : placement n) (i : Fin 8) :
    let t := canonicalParameters f.val
    labels t.x t.y t.z t.p t.q i = (f.val i : ℤ) := by
  obtain ⟨_, _, h0, h1, h2, h3⟩ := f.property
  fin_cases i <;> simp [labels, canonicalParameters] <;> omega

private def toCanonical {n : ℕ} (f : orderedPlacement n) : canonical n :=
  ⟨canonicalParameters f.val.val, by
    obtain ⟨h02, h13, hgap⟩ := f.property
    obtain ⟨hp, hi, _, _, h2, _⟩ := f.val.property
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change (0 : ℤ) < (f.val.val 0 : ℤ); exact_mod_cast hp 0
    · change (0 : ℤ) < (f.val.val 1 : ℤ); exact_mod_cast hp 1
    · change (0 : ℤ) < (f.val.val 6 : ℤ); exact_mod_cast hp 6
    · dsimp [canonicalParameters]; omega
    · dsimp [canonicalParameters]; omega
    · intro i j h
      rw [recover_labels f.val i, recover_labels f.val j] at h
      exact hi (by exact_mod_cast h)
    · dsimp [weight, canonicalParameters]; omega⟩

private def canonLabels (t : Parameters) (i : Fin 8) : ℕ :=
  (labels t.x t.y t.z t.p t.q i).toNat

private theorem canonLabels_cast {t : Parameters} (h : admissible t) (i : Fin 8) :
    (canonLabels t i : ℤ) = labels t.x t.y t.z t.p t.q i := by
  obtain ⟨hx, hy, hz, hp, hq⟩ := h
  apply Int.toNat_of_nonneg
  fin_cases i <;> simp [labels] <;> omega

private def fromCanonical {n : ℕ} (t : canonical n) : orderedPlacement n :=
  ⟨⟨canonLabels t.val, by
    obtain ⟨ha, hi, hw⟩ := t.property
    obtain ⟨hx, hy, hz, hp, hq⟩ := ha
    let g := canonLabels t.val
    have hg (i : Fin 8) : (g i : ℤ) = labels t.val.x t.val.y t.val.z t.val.p t.val.q i :=
      canonLabels_cast t.property.1 i
    have hpos (i : Fin 8) : 0 < g i := by
      have hh := hg i
      fin_cases i <;> simp [labels] at hh ⊢ <;> omega
    have he0 := hg 0
    have he1 := hg 1
    have he2 := hg 2
    have he3 := hg 3
    have he4 := hg 4
    have he5 := hg 5
    have he6 := hg 6
    have he7 := hg 7
    simp [labels] at he0 he1 he2 he3 he4 he5 he6 he7
    unfold weight at hw
    refine ⟨hpos, ?_, ?_⟩
    · intro i j h
      apply hi
      rw [← hg, ← hg]
      exact congrArg (fun m : ℕ => (m : ℤ)) h
    · change g 0 + g 4 + g 1 = n ∧ g 1 + g 5 + g 2 = n ∧
        g 2 + g 6 + g 3 = n ∧ g 3 + g 7 + g 0 = n
      omega⟩, by
    obtain ⟨ha, _, _⟩ := t.property
    obtain ⟨hx, hy, hz, hp, hq⟩ := ha
    have he0 := canonLabels_cast t.property.1 0
    have he1 := canonLabels_cast t.property.1 1
    have he2 := canonLabels_cast t.property.1 2
    have he3 := canonLabels_cast t.property.1 3
    simp [labels] at he0 he1 he2 he3
    show canonLabels t.val 0 < canonLabels t.val 2 ∧
      canonLabels t.val 1 < canonLabels t.val 3 ∧
      canonLabels t.val 2 - canonLabels t.val 0 < canonLabels t.val 3 - canonLabels t.val 1
    omega⟩

private def canonicalEquiv (n : ℕ) : orderedPlacement n ≃ canonical n where
  toFun := toCanonical
  invFun := fromCanonical
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (labels (canonicalParameters f.val.val).x (canonicalParameters f.val.val).y
      (canonicalParameters f.val.val).z (canonicalParameters f.val.val).p
      (canonicalParameters f.val.val).q i).toNat = _
    rw [recover_labels f.val i]
    simp
  right_inv t := by
    apply Subtype.ext
    change canonicalParameters (canonLabels t.val) = t.val
    unfold canonicalParameters
    simp [canonLabels_cast t.property.1, labels]

/-- The eight symmetries act by permuting the corners and the incident sides. -/
private def perm (k : Fin 8) : Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![0, 3, 2, 1, 7, 6, 5, 4],
    ![2, 1, 0, 3, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![1, 0, 3, 2, 4, 7, 6, 5],
    ![1, 2, 3, 0, 5, 6, 7, 4],
    ![3, 0, 1, 2, 7, 4, 5, 6],
    ![3, 2, 1, 0, 6, 5, 4, 7]] k

private def rev (k : Fin 8) : Fin 8 := ![0, 1, 2, 3, 4, 6, 5, 7] k

private theorem inv_perm (k i : Fin 8) : perm k (perm (rev k) i) = i := by
  revert k i
  decide

private theorem perm_rev (k i : Fin 8) : perm (rev k) (perm k i) = i := by
  revert k i
  decide

private def sym {n : ℕ} (k : Fin 8) (f : placement n) : placement n := by
  refine ⟨fun i => f.val (perm k i), ?_⟩
  obtain ⟨hp, hi, h0, h1, h2, h3⟩ := f.property
  refine ⟨fun i => hp _, fun i j h => ?_, ?_⟩
  · have hh := congrArg (perm (rev k)) (hi h)
    simpa only [perm_rev] using hh
  · fin_cases k
    · change f.val 0 + f.val 4 + f.val 1 = n ∧
        f.val 1 + f.val 5 + f.val 2 = n ∧
        f.val 2 + f.val 6 + f.val 3 = n ∧
        f.val 3 + f.val 7 + f.val 0 = n
      omega
    · change f.val 0 + f.val 7 + f.val 3 = n ∧
        f.val 3 + f.val 6 + f.val 2 = n ∧
        f.val 2 + f.val 5 + f.val 1 = n ∧
        f.val 1 + f.val 4 + f.val 0 = n
      omega
    · change f.val 2 + f.val 5 + f.val 1 = n ∧
        f.val 1 + f.val 4 + f.val 0 = n ∧
        f.val 0 + f.val 7 + f.val 3 = n ∧
        f.val 3 + f.val 6 + f.val 2 = n
      omega
    · change f.val 2 + f.val 6 + f.val 3 = n ∧
        f.val 3 + f.val 7 + f.val 0 = n ∧
        f.val 0 + f.val 4 + f.val 1 = n ∧
        f.val 1 + f.val 5 + f.val 2 = n
      omega
    · change f.val 1 + f.val 4 + f.val 0 = n ∧
        f.val 0 + f.val 7 + f.val 3 = n ∧
        f.val 3 + f.val 6 + f.val 2 = n ∧
        f.val 2 + f.val 5 + f.val 1 = n
      omega
    · change f.val 1 + f.val 5 + f.val 2 = n ∧
        f.val 2 + f.val 6 + f.val 3 = n ∧
        f.val 3 + f.val 7 + f.val 0 = n ∧
        f.val 0 + f.val 4 + f.val 1 = n
      omega
    · change f.val 3 + f.val 7 + f.val 0 = n ∧
        f.val 0 + f.val 4 + f.val 1 = n ∧
        f.val 1 + f.val 5 + f.val 2 = n ∧
        f.val 2 + f.val 6 + f.val 3 = n
      omega
    · change f.val 3 + f.val 6 + f.val 2 = n ∧
        f.val 2 + f.val 5 + f.val 1 = n ∧
        f.val 1 + f.val 4 + f.val 0 = n ∧
        f.val 0 + f.val 7 + f.val 3 = n
      omega

private def gap (f : Fin 8 → ℕ) (i j : Fin 8) : ℤ := |(f i : ℤ) - f j|

private def classify (f : Fin 8 → ℕ) : Fin 8 :=
  if gap f 2 0 < gap f 3 1 then
    if f 0 < f 2 then if f 1 < f 3 then 0 else 1
    else if f 1 < f 3 then 2 else 3
  else
    if f 0 < f 2 then if f 1 < f 3 then 4 else 5
    else if f 1 < f 3 then 6 else 7

private theorem normalize {n : ℕ} (f : placement n) :
    normalized (sym (rev (classify f.val)) f).val := by
  let g := f.val
  change normalized (sym (rev (classify g)) f).val
  obtain ⟨_, hi, h0, h1, h2, h3⟩ := f.property
  have hn (i j : Fin 8) (h : i ≠ j) : g i ≠ g j := fun e => h (hi e)
  have hn02 := hn 0 2 (by decide)
  have hn13 := hn 1 3 (by decide)
  have hn46 := hn 4 6 (by decide)
  have hn57 := hn 5 7 (by decide)
  change g 0 + g 4 + g 1 = n at h0
  change g 1 + g 5 + g 2 = n at h1
  change g 2 + g 6 + g 3 = n at h2
  change g 3 + g 7 + g 0 = n at h3
  have abs_gap (a b : ℕ) :
      |(b : ℤ) - a| = if a < b then (b : ℤ) - a else (a : ℤ) - b := by
    split_ifs with h
    · exact abs_of_nonneg (by omega)
    · rw [abs_of_nonpos (by omega)]; omega
  by_cases hz : gap g 2 0 < gap g 3 1 <;> by_cases hx : g 0 < g 2 <;>
    by_cases hy : g 1 < g 3 <;> simp only [classify, hx, hy, hz, if_true, if_false] <;>
    unfold gap at hz <;> rw [abs_gap, abs_gap] at hz <;>
    simp only [hx, hy, if_true, if_false] at hz
  · change g 0 < g 2 ∧ g 1 < g 3 ∧ g 2 - g 0 < g 3 - g 1
    omega
  · change g 0 < g 2 ∧ g 3 < g 1 ∧ g 2 - g 0 < g 1 - g 3
    omega
  · change g 2 < g 0 ∧ g 1 < g 3 ∧ g 0 - g 2 < g 3 - g 1
    omega
  · change g 2 < g 0 ∧ g 3 < g 1 ∧ g 0 - g 2 < g 1 - g 3
    omega
  · change g 1 < g 3 ∧ g 0 < g 2 ∧ g 3 - g 1 < g 2 - g 0
    omega
  · change g 3 < g 1 ∧ g 0 < g 2 ∧ g 1 - g 3 < g 2 - g 0
    omega
  · change g 1 < g 3 ∧ g 2 < g 0 ∧ g 3 - g 1 < g 0 - g 2
    omega
  · change g 3 < g 1 ∧ g 2 < g 0 ∧ g 1 - g 3 < g 0 - g 2
    omega

private theorem classify_sym {n : ℕ} (f : orderedPlacement n) (k : Fin 8) :
    classify (sym k f.val).val = k := by
  let g := f.val.val
  have h : normalized g := f.property
  obtain ⟨hx, hy, hz⟩ := h
  have hs : gap g 2 0 < gap g 3 1 := by
    unfold gap
    rw [abs_of_nonneg (by omega : 0 ≤ (g 2 : ℤ) - g 0),
      abs_of_nonneg (by omega : 0 ≤ (g 3 : ℤ) - g 1)]
    omega
  have gap_comm (i j : Fin 8) : gap g i j = gap g j i := abs_sub_comm _ _
  fin_cases k
  · change (if gap g 2 0 < gap g 3 1 then
        if g 0 < g 2 then if g 1 < g 3 then 0 else 1
        else if g 1 < g 3 then 2 else 3
      else if g 0 < g 2 then if g 1 < g 3 then 4 else 5
        else if g 1 < g 3 then 6 else 7) = (0 : Fin 8)
    simp [hx, hy, not_lt_of_gt hx, not_lt_of_gt hy, hs, not_lt_of_gt hs]
  · change (if gap g 2 0 < gap g 1 3 then
        if g 0 < g 2 then if g 3 < g 1 then 0 else 1
        else if g 3 < g 1 then 2 else 3
      else if g 0 < g 2 then if g 3 < g 1 then 4 else 5
        else if g 3 < g 1 then 6 else 7) = (1 : Fin 8)
    simp [gap_comm 1 3, hx, hy, not_lt_of_gt hx, not_lt_of_gt hy, hs, not_lt_of_gt hs]
  · change (if gap g 0 2 < gap g 3 1 then
        if g 2 < g 0 then if g 1 < g 3 then 0 else 1
        else if g 1 < g 3 then 2 else 3
      else if g 2 < g 0 then if g 1 < g 3 then 4 else 5
        else if g 1 < g 3 then 6 else 7) = (2 : Fin 8)
    simp [gap_comm 0 2, hx, hy, not_lt_of_gt hx, not_lt_of_gt hy, hs, not_lt_of_gt hs]
  · change (if gap g 0 2 < gap g 1 3 then
        if g 2 < g 0 then if g 3 < g 1 then 0 else 1
        else if g 3 < g 1 then 2 else 3
      else if g 2 < g 0 then if g 3 < g 1 then 4 else 5
        else if g 3 < g 1 then 6 else 7) = (3 : Fin 8)
    simp [gap_comm 0 2, gap_comm 1 3, hx, hy, not_lt_of_gt hx, not_lt_of_gt hy, hs, not_lt_of_gt hs]
  · change (if gap g 3 1 < gap g 2 0 then
        if g 1 < g 3 then if g 0 < g 2 then 0 else 1
        else if g 0 < g 2 then 2 else 3
      else if g 1 < g 3 then if g 0 < g 2 then 4 else 5
        else if g 0 < g 2 then 6 else 7) = (4 : Fin 8)
    simp [hx, hy, not_lt_of_gt hy, not_lt_of_gt hx, hs, not_lt_of_gt hs]
  · change (if gap g 3 1 < gap g 0 2 then
        if g 1 < g 3 then if g 2 < g 0 then 0 else 1
        else if g 2 < g 0 then 2 else 3
      else if g 1 < g 3 then if g 2 < g 0 then 4 else 5
        else if g 2 < g 0 then 6 else 7) = (5 : Fin 8)
    simp [gap_comm 0 2, hx, hy, not_lt_of_gt hy, not_lt_of_gt hx, hs, not_lt_of_gt hs]
  · change (if gap g 1 3 < gap g 2 0 then
        if g 3 < g 1 then if g 0 < g 2 then 0 else 1
        else if g 0 < g 2 then 2 else 3
      else if g 3 < g 1 then if g 0 < g 2 then 4 else 5
        else if g 0 < g 2 then 6 else 7) = (6 : Fin 8)
    simp [gap_comm 1 3, hx, hy, not_lt_of_gt hy, not_lt_of_gt hx, hs, not_lt_of_gt hs]
  · change (if gap g 1 3 < gap g 0 2 then
        if g 3 < g 1 then if g 2 < g 0 then 0 else 1
        else if g 2 < g 0 then 2 else 3
      else if g 3 < g 1 then if g 2 < g 0 then 4 else 5
        else if g 2 < g 0 then 6 else 7) = (7 : Fin 8)
    simp [gap_comm 1 3, gap_comm 0 2, hx, hy, not_lt_of_gt hy, not_lt_of_gt hx, hs, not_lt_of_gt hs]

private def symmetryEquiv (n : ℕ) : placement n ≃ Fin 8 × orderedPlacement n where
  toFun f := (classify f.val, ⟨sym (rev (classify f.val)) f, normalize f⟩)
  invFun kf := sym kf.1 kf.2.val
  left_inv f := by
    apply Subtype.ext
    funext i
    exact congrArg f.val (perm_rev (classify f.val) i)
  right_inv kf := by
    obtain ⟨k, f⟩ := kf
    have hc := classify_sym f k
    simp only [hc]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg f.val.val (inv_perm k i)

private theorem a_eq_card (n : ℕ) : a n = (Nat.card (canonical n) : ℤ) := by
  have h := Nat.card_congr ((symmetryEquiv n).trans (Equiv.prodCongr (Equiv.refl _) (canonicalEquiv n)))
  rw [Nat.card_prod, Nat.card_fin] at h
  unfold a
  change ((Nat.card (placement n) / 8 : ℕ) : ℤ) = _
  rw [h, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 8)]

open PowerSeries
private abbrev PS := PowerSeries ℤ

private abbrev Level {α : Type} (w : α → ℕ) (n : ℕ) := {a : α // w a = n}

private noncomputable def gen {α : Type} (w : α → ℕ) : PS :=
  PowerSeries.mk (fun n => (Nat.card (Level w n) : ℤ))

private theorem gen_congr {α β : Type} (f : α ≃ β) (w : α → ℕ) (v : β → ℕ)
    (h : ∀ a, v (f a) = w a) : gen w = gen v := by
  ext n
  simp only [gen, coeff_mk]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun a => ⟨f a.val, (h a.val).trans a.property⟩
      invFun := fun b => ⟨f.symm b.val, by rw [← h, f.apply_symm_apply, b.property]⟩
      left_inv := fun a => Subtype.ext (f.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (f.apply_symm_apply b.val) }

private def prodLevel {α β : Type} (w : α → ℕ) (v : β → ℕ) (n : ℕ) :
    Level (fun ab : α × β => w ab.1 + v ab.2) n ≃
      Σ s : ↥(Finset.HasAntidiagonal.antidiagonal n), Level w s.val.1 × Level v s.val.2 where
  toFun a := ⟨⟨(w a.val.1, v a.val.2), Finset.HasAntidiagonal.mem_antidiagonal.mpr a.property⟩,
    ⟨⟨a.val.1, rfl⟩, ⟨a.val.2, rfl⟩⟩⟩
  invFun a := ⟨(a.2.1.val, a.2.2.val), by
    change w a.2.1.val + v a.2.2.val = n
    rw [a.2.1.property, a.2.2.property]
    exact Finset.HasAntidiagonal.mem_antidiagonal.mp a.1.property⟩
  left_inv a := by cases a; rfl
  right_inv a := by
    obtain ⟨⟨⟨i, j⟩, h⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ := a
    change w a = i at ha
    change v b = j at hb
    subst i
    subst j
    rfl

private instance prodLevelFinite {α β : Type} {w : α → ℕ} {v : β → ℕ}
    [∀ n, Finite (Level w n)] [∀ n, Finite (Level v n)] (n : ℕ) :
    Finite (Level (fun ab : α × β => w ab.1 + v ab.2) n) :=
  Finite.of_equiv _ (prodLevel w v n).symm

private theorem gen_prod {α β : Type} (w : α → ℕ) (v : β → ℕ)
    [∀ n, Finite (Level w n)] [∀ n, Finite (Level v n)] :
    gen (fun ab : α × β => w ab.1 + v ab.2) = gen w * gen v := by
  ext n
  rw [coeff_mul]
  simp only [gen, coeff_mk]
  rw [Nat.card_congr (prodLevel w v n), Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  exact Finset.sum_coe_sort _ (fun x : ℕ × ℕ =>
    (Nat.card (Level w x.1) : ℤ) * (Nat.card (Level v x.2) : ℤ))

private instance constLevelFinite (k n : ℕ) : Finite (Level (fun _ : Unit => k) n) :=
  Finite.of_injective Subtype.val Subtype.val_injective

private theorem gen_const (k : ℕ) : gen (fun _ : Unit => k) = (X : PS)^k := by
  ext n
  rw [gen, coeff_mk, coeff_X_pow]
  by_cases h : k = n
  · subst n
    rw [Nat.card_congr (show Level (fun _ : Unit => k) k ≃ Unit from
      { toFun := Subtype.val
        invFun := fun a => ⟨a, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })]
    simp
  · haveI : IsEmpty (Level (fun _ : Unit => k) n) := ⟨fun a => h a.property⟩
    simp [h, Ne.symm h]

private abbrev Axis (d : ℕ) := {k : ℕ // d = 0 → k = 0}

private def axisWeight (d : ℕ) (k : Axis d) : ℕ := d * k.val

private instance axisLevelFinite (d n : ℕ) : Finite (Level (axisWeight d) n) := by
  apply Finite.of_injective
    (fun k : Level (axisWeight d) n => (⟨k.val.val, by
      have hk := k.property
      change d * k.val.val = n at hk
      by_cases h : d = 0
      · rw [k.val.property h]; omega
      · have := Nat.mul_le_mul_right k.val.val (show 1 ≤ d by omega)
        omega⟩ : Fin (n + 1)))
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg Fin.val h))

private noncomputable def geom (d : ℕ) : PS := gen (axisWeight d)

private theorem coeff_geom (d n : ℕ) :
    coeff n (geom d) = if (if d = 0 then n = 0 else d ∣ n) then 1 else 0 := by
  classical
  unfold geom gen
  rw [coeff_mk]
  have atMost (i j : Level (axisWeight d) n) : i = j := by
    apply Subtype.ext
    apply Subtype.ext
    by_cases h : d = 0
    · rw [i.val.property h, j.val.property h]
    · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h)
      exact i.property.trans j.property.symm
  haveI : Subsingleton (Level (axisWeight d) n) := ⟨atMost⟩
  have hcondition : (if d = 0 then n = 0 else d ∣ n) ↔ Nonempty (Level (axisWeight d) n) := by
    by_cases hd : d = 0
    · subst d
      simp only [if_true]
      constructor
      · intro h
        exact ⟨⟨⟨0, fun _ => rfl⟩, by simp [axisWeight, h]⟩⟩
      · rintro ⟨a⟩
        simpa [axisWeight] using a.property.symm
    · rw [if_neg hd]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨⟨⟨m, fun h => (hd h).elim⟩, hm.symm⟩⟩
      · rintro ⟨a⟩
        exact ⟨a.val.val, a.property.symm⟩
  rw [if_congr hcondition rfl rfl]
  by_cases h : Nonempty (Level (axisWeight d) n)
  · letI : Unique (Level (axisWeight d) n) := uniqueOfSubsingleton (Classical.choice h)
    simp [h]
  · letI : IsEmpty (Level (axisWeight d) n) := not_nonempty_iff.mp h
    simp [h]

private theorem geom_zero : geom 0 = 1 := by
  ext n
  simp [coeff_geom, coeff_one]

private theorem geom_mul (d : ℕ) (hd : d ≠ 0) : (1 - (X : PS)^d) * geom d = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one, coeff_geom, if_neg hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  by_cases hh : d ≤ n
  · rw [if_pos hh, if_neg (by omega : n ≠ 0)]
    simp [Nat.dvd_sub_iff_left hh (dvd_refl d)]
  · rw [if_neg hh, sub_zero]
    have h : d ∣ n ↔ n = 0 :=
      ⟨fun hv => by by_contra hn; exact hh (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv),
        fun hn => hn ▸ dvd_zero d⟩
    simp [h]

/-- The gap coordinates are positive integral combinations of consecutive rays. -/
private inductive Cone
  | low | ray | high
  deriving DecidableEq

private abbrev Form := ℤ × ℤ

private def pForm : Cone → Form
  | .low => (1, 1)
  | .ray => (1, 0)
  | .high => (1, 0)

private def qForm : Cone → Form
  | .low => (1, 2)
  | .ray => (2, 0)
  | .high => (2, 1)

private def vShift (c : Cone) : ℕ := if c = .ray then 0 else 1

private def evalForm (u v : ℤ) (f : Form) : ℤ := f.1 * u + f.2 * v

private theorem ev_add (u v : ℤ) (f g : Form) :
    evalForm u v (f + g) = evalForm u v f + evalForm u v g := by
  change (f.1 + g.1) * u + (f.2 + g.2) * v = _
  unfold evalForm
  ring

private theorem ev_sub (u v : ℤ) (f g : Form) :
    evalForm u v (f - g) = evalForm u v f - evalForm u v g := by
  change (f.1 - g.1) * u + (f.2 - g.2) * v = _
  unfold evalForm
  ring

private theorem ev_neg (u v : ℤ) (f : Form) :
    evalForm u v (-f) = -evalForm u v f := by
  change (-f.1) * u + (-f.2) * v = _
  unfold evalForm
  ring

private theorem ev_zero (u v : ℤ) : evalForm u v 0 = 0 := by
  change 0 * u + 0 * v = 0
  ring

private theorem ev_three (u v : ℤ) (f : Form) :
    evalForm u v (f + f + f) = 3 * evalForm u v f := by
  simp only [ev_add]
  ring

private structure Cell where
  u : ℤ
  v : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

private def Valid (c : Cone) (t : Cell) : Prop :=
  0 < t.u ∧ (if c = .ray then t.v = 0 else 0 < t.v) ∧
    0 < t.x ∧ 0 < t.y ∧ 0 < t.z

private def cellParameters (c : Cone) (t : Cell) : Parameters :=
  ⟨t.x, t.y, t.z, evalForm t.u t.v (pForm c), evalForm t.u t.v (qForm c)⟩

private abbrev cellSpace (c : Cone) := {t : Cell // Valid c t}

private def cellWeight (c : Cone) (t : cellSpace c) : ℕ :=
  (weight (cellParameters c t.val)).toNat

private theorem cell_admissible (c : Cone) (t : cellSpace c) :
    admissible (cellParameters c t.val) := by
  obtain ⟨hu, hv, hx, hy, hz⟩ := t.property
  refine ⟨hx, hy, hz, ?_, ?_⟩ <;> cases c <;>
    simp [cellParameters, evalForm, pForm, qForm] <;> simp at hv <;> omega

private theorem cellWeight_cast (c : Cone) (t : cellSpace c) :
    (cellWeight c t : ℤ) = weight (cellParameters c t.val) := by
  obtain ⟨hx, hy, hz, hp, hq⟩ := cell_admissible c t
  apply Int.toNat_of_nonneg
  unfold weight
  omega

private theorem cellWeight_formula (c : Cone) (t : cellSpace c) :
    (cellWeight c t : ℤ) =
      t.val.x + t.val.y + t.val.z + evalForm t.val.u t.val.v (pForm c + qForm c) := by
  rw [cellWeight_cast, ev_add]
  simp only [weight, cellParameters]
  omega

private instance finiteCells (c : Cone) (n : ℕ) : Finite (Level (cellWeight c) n) := by
  have bound (t : Level (cellWeight c) n) :
      0 ≤ t.val.val.u ∧ t.val.val.u ≤ n ∧ 0 ≤ t.val.val.v ∧ t.val.val.v ≤ n ∧
      0 ≤ t.val.val.x ∧ t.val.val.x ≤ n ∧ 0 ≤ t.val.val.y ∧ t.val.val.y ≤ n ∧
      0 ≤ t.val.val.z ∧ t.val.val.z ≤ n := by
    have hh := cellWeight_formula c t.val
    rw [t.property] at hh
    obtain ⟨hu, hv, hx, hy, hz⟩ := t.val.property
    cases c <;> simp [pForm, qForm, ev_add, evalForm] at hh <;> simp at hv <;> omega
  let f (t : Level (cellWeight c) n) : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    let h := bound t
    (⟨t.val.val.u.toNat, by omega⟩, ⟨t.val.val.v.toNat, by omega⟩,
      ⟨t.val.val.x.toNat, by omega⟩, ⟨t.val.val.y.toNat, by omega⟩,
      ⟨t.val.val.z.toNat, by omega⟩)
  apply Finite.of_injective f
  intro a b hab
  have ha := bound a
  have hb := bound b
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hab
  obtain ⟨hu, hv, hx, hy, hz⟩ := hab
  apply Subtype.ext
  apply Subtype.ext
  cases ha' : a.val.val
  cases hb' : b.val.val
  simp_all only [Cell.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private abbrev Restrict (c : Cone) (P : Cell → Prop) := {t : cellSpace c // P t.val}

private def rweight (c : Cone) (P : Cell → Prop) (t : Restrict c P) : ℕ := cellWeight c t.val

private noncomputable def countSeries (c : Cone) (P : Cell → Prop) : PS := gen (rweight c P)

private theorem coeff_countSeries (c : Cone) (P : Cell → Prop) (n : ℕ)
    [DecidablePred P] [Fintype (Level (cellWeight c) n)] :
    coeff n (countSeries c P) =
      ∑ t : Level (cellWeight c) n, if P t.val.val then 1 else 0 := by
  classical
  have e : Level (rweight c P) n ≃ {t : Level (cellWeight c) n // P t.val.val} :=
    { toFun := fun t => ⟨⟨t.val.val, t.property⟩, t.val.property⟩
      invFun := fun t => ⟨⟨t.val.val, t.property⟩, t.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [countSeries, gen, coeff_mk, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_boole]

/-- The three sets of differences that cause a collision between label families. -/
private def A (p q : Form) : Finset Form := {0, q, -p, q - p}
private def B (p q : Form) : Finset Form := {-p, 0, p, q - p, q, p + q}
private def Cc (p q : Form) : Finset Form := {-q, p - q, 0, p, q, p + q}

private def A₀ (c : Cone) := A (pForm c) (qForm c)
private def B₀ (c : Cone) := B (pForm c) (qForm c)
private def C₀ (c : Cone) := Cc (pForm c) (qForm c)

private abbrev Hits (F : Finset Form) (u v d : ℤ) := ∃ f ∈ F, evalForm u v f = d

private theorem hits_insert (f : Form) (F : Finset Form) (u v d : ℤ) :
    Hits (insert f F) u v d ↔ evalForm u v f = d ∨ Hits F u v d := by
  constructor
  · rintro ⟨a, ha, he⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inl he
    · exact Or.inr ⟨a, ha, he⟩
  · rintro (he | ⟨a, ha, he⟩)
    · exact ⟨f, Finset.mem_insert_self _ _, he⟩
    · exact ⟨a, Finset.mem_insert_of_mem ha, he⟩

private theorem hits_singleton (f : Form) (u v d : ℤ) :
    Hits {f} u v d ↔ evalForm u v f = d := by
  constructor
  · rintro ⟨a, ha, he⟩
    exact (Finset.mem_singleton.mp ha) ▸ he
  · intro he
    exact ⟨f, Finset.mem_singleton_self _, he⟩

private theorem good_iff (c : Cone) (t : cellSpace c) :
    Good (cellParameters c t.val) ↔
      ¬ Hits (A₀ c) t.val.u t.val.v (t.val.x - t.val.y) ∧
      ¬ Hits (B₀ c) t.val.u t.val.v (t.val.x - t.val.z) ∧
      ¬ Hits (C₀ c) t.val.u t.val.v (t.val.y - t.val.z) := by
  let p := evalForm t.val.u t.val.v (pForm c)
  let q := evalForm t.val.u t.val.v (qForm c)
  let x := t.val.x
  let y := t.val.y
  let z := t.val.z
  have ha := cell_admissible c t
  have hp : 0 < p := ha.2.2.2.1
  have hq : p < q := ha.2.2.2.2
  change Function.Injective (labels x y z p q) ↔
    ¬ Hits (A₀ c) t.val.u t.val.v (x - y) ∧
      ¬ Hits (B₀ c) t.val.u t.val.v (x - z) ∧
      ¬ Hits (C₀ c) t.val.u t.val.v (y - z)
  simp only [A₀, B₀, C₀, A, B, Cc, hits_insert, hits_singleton, ev_add, ev_sub, ev_neg, ev_zero,
    ← show p = evalForm t.val.u t.val.v (pForm c) from rfl,
    ← show q = evalForm t.val.u t.val.v (qForm c) from rfl]
  push Not
  constructor
  · intro h
    have ne (i j : Fin 8) (hij : i ≠ j) : labels x y z p q i ≠ labels x y z p q j :=
      fun hh => hij (h hh)
    have h01 := ne 0 1 (by decide)
    have h03 := ne 0 3 (by decide)
    have h21 := ne 2 1 (by decide)
    have h23 := ne 2 3 (by decide)
    have h04 := ne 0 4 (by decide)
    have h05 := ne 0 5 (by decide)
    have h06 := ne 0 6 (by decide)
    have h07 := ne 0 7 (by decide)
    have h24 := ne 2 4 (by decide)
    have h25 := ne 2 5 (by decide)
    have h26 := ne 2 6 (by decide)
    have h27 := ne 2 7 (by decide)
    have h14 := ne 1 4 (by decide)
    have h15 := ne 1 5 (by decide)
    have h16 := ne 1 6 (by decide)
    have h17 := ne 1 7 (by decide)
    have h34 := ne 3 4 (by decide)
    have h35 := ne 3 5 (by decide)
    have h36 := ne 3 6 (by decide)
    have h37 := ne 3 7 (by decide)

    simp [labels] at h01 h03 h21 h23 h04 h05 h06 h07 h24 h25 h26 h27 h14 h15 h16 h17 h34 h35 h36 h37
    repeat' apply And.intro
    all_goals omega
  · rintro ⟨hA, hB, hC⟩ i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso; simp [labels] at h; omega

private def Compatible (f g : Form) : Prop :=
  (f.1 ≤ g.1 ∧ f.2 ≤ g.2) ∨ (g.1 ≤ f.1 ∧ g.2 ≤ f.2)

private instance (f g : Form) : Decidable (Compatible f g) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private def fmax (f g : Form) : Form := (max f.1 g.1, max f.2 g.2)

private theorem ev_le {u v : ℤ} {f g : Form} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : f.1 ≤ g.1 ∧ f.2 ≤ g.2) :
    evalForm u v f ≤ evalForm u v g :=
  add_le_add (mul_le_mul_of_nonneg_right h.1 hu) (mul_le_mul_of_nonneg_right h.2 hv)

private theorem ev_max {u v : ℤ} {f g : Form} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Compatible f g) :
    evalForm u v (fmax f g) = max (evalForm u v f) (evalForm u v g) := by
  rcases h with h | h
  · have hh : fmax f g = g := Prod.ext (max_eq_right h.1) (max_eq_right h.2)
    rw [hh, max_eq_right (ev_le hu hv h)]
  · have hh : fmax f g = f := Prod.ext (max_eq_left h.1) (max_eq_left h.2)
    rw [hh, max_eq_left (ev_le hu hv h)]

private theorem ev_injective {c : Cone} {t : cellSpace c} {f g : Form}
    (hc : Compatible f g) (hr : c = .ray → f.2 = g.2)
    (h : evalForm t.val.u t.val.v f = evalForm t.val.u t.val.v g) : f = g := by
  have hu := t.property.1
  have hv := t.property.2.1
  have hv' : 0 ≤ t.val.v := by split_ifs at hv <;> omega
  have lin (a b : Form) (hab : a.1 ≤ b.1 ∧ a.2 ≤ b.2)
      (hr : c = .ray → a.2 = b.2)
      (he : evalForm t.val.u t.val.v a = evalForm t.val.u t.val.v b) : a = b := by
    have h1 : (b.1 - a.1) * t.val.u ≥ 0 := mul_nonneg (by omega) (by omega)
    have h2 : (b.2 - a.2) * t.val.v ≥ 0 := mul_nonneg (by omega) hv'
    have h3 : (b.1 - a.1) * t.val.u + (b.2 - a.2) * t.val.v = 0 := by
      unfold evalForm at he
      linear_combination -he
    apply Prod.ext
    · by_contra hn
      have := mul_pos (show 0 < b.1 - a.1 by omega) hu
      omega
    · by_cases hc : c = .ray
      · exact hr hc
      · have hvp : 0 < t.val.v := by simpa [hc] using hv
        by_contra hn
        have := mul_pos (show 0 < b.2 - a.2 by omega) hvp
        omega
  exact hc.elim (fun hle => lin f g hle hr h) (fun hle => (lin g f hle (fun e => (hr e).symm) h.symm).symm)

private inductive Condition
  | free
  | xy (d : Form)
  | xz (d : Form)
  | yz (d : Form)
  | joint (b c : Form)
  deriving DecidableEq

private def holds (k : Condition) (t : Cell) : Prop :=
  match k with
  | .free => True
  | .xy d => evalForm t.u t.v d = t.x - t.y
  | .xz d => evalForm t.u t.v d = t.x - t.z
  | .yz d => evalForm t.u t.v d = t.y - t.z
  | .joint b c => evalForm t.u t.v b = t.x - t.z ∧ evalForm t.u t.v c = t.y - t.z

private instance (k : Condition) (t : Cell) : Decidable (holds k t) := by
  cases k <;> unfold holds <;> infer_instance

private def AB (c : Cone) := A₀ c ×ˢ B₀ c
private def AC (c : Cone) := A₀ c ×ˢ C₀ c
private def BC (c : Cone) := B₀ c ×ˢ C₀ c
private def ABC (c : Cone) := (BC c).filter (fun j => j.1 - j.2 ∈ A₀ c)

/-- Inclusion-exclusion over the three pairs of label families. -/
private def score {R : Type} [Ring R] (c : Cone) (f : Condition → R) : R :=
  f .free - (∑ a ∈ A₀ c, f (.xy a)) - (∑ b ∈ B₀ c, f (.xz b)) -
    (∑ d ∈ C₀ c, f (.yz d)) +
    (∑ j ∈ AB c, f (.joint j.2 (j.2 - j.1))) +
    (∑ j ∈ AC c, f (.joint (j.1 + j.2) j.2)) +
    (∑ j ∈ BC c, f (.joint j.1 j.2)) -
    (∑ j ∈ ABC c, f (.joint j.1 j.2))

private theorem form_cert (c : Cone) :
    (∀ a ∈ A₀ c, ∀ b ∈ A₀ c, Compatible a b ∧ (c = .ray → a.2 = b.2)) ∧
    (∀ a ∈ B₀ c, ∀ b ∈ B₀ c, Compatible a b ∧ (c = .ray → a.2 = b.2)) ∧
    (∀ a ∈ C₀ c, ∀ b ∈ C₀ c, Compatible a b ∧ (c = .ray → a.2 = b.2)) ∧
    (∀ j ∈ BC c, ∀ a ∈ A₀ c, Compatible (j.1 - j.2) a ∧
      (c = .ray → (j.1 - j.2).2 = a.2)) := by
  cases c <;> decide

open scoped Classical in
private noncomputable def indicator (p : Prop) : ℤ := if p then 1 else 0

private theorem indicator_eq (p : Prop) [Decidable p] :
    indicator p = if p then 1 else 0 := by
  by_cases h : p <;> simp [indicator, h]

open scoped Classical in
private theorem sum_hits (F : Finset Form) (u v d : ℤ)
    (h : ∀ a ∈ F, ∀ b ∈ F, evalForm u v a = evalForm u v b → a = b) :
    (∑ a ∈ F, indicator (evalForm u v a = d)) = indicator (Hits F u v d) := by
  by_cases hh : Hits F u v d
  · obtain ⟨a, ha, he⟩ := hh
    rw [show indicator (Hits F u v d) = 1 by simp [indicator, show Hits F u v d from ⟨a, ha, he⟩], Finset.sum_eq_single a]
    · simp [indicator, he]
    · intro b hb hba
      exact if_neg (fun e => hba (h b hb a ha (e.trans he.symm)))
    · exact fun hn => (hn ha).elim
  · rw [show indicator (Hits F u v d) = 0 by simp [indicator, hh]]
    apply Finset.sum_eq_zero
    intro b hb
    exact if_neg (fun e => hh ⟨b, hb, e⟩)

open scoped Classical in
set_option maxHeartbeats 0 in
private theorem score_correct (c : Cone) (t : cellSpace c) :
    score c (fun k => indicator (holds k t.val)) = indicator (Good (cellParameters c t.val)) := by
  obtain ⟨hA, hB, hC, hABC⟩ := form_cert c
  let u := t.val.u
  let v := t.val.v
  let x := t.val.x - t.val.y
  let y := t.val.x - t.val.z
  let z := t.val.y - t.val.z
  have relation : x = y - z := by dsimp [x, y, z]; ring
  have mulI (p q : Prop) : indicator (p ∧ q) = indicator p * indicator q := by
    by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]
  have sA : (∑ a ∈ A₀ c, indicator (evalForm u v a = x)) = indicator (Hits (A₀ c) u v x) := by
    exact sum_hits (A₀ c) u v x
      (fun a ha b hb => ev_injective (t := t) (hA a ha b hb).1 (hA a ha b hb).2)
  have sB : (∑ a ∈ B₀ c, indicator (evalForm u v a = y)) = indicator (Hits (B₀ c) u v y) := by
    exact sum_hits (B₀ c) u v y
      (fun a ha b hb => ev_injective (t := t) (hB a ha b hb).1 (hB a ha b hb).2)
  have sC : (∑ a ∈ C₀ c, indicator (evalForm u v a = z)) = indicator (Hits (C₀ c) u v z) := by
    exact sum_hits (C₀ c) u v z
      (fun a ha b hb => ev_injective (t := t) (hC a ha b hb).1 (hC a ha b hb).2)
  have pairSum (F G : Finset Form) (a b : ℤ) :
      (∑ j ∈ F ×ˢ G, indicator (evalForm u v j.1 = a ∧ evalForm u v j.2 = b)) =
        (∑ j ∈ F, indicator (evalForm u v j = a)) * (∑ j ∈ G, indicator (evalForm u v j = b)) := by
    simp only [mulI, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have ab : (∑ j ∈ AB c, indicator (holds (.joint j.2 (j.2 - j.1)) t.val)) =
      indicator (Hits (A₀ c) u v x) * indicator (Hits (B₀ c) u v y) := by
    rw [← sA, ← sB, ← pairSum]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg indicator
    apply propext
    simp only [holds, ev_sub]
    change (evalForm u v j.2 = y ∧ evalForm u v j.2 - evalForm u v j.1 = z) ↔ _
    omega
  have ac : (∑ j ∈ AC c, indicator (holds (.joint (j.1 + j.2) j.2) t.val)) =
      indicator (Hits (A₀ c) u v x) * indicator (Hits (C₀ c) u v z) := by
    rw [← sA, ← sC, ← pairSum]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg indicator
    apply propext
    simp only [holds, ev_add]
    change (evalForm u v j.1 + evalForm u v j.2 = y ∧ evalForm u v j.2 = z) ↔ _
    omega
  have bc : (∑ j ∈ BC c, indicator (holds (.joint j.1 j.2) t.val)) =
      indicator (Hits (B₀ c) u v y) * indicator (Hits (C₀ c) u v z) := by
    rw [← sB, ← sC, ← pairSum]
    rfl
  have abc : (∑ j ∈ ABC c, indicator (holds (.joint j.1 j.2) t.val)) =
      (indicator (Hits (B₀ c) u v y) * indicator (Hits (C₀ c) u v z)) *
        indicator (Hits (A₀ c) u v x) := by
    rw [← bc, ABC, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : evalForm u v j.1 = y ∧ evalForm u v j.2 = z
    · have equivalence : j.1 - j.2 ∈ A₀ c ↔ Hits (A₀ c) u v x := by
        have he : evalForm u v (j.1 - j.2) = x := by rw [ev_sub, h.1, h.2, relation]
        constructor
        · intro hm
          exact ⟨_, hm, he⟩
        · rintro ⟨a, ha, hea⟩
          have hc := hABC j hj a ha
          have hh := ev_injective (t := t) hc.1 hc.2 (he.trans hea.symm)
          rwa [hh]
      simp [indicator, holds, h, equivalence, u, v, y, z]
    · simp [indicator, holds, h, u, v, y, z]
  change score c (fun k => indicator (holds k t.val)) = indicator (Good (cellParameters c t.val))
  simp only [good_iff]
  unfold score
  change indicator True - (∑ a ∈ A₀ c, indicator (evalForm u v a = x)) -
    (∑ a ∈ B₀ c, indicator (evalForm u v a = y)) -
    (∑ a ∈ C₀ c, indicator (evalForm u v a = z)) + _ + _ + _ - _ = _
  rw [sA, sB, sC, ab, ac, bc, abc]
  change _ = indicator (¬ Hits (A₀ c) u v x ∧ ¬ Hits (B₀ c) u v y ∧ ¬ Hits (C₀ c) u v z)
  by_cases ha : Hits (A₀ c) u v x <;> by_cases hb : Hits (B₀ c) u v y <;>
    by_cases hc : Hits (C₀ c) u v z <;> simp [indicator, ha, hb, hc]

private theorem count_good (c : Cone) :
    countSeries c (fun t => Good (cellParameters c t)) =
      score c (fun k => countSeries c (holds k)) := by
  classical
  ext n
  letI := Fintype.ofFinite (Level (cellWeight c) n)
  simp only [score, map_add, map_sub, map_sum]
  simp only [coeff_countSeries c _ n]
  have H := Finset.sum_congr (rfl : (Finset.univ : Finset (Level (cellWeight c) n)) = _) 
    (fun t _ => (score_correct c t.val).symm)
  simp only [score, indicator_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib] at H
  rw [Finset.sum_comm (s := Finset.univ) (t := A₀ c),
    Finset.sum_comm (s := Finset.univ) (t := B₀ c),
    Finset.sum_comm (s := Finset.univ) (t := C₀ c),
    Finset.sum_comm (s := Finset.univ) (t := AB c),
    Finset.sum_comm (s := Finset.univ) (t := AC c),
    Finset.sum_comm (s := Finset.univ) (t := BC c),
    Finset.sum_comm (s := Finset.univ) (t := ABC c)] at H
  exact H

private def support (c : Cone) : Finset Condition :=
  {Condition.free} ∪ (A₀ c).image Condition.xy ∪ (B₀ c).image Condition.xz ∪
    (C₀ c).image Condition.yz ∪ (AB c).image (fun j => .joint j.2 (j.2 - j.1)) ∪
    (AC c).image (fun j => .joint (j.1 + j.2) j.2) ∪
    (BC c).image (fun j => .joint j.1 j.2)

private theorem score_congr {R : Type} [Ring R] (c : Cone) (f g : Condition → R)
    (h : ∀ k ∈ support c, f k = g k) : score c f = score c g := by
  unfold score
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply congrArg₂ (· + ·)
        · apply congrArg₂ (· - ·)
          · apply congrArg₂ (· - ·)
            · apply congrArg₂ (· - ·)
              · apply h
                simp only [support, Finset.mem_union, Finset.mem_image]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_singleton_self _))))))
              · apply Finset.sum_congr rfl
                intro j hj
                apply h
                simp only [support, Finset.mem_union, Finset.mem_image]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩)))))
            · apply Finset.sum_congr rfl
              intro j hj
              apply h
              simp only [support, Finset.mem_union, Finset.mem_image]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩))))
          · apply Finset.sum_congr rfl
            intro j hj
            apply h
            simp only [support, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩)))
        · apply Finset.sum_congr rfl
          intro j hj
          apply h
          simp only [support, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩))
      · apply Finset.sum_congr rfl
        intro j hj
        apply h
        simp only [support, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
    · apply Finset.sum_congr rfl
      intro j hj
      apply h
      simp only [support, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨_, hj, rfl⟩
  · apply Finset.sum_congr rfl
    intro j hj
    apply h
    simp only [support, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨_, (Finset.mem_filter.mp hj).1, rfl⟩

private def shift3 (b d : Form) := fmax 0 (fmax (-b) (-d))

/-- Minimal nonnegative shifts of the three base labels for each equality pattern. -/
private def offsets : Condition → Form × Form × Form
  | .free => (0, 0, 0)
  | .xy d => (fmax d 0, fmax (-d) 0, 0)
  | .xz d => (fmax d 0, 0, fmax (-d) 0)
  | .yz d => (0, fmax d 0, fmax (-d) 0)
  | .joint b d => (shift3 b d + b, shift3 b d + d, shift3 b d)

private def totalForm (c : Cone) (k : Condition) : Form :=
  pForm c + qForm c + (offsets k).1 + (offsets k).2.1 + (offsets k).2.2

private def tailWeights : Condition → ℕ × ℕ × ℕ
  | .free => (1, 1, 1)
  | .joint .. => (3, 0, 0)
  | _ => (2, 1, 0)

private def compatibleOffsets : Condition → Prop
  | .free => True
  | .xy d | .xz d | .yz d => Compatible d 0 ∧ Compatible (-d) 0
  | .joint b d => Compatible (-b) (-d) ∧ Compatible 0 (fmax (-b) (-d))

private instance (k : Condition) : Decidable (compatibleOffsets k) := by
  cases k <;> unfold compatibleOffsets <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem offset_cert (c : Cone) :
    ∀ k ∈ support c, compatibleOffsets k ∧ 0 < (totalForm c k).1 ∧
      (if c = .ray then (totalForm c k).2 = 0 else 0 < (totalForm c k).2) := by
  cases c <;> decide

private def axis1 (c : Cone) (k : Condition) := (totalForm c k).1.toNat
private def axis2 (c : Cone) (k : Condition) := (totalForm c k).2.toNat
private def origin (c : Cone) (k : Condition) := 3 + axis1 c k + vShift c * axis2 c k

private def axes (c : Cone) (k : Condition) : List ℕ :=
  [axis1 c k, axis2 c k, (tailWeights k).1, (tailWeights k).2.1, (tailWeights k).2.2]

private def Lattice : List ℕ → Type
  | [] => Unit
  | d :: ds => Axis d × Lattice ds

private def latticeWeight : (ds : List ℕ) → Lattice ds → ℕ
  | [], _ => 0
  | d :: ds, p => axisWeight d p.1 + latticeWeight ds p.2

private instance latticeFinite (ds : List ℕ) (n : ℕ) : Finite (Level (latticeWeight ds) n) := by
  induction ds generalizing n with
  | nil => exact constLevelFinite 0 n
  | cons d ds ih =>
    letI : ∀ n, Finite (Level (latticeWeight ds) n) := ih
    exact prodLevelFinite n

private theorem gen_lattice (ds : List ℕ) :
    gen (latticeWeight ds) = (ds.map geom).prod := by
  induction ds with
  | nil => change gen (fun _ : Unit => 0) = 1; simpa using gen_const 0
  | cons d ds ih =>
    change gen (fun p : Axis d × Lattice ds => axisWeight d p.1 + latticeWeight ds p.2) = _
    rw [gen_prod, ih]
    rfl

private def extra (k : Condition) (i j l : ℤ) : ℤ × ℤ × ℤ :=
  match k with
  | .free => (i,j,l)
  | .xy _ => (i,i,j)
  | .xz _ => (i,j,i)
  | .yz _ => (j,i,i)
  | .joint .. => (i,i,i)

private def residual (k : Condition) (x y z : ℤ) : ℤ × ℤ × ℤ :=
  match k with
  | .free => (x,y,z)
  | .xy _ => (x,z,0)
  | .xz _ => (x,y,0)
  | .yz _ => (y,x,0)
  | .joint .. => (z,0,0)

private def shiftPoint (k : Condition) (u v i j l : ℤ) : Cell :=
  let e := extra k i j l
  ⟨u, v, 1 + evalForm u v (offsets k).1 + e.1,
    1 + evalForm u v (offsets k).2.1 + e.2.1,
    1 + evalForm u v (offsets k).2.2 + e.2.2⟩

private def unshiftPoint (k : Condition) (t : Cell) : ℤ × ℤ × ℤ :=
  residual k (t.x - 1 - evalForm t.u t.v (offsets k).1)
    (t.y - 1 - evalForm t.u t.v (offsets k).2.1)
    (t.z - 1 - evalForm t.u t.v (offsets k).2.2)

private theorem shift_valid (k : Condition) {u v i j l : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hc : compatibleOffsets k) :
    let t := shiftPoint k u v i j l
    0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧ holds k t := by
  cases k <;> simp only [compatibleOffsets] at hc <;>
    simp only [shiftPoint, extra, offsets, holds]
  · simp [ev_zero]; omega
  · rw [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
    omega
  · rw [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
    omega
  · rw [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
    omega
  · simp only [ev_add, shift3, ev_max hu hv hc.2, ev_max hu hv hc.1, ev_neg, ev_zero]
    omega

private theorem shift_inverse (k : Condition) (u v i j l : ℤ)
    (hj : (tailWeights k).2.1 = 0 → j = 0)
    (hl : (tailWeights k).2.2 = 0 → l = 0) :
    unshiftPoint k (shiftPoint k u v i j l) = (i,j,l) := by
  cases k <;> simp [tailWeights] at hj hl <;>
    simp [unshiftPoint, shiftPoint, extra, residual, hj, hl] <;> omega

private theorem unshift_valid (k : Condition) (t : Cell)
    (hu : 0 ≤ t.u) (hv : 0 ≤ t.v) (hx : 0 < t.x) (hy : 0 < t.y) (hz : 0 < t.z)
    (hc : compatibleOffsets k) (hh : holds k t) :
    let r := unshiftPoint k t
    (0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2) ∧
    ((tailWeights k).2.1 = 0 → r.2.1 = 0) ∧ ((tailWeights k).2.2 = 0 → r.2.2 = 0) ∧
    shiftPoint k t.u t.v r.1 r.2.1 r.2.2 = t := by
  cases t with
  | mk u v x y z =>
    change 0 ≤ u at hu
    change 0 ≤ v at hv
    change 0 < x at hx
    change 0 < y at hy
    change 0 < z at hz
    cases k <;> simp only [compatibleOffsets, holds] at hc hh <;>
      simp only [unshiftPoint, shiftPoint, offsets, extra, residual, tailWeights,
        ev_zero, Cell.mk.injEq, true_and, and_self, Nat.succ_ne_zero,
        implies_true, false_implies]
    · omega
    · simp only [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
      omega
    · simp only [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
      omega
    · simp only [ev_max hu hv hc.1, ev_max hu hv hc.2, ev_neg, ev_zero]
      omega
    · simp only [ev_add, shift3, ev_max hu hv hc.2, ev_max hu hv hc.1, ev_neg, ev_zero]
      omega

private theorem extra_sum (k : Condition) (i j l : ℤ) :
    let e := extra k i j l
    e.1 + e.2.1 + e.2.2 =
      (tailWeights k).1 * i + (tailWeights k).2.1 * j + (tailWeights k).2.2 * l := by
  cases k <;> simp [extra, tailWeights] <;> ring

private abbrev Coordinates (c : Cone) (k : Condition) :=
  Axis (axis1 c k) × Axis (axis2 c k) × Axis (tailWeights k).1 ×
    Axis (tailWeights k).2.1 × Axis (tailWeights k).2.2 × Unit

private theorem v_axis {c : Cone} {k : Condition}
    (hv : if c = .ray then (totalForm c k).2 = 0 else 0 < (totalForm c k).2) :
    axis2 c k = 0 ↔ c = .ray := by
  by_cases h : c = .ray
  · simp [h] at hv
    simp [axis2, hv, h]
  · simp [h] at hv
    simp [axis2, h, show (totalForm c k).2.toNat ≠ 0 by omega]

private def toRestriction (c : Cone) (k : Condition) (p : Coordinates c k)
    (hc : compatibleOffsets k) (hv : axis2 c k = 0 ↔ c = .ray) : Restrict c (holds k) :=
  let t := shiftPoint k (p.1.val + 1) (p.2.1.val + vShift c)
    p.2.2.1.val p.2.2.2.1.val p.2.2.2.2.1.val
  ⟨⟨t, by
      have ht := shift_valid k (u := t.u) (v := t.v)
        (i := (p.2.2.1.val : ℤ)) (j := (p.2.2.2.1.val : ℤ)) (l := (p.2.2.2.2.1.val : ℤ))
        (by change 0 ≤ (p.1.val : ℤ) + 1; omega)
        (by change 0 ≤ (p.2.1.val : ℤ) + vShift c; omega)
        (by omega) (by omega) (by omega) hc
      refine ⟨?_, ?_, ht.1, ht.2.1, ht.2.2.1⟩
      · change 0 < (p.1.val : ℤ) + 1
        omega
      · change (if c = .ray then (p.2.1.val : ℤ) + vShift c = 0
          else 0 < (p.2.1.val : ℤ) + vShift c)
        by_cases h : c = .ray
        · simp [h, vShift, p.2.1.property (hv.mpr h)]
        · simp [h, vShift]⟩,
    (shift_valid k (u := (p.1.val : ℤ) + 1) (v := (p.2.1.val : ℤ) + vShift c)
      (by omega) (by omega) (by omega) (by omega) (by omega) hc).2.2.2⟩

private theorem valid_v (c : Cone) {t : Cell} (h : Valid c t) :
    (vShift c : ℤ) ≤ t.v ∧ (c = .ray → t.v - vShift c = 0) := by
  have hh := h.2.1
  by_cases hc : c = .ray <;> simp [vShift, hc] at hh ⊢ <;> omega

private def fromRestriction (c : Cone) (k : Condition) (p : Restrict c (holds k))
    (hc : compatibleOffsets k) (hu : axis1 c k ≠ 0) (hv : axis2 c k = 0 ↔ c = .ray) :
    Coordinates c k :=
  let t := p.val.val
  let r := unshiftPoint k t
  let h := p.val.property
  let hv' := valid_v c h
  let hr := unshift_valid k t (by have he : 0 < t.u := h.1; omega)
    (by have he : (vShift c : ℤ) ≤ t.v := hv'.1; omega)
    h.2.2.1 h.2.2.2.1 h.2.2.2.2 hc p.property
  (⟨(t.u - 1).toNat, fun e => (hu e).elim⟩,
    ⟨(t.v - vShift c).toNat, fun e => by rw [hv'.2 (hv.mp e)]; rfl⟩,
    ⟨r.1.toNat, fun e => by cases k <;> simp [tailWeights] at e⟩,
    ⟨r.2.1.toNat, fun e => by rw [hr.2.1 e]; rfl⟩,
    ⟨r.2.2.toNat, fun e => by rw [hr.2.2.1 e]; rfl⟩, ())

private def termEquiv (c : Cone) (k : Condition)
    (hc : compatibleOffsets k) (hu : axis1 c k ≠ 0) (hv : axis2 c k = 0 ↔ c = .ray) :
    Coordinates c k ≃ Restrict c (holds k) where
  toFun p := toRestriction c k p hc hv
  invFun p := fromRestriction c k p hc hu hv
  left_inv p := by
    obtain ⟨a,b,i,j,l,⟨⟩⟩ := p
    have hh := shift_inverse k ((a.val : ℤ) + 1) ((b.val : ℤ) + vShift c)
      (i.val : ℤ) (j.val : ℤ) (l.val : ℤ)
      (fun e => by simp [j.property e]) (fun e => by simp [l.property e])
    change (⟨(((a.val : ℤ) + 1) - 1).toNat, _⟩,
      ⟨(((b.val : ℤ) + vShift c) - vShift c).toNat, _⟩,
      ⟨(unshiftPoint k (shiftPoint k (a.val + 1) (b.val + vShift c)
          i.val j.val l.val)).1.toNat, _⟩,
      ⟨(unshiftPoint k (shiftPoint k (a.val + 1) (b.val + vShift c)
          i.val j.val l.val)).2.1.toNat, _⟩,
      ⟨(unshiftPoint k (shiftPoint k (a.val + 1) (b.val + vShift c)
          i.val j.val l.val)).2.2.toNat, _⟩, ()) = (a,b,i,j,l,())
    simp [hh]
  right_inv p := by
    let t := p.val.val
    have h := p.val.property
    have hh := valid_v c h
    have htu : 0 < t.u := h.1
    have htv : (vShift c : ℤ) ≤ t.v := hh.1
    have hr := unshift_valid k t (by omega) (by omega)
      h.2.2.1 h.2.2.2.1 h.2.2.2.2 hc p.property
    apply Subtype.ext
    apply Subtype.ext
    change shiftPoint k (((t.u - 1).toNat : ℤ) + 1)
      (((t.v - vShift c).toNat : ℤ) + vShift c)
      ((unshiftPoint k t).1.toNat : ℤ) ((unshiftPoint k t).2.1.toNat : ℤ)
      ((unshiftPoint k t).2.2.toNat : ℤ) = t
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ t.u - 1),
      Int.toNat_of_nonneg (by omega : 0 ≤ t.v - vShift c),
      Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hr.1.2.1,
      Int.toNat_of_nonneg hr.1.2.2, sub_add_cancel, sub_add_cancel]
    exact hr.2.2.2

private theorem term_formula (c : Cone) (k : Condition) (hk : k ∈ support c) :
    countSeries c (holds k) = (X : PS)^origin c k * ((axes c k).map geom).prod := by
  obtain ⟨hc, h1, h2⟩ := offset_cert c k hk
  have hu : axis1 c k ≠ 0 := by unfold axis1; omega
  have hv := v_axis (k := k) h2
  let e := termEquiv c k hc hu hv
  let e' : Unit × Lattice (axes c k) ≃ Restrict c (holds k) :=
    (Equiv.uniqueProd (Lattice (axes c k)) Unit).trans e
  have he (p : Unit × Lattice (axes c k)) :
      rweight c (holds k) (e' p) = origin c k + latticeWeight (axes c k) p.2 := by
    let a : Coordinates c k := p.2
    let u : ℤ := a.1.val + 1
    let v : ℤ := a.2.1.val + vShift c
    let i : ℤ := a.2.2.1.val
    let j : ℤ := a.2.2.2.1.val
    let l : ℤ := a.2.2.2.2.1.val
    let t := shiftPoint k u v i j l
    have hh := cellWeight_formula c (e' p).val
    change (rweight c (holds k) (e' p) : ℤ) =
      t.x + t.y + t.z + evalForm u v (pForm c + qForm c) at hh
    have hs := extra_sum k i j l
    have h2' : 0 ≤ (totalForm c k).2 := by split_ifs at h2 <;> omega
    have haxis1 : (axis1 c k : ℤ) = (totalForm c k).1 :=
      Int.toNat_of_nonneg (le_of_lt h1)
    have haxis2 : (axis2 c k : ℤ) = (totalForm c k).2 :=
      Int.toNat_of_nonneg h2'
    apply Int.ofNat_inj.mp
    rw [hh]
    have htot := show evalForm u v (totalForm c k) =
        (axis1 c k : ℤ) * u + (axis2 c k : ℤ) * v by rw [haxis1, haxis2]; rfl
    simp only [totalForm, ev_add] at htot
    simp only [axes, latticeWeight, origin, axisWeight, Nat.cast_add, Nat.cast_mul,
      Nat.cast_zero, Nat.cast_ofNat]
    dsimp only [t, shiftPoint] at *
    change (extra k i j l).1 + (extra k i j l).2.1 + (extra k i j l).2.2 = _ at hs
    dsimp only [u, v] at htot
    change _ = _ + ((axis1 c k : ℤ) * (a.1.val : ℤ) +
      ((axis2 c k : ℤ) * (a.2.1.val : ℤ) +
        ((tailWeights k).1 * i + ((tailWeights k).2.1 * j + ((tailWeights k).2.2 * l + 0))))) 
    rw [ev_add]
    linear_combination htot + hs
  unfold countSeries
  rw [← gen_congr e' (fun p => origin c k + latticeWeight (axes c k) p.2) _ he,
    gen_prod (fun _ : Unit => origin c k), gen_const, gen_lattice]

private instance : Fintype Cone :=
  ⟨{.low, .ray, .high}, fun c => by cases c <;> simp⟩

private theorem cone_univ : (Finset.univ : Finset Cone) = {.low, .ray, .high} := rfl

private def pickCone (p q : ℤ) : Cone :=
  if q < 2 * p then .low else if q = 2 * p then .ray else .high

private def undoCell (t : Parameters) : Cell :=
  match pickCone t.p t.q with
  | .low => ⟨2*t.p-t.q,t.q-t.p,t.x,t.y,t.z⟩
  | .ray => ⟨t.p,0,t.x,t.y,t.z⟩
  | .high => ⟨t.p,t.q-2*t.p,t.x,t.y,t.z⟩

private theorem undo_valid (t : Parameters) (h : admissible t) :
    Valid (pickCone t.p t.q) (undoCell t) := by
  obtain ⟨hx,hy,hz,hp,hq⟩ := h
  simp only [undoCell, pickCone]
  split_ifs <;> simp [Valid] <;> omega

private theorem undo_parameters (t : Parameters) :
    cellParameters (pickCone t.p t.q) (undoCell t) = t := by
  cases t
  simp only [undoCell, pickCone]
  split_ifs <;> simp [cellParameters, evalForm, pForm, qForm] <;> omega

private theorem pick_cell (c : Cone) (t : cellSpace c) :
    pickCone (cellParameters c t.val).p (cellParameters c t.val).q = c := by
  obtain ⟨hu,hv,_,_,_⟩ := t.property
  cases c <;> simp [pickCone, cellParameters, pForm, qForm, evalForm] <;>
    simp at hv <;> split_ifs <;> first | rfl | omega

private theorem undo_cell (c : Cone) (t : cellSpace c) :
    undoCell (cellParameters c t.val) = t.val := by
  unfold undoCell
  rw [pick_cell]
  have hv := t.property.2.1
  cases h : t.val
  cases c <;> simp [h, cellParameters, pForm, qForm, evalForm] at hv ⊢ <;> omega

private abbrev goodCell (c : Cone) := Restrict c (fun t => Good (cellParameters c t))
private def goodWeight (c : Cone) := rweight c (fun t => Good (cellParameters c t))

private def glue (n : ℕ) : (Σ c : Cone, Level (goodWeight c) n) → canonical n
  | ⟨c, t⟩ => ⟨cellParameters c t.val.val.val, cell_admissible c t.val.val, t.val.property, by
      have hh := cellWeight_cast c t.val.val
      have ht : cellWeight c t.val.val = n := t.property
      rw [ht] at hh
      exact hh.symm⟩

private def unglue (n : ℕ) (t : canonical n) : Σ c : Cone, Level (goodWeight c) n :=
  ⟨pickCone t.val.p t.val.q, ⟨⟨⟨undoCell t.val, undo_valid t.val t.property.1⟩, by
    change Good (cellParameters (pickCone t.val.p t.val.q) (undoCell t.val))
    rw [undo_parameters]
    exact t.property.2.1⟩, by
    change (weight (cellParameters (pickCone t.val.p t.val.q) (undoCell t.val))).toNat = n
    rw [undo_parameters, t.property.2.2, Int.toNat_natCast]⟩⟩

private theorem cone_ext {n : ℕ} {c d : Cone}
    {t : Level (goodWeight c) n} {u : Level (goodWeight d) n}
    (hc : c = d) (ht : t.val.val.val = u.val.val.val) :
    (⟨c, t⟩ : Σ r : Cone, Level (goodWeight r) n) = ⟨d, u⟩ := by
  subst d
  exact congrArg (Sigma.mk c) (Subtype.ext (Subtype.ext (Subtype.ext ht)))

private def pieces (n : ℕ) : (Σ c : Cone, Level (goodWeight c) n) ≃ canonical n where
  toFun := glue n
  invFun := unglue n
  left_inv t := by
    obtain ⟨c, t⟩ := t
    have hc := pick_cell c t.val.val
    have ht := undo_cell c t.val.val
    exact cone_ext hc ht
  right_inv t := Subtype.ext (undo_parameters t.val)

private instance goodFinite (c : Cone) (n : ℕ) : Finite (Level (goodWeight c) n) :=
  Finite.of_injective (fun t => (⟨t.val.val, t.property⟩ : Level (cellWeight c) n))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : Level (cellWeight c) n => t.val) h)))

private noncomputable def sequence : PS := PowerSeries.mk a

private theorem sequence_score :
    sequence = ∑ c : Cone, score c
      (fun k => (X : PS)^origin c k * ((axes c k).map geom).prod) := by
  ext n
  simp only [sequence, coeff_mk, a_eq_card, ← Nat.card_congr (pieces n), Nat.card_sigma,
    Nat.cast_sum, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← coeff_mk (R := ℤ) n (fun n => (Nat.card (Level (goodWeight c) n) : ℤ))]
  change coeff n (countSeries c (fun t => Good (cellParameters c t))) = _
  rw [count_good]
  congr 1
  exact score_congr c _ _ (term_formula c)

private def aList (c : Cone) : List Form :=
  let p := pForm c
  let q := qForm c
  [0, q, -p, q - p]

private def bList (c : Cone) : List Form :=
  let p := pForm c
  let q := qForm c
  if c = .ray then [-p, 0, p, q, p + q] else [-p, 0, p, q - p, q, p + q]

private def cList (c : Cone) : List Form :=
  let p := pForm c
  let q := qForm c
  [-q, p - q, 0, p, q, p + q]

private def listAB (c : Cone) := (aList c).flatMap (fun a => (bList c).map (fun b => (a,b)))
private def listAC (c : Cone) := (aList c).flatMap (fun a => (cList c).map (fun b => (a,b)))
private def listBC (c : Cone) := (bList c).flatMap (fun a => (cList c).map (fun b => (a,b)))
private def listABC (c : Cone) := (listBC c).filter (fun j => (aList c).contains (j.1 - j.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem lists_correct (c : Cone) :
    ((aList c).Nodup ∧ (aList c).toFinset = A₀ c) ∧
    ((bList c).Nodup ∧ (bList c).toFinset = B₀ c) ∧
    ((cList c).Nodup ∧ (cList c).toFinset = C₀ c) ∧
    ((listAB c).Nodup ∧ (listAB c).toFinset = AB c) ∧
    ((listAC c).Nodup ∧ (listAC c).toFinset = AC c) ∧
    ((listBC c).Nodup ∧ (listBC c).toFinset = BC c) ∧
    ((listABC c).Nodup ∧ (listABC c).toFinset = ABC c) := by
  cases c <;> decide

private theorem list_sum {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (l : List α) (s : Finset α) (h : l.Nodup ∧ l.toFinset = s) (f : α → R) :
    (l.map f).sum = ∑ x ∈ s, f x := by
  rw [← h.2]
  exact (List.sum_toFinset f h.1).symm

private def signed (c : Cone) : List (Bool × Condition) :=
  [(true, .free)] ++ ((aList c).map fun d => (false, .xy d)) ++
    ((bList c).map fun d => (false, .xz d)) ++
    ((cList c).map fun d => (false, .yz d)) ++
    ((listAB c).map fun j => (true, .joint j.2 (j.2 - j.1))) ++
    ((listAC c).map fun j => (true, .joint (j.1 + j.2) j.2)) ++
    ((listBC c).map fun j => (true, .joint j.1 j.2)) ++
    ((listABC c).map fun j => (false, .joint j.1 j.2))

private theorem signed_eval {R : Type} [Ring R] (c : Cone) (f : Condition → R) :
    ((signed c).map (fun j => if j.1 then f j.2 else -f j.2)).sum = score c f := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,habc⟩ := lists_correct c
  simp only [signed, List.map_append, List.map_map, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply, Bool.false_eq_true,
    if_false, if_true, list_sum _ _ ha, list_sum _ _ hb, list_sum _ _ hc, list_sum _ _ hab,
    list_sum _ _ hac, list_sum _ _ hbc, list_sum _ _ habc, Finset.sum_neg_distrib,
    add_zero, score, sub_eq_add_neg]

private def nonzeroAxes (c : Cone) (k : Condition) : List ℕ :=
  (axes c k).filter (· ≠ 0)

/-- A common denominator for the lattice-point generating functions. -/
private def common : List ℕ := [1,1,1,1,2,2,3,3,4,4,5,6,7,8,9,10,11]

private def complement (c : Cone) (k : Condition) := common.diff (nonzeroAxes c k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem common_cert (c : Cone) :
    ∀ k ∈ support c, List.Perm common (complement c k ++ nonzeroAxes c k) := by
  cases c <;> decide

private noncomputable def factors (ds : List ℕ) : PS :=
  (ds.map (fun d => 1 - (X : PS)^d)).prod

private theorem factors_geom (ds : List ℕ) (h : ∀ d ∈ ds, d ≠ 0) :
    factors ds * (ds.map geom).prod = 1 := by
  induction ds with
  | nil => simp [factors]
  | cons d ds ih =>
    have hd := h d (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hg := geom_mul d hd
    change ((1 - (X : PS)^d) * factors ds) * (geom d * (ds.map geom).prod) = 1
    calc
      _ = ((1 - (X : PS)^d) * geom d) * (factors ds * (ds.map geom).prod) := by ring
      _ = _ := by rw [ht, hg, one_mul]

private theorem axes_geom (ds : List ℕ) :
    (ds.map geom).prod = ((ds.filter (· ≠ 0)).map geom).prod := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d = 0
    · simp [h, geom_zero, ih]
    · simp [h, ih]

private theorem clear_term (c : Cone) (k : Condition) (hk : k ∈ support c) :
    factors common * ((X : PS)^origin c k * ((axes c k).map geom).prod) =
      (X : PS)^origin c k * factors (complement c k) := by
  have hp := (common_cert c k hk).map (fun d => 1 - (X : PS)^d) |>.prod_eq
  have hg := factors_geom (nonzeroAxes c k) (fun d hd => by
    simpa [nonzeroAxes] using (List.mem_filter.mp hd).2)
  rw [axes_geom]
  change factors common * ((X : PS)^origin c k * ((nonzeroAxes c k).map geom).prod) = _
  change factors common = (List.map (fun d => 1 - (X : PS)^d)
    (complement c k ++ nonzeroAxes c k)).prod at hp
  rw [List.map_append, List.prod_append] at hp
  change factors common = factors (complement c k) * factors (nonzeroAxes c k) at hp
  rw [hp]
  calc
    _ = (X : PS)^origin c k * factors (complement c k) *
        (factors (nonzeroAxes c k) * ((nonzeroAxes c k).map geom).prod) := by ring
    _ = _ := by rw [hg, mul_one]

private theorem clear_sequence :
    factors common * sequence = ∑ c : Cone, score c
      (fun k => (X : PS)^origin c k * factors (complement c k)) := by
  rw [sequence_score, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have h := score_congr (R := PS) c _ _ (clear_term c)
  rw [← h]
  simp only [score, mul_add, mul_sub, Finset.mul_sum]

/-- Dense coefficient lists implement the finite polynomial calculation. -/
private def denseAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: denseAdd xs ys

private def denseNeg (a : List ℤ) := a.map Neg.neg

private noncomputable def denseEval : List ℤ → PS
  | [] => 0
  | a :: as => PowerSeries.C a + X * denseEval as

private theorem dense_add (a b : List ℤ) :
    denseEval (denseAdd a b) = denseEval a + denseEval b := by
  induction a generalizing b with
  | nil => simp [denseAdd, denseEval]
  | cons a as ih =>
    cases b with
    | nil => simp [denseAdd, denseEval]
    | cons b bs => simp only [denseAdd, denseEval, ih, map_add]; ring

private theorem dense_neg (a : List ℤ) :
    denseEval (denseNeg a) = -denseEval a := by
  induction a with
  | nil => simp [denseNeg, denseEval]
  | cons a as ih =>
    change PowerSeries.C (-a) + X * denseEval (denseNeg as) = _
    rw [ih, map_neg]
    simp only [denseEval]
    ring

private theorem dense_shift (d : ℕ) (a : List ℤ) :
    denseEval (List.replicate d 0 ++ a) = (X : PS)^d * denseEval a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, denseEval, map_zero, zero_add, ih, pow_succ']
    ring

private def denseFactors : List ℕ → List ℤ
  | [] => [1]
  | d :: ds => let a := denseFactors ds
    denseAdd a (denseNeg (List.replicate d 0 ++ a))

private theorem dense_factors (ds : List ℕ) :
    denseEval (denseFactors ds) = factors ds := by
  induction ds with
  | nil => simp [denseFactors, denseEval, factors]
  | cons d ds ih =>
    simp [denseFactors, dense_add, dense_neg, dense_shift, ih, factors, sub_eq_add_neg]
    ring

private def denseMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => denseAdd (b.map (a * ·)) (0 :: denseMul as b)

private theorem dense_scale (a : ℤ) (b : List ℤ) :
    denseEval (b.map (a * ·)) = PowerSeries.C a * denseEval b := by
  induction b with
  | nil => simp [denseEval]
  | cons b bs ih =>
    simp only [List.map_cons, denseEval, map_mul, ih]
    ring

private theorem dense_mul (a b : List ℤ) :
    denseEval (denseMul a b) = denseEval a * denseEval b := by
  induction a with
  | nil => simp [denseMul, denseEval]
  | cons a as ih =>
    simp only [denseMul, dense_add, dense_scale, denseEval, ih, map_zero]
    ring

private def denseSum (xs : List (List ℤ)) := xs.foldr denseAdd []

private theorem dense_sum (xs : List (List ℤ)) :
    denseEval (denseSum xs) = (xs.map denseEval).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change denseEval (denseAdd a (denseSum as)) = _
    simp [dense_add, ih]

private def numerator (c : Cone) : List ℤ :=
  denseSum ((signed c).map fun j =>
    let k := j.2
    let a := List.replicate (origin c k) 0 ++ denseFactors (complement c k)
    if j.1 then a else denseNeg a)

private theorem numerator_eval (c : Cone) :
    denseEval (numerator c) = score c
      (fun k => (X : PS)^origin c k * factors (complement c k)) := by
  rw [numerator, dense_sum, ← signed_eval]
  congr 1
  simp only [List.map_map, Function.comp_apply]
  apply List.map_congr_left
  intro j _
  obtain ⟨b, k⟩ := j
  cases b <;> simp [dense_neg, dense_shift, dense_factors]

private def den : List ℤ :=
  [1, 2, 3, 2, 0, -3, -6, -8, -9, -7, -3, 4, 10, 15, 16, 14, 8, 0, -8, -14, -16, -15, -10, -4, 3, 7, 9, 8, 6, 3, 0, -2, -3, -2, -1]

private def quotient : List ℤ :=
  [1, -6, 13, -8, -15, 34, -27, 0, 27, -35, 20, 0, -12, 16, -12, 8, -7, 0, 7, -7, 6, -2, -2, -2, 6, -7, 7, 0, -7, 8, -12, 16, -12, 0, 20, -35, 27, 0, -27, 34, -15, -8, 13, -6, 1]

private def num : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 15, 50, 127, 267, 481, 793, 1173, 1625, 2079, 2520, 2826, 3045, 3038, 2906, 2580, 2187, 1673, 1231, 796, 491, 236, 98]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem numeric_identity :
    denseSum [numerator .low, numerator .ray, numerator .high] = denseMul quotient num := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem factor_identity :
    denseFactors common = denseMul quotient den := by
  decide +kernel

private theorem series_identity : denseEval den * sequence = denseEval num := by
  have hf := congrArg denseEval factor_identity
  rw [dense_factors, dense_mul] at hf
  have hn := congrArg denseEval numeric_identity
  simp only [dense_mul, dense_sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, numerator_eval] at hn
  have he := clear_sequence
  rw [hf, cone_univ] at he
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at he
  rw [hn] at he
  have hne : denseEval quotient ≠ 0 := by
    intro hz
    have hh := congrArg (PowerSeries.constantCoeff (R := ℤ)) hz
    simpa [quotient, denseEval, map_add, map_mul] using hh
  apply mul_left_cancel₀ hne
  simpa only [mul_assoc] using he

private theorem dense_zero (l : List ℤ) (n : ℕ) (h : l.length ≤ n) :
    coeff n (denseEval l) = 0 := by
  induction l generalizing n with
  | nil => simp [denseEval]
  | cons a as ih =>
    have hn : n ≠ 0 := by simp at h; omega
    have h1 : 1 ≤ n := by omega
    rw [denseEval, map_add, coeff_C_of_ne_zero hn,
      ← pow_one (X : PS), coeff_X_pow_mul', if_pos h1, ih]
    · simp
    · simp at h; omega

private theorem den_expand : denseEval den = (1 + C (2 : ℤ) * X^1 + C (3 : ℤ) * X^2 + C (2 : ℤ) * X^3 - C (3 : ℤ) * X^5 - C (6 : ℤ) * X^6 - C (8 : ℤ) * X^7 - C (9 : ℤ) * X^8
     - C (7 : ℤ) * X^9 - C (3 : ℤ) * X^10 + C (4 : ℤ) * X^11 + C (10 : ℤ) * X^12
     + C (15 : ℤ) * X^13 + C (16 : ℤ) * X^14 + C (14 : ℤ) * X^15 + C (8 : ℤ) * X^16
     - C (8 : ℤ) * X^18 - C (14 : ℤ) * X^19 - C (16 : ℤ) * X^20
     - C (15 : ℤ) * X^21 - C (10 : ℤ) * X^22 - C (4 : ℤ) * X^23 + C (3 : ℤ) * X^24
     + C (7 : ℤ) * X^25 + C (9 : ℤ) * X^26 + C (8 : ℤ) * X^27 + C (6 : ℤ) * X^28
     + C (3 : ℤ) * X^29 - C (2 : ℤ) * X^31 - C (3 : ℤ) * X^32
     - C (2 : ℤ) * X^33 - C (1 : ℤ) * X^34 : PS) := by
  simp only [den, denseEval, map_zero, map_one, map_neg]
  ring

set_option maxHeartbeats 0 in
private theorem recurrence : type_of% @OMA.S_oeis_a380962.main := by
  intro n hn
  have h := congrArg (coeff n) series_identity
  change coeff n (denseEval den * sequence) = coeff n (denseEval num) at h
  rw [dense_zero num n (by have : num.length = 35 := rfl; omega), den_expand] at h
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', if_pos (show 1 ≤ n by omega),
    if_pos (show 2 ≤ n by omega),
    if_pos (show 3 ≤ n by omega),
    if_pos (show 5 ≤ n by omega),
    if_pos (show 6 ≤ n by omega),
    if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega),
    if_pos (show 9 ≤ n by omega),
    if_pos (show 10 ≤ n by omega),
    if_pos (show 11 ≤ n by omega),
    if_pos (show 12 ≤ n by omega),
    if_pos (show 13 ≤ n by omega),
    if_pos (show 14 ≤ n by omega),
    if_pos (show 15 ≤ n by omega),
    if_pos (show 16 ≤ n by omega),
    if_pos (show 18 ≤ n by omega),
    if_pos (show 19 ≤ n by omega),
    if_pos (show 20 ≤ n by omega),
    if_pos (show 21 ≤ n by omega),
    if_pos (show 22 ≤ n by omega),
    if_pos (show 23 ≤ n by omega),
    if_pos (show 24 ≤ n by omega),
    if_pos (show 25 ≤ n by omega),
    if_pos (show 26 ≤ n by omega),
    if_pos (show 27 ≤ n by omega),
    if_pos (show 28 ≤ n by omega),
    if_pos (show 29 ≤ n by omega),
    if_pos (show 31 ≤ n by omega),
    if_pos (show 32 ≤ n by omega),
    if_pos (show 33 ≤ n by omega),
    if_pos (show 34 ≤ n by omega),
    sequence, coeff_mk] at h
  linarith

end A380962

theorem OMA.solution : type_of% @OMA.S_oeis_a380962.main := A380962.recurrence
