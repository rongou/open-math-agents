import OMAStatements.S_mo_441695

/-
Crux. For every n and N, every family C : Fin N → Set (Ambient n)
of closed convex sets, every convex U : Set (Ambient n) with
U ⊆ ⋃ i, C i, every field k, every d : ℕ, and every
c : Finset (Fin N) → k supported on the sets s of cardinality d + 1
for which U ∩ (⋂ i ∈ s, C i) is nonempty, if the alternating
deletion differential of c vanishes on every nerve simplex of
cardinality d + 2, there exists b : Finset (Fin N) → k supported
on the nerve simplices of cardinality d whose differential is c.
-/

namespace OMA

open S_mo_441695
open scoped BigOperators NNReal

private def meets {N n : ℕ} (C : Fin N → Set (Ambient n))
    (U : Set (Ambient n)) (s : Finset (Fin N)) : Prop :=
  ∃ x ∈ U, ∀ i ∈ s, x ∈ C i

private theorem meets_mono {N n : ℕ} {C : Fin N → Set (Ambient n)}
    {U V : Set (Ambient n)} {s t : Finset (Fin N)} (hUV : U ⊆ V) (hst : s ⊆ t)
    (h : meets C U t) : meets C V s := by
  obtain ⟨x, hx, hxt⟩ := h
  exact ⟨x, hUV hx, fun i hi => hxt i (hst hi)⟩

private def supported {α k : Type*} [Zero k] (P : Finset α → Prop)
    (d : ℕ) (c : Finset α → k) : Prop :=
  ∀ s, ¬ (s.card = d ∧ P s) → c s = 0

private def sign {α k : Type*} [LinearOrder α] [Ring k] (s : Finset α) (a : α) : k :=
  (-1 : k) ^ (s.filter (fun b => b < a)).card

private def rawDiff {α k : Type*} [LinearOrder α] [Ring k]
    (c : Finset α → k) (s : Finset α) : k :=
  ∑ a ∈ s, sign s a * c (s.erase a)

private noncomputable def nerveDiff {α k : Type*} [LinearOrder α] [Ring k]
    (P : Finset α → Prop) (d : ℕ) (c : Finset α → k) (s : Finset α) : k := by
  classical
  exact if s.card = d + 1 ∧ P s then rawDiff c s else 0

private theorem rawDiff_sq {α k : Type*} [LinearOrder α] [Field k]
    (c : Finset α → k) (s : Finset α) : rawDiff (rawDiff c) s = 0 := by
  have cancel_lt {a b : α} (ha : a ∈ s) (hab : a < b) :
      (sign s a : k) * sign (s.erase a) b + sign s b * sign (s.erase b) a = 0 := by
    have h₁ : (sign (s.erase a) b : k) = -sign s b := by
      have hh : a ∈ s.filter (fun t => t < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
      unfold sign
      rw [Finset.filter_erase, ← Finset.card_erase_add_one hh, pow_succ]
      simp
    have h₂ : (sign (s.erase b) a : k) = sign s a := by
      have hh : b ∉ s.filter (fun t => t < a) :=
        fun h => (not_lt_of_ge hab.le) (Finset.mem_filter.mp h).2
      simp only [sign, Finset.filter_erase, Finset.erase_eq_of_notMem hh]
    rw [h₁, h₂]
    ring
  simp only [rawDiff, Finset.mul_sum]
  rw [Finset.sum_sigma']
  let swap (p : Sigma (fun _ : α => α)) (_ : p ∈ s.sigma fun a => s.erase a) :
      Sigma (fun _ : α => α) := ⟨p.2, p.1⟩
  refine Finset.sum_involution swap ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    have hcancel :
        (sign s a : k) * sign (s.erase a) b + sign s b * sign (s.erase b) a = 0 := by
      rcases lt_or_gt_of_ne hne.symm with h | h
      · exact cancel_lt ha h
      · rw [add_comm]
        exact cancel_lt hb h
    simp only [swap]
    rw [Finset.erase_right_comm (s := s) (a := a) (b := b)]
    linear_combination c ((s.erase b).erase a) * hcancel
  · rintro ⟨a, b⟩ hp _
    exact fun h => (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1 (congrArg Sigma.fst h)
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    change (⟨b, a⟩ : Sigma (fun _ : α => α)) ∈ s.sigma (fun a => s.erase a)
    exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_erase.mpr ⟨hne.symm, ha⟩⟩
  · rintro ⟨a, b⟩ hp
    rfl

private theorem rawDiff_sub {α k : Type*} [LinearOrder α] [Field k]
    (u v : Finset α → k) (s : Finset α) :
    rawDiff (u - v) s = rawDiff u s - rawDiff v s := by
  simp only [rawDiff, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def downward {α : Type*} (P : Finset α → Prop) : Prop :=
  ∀ ⦃s t⦄, s ⊆ t → P t → P s

private def nerveExact {α : Type*} [LinearOrder α] (k : Type*) [Field k]
    (P : Finset α → Prop) : Prop :=
  ∀ d (c : Finset α → k), supported P (d + 1) c → nerveDiff P (d + 1) c = 0 →
    ∃ b, supported P d b ∧ nerveDiff P d b = c

private noncomputable def restrictC {α k : Type*} [Zero k] (P : Finset α → Prop)
    (c : Finset α → k) (s : Finset α) : k := by
  classical
  exact if P s then c s else 0

private theorem restrict_supported {α k : Type*} [Zero k]
    {P Q : Finset α → Prop} {d : ℕ} {c : Finset α → k} (hc : supported Q d c) :
    supported P d (restrictC P c) := by
  classical
  intro s hs
  by_cases hp : P s
  · simp [restrictC, hp, hc s (fun h => hs ⟨h.1, hp⟩)]
  · simp [restrictC, hp]

private theorem restrict_twice {α k : Type*} [Zero k]
    {P Q : Finset α → Prop} (hPQ : ∀ s, P s → Q s) (c : Finset α → k) :
    restrictC P (restrictC Q c) = restrictC P c := by
  classical
  funext s
  by_cases hs : P s <;> simp [restrictC, hs, hPQ]

private theorem diff_restrict {α k : Type*} [LinearOrder α] [Field k]
    {P Q : Finset α → Prop} (hP : downward P) (hPQ : ∀ s, P s → Q s)
    (d : ℕ) (c : Finset α → k) :
    nerveDiff P d (restrictC P c) = restrictC P (nerveDiff Q d c) := by
  classical
  funext s
  by_cases hp : P s
  · have hraw : rawDiff (restrictC P c) s = rawDiff c s :=
      Finset.sum_congr rfl fun a _ => by
        simp [restrictC, hP (Finset.erase_subset a s) hp]
    simp [nerveDiff, restrictC, hp, hPQ s hp, hraw]
  · simp [nerveDiff, restrictC, hp]

private theorem diff_sub {α k : Type*} [LinearOrder α] [Field k]
    (P : Finset α → Prop) (d : ℕ) (c b : Finset α → k) :
    nerveDiff P d (c - b) = nerveDiff P d c - nerveDiff P d b := by
  classical
  funext s
  by_cases hs : s.card = d + 1 ∧ P s <;>
    simp [nerveDiff, hs, rawDiff_sub]

private theorem restrict_sub {α k : Type*} [Field k]
    (P : Finset α → Prop) (c b : Finset α → k) :
    restrictC P (c - b) = restrictC P c - restrictC P b := by
  classical
  funext s
  by_cases hs : P s <;> simp [restrictC, hs]

private theorem diff_sq {α k : Type*} [LinearOrder α] [Field k]
    {P : Finset α → Prop} (hP : downward P) (d : ℕ) (c : Finset α → k) :
    nerveDiff P (d + 1) (nerveDiff P d c) = 0 := by
  classical
  funext s
  by_cases hs : s.card = d + 1 + 1 ∧ P s
  · have hraw : rawDiff (nerveDiff P d c) s = rawDiff (rawDiff c) s :=
      Finset.sum_congr rfl fun a ha => by
        have hsize : (s.erase a).card = d + 1 := by
          have := Finset.card_erase_add_one ha
          omega
        simp [nerveDiff, hsize, hP (Finset.erase_subset a s) hs.2]
    simp [nerveDiff, hs, hraw, rawDiff_sq]
  · simp [nerveDiff, hs]

private theorem exact_empty {α : Type*} [LinearOrder α] {k : Type*} [Field k]
    {P : Finset α → Prop} (hP : ∀ s, ¬ P s) : nerveExact k P := by
  intro d c hc _
  have hz : c = 0 := funext fun s => hc s fun h => hP s h.2
  refine ⟨0, fun _ _ => rfl, ?_⟩
  rw [hz]
  funext s
  simp [nerveDiff, hP]

private theorem exact_union {α : Type*} [LinearOrder α] {k : Type*} [Field k]
    {P Q : Finset α → Prop} (hP : downward P) (hQ : downward Q)
    (exP : nerveExact k P) (exQ : nerveExact k Q)
    (exI : nerveExact k (fun s => P s ∧ Q s))
    (hi : ∃ a : α, P {a} ∧ Q {a}) :
    nerveExact k (fun s => P s ∨ Q s) := by
  classical
  intro d c hc hd
  let I (s : Finset α) := P s ∧ Q s
  have hI : downward I := fun _ _ h hst => ⟨hP h hst.1, hQ h hst.2⟩
  have hiP (s) (hs : I s) : P s := hs.1
  have hiQ (s) (hs : I s) : Q s := hs.2
  have hPc : nerveDiff P (d + 1) (restrictC P c) = 0 := by
    rw [diff_restrict hP (fun _ => Or.inl) (d + 1) c, hd]
    funext s
    simp [restrictC]
  have hQc : nerveDiff Q (d + 1) (restrictC Q c) = 0 := by
    rw [diff_restrict hQ (fun _ => Or.inr) (d + 1) c, hd]
    funext s
    simp [restrictC]
  obtain ⟨p, hp, hdp⟩ := exP d (restrictC P c) (restrict_supported hc) hPc
  obtain ⟨q, hq, hdq⟩ := exQ d (restrictC Q c) (restrict_supported hc) hQc
  let z := restrictC I (p - q)
  have hz : supported I d z := by
    intro s hs
    by_cases hh : I s
    · have hcard : s.card ≠ d := fun h => hs ⟨h, hh⟩
      simp [z, restrictC, hh, hp s (fun h => hcard h.1), hq s (fun h => hcard h.1)]
    · simp [z, restrictC, hh]
  have hdz : nerveDiff I d z = 0 := by
    rw [show z = restrictC I p - restrictC I q from restrict_sub I p q,
      diff_sub, diff_restrict hI hiP, diff_restrict hI hiQ, hdp, hdq,
      restrict_twice hiP, restrict_twice hiQ, sub_self]
  have hpatch : ∃ p', supported P d p' ∧ nerveDiff P d p' = restrictC P c ∧
      (∀ s, I s → p' s = q s) := by
    cases d with
    | zero =>
      refine ⟨p, hp, hdp, ?_⟩
      intro s hs
      obtain ⟨a, ha⟩ := hi
      have hguard : ({a} : Finset α).card = 0 + 1 ∧ I {a} := ⟨by simp, ha⟩
      have hzero : z ∅ = 0 := by
        simpa [nerveDiff, hguard, rawDiff, sign] using congrFun hdz ({a} : Finset α)
      have hzs : z s = 0 := by
        by_cases h : s = ∅
        · simpa [h] using hzero
        · exact hz s fun ht => h (Finset.card_eq_zero.mp ht.1)
      exact sub_eq_zero.mp (by simpa [z, restrictC, hs] using hzs)
    | succ d =>
      obtain ⟨v, _, hdv⟩ := exI d z hz hdz
      let p' := p - nerveDiff P d v
      refine ⟨p', ?_, ?_, ?_⟩
      · intro s hs
        simp [p', hp s hs, nerveDiff, hs]
      · rw [show p' = p - nerveDiff P d v from rfl, diff_sub, diff_sq hP, sub_zero, hdp]
      · intro s hs
        by_cases hh : s.card = d + 1
        · have heq : nerveDiff P d v s = nerveDiff I d v s := by
            simp [nerveDiff, hh, hs, hiP s hs]
          change p s - nerveDiff P d v s = q s
          rw [heq, hdv]
          simp [z, restrictC, hs]
        · simp [p', nerveDiff, hh, hp s (fun h => hh h.1), hq s (fun h => hh h.1)]
  obtain ⟨p', hp', hdp', hagree⟩ := hpatch
  let b (s : Finset α) := if P s then p' s else q s
  have hbP (s : Finset α) (hs : P s) : b s = p' s := if_pos hs
  have hbQ (s : Finset α) (hs : Q s) : b s = q s := by
    by_cases ht : P s
    · rw [hbP s ht, hagree s ⟨ht, hs⟩]
    · exact if_neg ht
  refine ⟨b, ?_, ?_⟩
  · intro s hs
    by_cases hp : P s
    · exact (hbP s hp).trans (hp' s fun h => hs ⟨h.1, Or.inl h.2⟩)
    · exact (if_neg hp).trans (hq s fun h => hs ⟨h.1, Or.inr h.2⟩)
  · funext s
    by_cases hs : s.card = d + 1 ∧ (P s ∨ Q s)
    · rw [nerveDiff, if_pos hs]
      rcases hs.2 with h | h
      · have hh : s.card = d + 1 ∧ P s := ⟨hs.1, h⟩
        have heq : rawDiff b s = rawDiff p' s :=
          Finset.sum_congr rfl fun a _ => by rw [hbP _ (hP (Finset.erase_subset a s) h)]
        rw [heq]
        simpa [nerveDiff, hh, restrictC, h] using congrFun hdp' s
      · have hh : s.card = d + 1 ∧ Q s := ⟨hs.1, h⟩
        have heq : rawDiff b s = rawDiff q s :=
          Finset.sum_congr rfl fun a _ => by rw [hbQ _ (hQ (Finset.erase_subset a s) h)]
        rw [heq]
        simpa [nerveDiff, hh, restrictC, h] using congrFun hdq s
    · rw [nerveDiff, if_neg hs, hc s hs]

private theorem exact_simplex {α : Type*} [LinearOrder α] {k : Type*} [Field k]
    (J : Finset α) (hJ : J.Nonempty) : nerveExact k (fun s => s ⊆ J) := by
  classical
  intro d c hc hd
  let a := J.min' hJ
  have haJ : a ∈ J := Finset.min'_mem J hJ
  have hmin {s : Finset α} (hs : s ⊆ J) : (sign s a : k) = 1 := by
    have he : s.filter (fun j => j < a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjs, hjlt⟩ := Finset.mem_filter.mp hj
      exact (not_lt_of_ge (Finset.min'_le J j (hs hjs))) hjlt
    simp [sign, he]
  let b (s : Finset α) :=
    if s.card = d ∧ s ⊆ J ∧ a ∉ s then c (insert a s) else 0
  refine ⟨b, fun s hs => if_neg (fun h => hs ⟨h.1, h.2.1⟩), ?_⟩
  funext s
  by_cases hs : s.card = d + 1 ∧ s ⊆ J
  · rw [nerveDiff, if_pos hs]
    by_cases ha : a ∈ s
    · have hsize : (s.erase a).card = d := by
        have := Finset.card_erase_add_one ha
        omega
      have hb : b (s.erase a) = c s := by
        unfold b
        rw [if_pos ⟨hsize, (Finset.erase_subset _ _).trans hs.2, Finset.notMem_erase _ _⟩,
          Finset.insert_erase ha]
      have hsum : (∑ j ∈ s.erase a, sign s j * b (s.erase j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hmem := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, ha⟩
        simp [b, hmem]
      rw [rawDiff, ← Finset.sum_erase_add _ _ ha, hsum, hmin hs.2, one_mul, zero_add, hb]
    · let t := insert a s
      have ht : t.card = d + 1 + 1 ∧ t ⊆ J := by
        exact ⟨by rw [Finset.card_insert_of_notMem ha, hs.1],
          Finset.insert_subset_iff.mpr ⟨haJ, hs.2⟩⟩
      have hdz : rawDiff c t = 0 := by
        simpa [nerveDiff, ht] using congrFun hd t
      have hErase : t.erase a = s := Finset.erase_insert ha
      have hsum : (∑ j ∈ s, sign t j * c (t.erase j)) = -rawDiff b s := by
        rw [rawDiff, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : a ≠ j := fun he => ha (he.symm ▸ hj)
        have hlt : a < j := lt_of_le_of_ne (Finset.min'_le J j (hs.2 hj)) hne
        have hf : a ∈ t.filter (fun l => l < j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hlt⟩
        have hSign : (sign s j : k) = -sign t j := by
          rw [← hErase]
          unfold sign
          rw [Finset.filter_erase, ← Finset.card_erase_add_one hf, pow_succ]
          simp
        have he : t.erase j = insert a (s.erase j) := by
          ext i
          simp only [t, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hi, rfl | hi'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hi, hi'⟩
          · rintro (rfl | ⟨hi, hi'⟩)
            · exact ⟨hne, Or.inl rfl⟩
            · exact ⟨hi, Or.inr hi'⟩
        have hsize : (s.erase j).card = d := by
          have := Finset.card_erase_add_one hj
          omega
        have hh : a ∉ s.erase j := fun h => ha (Finset.erase_subset _ _ h)
        simp [b, he, hSign, hsize, (Finset.erase_subset _ _).trans hs.2, hh]
      rw [rawDiff, ← Finset.sum_erase_add _ _ (show a ∈ t from Finset.mem_insert_self _ _),
        hErase, hsum, hmin ht.2, one_mul] at hdz
      linear_combination -hdz
  · rw [nerveDiff, if_neg hs, hc s hs]

private noncomputable def height {n : ℕ} (x : Ambient n) : ℝ := ∑ j, (x j)^2

private theorem height_continuous (n : ℕ) : Continuous (@height n) := by
  unfold height
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2

private theorem height_combo {n : ℕ} (x y : Ambient n) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    height ((1 - t) • x + t • y) ≤ (1 - t) * height x + t * height y := by
  simp only [height, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change ((1 - t) * x j + t * y j)^2 ≤ (1 - t) * (x j)^2 + t * (y j)^2
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) ht₀) (sq_nonneg (x j - y j))]

private theorem height_midpoint {n : ℕ} {x y : Ambient n} (hne : x ≠ y) :
    height ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (height x + height y) / 2 := by
  have hi : ∃ j, x j ≠ y j := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨i, hi⟩ := hi
  calc
    _ < ∑ j, ((1 / 2 : ℝ) * (x j)^2 + (1 / 2 : ℝ) * (y j)^2) := by
      apply Finset.sum_lt_sum
      · intro j _
        change ((1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * y j)^2 ≤
          (1 / 2 : ℝ) * (x j)^2 + (1 / 2 : ℝ) * (y j)^2
        nlinarith only [sq_nonneg (x j - y j)]
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        change ((1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * y i)^2 <
          (1 / 2 : ℝ) * (x i)^2 + (1 / 2 : ℝ) * (y i)^2
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]
    _ = _ := by
      simp only [height, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

private theorem compact_nerve {N n : ℕ} (C : Fin N → Set (Ambient n))
    (U : Set (Ambient n)) (hU : Convex ℝ U) :
    ∃ K : Set (Ambient n), IsCompact K ∧ Convex ℝ K ∧ K ⊆ U ∧ meets C K = meets C U := by
  classical
  let w (s : {s : Finset (Fin N) // meets C U s}) := Classical.choose s.2
  let K := convexHull ℝ (Set.range w)
  have hw (s : {s : Finset (Fin N) // meets C U s}) :
      w s ∈ U ∧ ∀ i ∈ s.1, w s ∈ C i := Classical.choose_spec s.2
  have hKU : K ⊆ U := convexHull_min (by rintro _ ⟨s, rfl⟩; exact (hw s).1) hU
  refine ⟨K, (Set.finite_range w).isCompact_convexHull ℝ, convex_convexHull ℝ _, hKU, ?_⟩
  funext s
  apply propext
  refine ⟨meets_mono hKU (Finset.Subset.refl _), fun hs => ?_⟩
  exact ⟨w ⟨s, hs⟩, subset_convexHull ℝ _ ⟨⟨s, hs⟩, rfl⟩, (hw ⟨s, hs⟩).2⟩

private noncomputable def active {N n : ℕ} (C : Fin N → Set (Ambient n))
    (u : Ambient n) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => u ∈ C i)

private theorem mem_active {N n : ℕ} {C : Fin N → Set (Ambient n)}
    {u : Ambient n} {i : Fin N} : i ∈ active C u ↔ u ∈ C i := by
  classical
  simp [active]

private theorem height_sublevel {n : ℕ} (r : ℝ) : Convex ℝ {x : Ambient n | height x < r} := by
  intro x hx y hy a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst a
  change height ((1 - b) • x + b • y) < r
  change height x < r at hx
  change height y < r at hy
  have h₁ : b ≤ 1 := by linarith
  refine (height_combo x y b hb h₁).trans_lt ?_
  by_cases h : b = 0
  · simpa [h] using hx
  · have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx.le),
      mul_pos hpos (sub_pos.mpr hy)]

private theorem local_nerve {N n : ℕ} (C : Fin N → Set (Ambient n))
    (hclosed : ∀ i, IsClosed (C i)) (hconvex : ∀ i, Convex ℝ (C i))
    (U : Set (Ambient n)) (hU : Convex ℝ U) (hcover : U ⊆ ⋃ i, C i)
    (u : Ambient n) (hu : u ∈ U) :
    ∃ (D : Fin N → Set (Ambient n)) (W : Set (Ambient n)),
      (∀ i, IsClosed (D i)) ∧ (∀ i, Convex ℝ (D i)) ∧
      Convex ℝ W ∧ W ⊆ (⋃ i, D i) ∧
      meets D W = fun s => meets C (U ∩ {x | height x < height u}) s ∧ s ⊆ active C u := by
  classical
  let V := U ∩ {x | height x < height u}
  let O := ⋂ i : {i : Fin N // u ∉ C i}, (C i.1)ᶜ
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => (hclosed i.1).isOpen_compl
  have huO : u ∈ O := Set.mem_iInter.mpr fun i => i.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO u huO
  let D (i : Fin N) := if u ∈ C i then C i else ∅
  let W := V ∩ Metric.ball u r
  have hW : W ⊆ ⋃ i, D i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx.1.1)
    have hh : u ∈ C i := by
      by_contra hc
      exact (Set.mem_iInter.mp (hball hx.2) ⟨i, hc⟩) hi
    exact Set.mem_iUnion.mpr ⟨i, by simpa [D, hh] using hi⟩
  refine ⟨D, W, fun i => ?_, fun i => ?_,
    (hU.inter (height_sublevel _)).inter (convex_ball _ _), hW, ?_⟩
  · by_cases h : u ∈ C i <;> simp [D, h, hclosed]
  · by_cases h : u ∈ C i <;> simp [D, h, hconvex, convex_empty]
  · funext s
    apply propext
    constructor
    · rintro ⟨x, hx, hxs⟩
      have hi (i : Fin N) (hs : i ∈ s) : u ∈ C i ∧ x ∈ C i := by
        by_cases h : u ∈ C i
        · exact ⟨h, by simpa [D, h] using hxs i hs⟩
        · have hf := hxs i hs
          simp [D, h] at hf
      exact ⟨⟨x, hx.1, fun i hs => (hi i hs).2⟩, fun i hs => mem_active.mpr (hi i hs).1⟩
    · rintro ⟨⟨y, hy, hys⟩, hs⟩
      let p (t : ℝ) := (1 - t) • u + t • y
      have hp : Continuous p :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hp0 : p 0 ∈ Metric.ball u r := by simpa [p, Metric.mem_ball] using hr
      obtain ⟨e, he, he'⟩ :=
        Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hp) 0 hp0
      let t := min (e / 2) (1 / 2)
      have ht : 0 < t := lt_min (by linarith) (by norm_num)
      have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have htball : t ∈ Metric.ball (0 : ℝ) e := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hcomb : (1 - t) + t = 1 := by ring
      have hheight : height (p t) < height u := by
        have hl : height y < height u := hy.2
        exact (height_combo u y t ht.le ht₁).trans_lt (by nlinarith [mul_pos ht (sub_pos.mpr hl)])
      refine ⟨p t, ⟨⟨hU hu hy.1 (sub_nonneg.mpr ht₁) ht.le hcomb, hheight⟩, he' htball⟩, ?_⟩
      intro i hi
      have hui := mem_active.mp (hs hi)
      simpa only [D, if_pos hui] using
        hconvex i hui (hys i hi) (sub_nonneg.mpr ht₁) ht.le hcomb

private theorem min_witness {N n : ℕ} (C : Fin N → Set (Ambient n))
    (hclosed : ∀ i, IsClosed (C i)) {U : Set (Ambient n)} (hU : IsCompact U)
    (s : Finset (Fin N)) (hs : meets C U s) :
    ∃ u ∈ U, (∀ i ∈ s, u ∈ C i) ∧
      ∀ y ∈ U, (∀ i ∈ s, y ∈ C i) → height u ≤ height y := by
  let X := U ∩ ⋂ i : s, C i.1
  have hX : IsCompact X := hU.inter_right (isClosed_iInter fun i : s => hclosed i.1)
  have hsX : X.Nonempty := by
    obtain ⟨y, hy, hys⟩ := hs
    exact ⟨y, hy, Set.mem_iInter.mpr fun i : s => hys i.1 i.2⟩
  obtain ⟨u, hu, hmin⟩ := hX.exists_isMinOn hsX (height_continuous n).continuousOn
  exact ⟨u, hu.1, fun i hi => Set.mem_iInter.mp hu.2 ⟨i, hi⟩,
    fun y hy hys => hmin ⟨hy, Set.mem_iInter.mpr fun i : s => hys i.1 i.2⟩⟩

private noncomputable def nerveSize {N : ℕ} (P : Finset (Fin N) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem nerveSize_lt {N : ℕ} {P Q : Finset (Fin N) → Prop}
    (h : ∀ s, P s → Q s) (hne : ∃ s, Q s ∧ ¬ P s) : nerveSize P < nerveSize Q := by
  classical
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro s hs
    simpa using h s (Finset.mem_filter.mp hs).2
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  obtain ⟨s, hs, ht⟩ := hne
  exact ⟨s, by simp [hs], by simp [ht]⟩

set_option maxHeartbeats 800000 in
private theorem nerve_exact {N n : ℕ} (C : Fin N → Set (Ambient n))
    (hclosed : ∀ i, IsClosed (C i)) (hconvex : ∀ i, Convex ℝ (C i))
    (U : Set (Ambient n)) (hU : Convex ℝ U) (hcover : U ⊆ ⋃ i, C i)
    {k : Type*} [Field k] : nerveExact k (meets C U) := by
  classical
  have step (l : ℕ) :
      ∀ (C : Fin N → Set (Ambient n)) (U : Set (Ambient n)),
        (∀ i, IsClosed (C i)) → (∀ i, Convex ℝ (C i)) →
        Convex ℝ U → U ⊆ (⋃ i, C i) → nerveSize (meets C U) = l →
        nerveExact k (meets C U) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro C U hclosed hconvex hU hcover hl
      obtain ⟨K, hcompact, hK, hKU, hEq⟩ := compact_nerve C U hU
      rw [← hEq]
      have hcoverK := hKU.trans hcover
      have recurse (D : Fin N → Set (Ambient n)) (W : Set (Ambient n))
          (hd : ∀ i, IsClosed (D i)) (hcd : ∀ i, Convex ℝ (D i))
          (hW : Convex ℝ W) (hcoverW : W ⊆ ⋃ i, D i)
          (hsub : ∀ s, meets D W s → meets C K s)
          (hmiss : ∃ s, meets C K s ∧ ¬ meets D W s) :
          nerveExact k (meets D W) := by
        have hsize := nerveSize_lt hsub hmiss
        rw [hEq, hl] at hsize
        exact ih _ hsize D W hd hcd hW hcoverW rfl
      by_cases hneK : K.Nonempty
      · let I := {s : Finset (Fin N) // meets C K s}
        have hneI : (Finset.univ : Finset I).Nonempty := by
          obtain ⟨x, hx⟩ := hneK
          exact ⟨⟨∅, x, hx, by simp⟩, Finset.mem_univ _⟩
        have hmin (s : I) := min_witness C hclosed hcompact s.1 s.2
        choose w hwK hwC hwmin using hmin
        obtain ⟨top, _, htop⟩ := Finset.exists_max_image Finset.univ
          (fun s : I => height (w s)) hneI
        let r := height (w top)
        let V := K ∩ {x | height x < r}
        have hVK : V ⊆ K := Set.inter_subset_left
        have hVconv : Convex ℝ V := hK.inter (height_sublevel r)
        have hmax (s : I) : height (w s) ≤ r := htop s (Finset.mem_univ _)
        have hmid {u v : Ambient n} {s : Finset (Fin N)}
            (hu : u ∈ K) (hv : v ∈ K) (ur : height u = r) (vr : height v = r)
            (huv : u ≠ v) (h₁ : s ⊆ active C u) (h₂ : s ⊆ active C v) :
            meets C V s := by
          let p := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
          have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
          have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
          have hlt : height p < r := by linarith only [height_midpoint huv, ur, vr]
          exact ⟨p, ⟨hK hu hv hn hn hsum, hlt⟩, fun i hi =>
            hconvex i (mem_active.mp (h₁ hi)) (mem_active.mp (h₂ hi)) hn hn hsum⟩
        by_cases hneV : V.Nonempty
        · let events := (Finset.univ.filter fun s : I => height (w s) = r).image w
          have hevent {u : Ambient n} (hu : u ∈ events) :
              ∃ s : I, height (w s) = r ∧ w s = u := by
            obtain ⟨s, hsr, hsu⟩ := Finset.mem_image.mp hu
            exact ⟨s, (Finset.mem_filter.mp hsr).2, hsu⟩
          let complex (E : Finset (Ambient n)) (s : Finset (Fin N)) :=
            meets C V s ∨ ∃ u ∈ E, s ⊆ active C u
          have hdown (E : Finset (Ambient n)) : downward (complex E) := by
            intro s t hst hs
            rcases hs with h | ⟨u, hu, h⟩
            · exact Or.inl (meets_mono (Set.Subset.refl V) hst h)
            · exact Or.inr ⟨u, hu, hst.trans h⟩
          have hexV : nerveExact k (meets C V) :=
            recurse C V hclosed hconvex hVconv (hVK.trans hcoverK)
              (fun s => meets_mono hVK (Finset.Subset.refl s))
              ⟨top.1, top.2, fun ⟨y, hy, hys⟩ =>
                (not_lt_of_ge (hwmin top y hy.1 hys)) hy.2⟩
          have hex (E : Finset (Ambient n)) : E ⊆ events → nerveExact k (complex E) := by
            induction E using Finset.induction_on with
            | empty =>
              intro _
              have he : complex ∅ = meets C V := by
                funext s
                simp [complex]
              rwa [he]
            | insert u E huE ihE =>
              intro hE
              have hu : u ∈ events := hE (Finset.mem_insert_self _ _)
              have hEE : E ⊆ events := (Finset.subset_insert _ _).trans hE
              obtain ⟨s₀, hs₀, rfl⟩ := hevent hu
              let u := w s₀
              have huK : u ∈ K := hwK s₀
              have hur : height u = r := hs₀
              have huJ : (active C u).Nonempty := by
                obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcoverK huK)
                exact ⟨i, mem_active.mpr hi⟩
              have hsJ : s₀.1 ⊆ active C u := fun i hi => mem_active.mpr (hwC s₀ i hi)
              have hmiss : ¬ meets C V (active C u) := by
                rintro ⟨y, hy, hys⟩
                exact (not_lt_of_ge (hur ▸ hwmin s₀ y hy.1 (fun i hi => hys i (hsJ hi)))) hy.2
              obtain ⟨D, W, hDclosed, hDconvex, hW, hcoverW, hDW⟩ :=
                local_nerve C hclosed hconvex K hK hcoverK u huK
              have hlocal : meets D W = fun s => meets C V s ∧ s ⊆ active C u := by
                simpa only [hur] using hDW
              have hlocalExact := recurse D W hDclosed hDconvex hW hcoverW
                (fun s hs => meets_mono hVK (Finset.Subset.refl s) ((congrFun hlocal s).mp hs).1)
                ⟨active C u, ⟨u, huK, fun i hi => mem_active.mp hi⟩,
                  fun h => hmiss ((congrFun hlocal _).mp h).1⟩
              have hIntersect : (fun s => complex E s ∧ s ⊆ active C u) = meets D W := by
                rw [hlocal]
                funext s
                apply propext
                constructor
                · rintro ⟨h | ⟨v, hv, hs⟩, hsu⟩
                  · exact ⟨h, hsu⟩
                  · obtain ⟨t, htr, htv⟩ := hevent (hEE hv)
                    have huv : u ≠ v := by
                      intro he
                      apply huE
                      change u ∈ E
                      rwa [he]
                    exact ⟨hmid huK (htv ▸ hwK t) hur (htv ▸ htr) huv hsu hs, hsu⟩
                · rintro ⟨hs, hsu⟩
                  exact ⟨Or.inl hs, hsu⟩
              have hOverlap : ∃ i : Fin N, complex E {i} ∧ ({i} : Finset (Fin N)) ⊆ active C u := by
                obtain ⟨v, hv⟩ := hneV
                have he : meets D W ∅ := (congrFun hlocal _).mpr
                  ⟨⟨v, hv, by simp⟩, Finset.empty_subset _⟩
                obtain ⟨y, hy, _⟩ := he
                obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcoverW hy)
                exact ⟨i, (congrFun hIntersect {i}).mpr
                  ⟨y, hy, fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩⟩
              have hUnion : complex (insert u E) = fun s => complex E s ∨ s ⊆ active C u := by
                funext s
                apply propext
                simp only [complex, Finset.mem_insert]
                aesop
              rw [hUnion]
              exact exact_union (hdown E) (fun _ _ h hs => h.trans hs)
                (ihE hEE) (exact_simplex _ huJ) (hIntersect ▸ hlocalExact) hOverlap
          have hFull : complex events = meets C K := by
            funext s
            apply propext
            constructor
            · rintro (hs | ⟨u, hu, hsu⟩)
              · exact meets_mono hVK (Finset.Subset.refl s) hs
              · obtain ⟨t, _, rfl⟩ := hevent hu
                exact ⟨w t, hwK t, fun i hi => mem_active.mp (hsu hi)⟩
            · intro hs
              let t : I := ⟨s, hs⟩
              rcases lt_or_eq_of_le (hmax t) with ht | ht
              · exact Or.inl ⟨w t, ⟨hwK t, ht⟩, hwC t⟩
              · have hwt : w t ∈ events :=
                  Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
                exact Or.inr ⟨w t, hwt, fun i hi => mem_active.mpr (hwC t i hi)⟩
          rw [← hFull]
          exact hex events (Finset.Subset.refl _)
        · have htopJ : (active C (w top)).Nonempty := by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcoverK (hwK top))
            exact ⟨i, mem_active.mpr hi⟩
          have hEqJ : meets C K = fun s => s ⊆ active C (w top) := by
            funext s
            apply propext
            constructor
            · intro hs
              let t : I := ⟨s, hs⟩
              have htr : height (w t) = r := (hmax t).antisymm
                (le_of_not_gt fun h => hneV ⟨w t, hwK t, h⟩)
              have htw : w t = w top := by
                by_contra h
                obtain ⟨x, hx, _⟩ := hmid (s := ∅) (hwK t) (hwK top) htr rfl h
                  (Finset.empty_subset _) (Finset.empty_subset _)
                exact hneV ⟨x, hx⟩
              exact fun i hi => mem_active.mpr (htw ▸ hwC t i hi)
            · intro hs
              exact ⟨w top, hwK top, fun i hi => mem_active.mp (hs hi)⟩
          rw [hEqJ]
          exact exact_simplex _ htopJ
      · exact exact_empty (fun s ⟨x, hx, _⟩ => hneK ⟨x, hx⟩)
  exact step _ C U hclosed hconvex hU hcover rfl

private theorem relative_exact {α k : Type*} [LinearOrder α] [Field k]
    (P Q : Finset α → Prop) (hPQ : ∀ s, P s → Q s)
    (hP : ∀ {s t}, s ⊆ t → P t → P s)
    (hQ : ∀ {s t}, s ⊆ t → Q t → Q s)
    (exP : ∀ d (c : Finset α → k), supported P (d + 1) c →
      nerveDiff P (d + 1) c = 0 → ∃ b, supported P d b ∧ nerveDiff P d b = c)
    (exQ : ∀ d (c : Finset α → k), supported Q (d + 1) c →
      nerveDiff Q (d + 1) c = 0 → ∃ b, supported Q d b ∧ nerveDiff Q d b = c)
    (d : ℕ) (c : Finset α → k) (hc : supported (fun s => Q s ∧ ¬ P s) (d + 2) c)
    (hd : nerveDiff (fun s => Q s ∧ ¬ P s) (d + 2) c = 0) :
    ∃ b, supported (fun s => Q s ∧ ¬ P s) (d + 1) b ∧
      nerveDiff (fun s => Q s ∧ ¬ P s) (d + 1) b = c := by
  classical
  have hcP (s : Finset α) (hs : P s) : c s = 0 :=
    hc s (fun h => h.2.2 hs)
  have hzQ : nerveDiff Q (d + 2) c = 0 := by
    funext s
    by_cases hs : s.card = d + 2 + 1 ∧ Q s
    · rw [nerveDiff, if_pos hs]
      by_cases hp : P s
      · exact Finset.sum_eq_zero fun a ha => by
          rw [hcP _ (hP (Finset.erase_subset _ _) hp), mul_zero]
      · have hg : s.card = d + 2 + 1 ∧ Q s ∧ ¬ P s := ⟨hs.1, hs.2, hp⟩
        simpa only [nerveDiff, if_pos hg, Pi.zero_apply] using congrFun hd s
    · simp [nerveDiff, hs]
  obtain ⟨u, hu, hdu⟩ := exQ (d + 1) c
    (fun s hs => hc s (fun h => hs ⟨h.1, h.2.1⟩)) hzQ
  let uP : Finset α → k := fun s => if P s then u s else 0
  have huP : supported P (d + 1) uP := by
    intro s hs
    by_cases hp : P s
    · have hcard : s.card ≠ d + 1 := fun h => hs ⟨h, hp⟩
      simp [uP, hp, hu s (fun h => hcard h.1)]
    · simp [uP, hp]
  have hdP : nerveDiff P (d + 1) uP = 0 := by
    funext s
    by_cases hs : s.card = d + 1 + 1 ∧ P s
    · have hdiff : rawDiff uP s = rawDiff u s := by
        exact Finset.sum_congr rfl fun a ha => by
          rw [show uP (s.erase a) = u (s.erase a) from
            if_pos (hP (Finset.erase_subset _ _) hs.2)]
      have hg : s.card = d + 1 + 1 ∧ Q s := ⟨hs.1, hPQ s hs.2⟩
      rw [nerveDiff, if_pos hs, hdiff, Pi.zero_apply, ← hcP s hs.2]
      simpa only [nerveDiff, if_pos hg] using congrFun hdu s
    · simp [nerveDiff, hs]
  obtain ⟨v, hv, hdv⟩ := exP d uP huP hdP
  let b := u - nerveDiff Q d v
  have hbP (s : Finset α) (hs : P s) : b s = 0 := by
    have heq : nerveDiff Q d v s = nerveDiff P d v s := by
      simp [nerveDiff, hs, hPQ s hs]
    change u s - nerveDiff Q d v s = 0
    rw [heq, hdv]
    simp [uP, hs]
  refine ⟨b, ?_, ?_⟩
  · intro s hs
    by_cases hp : P s
    · exact hbP s hp
    · have hsq : ¬ (s.card = d + 1 ∧ Q s) := fun h => hs ⟨h.1, h.2, hp⟩
      simp [b, nerveDiff, hsq, hu s hsq]
  · funext s
    by_cases hs : s.card = d + 1 + 1 ∧ (Q s ∧ ¬ P s)
    · have heq : rawDiff (nerveDiff Q d v) s = rawDiff (rawDiff v) s := by
        exact Finset.sum_congr rfl fun a ha => by
          have hca : (s.erase a).card = d + 1 := by
            rw [Finset.card_erase_of_mem ha, hs.1]
            omega
          simp [nerveDiff, hca, hQ (Finset.erase_subset _ _) hs.2.1]
      have hg : s.card = d + 1 + 1 ∧ Q s := ⟨hs.1, hs.2.1⟩
      rw [nerveDiff, if_pos hs, show b = u - nerveDiff Q d v from rfl, rawDiff_sub,
        heq, rawDiff_sq, sub_zero]
      simpa only [nerveDiff, if_pos hg] using congrFun hdu s
    · rw [nerveDiff, if_neg hs, hc s (by simpa only [Nat.add_assoc] using hs)]

private def orthant (n : ℕ) : Set (Ambient n) := {x | ∀ i, 0 ≤ x i}

private def form {n : ℕ} (a : Ambient n) : Ambient n →ₗ[ℝ] ℝ where
  toFun := pairing a
  map_add' x y := by
    simp [pairing, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [pairing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by ring

private def weight {n : ℕ} (m : Character n) : Ambient n →ₗ[ℝ] ℝ :=
  form (fun j => (m j : ℝ))

private theorem weight_sub_coordinate {n : ℕ} (m : Character n) (i : Fin n)
    (x : Ambient n) : weight (m - coordinate i) x = weight m x - x i := by
  simp [weight, form, pairing, coordinate, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rfl

private theorem cone_in_orthant {n : ℕ} (S : Subdivision n) (i : Fin S.size) :
    S.cone i ⊆ orthant n := by
  intro x hx
  rw [orthant, ← S.support]
  exact Set.mem_iUnion.mpr ⟨i, hx⟩

private theorem orthant_convex (n : ℕ) : Convex ℝ (orthant n) := by
  intro x hx y hy a b ha hb hab i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private theorem orthant_closed (n : ℕ) : IsClosed (orthant n) := by
  have heq : orthant n = ⋂ i : Fin n, {x | 0 ≤ x i} := by
    ext x
    simp [orthant]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

private def intVec {n : ℕ} (g : Character n) : Ambient n := fun j => (g j : ℝ)

private def generated {n : ℕ} (G : Finset (Character n)) : Submodule ℝ≥0 (Ambient n) where
  carrier := {x | ∃ w : Character n → ℝ, (∀ g ∈ G, 0 ≤ w g) ∧
    x = ∑ g ∈ G, w g • intVec g}
  zero_mem' := ⟨0, fun _ _ => by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨fun g => u g + v g, fun g hg => add_nonneg (hu g hg) (hv g hg), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro r x ⟨w, hw, rfl⟩
    refine ⟨fun g => (r : ℝ) * w g, fun g hg => mul_nonneg r.2 (hw g hg), ?_⟩
    change (r : ℝ) • (∑ g ∈ G, w g • intVec g) = _
    simp only [Finset.smul_sum, smul_smul]

private theorem generator_mem {n : ℕ} {G : Finset (Character n)} {g : Character n}
    (hg : g ∈ G) : intVec g ∈ generated G := by
  classical
  refine ⟨fun a => if a = g then 1 else 0, fun a _ => by by_cases h : a = g <;> simp [h], ?_⟩
  simp [ite_smul, hg]

private theorem smul_generated {n : ℕ} {G : Finset (Character n)} {x : Ambient n}
    {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ generated G) : r • x ∈ generated G :=
  (generated G).smul_mem (⟨r, hr⟩ : ℝ≥0) hx

private theorem convex_generated {n : ℕ} (G : Finset (Character n)) :
    Convex ℝ (generated G : Set (Ambient n)) := by
  intro x hx y hy a b ha hb _
  exact (generated G).add_mem (smul_generated ha hx) (smul_generated hb hy)

private theorem closed_generated {n : ℕ} (G : Finset (Character n))
    (horth : (generated G : Set (Ambient n)) ⊆ orthant n) :
    IsClosed (generated G : Set (Ambient n)) := by
  classical
  let f : Ambient n →ₗ[ℝ] ℝ := form 1
  have hf (x : Ambient n) : f x = ∑ j, x j := by
    change pairing 1 x = _
    simp [pairing]
  have hf_nonneg (x : Ambient n) (hx : x ∈ orthant n) : 0 ≤ f x := by
    rw [hf]
    exact Finset.sum_nonneg fun j _ => hx j
  have hf_zero (x : Ambient n) (hx : x ∈ orthant n) (hfx : f x = 0) : x = 0 := by
    rw [hf, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)] at hfx
    exact funext fun j => hfx j (Finset.mem_univ _)
  let u (g : Character n) := (f (intVec g))⁻¹ • intVec g
  let K := convexHull ℝ (insert 0 (u '' (G : Set (Character n))))
  have hK : IsCompact K := ((G.finite_toSet.image u).insert 0).isCompact_convexHull ℝ
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let graph : Set (Ambient n × K) := {p | p.1 = f p.1 • (p.2 : Ambient n)}
  have hgraph : IsClosed graph :=
    isClosed_eq continuous_fst
      ((f.continuous_of_finiteDimensional.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  have hproj : IsClosed (Prod.fst '' graph) := isClosedMap_fst_of_compactSpace _ hgraph
  have hG (g : Character n) (hg : g ∈ G) : intVec g ∈ orthant n :=
    horth (generator_mem hg)
  have hKsub : K ⊆ (generated G : Set (Ambient n)) := by
    apply convexHull_min _ (convex_generated G)
    rintro x (rfl | ⟨g, hg, rfl⟩)
    · exact (generated G).zero_mem
    · exact smul_generated (inv_nonneg.mpr (hf_nonneg _ (hG g hg))) (generator_mem hg)
  have heq : (generated G : Set (Ambient n)) = orthant n ∩ (Prod.fst '' graph) := by
    ext x
    constructor
    · intro hx
      refine ⟨horth hx, ?_⟩
      by_cases hz : f x = 0
      · have hzero : (0 : Ambient n) ∈ K := subset_convexHull ℝ _ (Set.mem_insert _ _)
        exact ⟨(x, ⟨0, hzero⟩), by simpa [graph, hz] using hf_zero x (horth hx) hz, rfl⟩
      · have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x (horth hx)) (Ne.symm hz)
        obtain ⟨w, hw, hxw⟩ := hx
        let v (g : Character n) := w g * f (intVec g) / f x
        have hval : f x = ∑ g ∈ G, w g * f (intVec g) := by
          conv_lhs => rw [hxw]
          simp
        have hvsum : ∑ g ∈ G, v g = 1 := by
          simp only [v, ← Finset.sum_div, ← hval, div_self hz]
        have hu (g : Character n) (hg : g ∈ G) : u g ∈ K :=
          subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
        have hnormal : (f x)⁻¹ • x ∈ K := by
          have hcomb : (∑ g ∈ G, v g • u g) ∈ K :=
            (convex_convexHull ℝ _).sum_mem
            (fun g hg => div_nonneg (mul_nonneg (hw g hg) (hf_nonneg _ (hG g hg))) hpos.le)
            hvsum hu
          have he : ∑ g ∈ G, v g • u g = (f x)⁻¹ • x := by
            calc
              _ = ∑ g ∈ G, (f x)⁻¹ • (w g • intVec g) := by
                apply Finset.sum_congr rfl
                intro g hg
                by_cases hfg : f (intVec g) = 0
                · simp [v, u, hf_zero _ (hG g hg) hfg]
                · simp only [v, u, smul_smul]
                  congr 1
                  field_simp
              _ = _ := by rw [← Finset.smul_sum, ← hxw]
          rwa [he] at hcomb
        refine ⟨(x, ⟨(f x)⁻¹ • x, hnormal⟩), ?_, rfl⟩
        change x = f x • ((f x)⁻¹ • x)
        rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    · rintro ⟨hx, ⟨⟨y, u⟩, hy, rfl⟩⟩
      change y = f y • (u : Ambient n) at hy
      have hh := smul_generated (hf_nonneg y hx) (hKsub u.2)
      rwa [← hy] at hh
  rw [heq]
  exact (orthant_closed n).inter hproj

private def bad {n : ℕ} (m : Character n) : Set (Ambient n) :=
  {x ∈ orthant n | weight m x < 0}

private def below {n : ℕ} (m : Character n) : Set (Ambient n) :=
  {x ∈ orthant n | ∀ i, weight m x < x i}

private theorem bad_subset_below {n : ℕ} (m : Character n) : bad m ⊆ below m :=
  fun _ hx => ⟨hx.1, fun i => hx.2.trans_le (hx.1 i)⟩

private theorem bad_convex {n : ℕ} (m : Character n) : Convex ℝ (bad m) :=
  (orthant_convex n).inter ((convex_Iio (0 : ℝ)).linear_preimage (weight m))

private theorem below_convex {n : ℕ} (m : Character n) : Convex ℝ (below m) := by
  have heq : below m = orthant n ∩
      ⋂ i : Fin n, (weight (m - coordinate i)) ⁻¹' Set.Iio 0 := by
    ext x
    simp [below, weight_sub_coordinate, sub_neg]
  rw [heq]
  exact (orthant_convex n).inter (convex_iInter fun i =>
    (convex_Iio (0 : ℝ)).linear_preimage _)

private def hasMinimum {n : ℕ} (C : Set (Ambient n)) : Prop :=
  ∃ i : Fin n, ∀ x ∈ C, ∀ j, x i ≤ x j

private theorem survival_iff {n : ℕ} (S : Subdivision n)
    (hmin : ∀ i, hasMinimum (S.cone i))
    (m : Character n) {s : Finset (Fin S.size)} (hs : s.Nonempty) :
    survives m (commonCone S s) ↔
      meets S.cone (below m) s ∧ ¬ meets S.cone (bad m) s := by
  classical
  obtain ⟨a, ha⟩ := hs
  obtain ⟨i, hi⟩ := hmin a
  have horth (x : Ambient n) (hx : x ∈ commonCone S s) : x ∈ orthant n :=
    cone_in_orthant S a (hx a ha)
  have hbad : inDual m (commonCone S s) ↔ ¬ meets S.cone (bad m) s := by
    constructor
    · rintro h ⟨x, hx, hxs⟩
      exact (not_lt_of_ge (h x hxs)) hx.2
    · intro h x hx
      exact le_of_not_gt fun hn => h ⟨x, ⟨horth x hx, hn⟩, hx⟩
  have hbelow : (∀ j, ¬ inDual (m - coordinate j) (commonCone S s)) ↔
      meets S.cone (below m) s := by
    constructor
    · intro h
      have hw : ∃ x ∈ commonCone S s, weight (m - coordinate i) x < 0 := by
        by_contra! hn
        exact h i hn
      obtain ⟨x, hx, hw⟩ := hw
      rw [weight_sub_coordinate, sub_neg] at hw
      exact ⟨x, ⟨horth x hx, fun j => hw.trans_le (hi x (hx a ha) j)⟩, hx⟩
    · rintro ⟨x, hx, hxs⟩ j h
      have hn : weight (m - coordinate j) x < 0 := by
        rw [weight_sub_coordinate, sub_neg]
        exact hx.2 j
      exact (not_lt_of_ge (h x hxs)) hn
  rw [survives, hbad, hbelow, and_comm]

private theorem cone_closed_convex {n : ℕ} (S : Subdivision n) (i : Fin S.size) :
    IsClosed (S.cone i) ∧ Convex ℝ (S.cone i) := by
  have horth := cone_in_orthant S i
  obtain ⟨G, hG⟩ := S.rational i
  change S.cone i = (generated G : Set (Ambient n)) at hG
  rw [hG] at horth ⊢
  exact ⟨closed_generated G horth, convex_generated G⟩

private theorem generated_le {n : ℕ} {G H : Finset (Character n)}
    (h : ∀ g ∈ G, intVec g ∈ generated H) : generated G ≤ generated H := by
  rintro _ ⟨w, hw, rfl⟩
  exact (generated H).sum_mem fun g hg => smul_generated (hw g hg) (h g hg)

private theorem generated_form_nonneg {n : ℕ} {G : Finset (Character n)}
    (f : Ambient n →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, 0 ≤ f (intVec g)) :
    ∀ x ∈ generated G, 0 ≤ f x := by
  rintro _ ⟨w, hw, rfl⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun g hg => mul_nonneg (hw g hg) (hf g hg)

set_option maxHeartbeats 600000 in
private theorem rational_clip {n : ℕ} {C : Set (Ambient n)}
    (hC : IsRationalCone C) (a : Character n) :
    IsRationalCone (C ∩ {x | 0 ≤ weight a x}) := by
  classical
  obtain ⟨G, hG⟩ := hC
  change C = (generated G : Set (Ambient n)) at hG
  let f := weight a
  let fZ (g : Character n) : ℤ := ∑ j, a j * g j
  have hcast (g : Character n) : (fZ g : ℝ) = f (intVec g) := by
    change (↑(∑ j, a j * g j : ℤ) : ℝ) = pairing (intVec a) (intVec g)
    simp [pairing, intVec]
  let A := G.filter fun g => 0 ≤ fZ g
  let B := G.filter fun g => fZ g < 0
  let cross (p q : Character n) := fZ p • q - fZ q • p
  let H := A ∪ (A.product B).image fun t => cross t.1 t.2
  have hA (p : Character n) (hp : p ∈ A) : p ∈ G ∧ 0 ≤ f (intVec p) := by
    obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hp
    exact ⟨hp, hcast p ▸ (by exact_mod_cast hf)⟩
  have hB (q : Character n) (hq : q ∈ B) : q ∈ G ∧ f (intVec q) < 0 := by
    obtain ⟨hq, hf⟩ := Finset.mem_filter.mp hq
    exact ⟨hq, hcast q ▸ (by exact_mod_cast hf)⟩
  have hcross (p q : Character n) :
      intVec (cross p q) = f (intVec p) • intVec q + (-f (intVec q)) • intVec p := by
    rw [← hcast, ← hcast]
    ext j
    simp [intVec, cross, Pi.smul_apply, zsmul_eq_mul, sub_eq_add_neg]
  have hsplit {V : Type} [AddCommMonoid V] (v : Character n → V) :
      (∑ p ∈ A, v p) + (∑ q ∈ B, v q) = ∑ g ∈ G, v g := by
    simpa only [A, B, not_le] using
      Finset.sum_filter_add_sum_filter_not G (fun g => 0 ≤ fZ g) v
  refine ⟨H, ?_⟩
  change C ∩ {x | 0 ≤ f x} = (generated H : Set (Ambient n))
  rw [hG]
  ext x
  constructor
  · rintro ⟨⟨w, hw, hx⟩, hfx⟩
    change 0 ≤ f x at hfx
    let X := ∑ p ∈ A, w p • intVec p
    let Y := ∑ q ∈ B, w q • intVec q
    let P := ∑ p ∈ A, w p * f (intVec p)
    let N := ∑ q ∈ B, w q * (-f (intVec q))
    have hXY : X + Y = x := (hsplit _).trans hx.symm
    have hPN : 0 ≤ P - N := by
      have hval : f x = P - N := by
        rw [← hXY, map_add]
        simp [X, Y, P, N, map_sum, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      rwa [hval] at hfx
    have hNterm (q : Character n) (hq : q ∈ B) : 0 ≤ w q * (-f (intVec q)) :=
      mul_nonneg (hw q (hB q hq).1) (neg_nonneg.mpr (hB q hq).2.le)
    have hX : X ∈ generated H :=
      (generated H).sum_mem fun p hp =>
        smul_generated (hw p (hA p hp).1) (generator_mem (Finset.mem_union_left _ hp))
    by_cases hp0 : P = 0
    · have hn0 : N = 0 := le_antisymm (by linarith) (Finset.sum_nonneg hNterm)
      have hwB (q : Character n) (hq : q ∈ B) : w q = 0 := by
        have he := (Finset.sum_eq_zero_iff_of_nonneg hNterm).mp hn0 q hq
        exact (mul_eq_zero.mp he).resolve_right (neg_ne_zero.mpr (ne_of_lt (hB q hq).2))
      have hy : Y = 0 := Finset.sum_eq_zero fun q hq => by rw [hwB q hq, zero_smul]
      rwa [← hXY, hy, add_zero]
    · have hp : 0 < P := lt_of_le_of_ne
        (Finset.sum_nonneg fun p hp => mul_nonneg (hw p (hA p hp).1) (hA p hp).2)
        (Ne.symm hp0)
      let Z := ∑ p ∈ A, ∑ q ∈ B, (w p * w q / P) • intVec (cross p q)
      have hz : Z ∈ generated H := by
        refine (generated H).sum_mem fun p hp' => (generated H).sum_mem fun q hq => ?_
        apply smul_generated (div_nonneg (mul_nonneg (hw p (hA p hp').1) (hw q (hB q hq).1)) hp.le)
        have hh : cross p q ∈ (A.product B).image (fun t => cross t.1 t.2) :=
          Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp', hq⟩, rfl⟩
        exact generator_mem (Finset.mem_union_right A hh)
      have hterm (p q : Character n) :
          (w p * w q / P) • intVec (cross p q) =
            (w p * f (intVec p) / P) • (w q • intVec q) +
            (w q * (-f (intVec q)) / P) • (w p • intVec p) := by
        rw [hcross, smul_add]
        simp only [smul_smul]
        have h₁ : w p * w q / P * f (intVec p) = w p * f (intVec p) / P * w q := by ring
        have h₂ : w p * w q / P * (-f (intVec q)) =
            w q * (-f (intVec q)) / P * w p := by ring
        rw [h₁, h₂]
      have hleft : (∑ p ∈ A, ∑ q ∈ B, (w p * f (intVec p) / P) •
          (w q • intVec q)) = Y := by
        simp only [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_div]
        change (P / P) • Y = Y
        rw [div_self hp0, one_smul]
      have hright : (∑ p ∈ A, ∑ q ∈ B, (w q * (-f (intVec q)) / P) •
          (w p • intVec p)) = (N / P) • X := by
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_div]
        rfl
      have hZ : Z = Y + (N / P) • X := by
        simp only [Z, hterm, Finset.sum_add_distrib, hleft, hright]
      have hr : 0 ≤ 1 - N / P := by
        apply sub_nonneg.mpr ((div_le_iff₀ hp).mpr _)
        linarith
      have he : (1 - N / P) • X + Z = x := by
        rw [hZ, add_comm Y, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, hXY]
      rw [← he]
      exact (generated H).add_mem (smul_generated hr hX) hz
  · intro hx
    have hgen (g : Character n) (hg : g ∈ H) :
        intVec g ∈ generated G ∧ 0 ≤ f (intVec g) := by
      rcases Finset.mem_union.mp hg with hg | hg
      · exact ⟨generator_mem (hA g hg).1, (hA g hg).2⟩
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        rw [hcross]
        refine ⟨(generated G).add_mem
          (smul_generated (hA p hp).2 (generator_mem (hB q hq).1))
          (smul_generated (neg_nonneg.mpr (hB q hq).2.le) (generator_mem (hA p hp).1)), ?_⟩
        simp only [map_add, map_smul, smul_eq_mul]
        linarith only [show f (intVec p) * f (intVec q) +
          -f (intVec q) * f (intVec p) = 0 by ring]
    exact ⟨generated_le (fun g hg => (hgen g hg).1) hx,
      generated_form_nonneg f (fun g hg => (hgen g hg).2) x hx⟩

private theorem pairing_add_smul {n : ℕ} (b a x : Ambient n) (r : ℝ) :
    pairing (b + r • a) x = pairing b x + r * pairing a x := by
  simp [pairing, Pi.add_apply, Pi.smul_apply, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem face_subset {n : ℕ} {C D : Set (Ambient n)} (h : IsFace C D) :
    D ⊆ C := by
  obtain ⟨a, ha, rfl⟩ := h
  exact fun _ hx => hx.1

private theorem face_refl {n : ℕ} (C : Set (Ambient n)) : IsFace C C := by
  have hz (x : Ambient n) : pairing 0 x = 0 := by simp [pairing]
  exact ⟨0, fun x _ => (hz x).symm.le, by ext x; simp [hz]⟩

private theorem face_restrict {n : ℕ} {C D E : Set (Ambient n)}
    (hD : IsFace C D) (hE : E ⊆ C) : IsFace E (E ∩ D) := by
  obtain ⟨a, ha, rfl⟩ := hD
  refine ⟨a, fun x hx => ha x (hE hx), ?_⟩
  ext x
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hE h.1, h.2⟩⟩

private theorem face_inter {n : ℕ} {C D E : Set (Ambient n)}
    (hD : IsFace C D) (hE : IsFace C E) : IsFace C (D ∩ E) := by
  obtain ⟨a, ha, rfl⟩ := hD
  obtain ⟨b, hb, rfl⟩ := hE
  have hab (x : Ambient n) : pairing (a + b) x = pairing a x + pairing b x := by
    simpa using pairing_add_smul a b x 1
  refine ⟨a + b, fun x hx => hab x ▸ add_nonneg (ha x hx) (hb x hx), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, hab]
  constructor
  · rintro ⟨⟨hx, hax⟩, _, hbx⟩
    exact ⟨hx, by rw [hax, hbx, add_zero]⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨hx, by linarith [ha x hx, hb x hx]⟩, hx, by linarith [ha x hx, hb x hx]⟩

private theorem face_generators {n : ℕ} {G : Finset (Character n)} {D : Set (Ambient n)}
    (h : IsFace (generated G : Set (Ambient n)) D) :
    ∃ H ⊆ G, D = (generated H : Set (Ambient n)) := by
  classical
  obtain ⟨a, ha, rfl⟩ := h
  let f := form a
  let H := G.filter fun g => f (intVec g) = 0
  have hH : H ⊆ G := Finset.filter_subset _ _
  refine ⟨H, hH, ?_⟩
  ext x
  change (x ∈ generated G ∧ f x = 0) ↔ x ∈ generated H
  constructor
  · rintro ⟨⟨w, hw, hx⟩, hz⟩
    have hval : (∑ g ∈ G, w g * f (intVec g)) = 0 := by
      simpa only [hx, map_sum, map_smul, smul_eq_mul] using hz
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun g hg =>
      mul_nonneg (hw g hg) (ha _ (generator_mem hg))).mp hval
    refine ⟨w, fun g hg => hw g (hH hg), ?_⟩
    rw [hx]
    simp only [H, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g hg
    by_cases hg0 : f (intVec g) = 0
    · simp [hg0]
    · have hw0 := (mul_eq_zero.mp (hterm g hg)).resolve_right hg0
      simp [hg0, hw0]
  · intro hx
    refine ⟨generated_le (fun g hg => generator_mem (hH hg)) hx, ?_⟩
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun g hg => by rw [(Finset.mem_filter.mp hg).2, mul_zero]

private theorem face_rational {n : ℕ} {C D : Set (Ambient n)}
    (hC : IsRationalCone C) (hD : IsFace C D) : IsRationalCone D := by
  obtain ⟨G, hG⟩ := hC
  change C = (generated G : Set (Ambient n)) at hG
  subst C
  obtain ⟨H, _, hH⟩ := face_generators hD
  exact ⟨H, hH⟩

private theorem face_trans {n : ℕ} {C D E : Set (Ambient n)}
    (hC : IsRationalCone C) (hD : IsFace C D) (hE : IsFace D E) : IsFace C E := by
  obtain ⟨a, ha, rfl⟩ := hD
  obtain ⟨b, hb, rfl⟩ := hE
  obtain ⟨G, hG⟩ := hC
  change C = (generated G : Set (Ambient n)) at hG
  subst C
  let R (g : Character n) := max 0 (-pairing b (intVec g) / pairing a (intVec g))
  let L := ∑ g ∈ G, R g
  have hLgen (g : Character n) (hg : g ∈ G) : 0 ≤ pairing (b + L • a) (intVec g) := by
    have hga := ha _ (generator_mem hg)
    rw [pairing_add_smul]
    rcases eq_or_lt_of_le hga with h0 | hp
    · rw [← h0, mul_zero, add_zero]
      exact hb _ ⟨generator_mem hg, h0.symm⟩
    · have hsum : R g ≤ L := Finset.single_le_sum (f := R) (fun g _ => le_max_left _ _) hg
      have hl : -pairing b (intVec g) / pairing a (intVec g) ≤ L :=
        (show _ ≤ R g from le_max_right _ _).trans hsum
      have hh := (div_le_iff₀ hp).mp hl
      linarith
  have hL (x : Ambient n) (hx : x ∈ generated G) :
      0 ≤ pairing b x + L * pairing a x := by
    rw [← pairing_add_smul]
    exact generated_form_nonneg (form (b + L • a)) hLgen x hx
  refine ⟨b + (L + 1) • a, ?_, ?_⟩
  · intro x hx
    rw [pairing_add_smul]
    linarith [hL x hx, ha x hx]
  · ext x
    simp only [Set.mem_setOf_eq, pairing_add_smul]
    constructor
    · rintro ⟨⟨hx, hxa⟩, hxb⟩
      exact ⟨hx, by rw [hxa, hxb, mul_zero, add_zero]⟩
    · rintro ⟨hx, he⟩
      have hxa : pairing a x = 0 := by linarith [hL x hx, ha x hx]
      exact ⟨⟨hx, hxa⟩, by simpa [hxa] using he⟩

private theorem faces_intersect {n : ℕ} {C D X Y : Set (Ambient n)}
    (hC : IsRationalCone C) (hX : IsFace C X) (hY : IsFace D Y)
    (hCD : IsFace C (C ∩ D)) : IsFace X (X ∩ Y) := by
  have h₁ := face_restrict hCD (face_subset hX)
  have he₁ : X ∩ (C ∩ D) = X ∩ D := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, face_subset hX hx.1, hx.2⟩⟩
  rw [he₁] at h₁
  have h₂ := face_restrict hY (Set.inter_subset_right : X ∩ D ⊆ D)
  have he₂ : (X ∩ D) ∩ Y = X ∩ Y := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, face_subset hY hx.2⟩, hx.2⟩⟩
  rw [he₂] at h₂
  exact face_trans (face_rational hC hX) h₁ h₂

private theorem vanishes_of_minimum {n : ℕ} {k : Type*} [Field k] (S : Subdivision n)
    (hmin : ∀ i, hasMinimum (S.cone i)) : HigherCohomologyVanishes k S := by
  intro m d c hc hd
  classical
  let P := meets S.cone (bad m)
  let Q := meets S.cone (below m)
  have covers (U : Set (Ambient n)) (hU : U ⊆ orthant n) : U ⊆ ⋃ i, S.cone i := by
    rw [S.support]
    exact hU
  have hP := nerve_exact S.cone (fun i => (cone_closed_convex S i).1)
    (fun i => (cone_closed_convex S i).2) (bad m) (bad_convex m) (covers _ fun _ h => h.1)
    (k := k)
  have hQ := nerve_exact S.cone (fun i => (cone_closed_convex S i).1)
    (fun i => (cone_closed_convex S i).2) (below m) (below_convex m) (covers _ fun _ h => h.1)
    (k := k)
  have hsupp (q : ℕ) (v : Finset (Fin S.size) → k) :
      IsCochain S m q v ↔ supported (fun s => Q s ∧ ¬ P s) (q + 1) v := by
    have hguard (s : Finset (Fin S.size)) :
        (s.card = q + 1 ∧ survives m (commonCone S s)) ↔
        (s.card = q + 1 ∧ Q s ∧ ¬ P s) := by
      by_cases hs : s.card = q + 1
      · have hn : s.Nonempty := Finset.card_pos.mp (by omega)
        simp only [hs, true_and]
        exact survival_iff S hmin m hn
      · simp [hs]
    unfold IsCochain supported
    simp only [hguard]
  have hdiff (q : ℕ) (v : Finset (Fin S.size) → k) :
      coboundary S m q v = nerveDiff (fun s => Q s ∧ ¬ P s) (q + 1) v := by
    funext s
    by_cases hs : s.card = q + 2
    · have hn : s.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hv : survives m (commonCone S s)
      · have hh := (survival_iff S hmin m hn).mp hv
        simp [coboundary, nerveDiff, rawDiff, sign, hs, hv, P, Q, hh]
      · have hh := mt (survival_iff S hmin m hn).mpr hv
        simp [coboundary, nerveDiff, hs, hv, P, Q, hh]
    · simp [coboundary, nerveDiff, hs]
  obtain ⟨b, hb, hdb⟩ := relative_exact P Q
    (fun s => meets_mono (bad_subset_below m) (Finset.Subset.refl s))
    (meets_mono (Set.Subset.refl _)) (meets_mono (Set.Subset.refl _))
    hP hQ d c ((hsupp _ _).mp hc) (by rw [← hdiff]; exact hd)
  exact ⟨b, (hsupp _ _).mpr hb, (hdiff _ _).trans hdb⟩

private def minRegion {n : ℕ} (i : Fin n) : Set (Ambient n) :=
  {x | ∀ j, x i ≤ x j}

private theorem weight_coordinate {n : ℕ} (i : Fin n) (x : Ambient n) :
    weight (coordinate i) x = x i := by
  change pairing (intVec (coordinate i)) x = x i
  simp [pairing, intVec, coordinate, ite_mul]

private theorem rational_minRegion {n : ℕ} {C : Set (Ambient n)}
    (hC : IsRationalCone C) (i : Fin n) : IsRationalCone (C ∩ minRegion i) := by
  classical
  have hcuts (s : Finset (Fin n)) : IsRationalCone (C ∩ {x | ∀ j ∈ s, x i ≤ x j}) := by
    induction s using Finset.induction_on with
    | empty => simpa using hC
    | insert j s hj ih =>
      convert rational_clip ih (coordinate j - coordinate i) using 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_insert,
        forall_eq_or_imp, weight_sub_coordinate, weight_coordinate, sub_nonneg]
      tauto
  simpa [minRegion] using hcuts Finset.univ

private theorem minRegion_face {n : ℕ} (C : Set (Ambient n)) (i j : Fin n) :
    IsFace (C ∩ minRegion i) ((C ∩ minRegion i) ∩ minRegion j) := by
  refine ⟨intVec (coordinate j - coordinate i), ?_, ?_⟩
  · intro x hx
    change 0 ≤ weight (coordinate j - coordinate i) x
    rw [weight_sub_coordinate, weight_coordinate]
    exact sub_nonneg.mpr (hx.2 j)
  · ext x
    change (x ∈ C ∩ minRegion i ∧ x ∈ minRegion j) ↔
      (x ∈ C ∩ minRegion i ∧ weight (coordinate j - coordinate i) x = 0)
    rw [weight_sub_coordinate, weight_coordinate, sub_eq_zero]
    exact ⟨fun ⟨hx, hy⟩ => ⟨hx, le_antisymm (hy i) (hx.2 j)⟩,
      fun ⟨hx, he⟩ => ⟨hx, fun l => he.symm ▸ hx.2 l⟩⟩

private theorem minBase_inter {n : ℕ} {C D : Set (Ambient n)}
    (h : IsFace C (C ∩ D)) (i j : Fin n) :
    IsFace (C ∩ minRegion i) ((C ∩ minRegion i) ∩ (D ∩ minRegion j)) := by
  have h₁ := face_restrict h (Set.inter_subset_left : C ∩ minRegion i ⊆ C)
  have h₂ := face_inter h₁ (minRegion_face C i j)
  convert h₂ using 1
  ext x
  simp only [Set.mem_inter_iff]
  tauto

private theorem minimum_refinement {n : ℕ} (hn : 0 < n) (S : Subdivision n) :
    ∃ T : Subdivision n, Refines T S ∧ ∀ i, hasMinimum (T.cone i) := by
  classical
  let base (a : Fin S.size) (i : Fin n) := S.cone a ∩ minRegion i
  let family : Set (Set (Ambient n)) := {D | ∃ a i, IsFace (base a i) D}
  have hbase (a : Fin S.size) (i : Fin n) : IsRationalCone (base a i) :=
    rational_minRegion (S.rational a) i
  have hgens := hbase
  choose gs hgs using hgens
  have hfinite : family.Finite := by
    let F (p : Fin S.size × Fin n) : Finset (Set (Ambient n)) :=
      (gs p.1 p.2).powerset.image fun H => (generated H : Set (Ambient n))
    refine (Finset.univ.biUnion F).finite_toSet.subset ?_
    rintro D ⟨a, i, hD⟩
    have he : base a i = (generated (gs a i) : Set (Ambient n)) := hgs a i
    rw [he] at hD
    obtain ⟨H, hH, hD⟩ := face_generators hD
    exact Finset.mem_biUnion.mpr ⟨(a, i), Finset.mem_univ _,
      Finset.mem_image.mpr ⟨H, Finset.mem_powerset.mpr hH, hD.symm⟩⟩
  letI := hfinite.fintype
  let e := (Fintype.equivFin family).symm
  let f (a : Fin (Fintype.card family)) := (e a).val
  have hf (a : Fin (Fintype.card family)) : f a ∈ family := (e a).property
  have hsurj (D : Set (Ambient n)) (hD : D ∈ family) : ∃ a, f a = D :=
    ⟨e.symm ⟨D, hD⟩, congrArg Subtype.val (e.apply_symm_apply ⟨D, hD⟩)⟩
  let T : Subdivision n :=
    { size := Fintype.card family
      cone := f
      distinct := fun _ _ h => e.injective (Subtype.ext h)
      rational := fun a => by
        obtain ⟨b, i, h⟩ := hf a
        exact face_rational (hbase b i) h
      faces := fun a D hD => by
        obtain ⟨b, i, h⟩ := hf a
        exact hsurj D ⟨b, i, face_trans (hbase b i) h hD⟩
      intersections := fun a b => by
        obtain ⟨a', i, ha⟩ := hf a
        obtain ⟨b', j, hb⟩ := hf b
        exact faces_intersect (hbase a' i) ha hb (minBase_inter (S.intersections a' b') i j)
      support := by
        ext x
        change (x ∈ ⋃ a, f a) ↔ x ∈ orthant n
        constructor
        · intro h
          obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
          obtain ⟨b, i, hb⟩ := hf a
          exact cone_in_orthant S b (face_subset hb ha).1
        · intro hx
          have hxS : x ∈ ⋃ a, S.cone a := by rwa [S.support]
          obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hxS
          have hFin : (Finset.univ : Finset (Fin n)).Nonempty :=
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x hFin
          obtain ⟨b, hb⟩ := hsurj (base a i) ⟨a, i, face_refl _⟩
          exact Set.mem_iUnion.mpr ⟨b, hb ▸ ⟨ha, fun j => hi j (Finset.mem_univ _)⟩⟩ }
  refine ⟨T, ?_, ?_⟩
  · intro a
    obtain ⟨b, i, h⟩ := hf a
    exact ⟨b, fun _ hx => (face_subset h hx).1⟩
  · intro a
    obtain ⟨b, i, h⟩ := hf a
    exact ⟨i, fun _ hx => (face_subset h hx).2⟩

end OMA

open OMA.S_mo_441695 in
theorem OMA.solution : type_of% @OMA.S_mo_441695.main := by
  intro k _ n S
  by_cases hn : 0 < n
  · obtain ⟨T, hTS, hT⟩ := minimum_refinement hn S
    exact ⟨T, hTS, vanishes_of_minimum T hT⟩
  · have hn' : n = 0 := by omega
    subst n
    have hcone (i : Fin S.size) : S.cone i = Set.univ := by
      obtain ⟨G, hG⟩ := S.rational i
      rw [hG]
      exact Set.eq_univ_of_forall fun x => ⟨0, fun _ _ => by simp, Subsingleton.elim _ _⟩
    have hcard (s : Finset (Fin S.size)) : s.card ≤ 1 :=
      Finset.card_le_one.mpr fun i _ j _ => S.distinct ((hcone i).trans (hcone j).symm)
    refine ⟨S, fun i => ⟨i, Set.Subset.refl _⟩, ?_⟩
    intro m q c hc _
    have hz : c = 0 := by
      funext s
      apply hc
      have := hcard s
      omega
    refine ⟨0, fun _ _ => rfl, ?_⟩
    rw [hz]
    funext s
    simp [coboundary]
