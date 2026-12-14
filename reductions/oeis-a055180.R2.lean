import OMAStatements.S_oeis_a055180

-- Reduction: oeis-a055180.R2
-- Credit: @istamenkovic
-- Agent: codex
-- Model: gpt-6.3-astra
-- Source: https://oeis.org/A055180

/-!
# Coverage by initial runs in Kimberling's cumulative counting sequence

Start with the list [4]. In each round every distinct integer x already in the
list contributes the pair consisting of x and its current frequency. Call x a
label and the second entry its report. A label that starts with one copy and
receives no further reports runs through consecutive frequencies. Let R(T)
count the pairs of a stage t < T and a label still in such an initial run.

H1 is a finite bound on the total frequency of any collection of labels.
Split the sources of their reports at time t. Each old source can report each
selected value at most once. Each new source has at most h rounds to report.
We use this to bound the growth of the number of labels in every short block.

If m is missing through stage T, each label contributes at most m stages to
R(T). Writing D(T) for the number of distinct labels, run_mass therefore gives
R(T) ≤ m D(T). Under H1, square_growth gives D(L²) ≤ 17 L³ for L positive.
H2 asks that R(L²)/L³ be unbounded. Taking the threshold 17 m in H2 then
forces m to appear by the corresponding square stage.

The link between isolated reports and unit increases was also observed for
this seed by AllInStride and for seed one in the A055171 reduction.
-/

namespace OMA.R_oeis_a055180_R2
open OMA.S_oeis_a055180 Finset

/-- Total frequency of selected labels, with old and new reporters counted separately. -/
def H1 : Prop := ∀ (t h : ℕ) (s : Finset ℕ),
    ∑ x ∈ s, (stage (t+h)).count x ≤
      s.card * (t+h+1+(stage t).toFinset.card) +
        h * ((stage (t+h)).toFinset.card - (stage t).toFinset.card)

/-- The cumulative number of pairs of a stage and a label still on its initial
run of unit increases, divided by L³ at horizon L², is unbounded. -/
def H2 : Prop := ∀ C : ℕ, ∃ L : ℕ, 0 < L ∧
    C * L^3 < ∑ t ∈ range (L^2), ((stage t).toFinset.filter fun x =>
      ∃ b ≤ t, (stage b).count x = 1 ∧ (stage t).count x = t-b+1).card

lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases h : x ∈ stage a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055180.R1.lean#L53-L60 (via LTS Wiki)
lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (stage k).count v = m) :
    m ∈ stage (k + 1) := by
  have hv : v ∈ (stage k).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.count_pos_iff.mp (he.symm ▸ hm)
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

/-- A label starting with frequency one which has gained exactly its age has
reported every positive number up to its present frequency. -/
lemma run_reports {b t x m : ℕ} (hb : b ≤ t) (he : (stage b).count x = 1)
    (ht : (stage t).count x = t-b+1) (hm : 0 < m) (hmx : m ≤ (stage t).count x) :
    m ∈ stage (t+1) := by
  let j := b + (m-1)
  have hj : b ≤ j := by dsimp [j]; omega
  have hjt : j ≤ t := by dsimp [j]; omega
  have hx : x ∈ stage b := List.count_pos_iff.mp (by omega)
  have hxj := List.mem_toFinset.mp (support_mono hj (List.mem_toFinset.mpr hx))
  have lo := count_growth hx hj
  have hi := count_growth hxj hjt
  have hjm : (stage j).count x = m := by dsimp [j] at *; omega
  exact List.mem_toFinset.mp (support_mono (Nat.succ_le_succ hjt)
    (List.mem_toFinset.mpr (count_occurs j x m hm hjm)))

/-- Bound all the run lengths at once, also when the missing value is merely
absent from the prefix through T. -/
lemma run_mass {T m : ℕ} (hm : 0 < m) (miss : m ∉ stage T) :
    (∑ t ∈ range T, ((stage t).toFinset.filter fun x =>
      ∃ b ≤ t, (stage b).count x = 1 ∧ (stage t).count x = t-b+1).card) ≤
    (stage T).toFinset.card * m := by
  let Q (t x : ℕ) := 0 < (stage t).count x ∧ (stage t).count x < m
  have one (x : ℕ) : ((range T).filter fun t => Q t x).card ≤ m := by
    refine le_trans ?_ (le_of_eq (card_range m))
    apply card_le_card_of_injOn (fun t => (stage t).count x)
    · intro t ht
      exact mem_range.mpr (mem_filter.mp ht).2.2
    · intro i hi j hj he
      have hxi := List.count_pos_iff.mp (mem_filter.mp hi).2.1
      have hxj := List.count_pos_iff.mp (mem_filter.mp hj).2.1
      change (stage i).count x = (stage j).count x at he
      rcases le_total i j with h | h
      · have := count_growth hxi h
        omega
      · have := count_growth hxj h
        omega
  calc
    _ ≤ ∑ t ∈ range T, ((stage T).toFinset.filter fun x => Q t x).card := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      apply card_le_card
      intro x hx
      obtain ⟨hs, b, hb, e, eq⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨support_mono h.le hs, List.count_pos_iff.mpr (List.mem_toFinset.mp hs), ?_⟩
      by_contra! hmx
      have hit := run_reports hb e eq hm hmx
      exact miss (List.mem_toFinset.mp (support_mono h (List.mem_toFinset.mpr hit)))
    _ = ∑ x ∈ (stage T).toFinset, ((range T).filter fun t => Q t x).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ (stage T).toFinset, m := sum_le_sum (fun x _ => one x)
    _ = _ := by simp

/-- A label other than the seed was previously printed as a frequency. -/
lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 4 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 4 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [stage, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      rw [List.mem_eraseDups] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | e
      · exact old hx
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩

/-- Over h rounds only h times the number of new labels is available for
incoming reports from new sources. Producers above the cutoff have used up
at least twice h squared of these reports each. -/
lemma block_growth (capacity : H1) (t h : ℕ) :
    (stage (t+h)).toFinset.card ≤
      (stage t).toFinset.card + 2 * (t+h+5+2*h^2) := by
  by_cases hh : h = 0
  · subst h; simp
  let D := (stage t).toFinset.card
  let E := (stage (t+h)).toFinset.card
  let P := t+h+1+D
  let cutoff := P+2*h^2+4
  let high := (stage (t+h)).toFinset.filter fun x => cutoff ≤ (stage (t+h)).count x
  have cap := capacity t h high
  have spent : high.card * (P+2*h^2) ≤ ∑ x ∈ high, (stage (t+h)).count x := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    exact le_trans (Nat.le_add_right _ 4) (mem_filter.mp hx).2
  have thin : 2*(h*high.card) ≤ E-D := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
    have hcap : high.card * (P+2*h^2) ≤ high.card * P + h * (E-D) := spent.trans cap
    rw [mul_add] at hcap
    rw [show h * (2 * (h * high.card)) = high.card * (2*h^2) by ring]
    exact Nat.le_of_add_le_add_left hcap
  let outputs := (range h ×ˢ high).image fun z => (stage (t+z.1)).count z.2
  have cover : (stage (t+h)).toFinset ⊆ range cutoff ∪ outputs := by
    intro v hv
    by_cases small : v < cutoff
    · exact mem_union_left _ (mem_range.mpr small)
    have hv' := List.mem_toFinset.mp hv
    rcases origin hv' with h4 | ⟨j, hj, x, hx, he⟩
    · dsimp [cutoff] at small; omega
    have hjt : t ≤ j := by
      by_contra! before
      have bound := capacity t 0 {x}
      simp only [sum_singleton, card_singleton, one_mul, zero_mul, add_zero] at bound
      have earlier := count_mono before.le x
      dsimp [cutoff, P, D] at small
      omega
    have inHigh : x ∈ high := mem_filter.mpr
      ⟨support_mono hj.le (List.mem_toFinset.mpr hx),
       le_trans (by omega : cutoff ≤ (stage j).count x) (count_mono hj.le x)⟩
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨(j-t, x), mem_product.mpr ⟨mem_range.mpr (by omega), inHigh⟩, ?_⟩
    simpa only [Nat.add_sub_of_le hjt] using he
  have nout : outputs.card ≤ h*high.card := by
    calc
      _ ≤ (range h ×ˢ high).card := card_image_le
      _ = _ := by rw [card_product, card_range]
  have bound : E ≤ cutoff + h*high.card := calc
    _ ≤ (range cutoff ∪ outputs).card := card_le_card cover
    _ ≤ (range cutoff).card + outputs.card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; omega
  change E ≤ D + 2 * (t+h+5+2*h^2)
  dsimp [cutoff,P] at bound
  omega

/-- Divide the square horizon into L blocks of length L. -/
lemma square_growth (capacity : H1) {L : ℕ} (hL : 0 < L) :
    (stage (L^2)).toFinset.card ≤ 17*L^3 := by
  have hsq : 1 ≤ L^2 := by exact Nat.one_le_pow _ _ hL
  have blocks (j : ℕ) (hj : j ≤ L) :
      (stage (j*L)).toFinset.card ≤ 1+j*(16*L^2) := by
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      have hi := ih (by omega)
      have step := block_growth capacity (j*L) L
      have small : j*L+L ≤ L^2 := by
        rw [← Nat.succ_mul, sq]
        exact Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul,Nat.succ_mul]
      omega
  have hcube : 1 ≤ L^3 := by exact Nat.one_le_pow _ _ hL
  rw [sq]
  refine (blocks L le_rfl).trans ?_
  rw [show L*(16*L^2) = 16*L^3 by ring]
  omega

/-- If the measured run count at L² exceeds 17 m L³, then m has appeared
by stage L². Only the finite report estimate H1 is used in this test. -/
theorem cover_by_square (cap : H1) {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (runs : (17*m) * L^3 < ∑ t ∈ range (L^2), ((stage t).toFinset.filter fun x =>
      ∃ b ≤ t, (stage b).count x = 1 ∧ (stage t).count x = t-b+1).card) :
    m ∈ stage (L^2) := by
  by_contra miss
  apply runs.not_ge
  refine (run_mass hm miss).trans ((Nat.mul_le_mul_right m (square_growth cap hL)).trans ?_)
  exact le_of_eq (by ring)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055180.main := by
  intro cap large m hm
  obtain ⟨L,hL,hr⟩ := large (17*m)
  exact ⟨L^2, cover_by_square cap hm hL hr⟩

end OMA.R_oeis_a055180_R2
