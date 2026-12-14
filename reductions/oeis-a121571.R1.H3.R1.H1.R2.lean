import OMAReductions.R_oeis_a121571_R1_H3_R1

/-!
# A121571, common counts for translated residue classes

The repeating counts in the tables of PR 231961 (Oceanswave) suggest
a shared calculation. Of the 187 classes here, 141 use just 43 rows.
Remove 2, 3 and 5, then each remaining prime contributes one to the
residue and the weight p^4 / 240 to the quotient. Below the coverage
threshold of a row, any competing cardinality costs too much. This
gives the exact shared count, including the carry from the small primes.

Each triple in the tables is (cardinality, minimum weight, cutoff).
The minima and separation from competing cardinalities are checked here.
H2 and H3 count gaps between the minimum and the cutoff. The offsets
turn these into residue counts, with 3345886068 further gaps below the
minima. For each row the cutoff starts an interval in H1. The proof
extends coverage from these intervals to the original bound by inserting
one new prime. This also handles the tail of each mixed class in H4.
-/

-- Credit: @Eloitor
namespace OMA.R_oeis_a121571_R1_H3_R1_H1_R2
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a121571.R1.H1.R1.lean#L10-L15 (via LTS Wiki)
private theorem mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    p % q ≠ 0 := by
  intro he
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with rfl | rfl
  · exact Nat.not_prime_one hq
  · exact (lt_irrefl _ hlt)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a121571.R1.H1.R1.lean#L17-L28 (via LTS Wiki)
private theorem fourth_mod {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    p ^ 4 % 240 = 1 := by
  have h2 := mod_ne_zero hp (by decide : Nat.Prime 2) (by omega)
  have h3 := mod_ne_zero hp (by decide : Nat.Prime 3) (by omega)
  have h5 := mod_ne_zero hp (by decide : Nat.Prime 5) h
  have tab : ∀ a : Fin 240, a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val % 5 ≠ 0 →
      a.val ^ 4 % 240 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  exact tab ⟨p % 240, Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 240)] using h2)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 240)] using h3)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 240)] using h5)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a121571.R1.H1.R1.lean#L30-L34 (via LTS Wiki)
private theorem erase_sum (S : Finset ℕ) (a : ℕ) :
    (∑ p ∈ S, p ^ 4) = (∑ p ∈ S.erase a, p ^ 4) + (if a ∈ S then a ^ 4 else 0) := by
  by_cases h : a ∈ S
  · simpa [h] using (sum_erase_add S (fun p : ℕ ↦ p ^ 4) h).symm
  · simp [h]

private theorem split_fourths (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) :
    (∑ p ∈ s, p ^ 4) = 240 * (∑ p ∈ s, p ^ 4 / 240) + s.card := by
  have h : (∑ p ∈ s, p ^ 4) = ∑ p ∈ s, (240 * (p ^ 4 / 240) + 1) := by
    refine sum_congr rfl fun p h => ?_
    have he := Nat.div_add_mod (p ^ 4) 240
    rw [fourth_mod (hp p h).1 (hp p h).2] at he
    exact he.symm
  simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, Nat.cast_id, mul_one] using h

private theorem decompose {m : ℕ} (h : OMA.S_oeis_a121571.Rep m) :
    ∃ (s : Finset ℕ) (a : ℕ), (∀ p ∈ s, p.Prime ∧ 5 < p) ∧
      (a = 0 ∨ a = 16 ∨ a = 81 ∨ a = 97 ∨ a = 625 ∨ a = 641 ∨ a = 706 ∨ a = 722) ∧
      m = 240 * (∑ p ∈ s, p ^ 4 / 240) + s.card + a := by
  obtain ⟨S, hprime, rfl⟩ := h
  let s := ((S.erase 2).erase 3).erase 5
  have hp : ∀ p ∈ s, p.Prime ∧ 5 < p := by
    intro p h
    simp only [s, mem_erase] at h
    have pr := hprime p h.2.2.2
    refine ⟨pr, ?_⟩
    by_contra! hle
    obtain ⟨h5, h3, h2, _⟩ := h
    interval_cases p <;> contradiction
  refine ⟨s, (if 5 ∈ S then 625 else 0) + (if 3 ∈ S then 81 else 0) +
    (if 2 ∈ S then 16 else 0), hp, ?_, ?_⟩
  · split_ifs <;> decide
  · rw [← split_fourths s hp, erase_sum S 2, erase_sum (S.erase 2) 3,
        erase_sum ((S.erase 2).erase 3) 5]
    simp [s, mem_erase, add_assoc]

private theorem join_small {k q a : ℕ}
    (ha : a = 0 ∨ a = 16 ∨ a = 81 ∨ a = 97 ∨ a = 625 ∨ a = 641 ∨ a = 706 ∨ a = 722)
    (h : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧
      (∑ p ∈ s, p ^ 4 / 240) = q) : OMA.S_oeis_a121571.Rep (240 * q + k + a) := by
  obtain ⟨s, hp, rfl, rfl⟩ := h
  have small : ∃ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ p ≤ 5) ∧ (∑ p ∈ t, p ^ 4) = a := by
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨∅, by decide⟩
    · exact ⟨{2}, by decide⟩
    · exact ⟨{3}, by decide⟩
    · exact ⟨{2,3}, by decide⟩
    · exact ⟨{5}, by decide⟩
    · exact ⟨{2,5}, by decide⟩
    · exact ⟨{3,5}, by decide⟩
    · exact ⟨{2,3,5}, by decide⟩
  obtain ⟨t, ht, rfl⟩ := small
  have dis : Disjoint s t :=
    disjoint_left.mpr fun p hs hpt => (not_lt_of_ge (ht p hpt).2) (hp p hs).2
  refine ⟨s ∪ t, fun p h => (mem_union.mp h).elim (fun h => (hp p h).1)
    (fun h => (ht p h).1), ?_⟩
  rw [sum_union dis, split_fourths s hp]

-- Match the elements missing from the initial segment to at least as
-- many replacements on the other side of the threshold n.
private theorem prefix_le (s : Finset ℕ) (n : ℕ) (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : ((range n).filter (fun p => p.Prime ∧ 5 < p)).card ≤ s.card) :
    (∑ p ∈ (range n).filter (fun p => p.Prime ∧ 5 < p), p^4 / 240) ≤
      ∑ p ∈ s, p^4 / 240 := by
  let t := (range n).filter (fun p => p.Prime ∧ 5 < p)
  let c := t ∩ s
  have ct : c ⊆ t := inter_subset_left
  have cs : c ⊆ s := inter_subset_right
  have hcard : (t \ c).card ≤ (s \ c).card := by
    rw [card_sdiff_of_subset ct, card_sdiff_of_subset cs]
    exact Nat.sub_le_sub_right hc _
  let w := fun p : ℕ => p^4 / 240
  have wm : Monotone w := fun _ _ h => Nat.div_le_div_right (Nat.pow_le_pow_left h 4)
  change t.sum w ≤ s.sum w
  rw [← sum_sdiff ct, ← sum_sdiff cs]
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ (t \ c).card • w n := sum_le_card_nsmul _ _ _ fun p h =>
      wm (mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1).le
    _ ≤ (s \ c).card • w n := by simpa only [smul_eq_mul] using Nat.mul_le_mul_right (w n) hcard
    _ ≤ _ := by
      apply card_nsmul_le_sum
      intro p h
      obtain ⟨hs, hn⟩ := mem_sdiff.mp h
      refine wm (le_of_not_gt fun hlt => hn ?_)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hp p hs⟩, hs⟩

-- Below the cutoff, a different choice of small primes forces at least
-- d large primes. Even their cheapest possible selection costs too much.
private theorem unique_row {k b d hi n q : ℕ} (hk : k < d) (hd : d ≤ 240)
    (sep : ∀ a ∈ ([0,16,81,97,625,641,706,722] : List ℕ), a ≠ b →
      d ≤ (k + b + 960 - a) % 240)
    (heavy : ((range n).filter (fun p => p.Prime ∧ 5 < p)).card ≤ d ∧
      hi + 3 ≤ ∑ p ∈ (range n).filter (fun p => p.Prime ∧ 5 < p), p^4 / 240)
    (hq : q < hi + (k+b)/240)
    (hc : (k+b)/240 ≤ 3)
    (h : OMA.S_oeis_a121571.Rep (240*q + (k+b)%240)) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧
      (∑ p ∈ s, p ^ 4 / 240) + (k+b)/240 = q := by
  obtain ⟨s,a,hp,ha,he⟩ := decompose h
  have hs : s.card < d := by
    by_contra! hle
    have := heavy.2.trans (prefix_le s n hp (heavy.1.trans hle))
    omega
  have ha' : a ∈ ([0,16,81,97,625,641,706,722] : List ℕ) := by simpa using ha
  have ha_le : a ≤ 960 := by omega
  have hab : a = b := by
    by_contra hn
    have hsep := sep a ha' hn
    omega
  subst a
  exact ⟨s, hp, by omega, by omega⟩

private theorem row_card {k b d lo hi n m : ℕ}
    (hk : k < d) (hd : d ≤ 240)
    (hb : b ∈ ([0,16,81,97,625,641,706,722] : List ℕ))
    (hr : 0 < (k+b)%240) (hc : (k+b)/240 ≤ 3)
    (sep : ∀ a ∈ ([0,16,81,97,625,641,706,722] : List ℕ), a ≠ b →
      d ≤ (k + b + 960 - a) % 240)
    (light : ((range m).filter (fun p => p.Prime ∧ 5 < p)).card ≤ k ∧
      lo ≤ ∑ p ∈ (range m).filter (fun p => p.Prime ∧ 5 < p), p^4 / 240)
    (heavy : ((range n).filter (fun p => p.Prime ∧ 5 < p)).card ≤ d ∧
      hi + 3 ≤ ∑ p ∈ (range n).filter (fun p => p.Prime ∧ 5 < p), p^4 / 240)
    (hlo : lo ≤ hi) (hhi : hi ≤ 400000000)
    (cover : ∀ q : ℕ, hi ≤ q → q ≤ 1417710523 →
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧
        (∑ p ∈ s, p^4 / 240) = q) :
    ((range (340250525752 / 240 + 1)).filter (fun q =>
      240*q+(k+b)%240 ≤ 340250525752 ∧ 0 < 240*q+(k+b)%240 ∧
        ¬ OMA.S_oeis_a121571.Rep (240*q+(k+b)%240))).card =
    (lo + (k+b)/240) + ((Ico lo hi).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧
        (∑ p ∈ s, p^4 / 240) = q)).card := by
  let c := (k+b)/240
  let r := (k+b)%240
  let gaps := (Ico lo hi).filter (fun q => ¬ ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧ (∑ p ∈ s, p^4 / 240) = q)
  have extend (q : ℕ) (h : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧
      s.card = k ∧ (∑ p ∈ s, p^4 / 240) = q) :
      OMA.S_oeis_a121571.Rep (240*(q+c)+r) := by
    rw [show 240*(q+c)+r = 240*q+k+b by unfold c r; omega]
    exact join_small (by simpa using hb) h
  have early := fun q hq h => unique_row (q:=q) hk hd sep heavy hq hc h
  have eq : ((range (340250525752 / 240 + 1)).filter (fun q =>
      240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))) =
      range (lo+c) ∪ gaps.image (fun i => i+c) := by
    ext q
    simp only [mem_union, mem_image, mem_filter, mem_range, gaps, mem_Ico]
    have cr : c ≤ 3 := hc
    have rp : 0 < r := hr
    have rb : r < 240 := Nat.mod_lt _ (by decide)
    constructor
    · rintro ⟨hq, _, _, hmiss⟩
      have small : q < hi+c := by
        by_contra! hl
        have h := extend (q-c) (cover (q-c) (by omega) (by omega))
        rw [Nat.sub_add_cancel (by omega : c ≤ q)] at h
        exact hmiss h
      by_cases hl : q < lo+c
      · exact Or.inl hl
      refine Or.inr ⟨q-c, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro h
      have e := extend (q-c) h
      rw [Nat.sub_add_cancel (by omega : c ≤ q)] at e
      exact hmiss e
    · rintro (hl | ⟨i, ⟨⟨il,iu⟩, hmiss⟩, rfl⟩)
      · refine ⟨by omega, by omega, by omega, fun h => ?_⟩
        obtain ⟨s,hp,hs,he⟩ := early q (show q < hi+c by omega) h
        have := light.2.trans (prefix_le s m hp (light.1.trans hs.ge))
        change (∑ p ∈ s, p^4 / 240) + c = q at he
        omega
      · refine ⟨by omega, by omega, by omega, fun h => ?_⟩
        obtain ⟨s,hp,hs,he⟩ := early (i+c) (show i+c < hi+c by omega) h
        exact hmiss ⟨s,hp,hs,Nat.add_right_cancel he⟩
  have dis : Disjoint (range (lo+c)) (gaps.image (fun i => i+c)) := by
    apply disjoint_left.mpr
    intro q hq h
    obtain ⟨i, hi', rfl⟩ := mem_image.mp h
    exact (not_lt_of_ge (Nat.add_le_add_right (mem_Ico.mp (mem_filter.mp hi').1).1 c))
      (mem_range.mp hq)
  rw [eq, card_union_of_disjoint dis, card_range, card_image_of_injective _ (fun _ _ h =>
    Nat.add_right_cancel h)]

-- The mixed classes have several possible small cardinalities. A single
-- one in the interval 10..25 suffices beyond the short initial segment.
private theorem mixed_card {r k a hi : ℕ} (hr : r = (k+a)%240)
    (ha : a ∈ ([0,16,81,97,625,641,706,722] : List ℕ)) (hc : hi + (k+a)/240 ≤ 11000000)
    (cover : ∀ q : ℕ, hi ≤ q → q ≤ 1417710523 →
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = k ∧
        (∑ p ∈ s, p^4 / 240) = q) :
    ((range (340250525752 / 240 + 1)).filter (fun q =>
      240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card =
    ((range 11000000).filter (fun q => ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card := by
  refine congrArg Finset.card ?_
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hq, _, _, h⟩
    refine ⟨?_, h⟩
    by_contra! hbig
    have e := join_small (a:=a) (by simpa using ha)
      (cover (q - (k+a)/240) (by omega) (by omega))
    rw [show 240*(q-(k+a)/240)+k+a = 240*q+r by omega] at e
    exact h e
  · rintro ⟨hq, h⟩
    refine ⟨by omega, by omega, ?_, h⟩
    by_contra! hn
    rw [show 240*q+r = 0 by omega] at h
    exact h ⟨∅, by simp⟩

private theorem sum_blocks {α : Type} (L : List α) (rows : α → List ℕ) (f : ℕ → ℕ)
    (base count : α → ℕ)
    (h : ∀ x ∈ L, ((rows x).map f).sum = base x + count x) :
    ((L.flatMap rows).map f).sum = (L.map base).sum + (L.map count).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, h x (by simp),
        ih (fun y hy => h y (by simp [hy])), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons]
    omega

private theorem sum_const_offset (bs : List ℕ) (f g : ℕ → ℕ) (u : ℕ)
    (h : ∀ b ∈ bs, f b = g b + u) :
    (bs.map f).sum = (bs.map g).sum + bs.length * u := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        h b (by simp), ih (fun c hc => h c (by simp [hc])), List.length_cons, Nat.succ_mul]
    omega

-- A prime p shifts an interval from the preceding row. The lower bound
-- for k-1 primes ensures that p was absent, even though no upper bound
-- on the primes in the preceding row was imposed.
private theorem grow_interval (p : ℕ → ℕ) (k u v t i n : ℕ)
    (start : i ≤ 132) (terminal : 1417710523 < u + (p 132)^4 / 240)
    (few : ((range n).filter (fun a => a.Prime ∧ 5 < a)).card ≤ k-1)
    (step : ∀ j ∈ Ico i 132,
      (p j).Prime ∧ 5 < p j ∧
      u + (p (j+1))^4 / 240 ≤ (p j)^4 / 240 + t ∧
      u + (p (j+1))^4 / 240 ≤ 2*((p j)^4 / 240) +
        ∑ a ∈ (range n).filter (fun a => a.Prime ∧ 5 < a), a^4 / 240)
    (prev : ∀ q : ℕ, u ≤ q → q < t →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k ∧
        (∑ a ∈ s, a^4 / 240) = q)
    (seed : ∀ q : ℕ, v ≤ q → q < u + (p i)^4 / 240 →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k+1 ∧
        (∑ a ∈ s, a^4 / 240) = q) :
    ∀ q : ℕ, v ≤ q → q ≤ 1417710523 →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k+1 ∧
        (∑ a ∈ s, a^4 / 240) = q := by
  intro q hq htop
  have grow (j : ℕ) (hj : i ≤ j) : j ≤ 132 → q < u + (p j)^4 / 240 →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k+1 ∧
        (∑ a ∈ s, a^4 / 240) = q := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ h => seed q hq h
    | succ j hj ih =>
      intro hbound hq'
      by_cases low : q < u + (p j)^4 / 240
      · exact ih (by omega) low
      obtain ⟨hp, hl, hgap, hcost⟩ := step j (mem_Ico.mpr ⟨hj, hbound⟩)
      obtain ⟨s, hs, hc, he⟩ := prev (q - (p j)^4 / 240) (by omega) (by omega)
      have fresh : p j ∉ s := by
        intro hmem
        have hcard : (s.erase (p j)).card = k-1 := by rw [card_erase_of_mem hmem, hc]
        have hmin := prefix_le (s.erase (p j)) n
          (fun a ha => hs a (mem_of_mem_erase ha)) (few.trans hcard.ge)
        have eq := sum_erase_add s (fun a : ℕ => a^4 / 240) hmem
        omega
      refine ⟨insert (p j) s, ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact ⟨hp,hl⟩
        · exact hs a ha
      · rw [card_insert_of_notMem fresh, hc]
      · rw [sum_insert fresh, he]
        omega
  exact grow 132 start le_rfl (htop.trans_lt terminal)

private theorem collect_counts (f : ℕ → ℕ) (as bs : List ℕ)
    (hu : (as ++ bs).Nodup)
    (hp : (as ++ bs).toFinset = (range 240).filter (fun r =>
      r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨ (235 ≤ r ∧ r ≤ 239)))
    (ha : (as.map f).sum = 3345886068 + 2071079303)
    (hb : (bs.map f).sum = 67509333) :
    (∑ r ∈ range 240, if r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨
      (235 ≤ r ∧ r ≤ 239) then f r else 0) = 5484474704 := by
  rw [← sum_filter, ← hp, List.sum_toFinset f hu,
      List.map_append, List.sum_append, ha, hb]

-- Consecutive rows k = 8,...,51. Each pair is a half-open interval of
-- weights to cover. No assumptions on the larger weights are needed.
def H1 : Prop :=
  let windows : List (ℕ × ℕ) :=
    [(16000000,77000000), (4200000,34176960), (2100000,9745264), (1800000,4631555),
     (1700000,3853685), (1700000,3753685), (1800000,3753685), (2100000,3853685),
     (2300000,4631555), (2700000,4831555), (3300000,5641299), (3900000,7032271),
     (4600000,8177607), (5300000,10145264), (6500000,10845264), (7600000,14758831),
     (8900000,15858831), (10200000,19204056), (12000000,20504056), (13900000,22304056),
     (16100000,24963491), (18900000,32638025), (21800000,35438025), (25000000,39976960),
     (28700000,44934794), (32800000,50517143), (37700000,57330581), (43300000,68408545),
     (49500000,80311975), (55400000,86511975), (63000000,92411975), (71300000,113015053),
     (80600000,121315053), (89800000,130615053), (101100000,150209697), (113700000,161509697),
     (126100000,182909634), (139500000,201688028), (155900000,220153661), (172400000,241869737),
     (191300000,262056928), (212200000,294802487), (232900000,328795554), (256900000,361323603)]
  ∀ k ∈ Finset.Icc 8 51, ∀ q : ℕ,
    (windows[k-8]?.getD (0,0)).1 ≤ q → q < (windows[k-8]?.getD (0,0)).2 →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k ∧
        (∑ a ∈ s, a^4 / 240) = q

-- Count only the holes above the minimum, once per cardinality.
def H2 : Prop :=
  let rows : List (ℕ × ℕ × ℕ) :=
    [(9,16851,4200000), (10,28625,2100000), (11,42870,1800000), (12,63202,1700000),
     (13,96079,1700000), (14,146568,1800000), (15,204259,2100000), (16,288222,2300000),
     (17,394104,2700000), (18,512430,3300000), (19,674722,3900000), (20,872465,4600000),
     (21,1133891,5300000), (22,1502763,6500000), (23,1936348,7600000), (24,2405310,8900000),
     (25,2951475,10200000), (26,3539634,12000000), (27,4218998,13900000), (28,5302934,16100000),
     (29,6530017,18900000), (30,7997831,21800000), (31,9553252,25000000), (32,11606937,28700000),
     (33,13773127,32800000), (34,16304682,37700000), (35,19245981,43300000), (36,22486799,49500000),
     (37,26219070,55400000), (38,30496677,63000000), (39,34968690,71300000), (40,40513954,80600000),
     (41,46295154,89800000), (42,52570731,101100000), (43,59105061,113700000)]
  (rows.map (fun x =>
    (if x.1 = 9 then 3 else if x.1 ≤ 13 then 6 else if x.1 ≤ 15 then 5
      else if x.1 ≤ 47 then 3 else 2) *
    ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p^4 / 240) = q)).card)).sum = 1021633034

-- Count only the holes above the minimum, once per cardinality.
def H3 : Prop :=
  let rows : List (ℕ × ℕ × ℕ) :=
    [(44,67363892,126100000), (45,77667948,139500000), (46,88731439,155900000), (47,100190016,172400000),
     (48,112470414,191300000), (49,126065450,212200000), (50,140121294,232900000), (51,156659319,256900000)]
  (rows.map (fun x =>
    (if x.1 = 9 then 3 else if x.1 ≤ 13 then 6 else if x.1 ≤ 15 then 5
      else if x.1 ≤ 47 then 3 else 2) *
    ((Finset.Ico x.2.1 x.2.2).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p^4 / 240) = q)).card)).sum = 1049446269

-- The 46 remaining residues only require a short initial count.
def H4 : Prop :=
  let rs : List ℕ :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
     15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 97, 98, 99, 100,
     101, 102, 103, 104, 105, 106, 161, 162, 163, 164, 165, 166, 167, 168, 169,
     170]
  (rs.map (fun r => ((Finset.range 11000000).filter (fun q =>
    ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card)).sum = 67509333

open Finset

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1800 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H1 := by
  intro seeds gaps₁ gaps₂ mixed
  let A : List (ℕ × ℕ × ℕ) :=
    [(9,16851,4200000), (10,28625,2100000), (11,42870,1800000), (12,63202,1700000),
     (13,96079,1700000), (14,146568,1800000), (15,204259,2100000), (16,288222,2300000),
     (17,394104,2700000), (18,512430,3300000), (19,674722,3900000), (20,872465,4600000),
     (21,1133891,5300000), (22,1502763,6500000), (23,1936348,7600000), (24,2405310,8900000),
     (25,2951475,10200000), (26,3539634,12000000), (27,4218998,13900000), (28,5302934,16100000),
     (29,6530017,18900000), (30,7997831,21800000), (31,9553252,25000000), (32,11606937,28700000),
     (33,13773127,32800000), (34,16304682,37700000), (35,19245981,43300000), (36,22486799,49500000),
     (37,26219070,55400000), (38,30496677,63000000), (39,34968690,71300000), (40,40513954,80600000),
     (41,46295154,89800000), (42,52570731,101100000), (43,59105061,113700000)]
  let B : List (ℕ × ℕ × ℕ) :=
    [(44,67363892,126100000), (45,77667948,139500000), (46,88731439,155900000), (47,100190016,172400000),
     (48,112470414,191300000), (49,126065450,212200000), (50,140121294,232900000), (51,156659319,256900000)]
  let L := A ++ B
  let M : List ℕ :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
     15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 97, 98, 99, 100,
     101, 102, 103, 104, 105, 106, 161, 162, 163, 164, 165, 166, 167, 168, 169,
     170]
  -- Index 132 supplies only the endpoint of the last interval.
  -- The primes used for insertion are at indices 0 through 131.
  let primeAt := fun j : ℕ =>
    ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
     59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
     113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
     191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
     263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
     347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
     421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
     499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
     593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
     661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
     757, 761, 769] : List ℕ)[j]?.getD 0
  let windows : List (ℕ × ℕ) :=
    [(16000000,77000000), (4200000,34176960), (2100000,9745264), (1800000,4631555),
     (1700000,3853685), (1700000,3753685), (1800000,3753685), (2100000,3853685),
     (2300000,4631555), (2700000,4831555), (3300000,5641299), (3900000,7032271),
     (4600000,8177607), (5300000,10145264), (6500000,10845264), (7600000,14758831),
     (8900000,15858831), (10200000,19204056), (12000000,20504056), (13900000,22304056),
     (16100000,24963491), (18900000,32638025), (21800000,35438025), (25000000,39976960),
     (28700000,44934794), (32800000,50517143), (37700000,57330581), (43300000,68408545),
     (49500000,80311975), (55400000,86511975), (63000000,92411975), (71300000,113015053),
     (80600000,121315053), (89800000,130615053), (101100000,150209697), (113700000,161509697),
     (126100000,182909634), (139500000,201688028), (155900000,220153661), (172400000,241869737),
     (191300000,262056928), (212200000,294802487), (232900000,328795554), (256900000,361323603)]
  let lower := fun k : ℕ => (windows[k-8]?.getD (0,0)).1
  let upper := fun k : ℕ => (windows[k-8]?.getD (0,0)).2
  -- For row k+1, the initial interval in H1 ends at the lower
  -- endpoint of row k plus the weight at index beginAt k.
  let beginAt := fun k : ℕ =>
    ([51, 39, 33, 31, 31, 31, 31, 33, 33, 34, 36, 37, 39,
     39, 43, 43, 44, 44, 44, 45, 50, 50, 51, 52, 53, 55,
     58, 59, 59, 59, 63, 63, 63, 65, 65, 68, 69, 70, 71,
     72, 74, 76, 77] : List ℕ)[k-8]?.getD 0
  let offsets := fun k : ℕ =>
    if k = 9 then [81,625,706] else if k ≤ 13 then [16,97,641,81,625,706]
    else if k ≤ 15 then [16,97,641,81,625] else if k ≤ 47 then [16,97,641] else [16,641]
  -- A different small-prime offset needs at least d k large primes.
  let d := fun k : ℕ => if k = 9 then 42 else k + 14
  let primes := fun j : ℕ => (range (primeAt j)).filter (fun p => p.Prime ∧ 5 < p)
  let weight := fun j : ℕ => ∑ p ∈ primes j, p^4 / 240
  let mult := fun k : ℕ =>
    if k = 9 then 3 else if k ≤ 13 then 6 else if k ≤ 15 then 5 else if k ≤ 47 then 3 else 2
  let rs := fun x : ℕ × ℕ × ℕ => (offsets x.1).map (fun b => (x.1+b)%240)
  let floorSum := fun x : ℕ × ℕ × ℕ =>
    ((offsets x.1).map (fun b => x.2.1 + (x.1+b)/240)).sum
  let gap := fun x : ℕ × ℕ × ℕ =>
    ((Ico x.2.1 x.2.2).filter (fun q =>
      ¬ ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p^4 / 240) = q)).card
  let count := fun x : ℕ × ℕ × ℕ => mult x.1 * gap x
  let f := fun r : ℕ => ((range (340250525752 / 240 + 1)).filter (fun q =>
    240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  let top := fun k : ℕ => if k = 8 then 77000000 else 1417710524
  let w := fun j : ℕ => (primeAt j)^4 / 240
  change ∀ k ∈ Icc 8 51, ∀ q : ℕ, lower k ≤ q → q < upper k →
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k ∧
      (∑ a ∈ s, a^4 / 240) = q at seeds
  -- Verify the lower bound once per row, then check the inequality
  -- excluding a repeated prime by arithmetic on the resulting table.
  let prevMin := fun k : ℕ =>
    ([5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259,
      288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310,
      2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127,
      16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731,
      59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450] : List ℕ)[k-8]?.getD 0
  have primeGaps : ∀ j ∈ range 132, (primeAt j).Prime ∧ 5 < primeAt j ∧
      w (j+1) ≤ w j + 61000000 := by decide +kernel
  have cost : ∀ k ∈ Icc 8 50,
      beginAt k ≤ 132 ∧ 1417710523 < lower k + w 132 ∧
      (primes (k-1)).card ≤ k-1 ∧ upper (k+1) = lower k + w (beginAt k) ∧
      lower k + 61000000 ≤ top k ∧ prevMin k ≤ weight (k-1) := by
    decide +kernel
  have freshCost : ∀ k ∈ Icc 8 50, ∀ j ∈ Ico (beginAt k) 132,
      lower k + w (j+1) ≤ 2*w j + prevMin k := by decide +kernel
  have grows (k : ℕ) (hk : 8 ≤ k) : k ≤ 51 → ∀ q : ℕ, lower k ≤ q → q < top k →
      ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a) ∧ s.card = k ∧
        (∑ a ∈ s, a^4 / 240) = q := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => seeds 8 (by decide)
    | succ k hk ih =>
      intro hbound q hlow htop
      obtain ⟨hi, hterminal, hfew, he, htopgap, hmin⟩ :=
        cost k (mem_Icc.mpr ⟨hk, by omega⟩)
      have next := seeds (k+1) (mem_Icc.mpr ⟨by omega, hbound⟩)
      rw [he] at next
      have hqt : q ≤ 1417710523 := by
        unfold top at htop
        split at htop <;> omega
      exact grow_interval primeAt k (lower k) (lower (k+1)) (top k) (beginAt k)
        (primeAt (k-1)) hi hterminal hfew (by
          intro j hj
          obtain ⟨hp, hl, hgap⟩ := primeGaps j (mem_range.mpr (mem_Ico.mp hj).2)
          have hclear := freshCost k (mem_Icc.mpr ⟨hk, by omega⟩) j hj
          refine ⟨hp, hl, ?_, ?_⟩
          · change lower k + w (j+1) ≤ w j + top k
            omega
          · exact hclear.trans (Nat.add_le_add_left hmin _))
        (ih (by omega)) next q hlow hqt
  have indices : ∀ x ∈ L, 9 ≤ x.1 ∧ x.1 ≤ 51 ∧ x.2.2 = lower x.1 := by decide +kernel
  have cov : ∀ x ∈ L, ∀ q : ℕ, x.2.2 ≤ q → q ≤ 1417710523 →
      ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 < p) ∧ s.card = x.1 ∧
        (∑ p ∈ s, p^4 / 240) = q := by
    intro x hx q hq htop
    obtain ⟨hl,hu,he⟩ := indices x hx
    rw [he] at hq
    apply grows x.1 (by omega) hu q hq
    unfold top
    rw [if_neg (by omega : x.1 ≠ 8)]
    omega
  change (A.map count).sum = 1021633034 at gaps₁
  change (B.map count).sum = 1049446269 at gaps₂

  -- These checks concern only small sets of primes and the eight
  -- possible offsets. They are independent of subset-sum coverage.
  have bounds : ∀ x ∈ L,
      ((primes x.1).card ≤ x.1 ∧ x.2.1 ≤ weight x.1) ∧
      ((primes (d x.1)).card ≤ d x.1 ∧ x.2.2 + 3 ≤ weight (d x.1)) := by
    decide +kernel
  have separate : ∀ x ∈ L, x.1 < d x.1 ∧ d x.1 ≤ 240 ∧
      x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ 400000000 ∧ (offsets x.1).length = mult x.1 ∧
      ∀ b ∈ offsets x.1, b ∈ ([0,16,81,97,625,641,706,722] : List ℕ) ∧
        0 < (x.1+b)%240 ∧ (x.1+b)/240 ≤ 3 ∧
        ∀ a ∈ ([0,16,81,97,625,641,706,722] : List ℕ), a ≠ b →
          d x.1 ≤ (x.1 + b + 960 - a) % 240 := by
    decide +kernel
  have fixed : ((L.flatMap rs).map f).sum = (L.map floorSum).sum + (L.map count).sum := by
    apply sum_blocks
    intro x hx
    obtain ⟨hl, hh⟩ := bounds x hx
    obtain ⟨hk, hd, hlo, hhi, hm, hs⟩ := separate x hx
    change (((offsets x.1).map (fun b => (x.1+b)%240)).map f).sum =
      floorSum x + mult x.1 * gap x
    rw [List.map_map, ← hm]
    apply sum_const_offset (offsets x.1) _ (fun b => x.2.1 + (x.1+b)/240) (gap x)
    intro b hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs b hb
    rw [Function.comp_apply]
    have result := row_card (k:=x.1) (b:=b) (d:=d x.1) (lo:=x.2.1) (hi:=x.2.2)
      (m := primeAt x.1) (n := primeAt (d x.1))
      hk hd h₁ h₂ h₃ h₄ hl hh hlo hhi (cov x hx)
    exact result
  have total : (L.map floorSum).sum = 3345886068 := by decide +kernel
  have rem : (L.map count).sum = 2071079303 := by
    change ((A ++ B).map count).sum = _
    rw [List.map_append, List.sum_append, gaps₁, gaps₂]

  -- For a mixed class, select one covering row from the same table.
  have witness : ∀ r ∈ M, ∃ x ∈ L, ∃ a ∈ ([0,16,81,97,625,641,706,722] : List ℕ),
      r = (x.1+a)%240 ∧ x.2.2 + (x.1+a)/240 ≤ 11000000 := by decide +kernel
  have short : (M.map f).sum = 67509333 := by
    let g := fun r : ℕ => ((range 11000000).filter (fun q =>
      ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
    have e : M.map f = M.map g := by
      apply List.map_congr_left
      intro r hr
      obtain ⟨x,hx,a,ha,he,hu⟩ := witness r hr
      exact mixed_card (r:=r) (k:=x.1) (a:=a) (hi:=x.2.2) he ha hu (cov x hx)
    rw [e]
    exact mixed

  have unique : (L.flatMap rs ++ M).Nodup := by decide +kernel
  have partition : (L.flatMap rs ++ M).toFinset = (range 240).filter (fun r =>
      r ≤ 67 ∨ (90 ≤ r ∧ r ≤ 144) ∨ (154 ≤ r ∧ r ≤ 212) ∨ (235 ≤ r ∧ r ≤ 239)) := by
    decide +kernel
  exact collect_counts f (L.flatMap rs) M unique partition
    (fixed.trans (congrArg₂ Nat.add total rem)) short

end OMA.R_oeis_a121571_R1_H3_R1_H1_R2
