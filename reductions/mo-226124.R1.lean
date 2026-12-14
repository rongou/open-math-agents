import OMAStatements.S_mo_226124

/-!
# Ordinal Chomp on the 3 × 3 × ω board
Source: https://mathoverflow.net/questions/226124
Credit: @Qwer2077

Test a bite on the far corner column. A reply at or below the cutoff subsumes
the first bite, so if that reply wins, it would win directly from the full
board. Above the cutoff, there are five possible columns up to reflection.
The first can be tested entirely on finite slices. The other four are split
according to the number and arrangement of surviving infinite columns.

The proposed strategy takes the least corner height that survives the finite
test. Its existence and the two remaining tests are open hypotheses. The
lemmas before them hold unconditionally.
-/

open OMA.S_mo_226124
namespace OMA.R_mo_226124_R1

/-- Dickson's lemma rules out an infinite play, even on a non-rectangular position. -/
theorem chomp_wf :
    WellFounded (fun T S : Set Cell => ∃ c ∈ S, T = chomp S c) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  choose c hc he using hs
  have dec : Antitone s := by
    apply antitone_nat_of_succ_le
    intro n
    rw [he n]
    exact Set.sdiff_subset
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le c
  have hm : c j ∈ s (i + 1) := dec hij (hc j)
  rw [he i] at hm
  exact hm.2 hle

/-- A position is winning exactly when there is a legal move to a losing one. -/
theorem wins_iff (S : Set Cell) :
    Wins S ↔ ∃ c ∈ S, c ≠ (0, 0, 0) ∧ ¬ Wins (chomp S c) := by
  induction S using chomp_wf.induction with
  | h S ih =>
    constructor
    · rintro ⟨c, hc, hn, reply⟩
      refine ⟨c, hc, hn, fun hw => ?_⟩
      obtain ⟨d, hd, hd', hbad⟩ := (ih _ ⟨c, hc, rfl⟩).mp hw
      exact hbad (reply d hd hd')
    · rintro ⟨c, hc, hn, hlose⟩
      apply Wins.move c hc hn
      intro d hd hd'
      by_contra hbad
      exact hlose ((ih _ ⟨c, hc, rfl⟩).mpr ⟨d, hd, hd', hbad⟩)

/-- A later bite below an earlier one completely subsumes it. -/
theorem absorb_bite (S : Set Cell) {c d : Cell} (h : d ≤ c) :
    chomp (chomp S c) d = chomp S d := by
  ext u
  change (u ∈ S ∧ ¬ c ≤ u) ∧ ¬ d ≤ u ↔ u ∈ S ∧ ¬ d ≤ u
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun e => a.2 (h.trans e)⟩, a.2⟩⟩

/-- Distinct winning bites are incomparable. -/
theorem bite_unique (S : Set Cell) {c d : Cell} (hc : c ∈ S) (hn : c ≠ (0, 0, 0))
    (wc : ¬ Wins (chomp S c)) (wd : ¬ Wins (chomp S d)) (h : c ≤ d) : c = d := by
  by_contra hne
  apply wd
  refine (wins_iff _).mpr ⟨c, ⟨hc, fun e => hne (le_antisymm h e)⟩, hn, ?_⟩
  rwa [absorb_bite S h]

/-- In particular there is at most one exceptional height in each column. -/
theorem height_unique (S : Set Cell) (i j : Fin 3) {m n : ℕ}
    (hm : (i, j, m) ∈ S) (hn : (i, j, n) ∈ S)
    (em : (i, j, m) ≠ (0, 0, 0)) (en : (i, j, n) ≠ (0, 0, 0))
    (wm : ¬ Wins (chomp S (i, j, m))) (wn : ¬ Wins (chomp S (i, j, n))) : m = n := by
  rcases le_total m n with h | h
  · exact congrArg (fun c : Cell => c.2.2) (bite_unique S hm em wm wn ⟨le_rfl, le_rfl, h⟩)
  · exact congrArg (fun c : Cell => c.2.2) (bite_unique S hn en wn wm ⟨le_rfl, le_rfl, h⟩).symm

/-- Removing two upper cones commutes. -/
theorem bites_commute (S : Set Cell) (c d : Cell) :
    chomp (chomp S c) d = chomp (chomp S d) c := by
  ext u
  change (u ∈ S ∧ ¬ c ≤ u) ∧ ¬ d ≤ u ↔ (u ∈ S ∧ ¬ d ≤ u) ∧ ¬ c ≤ u
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A finite slice of a board retains precisely the cells below its cutoff. -/
theorem slice_mem {S : Set Cell} {c : Cell} {n : ℕ} :
    c ∈ chomp S (0, 0, n) ↔ c ∈ S ∧ c.2.2 < n := by
  change c ∈ S ∧ ¬ ((0 : Fin 3) ≤ c.1 ∧ (0 : Fin 3) ≤ c.2.1 ∧ n ≤ c.2.2) ↔ _
  simp

/-- Compute the first losing cutoff from side moves alone. A positive integer n is
blocked if a non-axis bite below n gives a losing n-slice. The first unblocked n
is precisely the losing cutoff, if it exists. -/
theorem slice_mex (S : Set Cell) (axis : ∀ m, (0, 0, m) ∈ S) (n : ℕ) (pos : 0 < n) :
    ¬ Wins (chomp S (0, 0, n)) ↔ IsLeast
      {m : ℕ | 0 < m ∧ ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d.2.2 < m →
        Wins (chomp (chomp S d) (0, 0, m))} n := by
  have below (m : ℕ) (h : ¬ Wins (chomp S (0, 0, m))) :
      ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d.2.2 < m →
        Wins (chomp (chomp S d) (0, 0, m)) := by
    intro d hd side lt
    rw [bites_commute]
    by_contra bad
    exact h ((wins_iff _).mpr ⟨d, slice_mem.mpr ⟨hd, lt⟩,
      by rintro rfl; simp at side, bad⟩)
  constructor
  · intro hn
    refine ⟨⟨pos, below n hn⟩, ?_⟩
    intro m hm
    by_contra! hmn
    have smaller (l : ℕ) (lp : 0 < l) (lt : l < n) : Wins (chomp S (0, 0, l)) := by
      by_contra hbad
      exact lt.ne (height_unique S 0 0 (axis l) (axis n)
        (by simp [lp.ne']) (by simp [pos.ne']) hbad hn)
    obtain ⟨⟨i, j, l⟩, hmem, hne, hl⟩ := (wins_iff _).mp (smaller m hm.1 hmn)
    obtain ⟨ha, hlt⟩ := slice_mem.mp hmem
    by_cases h : i ≠ 0 ∨ j ≠ 0
    · rw [bites_commute] at hl
      exact hl (hm.2 _ ha h hlt)
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    change l < m at hlt
    have lp : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact hne rfl)
    rw [absorb_bite S (show (0, 0, l) ≤ ((0, 0, m) : Cell) from ⟨le_rfl, le_rfl, hlt.le⟩)] at hl
    exact hl (smaller l lp (hlt.trans hmn))
  · intro h hw
    obtain ⟨⟨i, j, l⟩, hmem, hne, hl⟩ := (wins_iff _).mp hw
    obtain ⟨ha, hlt⟩ := slice_mem.mp hmem
    by_cases e : i ≠ 0 ∨ j ≠ 0
    · rw [bites_commute] at hl
      exact hl (h.1.2 _ ha e hlt)
    push Not at e
    obtain ⟨rfl, rfl⟩ := e
    change l < n at hlt
    have lp : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact hne rfl)
    rw [absorb_bite S (show (0, 0, l) ≤ ((0, 0, n) : Cell) from ⟨le_rfl, le_rfl, hlt.le⟩)] at hl
    exact hlt.not_ge (h.2 ⟨lp, below l hl⟩)

/-- A non-poison greatest element gives the usual strategy-stealing argument. -/
theorem greatest_wins (S : Set Cell) (c : Cell) (hc : c ∈ S) (hn : c ≠ (0, 0, 0))
    (top : ∀ d ∈ S, d ≤ c) : Wins S := by
  by_contra lose
  have hw : Wins (chomp S c) := by
    by_contra bad
    exact lose ((wins_iff _).mpr ⟨c, hc, hn, bad⟩)
  obtain ⟨d, hd, nd, bad⟩ := (wins_iff _).mp hw
  rw [absorb_bite S (top d hd.1)] at bad
  exact lose ((wins_iff _).mpr ⟨d, hd.1, nd, bad⟩)

/-- The first n levels are unaffected whenever the corner cutoff is at least n. -/
theorem short_slice (n k : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    Wins (chomp (chomp Set.univ (2, 2, k)) (0, 0, n)) := by
  apply greatest_wins _ (2, 2, n - 1)
  · apply slice_mem.mpr
    exact ⟨⟨Set.mem_univ _, fun h => (show ¬ k ≤ n - 1 by omega) h.2.2⟩,
      show n - 1 < n by omega⟩
  · simp
  · rintro ⟨i, j, m⟩ hm
    have h : m < n := (slice_mem.mp hm).2
    exact ⟨show i ≤ 2 by omega, show j ≤ 2 by omega, show m ≤ n - 1 by omega⟩

/-- Transposing the two finite coordinates transports strategies. -/
theorem reflect_wins (S : Set Cell) (hw : Wins S) :
    Wins {p : Cell | (p.2.1, p.1, p.2.2) ∈ S} := by
  induction hw with
  | @move S c hc hn reply ih =>
    rcases c with ⟨i, j, k⟩
    refine Wins.move (j, i, k) hc (by simpa [and_comm, and_left_comm, and_assoc] using hn) ?_
    rintro ⟨a, b, n⟩ hd he
    have hmem : (b, a, n) ∈ chomp S (i, j, k) :=
      ⟨hd.1, fun h => hd.2 ⟨h.2.1, h.1, h.2.2⟩⟩
    have hne : ((b, a, n) : Cell) ≠ (0, 0, 0) := by
      simpa [and_comm, and_left_comm, and_assoc] using he
    have eq : chomp (chomp {p : Cell | (p.2.1, p.1, p.2.2) ∈ S} (j, i, k)) (a, b, n) =
        {p : Cell | (p.2.1, p.1, p.2.2) ∈ chomp (chomp S (i, j, k)) (b, a, n)} := by
      ext u
      simp only [chomp, Set.mem_sdiff, Set.mem_ofPred_eq, and_left_comm]
    rw [eq]
    exact ih (b, a, n) hmem hne

theorem mirror_reply (k n : ℕ) (i j : Fin 3)
    (hw : Wins (chomp (chomp Set.univ (2, 2, k)) (i, j, n))) :
    Wins (chomp (chomp Set.univ (2, 2, k)) (j, i, n)) := by
  have eq : chomp (chomp Set.univ (2, 2, k)) (j, i, n) =
      {p : Cell | (p.2.1, p.1, p.2.2) ∈ chomp (chomp Set.univ (2, 2, k)) (i, j, n)} := by
    ext u
    simp only [chomp, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, and_left_comm]
  rw [eq]
  exact reflect_wins _ hw

/-- If the full board is losing, every corner cutoff forces a losing double bite.
After reflection the second bite must occur strictly above the cutoff in one
of just five columns. -/
theorem obstruction (lose : ¬ Wins Set.univ) (k : ℕ) :
    ∃ (i j : Fin 3) (n : ℕ), i ≤ j ∧ i < 2 ∧ k < n ∧
      ¬ Wins (chomp (chomp Set.univ (2, 2, k)) (i, j, n)) := by
  have hw : Wins (chomp Set.univ (2, 2, k)) := by
    by_contra bad
    exact lose ((wins_iff _).mpr ⟨(2, 2, k), Set.mem_univ _, by simp, bad⟩)
  obtain ⟨⟨i, j, n⟩, hd, hn, hbad⟩ := (wins_iff _).mp hw
  have high : k < n := by
    by_contra! h
    have le : ((i, j, n) : Cell) ≤ (2, 2, k) := ⟨show i ≤ 2 by omega, show j ≤ 2 by omega, h⟩
    rw [absorb_bite _ le] at hbad
    exact lose ((wins_iff _).mpr ⟨_, hd.1, hn, hbad⟩)
  have out : ¬ ((2 : Fin 3) ≤ i ∧ (2 : Fin 3) ≤ j ∧ k ≤ n) := hd.2
  rcases le_total i j with hij | hij
  · exact ⟨i, j, n, hij, by omega, high, hbad⟩
  · exact ⟨j, i, n, hij, by omega, high, fun h => hbad (mirror_reply k n j i h)⟩

-- uses note #2401002
/-- Quantitative single-ray result. With at most r off-axis cells, there is
a losing slice at height at most r + 1. Each off-axis cell can block just one
height in the positive mex computation. -/
theorem bounded_cut (S : Set Cell) (axis : ∀ m, (0, 0, m) ∈ S)
    (F : Finset Cell) (cover : ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d ∈ F) :
    ∃ n : ℕ, 0 < n ∧ n ≤ F.card + 1 ∧ ¬ Wins (chomp S (0, 0, n)) := by
  let free := {m : ℕ | 0 < m ∧ ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d.2.2 < m →
    Wins (chomp (chomp S d) (0, 0, m))}
  suffices h : ∃ m ∈ free, m ≤ F.card + 1 by
    obtain ⟨m, hm, hle⟩ := h
    have least := isLeast_csInf (show free.Nonempty from ⟨m, hm⟩)
    exact ⟨_, least.1.1, (least.2 hm).trans hle, (slice_mex S axis _ least.1.1).mpr least⟩
  by_contra h
  have block (i : Fin (F.card + 1)) :
      ∃ d : ↥F, (d.val.1 ≠ 0 ∨ d.val.2.1 ≠ 0) ∧
        ¬ Wins (chomp (chomp S d.val) (0, 0, i.val + 1)) := by
    by_contra! no
    exact h ⟨i.val + 1, ⟨Nat.succ_pos _, fun d hd ds _ => no ⟨d, cover d hd ds⟩ ds⟩, i.isLt⟩
  choose f hf using block
  have inj : Function.Injective f := by
    intro i j eq
    have ax (l : ℕ) : ((0, 0, l) : Cell) ∈ chomp S (f i).val := by
      refine ⟨axis l, fun le => ?_⟩
      rcases (hf i).1 with left | right
      · exact left (le_antisymm le.1 (Fin.zero_le _))
      · exact right (le_antisymm le.2.1 (Fin.zero_le _))
    have wj := (hf j).2
    rw [← eq] at wj
    exact Fin.ext (Nat.succ.inj (height_unique _ 0 0 (ax _) (ax _)
      (by simp) (by simp) (hf i).2 wj))
  have card := Fintype.card_le_of_injective f inj
  simp at card

/-- The two-column strip is losing. An axial bite has a greatest surviving
cell, and any bite in the second column leaves a bounded single-ray problem. -/
theorem strip_two : ¬ Wins {p : Cell | p.1 = 0 ∧ p.2.1 < 2} := by
  let strip := {p : Cell | p.1 = 0 ∧ p.2.1 < 2}
  intro hw
  obtain ⟨⟨i, j, k⟩, hm, hn, bad⟩ := (wins_iff strip).mp hw
  change i = 0 ∧ j < 2 at hm
  obtain ⟨rfl, hj⟩ := hm
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hn rfl)
    apply bad
    apply greatest_wins _ (0, 1, k-1)
    · exact slice_mem.mpr ⟨⟨rfl, show (1 : Fin 3) < 2 by decide⟩, show k-1 < k by omega⟩
    · simp
    · rintro ⟨a, b, m⟩ hp
      have h : (a = 0 ∧ b < 2) ∧ m < k := slice_mem.mp hp
      exact ⟨show a ≤ 0 by omega, show b ≤ 1 by omega, show m ≤ k-1 by omega⟩
  · let S := chomp strip (0, 1, k)
    have ax (m : ℕ) : ((0, 0, m) : Cell) ∈ S :=
      ⟨⟨rfl, show (0 : Fin 3) < 2 by decide⟩, fun h => (by decide : ¬ (1 : Fin 3) ≤ 0) h.2.1⟩
    let F := (Finset.range k).image fun m => ((0, 1, m) : Cell)
    have cover : ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d ∈ F := by
      rintro ⟨a, b, m⟩ ⟨h, he⟩ hne
      change a = 0 ∧ b < 2 at h
      change a ≠ 0 ∨ b ≠ 0 at hne
      obtain ⟨rfl, hb⟩ := h
      obtain rfl : b = 1 := by omega
      have lt : m < k := lt_of_not_ge fun ge => he ⟨le_rfl, le_rfl, ge⟩
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr lt, rfl⟩
    obtain ⟨n, pos, _, lose⟩ := bounded_cut S ax F cover
    exact bad ((wins_iff S).mpr ⟨_, ax n, by simp [pos.ne'], lose⟩)

/-- The bites (1, 0, 0) and (0, 2, 0) answer each other. This also rules out
the transposed openings, since the coordinate swap preserves winning. -/
theorem ground_pair :
    Wins (chomp Set.univ (1, 0, 0)) ∧ Wins (chomp Set.univ (0, 2, 0)) := by
  have eq : chomp (chomp Set.univ (1, 0, 0)) (0, 2, 0) =
      {p : Cell | p.1 = 0 ∧ p.2.1 < 2} := by
    ext ⟨i, j, k⟩
    simp [chomp]
  have lose : ¬ Wins (chomp (chomp Set.univ (1, 0, 0)) (0, 2, 0)) := by
    rw [eq]
    exact strip_two
  constructor
  · exact (wins_iff _).mpr ⟨(0, 2, 0), by simp [chomp], by simp, lose⟩
  · rw [bites_commute] at lose
    exact (wins_iff _).mpr ⟨(1, 0, 0), by simp [chomp], by simp, lose⟩

/-- Cutting the far corner at height k and the axis at height n produces a
finite board. For a fixed n, at most one such k gives a losing board. -/
theorem corner_unique {n k l : ℕ} (hk : k < n) (hl : l < n)
    (wk : ¬ Wins (chomp (chomp Set.univ (2, 2, k)) (0, 0, n)))
    (wl : ¬ Wins (chomp (chomp Set.univ (2, 2, l)) (0, 0, n))) : k = l := by
  rw [bites_commute] at wk wl
  exact height_unique (chomp Set.univ (0, 0, n)) 2 2
    (slice_mem.mpr ⟨Set.mem_univ _, hk⟩) (slice_mem.mpr ⟨Set.mem_univ _, hl⟩)
    (by simp) (by simp) wk wl

/-- Does some corner height escape all finite losing slices?
Only boards with at most 9 · n cells occur in this question. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, k < n → Wins (chomp (chomp Set.univ (2, 2, k)) (0, 0, n))

/-- At the least escaping height, handle the two axial wings. These boards have
three or six unbounded columns. -/
def H2 : Prop :=
  ∀ k : ℕ, IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 0 < j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (0, j, n))

/-- At the same least height, handle the diagonal and its neighbour.
These boards have five or seven unbounded columns. -/
def H3 : Prop :=
  ∀ k : ℕ, IsLeast {t : ℕ | ∀ m : ℕ, t < m →
    Wins (chomp (chomp Set.univ (2, 2, t)) (0, 0, m))} k →
    ∀ n : ℕ, k < n → ∀ j : Fin 3, 1 ≤ j →
      Wins (chomp (chomp Set.univ (2, 2, k)) (1, j, n))

/-- An equivalent test for the finite part of the reduction. Each positive
cutoff must be blocked by a side bite legal at that cutoff. The converse
uses the least missing height to rule out relying on a shorter axial move. -/
theorem finite_test (k : ℕ) :
    (∀ n : ℕ, k < n → Wins (chomp (chomp Set.univ (2, 2, k)) (0, 0, n))) ↔
      ∀ n : ℕ, 0 < n → ∃ d ∈ chomp Set.univ (2, 2, k),
        (d.1 ≠ 0 ∨ d.2.1 ≠ 0) ∧ d.2.2 < n ∧
        ¬ Wins (chomp (chomp (chomp Set.univ (2, 2, k)) d) (0, 0, n)) := by
  let S := chomp Set.univ (2, 2, k)
  have axis : ∀ m, ((0, 0, m) : Cell) ∈ S := by
    intro m
    exact ⟨Set.mem_univ _, fun h => (by decide : ¬ (2 : Fin 3) ≤ 0) h.1⟩
  constructor
  · intro all n pos
    by_contra! missing
    let free := {m : ℕ | 0 < m ∧ ∀ d ∈ S, (d.1 ≠ 0 ∨ d.2.1 ≠ 0) → d.2.2 < m →
      Wins (chomp (chomp S d) (0, 0, m))}
    have least := isLeast_csInf (show free.Nonempty from ⟨n, pos, missing⟩)
    have bad := (slice_mex S axis (sInf free) least.1.1).mpr least
    rcases le_or_gt (sInf free) k with h | h
    · exact bad (short_slice _ k least.1.1 h)
    · exact bad (all _ h)
  · intro all n hn
    obtain ⟨d, hd, side, lt, lose⟩ := all n (by omega)
    rw [bites_commute S] at lose
    exact (wins_iff _).mpr ⟨d, slice_mem.mpr ⟨hd, lt⟩, by rintro rfl; simp at side, lose⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_226124.main := by
  intro finitePart wings interior
  let good := {k : ℕ | ∀ n : ℕ, k < n → Wins (chomp (chomp Set.univ (2, 2, k)) (0, 0, n))}
  have least := isLeast_csInf (show good.Nonempty from finitePart)
  by_contra lose
  obtain ⟨i, j, n, hij, hi, hn, bad⟩ := obstruction lose (sInf good)
  apply bad
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · by_cases hj : j = 0
    · subst j
      exact least.1 n hn
    · exact wings _ least n hn j (by omega)
  · exact interior _ least n hn j hij

end OMA.R_mo_226124_R1
