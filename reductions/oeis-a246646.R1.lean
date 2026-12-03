import OMAStatements.S_oeis_a246646
import Mathlib

/-!
# A246646: a sieved table reduces to existence

The modified Collatz conjecture H1 is equivalent to existence of a table with
all rows finite. Once that table exists, the least-unused rule gives coverage. Each terminal value has two occurrences because the Terras map has
at most two predecessors and each predecessor can be used in at most one
nonterminal cell. A value appearing as a seed can use only its even predecessor
in another row, because its odd predecessor is smaller and has already appeared.
-/

namespace OMA.R_oeis_a246646_R1
open OMA.S_oeis_a246646

private theorem orbit_add (x i j : ℕ) : orbit x (i + j) = orbit (orbit x i) j := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    change step (orbit x (i + j)) = step (orbit (orbit x i) j)
    rw [ih]

private theorem before_mono {seed length : ℕ → ℕ} {r s x : ℕ} (hrs : r ≤ s)
    (h : Earlier seed length r x) : Earlier seed length s x := by
  obtain ⟨c, hc, hx⟩ := h
  exact ⟨c, hc.trans_le hrs, hx⟩

private theorem seed_cell {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    {r : ℕ} (hr : 0 < r) : HasValue seed length (seed r) (r, 0) := by
  refine ⟨hr, ?_, rfl⟩
  by_cases h : r = 1
  · subst r; rw [ht.2.1]; decide
  · change 0 < length r
    exact Nat.zero_lt_of_lt (ht.2.2 r (by omega)).2.2.2.1

private theorem row1_has {seed length : ℕ → ℕ} (ht : IsSievedTable seed length) :
    HasValue seed length 2 (1, 0) ∧ HasValue seed length 1 (1, 1) := by
  have h := ht.1
  have h' := ht.2.1
  norm_num [HasValue, h, h', orbit, step]

private theorem seed_grows {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    {r s : ℕ} (hr : 0 < r) (hrs : r < s) : seed r < seed s := by
  obtain ⟨hpos, hfresh, _, _, _, _⟩ := ht.2.2 s (by omega)
  have hd : seed r ≠ seed s := by
    intro h
    exact hfresh ⟨(r, 0), hrs, h ▸ seed_cell ht hr⟩
  apply lt_of_le_of_ne _ hd
  by_cases h : r = 1
  · subst r
    have h1 : seed s ≠ 1 := fun he => hfresh ⟨(1,1), hrs, he.symm ▸ (row1_has ht).2⟩
    rw [ht.1]
    omega
  · exact (ht.2.2 r (by omega)).2.2.1 _ hpos (fun he => hfresh (before_mono hrs.le he))

theorem coverage_of_table {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    (x : ℕ) (hx : 0 < x) : ∃ c, HasValue seed length x c := by
  have hbound (i : ℕ) : i + 1 ≤ seed (i + 1) := by
    induction i with
    | zero => simp [ht.1]
    | succ i ih =>
      have hlt := seed_grows ht (show 0 < i + 1 by omega) (show i + 1 < i + 1 + 1 by omega)
      omega
  by_contra h
  have hnot : ¬ Earlier seed length (x + 1) x := by
    rintro ⟨c, _, hc⟩
    exact h ⟨c, hc⟩
  have hlo := (ht.2.2 (x + 1) (by omega)).2.2.1 x hx hnot
  have hhi := hbound x
  omega

private theorem nonlast_unique {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    {r s i j x : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hi : i + 1 < length r) (hj : j + 1 < length s)
    (hri : orbit (seed r) i = x) (hsj : orbit (seed s) j = x) :
    (r,i) = (s,j) := by
  have cross (r s i j : ℕ) (hr : 0 < r) (h : r < s)
      (hi : i + 1 < length r) (hj : j + 1 < length s)
      (hri : orbit (seed r) i = x) (hsj : orbit (seed s) j = x) : False :=
    (ht.2.2 s (by omega)).2.2.2.2.2 j hj ⟨(r,i), h, hr, show i < length r by omega, hri.trans hsj.symm⟩
  have hrs : r = s := by
    rcases lt_trichotomy r s with h | h | h
    · exact (cross r s i j hr h hi hj hri hsj).elim
    · exact h
    · exact (cross s r j i hs h hj hi hsj hri).elim
  subst s
  have inj (i j : ℕ) (hlt : i < j) (hj : j + 1 < length r)
      (heq : orbit (seed r) i = orbit (seed r) j) : False := by
    by_cases h1 : r = 1
    · have hh : length r = 2 := h1 ▸ ht.2.1
      omega
    · let d := length r - 1 - j
      have hd : j + d = length r - 1 := by dsimp [d]; omega
      have hd' : i + d + 1 < length r := by dsimp [d]; omega
      have hrule := ht.2.2 r (by omega)
      apply hrule.2.2.2.2.2 (i+d) hd'
      rw [orbit_add, heq, ← orbit_add, hd]
      exact hrule.2.2.2.2.1
  rcases lt_trichotomy i j with h | h | h
  · exact (inj i j h hj (hri.trans hsj.symm)).elim
  · subst j; rfl
  · exact (inj j i h hi (hsj.trans hri.symm)).elim

private theorem no_odd_predecessor_of_seed {seed length : ℕ → ℕ}
    (ht : IsSievedTable seed length) {r s j : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hj : j + 1 < length s)
    (hodd : orbit (seed s) j % 2 = 1)
    (hx : step (orbit (seed s) j) = seed r) : False := by
  have hylt : orbit (seed s) j < seed r := by
    unfold step at hx
    rw [if_neg (by omega)] at hx
    omega
  have hypos : 0 < orbit (seed s) j := by omega
  by_cases h1 : r = 1
  · subst r
    have hy : orbit (seed s) j = 1 := by
      rw [ht.1] at hylt
      omega
    by_cases hs1 : s = 1
    · subst s
      have hl := ht.2.1
      have hj0 : j = 0 := by omega
      simp [hj0, orbit, ht.1] at hy
    · apply (ht.2.2 s (by omega)).2.2.2.2.2 j hj
      exact ⟨(1,1), by omega, hy.symm ▸ (row1_has ht).2⟩
  · obtain ⟨_, hfresh, hleast, _, _, _⟩ := ht.2.2 r (by omega)
    by_cases hlt : s < r
    · exact hfresh ⟨(s,j+1), hlt, hs, hj, by simpa only [orbit] using hx⟩
    · have hy : Earlier seed length r (orbit (seed s) j) := by
        by_contra h
        have := hleast _ hypos h
        omega
      exact (ht.2.2 s (by omega)).2.2.2.2.2 j hj (before_mono (by omega) hy)

private theorem step_inj_of_parity {a b : ℕ} (h : a % 2 = b % 2) (he : step a = step b) :
    a = b := by
  unfold step at he
  rw [← h] at he
  split at he <;> omega

private theorem occurrence_inj {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    {x : ℕ} {c d : ℕ × ℕ}
    (hc : HasValue seed length x c) (hd : HasValue seed length x d)
    (he : (c.2 = 0 ∨ orbit (seed c.1) (c.2 - 1) % 2 = 1) ↔
          (d.2 = 0 ∨ orbit (seed d.1) (d.2 - 1) % 2 = 1)) : c = d := by
  obtain ⟨r,i⟩ := c
  obtain ⟨s,j⟩ := d
  obtain ⟨hr,hi,hri⟩ := hc
  obtain ⟨hs,hj,hsj⟩ := hd
  simp only at hi hj hri hsj he
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hlt (u : ℕ) (hu : 0 < u) : 1 < length u := by
        by_cases h : u = 1
        · subst u; simp [ht.2.1]
        · exact (ht.2.2 u (by omega)).2.2.2.1
      exact nonlast_unique ht hr hs (hlt r hr) (hlt s hs) hri hsj
    | succ j =>
      exfalso
      have hodd : orbit (seed s) j % 2 = 1 := by simpa using he.mp (Or.inl rfl)
      exact no_odd_predecessor_of_seed ht hr hs hj hodd (hsj.trans hri.symm)
  | succ i =>
    cases j with
    | zero =>
      exfalso
      have hodd : orbit (seed r) i % 2 = 1 := by simpa using he.mpr (Or.inl rfl)
      exact no_odd_predecessor_of_seed ht hs hr hi hodd (hri.trans hsj.symm)
    | succ j =>
      have hp : (orbit (seed r) i % 2 = 1) ↔ (orbit (seed s) j % 2 = 1) := by simpa using he
      have hp' : orbit (seed r) i % 2 = orbit (seed s) j % 2 := by omega
      have hsame := step_inj_of_parity hp' (hri.trans hsj.symm)
      have hpair := nonlast_unique ht hr hs hi hj rfl hsame.symm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      rfl

theorem terminal_count_of_table {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    (r : ℕ) (hr : 1 < r) :
    ∃ first second : ℕ × ℕ, first ≠ second ∧ ∀ cell : ℕ × ℕ,
      HasValue seed length (orbit (seed r) (length r - 1)) cell ↔
        cell = first ∨ cell = second := by
  classical
  let x := orbit (seed r) (length r - 1)
  let c := (r, length r - 1)
  obtain ⟨_, _, _, hl, hend, _⟩ := ht.2.2 r hr
  obtain ⟨d, hd, hxd⟩ := hend
  have hxc : HasValue seed length x c := by
    change 0 < r ∧ length r - 1 < length r ∧ _
    exact ⟨by omega, by omega, rfl⟩
  have hne : d ≠ c := by intro h; rw [h] at hd; exact (Nat.lt_irrefl r) hd
  let label := fun (e : ℕ × ℕ) => e.2 = 0 ∨ orbit (seed e.1) (e.2 - 1) % 2 = 1
  have hinj {e f : ℕ × ℕ} (he : HasValue seed length x e) (hf : HasValue seed length x f)
      (h : label e ↔ label f) : e = f := occurrence_inj ht he hf h
  have hlabel : ¬ (label d ↔ label c) := fun h => hne (hinj hxd hxc h)
  refine ⟨d,c,hne,fun e => ⟨?_,?_⟩⟩
  · intro he
    by_cases h : label e ↔ label d
    · exact Or.inl (hinj he hxd h)
    · exact Or.inr (hinj he hxc (by tauto))
  · rintro (rfl | rfl)
    · exact hxd
    · exact hxc

/-- Every value in such a table reaches one under the Terras map. -/
theorem table_gives_collatz {seed length : ℕ → ℕ} (ht : IsSievedTable seed length)
    (x : ℕ) (hx : 0 < x) : ∃ n, orbit x n = 1 := by
  obtain ⟨⟨r,k⟩, h0, hk, he⟩ := coverage_of_table ht x hx
  clear hx
  induction r using Nat.strong_induction_on generalizing x k with
  | h r ih =>
    by_cases h1 : r = 1
    · subst r
      have hlen := ht.2.1
      simp at hk he
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · have hx : x = 2 := by simpa [orbit, ht.1] using he.symm
        rw [hx]
        exact ⟨1, by decide⟩
      · exact ⟨0, by simpa [orbit, ht.1, step] using he.symm⟩
    · have hrule := ht.2.2 r (by omega)
      obtain ⟨⟨s,j⟩, hsr, hs0, hsj, hterm⟩ := hrule.2.2.2.2.1
      have h0' : 0 < s := hs0
      have hshift : k + (length r - 1 - k) = length r - 1 := by simp only at hk; omega
      have hop : orbit x (length r - 1 - k) = orbit (seed r) (length r - 1) := by
        rw [← he, ← orbit_add, hshift]
      obtain ⟨n, hn⟩ := ih s hsr _ j h0' hsj hterm
      exact ⟨(length r - 1 - k) + n, by rw [orbit_add, hop, hn]⟩

/-- The Terras Collatz conjecture constructs the table by successive finite extensions. -/
theorem collatz_gives_table (hc : ∀ x : ℕ, 0 < x → ∃ j, orbit x j = 1) :
    ∃ seed length : ℕ → ℕ, IsSievedTable seed length := by
  classical
  let cells (x L : ℕ) : Finset ℕ := (Finset.range L).image (orbit x)
  let chooseSeed (old : Finset ℕ) : ℕ := sInf {x : ℕ | 0 < x ∧ x ∉ old}
  let chooseEnd (old : Finset ℕ) (x : ℕ) : ℕ := sInf {j : ℕ | orbit x j ∈ old}
  let G : ℕ → ℕ × ℕ × Finset ℕ :=
    Nat.rec (2, 2, cells 2 2) fun _ prior =>
      let x := chooseSeed prior.2.2
      let j := chooseEnd prior.2.2 x
      (x, j + 1, prior.2.2 ∪ cells x (j + 1))
  let seed (r : ℕ) := (G (r - 1)).1
  let length (r : ℕ) := (G (r - 1)).2.1
  have hcell (x a b : ℕ) : x ∈ cells a b ↔ ∃ k, k < b ∧ orbit a k = x := by
    simp only [cells, Finset.mem_image, Finset.mem_range]
  have hvalid (n x : ℕ) : x ∈ (G n).2.2 ↔ Earlier seed length (n + 2) x := by
    induction n with
    | zero =>
      change (x ∈ cells (seed 1) (length 1)) ↔ Earlier seed length 2 x
      rw [hcell]
      constructor
      · rintro ⟨k, hk, he⟩
        exact ⟨(1,k), by change 1 < 2; decide, by change 0 < 1; decide, hk, he⟩
      · rintro ⟨⟨r,k⟩, hr, h0, hk, he⟩
        have hr' : r = 1 := by change r < 0 + 2 at hr; change 0 < r at h0; omega
        subst r
        exact ⟨k, hk, he⟩
    | succ n ih =>
      change (x ∈ (G n).2.2 ∪ cells (seed (n + 2)) (length (n + 2))) ↔
        Earlier seed length (n + 1 + 2) x
      rw [Finset.mem_union, ih, hcell]
      constructor
      · rintro (h | ⟨k,hk,he⟩)
        · exact before_mono (Nat.le_succ _) h
        · exact ⟨(n+2,k), by omega, by change 0 < n+2; omega, hk, he⟩
      · rintro ⟨⟨r,k⟩, hr, h0, hk, he⟩
        change r < n + 1 + 2 at hr
        by_cases h : r = n + 2
        · subst r
          exact Or.inr ⟨k,hk,he⟩
        · exact Or.inl ⟨(r,k), by change r < n+2; omega, h0, hk, he⟩
  have hone (n : ℕ) : 1 ∈ (G n).2.2 := by
    apply (hvalid n 1).mpr
    refine ⟨(1,1), by change 1 < n+2; omega, by decide, by decide, by decide⟩
  have chooseSeed_prop (old : Finset ℕ) : 0 < chooseSeed old ∧ chooseSeed old ∉ old := by
    apply (Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ old}) : _ → _)
    refine ⟨old.sup id + 1, by simp, fun h => ?_⟩
    have hle : old.sup id + 1 ≤ old.sup id := Finset.le_sup (f := id) h
    omega
  refine ⟨seed, length, rfl, rfl, ?_⟩
  intro r hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r-2, by omega⟩
  let old := (G n).2.2
  let x := chooseSeed old
  let j := chooseEnd old x
  have hs : seed (n+2) = x := rfl
  have hl : length (n+2) = j+1 := rfl
  obtain ⟨hxpos, hxfresh⟩ := chooseSeed_prop old
  have hjmem : orbit x j ∈ old := by
    apply (Nat.sInf_mem (s := {k : ℕ | orbit x k ∈ old}) : _ → _)
    obtain ⟨k,hk⟩ := hc x hxpos
    exact ⟨k, by change orbit x k ∈ old; rw [hk]; exact hone n⟩
  have hjpos : 0 < j := by
    by_contra! hle
    have hz : j = 0 := by omega
    exact hxfresh (by simpa [hz, orbit] using hjmem)
  refine ⟨hs ▸ hxpos, ?_, ?_, by rw [hl]; omega, ?_, ?_⟩
  · rw [hs, ← hvalid]
    exact hxfresh
  · intro y hy hn
    rw [hs]
    exact Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ old}) ⟨hy, fun h => hn ((hvalid n y).mp h)⟩
  · rw [hs, hl, Nat.add_sub_cancel, ← hvalid]
    exact hjmem
  · intro k hk
    rw [hs, ← hvalid]
    intro hkm
    have hle : j ≤ k := Nat.sInf_le (s := {j : ℕ | orbit x j ∈ old}) hkm
    rw [hl] at hk
    omega

def H1 : Prop := ∀ x : ℕ, 0 < x → ∃ j, orbit x j = 1

def H2 : Prop := ∀ seed length : ℕ → ℕ, IsSievedTable seed length →
    ∀ r : ℕ, 1 < r → ∃ first second : ℕ × ℕ, first ≠ second ∧ ∀ cell : ℕ × ℕ,
      HasValue seed length (orbit (seed r) (length r - 1)) cell ↔ cell = first ∨ cell = second

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246646.main := by
  intro h1 h2
  obtain ⟨seed,length,ht⟩ := collatz_gives_table h1
  exact ⟨seed,length,ht,coverage_of_table ht,h2 seed length ht⟩

theorem table_iff_H1 : (∃ seed length : ℕ → ℕ, IsSievedTable seed length) ↔ H1 := by
  constructor
  · rintro ⟨seed, length, ht⟩ x hx
    exact table_gives_collatz ht x hx
  · exact collatz_gives_table

end OMA.R_oeis_a246646_R1
