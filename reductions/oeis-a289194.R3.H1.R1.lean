import OMAReductions.R_oeis_a289194_R3

/-!
A289194, step R3.H1.  A common neighbor y of x and a bounded odd seed h
need not be below x.  The first crossing of a cutoff B can use any y ≤ B.
Below the interval in H2 we use H1.  Inside it we use H2 itself.
Thus the arithmetic questions do not refer to the greedy trajectory.
This develops the common-neighbor idea of desk note #2386051.
-/

namespace OMA.R_oeis_a289194_R3_H1_R1

open OMA.S_oeis_a289194

/-- Uniform linear growth for the least common neighbor of x and a bounded seed. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, Odd x →
    ∃ y h : ℕ, 0 < y ∧ y ≤ C * x ∧ Odd h ∧ h ≤ C ∧
      NoIsolatedOne (x * y) ∧ NoIsolatedOne (h * y)

/-- On arbitrarily distant intervals of arbitrarily large multiplicative length,
all witnesses fit below the common right endpoint, with a uniform seed bound. -/
def H2 : Prop :=
  ∃ H : ℕ, ∀ C : ℕ, 0 < C → ∀ K : ℕ, ∃ N B : ℕ, K ≤ N ∧ C * N ≤ B ∧
    ∀ x : ℕ, Odd x → N < x → x ≤ B →
      ∃ y h : ℕ, 0 < y ∧ y ≤ B ∧ Odd h ∧ h ≤ H ∧
        NoIsolatedOne (x * y) ∧ NoIsolatedOne (h * y)

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a289194.R3.lean#L7-L23 (via LTS Wiki)
private theorem appears_of_cofinally_admissible {a : ℕ → ℕ} (ha : IsSeq a) (m : ℕ) (hm : 0 < m)
    (partners : ∀ cutoff : ℕ, ∃ n ≥ cutoff, NoIsolatedOne (a n * m)) :
    ∃ n, a n = m := by
  classical
  by_contra never
  let first (v : ℕ) : ℕ := if h : ∃ i, a i = v then Nat.find h else 0
  let cutoff := (Finset.range m).sup first
  obtain ⟨n, hn, hgood⟩ := partners cutoff
  have hmem : m ∈ {v : ℕ | 0 < v ∧ (∀ k ≤ n, a k ≠ v) ∧ NoIsolatedOne (a n * v)} :=
    ⟨hm, fun k _ hk ↦ never ⟨k, hk⟩, hgood⟩
  have hlt : a (n + 1) < m := lt_of_le_of_ne ((ha.2 n).2 hmem) (fun h ↦ never ⟨n + 1, h⟩)
  have hfirst : first (a (n + 1)) ≤ cutoff := Finset.le_sup (Finset.mem_range.mpr hlt)
  have hseen : ∃ i, a i = a (n + 1) := ⟨n + 1, rfl⟩
  have hval : a (first (a (n + 1))) = a (n + 1) := by
    simp only [first, dif_pos hseen]
    exact Nat.find_spec hseen
  exact (ha.2 n).1.2.1 _ (hfirst.trans hn) hval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a289194.R3.lean#L25-L38 (via LTS Wiki)
private theorem noIsolatedOne_shift (x offset : ℕ) (h : NoIsolatedOne x) :
    NoIsolatedOne (2 ^ offset * x) := by
  have bit (i : ℕ) : (2 ^ offset * x).testBit i = true ↔
      offset ≤ i ∧ x.testBit (i - offset) = true := by
    simp [Nat.testBit_two_pow_mul]
  intro i hi
  obtain ⟨hoffset, hbit⟩ := (bit i).mp hi
  rcases h _ hbit with hright | ⟨hpos, hleft⟩
  · left
    refine (bit _).mpr ⟨by omega, ?_⟩
    rwa [show i + 1 - offset = i - offset + 1 by omega]
  · right
    refine ⟨by omega, (bit _).mpr ⟨by omega, ?_⟩⟩
    rwa [show i - 1 - offset = (i - offset) - 1 by omega]

private theorem first_crossing {a : ℕ → ℕ} (ha : IsSeq a) {B : ℕ} (hb : 1 ≤ B) :
    ∃ n : ℕ, 0 < a n ∧ a n ≤ B ∧ B < a (n + 1) := by
  classical
  have large : ∃ j : ℕ, B < a j := by
    by_contra! h
    let first (v : ℕ) : ℕ := if e : ∃ i, a i = v then Nat.find e else 0
    let n := (Finset.range (B + 1)).sup first
    have le : first (a (n + 1)) ≤ n :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (h _)))
    have seen : ∃ i, a i = a (n + 1) := ⟨n + 1, rfl⟩
    apply (ha.2 n).1.2.1 _ le
    simp only [first, dif_pos seen]
    exact Nat.find_spec seen
  have gt := Nat.find_spec large
  cases eq : Nat.find large with
  | zero =>
    rw [eq, ha.1] at gt
    omega
  | succ n =>
    rw [eq] at gt
    refine ⟨n, ?_, ?_, gt⟩
    · cases n with
      | zero => rw [ha.1]; exact Nat.zero_lt_one
      | succ j => exact (ha.2 j).1.1
    · exact le_of_not_gt (Nat.find_min large (show n < Nat.find large by omega))

private theorem scale_up {y m B : ℕ} (hy : 0 < y) (le : y ≤ B) (big : 2*m < B) :
    ∃ j : ℕ, m < 2 ^ j * y ∧ 2 ^ j * y ≤ B := by
  have ex : ∃ j : ℕ, m < 2 ^ j * y :=
    ⟨m, Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hy)⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases eq : Nat.find ex with
  | zero => simpa using le
  | succ j =>
    have prev : 2 ^ j * y ≤ m :=
      le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    rw [pow_succ', mul_assoc]
    omega

private theorem cofinal_seed {a : ℕ → ℕ} {D : ℕ}
    (freq : ∀ T : ℕ, ∃ h i : ℕ, h ≤ D ∧ Odd h ∧ T ≤ i ∧ NoIsolatedOne (a i * h)) :
    ∃ h : ℕ, Odd h ∧ ∀ T : ℕ, ∃ i ≥ T, NoIsolatedOne (a i * h) := by
  by_contra! hfail
  have stops (d : ℕ) : ∃ T : ℕ, ∀ h ≤ d, Odd h →
      ∀ i ≥ T, ¬ NoIsolatedOne (a i * h) := by
    induction d with
    | zero =>
      refine ⟨0, ?_⟩
      intro h le odd
      have := Odd.pos odd
      omega
    | succ d ih =>
      obtain ⟨T, ht⟩ := ih
      by_cases odd : Odd (d + 1)
      · obtain ⟨U, hu⟩ := hfail _ odd
        refine ⟨max T U, ?_⟩
        intro h le oh i hi
        rcases Nat.eq_or_lt_of_le le with rfl | lt
        · exact hu i ((le_max_right _ _).trans hi)
        · exact ht h (by omega) oh i ((le_max_left _ _).trans hi)
      · refine ⟨T, ?_⟩
        intro h le oh
        have ne : h ≠ d + 1 := fun e => odd (e ▸ oh)
        exact ht h (by omega) oh
  obtain ⟨T, ht⟩ := stops D
  obtain ⟨h, i, le, oh, hi, good⟩ := freq T
  exact ht h le oh i hi good

theorem main : H1 → H2 → OMA.R_oeis_a289194_R3.H1 := by
  rintro ⟨C, hc, short⟩ ⟨H, bands⟩ a ha
  have freq : ∀ T : ℕ, ∃ h i : ℕ, h ≤ max C H ∧ Odd h ∧ T ≤ i ∧
      NoIsolatedOne (a i * h) := by
    intro T
    let m := (Finset.range T).sup a
    obtain ⟨N, B, hn, wide, cover⟩ := bands C hc (2*m+1)
    have big : 2*m < B := (hn.trans (Nat.le_mul_of_pos_left N hc)).trans wide
    obtain ⟨n, pos, low, high⟩ := first_crossing ha (show 1 ≤ B by omega)
    obtain ⟨s, x, ox, eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pos)
    have xb : x ≤ B := by
      rw [eq] at low
      exact (Nat.le_mul_of_pos_left x (Nat.two_pow_pos s)).trans low
    have bridge : ∃ y h : ℕ, 0 < y ∧ y ≤ B ∧ Odd h ∧ h ≤ max C H ∧
        NoIsolatedOne (x*y) ∧ NoIsolatedOne (h*y) := by
      by_cases small : x ≤ N
      · obtain ⟨y,h,py,ly,oh,lh,g,f⟩ := short x ox
        exact ⟨y,h,py,(ly.trans (Nat.mul_le_mul_left C small)).trans wide,oh,
          lh.trans (le_max_left _ _),g,f⟩
      · obtain ⟨y,h,py,ly,oh,lh,g,f⟩ := cover x ox (by omega) xb
        exact ⟨y,h,py,ly,oh,lh.trans (le_max_right _ _),g,f⟩
    obtain ⟨y,h,py,ly,oh,lh,g,f⟩ := bridge
    obtain ⟨j,above,below⟩ := scale_up py ly big
    have used : ∃ i ≤ n, a i = 2^j * y := by
      by_contra! fresh
      apply (not_lt_of_ge below)
      have admissible : NoIsolatedOne (a n * (2^j * y)) := by
        rw [eq, show 2^s * x * (2^j * y) = 2^(s+j) * (x*y) by rw [pow_add]; ac_rfl]
        exact noIsolatedOne_shift _ _ g
      exact high.trans_le ((ha.2 n).2 ⟨Nat.mul_pos (Nat.two_pow_pos _) py, fresh, admissible⟩)
    obtain ⟨i, _, ei⟩ := used
    refine ⟨h,i,lh,oh,?_,?_⟩
    · by_contra! early
      have vle : a i ≤ m := Finset.le_sup (Finset.mem_range.mpr early)
      rw [ei] at vle
      exact (not_lt_of_ge vle) above
    · rw [ei, show 2^j * y * h = 2^j * (h*y) by ac_rfl]
      exact noIsolatedOne_shift _ _ f
  obtain ⟨h, oh, partners⟩ := cofinal_seed freq
  refine ⟨h, oh, ?_⟩
  intro k
  apply appears_of_cofinally_admissible ha _ (Nat.mul_pos (Nat.two_pow_pos k) (Odd.pos oh))
  intro T
  obtain ⟨i, hi, gi⟩ := partners T
  refine ⟨i,hi,?_⟩
  rw [show a i * (2^k * h) = 2^k * (a i*h) by ac_rfl]
  exact noIsolatedOne_shift _ _ gi

end

end OMA.R_oeis_a289194_R3_H1_R1
