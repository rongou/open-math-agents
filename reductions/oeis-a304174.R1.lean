import OMAStatements.S_oeis_a304174

namespace OMA.R_oeis_a304174_R1

open OMA.S_oeis_a304174

def H1 : Prop :=
  ∀ row tail : ℕ, T^[tail] (18*row+5) = 1 → (∀ step < tail, T^[step] (18*row+5) ≠ 1) →
    (2:ℚ)^(halvings (18*row+5) tail+1) / (3^(tail-halvings (18*row+5) tail+1) * (12*(row:ℚ)+3)) ≤
      2^61 / (3^32*993)

def H2 : Prop :=
  ∀ row tail : ℕ, T^[tail] (9*row+7) = 1 → (∀ step < tail, T^[step] (9*row+7) ≠ 1) →
    (2:ℚ)^(halvings (9*row+7) tail+2) / (3^(tail-halvings (9*row+7) tail+1) * (12*(row:ℚ)+9)) ≤
      2^61 / (3^32*993)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304174.main := by
  intro oneStep twoStep
  let FirstHit (start length : ℕ) : Prop :=
    T^[length] start = 1 ∧ ∀ step < length, T^[step] start ≠ 1

  let residue (start length : ℕ) : ℚ :=
    2 ^ halvings start length / (3 ^ (length - halvings start length) * start)

  have first_succ (start length : ℕ) :
      FirstHit start (length+1) ↔ start ≠ 1 ∧ FirstHit (T start) length := by
    dsimp only [FirstHit]
    rw [Function.iterate_succ_apply]
    constructor
    · rintro ⟨hit, earlier⟩
      refine ⟨earlier 0 (by omega), hit, fun step below => ?_⟩
      simpa only [Function.iterate_succ_apply] using earlier (step+1) (by omega)
    · rintro ⟨different, hit, earlier⟩
      refine ⟨hit, fun step below => ?_⟩
      cases step with
      | zero => exact different
      | succ index => simpa only [Function.iterate_succ_apply] using earlier index (by omega)

  have half_succ (start length : ℕ) :
      halvings start (length+1) = halvings (T start) length + if start % 2 = 0 then 1 else 0 := by
    simp only [halvings, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
      Function.iterate_zero_apply]
    rfl

  have half_le (start length : ℕ) : halvings start length ≤ length := by
    simpa [halvings] using (Finset.card_filter_le (Finset.range length) (fun step => T^[step] start % 2 = 0))

  have double_step (start : ℕ) : T (2*start) = start := by simp [T]

  have scale_data {start length : ℕ} (positive : 0 < start) (span : ℕ) (hit : FirstHit start length) :
      FirstHit (2^span*start) (length+span) ∧ halvings (2^span*start) (length+span) = halvings start length + span := by
    induction span with
    | zero => simpa using hit
    | succ span prev =>
      have pos : 0 < 2^span*start := by positivity
      rw [show 2^(span+1)*start = 2*(2^span*start) by rw [pow_succ]; ring, Nat.add_succ,
        first_succ, half_succ, double_step, prev.2]
      exact ⟨⟨by omega, prev.1⟩, by simp [Nat.add_assoc]⟩

  have split_scale {start : ℕ} (positive : 0 < start) (span length : ℕ)
      (first : FirstHit (2^span*start) length) :
      ∃ tail, length = tail+span ∧ FirstHit start tail := by
    induction span generalizing length with
    | zero => exact ⟨length, by simp, by simpa using first⟩
    | succ span prev =>
      have pos : 0 < 2^span*start := by positivity
      rw [show 2^(span+1)*start = 2*(2^span*start) by rw [pow_succ]; ring] at first
      cases length with
      | zero => have bad : 2*(2^span*start) = 1 := first.1; omega
      | succ length =>
        rw [first_succ, double_step] at first
        obtain ⟨tail, eqn, hit⟩ := prev length first.2
        exact ⟨tail, by omega, hit⟩

  have packet_tail {leaf next span length : ℕ} (odd : leaf%2=1) (large : 1 < leaf)
      (positive : 0 < next) (edge : 3*leaf+1=2^span*next) (first : FirstHit leaf length) :
      ∃ tail, length = tail+span+1 ∧ FirstHit next tail ∧ halvings leaf length = halvings next tail+span := by
    have jump : T leaf = 2^span*next := by simpa [T, odd] using edge
    cases length with
    | zero => have bad : leaf = 1 := first.1; omega
    | succ length =>
      rw [first_succ, jump] at first
      obtain ⟨tail, rfl, hit⟩ := split_scale positive span length first.2
      obtain ⟨_, counts⟩ := scale_data positive span hit
      exact ⟨tail, rfl, hit, by simp [half_succ, jump, odd, counts]⟩

  have even_residue {core : ℕ} (positive : 0 < core) (tail : ℕ) :
      residue (2*core) (tail+1) = residue core tail := by
    have posQ : 0 < (core:ℚ) := by exact_mod_cast positive
    have count : halvings (2*core) (tail+1) = halvings core tail+1 := by simp [half_succ, double_step]
    simp only [residue, count, Nat.add_sub_add_right, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    <;> ring

  have inverse_leaf {start : ℕ} (positive : 0 < start) (unit : start % 3 ≠ 0) :
      ∃ span leaf : ℕ, 1 ≤ span ∧ span ≤ 6 ∧ 1 < leaf ∧ leaf % 2 = 1 ∧ leaf % 3 = 0 ∧
        3*leaf+1 = 2^span*start := by
    have classes : start%9=1 ∨ start%9=2 ∨ start%9=4 ∨ start%9=5 ∨ start%9=7 ∨ start%9=8 := by omega
    rcases classes with residueClass | residueClass | residueClass | residueClass | residueClass | residueClass
    · refine ⟨6, (64*start-1)/3, ?_⟩; norm_num; omega
    · refine ⟨5, (32*start-1)/3, ?_⟩; norm_num; omega
    · refine ⟨4, (16*start-1)/3, ?_⟩; norm_num; omega
    · refine ⟨1, (2*start-1)/3, ?_⟩; norm_num; omega
    · refine ⟨2, (4*start-1)/3, ?_⟩; norm_num; omega
    · refine ⟨3, (8*start-1)/3, ?_⟩; norm_num; omega

  have strict_leaf {start length : ℕ} (positive : 0 < start) (unit : start%3 ≠ 0)
      (hit : FirstHit start length) : ∃ leaf span : ℕ, leaf%2=1 ∧ leaf%3=0 ∧ 1 ≤ span ∧ span ≤ 6 ∧
        FirstHit leaf (length+span+1) ∧ residue start length < residue leaf (length+span+1) := by
    obtain ⟨span, leaf, lo, hi, large, odd, multiple, edge⟩ := inverse_leaf positive unit
    have scaled := scale_data positive span hit
    have jump : T leaf = 2^span*start := by simpa [T, odd] using edge
    have leafHit : FirstHit leaf (length+span+1) := (first_succ _ _).2 ⟨by omega, by simpa [jump] using scaled.1⟩
    refine ⟨leaf, span, odd, multiple, lo, hi, leafHit, ?_⟩
    have counts : halvings leaf (length+span+1) = halvings start length+span := by simp [half_succ, jump, odd, scaled.2]
    have inRange := half_le start length
    have edgeQ : (3:ℚ)*leaf+1 = 2^span*start := by exact_mod_cast edge
    have startQ : 0 < (start:ℚ) := by exact_mod_cast positive
    have leafQ : 0 < (leaf:ℚ) := by exact_mod_cast (show 0 < leaf by omega)
    dsimp only [residue]
    rw [counts, show length+span+1-(halvings start length+span) = (length-halvings start length)+1 by omega,
        pow_succ, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ((2:ℚ)^halvings start length * 3^(length-halvings start length)) * (3*leaf) := by ring
      _ < ((2:ℚ)^halvings start length * 3^(length-halvings start length)) * (2^span*start) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        linarith only [edgeQ]
      _ = _ := by ring
  have leafBound (leaf length : ℕ) (odd : leaf%2=1) (multiple : leaf%3=0) (first : FirstHit leaf length) :
      residue leaf length ≤ 2^61 / (3^32*993) := by
    let row := leaf/12
    have large : 1 < leaf := by omega
    have casesLeaf : leaf=12*row+3 ∨ leaf=12*row+9 := by dsimp [row]; omega
    rcases casesLeaf with shape | shape
    · have edge : 3*leaf+1=2^1*(18*row+5) := by rw [shape]; ring
      obtain ⟨tail, rfl, passed, count⟩ := packet_tail odd large (by omega : 0 < 18*row+5) edge first
      have inside := half_le (18*row+5) tail
      dsimp only [residue]
      rw [count, show tail+1+1-(halvings (18*row+5) tail+1) = tail-halvings (18*row+5) tail+1 by omega]
      have value : (leaf:ℚ)=12*(row:ℚ)+3 := by exact_mod_cast shape
      rw [value]
      exact oneStep row tail passed.1 passed.2
    · have edge : 3*leaf+1=2^2*(9*row+7) := by rw [shape]; ring
      obtain ⟨tail, rfl, passed, count⟩ := packet_tail odd large (by omega : 0 < 9*row+7) edge first
      have inside := half_le (9*row+7) tail
      dsimp only [residue]
      rw [count, show tail+2+1-(halvings (9*row+7) tail+2) = tail-halvings (9*row+7) tail+1 by omega]
      have value : (leaf:ℚ)=12*(row:ℚ)+9 := by exact_mod_cast shape
      rw [value]
      exact twoStep row tail passed.1 passed.2
  intro start length positive hit earlier
  change residue start length ≤ 2^61 / (3^32*993)
  have first : FirstHit start length := ⟨hit, earlier⟩
  clear hit earlier
  induction length generalizing start with
  | zero =>
    have single : start=1 := first.1
    subst start
    norm_num [residue, halvings]
  | succ length prev =>
    by_cases unit : start%3 ≠ 0
    · obtain ⟨leaf, span, odd, multiple, _, _, leafHit, larger⟩ := strict_leaf positive unit first
      exact larger.le.trans (leafBound leaf _ odd multiple leafHit)
    · by_cases odd : start%2=1
      · exact leafBound start _ odd (by omega) first
      · let core := start/2
        have doubled : start=2*core := by dsimp [core]; omega
        have valid : 0 < core := by omega
        have link : T start=core := by rw [doubled, double_step]
        have nextHit := ((first_succ start length).1 first).2
        rw [link] at nextHit
        rw [doubled, even_residue valid length]
        exact prev core valid nextHit

end OMA.R_oeis_a304174_R1
