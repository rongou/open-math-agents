import OMAStatements.S_oeis_a288139

/-!
# A288139 is a permutation of the positive integers

The lower estimate uses expansion by sparse sums of powers of two.
The upper estimate propagates a missing value to forbidden residues,
then controls residue counts by a cascade of recurrences.
-/

/- Statement -/
section
namespace OMA.S_oeis_a288139

def Goal : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

end OMA.S_oeis_a288139
end

/- Basic -/
section
namespace A288139
open OMA.S_oeis_a288139 Finset

/-- Only properties used of the infinite greedy walk. -/
structure Walk where
  V : Set ℕ
  f : ℕ → ℕ
  inf : V.Infinite
  pos : ∀ {x}, x ∈ V → 0 < x
  fmem : ∀ {x}, x ∈ V → f x ∈ V
  inj : Set.InjOn f V
  valid : ∀ {x}, x ∈ V → wt (x + f x) ≤ 4
  greedy : ∀ {x y}, x ∈ V → 0 < y → y ≤ f x → wt (x+y) ≤ 4 → y ∈ V

def ExpBound (u : ℕ → ℝ) (b : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k, u k ≤ C * b ^ k

namespace Walk

variable (W : Walk)

theorem fpos {x : ℕ} (hx : x ∈ W.V) : 0 < W.f x := W.pos (W.fmem hx)

open scoped Classical in
noncomputable def pref (N : ℕ) : Finset ℕ := (Finset.range N).filter (· ∈ W.V)

@[simp] theorem mem_pref {x N : ℕ} : x ∈ W.pref N ↔ x < N ∧ x ∈ W.V := by
  classical
  simp [pref]

theorem pref_mono {M N : ℕ} (h : M ≤ N) : W.pref M ⊆ W.pref N := by
  intro x hx
  rw [mem_pref] at hx ⊢
  exact ⟨hx.1.trans_le h, hx.2⟩

noncomputable def count (k : ℕ) : ℝ := (W.pref (2^k)).card

end Walk
end A288139
end

/- Weight -/
section
namespace A288139

open OMA.S_oeis_a288139

theorem wt_zero : wt 0 = 0 := by simp [wt]

theorem wt_one : wt 1 = 1 := by simp [wt]

theorem wt_div_two (x : ℕ) : wt x = x % 2 + wt (x / 2) := by
  by_cases h : 0 < x
  · unfold wt
    rw [Nat.digits_def' (by decide : 1 < 2) h, List.sum_cons]
  · simp [show x = 0 by omega]

theorem wt_pos {x : ℕ} (hx : 0 < x) : 0 < wt x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 1
    · simp [h, wt_one]
    · rw [wt_div_two]
      have := ih (x / 2) (by omega) (by omega)
      omega

theorem wt_succ (x : ℕ) : wt (x+1) ≤ wt x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h, wt_one]
    · rw [wt_div_two (x+1), wt_div_two x]
      by_cases he : x % 2 = 0
      · rw [show (x+1)/2 = x/2 by omega]
        omega
      · rw [show (x+1)/2 = x/2+1 by omega]
        have := ih (x/2) (by omega)
        omega

theorem wt_join {x : ℕ} (y k : ℕ) (h : x < 2^k) :
    wt (y * 2^k + x) = wt y + wt x := by
  by_cases hy : 0 < y
  · have hl := (Nat.digits_length_le_iff (b := 2) (k := k) (by decide) x).mpr h
    have hd := Nat.digits_append_zeroes_append_digits (b := 2) (n := x)
      (k := k - (Nat.digits 2 x).length) (by decide) hy
    rw [Nat.add_sub_of_le hl, Nat.mul_comm, Nat.add_comm x] at hd
    unfold wt
    rw [← hd]
    simp [add_comm]
  · simp [show y = 0 by omega, wt_zero]

theorem wt_pow (k : ℕ) : wt (2^k) = 1 := by
  simpa [wt_zero, wt_one] using wt_join (x := 0) 1 k (by positivity)

theorem wt_add_pow (x k : ℕ) : wt (x + 2^k) ≤ wt x + 1 := by
  have h := Nat.mod_lt x (by positivity : 0 < 2^k)
  have he := Nat.div_add_mod x (2^k)
  rw [Nat.mul_comm] at he
  have hh := wt_join (x / 2^k) k h
  rw [he] at hh
  have hh' := wt_join (x / 2^k + 1) k h
  rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, he] at hh'
  have := wt_succ (x / 2^k)
  omega

end A288139
end

/- OfficialBridge -/
section
/-! Bridge from the greedy list in the registered statement to Walk.
The large-power witness is the same one used in the public
oeis-a288139.R1 reduction by @zangetsu787. No reduction theorem is used. -/

namespace A288139
open OMA.S_oeis_a288139

namespace Sequence

noncomputable def valAt (i : ℕ) := (terms i).headD 0

theorem valAt_succ (i : ℕ) : valAt (i+1) = next (terms i) := by
  simp [valAt, terms]

theorem length_terms (i : ℕ) : (terms i).length = i+1 := by
  induction i with
  | zero => simp [terms]
  | succ i ih => simp [terms, ih]

theorem a_eq (i : ℕ) : a (i+1) = valAt i := by
  rw [a, if_neg (by omega), Nat.add_sub_cancel]
  cases i with
  | zero => simp [terms, valAt]
  | succ j =>
      rw [valAt_succ, terms, List.reverse_cons, List.getD_append_right]
      · simp [length_terms]
      · simp [length_terms]

theorem in_terms {i x : ℕ} : x ∈ terms i ↔ ∃ j, j ≤ i ∧ valAt j = x := by
  induction i with
  | zero => simp [valAt, terms, eq_comm]
  | succ i ih =>
      rw [terms, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, h⟩)
        · exact ⟨i+1, le_rfl, valAt_succ i⟩
        · exact ⟨j, by omega, h⟩
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with rfl | lt
        · exact .inl (valAt_succ i)
        · exact .inr ⟨j, by omega, rfl⟩

theorem chosen (i : ℕ) :
    0 < valAt (i+1) ∧ valAt (i+1) ∉ terms i ∧ wt (valAt i + valAt (i+1)) ≤ 4 := by
  rw [valAt_succ]
  let M := valAt i + (terms i).sum
  have h : valAt i + (terms i).sum < 2^M := Nat.lt_two_pow_self
  have h' : valAt i ≤ 2^M := by omega
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧ wt (valAt i + m) ≤ 4})
    ⟨2^M - valAt i, by omega, fun hx => by
      have := List.le_sum_of_mem hx
      omega, by rw [Nat.add_sub_of_le h', wt_pow]; decide⟩

theorem pos (i : ℕ) : 0 < valAt i := by
  cases i with
  | zero => simp [valAt, terms]
  | succ i => exact (chosen i).1

theorem ne_of_lt {i j : ℕ} (h : i < j) : valAt i ≠ valAt j := by
  cases j with
  | zero => omega
  | succ j => exact fun he => (chosen j).2.1 (in_terms.mpr ⟨i, by omega, he⟩)

theorem injective : Function.Injective valAt := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt h e).elim
  · exact h
  · exact (ne_of_lt h e.symm).elim

noncomputable def successor (x : ℕ) := valAt (Function.invFun valAt x + 1)

theorem successor_eq (i : ℕ) : successor (valAt i) = valAt (i+1) := by
  rw [successor, Function.leftInverse_invFun injective i]

noncomputable def walk : Walk where
  V := Set.range valAt
  f := successor
  inf := Set.infinite_range_of_injective injective
  pos := by
    rintro _ ⟨i, rfl⟩
    exact pos i
  fmem := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i+1, (successor_eq i).symm⟩
  inj := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [successor_eq, successor_eq] at h
    exact congrArg valAt (Nat.succ.inj (injective h))
  valid := by
    rintro _ ⟨i, rfl⟩
    rw [successor_eq]
    exact (chosen i).2.2
  greedy := by
    rintro _ y ⟨i, rfl⟩ hp hy hw
    by_cases he : y ∈ terms i
    · obtain ⟨j, _, hj⟩ := in_terms.mp he
      exact ⟨j, hj⟩
    · rw [successor_eq] at hy
      refine ⟨i+1, le_antisymm ?_ hy⟩
      rw [valAt_succ]
      exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧ wt (valAt i + m) ≤ 4})
        (m := y) ⟨hp, he, hw⟩

end Sequence

theorem of_universal (h : ∀ W : Walk, ∀ m : ℕ, 0 < m → m ∈ W.V) : Goal := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact (Nat.not_succ_le_zero _ hi).elim
    · rw [Sequence.a_eq]
      exact Sequence.pos i
  · rintro (_ | i) hi (_ | j) hj he
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hj).elim
    · rw [Sequence.a_eq, Sequence.a_eq] at he
      exact congrArg Nat.succ (Sequence.injective he)
  · intro m hm
    obtain ⟨i, hi⟩ := h Sequence.walk m hm
    exact ⟨i+1, Nat.succ_pos i, (Sequence.a_eq i).trans hi⟩

end A288139
end

/- Nearest -/
section
namespace A288139.Upper

open OMA.S_oeis_a288139

noncomputable def T (j x : ℕ) : ℕ := sInf {q : ℕ | 0 < q ∧ wt (x+q) ≤ j}

theorem T_le {j x q : ℕ} (hq : 0 < q) (h : wt (x+q) ≤ j) : T j x ≤ q :=
  Nat.sInf_le (s := {q : ℕ | 0 < q ∧ wt (x+q) ≤ j}) ⟨hq,h⟩

theorem T_spec {j : ℕ} (hj : 0 < j) (x : ℕ) : 0 < T j x ∧ wt (x + T j x) ≤ j := by
  have hx : x < 2^x := Nat.lt_two_pow_self
  apply Nat.sInf_mem (s := {q : ℕ | 0 < q ∧ wt (x+q) ≤ j})
  exact ⟨2^x-x, by omega, by rw [Nat.add_sub_of_le hx.le, wt_pow]; omega⟩

theorem T_mem {W : Walk} {x : ℕ} (hx : x ∈ W.V) : T 4 x ∈ W.V :=
  W.greedy hx (T_spec (by decide : 0 < 4) _).1 (T_le (W.fpos hx) (W.valid hx))
    (T_spec (by decide : 0 < 4) _).2

theorem T_to_pow {x j k : ℕ} (hj : 0 < j) (h : x < 2^k) : x+T j x ≤ 2^k := by
  have ht : T j x ≤ 2^k - x := T_le (by omega) (by
    rw [Nat.add_sub_of_le h.le, wt_pow]
    omega)
  omega

theorem T_le_self {x : ℕ} (hx : 0 < x) : T 4 x ≤ x := by
  have hl := Nat.pow_log_le_self 2 hx.ne'
  have hu := T_to_pow (by decide : 0 < 4) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)
  rw [pow_succ] at hu
  omega

theorem wt_split {k x : ℕ} (hx : x < 2^k) : wt (2^k + x) = 1 + wt x := by
  simpa [wt_one] using wt_join 1 k hx

theorem T_split_one {k x : ℕ} (hx : x < 2^k) : T 1 (2^k+x) = 2^k - x := by
  apply le_antisymm
  · exact T_le (by omega) (by
      rw [show 2^k+x+(2^k-x) = 2^(k+1) by rw [pow_succ]; omega, wt_pow])
  · by_contra! h
    have ht := T_spec (by decide : 0 < 1) (2^k+x)
    rw [add_assoc, wt_split (k := k) (by omega)] at ht
    have := wt_pos (show 0 < x+T 1 (2^k+x) by omega)
    omega

theorem T_split {k x j : ℕ} (hj : 0 < j) (hx : x < 2^k) :
    T (j+1) (2^k+x) = T j x := by
  apply le_antisymm
  · apply T_le (T_spec hj x).1
    rw [add_assoc]
    rcases (T_to_pow hj hx).eq_or_lt with he|hl
    · rw [he, show 2^k+2^k = 2^(k+1) by rw [pow_succ]; omega, wt_pow]
      omega
    · rw [wt_split hl]
      have := (T_spec hj x).2
      omega
  · by_contra! h
    have ht := T_spec (show 0 < j+1 by omega) (2^k+x)
    have hn := T_to_pow hj hx
    rw [add_assoc, wt_split (k := k) (by omega)] at ht
    have := T_le (x := x) (j := j) ht.1 (by omega)
    omega

theorem T_cap (i k x : ℕ) (hx : x < 2^(k+i+1)) : T (i+1) x ≤ 2^k := by
  induction i generalizing x with
  | zero =>
    simp only [add_zero, zero_add, pow_succ] at hx ⊢
    by_cases h : x < 2^k
    · have := T_to_pow (j := 1) (by decide) h
      omega
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [T_split_one (k := k) (by omega)]
    omega
  | succ i ih =>
    rw [pow_succ, Nat.add_succ] at hx
    by_cases h : x < 2^(k+i+1)
    · exact (T_le (x := x) (j := (i+1)+1) (T_spec (by omega : 0 < i+1) x).1
        (Nat.le_succ_of_le (T_spec (by omega : 0 < i+1) x).2)).trans (ih x h)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hy : y < 2^(k+i+1) := by omega
    rw [T_split (j := i+1) (by omega) hy]
    exact ih y hy

theorem wt_quot (x b : ℕ) : wt (x / 2^b) + wt (x % 2^b) = wt x := by
  have he := wt_join (x / 2^b) b (Nat.mod_lt x (by positivity))
  rw [Nat.mul_comm, Nat.div_add_mod] at he
  exact he.symm

theorem forced_residue {x y b : ℕ} (hy : 2^b ≤ y) (h : y ≤ T 3 x)
    (hv : wt (x+y) ≤ 4) :
    ((y : ℕ) : ZMod (2^b)) = -(x : ZMod (2^b)) := by
  suffices ((x+y : ℕ) : ZMod (2^b)) = 0 by
    rw [Nat.cast_add] at this
    exact (neg_eq_of_add_eq_zero_right this).symm
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_contra hz
  have hq := wt_quot (x+y) b
  have hw := wt_pos (Nat.pos_of_ne_zero hz)
  have hlt := Nat.mod_lt (x+y) (by positivity : 0 < 2^b)
  have he := Nat.div_add_mod (x+y) (2^b)
  have hm : x+(y-(x+y)%2^b) = 2^b * ((x+y)/2^b) := by omega
  have hn := wt_join (x := 0) ((x+y)/2^b) b (by positivity)
  rw [Nat.mul_comm, add_zero, wt_zero, add_zero] at hn
  have ht : T 3 x ≤ y-(x+y)%2^b := T_le (by omega) (by rw [hm, hn]; omega)
  omega

end A288139.Upper
end

/- Cascade -/
section
namespace A288139.Upper

open Finset

noncomputable def rate : ℝ := 169/100

theorem rate_gt_one : 1 < rate := by norm_num [rate]

theorem rate_pow (k : ℕ) : 1 ≤ rate^k := one_le_pow₀ rate_gt_one.le

theorem cascade_bound {U : ℕ → ℕ → ℝ} {b : ℕ}
    (hs : ∀ j k, b ≤ k → U (j+1) (k+1) ≤ U (j+1) k + U j k)
    (h0 : ∃ D : ℝ, 0 < D ∧ ∀ k, U 0 (k+3) ≤ U 4 k + D * rate^(k+3)) :
    ∀ j, j ≤ 4 → ExpBound (U j) rate := by
  obtain ⟨D, hD, hd⟩ := h0
  let S := range 5 ×ˢ range (b+4)
  obtain ⟨p, _, hp⟩ := S.exists_max_image (fun p => U p.1 p.2)
    ⟨(0,0), by simp [S]⟩
  let C := max (20 * D) (U p.1 p.2)
  have hdc : 20 * D ≤ C := le_max_left _ _
  have hC : 0 < C := by linarith
  have sb : ∀ k j, j ≤ 4 → U j k ≤ C * (100/69)^j * rate^k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      by_cases hk : k < b+4
      · have hpk := hp (j,k) (by simp [S, hk]; omega)
        have hle : U j k ≤ C := hpk.trans (le_max_right _ _)
        exact hle.trans ((le_mul_of_one_le_right hC.le
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 100/69) (n := j))).trans
          (le_mul_of_one_le_right (by positivity) (rate_pow k)))
      cases j with
      | zero =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
        refine (hd k).trans ?_
        rw [pow_zero, mul_one, pow_add]
        have h4 := ih k (by omega) 4 (by omega)
        have hdc' := mul_le_mul_of_nonneg_right hdc (show 0 ≤ rate^k by linarith [rate_pow k])
        have hn := mul_nonneg hD.le (show 0 ≤ rate^k by linarith [rate_pow k])
        generalize rate^k = v at *
        norm_num [rate] at *
        linarith
      | succ j =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        apply (hs j k (by omega)).trans
        apply (add_le_add (ih k (by omega) (j+1) hj) (ih k (by omega) j (by omega))).trans
        rw [pow_succ, pow_succ rate]
        unfold rate
        exact le_of_eq (by ring)
  exact fun j hj => ⟨C*(100/69)^j, by positivity, fun k => sb k j hj⟩

theorem cascade_simple {U : ℕ → ℕ → ℝ} {b : ℕ}
    (hs : ∀ j k, b ≤ k → U (j+1) (k+1) ≤ U (j+1) k + U j k)
    (hn : ∀ k, 0 ≤ U 4 k) (h0 : ExpBound (U 0) rate) :
    ∀ j, j ≤ 4 → ExpBound (U j) rate := by
  obtain ⟨D, hD, hd⟩ := h0
  exact cascade_bound hs ⟨D,hD,fun k => (hd _).trans (le_add_of_nonneg_left (hn k))⟩

end A288139.Upper
end

/- Profile -/
section
namespace A288139.Upper

open OMA.S_oeis_a288139 Finset

variable {b : ℕ}

open scoped Classical in
noncomputable def slice (V : Set ℕ) (a : ZMod (2^b)) (k : ℕ) : Finset ℕ :=
  (range (2^k)).filter (fun x => (x : ZMod (2^b)) = a ∧ x ∈ V)

theorem mem_slice {V : Set ℕ} {a : ZMod (2^b)} {k x : ℕ} :
    x ∈ slice V a k ↔ x < 2^k ∧ (x : ZMod (2^b)) = a ∧ x ∈ V := by
  classical
  simp [slice]

noncomputable def profile (V : Set ℕ) (a : ZMod (2^b)) : ℕ → ℕ → ℝ
  | 0, k => ((slice V (-a) k).card : ℝ) + 1
  | j+1, k => ((slice {x | T (j+1) x ∈ V} a k).card : ℝ)

theorem profile_nonneg (V : Set ℕ) (a : ZMod (2^b)) (j k : ℕ) :
    0 ≤ profile V a j k := by
  cases j <;> simp only [profile] <;> positivity

theorem slice_le (W : Walk) (a : ZMod (2^b)) (k : ℕ) :
    ((slice W.V a k).card : ℝ) ≤ profile W.V a 4 k := by
  rw [profile, Nat.cast_le]
  apply card_le_card
  intro x hx
  obtain ⟨h,h',hv⟩ := mem_slice.mp hx
  exact mem_slice.mpr ⟨h,h',T_mem hv⟩

theorem slice_step (V : Set ℕ) (a : ZMod (2^b)) (k : ℕ) :
    (slice V a (k+1)).card ≤
    (slice V a k).card + ((slice V a (k+1)).filter fun x => ¬x < 2^k).card := by
  refine (card_filter_add_card_filter_not (s := slice V a (k+1)) (fun x => x < 2^k)).symm.le.trans ?_
  refine Nat.add_le_add_right (card_le_card ?_) _
  intro x hx
  obtain ⟨h,hl⟩ := mem_filter.mp hx
  exact mem_slice.mpr ⟨hl, (mem_slice.mp h).2⟩

theorem profile_step (V : Set ℕ) (a : ZMod (2^b)) (j k : ℕ) (hk : b ≤ k) :
    profile V a (j+1) (k+1) ≤ profile V a (j+1) k + profile V a j k := by
  rw [profile, profile]
  have he : ((2^k : ℕ) : ZMod (2^b)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 hk)
  let S := (slice {x | T (j+1) x ∈ V} a (k+1)).filter (fun x => ¬x < 2^k)
  have hS : ∀ x ∈ S, ∃ y : ℕ, x = 2^k+y ∧ y < 2^k ∧ (y : ZMod (2^b)) = a ∧
      T (j+1) (2^k+y) ∈ V := by
    intro x hs
    obtain ⟨h,hl⟩ := mem_filter.mp hs
    obtain ⟨hu,ha,hv⟩ := mem_slice.mp h
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [pow_succ] at hu
    rw [Nat.cast_add, he, zero_add] at ha
    exact ⟨y,rfl,by omega,ha,hv⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr (slice_step _ _ _)).trans ?_
  rw [Nat.cast_add]
  apply add_le_add le_rfl
  change (S.card : ℝ) ≤ _
  cases j with
  | zero =>
    rw [profile, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
    apply le_trans _ (card_insert_le (2^k) (slice V (-a) k))
    apply card_le_card_of_injOn (fun x => 2^k - (x-2^k))
    · intro x hx
      obtain ⟨y,rfl,hy,ha,hv⟩ := hS x hx
      rw [zero_add, T_split_one hy] at hv
      simp only [mem_coe, mem_insert, Nat.add_sub_cancel_left]
      by_cases h : y = 0
      · exact .inl (by omega)
      · refine .inr (mem_slice.mpr ⟨by omega,?_,hv⟩)
        rw [Nat.cast_sub hy.le, he, ha, zero_sub]
    · intro x hx z hz h
      obtain ⟨y,rfl,hy,_⟩ := hS x hx
      obtain ⟨w,rfl,hw,_⟩ := hS z hz
      dsimp at h
      omega
  | succ j =>
    rw [profile, Nat.cast_le]
    apply card_le_card_of_injOn (fun x => x-2^k)
    · intro x hx
      obtain ⟨y,rfl,hy,ha,hv⟩ := hS x hx
      rw [T_split (j := j+1) (by omega) hy] at hv
      simp only [mem_coe, Nat.add_sub_cancel_left]
      exact mem_slice.mpr ⟨hy,ha,hv⟩
    · intro x hx z hz h
      obtain ⟨y,rfl,_⟩ := hS x hx
      obtain ⟨w,rfl,_⟩ := hS z hz
      dsimp at h
      omega

def Small (W : Walk) (a : ZMod (2^b)) : Prop :=
  ExpBound (fun k => ((slice W.V a k).card : ℝ)) rate

theorem small_shift {W : Walk} {a : ZMod (2^b)} (hs : Small W (1-a)) :
    ExpBound (profile {x | x+1 ∈ W.V} a 3) rate := by
  apply cascade_simple (profile_step _ a) (profile_nonneg _ a 4) _ 3 (by decide)
  obtain ⟨D,hD,hd⟩ := hs
  refine ⟨D*rate+1, by have := rate_gt_one; positivity, fun k => ?_⟩
  have hl : (slice {x | x+1 ∈ W.V} (-a) k).card ≤ (slice W.V (1-a) (k+1)).card := by
    apply card_le_card_of_injOn (fun x => x+1)
    · intro x hx
      obtain ⟨h,ha,hv⟩ := mem_slice.mp hx
      dsimp
      refine mem_slice.mpr ⟨by rw [pow_succ]; omega, ?_, hv⟩
      rw [Nat.cast_add, Nat.cast_one, ha, add_comm, sub_eq_add_neg]
    · intro x _ y _ h
      dsimp at h
      omega
  rw [profile]
  have hdk := hd (k+1)
  rw [pow_succ] at hdk
  have hlt := (Nat.cast_le (α := ℝ)).mpr hl
  linarith [rate_pow k]

end A288139.Upper
end

/- Absent -/
section
namespace A288139.Upper

open OMA.S_oeis_a288139

/-- A whole open block with four or more ones in its block index
is reflected to a single earlier block. -/
theorem T_block {h b i : ℕ} (hh : 4 ≤ wt h) (hi : 0 < i) (hi' : i < 2^b) :
    T 4 (h * 2^b + i) = T 4 h * 2^b - i := by
  have hb : 0 < 2^b := by positivity
  have ht := T_spec (by decide : 0 < 4) h
  have hs := T_spec (by decide : 0 < 4) (h * 2^b + i)
  have hl : 2^b ≤ T 4 h * 2^b := by
    simpa using Nat.mul_le_mul_right (2^b) ht.1
  apply le_antisymm
  · apply T_le (by omega)
    have hu := wt_join (x := 0) (h+T 4 h) b hb
    rw [add_zero, wt_zero, add_zero] at hu
    rw [show h*2^b+i+(T 4 h*2^b-i)=(h+T 4 h)*2^b by rw [add_mul]; omega, hu]
    exact ht.2
  · let N := h*2^b + i + T 4 (h*2^b + i)
    have hn : h*2^b < N := by unfold N; omega
    have hw : wt (N/2^b) + wt (N%2^b) ≤ 4 := (wt_quot N b).trans_le hs.2
    have hl' := (Nat.le_div_iff_mul_le hb).mpr hn.le
    have hd : h < N/2^b := by
      by_contra! hc
      have he : N/2^b = h := le_antisymm hc hl'
      have hm := Nat.div_add_mod N (2^b)
      rw [he, Nat.mul_comm] at hm
      have hp := wt_pos (show 0 < N%2^b by omega)
      rw [he] at hw
      omega
    have hm : T 4 h ≤ N/2^b-h := T_le (by omega) (by
      rw [Nat.add_sub_of_le hd.le]
      omega)
    have he := (Nat.le_div_iff_mul_le hb).mp (show h + T 4 h ≤ N/2^b by omega)
    rw [add_mul] at he
    unfold N at he
    omega

theorem missing_cutoff {W : Walk} {m : ℕ} (hm : 0 < m) (hn : m ∉ W.V) :
    ∃ M : ℕ, ∀ x ≥ M, wt (x+m) ≤ 4 → x ∉ W.V := by
  have hf : {x | x ∈ W.V ∧ W.f x < m}.Finite :=
    Set.Finite.of_injOn (f := W.f) (fun _ h => h.2)
      (W.inj.mono (fun _ h => h.1)) (Set.finite_Iio m)
  obtain ⟨a,ha⟩ := hf.bddAbove
  refine ⟨a+1,fun x hx hw hv => ?_⟩
  have hl : W.f x < m := lt_of_not_ge fun h => hn (W.greedy hv hm h hw)
  exact (Nat.not_succ_le_self a) (hx.trans (ha (show x ∈ {t | t ∈ W.V ∧ W.f t < m} from ⟨hv,hl⟩)))

theorem missing_block {W : Walk} {m : ℕ} (hm : 0 < m) (hn : m ∉ W.V) :
    ∃ b : ℕ, m < 2^b ∧ ∀ h : ℕ,
      h * 2^b + m ∉ W.V ∧ (h+1)*2^b - m ∉ W.V := by
  obtain ⟨M,hM⟩ := missing_cutoff hm hn
  let t := M+m
  have ht : M+m < 2^t := Nat.lt_two_pow_self
  have hp : 2^t - m ∉ W.V := hM _ (by omega) (by
    rw [Nat.sub_add_cancel (by omega : m ≤ 2^t), wt_pow]
    omega)
  obtain ⟨N,hN⟩ := missing_cutoff (by omega : 0 < 2^t-m) hp
  let b := M+N+m
  have hb : M+N+m < 2^b := Nat.lt_two_pow_self
  refine ⟨b,by omega,?_⟩
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases hw : wt h ≤ 3
    · have hr : (h+1)*2^b-m ∉ W.V := by
        have hl : 2^b ≤ (h+1)*2^b := by rw [Nat.succ_mul]; omega
        apply hM _ (by omega)
        rw [Nat.sub_add_cancel (by omega : m ≤ (h+1)*2^b)]
        have hj := wt_join (x := 0) (h+1) b (by positivity)
        rw [add_zero, wt_zero, add_zero] at hj
        have := wt_succ h
        omega
      refine ⟨?_,hr⟩
      by_cases he : h = 0
      · simpa [he] using hn
      have hl : 2^b ≤ h*2^b := by
        simpa using Nat.mul_le_mul_right (2^b) (show 1 ≤ h by omega)
      apply hN _ (by omega)
      rw [add_assoc, Nat.add_sub_of_le (by omega : m ≤ 2^t)]
      have hj := wt_join (x := 0) h b (by positivity)
      rw [add_zero, wt_zero, add_zero] at hj
      have := wt_add_pow (h*2^b) t
      omega
    · have hh : 0 < h := by
        by_contra! h0
        simp [show h = 0 by omega, wt_zero] at hw
      have hp' := (T_spec (by decide : 0 < 4) h).1
      have hle := T_le_self hh
      have hi := ih (T 4 h - 1) (by omega)
      have he : (T 4 h-1)*2^b + 2^b = T 4 h*2^b := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp']
      constructor
      · intro hv
        apply hi.2
        rw [Nat.sub_add_cancel hp']
        rw [← T_block (by omega : 4 ≤ wt h) hm (by omega : m < 2^b)]
        exact T_mem hv
      · intro hv
        rw [Nat.succ_mul, Nat.add_sub_assoc (by omega : m ≤ 2^b)] at hv
        have ht' := T_mem hv
        rw [T_block (by omega : 4 ≤ wt h) (by omega : 0 < 2^b-m) (by omega : 2^b-m < 2^b)] at ht'
        rw [show T 4 h*2^b - (2^b-m) = (T 4 h-1)*2^b + m by omega] at ht'
        exact hi.1 ht'

theorem missing_class {W : Walk} {m : ℕ} (hm : 0 < m) (hn : m ∉ W.V) :
    ∃ b : ℕ, ∀ x ∈ W.V, (x : ZMod (2^b)) ≠ (m : ZMod (2^b)) := by
  obtain ⟨b,hb,hh⟩ := missing_block hm hn
  refine ⟨b,fun x hx he => ?_⟩
  have hr : x % 2^b = m % 2^b := (ZMod.natCast_eq_natCast_iff x m (2^b)).mp he
  rw [Nat.mod_eq_of_lt hb] at hr
  apply (hh (x / 2^b)).1
  rwa [← hr, Nat.mul_comm, Nat.div_add_mod]

end A288139.Upper
end

/- Upper -/
section
namespace A288139

open OMA.S_oeis_a288139 Finset

namespace Upper

variable {b : ℕ}

/-- A successor no larger than the nearest three-bit candidate is
either tiny or in the reflected residue class at a three-bit smaller scale.
A larger successor certifies the shifted candidate at the adjacent class. -/
theorem boundary (W : Walk) (a : ZMod (2^b)) (k : ℕ) :
    profile W.V (-a) 0 (k+3) ≤ profile W.V (-a) 4 k +
      (2^b + 2 + profile {x | x+1 ∈ W.V} a 3 (k+3)) := by
  let A := slice W.V a (k+3)
  let P := fun x => W.f x ≤ T 3 x
  have hl : (A.filter P).card ≤ 2^b + ((slice W.V (-a) k).card + 1) := by
    let F := insert (2^k) (slice W.V (-a) k)
    have h1 : (A.filter P).card ≤ (range (2^b) ∪ F).card := by
      apply card_le_card_of_injOn W.f
      · intro x hx
        obtain ⟨hx,hf⟩ := mem_filter.mp hx
        obtain ⟨h,ha,hv⟩ := mem_slice.mp hx
        have hcap := hf.trans (T_cap 2 k x (by simpa [show k+2+1 = k+3 by omega] using h))
        rw [mem_coe, mem_union, mem_range]
        by_cases hb : W.f x < 2^b
        · exact .inl hb
        right
        rcases hcap.eq_or_lt with he|he
        · exact mem_insert.mpr (.inl he)
        · have hr := forced_residue (le_of_not_gt hb) hf (W.valid hv)
          rw [ha] at hr
          exact mem_insert.mpr (.inr (mem_slice.mpr ⟨he,hr,W.fmem hv⟩))
      · intro x hx y hy he
        exact W.inj (mem_slice.mp (mem_filter.mp hx).1).2.2
          (mem_slice.mp (mem_filter.mp hy).1).2.2 he
    refine (h1.trans (card_union_le _ _)).trans ?_
    rw [card_range]
    exact Nat.add_le_add_left (card_insert_le _ _) _
  have hu : (A.filter (fun x => ¬P x)).card ≤
      (slice {x | T 3 x + 1 ∈ W.V} a (k+3)).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hh,hf⟩ := mem_filter.mp hx
    obtain ⟨h,ha,hv⟩ := mem_slice.mp hh
    refine mem_slice.mpr ⟨h,ha,W.greedy hv (Nat.succ_pos _) (Nat.lt_of_not_ge hf) ?_⟩
    rw [← add_assoc]
    have := wt_succ (x + T 3 x)
    have := (T_spec (by decide : 0 < 3) x).2
    omega
  have hn := Nat.add_le_add hl hu
  rw [card_filter_add_card_filter_not] at hn
  have he := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at he
  rw [profile, neg_neg]
  change ((slice W.V a (k+3)).card : ℝ) + 1 ≤ profile W.V (-a) 4 k +
    (2^b+2+((slice {x | T 3 x+1 ∈ W.V} a (k+3)).card : ℝ))
  unfold A at he
  linarith [slice_le W (-a) k]

theorem small_step {W : Walk} {a : ZMod (2^b)} (hs : Small W (1-a)) :
    Small W (-a) := by
  obtain ⟨D,hD,hd⟩ := small_shift hs
  have hf : ∃ C : ℝ, 0 < C ∧ ∀ k,
      profile W.V (-a) 0 (k+3) ≤ profile W.V (-a) 4 k + C * rate^(k+3) := by
    refine ⟨2^b+2+D, by positivity, fun k => (boundary W a k).trans ?_⟩
    have ht := mul_le_mul_of_nonneg_left (rate_pow (k+3))
      (by positivity : (0 : ℝ) ≤ 2^b+2)
    linarith [hd (k+3)]
  obtain ⟨C,hC,hc⟩ := cascade_bound (profile_step W.V (-a)) hf 4 (by decide)
  exact ⟨C,hC,fun k => (slice_le W (-a) k).trans (hc k)⟩

theorem small_all {W : Walk} {m : ZMod (2^b)} (hs : Small W m) :
    ∀ a : ZMod (2^b), Small W a := by
  have ht : ∀ n : ℕ, Small W (m - (n : ZMod (2^b))) := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Nat.cast_succ]
      have hh : Small W (1 - -(m - ((n : ZMod (2^b)) + 1))) := by
        rw [show 1 - -(m - ((n : ZMod (2^b)) + 1)) = m-(n : ZMod (2^b)) by ring]
        exact ih
      simpa using small_step hh
  intro a
  simpa using ht (m-a).val

theorem sum_bound {W : Walk} (h : ∀ a : ZMod (2^b), Small W a) :
    ExpBound W.count rate := by
  unfold Small ExpBound at h
  choose C hC hc using h
  refine ⟨∑ a, C a, sum_pos (fun a _ => hC a) univ_nonempty, fun k => ?_⟩
  have ht : W.pref (2^k) ⊆ univ.biUnion (fun a : ZMod (2^b) => slice W.V a k) := by
    intro x hx
    obtain ⟨hl,hv⟩ := W.mem_pref.mp hx
    exact mem_biUnion.mpr ⟨(x : ZMod (2^b)),mem_univ _,mem_slice.mpr ⟨hl,rfl,hv⟩⟩
  have he := (Nat.cast_le (α := ℝ)).mpr ((card_le_card ht).trans card_biUnion_le)
  rw [Nat.cast_sum] at he
  rw [sum_mul]
  exact he.trans (sum_le_sum fun a _ => hc a k)

end Upper

open Upper

theorem upper (W : Walk) {m : ℕ} (hm : 0 < m) (hn : m ∉ W.V) :
    ExpBound W.count (169/100) := by
  obtain ⟨b,hb⟩ := missing_class hm hn
  apply sum_bound (b := b)
  apply small_all (m := (m : ZMod (2^b)))
  refine ⟨1,by norm_num,fun k => ?_⟩
  have he : slice W.V (m : ZMod (2^b)) k = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,ha,hv⟩ := mem_slice.mp hx
    exact hb x hv ha
  dsimp only
  rw [he,card_empty,Nat.cast_zero,one_mul]
  exact zero_le_one.trans (rate_pow k)

end A288139
end

/- Fan -/
section
open Finset
open scoped Pointwise NNRat

namespace A288139.Lower

def atoms (n : ℕ) : Finset ℤ := insert 0 ((range n).image fun i => (2:ℤ)^i)
def fan (n b : ℕ) : Finset ℤ := b • atoms n
def bits (s : Finset ℕ) : ℤ := ∑ i ∈ s, (2:ℤ)^i

theorem bits_nonneg (s : Finset ℕ) : 0 ≤ bits s :=
  sum_nonneg (fun i _ => by positivity)

theorem bits_step (s : Finset ℕ) (i : ℕ) :
    bits s = bits (s.erase i) + if i ∈ s then (2:ℤ)^i else 0 := by
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    exact (sum_erase_add s (fun j => (2:ℤ)^j) hi).symm
  · rw [if_neg hi, erase_eq_of_notMem hi, add_zero]

theorem erase_high {s : Finset ℕ} {n : ℕ} (h : s ⊆ range (n+1)) : s.erase n ⊆ range n := by
  intro i hi
  rw [mem_erase] at hi
  have := mem_range.mp (h hi.2)
  rw [mem_range]
  omega

theorem bits_lt {s : Finset ℕ} {n : ℕ} (h : s ⊆ range n) : bits s < (2:ℤ)^n := by
  induction n generalizing s with
  | zero =>
    have : s = ∅ := by simpa using h
    simp [this, bits]
  | succ n ih =>
    have h₀ := ih (erase_high h)
    rw [bits_step s n, pow_succ]
    split <;> linarith [show 0 ≤ (2:ℤ)^n by positivity]

theorem bits_inj {s t : Finset ℕ} {n : ℕ}
    (hs : s ⊆ range n) (ht : t ⊆ range n) (he : bits s = bits t) : s = t := by
  induction n generalizing s t with
  | zero =>
    have h₁ : s = ∅ := by simpa using hs
    have h₂ : t = ∅ := by simpa using ht
    exact h₁.trans h₂.symm
  | succ n ih =>
    have ls := bits_lt (erase_high hs)
    have lt := bits_lt (erase_high ht)
    have ns := bits_nonneg (s.erase n)
    have nt := bits_nonneg (t.erase n)
    rw [bits_step s n, bits_step t n] at he
    have hrec := ih (erase_high hs) (erase_high ht)
    by_cases hsn : n ∈ s <;> by_cases htn : n ∈ t <;>
      simp only [hsn, htn, if_true, if_false, add_zero] at he
    · simpa [insert_erase hsn, insert_erase htn] using
        congrArg (insert n) (hrec (by linarith))
    · linarith
    · linarith
    · simpa [erase_eq_of_notMem hsn, erase_eq_of_notMem htn] using hrec he

theorem zero_fan (n b : ℕ) : 0 ∈ fan n b := by
  have h : (0:ℤ) ∈ atoms n := mem_insert_self ..
  simpa [fan] using (nsmul_mem_nsmul (n := b) h)

theorem bits_fan {s : Finset ℕ} {n : ℕ} (hs : s ⊆ range n) : bits s ∈ fan n s.card := by
  induction s using Finset.induction_on with
  | empty => simpa [bits] using zero_fan n 0
  | @insert i s h ih =>
    rw [insert_subset_iff] at hs
    have h₁ : (2:ℤ)^i ∈ atoms n := mem_insert_of_mem (mem_image_of_mem _ hs.1)
    rw [card_insert_of_notMem h, fan, succ_nsmul]
    exact mem_add.mpr ⟨_, ih hs.2, _, h₁, by simp [bits, sum_insert h, add_comm]⟩

theorem choose_fan (n i b t : ℕ) (hi : i ≤ b*t) :
    n.choose i ≤ (t • fan n b).card := by
  rw [← card_range n]
  rw [← card_powersetCard]
  apply card_le_card_of_injOn bits
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    have hmem := bits_fan hsub
    rw [hcard] at hmem
    rw [mem_coe]
    rw [card_range, fan, ← mul_nsmul, ← Nat.add_sub_of_le hi, add_nsmul]
    exact mem_add.mpr ⟨_, hmem, _, zero_fan n _, add_zero _⟩
  · intro s hs u hu hsu
    exact bits_inj (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hu).1 hsu

theorem fan_bound {A : Finset ℤ} {n b : ℕ} {W : ℝ}
    (ha : A.Nonempty) (hW : ((A + fan n b).card:ℝ) ≤ W)
    (t i : ℕ) (hi : i ≤ b*t) :
    (n.choose i : ℝ) ≤ (W / A.card)^t * W := by
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hAB : (A.card:ℝ) ≤ ((A + fan n b).card:ℝ) := by
    norm_cast
    apply card_le_card
    intro x hx
    exact mem_add.mpr ⟨_,hx,_,zero_fan _ _,add_zero _⟩
  have h := NNRat.cast_mono (K:=ℝ) (pluennecke_ruzsa_inequality_nsmul_add ha (fan n b) t)
  push_cast at h
  calc
    (n.choose i : ℝ) ≤ ((t • fan n b).card:ℝ) := by exact_mod_cast choose_fan n i b t hi
    _ ≤ _ := h
    _ ≤ (W / A.card)^t * W := by
      have : 0 < W := lt_of_lt_of_le hA (hAB.trans hW)
      gcongr
      exact hAB.trans hW

theorem fan_bound_geometric {A : Finset ℤ} {n b : ℕ} {W q : ℝ}
    (hW : ((A + fan n b).card:ℝ) ≤ W) (hb : 0 < b) (hq : 0 < q) (hq' : q ≤ 1)
    (h : (n+1:ℝ)*W < q^b * (1+q)^n) :
    (A.card:ℝ) ≤ q^b * W := by
  have hw : 0 ≤ W := le_trans (by positivity) hW
  by_contra! ha
  have hp : 0 < (A.card:ℝ) := lt_of_le_of_lt (by positivity) ha
  have hn : A.Nonempty := card_pos.mp (by exact_mod_cast hp)
  have hr : W / (A.card:ℝ) ≤ (q^b)⁻¹ := by
    rw [div_le_iff₀ hp, le_inv_mul_iff₀ (show 0 < q^b by positivity)]
    exact ha.le
  have hch (i : ℕ) : q^b * (q^i * (n.choose i : ℝ)) ≤ W := by
    let t := i / b + 1
    have hl : i ≤ b*t := by
      have hlt := Nat.mod_lt i hb
      have hid := Nat.mod_add_div i b
      dsimp [t]
      rw [Nat.mul_add, mul_one]
      omega
    have hu : b*t ≤ b+i := by
      dsimp [t]
      rw [Nat.mul_add, mul_one, Nat.add_comm]
      exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
    have h₁ := fan_bound hn hW t i hl
    have h₂ : (W / (A.card:ℝ))^t ≤ (q^(b*t))⁻¹ := by
      rw [pow_mul, ← inv_pow]
      gcongr
    rw [← mul_assoc, ← pow_add]
    calc
      _ ≤ q^(b*t) * ((q^(b*t))⁻¹ * W) := by
        have h₃ : q^(b+i) ≤ q^(b*t) := pow_le_pow_of_le_one hq.le hq' hu
        gcongr
        exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hw)
      _ = W := by field_simp
  apply (not_le_of_gt h)
  rw [add_comm 1 q, add_pow, Finset.mul_sum]
  simp only [one_pow, mul_one]
  calc
    _ ≤ ∑ _ ∈ range (n+1), W := sum_le_sum fun i _ => hch i
    _ = (n+1:ℝ) * W := by simp

end A288139.Lower
end

/- Window -/
section
open Finset OMA.S_oeis_a288139
open scoped Pointwise

namespace A288139.Lower

theorem fan_info {d : ℤ} {n b : ℕ} (hd : d ∈ fan n b) (s : ℕ) :
    ∃ j : ℕ, d = j ∧ j+b ≤ b * 2^n ∧ wt (s+j) ≤ wt s + b := by
  induction b generalizing d with
  | zero =>
    simp [fan] at hd
    exact ⟨0, by simpa using hd, by simp, by simp⟩
  | succ b ih =>
    rw [fan, succ_nsmul, mem_add] at hd
    obtain ⟨a,ha,e,he,rfl⟩ := hd
    obtain ⟨j,rfl,hj,hw⟩ := ih ha
    rw [atoms, mem_insert] at he
    rw [Nat.succ_mul]
    rcases he with rfl | he
    · have : 0 < 2^n := by positivity
      exact ⟨j, by simp, by omega, by omega⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hp : (2:ℕ)^i < 2^n :=
        Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)
      refine ⟨j+2^i, by simp, by omega, ?_⟩
      rw [← Nat.add_assoc]
      have := wt_add_pow (s+j) i
      omega

variable (W : Walk)

noncomputable def slot (M L S : ℕ) : Finset ℕ :=
  (W.pref S).filter fun x => L ≤ x ∧ M ≤ W.f x

noncomputable def tall (M S : ℕ) : ℝ :=
  ((W.pref S).filter fun x => M ≤ W.f x).card

theorem tall_zero (M : ℕ) : tall W M 0 = 0 := by
  have h : W.pref 0 = ∅ := by ext; simp
  simp [tall, h]

theorem split_tall (M L S : ℕ) :
    tall W M S ≤ tall W M L + (slot W M L S).card := by
  unfold tall
  norm_cast
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [slot, mem_union, mem_filter, Walk.mem_pref] at hx ⊢
  by_cases h : x < L
  · exact Or.inl ⟨⟨h,hx.1.2⟩,hx.2⟩
  · exact Or.inr ⟨hx.1,le_of_not_gt h,hx.2⟩

theorem count_tall (M S : ℕ) :
    ((W.pref S).card:ℝ) ≤ (W.pref M).card + tall W M S := by
  let lo := (W.pref S).filter fun x => W.f x < M
  have hl : lo.card ≤ (W.pref M).card := by
    apply card_le_card_of_injOn W.f
    · intro x hx
      obtain ⟨hx,hf⟩ := mem_filter.mp hx
      exact (W.mem_pref).mpr ⟨hf,W.fmem (W.mem_pref.mp hx).2⟩
    · intro x hx y hy he
      exact W.inj (W.mem_pref.mp (mem_filter.mp hx).1).2
        (W.mem_pref.mp (mem_filter.mp hy).1).2 he
  unfold tall
  norm_cast
  refine le_trans ?_ (Nat.add_le_add_right hl _)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  simp only [mem_union, lo, mem_filter]
  exact (lt_or_ge (W.f x) M).imp (And.intro hx) (And.intro hx)

theorem slot_bound {M L S N b n : ℕ} (hN : N ≤ M) (hb : 0 < b)
    (hw : wt S + b ≤ 4) (hd : S + b * 2^n ≤ L + N) :
    ∃ A : Finset ℤ, ((A + fan n b).card:ℝ) ≤ (W.pref N).card ∧
      (slot W M L S).card = A.card := by
  let g (x : ℕ) := (S:ℤ) - x
  let A := (slot W M L S).image g
  refine ⟨A,?_,(card_image_of_injOn (f := g) ?_).symm⟩
  · have hsub : A + fan n b ⊆ (W.pref N).image (fun x : ℕ => (x:ℤ)) := by
      intro z hz
      obtain ⟨a,ha,d,hd',rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      unfold slot at hx
      obtain ⟨hx,hL,hf⟩ := mem_filter.mp hx
      obtain ⟨hx,hV⟩ := W.mem_pref.mp hx
      obtain ⟨j,rfl,hj,hwj⟩ := fan_info hd' S
      have hzn : S-x+j < N := by omega
      have hv : S-x+j ∈ W.V := by
        apply W.greedy hV (by omega) (by omega)
        rw [← Nat.add_assoc, Nat.add_sub_of_le hx.le]
        omega
      exact mem_image.mpr ⟨S-x+j, W.mem_pref.mpr ⟨hzn,hv⟩,by unfold g; omega⟩
    exact_mod_cast (card_le_card hsub).trans card_image_le
  · intro x hx y hy hxy
    unfold g at hxy
    omega

theorem step_two (n : ℕ) :
    ∃ A : Finset ℤ, ((A + fan n 2).card:ℝ) ≤ W.count (n+4) ∧
      W.count (n+5) ≤ W.count (n+4)+3*(A.card:ℝ) := by
  let M : ℕ := 2^(n+4)
  let S : ℕ := 2^(n+3) + 2^(n+2)
  let T : ℕ := 2^(n+4) + 2^(n+3)
  let U : ℕ := 2^(n+5)
  have hS : wt S ≤ 2 := by
    have := wt_add_pow (2^(n+3)) (n+2)
    rw [wt_pow] at this
    exact this
  have hT : wt T ≤ 2 := by
    have := wt_add_pow (2^(n+4)) (n+3)
    rw [wt_pow] at this
    exact this
  have hU : wt U ≤ 2 := by unfold U; rw [wt_pow]; decide
  obtain ⟨A,ha,hca⟩ := slot_bound W (N:=M) (M:=M) (n:=n) (b:=2)
    (L:=0) (S:=S) le_rfl (by decide) (by omega)
    (by unfold M S; simp only [pow_add]; norm_num; omega)
  obtain ⟨B,hb,hcb⟩ := slot_bound W (N:=M) (M:=M) (n:=n) (b:=2)
    (L:=S) (S:=T) le_rfl (by decide) (by omega)
    (by unfold M S T; simp only [pow_add]; norm_num; omega)
  obtain ⟨C,hc,hcc⟩ := slot_bound W (N:=M) (M:=M) (n:=n) (b:=2)
    (L:=T) (S:=U) le_rfl (by decide) (by omega)
    (by unfold M T U; simp only [pow_add]; norm_num; omega)
  have h₁ := split_tall W M 0 S
  have h₂ := split_tall W M S T
  have h₃ := split_tall W M T U
  have h₄ := count_tall W M U
  rw [tall_zero, hca] at h₁
  rw [hcb] at h₂
  rw [hcc] at h₃
  change ∃ D : Finset ℤ, ((D + fan n 2).card:ℝ) ≤ (W.pref M).card ∧
      ((W.pref U).card:ℝ) ≤ (W.pref M).card + 3*(D.card:ℝ)
  by_cases hAB : (A.card:ℝ) ≤ B.card
  · by_cases hBC : (B.card:ℝ) ≤ C.card
    · exact ⟨C,hc,by linarith⟩
    · exact ⟨B,hb,by linarith⟩
  · by_cases hAC : (A.card:ℝ) ≤ C.card
    · exact ⟨C,hc,by linarith⟩
    · exact ⟨A,ha,by linarith⟩

end A288139.Lower
end

/- GrowthStep -/
section
open Finset OMA.S_oeis_a288139
open scoped Pointwise

namespace A288139.Lower

variable (W : Walk)

theorem slot_geometric {M L S k b n : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hN : 2^k ≤ M) (hb : 0 < b) (hw : wt S + b ≤ 4) (hd : S + b * 2^n ≤ L + 2^k)
    (h : (n+1:ℝ)*W.count k < q^b * (1+q)^n) :
    ((slot W M L S).card:ℝ) ≤ q^b * W.count k := by
  obtain ⟨A,hA,hc⟩ := slot_bound W hN hb hw hd
  rw [hc]
  exact fan_bound_geometric hA hb hq hq' h

theorem main_step (n m : ℕ) (hm : 4 ≤ m) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (h₂ : (n+1:ℝ)*W.count (n+3) < q^2 * (1+q)^n)
    (h₃ : (n+1:ℝ)*W.count (n+m) < q^3 * (1+q)^n) :
    W.count (n+m+1) ≤ (1+2*q^3)*W.count (n+m) + 2*q^2*W.count (n+3) := by
  let M : ℕ := 2^(n+m)
  let D : ℕ := 2^(n+2)
  let U : ℕ := 2^(n+m+1)
  have hN : 2^(n+3) ≤ M :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hs₁ : wt D = 1 := wt_pow _
  have hs₂ : wt M = 1 := wt_pow _
  have hs₃ : wt (M+D) ≤ 2 := by
    have := wt_add_pow M (n+2)
    rw [hs₂] at this
    exact this
  have hs₄ : wt U = 1 := wt_pow _
  have hD : D = 4*2^n := by unfold D; rw [pow_add]; ring
  have hD' : (2:ℕ)^(n+3) = 8*2^n := by rw [pow_add]; ring
  have hU : U = 2*M := by unfold M U; rw [pow_succ]; ring
  have h₁ := slot_geometric W (L:=0) (S:=D) hq hq' hN
    (by decide : 0 < 2) (by omega) (by omega) h₂
  have h₂' := slot_geometric W (k:=n+m) (M:=M) (L:=D) (S:=M) hq hq' le_rfl
    (by decide : 0 < 3) (by omega) (by omega) h₃
  have h₃' := slot_geometric W (L:=M) (S:=M+D) hq hq' hN
    (by decide : 0 < 2) (by omega) (by omega) h₂
  have h₄ := slot_geometric W (k:=n+m) (M:=M) (L:=M+D) (S:=U) hq hq' le_rfl
    (by decide : 0 < 3) (by omega) (by omega) h₃
  have h₅ := split_tall W M 0 D
  rw [tall_zero] at h₅
  have h₆ := split_tall W M D M
  have h₇ := split_tall W M M (M+D)
  have h₈ := split_tall W M (M+D) U
  have h₉ : W.count (n+m+1) ≤ W.count (n+m) + tall W M U := count_tall W M U
  linarith only [h₁,h₂',h₃',h₄,h₅,h₆,h₇,h₈,h₉]

end A288139.Lower
end

/- Dominates -/
section
namespace A288139.Lower

/-- Split b/a to the power n into a fixed sufficiently large factor
and a variable one, which is at least linear by Bernoulli. -/
theorem eventually_large {a b C D : ℝ} (ha : 1 < a) (hb : a < b)
    (hc : 0 < C) (hd : 0 < D) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n+1:ℝ)*C*a^n < D*b^n := by
  have ha' : 0 < a := by linarith
  let x := b / a - 1
  have hx : 0 < x := sub_pos.mpr ((one_lt_div ha').mpr hb)
  have hba : b = (1+x)*a := by
    rw [show 1+x = b / a by dsimp [x]; ring, div_mul_cancel₀ _ ha'.ne']
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2*C / (D*x))
    (show 1 < 1+x by linarith)
  have hp := (div_lt_iff₀ (by positivity : 0 < D*x)).mp hm
  refine ⟨2*m+1, fun n hn => ?_⟩
  have h1 : (n:ℝ)+1 ≤ 2*(↑(n-m):ℝ) := by
    exact_mod_cast (show n+1 ≤ 2*(n-m) by omega)
  have h2 : (0:ℝ) < ↑(n-m) := by exact_mod_cast (show 0 < n-m by omega)
  have h3 : (↑(n-m):ℝ)*x ≤ (1+x)^(n-m) := by
    linarith [one_add_mul_le_pow (show -2 ≤ x by linarith) (n-m)]
  rw [hba, mul_pow, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity : 0 < a^n)
  calc
    _ ≤ 2 * (↑(n-m):ℝ) * C := mul_le_mul_of_nonneg_right h1 hc.le
    _ = (↑(n-m):ℝ) * (2*C) := by ring
    _ < (↑(n-m):ℝ) * ((1+x)^m * (D*x)) := mul_lt_mul_of_pos_left hp h2
    _ = D * ((1+x)^m * ((↑(n-m):ℝ)*x)) := by ring
    _ ≤ D * ((1+x)^m * (1+x)^(n-m)) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (show m ≤ n by omega)]

theorem shrink {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, (99/100:ℝ)^n < ε :=
  exists_pow_lt_of_lt_one he (by norm_num)

end A288139.Lower
end

/- Contraction -/
section
open Finset

namespace A288139.Lower

theorem lower_linear_power {b x : ℝ} (h₀ : 0 ≤ x) (hb : b = 1+x) (n : ℕ) :
    1 + n*x ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ (1+n*x)*b := by
        rw [hb]
        push_cast
        nlinarith [show 0 ≤ (n:ℝ)*x^2 by positivity]
      _ ≤ b^n*b := mul_le_mul_of_nonneg_right ih (by linarith)

theorem coefficient_bound {q Q b : ℝ} (hq : 0 < q) (hq' : q ≤ 69/100)
    (hQ : Q = (1001/1000)*q) (hb : b = 1+(99/100)*q) :
    (1+2*Q^3)*b^97 + 2*Q^2 ≤ b^98 := by
  have hb₀ : 0 < b := by linarith
  have h₁ : 1+2*Q^3 ≤ b - q/40 := by
    have hx : q^3 ≤ (69/100:ℝ)^2 * q := by
      rw [pow_succ q 2]
      gcongr
    rw [hQ,hb]
    linarith only [hx,hq]
  have h₂ : 2*Q^2 ≤ (q/40)*b^97 := by
    have he : 1 + (97:ℕ)*((99/100:ℝ)*q) ≤ b^97 :=
      lower_linear_power (by positivity) hb 97
    calc
      _ ≤ (q/40)*(1+(97:ℕ)*((99/100:ℝ)*q)) := by
        rw [hQ]
        norm_num
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ (b - q/40)*b^97 + (q/40)*b^97 :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
    _ = b^98 := by rw [← add_mul, sub_add_cancel, pow_succ b 97, mul_comm]

theorem comparison (u : ℕ → ℝ) {a d b : ℝ} {n₀ : ℕ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 1 ≤ b)
    (hc : a*b^97+d ≤ b^98)
    (hr : ∀ n, n₀ ≤ n → u (n+100+1) ≤ a*u (n+100)+d*u (n+3)) :
    ExpBound u b := by
  obtain ⟨k,_,hk⟩ := (range (n₀+101)).exists_max_image u ⟨0,mem_range.mpr (by omega)⟩
  let C := max (u k) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb₀ : 0 < b := by linarith
  refine ⟨C,hC,?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h₀ : r < n₀ + 101
    · have hu : u r ≤ C := (hk r (mem_range.mpr h₀)).trans (le_max_left _ _)
      exact hu.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hb))
    · let n := r - 101
      have h₁ := ih (n+100) (by dsimp [n]; omega)
      have h₂ := ih (n+3) (by dsimp [n]; omega)
      rw [show r = n+100+1 by dsimp [n]; omega]
      refine (hr n (by dsimp [n];omega)).trans ?_
      calc
        _ ≤ a * (C*b^(n+100)) + d * (C*b^(n+3)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hd)
        _ = (a*b^97+d)*(C*b^(n+3)) := by
          rw [show n+100=n+3+97 by omega, pow_add b (n+3) 97]
          ring
        _ ≤ b^98*(C*b^(n+3)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C*b^(n+100+1) := by
          rw [show n+100+1=n+3+98 by omega, pow_add b (n+3) 98]
          ring

theorem upgrade (W : Walk) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 69/100)
    (hb : ExpBound W.count (1+q)) :
    ExpBound W.count (1+(99/100)*q) := by
  obtain ⟨C,hC,hb⟩ := hb
  let Q : ℝ := (1001/1000)*q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ' : Q ≤ 1 := by dsimp [Q]; linarith
  have hQQ : 1+q < 1+Q := by dsimp [Q]; linarith
  have ht (m b : ℕ) :
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n+1:ℝ)*W.count (n+m) < Q^b*(1+Q)^n := by
    obtain ⟨n₀,hn₀⟩ := eventually_large (a:=1+q) (b:=1+Q) (C:=C*(1+q)^m)
      (D:=Q^b) (by linarith) hQQ (by positivity) (by positivity)
    refine ⟨n₀,fun n hn => ?_⟩
    calc
      _ ≤ (n+1:ℝ)*(C*(1+q)^(n+m)) := mul_le_mul_of_nonneg_left (hb _) (by positivity)
      _ = (n+1:ℝ)*(C*(1+q)^m)*(1+q)^n := by
        rw [pow_add]
        ac_rfl
      _ < _ := hn₀ n hn
  obtain ⟨i,hi⟩ := ht 3 2
  obtain ⟨j,hj⟩ := ht 100 3
  exact comparison W.count (n₀:=max i j) (by positivity) (by positivity) (by linarith)
    (coefficient_bound (Q:=Q) hq hq' rfl rfl) fun n hn =>
      main_step W n 100 (by decide) hQ hQ' (hi n (le_trans (le_max_left _ _) hn))
        (hj n (le_trans (le_max_right _ _) hn))

theorem impossible (W : Walk) (hg : ∃ b : ℝ, 1 < b ∧ ¬ ExpBound W.count b) :
    ¬ ExpBound W.count (169/100) := by
  intro h
  have hu (n : ℕ) : ExpBound W.count (1 + (99/100)^n * (69/100)) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, show (1:ℝ)+69/100=169/100 by norm_num]
      exact h
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact upgrade W (by positivity) (mul_le_of_le_one_left (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))) ih
  obtain ⟨b,hb,hnot⟩ := hg
  obtain ⟨n,hn⟩ := shrink (show 0 < b-1 by linarith)
  have hi : 1 + (99/100:ℝ)^n * (69/100) ≤ b := by
    linarith [show 0 ≤ (99/100:ℝ)^n by positivity]
  obtain ⟨C,hC,hbound⟩ := hu n
  apply hnot
  refine ⟨C,hC,fun k => (hbound k).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi k) hC.le

end A288139.Lower
end

/- Positive -/
section
open Finset
open scoped Pointwise
namespace A288139.Lower

/- A bootstrap that avoids logarithms and all asymptotic estimates. If a
dyadic count is too small at a single index 1024*t+4, a bounded supersolution
controls all subsequent counts, impossible for an infinite walk. -/
namespace Bootstrap

theorem choose_lower {n t : ℕ} (ht : 0 < t) (hn : 4*t ≤ n) :
    ((n:ℝ) / (4*t)) ^ (2*t) ≤ (n.choose (2*t) : ℝ) := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hc : (n:ℝ)/2 ≤ ((n+1-2*t:ℕ):ℝ) := by
    have h : n ≤ 2*(n+1-2*t) := by omega
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast h)
  have hf : ((2*t).factorial:ℝ) ≤ (2*(t:ℝ))^(2*t) := by
    exact_mod_cast Nat.factorial_le_pow (2*t)
  have hfp : (0:ℝ) < (2*t).factorial := by exact_mod_cast (2*t).factorial_pos
  calc
    ((n:ℝ) / (4*t)) ^ (2*t) = ((n:ℝ)/2)^(2*t) / (2*(t:ℝ))^(2*t) := by
      rw [← div_pow]
      congr 1
      field_simp
      ring
    _ ≤ ((n+1-2*t:ℕ):ℝ)^(2*t) / ((2*t).factorial:ℝ) := by gcongr
    _ ≤ _ := Nat.pow_le_choose (2*t) n

theorem small_fan {n t : ℕ} {U : ℝ} {A : Finset ℤ}
    (ht : 0 < t) (hn : 4*t ≤ n)
    (hU : ((A + fan n 2).card:ℝ) ≤ U) (hu : U ≤ 4^t) :
    (A.card:ℝ) ≤ U * (64 * (t:ℝ)^2 / n^2) := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hu' : 0 ≤ U := le_trans (by positivity) hU
  rcases A.eq_empty_or_nonempty with ha|ha
  · rw [ha,card_empty,Nat.cast_zero]
    positivity
  have ha' : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have h : (((n:ℝ)/(4*t))^2)^t ≤ (U / A.card * 4)^t := by
    rw [← pow_mul,mul_pow]
    exact (choose_lower ht hn).trans ((fan_bound ha hU t (2*t) le_rfl).trans
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  have hc := le_of_pow_le_pow_left₀ ht.ne' (by positivity) h
  field_simp at hc ⊢
  nlinarith

noncomputable def roof (t n : ℕ) : ℝ := 4 - 2048*t/(n:ℝ)

theorem roof_range {n t : ℕ} (ht : 0 < t) (hn : 1024*t ≤ n) :
    2 ≤ roof t n ∧ roof t n ≤ 4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h : 1024*(t:ℝ) ≤ n := by exact_mod_cast hn
  unfold roof
  constructor
  · have h₂ : 2048*(t:ℝ)/n ≤ 2 := (div_le_iff₀ hn').mpr (by linarith)
    linarith
  · exact sub_le_self _ (by positivity)

theorem roof_step {n t : ℕ} (ht : 0 < t) (hn : 1024*t ≤ n) :
    roof t n ^ t * (1 + 256*(t:ℝ)^2 / n^2) ≤ roof t (n+1)^t := by
  have hp : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn1
  obtain ⟨hl,h₄⟩ := roof_range ht hn
  have hr : 0 < roof t n := by linarith
  have hb : roof t n * (1 + 256*(t:ℝ)/n^2) ≤ roof t (n+1) := by
    rw [mul_add,mul_one]
    calc
      _ ≤ roof t n + 4 * (256*(t:ℝ)/n^2) := by gcongr
      _ ≤ _ := by
        unfold roof
        push_cast
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hn1 hp.le]
  calc
    _ = roof t n ^ t * (1 + (t:ℝ) * (256*(t:ℝ)/n^2)) := by ring
    _ ≤ roof t n ^ t * (1 + 256*(t:ℝ)/n^2)^t := by
      exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow (le_trans (by norm_num)
        (by positivity : (0:ℝ) ≤ 256*(t:ℝ)/n^2)) t) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hb _

theorem walk_unbounded (W : Walk) (m : ℕ) (B : ℝ) :
    ∃ n : ℕ, m ≤ n ∧ B < W.count (n+4) := by
  obtain ⟨k,hk⟩ := exists_nat_gt B
  obtain ⟨s,hs,hc⟩ := W.inf.exists_subset_card_eq k
  let n := max m (s.sup id)
  have sub : s ⊆ W.pref (2^(n+4)) := by
    intro i hi
    have h : i ≤ s.sup id := Finset.le_sup (f := id) hi
    have h' : s.sup id ≤ n := le_max_right _ _
    exact (W.mem_pref.mpr ⟨lt_of_le_of_lt (by omega : i ≤ n+4) Nat.lt_two_pow_self,hs hi⟩)
  refine ⟨n,le_max_left _ _,hk.trans_le ?_⟩
  unfold Walk.count
  exact_mod_cast hc ▸ card_le_card sub

theorem tower (W : Walk)
    (step : ∀ n : ℕ, ∃ A : Finset ℤ, ((A + fan n 2).card:ℝ) ≤ W.count (n+4) ∧
      W.count (n+5) ≤ W.count (n+4) + 4*(A.card:ℝ))
    {t : ℕ} (ht : 0 < t) : (2:ℝ)^t < W.count (1024*t + 4) := by
  by_contra! hsmall
  have hu (n : ℕ) (hn : 1024*t ≤ n) : W.count (n+4) ≤ roof t n ^ t := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact hsmall.trans (pow_le_pow_left₀ (by norm_num) (roof_range ht le_rfl).1 _)
    | succ n hn ih =>
      obtain ⟨hl,h₄⟩ := roof_range ht hn
      have hm : W.count (n+4) ≤ (4:ℝ)^t :=
        ih.trans (pow_le_pow_left₀ (by linarith) h₄ _)
      obtain ⟨A,ha,hs⟩ := step n
      have hf := small_fan ht (by omega : 4*t ≤ n) ha hm
      calc
        W.count (n+1+4) ≤ W.count (n+4) * (1 + 256*(t:ℝ)^2/n^2) := by
          change W.count (n+5) ≤ _
          refine hs.trans ?_
          calc
            _ ≤ W.count (n+4) + 4*(W.count (n+4)*(64*(t:ℝ)^2/n^2)) := by gcongr
            _ = _ := by ring
        _ ≤ roof t n ^ t * (1 + 256*(t:ℝ)^2/n^2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ _ := roof_step ht hn
  obtain ⟨n,hn,h⟩ := walk_unbounded W (1024*t) (4^t)
  obtain ⟨hl,h₄⟩ := roof_range ht hn
  exact h.not_ge ((hu n hn).trans (pow_le_pow_left₀ (by linarith) h₄ _))

theorem positive_aux (W : Walk)
    (step : ∀ n : ℕ, ∃ A : Finset ℤ, ((A + fan n 2).card:ℝ) ≤ W.count (n+4) ∧
      W.count (n+5) ≤ W.count (n+4) + 4*(A.card:ℝ)) :
    ∃ b : ℝ, 1 < b ∧ ¬ ExpBound W.count b := by
  let u := (1:ℝ) + (-(1/4096))
  have hu : 0 < u := by norm_num [u]
  let b := u⁻¹
  have hb : 1 < b := by norm_num [b,u]
  have hp : 0 < b := zero_lt_one.trans hb
  have hb' : b^1024 < 2 := by
    have h : 1 + ((1024:ℕ):ℝ)*(-(1/4096)) ≤ u^1024 :=
      one_add_mul_le_pow (by norm_num) 1024
    change (u⁻¹)^1024 < (2:ℝ)
    rw [inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hx : (3:ℝ)/4 ≤ u^1024 := le_trans (by norm_num) h
    exact lt_of_lt_of_le (show (1:ℝ) < 2*(3/4 : ℝ) by norm_num)
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  refine ⟨b,hb,?_⟩
  rintro ⟨C,hC,h⟩
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (C*b^4 + 1) ((one_lt_div (by positivity)).mpr hb')
  have ht' : 0 < t := by
    by_contra! h0
    have : t = 0 := by omega
    rw [this,pow_zero] at ht
    linarith [show 0 < C*b^4 by positivity]
  have hs : C*b^4 < ((2:ℝ)/b^1024)^t := lt_trans (lt_add_one _) ht
  rw [div_pow,lt_div_iff₀ (by positivity)] at hs
  have he : C * b^(1024*t+4) < (2:ℝ)^t := by
    rw [pow_add,pow_mul]
    exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hs)
  exact (tower W step ht').not_ge ((h _).trans he.le)

end Bootstrap

theorem positive_growth (W : Walk) : ∃ b : ℝ, 1 < b ∧ ¬ ExpBound W.count b := by
  apply Bootstrap.positive_aux W
  intro n
  obtain ⟨A,ha,h⟩ := step_two W n
  exact ⟨A,ha,by linarith [show (0:ℝ) ≤ A.card by positivity]⟩

end A288139.Lower
end

/- Solution -/
section
namespace A288139

theorem lower (W : Walk) : ¬ ExpBound W.count (169/100) :=
  Lower.impossible W (Lower.positive_growth W)

theorem universal (W : Walk) (m : ℕ) (hm : 0 < m) : m ∈ W.V := by
  by_contra hn
  exact lower W (upper W hm hn)

theorem goal : OMA.S_oeis_a288139.Goal := of_universal universal

end A288139
end

theorem OMA.solution : type_of% @OMA.S_oeis_a288139.main :=
  A288139.goal
