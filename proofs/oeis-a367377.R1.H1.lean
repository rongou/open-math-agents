import OMAReductions.R_oeis_a367377_R1

-- Arithmetic endpoint and row bounds adapted from merged proofs/oeis-a377654.lean, Apache-2.0.
namespace Width367
open OMA.S_oeis_a367377
lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

lemma rowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ rowLen j ∧ rowLen j * (rowLen j + 1) ≤ 2 * j ∧
    2 * j < (rowLen j + 1) * (rowLen j + 2) := by
  unfold rowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]


private lemma A237048_odd {j m q i : ℕ} (_hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    A237048 j i = if i ∣ q then 1 else 0 := by
  unfold A237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma A237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    A237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold A237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]



def delta (m j : ℕ) : ℤ := (-1) ^ (j+1) * A237048 m j

def signAt (j : ℕ) : ℤ := if j % 2 = 1 then 1 else -1

def IsEvent (T Q j : ℕ) : Prop := j ∣ Q ∨ ∃ d, d ∣ Q ∧ j = T*d

noncomputable instance (T Q j : ℕ) : Decidable (IsEvent T Q j) := Classical.propDecidable _

theorem delta_eq {m a Q j : ℕ} (ho : Odd Q) (hm : m = 2^a*Q)
    (h1 : 1 ≤ j) (hb : j ≤ 2*m) :
    delta m j = if IsEvent (2^(a+1)) Q j then signAt j else 0 := by
  have hT : 0 < 2^(a+1) := by positivity
  by_cases h : j % 2 = 1
  · have he : IsEvent (2^(a+1)) Q j ↔ j ∣ Q := by
      refine ⟨fun hh ↦ ?_, Or.inl⟩
      rcases hh with h' | ⟨d,_,hd⟩
      · exact h'
      · rw [pow_succ', mul_assoc] at hd
        omega
    rw [delta, A237048_odd ho hm h, if_congr he rfl rfl]
    have hh : Even (j+1) := ⟨j/2+1, by omega⟩
    simp [hh.neg_one_pow, signAt, h]
  · have hev : j%2 = 0 := by omega
    have he : IsEvent (2^(a+1)) Q j ↔ 2^(a+1) ∣ j ∧ j / 2^(a+1) ∣ Q := by
      constructor
      · rintro (hd | ⟨d,hd,rfl⟩)
        · have := ho.not_two_dvd_nat (dvd_trans (by omega : 2 ∣ j) hd)
          contradiction
        · exact ⟨dvd_mul_right _ _, by simpa [Nat.mul_div_cancel_left _ hT] using hd⟩
      · rintro ⟨hTj,hj⟩
        exact Or.inr ⟨_,hj,(Nat.mul_div_cancel' hTj).symm⟩
    rw [delta, A237048_even ho hm h1 hev hb, if_congr he rfl rfl]
    have hh : Odd (j+1) := ⟨j/2, by omega⟩
    simp [hh.neg_one_pow, signAt, h]

/-- Complementary endpoints divide twice the input and have opposite signs. -/
theorem event_pair {m a Q j : ℕ} (ho : Odd Q) (hm : m = 2^a*Q)
    (hj : IsEvent (2^(a+1)) Q j) :
    0 < j ∧ j ∣ 2*m ∧ IsEvent (2^(a+1)) Q (2*m/j) ∧
      signAt (2*m/j) = -signAt j := by
  have hQ : 0 < Q := by obtain ⟨u,hu⟩ := ho; omega
  have eqm : 2*m = 2^(a+1)*Q := by rw [hm,pow_succ']; ring
  have posT : 0 < 2^(a+1) := by positivity
  have parity {v : ℕ} (hv : v ∣ Q) : v%2 = 1 := by
    by_contra h
    exact ho.not_two_dvd_nat (dvd_trans (by omega) hv)
  rcases hj with hd | ⟨d,hd,rfl⟩
  · obtain ⟨c,hc⟩ := hd
    have jp : 0 < j := Nat.pos_of_dvd_of_pos ⟨c,hc⟩ hQ
    have hj2 : 2*m = j*(2^(a+1)*c) := by rw [eqm,hc]; ring
    have hdiv : 2*m/j = 2^(a+1)*c := by rw [hj2, Nat.mul_div_cancel_left _ jp]
    refine ⟨jp,⟨_,hj2⟩, Or.inr ⟨c, ⟨j,by rw [hc,mul_comm]⟩, hdiv⟩,?_⟩
    have h := parity (show j ∣ Q from ⟨c,hc⟩)
    simp [signAt,hdiv,pow_succ',mul_assoc,h]
  · obtain ⟨c,hc⟩ := hd
    have dp := Nat.pos_of_dvd_of_pos (show d ∣ Q from ⟨c,hc⟩) hQ
    have hp := Nat.mul_pos posT dp
    have hj2 : 2*m = (2^(a+1)*d)*c := by rw [eqm,hc,mul_assoc]
    have hdiv : 2*m/(2^(a+1)*d) = c := by rw [hj2, Nat.mul_div_cancel_left _ hp]
    have hcd : c ∣ Q := ⟨d,by rw [hc,mul_comm]⟩
    refine ⟨hp,⟨_,hj2⟩, hdiv ▸ Or.inl hcd,?_⟩
    rw [hdiv]
    simp [signAt,pow_succ',mul_assoc,parity hcd]

theorem cutoff {m j : ℕ} (hm : 0 < m) (hd : j ∣ 2*m) :
    j ≤ rowLen m ↔ j < 2*m/j := by
  have ⟨_, hl, hu⟩ := rowLen_spec hm
  have hp := Nat.pos_of_dvd_of_pos hd (by omega : 0 < 2*m)
  have he := Nat.mul_div_cancel' hd
  constructor
  · intro h
    have h' := (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans hl
    by_contra! hn
    have := Nat.mul_le_mul_left j hn
    nlinarith
  · intro h
    have h' := Nat.mul_le_mul_left j h
    by_contra! hn
    have := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
    nlinarith

noncomputable def leftEvents (m T Q : ℕ) : List ℕ :=
  (List.range' 1 (rowLen m)).filter fun j ↦ decide (IsEvent T Q j)

noncomputable def events (m T Q : ℕ) : List ℕ :=
  let l := leftEvents m T Q
  l ++ l.reverse.map (2*m / ·)

theorem mem_left {m T Q j : ℕ} :
    j ∈ leftEvents m T Q ↔ 1 ≤ j ∧ j ≤ rowLen m ∧ IsEvent T Q j := by
  simp only [leftEvents,List.mem_filter,List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,b⟩,e⟩
    exact ⟨h,by omega,e⟩
  · rintro ⟨h,b,e⟩
    exact ⟨⟨h,by omega⟩,e⟩

theorem ev_sorted_mem {m a Q : ℕ} (hm0 : 0 < m) (ho : Odd Q) (hm : m = 2^a*Q) :
    (events m (2^(a+1)) Q).Pairwise (· < ·) ∧
    ∀ j, j ∈ events m (2^(a+1)) Q ↔ IsEvent (2^(a+1)) Q j := by
  let l := leftEvents m (2^(a+1)) Q
  have hcomp {j : ℕ} (he : IsEvent (2^(a+1)) Q j) : 2*m/(2*m/j) = j := by
    have h := event_pair ho hm he
    have hc := event_pair ho hm h.2.2.1
    have heq := Nat.mul_div_cancel' h.2.1
    conv_lhs => lhs; rw [← heq, mul_comm]
    exact Nat.mul_div_cancel_left _ hc.1
  have beyond {j : ℕ} (hj : j ∈ l) : rowLen m < 2*m/j := by
    have h := (mem_left.mp hj)
    have ep := event_pair ho hm h.2.2
    have ep' := event_pair ho hm ep.2.2.1
    have hh := (cutoff hm0 ep.2.1).mp h.2.1
    by_contra! hn
    have := (cutoff hm0 ep'.2.1).mp hn
    rw [hcomp h.2.2] at this
    omega
  constructor
  · have hl : l.Pairwise (· < ·) := by
      apply List.Pairwise.filter
      exact List.pairwise_lt_range' ..
    rw [events, List.pairwise_append]
    refine ⟨hl, ?_, ?_⟩
    · rw [List.pairwise_map,List.pairwise_reverse]
      apply hl.imp_of_mem
      intro x y hx hy hxy
      have ex := event_pair ho hm (mem_left.mp hx).2.2
      have ey := event_pair ho hm (mem_left.mp hy).2.2
      apply Nat.lt_of_not_ge
      intro hn
      have hpos := (event_pair ho hm ey.2.2.1).1
      have h1 := Nat.mul_lt_mul_of_pos_right hxy hpos
      have h2 := Nat.mul_le_mul_left x hn
      have h3 := Nat.mul_div_cancel' ex.2.1
      have h4 := Nat.mul_div_cancel' ey.2.1

      omega
    · intro x hx z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact (mem_left.mp hx).2.1.trans_lt (beyond (List.mem_reverse.mp hy))
  · intro j
    simp only [events,List.mem_append,List.mem_map,List.mem_reverse]
    constructor
    · rintro (h | ⟨x,h,rfl⟩)
      · exact (mem_left.mp h).2.2
      · exact (event_pair ho hm (mem_left.mp h).2.2).2.2.1
    · intro h
      have ep := event_pair ho hm h
      by_cases hj : j ≤ rowLen m
      · exact Or.inl (mem_left.mpr ⟨ep.1,hj,h⟩)
      · have hc := event_pair ho hm ep.2.2.1
        have hn := (cutoff hm0 ep.2.1).not.mp hj
        have hne : 2*m/j ≠ j := by
          intro he
          rw [he] at ep
          simp [signAt] at ep
          split at ep <;> omega
        have hh := (cutoff hm0 hc.2.1).mpr (by rw [hcomp h]; omega)
        exact Or.inr ⟨_,mem_left.mpr ⟨hc.1,hh,ep.2.2.1⟩,hcomp h⟩


def diff (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y-x) :: diff y ys

theorem diff_inj (x : ℤ) {l r : List ℤ} (h : diff x l = diff x r) : l = r := by
  induction l generalizing x r with
  | nil => cases r <;> simp_all [diff]
  | cons a l ih =>
    cases r with
    | nil => simp [diff] at h
    | cons b r =>
      obtain ⟨hab,ht⟩ := List.cons.inj h
      have : a = b := by change a-x = b-x at hab; omega
      subst b
      rw [ih a ht]

theorem diff_append (x : ℤ) (l r : List ℤ) :
    diff x (l ++ r) = diff x l ++ diff (l.getLastD x) r := by
  induction l generalizing x with
  | nil => simp [diff]
  | cons a l ih => simp only [List.cons_append,diff,ih,List.getLastD_cons]

theorem diff_mirror (x y : ℤ) (l : List ℤ) :
    diff x ((y::l) ++ (y::l).reverse.tail ++ [x]) =
      diff x (y::l) ++ (diff x (y::l)).reverse.map (fun z ↦ -z) := by
  induction l generalizing x y with
  | nil => simp [diff]
  | cons z l ih =>
    have tail_eq : (y::z::l).reverse.tail = (z::l).reverse.tail ++ [y] := by
      rw [List.reverse_cons, List.tail_append_of_ne_nil (by simp)]
    rw [tail_eq]
    have eqn : (y :: z :: l) ++ (((z :: l).reverse.tail ++ [y])) ++ [x] =
        y :: (((z::l) ++ (z::l).reverse.tail ++ [y]) ++ [x]) := by simp [List.append_assoc]
    rw [eqn, diff, diff_append, ih]
    have hlast (r : List ℤ) : (r ++ [y]).getLastD y = y := by simp
    rw [hlast]
    simp [diff,List.append_assoc]

theorem dest_head (x : ℤ) (l : List ℤ) :
    ∃ r, (x::l).destutter (· ≠ ·) = x :: r := by
  induction l generalizing x with
  | nil => exact ⟨[],rfl⟩
  | cons y l ih =>
    rw [List.destutter_cons_cons]
    by_cases h : x = y
    · subst y; simpa [List.destutter_cons'] using ih x
    · exact ⟨_,if_pos h⟩

theorem diff_compress (x : ℤ) (l : List ℤ) :
    diff x (((x::l).destutter (· ≠ ·)).tail) = (diff x l).filter (· != 0) := by
  induction l generalizing x with
  | nil => simp [diff]
  | cons y l ih =>
    rw [List.destutter_cons_cons]
    by_cases h : x = y
    · subst y
      simpa only [ne_eq,not_true_eq_false,if_false,diff,sub_self,List.filter_cons,
        bne_self_eq_false,Bool.false_eq_true, List.destutter_cons'] using ih x
    · rw [if_pos h, List.tail_cons, ← List.destutter_cons']
      have hd : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      obtain ⟨s,hs⟩ := dest_head y l
      have hih := ih y
      rw [hs, List.tail_cons] at hih
      rw [hs]
      simp [diff,hd,hih]

theorem diff_widths (m : ℕ) :
    diff 0 (widths m) = (List.range' 1 (rowLen m)).map (delta m) := by
  have step (u : ℕ) : W m (u+1) - W m u = delta m (u+1) := by
    simp [W, delta, Finset.sum_Icc_succ_top (by omega : 1 ≤ u+1)]
  have general (u l : ℕ) :
      diff (W m u) ((List.range' (u+1) l).map (W m)) = (List.range' (u+1) l).map (delta m) := by
    induction l generalizing u with
    | zero => simp [diff]
    | succ l ih => simp [List.range'_succ, diff, step, ih]
  have hzero : W m 0 = 0 := by simp [W]
  simpa [widths, List.range'_eq_map_range, Function.comp_def, add_comm, hzero] using general 0 (rowLen m)

/-- Taking first differences removes the constant runs and recovers the endpoint signs. -/
theorem pattern_steps {m a Q : ℕ} (hm0 : 0 < m) (ho : Odd Q) (hm : m = 2^a*Q) :
    diff 0 (pattern m ++ [0]) = (events m (2^(a+1)) Q).map signAt := by
  let l := (widths m).destutter (· ≠ ·)
  have hrow := rowLen_spec hm0
  obtain ⟨v,hv⟩ : ∃ v, rowLen m = v+1 := ⟨_,(Nat.sub_add_cancel hrow.1).symm⟩
  have hw : ∃ w, widths m = 1 :: w := by
    simp [widths,hv,List.range_eq_range',List.range'_succ,W,A237048]
  obtain ⟨w,hw⟩ := hw
  have hhead : (0 :: widths m).destutter (· ≠ ·) = 0 :: l := by
    simp [hw,l,List.destutter_cons']
  have hleft : diff 0 l = (leftEvents m (2^(a+1)) Q).map signAt := by
    have h := diff_compress 0 (widths m)
    rw [hhead, List.tail_cons, diff_widths] at h
    rw [h, leftEvents,List.filter_map]
    have bound : rowLen m ≤ 2*m := by
      have := Nat.le_mul_of_pos_right (rowLen m) (Nat.succ_pos (rowLen m))
      exact this.trans hrow.2.1
    have he {j : ℕ} (hj : j ∈ List.range' 1 (rowLen m)) :
        delta m j = if IsEvent (2^(a+1)) Q j then signAt j else 0 := by
      rw [List.mem_range'_1] at hj
      exact delta_eq ho hm hj.1 (by omega)
    have hf : ((List.range' 1 (rowLen m)).filter (fun x ↦ delta m x != 0)) =
        (List.range' 1 (rowLen m)).filter (fun x ↦ decide (IsEvent (2^(a+1)) Q x)) := by
      apply List.filter_congr
      intro j hj
      rw [he hj]
      by_cases h : IsEvent (2^(a+1)) Q j <;> simp [h,signAt]
      split <;> decide
    change List.map (delta m) ((List.range' 1 (rowLen m)).filter (fun x ↦ delta m x != 0)) = _
    rw [hf]
    apply List.map_congr_left
    intro j hj
    obtain ⟨hj,hE⟩ := List.mem_filter.mp hj
    simp [he hj,of_decide_eq_true hE]
  have hL : l ≠ [] := by simp [l,hw,List.destutter_cons',List.destutter'_ne_nil]
  obtain ⟨z,zs,hz⟩ := List.exists_cons_of_ne_nil hL
  change diff 0 (l ++ l.reverse.tail ++ [0]) = _
  rw [hz,diff_mirror,← hz,hleft]
  simp only [events,List.map_append,List.map_reverse,List.map_map]
  congr 1
  rw [← List.map_reverse,← List.map_reverse]
  apply List.map_congr_left
  intro j hj
  exact (event_pair ho hm (mem_left.mp (List.mem_reverse.mp hj)).2.2).2.2.2.symm


def signs (n : ℕ) : List ℤ := List.replicate n 1 ++ List.replicate n (-1)
def word (n k : ℕ) := (List.replicate k (signs n)).flatten
def up (n : ℕ) := (List.range n).map (fun i ↦ (i:ℤ)+1)

theorem diff_up (n : ℕ) : diff 0 (up n) = List.replicate n 1 := by
  have hub (v : ℕ) : (up v).getLastD 0 = v := by
    cases v <;> simp [up,List.range_succ]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show up (n+1) = up n ++ [(n:ℤ)+1] by simp [up,List.range_succ],
      diff_append, ih, hub,List.replicate_succ']
    simp [diff]

theorem target_steps {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    diff 0 (target n k ++ [0]) = word n k := by
  obtain ⟨v,rfl⟩ : ∃ v, n = v+1 := ⟨n-1,by omega⟩
  have hne : up (v+1) ≠ [] := by simp [up]; exact ⟨0,by omega⟩
  obtain ⟨y,l,hl⟩ := List.exists_cons_of_ne_nil hne
  have bump : unimodal (v+1) = up (v+1) ++ (up (v+1)).reverse.tail := by
    have ce (r : List ℕ) : (r : List ℤ) = r.map Nat.cast := by
      exact List.map_eq_flatMap.symm
    unfold unimodal up
    simp only [ce, Nat.add_sub_cancel,List.map_map,List.map_reverse]
    congr 1
    rw [List.range_succ,List.map_append,List.reverse_append]
    rfl
  have single : diff 0 (unimodal (v+1) ++ [0]) = signs (v+1) := by
    rw [bump,hl,diff_mirror,← hl,diff_up]
    simp [signs]
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [target,word] using single
    | succ k =>
      have heq : target (v+1) (k+1+1) ++ [0] =
          (unimodal (v+1) ++ [0]) ++ (target (v+1) (k+1) ++ [0]) := by
        simp only [target,List.replicate_succ,List.intercalate_cons_cons,List.append_assoc]
      rw [heq,diff_append, single]
      have hv : (unimodal (v+1) ++ [0]).getLastD 0 = 0 := by simp
      rw [hv, ih (by omega)]
      simp [word,List.replicate_succ]

theorem pattern_iff_word {m a Q n k : ℕ} (hm0 : 0 < m) (ho : Odd Q) (hm : m = 2^a*Q)
    (hn : 0 < n) (hk : 0 < k) :
    pattern m = target n k ↔ (events m (2^(a+1)) Q).map signAt = word n k := by
  rw [← pattern_steps hm0 ho hm, ← target_steps hn hk]
  constructor
  · rintro h; rw [h]
  · intro h; simpa using diff_inj 0 h

def loadBlock (T : ℕ) (b : List ℕ) := b ++ b.map (T*·)
def load (T : ℕ) (bs : List (List ℕ)) := bs.flatMap (loadBlock T)

theorem chunks {α : Type*} (n k : ℕ) (l : List α) (h : l.length = k*n) :
    ∃ bs : List (List α), bs.length = k ∧ (∀ b ∈ bs, b.length = n) ∧ bs.flatten = l := by
  induction k generalizing l with
  | zero => simp_all
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨bs,hl,he,hf⟩ := ih (l.drop n) (by simp; omega)
    refine ⟨l.take n :: bs,by simp [hl],?_,by simp [hf]⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · simp; omega
    · exact he b hb

theorem signLists_unique {xs ys : List ℕ}
    (hs : xs.map signAt = ys.map signAt)
    (ho : xs.filter (fun j ↦ j%2 == 1) = ys.filter (fun j ↦ j%2 == 1))
    (he : xs.filter (fun j ↦ j%2 != 1) = ys.filter (fun j ↦ j%2 != 1)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hs.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hs
    | cons y ys =>
      obtain ⟨hxy,ht⟩ := List.cons.inj hs
      by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;>
        simp_all [signAt,List.filter_cons] <;> apply ih rfl <;> tauto

theorem load_facts {T Q n : ℕ} (hT : T%2 = 0) (hQ : Odd Q) (bs : List (List ℕ))
    (sizes : ∀ b ∈ bs, b.length = n) (divs : ∀ d ∈ bs.flatten, d ∣ Q) :
    (load T bs).map signAt = word n bs.length ∧
    (load T bs).filter (fun j ↦ j%2 == 1) = bs.flatten ∧
    (load T bs).filter (fun j ↦ j%2 != 1) = bs.flatten.map (T*·) := by
  induction bs with
  | nil => simp [load,word]
  | cons b bs ih =>
    have odd {x} (hx : x ∈ b) : x%2 = 1 := by
      by_contra h
      exact hQ.not_two_dvd_nat (dvd_trans (by omega) (divs x (by simp [hx])))
    have even (x : ℕ) : (T*x)%2 = 0 := by simp [Nat.mul_mod,hT]
    have ib := ih (fun z hz ↦ sizes z (by simp [hz])) (fun d hd ↦ divs d (by simp [hd]))
    have pos : b.map signAt = List.replicate n 1 := by
      rw [← sizes b (by simp)]; apply List.map_eq_replicate_iff.mpr
      exact fun x hx ↦ by simp [signAt,odd hx]
    have neg : (b.map (T*·)).map signAt = List.replicate n (-1) := by
      rw [← sizes b (by simp), ← List.length_map (f := (T*·))]
      apply List.map_eq_replicate_iff.mpr
      rintro _ hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      simp [signAt,even]
    have b₁ : b.filter (fun j ↦ j%2 == 1) = b := List.filter_eq_self.mpr (by intro d hd; simp [odd hd])
    have b₂ : b.filter (fun j ↦ j%2 != 1) = [] := List.filter_eq_nil_iff.mpr (by intro d hd; simp [odd hd])
    simp only [load,List.flatMap_cons,loadBlock,List.map_append,List.filter_append,
      List.flatten_cons,List.length_cons, word,List.replicate_succ,List.flatten_cons,signs] at *
    simp_all [List.filter_map, Function.comp_def]


/-- In every block, all opening endpoints precede all closing endpoints. The concatenation
orders the endpoints of all blocks strictly. -/
def Blocks (T Q n k : ℕ) : Prop := ∃ bs : List (List ℕ),
  bs.length = k ∧ (∀ b ∈ bs, b.length = n) ∧
  (∀ d, d ∈ bs.flatten ↔ d ∣ Q) ∧ (load T bs).Pairwise (· < ·)

theorem mem_load {bs : List (List ℕ)} {T Q : ℕ} (hd : ∀ d, d ∈ bs.flatten ↔ d ∣ Q) :
    ∀ j, j ∈ load T bs ↔ IsEvent T Q j := by
  intro j
  simp only [load,List.mem_flatMap,loadBlock,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨b,hb,h | ⟨x,hx,rfl⟩⟩
    · exact Or.inl ((hd _).mp (List.mem_flatten.mpr ⟨b,hb,h⟩))
    · exact Or.inr ⟨x,(hd _).mp (List.mem_flatten.mpr ⟨b,hb,hx⟩),rfl⟩
  · rintro (h | ⟨x,h,rfl⟩)
    · obtain ⟨b,hb,hj⟩ := List.mem_flatten.mp ((hd _).mpr h)
      exact ⟨b,hb,Or.inl hj⟩
    · obtain ⟨b,hb,hj⟩ := List.mem_flatten.mp ((hd _).mpr h)
      exact ⟨b,hb,Or.inr ⟨x,hj,rfl⟩⟩

theorem word_count (n k : ℕ) : (word n k).count 1 = k*n := by
  have hneg : (List.replicate n (-1:ℤ)).count 1 = 0 :=
    List.count_eq_zero.mpr (by simp)
  induction k with
  | zero => simp [word]
  | succ k ih =>
    change ((List.replicate (k+1) (signs n)).flatten).count 1 = _
    rw [List.replicate_succ,List.flatten_cons,List.count_append]
    change (signs n).count 1 + (word n k).count 1 = _
    simp [signs,List.count_append,ih,hneg,Nat.succ_mul,add_comm]

theorem pattern_iff_blocks {m a Q n k : ℕ} (hm0 : 0 < m) (ho : Odd Q) (hm : m = 2^a*Q)
    (hn : 0 < n) (hk : 0 < k) :
    pattern m = target n k ↔ Blocks (2^(a+1)) Q n k := by
  let T := 2^(a+1)
  let E := events m T Q
  have hT : T%2 = 0 := by simp [T,pow_succ']
  have hTp : 0 < T := by dsimp [T]; positivity
  have hQ : 0 < Q := by obtain ⟨q,hq⟩ := ho; omega
  obtain ⟨sorted, em⟩ := ev_sorted_mem hm0 ho hm
  change E.Pairwise (· < ·) at sorted
  change ∀ j, j ∈ E ↔ IsEvent T Q j at em
  rw [pattern_iff_word hm0 ho hm hn hk]
  change E.map signAt = word n k ↔ Blocks T Q n k
  constructor
  · intro he
    let odds := E.filter (fun j ↦ j%2 == 1)
    have odd {d} (hd : d ∣ Q) : d%2 = 1 := by
      by_contra h
      exact ho.not_two_dvd_nat (dvd_trans (by omega) hd)
    have even (x : ℕ) : (T*x)%2 = 0 := by simp [Nat.mul_mod,hT]
    have mo (d : ℕ) : d ∈ odds ↔ d ∣ Q := by
      change d ∈ E.filter _ ↔ _
      rw [List.mem_filter, em]
      constructor
      · rintro ⟨h, h'⟩
        rcases h with hh | ⟨x,_,rfl⟩
        · exact hh
        · simp [even] at h'
      · intro h
        exact ⟨Or.inl h, by simp [odd h]⟩
    have me : E.filter (fun j ↦ j%2 != 1) = odds.map (T*·) := by
      apply (sorted.filter _).eq_of_mem_iff
      · rw [List.pairwise_map]
        exact (sorted.filter _).imp (fun h ↦ Nat.mul_lt_mul_of_pos_left h hTp)
      · intro j
        simp only [List.mem_map, List.mem_filter, em, mo]
        constructor
        · rintro ⟨h,h'⟩
          rcases h with hh | hh
          · simp [odd hh] at h'
          · obtain ⟨x,hd,rfl⟩ := hh; exact ⟨_,hd,rfl⟩
        · rintro ⟨x,h,rfl⟩
          exact ⟨Or.inr ⟨x,h,rfl⟩,by simp [even]⟩
    have ct : ∀ l : List ℕ, (l.filter (fun j ↦ j%2 == 1)).length = (l.map signAt).count 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => by_cases h : a%2=1 <;> simp [h,signAt,ih]
    have hl : odds.length = k*n := (ct E).trans (by rw [he,word_count])
    obtain ⟨bs,hk',hs,hf⟩ := chunks n k odds hl
    have mem (d : ℕ) : d ∈ bs.flatten ↔ d ∣ Q := hf ▸ mo d
    obtain ⟨signs_eq,odd_eq,even_eq⟩ := load_facts hT ho bs hs (fun d h ↦ (mem d).mp h)
    have eqn : load T bs = E := signLists_unique (by rw [signs_eq,hk',he])
      (by rw [odd_eq,hf]) (by rw [even_eq,me,hf])
    exact ⟨bs,hk',hs,mem,eqn ▸ sorted⟩
  · rintro ⟨bs,hk',hs,mem,hload⟩
    have eqn := sorted.eq_of_mem_iff hload (fun j ↦ (em j).trans (mem_load mem j).symm)
    rw [eqn, (load_facts hT ho bs hs (fun d h ↦ (mem d).mp h)).1,hk']


theorem split_primes (T Q : ℕ) (hQ : 0 < Q) : ∃ A B : ℕ,
    Q = A*B ∧ (∀ p, p.Prime → p ∣ A → p < T) ∧ (∀ p, p.Prime → p ∣ B → T ≤ p) := by
  induction Q using induction_on_primes with
  | zero => omega
  | one => exact ⟨1,1,rfl,by intro p h hd; exact (h.ne_one (Nat.dvd_one.mp hd)).elim,
      by intro p h hd; exact (h.ne_one (Nat.dvd_one.mp hd)).elim⟩
  | prime_mul r z hr ih =>
    obtain ⟨A,B,hfac,hA,hB⟩ := ih (Nat.pos_of_mul_pos_left hQ)
    by_cases h : r < T
    · refine ⟨r*A,B,by rw [hfac,mul_assoc],?_,hB⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with hpr | hpa
      · rcases hr.eq_one_or_self_of_dvd p hpr with hh | rfl
        · exact (hp.ne_one hh).elim
        · exact h
      · exact hA p hp hpa
    · refine ⟨A,r*B,by rw [hfac]; ring,hA,?_⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with hpr | hpb
      · rcases hr.eq_one_or_self_of_dvd p hpr with hh | rfl
        · exact (hp.ne_one hh).elim
        · omega
      · exact hB p hp hpb

theorem index_blocks {T Q n k : ℕ} (hb : Blocks T Q n k) (hk : 0 < k) :
    ∃ (F : Fin k → Finset ℕ) (idx : ℕ → Fin k),
      (∀ i, (F i).card = n) ∧ (∀ i d, d ∈ F i → d ∣ Q) ∧
      (∀ d, d ∣ Q → d ∈ F (idx d)) ∧
      (∀ i x y, x ∈ F i → y ∈ F i → x < T*y) ∧
      (∀ i j, i < j → ∀ x ∈ F i, ∀ y ∈ F j, T*x < y) := by
  classical
  obtain ⟨bs,rfl,sizes,mem,sorted⟩ := hb
  let F := fun i : Fin bs.length ↦ (bs.get i).toFinset
  have allmem : ∀ d, ∃ i, d ∣ Q → d ∈ F i := by
    intro d
    by_cases h : d ∣ Q
    · obtain ⟨b,hb,hd⟩ := List.mem_flatten.mp ((mem d).mpr h)
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨⟨i,hi⟩,fun _ ↦ List.mem_toFinset.mpr hd⟩
    · exact ⟨⟨0,hk⟩,fun hd ↦ (h hd).elim⟩
  choose idx hidx using allmem
  obtain ⟨inside,across⟩ := List.pairwise_flatMap.mp sorted
  have within (i : Fin bs.length) := List.pairwise_append.mp (inside _ (bs.get_mem i))
  refine ⟨F, idx, ?_, ?_, hidx, ?_, ?_⟩
  · intro i
    change (bs.get i).toFinset.card = n
    rw [List.toFinset_card_of_nodup ((within i).1.imp (fun h ↦ h.ne))]
    exact sizes _ (bs.get_mem i)
  · intro i d hd
    exact (mem d).mp (List.mem_flatten.mpr ⟨_,bs.get_mem i,List.mem_toFinset.mp hd⟩)
  · intro i x y hx hy
    exact (within i).2.2 x (List.mem_toFinset.mp hx) _ (List.mem_map.mpr ⟨y,List.mem_toFinset.mp hy,rfl⟩)
  · intro i j hij x hx y hy
    exact List.pairwise_iff_get.mp across i j hij _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hx,rfl⟩))
      y (List.mem_append_left _ (List.mem_toFinset.mp hy))

theorem blocks_arith {T Q n k : ℕ} (hb : Blocks T Q n k) (hQ : 0 < Q)
    (hT : 1 < T) (hn : 0 < n) (hk : 0 < k) :
    ∃ A B : ℕ, Q = A*B ∧ A.Coprime B ∧ A < T ∧ A.divisors.card = n ∧ B.divisors.card = k ∧
      ∀ d e, d ∣ B → e ∣ B → d < e → T*A*d < e := by
  classical
  obtain ⟨F,I,card,divs,mem,within,cross⟩ := index_blocks hb hk
  obtain ⟨A,B,hfac,small,large⟩ := split_primes T Q hQ
  have hA : 0 < A := Nat.pos_of_mul_pos_right (hfac ▸ hQ)
  have hB : 0 < B := Nat.pos_of_mul_pos_left (hfac ▸ hQ)
  have hco := Nat.coprime_of_dvd (m := A) (n := B) fun p hp ha hb ↦
    (small p hp ha).not_ge (large p hp hb)
  have prodD {x d : ℕ} (hx : x ∣ A) (hd : d ∣ B) : x*d ∣ Q := hfac ▸ mul_dvd_mul hx hd
  have bdiv {d : ℕ} (hd : d ∣ B) : d ∣ Q := by simpa using prodD (one_dvd _) hd
  have tle (x : ℕ) : x ≤ T*x := Nat.le_mul_of_pos_left _ (by omega)
  have unique {i : Fin k} {x : ℕ} (hx : x ∈ F i) : I x = i := by
    have hh := mem x (divs _ _ hx)
    rcases lt_trichotomy (I x) i with h | h | h
    · exact ((cross _ _ h _ hh _ hx).not_ge (tle x)).elim
    · exact h
    · exact ((cross _ _ h _ hx _ hh).not_ge (tle x)).elim
  have close {x y : ℕ} (hx : x ∣ Q) (hy : y ∣ Q) (hxy : x ≤ T*y) (hyx : y ≤ T*x) :
      I x = I y := by
    rcases lt_trichotomy (I x) (I y) with h | h | h
    · exact ((cross _ _ h _ (mem x hx) _ (mem y hy)).not_ge hyx).elim
    · exact h
    · exact ((cross _ _ h _ (mem y hy) _ (mem x hx)).not_ge hxy).elim
  -- Multiplying by one small prime at a time keeps the divisor in the same block.
  have same (d : ℕ) (hd : d ∣ B) : ∀ x : ℕ, x ∣ A → I (x*d) = I d := by
    intro x
    induction x using induction_on_primes with
    | zero => simp [hA.ne']
    | one => simp
    | prime_mul p x hp ih =>
      intro hx
      have xdvd := dvd_trans (dvd_mul_left x p) hx
      have hpT := small p hp (dvd_trans (dvd_mul_right p x) hx)
      rw [← ih xdvd]
      apply close (prodD hx hd) (prodD xdvd hd)
      · rw [mul_assoc]; exact Nat.mul_le_mul_right _ hpT.le
      · apply le_trans _ (tle _)
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hp.pos
  -- Every divisor in the block containing one is below T, so it is coprime to B.
  have base : F (I 1) = A.divisors := by
    ext x
    rw [Nat.mem_divisors]
    constructor
    · intro hx
      have hxQ := divs _ _ hx
      have hxpos := Nat.pos_of_dvd_of_pos hxQ hQ
      have hxT : x < T := by simpa using within _ x 1 hx (mem 1 (one_dvd _))
      have hc := Nat.coprime_of_dvd (m := x) (n := B) fun p hp hpx hpb ↦
        (hxT.trans_le (large p hp hpb)).not_ge (Nat.le_of_dvd hxpos hpx)
      exact ⟨hc.dvd_of_dvd_mul_right (hfac ▸ hxQ),hA.ne'⟩
    · rintro ⟨hx,_⟩
      have hi : I x = I 1 := by simpa using same 1 (one_dvd _) x hx
      rw [← hi]
      exact mem x (dvd_trans hx (hfac ▸ dvd_mul_right A B))
  have cn : A.divisors.card = n := base ▸ card _
  have hAT : A < T := by
    have hAm : A ∈ F (I 1) := base ▸ Nat.mem_divisors.mpr ⟨dvd_refl _,hA.ne'⟩
    simpa using within _ A 1 hAm (mem _ (one_dvd _))
  -- A translated copy of the base block already has the full cardinality of its block.
  have fiber (d : ℕ) (hd : d ∣ B) :
      A.divisors.image (· * d) = F (I d) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have hx' := Nat.dvd_of_mem_divisors hx
      rw [← same d hd x hx']
      exact mem _ (prodD hx' hd)
    · rw [Finset.card_image_of_injective _ (mul_left_injective₀
          (Nat.pos_of_dvd_of_pos hd hB).ne'),cn,card]
  have inj {d e : ℕ} (hd : d ∣ B) (he : e ∣ B) (hi : I d = I e) : d = e := by
    have get {u v : ℕ} (hu : u ∣ B) (hv : v ∣ B) (h : I u = I v) : u ∣ v := by
      have hm := mem v (bdiv hv)
      rw [← h, ← fiber u hu] at hm
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
      exact dvd_mul_left _ _
    exact Nat.dvd_antisymm (get hd he hi) (get he hd hi.symm)
  have surj : Function.Surjective (fun d : B.divisors ↦ I d.val) := by
    intro i
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [card]; exact hn : 0 < (F i).card)
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (hfac ▸ divs _ _ hx)
    exact ⟨⟨b,Nat.mem_divisors.mpr ⟨hb,hB.ne'⟩⟩,(same b hb a ha).symm.trans (unique hx)⟩
  have hc := Fintype.card_of_bijective ⟨fun x y h ↦ Subtype.ext (inj (Nat.dvd_of_mem_divisors x.prop)
    (Nat.dvd_of_mem_divisors y.prop) h),surj⟩
  refine ⟨A,B,hfac,hco,hAT,cn,by simpa using hc,?_⟩
  intro d e hd he hde
  have hlt : I d < I e := by
    rcases lt_trichotomy (I d) (I e) with h | h | h
    · exact h
    · exact (hde.ne (inj hd he h)).elim
    · have h' := cross _ _ h _ (mem e (bdiv he)) _ (mem d (bdiv hd))
      exact (hde.not_ge ((tle _).trans h'.le)).elim
  have hx := mem _ (prodD (dvd_refl A) hd)
  rw [same d hd A (dvd_refl _)] at hx
  simpa [mul_assoc] using cross _ _ hlt _ hx _ (mem e (bdiv he))


theorem arith_blocks {T A B : ℕ} (hT : 1 < T) (hA : 0 < A) (hB : 0 < B) (hAT : A < T)
    (gap : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
      (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → T*A*d < e) :
    Blocks T (A*B) A.divisors.card B.divisors.card := by
  classical
  have allgap {d e : ℕ} (hd : d ∣ B) (he : e ∣ B) (hde : d < e) : T*A*d < e := by
    have h : ∃ z, z ∣ B ∧ d < z := ⟨e,he,hde⟩
    have sp := Nat.find_spec h
    apply (gap d _ hd sp.1 sp.2 (fun c hc hcc ↦ Nat.find_min h hcc.2 ⟨hc,hcc.1⟩)).trans_le
    exact Nat.find_min' h ⟨he,hde⟩
  let as := A.divisors.sort (· ≤ ·)
  let ds := B.divisors.sort (· ≤ ·)
  let block := fun d : ℕ ↦ as.map (· * d)
  have ha (u : ℕ) : u ∈ as ↔ u ∣ A := by simp [as,hA.ne']
  have hd (d : ℕ) : d ∈ ds ↔ d ∣ B := by simp [ds,hB.ne']
  have dspos {d : ℕ} (hm : d ∈ ds) : 0 < d := Nat.pos_of_dvd_of_pos ((hd d).mp hm) hB
  have low {d x : ℕ} (hx : x ∈ block d) : d ≤ x := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos ((ha _).mp hu) hA)
  have high {d x : ℕ} (hx : x ∈ block d) : x ≤ A*d := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hA ((ha _).mp hu))
  have lowL {d x : ℕ} (hx : x ∈ loadBlock T (block d)) : d ≤ x := by
    rcases List.mem_append.mp hx with h | h
    · exact low h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact (low hu).trans (Nat.le_mul_of_pos_left _ (by omega))
  have highL {d x : ℕ} (hx : x ∈ loadBlock T (block d)) : x ≤ T*A*d := by
    rw [mul_assoc]
    rcases List.mem_append.mp hx with h | h
    · exact (high h).trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact Nat.mul_le_mul_left _ (high hu)
  refine ⟨ds.map block, by simp [ds], ?_, ?_, ?_⟩
  · intro b h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    simp [block,as]
  · intro x
    simp only [List.mem_flatten,List.mem_map]
    constructor
    · rintro ⟨_,⟨d,hdm,rfl⟩,hx⟩
      obtain ⟨u,hum,rfl⟩ := List.mem_map.mp hx
      exact mul_dvd_mul ((ha _).mp hum) ((hd _).mp hdm)
    · intro h
      obtain ⟨u,d,hu,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
      exact ⟨block d,⟨_,(hd _).mpr hb,rfl⟩,List.mem_map.mpr ⟨_,(ha _).mpr hu,rfl⟩⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro b hm
      obtain ⟨d,hdm,rfl⟩ := List.mem_map.mp hm
      have hblock : (block d).Pairwise (· < ·) := List.pairwise_map.mpr
        (A.divisors.sortedLT_sort.pairwise.imp (fun h ↦ Nat.mul_lt_mul_of_pos_right h (dspos hdm)))
      apply List.pairwise_append.mpr
      refine ⟨hblock,List.pairwise_map.mpr (hblock.imp (fun h ↦ Nat.mul_lt_mul_of_pos_left h (by omega))),?_⟩
      intro x hx y hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact (high hx).trans_lt ((Nat.mul_lt_mul_of_pos_right hAT (dspos hdm)).trans_le
        (Nat.mul_le_mul_left _ (low hv)))
    · apply List.pairwise_map.mpr
      apply B.divisors.sortedLT_sort.pairwise.imp_of_mem
      intro d e hdm hem hde x hx y hy
      exact (highL hx).trans_lt ((allgap ((hd _).mp hdm) ((hd _).mp hem) hde).trans_le (lowL hy))

end Width367

theorem OMA.solution : OMA.R_oeis_a367377_R1.H1 := by
  intro n k m hn hk hm
  constructor
  · intro h
    obtain ⟨a,Q,ho,hfac⟩ := Width367.exists_two_pow_mul_odd m hm
    have hQ : 0 < Q := by obtain ⟨u,hu⟩ := ho; omega
    have hT : 1 < 2^(a+1) := by
      rw [pow_succ']
      have : 0 < 2^a := by positivity
      omega
    obtain ⟨A,B,hq,hco,hAT,hAn,hBk,hg⟩ := Width367.blocks_arith
      ((Width367.pattern_iff_blocks hm ho hfac hn hk).mp h) hQ hT hn hk
    refine ⟨a,A,B,ho.of_dvd_nat (hq ▸ dvd_mul_right A B),
      ho.of_dvd_nat (hq ▸ dvd_mul_left B A),hco,by rw [hfac,hq,mul_assoc],hAT,hAn,hBk,?_⟩
    intro d e hd he hde _
    exact hg d e hd he hde
  · rintro ⟨a,A,B,hA,hB,_,hmul,hAT,rfl,rfl,gap⟩
    have hfac : m = 2^a*(A*B) := by rw [hmul,mul_assoc]
    apply (Width367.pattern_iff_blocks hm (hA.mul hB) hfac hn hk).mpr
    have hAp : 0 < A := by obtain ⟨u,hu⟩ := hA; omega
    have hBp : 0 < B := by obtain ⟨u,hu⟩ := hB; omega
    exact Width367.arith_blocks (by omega) hAp hBp hAT gap
