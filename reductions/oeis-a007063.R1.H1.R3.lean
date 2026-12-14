import OMAReductions.R_oeis_a007063_R1

-- Reduction oeis-a007063.R1.H1.R3 of step oeis-a007063.R1.H1
-- Credit: @Eloitor

namespace OMA.R_oeis_a007063_R1_H1_R3

/- At time t, write n = i+t. A length t binary word b has residual
   2^t*d - ∑ j<t, 2^(t-1-j) * (4*(i+j)+3) * b j.
   Keep the words with residual in [0,4*n+7]. Appending a digit doubles the
   residual and optionally subtracts 4*n+3. Membership in the interval
   automatically holds for all earlier prefixes.

   The two possible encodings of column p are 2*n+3-p and 2*n+4+p.
   Until the first visit to column 1 or the diagonal there is just one
   viable residual. Column 1 gives children at distances 1 and 7 from
   the ends. Following the latter restarts the problem with seed 7.
   A diagonal hit instead gives a central residual one step later.
   The binary unfolding builds on the modular encoding in the team note
   by @yy5652-hash. -/

/-- Coverage by weighted subset sums. The offset c allows just four
consecutive values. Each fixed subset and depth gives a linear equation
in the starting row i. -/
def H1 : Prop :=
  ∀ i d : ℕ, 1 ≤ i → 4 ≤ d → d ≤ 7 → d ≤ 2*i+2 →
    ∃ t c : ℕ, c ≤ 3 ∧ ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      2*(i+t)+2+c + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d

/-- No infinite chain of pairs of exceptional returns for seed 7.
Each edge is tested at a single depth. In each pair, the larger gap
must satisfy the separation bound proved below. -/
def H2 : Prop :=
  let edge := fun k i : ℕ => 3 ≤ i ∧ ∃ t : ℕ,
    k = i+t+1 ∧ ∃ e : ℕ, (e = 2*k ∨ e = 2*k+3) ∧
      ∀ x : ℕ, x ≤ 4*(i+t)+7 →
        ((∃ B : Finset ℕ, B ⊆ Finset.range t ∧
          x + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*7) ↔ x = e)
  WellFounded (fun l i : ℕ => ∃ k : ℕ, edge k i ∧ edge l k ∧
    2*i*k < (l-i)*(2^max (k-i-1) (l-k-1)*7))

lemma weight_step (i t : ℕ) (B : Finset ℕ) (hb : B ⊆ Finset.range t) :
    (∑ j ∈ B, 2^(t+1-1-j) * (4*(i+j)+3)) =
    2 * (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp (hb hj)
  rw [show t+1-1-j = t-1-j+1 by omega, pow_succ]
  ring

lemma extend_word (i t d r s : ℕ)
    (word : ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      r + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d)
    (digit : s = 2*r ∨ s + (4*(i+t)+3) = 2*r) :
    ∃ B : Finset ℕ, B ⊆ Finset.range (t+1) ∧
      s + (∑ j ∈ B, 2^(t+1-1-j) * (4*(i+j)+3)) = 2^(t+1)*d := by
  obtain ⟨B, hb, hr⟩ := word
  have sub : B ⊆ Finset.range (t+1) := hb.trans (Finset.range_mono (by omega))
  have ht : t ∉ B := fun h => (Nat.lt_irrefl t) (Finset.mem_range.mp (hb h))
  rw [pow_succ', mul_assoc]
  rcases digit with h | h
  · refine ⟨B, sub, ?_⟩
    rw [weight_step i t B hb]
    omega
  · refine ⟨insert t B, Finset.insert_subset (Finset.mem_range.mpr (by omega)) sub, ?_⟩
    rw [Finset.sum_insert ht, weight_step i t B hb,
      show t+1-1-t = 0 by omega, pow_zero, one_mul]
    omega

lemma trim_word (i t d x : ℕ) (hx : x ≤ 4*(i+t+1)+7)
    (word : ∃ B : Finset ℕ, B ⊆ Finset.range (t+1) ∧
      x + (∑ j ∈ B, 2^(t+1-1-j) * (4*(i+j)+3)) = 2^(t+1)*d) :
    ∃ r : ℕ, r ≤ 4*(i+t)+7 ∧ (x = 2*r ∨ x + (4*(i+t)+3) = 2*r) ∧
      ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
        r + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d := by
  obtain ⟨B, hb, he⟩ := word
  have sub : B.erase t ⊆ Finset.range t := by
    intro j hj
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    have := Finset.mem_range.mp (hb hj')
    exact Finset.mem_range.mpr (by omega)
  rw [pow_succ', mul_assoc] at he
  let w := ∑ j ∈ B.erase t, 2^(t-1-j) * (4*(i+j)+3)
  have he' : x + 2*w = 2*(2^t*d) ∨ x + (2*w + (4*(i+t)+3)) = 2*(2^t*d) := by
    by_cases ht : t ∈ B
    · right
      rw [← Finset.sum_erase_add _ _ ht, weight_step i t _ sub,
        show t+1-1-t = 0 by omega, pow_zero, one_mul] at he
      exact he
    · left
      rw [Finset.erase_eq_of_notMem ht] at sub
      rw [weight_step i t B sub] at he
      simpa only [w, Finset.erase_eq_of_notMem ht] using he
  exact ⟨2^t*d-w, by omega, by omega, B.erase t, sub, by change 2^t*d-w+w = _; omega⟩

lemma lift_digit (n p r : ℕ) (hp : 1 < p) (hu : p < 2*n) (hne : p ≠ n)
    (enc : r + p = 2*n+3 ∨ r = 2*n+4+p) :
    let q := if p < n then 2*(n-p) else 2*(p-n)-1
    0 < q ∧ q < 2*(n+1) ∧
    ∃ s : ℕ, (s + q = 2*(n+1)+3 ∨ s = 2*(n+1)+4+q) ∧
      (s = 2*r ∨ s + (4*n+3) = 2*r) ∧ ∀ x : ℕ, x ≤ 4*(n+1)+7 →
        (x = 2*r ∨ x + (4*n+3) = 2*r) → x = s := by
  dsimp only
  split <;> refine ⟨by omega, by omega, ?_⟩ <;> rcases enc with h | h
  all_goals first
    | exact ⟨2*r, by omega, Or.inl rfl, by intros; omega⟩
    | exact ⟨2*r-(4*n+3), by omega, by omega, by intros; omega⟩

lemma scale_digit (n i r s z : ℕ) (hin : i ≤ n)
    (bounds : ∃ a : ℕ, r + 4*i*a ≤ z ∧ z ≤ r + 4*n*a)
    (digit : s = 2*r ∨ s + (4*n+3) = 2*r) :
    ∃ a : ℕ, s + 4*i*a ≤ 2*z ∧ 2*z ≤ s + 4*(n+1)*a := by
  obtain ⟨a, ha, hb⟩ := bounds
  rcases digit with h | h
  · refine ⟨2*a, ?_⟩
    rw [show 4*i*(2*a) = 2*(4*i*a) by ring,
        show 4*(n+1)*(2*a) = 2*(4*n*a)+8*a by ring]
    omega
  · refine ⟨2*a+1, ?_⟩
    rw [show 4*i*(2*a+1) = 2*(4*i*a)+4*i by ring,
        show 4*(n+1)*(2*a+1) = 2*(4*n*a)+8*a+4*n+4 by ring]
    omega

lemma scale_return (i t d e : ℕ) (hd : d ≤ 2*i+2)
    (edge : e = 2*(i+t+1) ∨ e = 2*(i+t+1)+3)
    (bounds : ∃ a : ℕ, e + 4*i*a ≤ 2^t*d ∧ 2^t*d ≤ e + 4*(i+t)*a) :
    ∃ a : ℕ, 2*i*a < 2^t*d ∧ 2^t*d ≤ 2*(i+t+1)*a := by
  obtain ⟨a, ha, hb⟩ := bounds
  have he : e = 2*(i+t+1) ∨ 1 ≤ a := by
    by_cases hz : a = 0
    · subst a
      simp only [mul_zero, add_zero] at ha hb
      cases t with
      | zero => simp only [pow_zero, one_mul] at ha; omega
      | succ t =>
        rw [pow_succ', mul_assoc] at ha hb
        omega
    · omega
  refine ⟨2*a+1, ?_⟩
  rw [show 2*i*(2*a+1) = 4*i*a+2*i by ring,
      show 2*(i+t+1)*(2*a+1) = 4*(i+t)*a+4*a+2*(i+t+1) by ring]
  omega

/-- Until a trajectory visits column 1 or hits the diagonal, the viable
residuals form a singleton. The auxiliary integer a tracks the unweighted
binary value of the prefix and gives bounds on its weighted sum. -/
lemma forced_prefix (i d : ℕ) (f : ℕ → ℕ)
    (start : d + f 0 = 2*i+3) (hp : 0 < f 0) (hu : f 0 < 2*i)
    (step : ∀ t, f (t+1) =
      if f t = 0 ∨ f t = i+t then 0
      else if f t < i+t then 2*(i+t-f t) else 2*(f t-(i+t))-1)
    (t : ℕ) (avoid : ∀ u < t, f u ≠ i+u) (before : ∀ u < t, f u ≠ 1) :
    0 < f t ∧ f t < 2*(i+t) ∧
    ∃ r : ℕ, (r + f t = 2*(i+t)+3 ∨ r = 2*(i+t)+4+f t) ∧
      (∃ a : ℕ, r + 4*i*a ≤ 2^t*d ∧ 2^t*d ≤ r + 4*(i+t)*a) ∧
      ∀ x : ℕ, x ≤ 4*(i+t)+7 →
        ((∃ B : Finset ℕ, B ⊆ Finset.range t ∧
          x + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d) ↔ x = r) := by
  induction t with
  | zero =>
    refine ⟨hp, hu, d, Or.inl start, ⟨0, by simp⟩, ?_⟩
    intro x hx
    simp
  | succ t ih =>
    obtain ⟨hpos, hlt, r, enc, hle, uniq⟩ :=
      ih (fun u hu => avoid u (by omega)) (fun u hu => before u (by omega))
    have hne := before t (by omega)
    have h := step t
    rw [if_neg (by have := avoid t (by omega); omega)] at h
    obtain ⟨hq, hqu, s, henc, hs, hsuniq⟩ :=
      lift_digit (i+t) (f t) r (by omega) hlt (avoid t (by omega)) enc
    rw [h, ← Nat.add_assoc]
    refine ⟨hq, hqu, s, henc, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact scale_digit (i+t) i r s (2^t*d) (by omega) hle hs
    intro x hx
    constructor
    · intro hw
      obtain ⟨y, hy, digit, word⟩ := trim_word i t d x hx hw
      have eq := (uniq y hy).mp word
      exact hsuniq x hx (eq ▸ digit)
    · rintro rfl
      exact extend_word i t d r _ ((uniq r (by omega)).mpr rfl) hs

/-- A central subset sum forces an actual diagonal hit by depth t
when the scaled seed lies between consecutive denominator intervals.
This test uses neither of the open hypotheses. -/
theorem hit_of_gap (i d t m : ℕ) (f : ℕ → ℕ)
    (start : d + f 0 = 2*i+3) (hp : 0 < f 0) (hu : f 0 < 2*i)
    (step : ∀ u, f (u+1) =
      if f u = 0 ∨ f u = i+u then 0
      else if f u < i+u then 2*(i+u-f u) else 2*(f u-(i+u))-1)
    (lo : 4*(i+t)*m < 2^t*d) (hi : 2^t*d ≤ 4*i*(m+1))
    (x : ℕ) (center : x = 2*(i+t)+3 ∨ x = 2*(i+t)+4)
    (word : ∃ B : Finset ℕ, B ⊆ Finset.range t ∧
      x + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d) :
    ∃ u < t, f u = i+u := by
  by_contra! avoid
  have before : ∀ u < t, f u ≠ 1 := by
    intro v hv hone
    have visit : ∃ u, f u = 1 := ⟨v, hone⟩
    let u := Nat.find visit
    have hut : u < t := lt_of_le_of_lt (Nat.find_min' visit hone) hv
    have hu1 : f u = 1 := Nat.find_spec visit
    obtain ⟨_, _, e, enc, bounds, _⟩ :=
      forced_prefix i d f start hp hu step u (fun j hj => avoid j (by omega))
        (fun j hj => Nat.find_min visit hj)
    obtain ⟨a, lower, upper⟩ := scale_return i u d e (by omega) (by omega) bounds
    let q := t-(u+1)
    let b := a*2^q
    have scale : 2^t*d = 2^u*d * 2^(q+1) := by
      rw [mul_right_comm, ← pow_add, show u+(q+1) = t by dsimp [q]; omega]
    have lb : 4*i*b < 2^t*d := by
      rw [scale, show 4*i*b = 2*i*a * 2^(q+1) by dsimp [b]; rw [pow_succ]; ring]
      exact Nat.mul_lt_mul_of_pos_right lower (by positivity)
    have ub : 2^t*d ≤ 4*(i+t)*b := by
      rw [scale, show 4*(i+t)*b = 2*(i+t)*a * 2^(q+1) by dsimp [b]; rw [pow_succ]; ring]
      exact Nat.mul_le_mul_right _ (upper.trans (Nat.mul_le_mul_right _ (by omega)))
    rcases le_or_gt b m with small | large
    · exact lo.not_ge (ub.trans (Nat.mul_le_mul_left _ small))
    · exact lb.not_ge (hi.trans (Nat.mul_le_mul_left _ large))
  obtain ⟨pos, _, r, enc, _, unique⟩ := forced_prefix i d f start hp hu step t avoid before
  have := (unique x (by omega)).mp word
  omega

/-- The singleton subset containing the last index gives a family of
hits for every seed with 2^t*d = 6*(i+t)+2 and i ≥ 3*t+1. -/
theorem singleton_hit (i d t : ℕ) (f : ℕ → ℕ)
    (start : d + f 0 = 2*i+3) (hp : 0 < f 0) (hu : f 0 < 2*i)
    (step : ∀ u, f (u+1) =
      if f u = 0 ∨ f u = i+u then 0
      else if f u < i+u then 2*(i+u-f u) else 2*(f u-(i+u))-1)
    (ht : 0 < t) (hi : 3*t+1 ≤ i) (eq : 2^t*d = 6*(i+t)+2) :
    ∃ u < t, f u = i+u := by
  apply hit_of_gap i d t 1 f start hp hu step (by omega) (by omega) _ (Or.inl rfl)
  refine ⟨{t-1}, Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
  rw [Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  omega

/-- For seed 4 this gives a distinct, unbounded family of starting rows.
It begins with 78, 332 and 1354 for t equal to 7, 9 and 11. -/
theorem right_edge_family (k : ℕ) :
    let t := 2*k+7
    ∃ i : ℕ, 3*t+1 ≤ i ∧ 2^t*4 = 6*(i+t)+2 ∧
      ∀ f : ℕ → ℕ, f 0 = 2*i-1 →
        (∀ u, f (u+1) =
          if f u = 0 ∨ f u = i+u then 0
          else if f u < i+u then 2*(i+u-f u) else 2*(f u-(i+u))-1) →
        ∃ u < t, f u = i+u := by
  have rows (j : ℕ) : ∃ i : ℕ, 3*(2*j+7)+1 ≤ i ∧
      2^(2*j+7)*4 = 6*(i+(2*j+7))+2 := by
    induction j with
    | zero => exact ⟨78, by decide, by decide⟩
    | succ j ih =>
      obtain ⟨i, hi, he⟩ := ih
      refine ⟨4*i+3*(2*j+7)-1, by omega, ?_⟩
      rw [show 2*(j+1)+7 = (2*j+7)+2 by omega, pow_add, show (2:ℕ)^2 = 4 by decide]
      omega
  obtain ⟨i, hi, he⟩ := rows k
  refine ⟨i, hi, he, ?_⟩
  intro f hf step
  exact singleton_hit i 4 (2*k+7) f (by omega) (by omega) (by omega) step (by omega) hi he

/-- The first visit to column one gives a singleton test at its own depth. -/
lemma first_visit (branch : H1) (i d : ℕ) (hi : 1 ≤ i) (hd : 4 ≤ d) (hd' : d ≤ 7)
    (f : ℕ → ℕ) (start : d + f 0 = 2*i+3) (hp : 0 < f 0) (hu : f 0 < 2*i)
    (step : ∀ t, f (t+1) =
      if f t = 0 ∨ f t = i+t then 0
      else if f t < i+t then 2*(i+t-f t) else 2*(f t-(i+t))-1)
    (avoid : ∀ t, f t ≠ i+t) :
    ∃ t : ℕ, f t = 1 ∧ (∃ a : ℕ, 2*i*a < 2^t*d ∧ 2^t*d ≤ 2*(i+t+1)*a) ∧
      ∃ e : ℕ, (e = 2*(i+t+1) ∨ e = 2*(i+t+1)+3) ∧
        ∀ x : ℕ, x ≤ 4*(i+t)+7 →
          ((∃ B : Finset ℕ, B ⊆ Finset.range t ∧
            x + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*d) ↔ x = e) := by
  have visit : ∃ t, f t = 1 := by
    by_contra! no
    obtain ⟨t, c, hc, word⟩ := branch i d hi hd hd' (by omega)
    obtain ⟨ht, _, r, enc, _, uniq⟩ :=
      forced_prefix i d f start hp hu step t (fun u _ => avoid u) (fun u _ => no u)
    have heq := (uniq (2*(i+t)+2+c) (by omega)).mp word
    have hne := no t
    omega
  obtain ⟨_, _, e, enc, bound, uniq⟩ :=
    forced_prefix i d f start hp hu step (Nat.find visit) (fun u _ => avoid u)
      (fun u h => Nat.find_min visit h)
  have he := Nat.find_spec visit
  exact ⟨Nat.find visit, he, scale_return i _ d e (by omega) (by omega) bound, e, by omega, uniq⟩

/-- Two consecutive intervals containing quotients of powers of two
times the same seed have a quantitative separation. Scale both numerators
to the larger power. The resulting integer denominators must differ. -/
lemma spacing (i k l d t u : ℕ) (hik : i < k)
    (left : ∃ a : ℕ, 2*i*a < 2^t*d ∧ 2^t*d ≤ 2*k*a)
    (right : ∃ b : ℕ, 2*k*b < 2^u*d ∧ 2^u*d ≤ 2*l*b) :
    2*i*k < (l-i)*(2^max t u*d) := by
  let m := max t u
  have scale (x y v : ℕ) (hv : v ≤ m)
      (w : ∃ a : ℕ, 2*x*a < 2^v*d ∧ 2^v*d ≤ 2*y*a) :
      ∃ a : ℕ, 2*x*a < 2^m*d ∧ 2^m*d ≤ 2*y*a := by
    obtain ⟨a, ha, hb⟩ := w
    have eq : 2^m*d = 2^v*d*2^(m-v) := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hv]
    refine ⟨a*2^(m-v), ?_⟩
    rw [eq, ← mul_assoc, ← mul_assoc (2*y)]
    exact ⟨Nat.mul_lt_mul_of_pos_right ha (by positivity), Nat.mul_le_mul_right _ hb⟩
  obtain ⟨a, ha, ha'⟩ := scale i k t (le_max_left _ _) left
  obtain ⟨b, hb, hb'⟩ := scale k l u (le_max_right _ _) right
  have hba : b+1 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*k) (show a ≤ b by omega)
    omega
  have small : 2*i < (l-i)*(2*b) := by
    have := (Nat.mul_le_mul_left (2*i) hba).trans_lt (ha.trans_le hb')
    rw [Nat.sub_mul]
    rw [show l*(2*b) = 2*l*b by ring, show i*(2*b) = 2*i*b by ring]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  calc
    2*i*k < (l-i)*(2*b)*k := Nat.mul_lt_mul_of_pos_right small (by omega)
    _ = (l-i)*(2*k*b) := by ring
    _ ≤ (l-i)*(2^m*d) := Nat.mul_le_mul_left _ hb.le

lemma restart (i : ℕ) (f : ℕ → ℕ)
    (step : ∀ t, f (t+1) =
      if f t = 0 ∨ f t = i+t then 0
      else if f t < i+t then 2*(i+t-f t) else 2*(f t-(i+t))-1)
    (avoid : ∀ t, f t ≠ i+t) (t : ℕ) (one : f t = 1) (hi : 1 ≤ i) :
    3 ≤ i+t+1 ∧ 7 + f (t+1) = 2*(i+t+1)+3 := by
  have := avoid t
  rw [step t, if_neg (by omega), if_pos (by omega : f t < i+t)]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1.H1 := by
  intro branch wf i p hi hp hu hed f hf step
  by_contra! avoid
  unfold H2 at wf
  let edge := fun k i : ℕ => 3 ≤ i ∧ ∃ t : ℕ,
    k = i+t+1 ∧ ∃ e : ℕ, (e = 2*k ∨ e = 2*k+3) ∧
      ∀ x : ℕ, x ≤ 4*(i+t)+7 →
        ((∃ B : Finset ℕ, B ⊆ Finset.range t ∧
          x + (∑ j ∈ B, 2^(t-1-j) * (4*(i+j)+3)) = 2^t*7) ↔ x = e)
  let live := fun j u : ℕ => 3 ≤ j ∧ j = i+u ∧ 7 + f u = 2*j+3
  -- Each exceptional visit starts another trajectory with seed 7.
  have advance : ∀ j u : ℕ, live j u →
      ∃ k v : ℕ, live k v ∧ edge k j ∧
        ∃ a : ℕ, 2*j*a < 2^(k-j-1)*7 ∧ 2^(k-j-1)*7 ≤ 2*k*a := by
    rintro j u ⟨hj, hju, hs⟩
    let g := fun t => f (u+t)
    have gs (t : ℕ) : g (t+1) =
        if g t = 0 ∨ g t = j+t then 0
        else if g t < j+t then 2*(j+t-g t) else 2*(g t-(j+t))-1 := by
      dsimp only [g]
      rw [← Nat.add_assoc, step (u+t), hju, Nat.add_assoc i]
    have ga (t : ℕ) : g t ≠ j+t := by
      rw [hju, Nat.add_assoc]
      exact avoid _
    have g0 : 7 + g 0 = 2*j+3 := hs
    obtain ⟨t, one, bound, unique⟩ :=
      first_visit branch j 7 (by omega) (by decide) le_rfl g g0 (by omega) (by omega) gs ga
    obtain ⟨hk, hnew⟩ := restart j g gs ga t one (by omega)
    refine ⟨j+t+1, u+(t+1), ⟨hk, by omega, hnew⟩, ⟨hj, t, rfl, unique⟩, ?_⟩
    rwa [show j+t+1-j-1 = t by omega]
  -- Pair consecutive visits to apply the denominator separation bound.
  have stop : ∀ j u : ℕ, live j u → False := by
    intro j
    induction j using wf.induction with
    | _ j ih =>
      intro u hu
      obtain ⟨k, v, hv, e, left⟩ := advance j u hu
      obtain ⟨l, w, hw, e', right⟩ := advance k v hv
      have hjk : j < k := by obtain ⟨_, t, ht, _⟩ := e; omega
      exact ih l ⟨k, e, e', spacing j k l 7 _ _ hjk left right⟩ w hw
  obtain ⟨t, one, _⟩ :=
    first_visit branch i (2*i+3-p) hi (by omega) (by omega) f
      (by omega) (by omega) (by omega) step avoid
  obtain ⟨hk, hnew⟩ := restart i f step avoid t one hi
  exact stop (i+t+1) (t+1) ⟨hk, by omega, hnew⟩

end OMA.R_oeis_a007063_R1_H1_R3
