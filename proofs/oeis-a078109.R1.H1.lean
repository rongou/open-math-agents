import OMAReductions.R_oeis_a078109_R1


-- Step oeis-a078109.R1.H1: hypothesis H1 of reduction oeis-a078109.R1.
-- The body below is the merged root proof proofs/oeis-a078109.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a078109_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-!
# The square-root law for the absolute-value recurrence of OEIS A078109

For even seeds the proof groups crossings where the two-step difference changes sign.
A bounded collection of integer identities controls the total delay. For odd seeds,
a stable nonzero difference would make one of the two parity subsequences negative.
-/

open OMA.S_oeis_a078109

namespace RecurrenceCycle

private theorem difference_step (d y : ℤ) (hy : 0 < y) :
    |(|d-y| - y)| ≤ |d| ∧ (|(|d-y| - y)| = |d| → |d-y| - y = -d) := by
  by_cases h : d ≤ y
  · rw [abs_of_nonpos (by omega : d-y ≤ 0)]
    simp
  · rw [abs_of_nonneg (by omega : 0 ≤ d-y), abs_of_pos (by omega : 0 < d)]
    have hs : |d-y-y| < d := by rw [abs_lt]; omega
    exact ⟨hs.le, fun he => (ne_of_lt hs he).elim⟩

/-- Every strictly positive integer orbit eventually has period dividing two. -/
theorem positive_orbit (s : ℕ → ℤ) (hp : ∀ k, 0 < s k)
    (rec : ∀ k, s (k+3) = |s (k+2) - s (k+1) - s k|) :
    ∃ t, ∀ k ≥ t, s (k+2) = s k := by
  classical
  let d (k : ℕ) := s (k+2) - s k
  have step (k : ℕ) : d (k+1) = |d k - s (k+1)| - s (k+1) := by
    change s (k+3) - s (k+1) = |s (k+2) - s k - s (k+1)| - s (k+1)
    rw [rec]
    congr 2
    ring
  have hnext (k : ℕ) : |d (k+1)| ≤ |d k| ∧ (|d (k+1)| = |d k| → d (k+1) = -d k) := by
    rw [step]
    exact difference_step _ _ (hp _)
  have hn : Antitone (fun k => (d k).natAbs) := by
    apply antitone_nat_of_succ_le
    intro k
    have hh := (hnext k).1
    simpa only [← Int.natCast_natAbs, Nat.cast_le] using hh
  have exists_value : ∃ m : ℕ, ∃ k, (d k).natAbs = m := ⟨_, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec exists_value
  have flat (k : ℕ) (hk : t ≤ k) : (d k).natAbs = Nat.find exists_value :=
    le_antisymm ((hn hk).trans_eq ht) (Nat.find_min' exists_value ⟨k,rfl⟩)
  have flip (k : ℕ) (hk : t ≤ k) : d (k+1) = -d k := by
    apply (hnext k).2
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, flat _ (by omega), flat _ hk]
  have repeat_two (k : ℕ) (hk : t ≤ k) : d (k+2) = d k := by
    rw [flip (k+1) (by omega), flip k hk, neg_neg]
  have travel (k : ℕ) (hk : t ≤ k) (r : ℕ) :
      d (k+2*r) = d k ∧ s (k+2*r) = s k + (r:ℤ)*d k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show k+2*(r+1)=k+2*r+2 by omega]
      constructor
      · rw [repeat_two _ (by omega), ih.1]
      · have he : s (k+2*r+2) = s (k+2*r) + d (k+2*r) := by dsimp [d]; ring
        rw [he, ih.1, ih.2]
        push_cast
        ring
  have nonneg (k : ℕ) (hk : t ≤ k) : 0 ≤ d k := by
    by_contra! h
    let r := (s k).natAbs + 1
    have hr : (r:ℤ) = s k + 1 := by simp [r, abs_of_pos (hp k)]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (r:ℤ) by positivity)
      (show d k + 1 ≤ 0 by omega)
    have hv := (travel k hk r).2
    have hpositive := hp (k+2*r)
    linarith
  refine ⟨t, fun k hk => ?_⟩
  have h1 := nonneg k hk
  have h2 := nonneg (k+1) (by omega)
  rw [flip k hk] at h2
  dsimp [d] at h1 h2
  omega

private def term (n k : ℕ) : ℤ := u (2*n+1) (k+1)

private theorem term_step (n k : ℕ) : term n (k+3) =
    |term n (k+2) - term n (k+1) - term n k| := by
  change ((Int.natAbs ((u (2*n+1) (k+3) : ℤ) - u (2*n+1) (k+2) - u (2*n+1) (k+1)) : ℕ) : ℤ) = _
  rw [Int.natCast_natAbs]
  rfl

theorem odd_settles (n : ℕ) : ∃ m : ℕ, ∀ k ≥ m, u (2*n+1) (k+2) = u (2*n+1) k := by
  have par (k : ℕ) : term n k % 2 = 1 ∧ term n (k+1) % 2 = 1 ∧ term n (k+2) % 2 = 1 := by
    induction k with
    | zero => simp [term, u]
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [term_step]
      rcases le_total 0 (term n (k+2) - term n (k+1) - term n k) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
  have hp (k : ℕ) : 0 < term n k := by
    have h := (par k).1
    have hn : 0 ≤ term n k := by unfold term; positivity
    omega
  obtain ⟨t, ht⟩ := positive_orbit (term n) hp (term_step n)
  refine ⟨t+1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hh := ht j (by omega)
  unfold term at hh
  exact_mod_cast hh

end RecurrenceCycle

open OMA.S_oeis_a078109

namespace RecurrenceClock

def Orbit (s : ℕ → ℕ) : Prop :=
  ∀ k, s (k+3) = Nat.dist (s (k+2)) (s (k+1) + s k)

def At (s : ℕ → ℕ) (k x y d : ℕ) : Prop :=
  s k = x ∧ s (k+1) = y ∧ s (k+2) = x+d

theorem source_orbit (seed : ℕ) : Orbit (fun k => u seed (k+1)) := by
  intro k
  change Int.natAbs ((u seed (k+3) : ℤ) - u seed (k+2) - u seed (k+1)) =
    Nat.dist (u seed (k+3)) (u seed (k+2) + u seed (k+1))
  unfold Nat.dist
  omega

theorem source_initial {n : ℕ} (hn : 1 ≤ n) :
    At (fun k => u (2*n) (k+1)) 0 1 1 (2*n-1) := by
  simp [At, u]
  omega

theorem normal_two {s : ℕ → ℕ} (hs : Orbit s) {k x y d : ℕ}
    (h : At s k x y d) (hy : d ≤ y) : At s (k+2) (x+d) (y-d) d := by
  obtain ⟨h0,h1,h2⟩ := h
  have h3 := hs k
  have h4 := hs (k+1)
  change s (k+4) = Nat.dist (s (k+3)) (s (k+2) + s (k+1)) at h4
  simp only [h0,h1,h2,Nat.dist] at h3 h4
  change s (k+2) = x+d ∧ s (k+3) = y-d ∧ s (k+4) = x+d+d
  exact ⟨h2, by omega, by omega⟩

theorem run {s : ℕ → ℕ} (hs : Orbit s) {k x y d : ℕ}
    (h : At s k x y d) (j : ℕ) (hj : j*d ≤ y) :
    At s (k+2*j) (x+j*d) (y-j*d) d := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simp only [Nat.succ_mul] at hj ⊢
    have hp := normal_two hs (ih (by omega)) (by omega : d ≤ y-j*d)
    convert hp using 1 <;> omega

theorem crossing {s : ℕ → ℕ} (hs : Orbit s) {k x y d : ℕ}
    (h : At s k x y d) (hd : 0 < d) :
    let q := y/d
    let r := y%d
    (2*r ≤ d → At s (k+2*q+1) r (x+y+d-r) (d-2*r)) ∧
    (d ≤ 2*r → At s (k+2*q+2) (x+y+d-r) (d-r) (2*r-d)) := by
  dsimp
  let q := y/d
  let r := y%d
  have he : r+q*d = y := by simpa [q,r,Nat.mul_comm] using Nat.mod_add_div y d
  have hr : r < d := Nat.mod_lt _ hd
  have hrun := run hs h q (by omega)
  obtain ⟨h0,h1,h2⟩ := hrun
  let j := k+2*q
  change s j = x+q*d at h0
  change s (j+1) = y-q*d at h1
  change s (j+2) = x+q*d+d at h2
  have h3 := hs j
  rw [h0,h1,h2] at h3
  unfold Nat.dist at h3
  have h4 := hs (j+1)
  change s (j+4) = Nat.dist (s (j+3)) (s (j+2) + s (j+1)) at h4
  rw [h1,h2] at h4
  unfold Nat.dist at h4
  change (2*r ≤ d → At s (j+1) r (x+y+d-r) (d-2*r)) ∧
    (d ≤ 2*r → At s (j+2) (x+y+d-r) (d-r) (2*r-d))
  constructor
  · intro hl
    change s (j+1) = r ∧ s (j+2) = x+y+d-r ∧ s (j+3) = r+(d-2*r)
    exact ⟨by omega, by omega, by omega⟩
  · intro hl
    change s (j+2) = x+y+d-r ∧ s (j+3) = d-r ∧ s (j+4) = (x+y+d-r)+(2*r-d)
    exact ⟨by omega, by omega, by omega⟩

/-- Divisibility of three successive entries propagates backwards. -/
theorem divides_initial {s : ℕ → ℕ} (hs : Orbit s) (k m : ℕ)
    (ha : m ∣ s k) (hb : m ∣ s (k+1)) (hc : m ∣ s (k+2)) : m ∣ s 0 := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    apply ih _ ha hb
    have hd := hs k
    have hsum : m ∣ s (k+1) + s k := by
      rcases le_total (s (k+2)) (s (k+1)+s k) with hl | hl
      · rw [Nat.dist_eq_sub_of_le hl] at hd
        have he : s (k+1) + s k = s (k+2) + s (k+3) := by omega
        rw [he]
        exact dvd_add hb hc
      · rw [Nat.dist_eq_sub_of_le_right hl] at hd
        have he : s (k+1) + s k = s (k+2) - s (k+3) := by omega
        rw [he]
        exact Nat.dvd_sub hb hc
    exact (Nat.dvd_add_right ha).mp hsum

theorem unit_boundary {s : ℕ → ℕ} (hs : Orbit s) {k x y : ℕ} (h : At s k x y 1) :
    At s (k+2*y+1) 0 (x+y+1) 1 := by
  have hu := (crossing hs h (by decide)).1 (show 2*(y%1) ≤ 1 by omega)
  simpa [Nat.mod_one] using hu

/-- The boundary at height H recurs at height H+1 after exactly 2H+1 updates. -/
theorem square_block {s : ℕ → ℕ} (hs : Orbit s) {k H : ℕ} (h : At s k 0 H 1) :
    At s (k+2*H+1) 0 (H+1) 1 := by simpa using unit_boundary hs h

theorem square_boundaries {s : ℕ → ℕ} (hs : Orbit s) {k H : ℕ} (h : At s k 0 H 1)
    (m : ℕ) (hm : H ≤ m) : At s (k+(m^2-H^2)) 0 m 1 := by
  induction m, hm using Nat.le_induction with
  | base => simpa using h
  | succ m hm ih =>
    have hsquare : (m+1)^2 = m^2+2*m+1 := by ring
    rw [hsquare]
    convert square_block hs ih using 1
    have hle := Nat.pow_le_pow_left hm 2
    omega

private theorem pair_growth {s : ℕ → ℕ} (hs : Orbit s) (j r : ℕ) :
    s j + s (j+1) ≤ s (j+2*r) + s (j+2*r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let a := j+2*r
    have hn := hs a
    unfold Nat.dist at hn
    change s j + s (j+1) ≤ s a + s (a+1) at ih
    rw [show j+2*(r+1)=a+2 by dsimp [a]; omega]
    change s j + s (j+1) ≤ s (a+2) + s (a+3)
    omega

private theorem earlier {s : ℕ → ℕ} (hs : Orbit s) {k H : ℕ} (h : At s k 0 H 1)
    (j : ℕ) (hj : j ≤ k+1) : s j ≤ H+1 := by
  obtain ⟨h0,h1,h2⟩ := h
  let r := (k+1-j)/2
  have he : j+2*r = k ∨ j+2*r = k+1 := by dsimp [r]; omega
  have hg := pair_growth hs j r
  rcases he with he|he
  · rw [he,h0,h1] at hg; omega
  · rw [he] at hg
    change s j + s (j+1) ≤ s (k+1) + s (k+2) at hg
    omega

private theorem within_block {s : ℕ → ℕ} (hs : Orbit s) {k H : ℕ}
    (h : At s k 0 H 1) {j : ℕ} (hlo : k ≤ j) (hhi : j ≤ k+2*H+1) : s j ≤ H := by
  let r := (j-k)/2
  have hr : r ≤ H := by dsimp [r]; omega
  obtain ⟨he,ho,_⟩ := run hs h r (by simpa using hr)
  have hc : j = k+2*r ∨ j = k+2*r+1 := by dsimp [r]; omega
  rcases hc with hc | hc
  · rw [hc, he]; simpa using hr
  · rw [hc, ho]; omega

private theorem prefix_blocks {s : ℕ → ℕ} (hs : Orbit s) {k H : ℕ} (h : At s k 0 H 1)
    (m : ℕ) (hm : H ≤ m) :
    ∀ j ≤ k+(m^2-H^2)+2*m+1, s j ≤ max (H+1) m := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro j hj
    by_cases he : j ≤ k
    · exact (earlier hs h j (by omega)).trans (le_max_left _ _)
    · apply (within_block hs h (by omega) (by simpa using hj)).trans (le_max_right _ _)
  | succ m hm ih =>
    intro j hj
    have hsquare : (m+1)^2 = m^2+2*m+1 := by ring
    have hle := Nat.pow_le_pow_left hm 2
    by_cases he : j ≤ k+(m^2-H^2)+2*m+1
    · exact (ih j he).trans (max_le_max_left _ (by omega))
    · apply (within_block hs (square_boundaries hs h (m+1) (by omega)) _ hj).trans
          (le_max_right _ _)
      rw [hsquare]; omega

/-- The shift and the first index of the square-root law are explicit at a boundary. -/
theorem boundary_clock {seed t H : ℕ} (h : At (fun k => u seed (k+1)) t 0 H 1)
    (k : ℕ) (hk : t+2*H+3 ≤ k) :
    M seed k = Nat.sqrt ((k : ℤ) + ((H:ℤ)^2 - t - 2)).toNat := by
  let w := k+H^2-(t+2)
  have wcast : (w:ℤ) = (k:ℤ) + ((H:ℤ)^2 - t - 2) := by
    dsimp [w]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← wcast, Int.toNat_natCast]
  let m := Nat.sqrt w
  have hlo : m^2 ≤ w := Nat.sqrt_le' w
  have hhi : w < (m+1)^2 := Nat.lt_succ_sqrt' w
  have hsq (a : ℕ) : (a+1)^2 = a^2+2*a+1 := by ring
  have hm : H+1 ≤ m := by
    apply Nat.le_sqrt'.2
    rw [hsq]
    dsimp [w]
    omega
  have hle : H^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) _
  have hbounds : t+(m^2-H^2)+2 ≤ k ∧ k ≤ t+(m^2-H^2)+2*m+2 := by
    rw [hsq] at hhi
    dsimp [w] at hlo hhi
    omega
  have hs := source_orbit seed
  have hb := square_boundaries hs h m (by omega)
  change M seed k = m
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    obtain ⟨hi1,hik⟩ := Finset.mem_Icc.mp hi
    have hd := prefix_blocks hs h m (by omega) (i-1) (by omega)
    simp only [max_eq_right hm] at hd
    simpa [Nat.sub_add_cancel hi1] using hd
  · have hmval := hb.2.1
    change u seed (t+(m^2-H^2)+2) = m at hmval
    rw [← hmval]
    exact Finset.le_sup (f:=u seed) (Finset.mem_Icc.mpr ⟨by omega,hbounds.1⟩)

end RecurrenceClock

namespace RecurrenceSteps

structure State where
  time : ℕ
  x : ℕ
  y : ℕ
  d : ℕ

def State.total (v : State) := v.x + v.y
def State.r (v : State) := v.y % v.d
def State.b (v : State) := min v.r (v.d-v.r)

/-- A small upper-side reflection is combined with its immediate zero-quotient return. -/
def State.next (L : ℕ) (v : State) : State :=
  let q := v.y / v.d
  if 2*v.r ≤ v.d then
    ⟨v.time+2*q+1, v.r, v.total+v.d-v.r, v.d-2*v.r⟩
  else if 8*L^5 < v.d ∧ v.b ≤ L then
    ⟨v.time+2*q+3, v.d-v.r, v.total+v.d-(v.d-v.r), v.d-4*(v.d-v.r)⟩
  else
    ⟨v.time+2*q+2, v.total+v.d-v.r, v.d-v.r, 2*v.r-v.d⟩

theorem good_size {L : ℕ} (hL : 1 ≤ L) : 4*L < 8*L^5 := by
  have h : L ≤ L^5 := by simpa using Nat.pow_le_pow_right hL (by decide : 1 ≤ 5)
  omega

structure LocalFacts (L : ℕ) (v w : State) : Prop where
  odd : w.d % 2 = 1
  decreases : w.d ≤ v.d
  grows : v.total ≤ w.total
  grows_le : w.total ≤ v.total + v.d
  cost : w.time ≤ v.time + 2*(v.total/v.d)+3
  drop : L < v.b → L ≤ v.d-w.d
  strict : 0 < v.b → w.d < v.d
  zero : v.b = 0 → w.x = 0 ∧ w.y = v.total+v.d ∧ w.d = v.d
  good : 8*L^5 < v.d → v.b ≤ L →
    w.x = v.b ∧ w.total = v.total+v.d ∧
    ((v.r = v.b ∧ v.d = w.d+2*v.b) ∨ (v.r+v.b = v.d ∧ v.d = w.d+4*v.b))

theorem local_facts (L : ℕ) (hL : 1 ≤ L) (v : State) (ho : v.d % 2 = 1) :
    LocalFacts L v (v.next L) := by
  have hd : 0 < v.d := by omega
  have hr : v.r < v.d := Nat.mod_lt _ hd
  have hq : v.y/v.d ≤ v.total/v.d := Nat.div_le_div_right (by simp [State.total])
  have hlarge := good_size hL
  by_cases lo : 2*v.r ≤ v.d
  · have hb : v.b = v.r := by unfold State.b; omega
    simp only [State.next, if_pos lo]
    constructor <;> simp only [State.total] at * <;> rw [hb] at * <;> omega
  · have hb : v.b = v.d-v.r := by unfold State.b; omega
    by_cases pack : 8*L^5 < v.d ∧ v.b ≤ L
    · simp only [State.next, if_neg lo, if_pos pack]
      constructor <;> simp only [State.total] at * <;> rw [hb] at * <;> omega
    · simp only [State.next, if_neg lo, if_neg pack]
      constructor <;> simp only [State.total] at * <;> rw [hb] at * <;> omega

theorem no_double_zero {L : ℕ} (hL : 1 ≤ L) {v : State} (ho : v.d % 2 = 1)
    (hd : 1 < v.d) (primitive : v.d ∣ v.x → v.d ∣ v.y → False)
    (hzero : v.b=0) : 0 < (v.next L).b := by
  obtain ⟨_,hy,hd'⟩ := (local_facts L hL v ho).zero hzero
  have hr : v.r < v.d := Nat.mod_lt _ (by omega)
  have hr0 : v.r = 0 := by unfold State.b at hzero; omega
  have hdy : v.d ∣ v.y := Nat.dvd_of_mod_eq_zero hr0
  by_contra! h
  have hsmall : (v.next L).r < (v.next L).d := Nat.mod_lt _ (by omega)
  have hr' : (v.next L).r = 0 := by unfold State.b at h; omega
  have hdv : (v.next L).d ∣ (v.next L).y := Nat.dvd_of_mod_eq_zero hr'
  rw [hy,hd',State.total] at hdv
  have hdxy : v.d ∣ v.x + v.y := (Nat.dvd_add_left (dvd_refl v.d)).mp hdv
  exact primitive ((Nat.dvd_add_left hdy).mp hdxy) hdy

end RecurrenceSteps

open OMA.S_oeis_a078109 RecurrenceClock RecurrenceSteps

namespace RecurrenceBridge

def Represents (s : ℕ → ℕ) (v : State) := At s v.time v.x v.y v.d

theorem next_represents {s : ℕ → ℕ} (hs : Orbit s) (L : ℕ) (hL : 1 ≤ L) (v : State)
    (hv : Represents s v) (ho : v.d % 2 = 1) : Represents s (v.next L) := by
  have hd : 0 < v.d := by omega
  have hr : v.r < v.d := Nat.mod_lt _ hd
  have hh := crossing hs hv hd
  by_cases lo : 2*v.r ≤ v.d
  · simp only [Represents, State.next, if_pos lo]
    exact hh.1 lo
  · have hb : v.b = v.d-v.r := by unfold State.b; omega
    have hn := hh.2 (by change v.d ≤ 2*v.r; omega)
    by_cases pack : 8*L^5 < v.d ∧ v.b ≤ L
    · have hlarge := good_size hL
      let b := v.d-v.r
      let d' := 2*v.r-v.d
      have hg : 4*b < v.d := by dsimp[b]; omega
      have hrel : d' = v.d-2*b := by dsimp [b,d']; omega
      have hbp : b < d' := by omega
      have hn' : At s (v.time+2*(v.y/v.d)+2) (v.total+v.d-v.r) b d' := hn
      have hz := (crossing hs hn' (by omega)).1
      have hmod : b%d' = b := Nat.mod_eq_of_lt hbp
      have hdiv : b/d' = 0 := Nat.div_eq_of_lt hbp
      specialize hz (show 2*(b%d') ≤ d' by rw [hmod]; omega)
      simp only [hdiv,hmod,Nat.mul_zero,Nat.add_zero] at hz
      simp only [Represents,State.next,if_neg lo,if_pos pack]
      convert hz using 1 <;> dsimp [b,d'] at * <;> omega
    · simp only [Represents, State.next, if_neg lo, if_neg pack]
      exact hn

def states (n L : ℕ) : ℕ → State
  | 0 => ⟨0,1,1,2*n-1⟩
  | i+1 => (states n L i).next L

theorem valid (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) (i : ℕ) :
    Represents (fun k => u (2*n) (k+1)) (states n L i) ∧ (states n L i).d % 2 = 1 := by
  induction i with
  | zero => exact ⟨source_initial hn, by simp [states]; omega⟩
  | succ i ih =>
    exact ⟨next_represents (source_orbit _) L hL _ ih.1 ih.2, (local_facts L hL _ ih.2).odd⟩

theorem primitive (n L i : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hd : 1 < (states n L i).d) :
    let v := states n L i
    v.d ∣ v.x → v.d ∣ v.y → False := by
  let v := states n L i
  change v.d ∣ v.x → v.d ∣ v.y → False
  intro hx hy
  let s := fun k => u (2*n) (k+1)
  have hv : At s v.time v.x v.y v.d := (valid n L hn hL i).1
  obtain ⟨h0,h1,h2⟩ := hv
  have hd0 := divides_initial (source_orbit (2*n)) v.time v.d
    (by change v.d ∣ s v.time; rw [h0]; exact hx)
    (by change v.d ∣ s (v.time+1); rw [h1]; exact hy)
    (by change v.d ∣ s (v.time+2); rw [h2]; exact dvd_add hx (dvd_refl _))
  change v.d ∣ 1 at hd0
  have he := Nat.eq_one_of_dvd_one hd0
  change 1 < v.d at hd
  omega

theorem unit_reached (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∃ i, (states n L i).d = 1 := by
  classical
  let a := states n L
  have facts (i : ℕ) : LocalFacts L (a i) (a (i+1)) :=
    local_facts _ hL _ (valid n L hn hL i).2
  have ex : ∃ d : ℕ, ∃ i, (a i).d=d := ⟨_,0,rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  have hi2 : (a (i+1)).d = (a i).d := by
    exact le_antisymm (facts i).decreases (hi.trans_le (Nat.find_min' ex ⟨i+1,rfl⟩))
  have hi3 : (a (i+2)).d = (a (i+1)).d := by
    exact le_antisymm (facts (i+1)).decreases ((hi2.trans hi).trans_le (Nat.find_min' ex ⟨i+2,rfl⟩))
  have hodd := (valid n L hn hL i).2
  change (a i).d%2=1 at hodd
  by_contra! never
  have hd : 1 < (a i).d := by have h1 := never i; change (a i).d ≠ 1 at h1; omega
  have hz : (a i).b = 0 := by
    by_contra! h
    exact (Nat.ne_of_lt ((facts i).strict (Nat.pos_of_ne_zero h))) hi2
  have hnext := no_double_zero hL hodd hd (primitive n L i hn hL hd) hz
  have hnext' : 0 < (a (i+1)).b := hnext
  exact (Nat.ne_of_lt ((facts (i+1)).strict hnext')) hi3

theorem eventual_even (n L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∃ c : ℤ, ∃ K : ℕ, ∀ k ≥ K, M (2*n) k = Nat.sqrt ((k:ℤ)+c).toNat := by
  obtain ⟨i,hi⟩ := unit_reached n L hn hL
  let v := states n L i
  have hv : At (fun k => u (2*n) (k+1)) v.time v.x v.y 1 := by
    have h := (valid n L hn hL i).1
    change At _ v.time v.x v.y v.d at h
    rwa [show v.d=1 from hi] at h
  have hb := unit_boundary (source_orbit _) hv
  exact ⟨_, _, boundary_clock hb⟩

end RecurrenceBridge

/-!
# Counting the large-slope crossings for OEIS A078109

At each interior, nonzero, small crossing the orbit supplies an integer identity
`h*b*(Q+a) = m*d+t`. The quotient `Q` increases strictly between such centers and the
outgoing slope `d` never increases. This makes the five bounded coefficients unique.
-/

namespace A078109CrossingCount

/-- A residue next to either endpoint has a signed representative bounded by `L`. -/
private theorem signed_residue (y d L : ℕ) (hd : 0 < d)
    (hs : y % d ≤ L ∨ d - y % d ≤ L) :
    ∃ (k : ℕ) (v : ℤ), y / d ≤ k ∧ -(L : ℤ) ≤ v ∧ v ≤ L ∧
      (y : ℤ) = (k : ℤ) * d + v := by
  have eid : (y % d : ℕ) + (y / d) * d = y := by
    simpa [Nat.mul_comm] using Nat.mod_add_div y d
  have he : ((y % d : ℕ) : ℤ) + (y / d : ℕ) * (d : ℤ) = y := by exact_mod_cast eid
  have hlt := Nat.mod_lt y hd
  rcases hs with hs | hs
  · exact ⟨y / d, (y % d : ℕ), le_rfl, by omega, by omega, by linarith only [he]⟩
  · refine ⟨y / d + 1, ((y % d : ℕ) : ℤ) - d, by omega, by omega, by omega, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [he]

private theorem bound_label_multiplier (L m D : ℕ) (hL : 0 < L) (hD : L ^ 5 ≤ D)
    (bound : m * D ≤ 4 * L * (4 * L ^ 7 + 2) + 4 * L) : m ≤ 32 * L ^ 3 := by
  have hpow : L ≤ L ^ 8 := calc
    L = L ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right hL (by decide : 1 ≤ 8)
  apply Nat.le_of_mul_le_mul_right (a := m) (b := 32 * L ^ 3) (c := L ^ 5) _ (by positivity)
  calc
    m * L ^ 5 ≤ m * D := by gcongr
    _ ≤ _ := bound
    _ ≤ (32 * L ^ 3) * L ^ 5 := by nlinarith only [hpow]

/-- Two small successive crossings, the first entered from first coordinate `x≤L`, give
one of the bounded labels in `card_centers_le`. In the backward orientation `nextY+b=S+d`
is the state after grouping its immediate quotient-zero crossing. -/
theorem exists_center_label (x y d b nextD nextY L : ℕ)
    (hL : 1 ≤ L) (hx : x ≤ L) (hb : 1 ≤ b ∧ b ≤ L)
    (hS : x + y ≤ 4 * L ^ 12) (hd : 8 * L ^ 5 < d) (hD : 8 * L ^ 5 < nextD)
    (hy : nextY + b = x + y + d)
    (hor : (y % d = b ∧ d = nextD + 2 * b) ∨
      (y % d + b = d ∧ d = nextD + 4 * b))
    (hne : nextY % nextD ≤ L ∨ nextD - nextY % nextD ≤ L) :
    ∃ (h a m : ℕ) (t : ℤ), (h = 2 ∨ h = 4) ∧ (a = 1 ∨ a = 2) ∧
      m ≤ 32 * L ^ 3 ∧ -(4 * (L : ℤ)) ≤ t ∧ t ≤ 4 * L ∧
      (h : ℤ) * b * ((x + y) / d + a : ℕ) = (m : ℤ) * nextD + t := by
  let Q := (x + y) / d
  let q := y / d
  have dq : q * d + y % d = y := by simpa [q, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div y d
  have hpos : 0 < L ^ 5 := by positivity
  have hLp : L ≤ L ^ 5 := calc
    L = L ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right hL (by decide : 1 ≤ 5)
  have qBound : Q ≤ 4 * L ^ 7 := by
    apply Nat.le_of_mul_le_mul_right (a := Q) (b := 4 * L ^ 7) (c := L ^ 5) _ hpos
    calc
      Q * L ^ 5 ≤ Q * d := by gcongr; omega
      _ ≤ x + y := Nat.div_mul_le_self _ _
      _ ≤ _ := hS
      _ = (4 * L ^ 7) * L ^ 5 := by ring
  have branch : ∃ h a w z : ℕ, (h = 2 ∨ h = 4) ∧ (a = 1 ∨ a = 2) ∧
      w = Q + a ∧ z ≤ 2 * b ∧ w * nextD ≤ nextY ∧
      nextY + z = w * nextD + h * b * w + x := by
    rcases hor with ⟨hr, ed⟩ | ⟨hr, ed⟩
    · have eqQ : Q = q := by
        apply Nat.div_eq_of_lt_le <;> nlinarith
      refine ⟨2, 1, q + 1, 0, Or.inl rfl, Or.inl rfl, by omega, by omega, ?_, ?_⟩ <;>
        nlinarith only [dq, hy, hr, ed, congrArg (q * ·) ed]
    · have eqQ : Q = q ∨ Q = q + 1 := by
        by_cases hxb : x < b
        · left; apply Nat.div_eq_of_lt_le <;> nlinarith
        · right; apply Nat.div_eq_of_lt_le <;> nlinarith
      have ha : ∃ a : ℕ, (a = 1 ∨ a = 2) ∧ q + 2 = Q + a := by
        rcases eqQ with e | e
        · exact ⟨2, Or.inr rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
      rcases ha with ⟨a, ha, ea⟩
      refine ⟨4, a, q + 2, 2 * b, Or.inr rfl, ha, ea, le_rfl, ?_, ?_⟩ <;>
        nlinarith only [dq, hy, hr, ed, congrArg (q * ·) ed]
  rcases branch with ⟨h, a, w, z, hh, ha, ew, hz, hw, eb⟩
  obtain ⟨k, v, hquot, vlo, vhi, ev⟩ := signed_residue _ _ _ (by omega) hne
  have wk : w ≤ k := le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < nextD)).mpr hw) hquot
  let m := k - w
  let t := v - x + z
  have eh : h ≤ 4 := by omega
  have ea : a ≤ 2 := by omega
  have htlo : -(4 * (L : ℤ)) ≤ t := by dsimp [t]; omega
  have hthi : t ≤ 4 * L := by dsimp [t]; omega
  have eqn : (h : ℤ) * b * (w : ℤ) = (m : ℤ) * nextD + t := by
    dsimp [m, t]
    rw [Nat.cast_sub wk]
    zify at eb
    linarith only [eb, ev]
  have mb : m * nextD ≤ 4 * L * (4 * L ^ 7 + 2) + 4 * L := by
    have up : h * b * w ≤ 4 * L * (4 * L ^ 7 + 2) := by
      gcongr <;> omega
    zify at up ⊢
    linarith only [eqn, up, htlo]
  exact ⟨h, a, m, t, hh, ha, bound_label_multiplier L m nextD hL (by omega) mb,
    htlo, hthi, ew ▸ eqn⟩

/-- A bounded collection of crossing identities bounds the number of nonzero centers. -/
theorem card_centers_le (centers : Finset ℕ) (L : ℕ) (hL : 1 ≤ L)
    (Q d b h a m : ℕ → ℕ) (t : ℕ → ℤ)
    (hQ : ∀ i ∈ centers, ∀ j ∈ centers, i < j → Q i < Q j)
    (hd : ∀ i ∈ centers, ∀ j ∈ centers, i < j → d j ≤ d i)
    (hb : ∀ i ∈ centers, 1 ≤ b i ∧ b i ≤ L)
    (hh : ∀ i ∈ centers, h i = 2 ∨ h i = 4)
    (ha : ∀ i ∈ centers, a i = 1 ∨ a i = 2)
    (hm : ∀ i ∈ centers, m i ≤ 32 * L ^ 3)
    (ht : ∀ i ∈ centers, -(4 * (L : ℤ)) ≤ t i ∧ t i ≤ 4 * L)
    (heq : ∀ i ∈ centers,
      (h i : ℤ) * b i * (Q i + a i : ℕ) = (m i : ℤ) * d i + t i) :
    centers.card ≤ 1188 * L ^ 5 := by
  classical
  let label (i : ℕ) := (b i, h i, a i, m i, t i)
  let labels := Finset.Icc 1 L ×ˢ (({2, 4} : Finset ℕ) ×ˢ (({1, 2} : Finset ℕ) ×ˢ
    (Finset.range (32 * L ^ 3 + 1) ×ˢ Finset.Icc (-(4 * (L : ℤ))) (4 * L))))
  have maps : Set.MapsTo label centers labels := by
    intro i hi
    simpa [labels, label, Finset.mem_product, Nat.lt_succ_iff, and_assoc] using
      And.intro (hb i hi) ⟨hh i hi, ha i hi, hm i hi, ht i hi⟩
  have unique (i j : ℕ) (hi : i ∈ centers) (hj : j ∈ centers) (hij : i < j) :
      label i ≠ label j := by
    intro he
    have he' : b i = b j ∧ h i = h j ∧ a i = a j ∧ m i = m j ∧ t i = t j := by
      simpa [label] using he
    rcases he' with ⟨eb, eh, ea, em, et⟩
    have qi := hQ i hi j hj hij
    have dij := hd i hi j hj hij
    have posh : 0 < h j := by rcases hh j hj with H | H <;> omega
    have posb := (hb j hj).1
    have hiEq := heq i hi
    rw [eb, eh, ea, em, et] at hiEq
    have qlt : ((Q i + a j : ℕ) : ℤ) < ((Q j + a j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.add_lt_add_right qi (a j))
    have lhs := mul_lt_mul_of_pos_left qlt (show 0 < (h j : ℤ) * b j by positivity)
    have rhs := mul_le_mul_of_nonneg_left (show (d j : ℤ) ≤ d i by exact_mod_cast dij)
      (show 0 ≤ (m j : ℤ) by positivity)
    linarith only [lhs, rhs, hiEq, heq j hj]
  have bound := Finset.card_le_card_of_injOn label maps (by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (unique i j hi hj hij he).elim
    · exact hij
    · exact (unique j i hj hi hij he.symm).elim)
  have hI : ((4 * (L : ℤ) + 1 + 4 * (L : ℤ)).toNat) = 8 * L + 1 := by omega
  have hl : labels.card = L * (2 * (2 * ((32 * L ^ 3 + 1) * (8 * L + 1)))) := by
    simp [labels, Finset.card_product, Nat.card_Icc, Int.card_Icc, hI]
  rw [hl] at bound
  calc
    centers.card ≤ _ := bound
    _ ≤ L * (2 * (2 * ((33 * L ^ 3) * (9 * L)))) := by
      have powpos : 0 < L ^ 3 := by positivity
      gcongr <;> nlinarith
    _ = 1188 * L ^ 5 := by ring

private def covered (s : Finset ℕ) (w : ℕ) :=
  ((Finset.range w) ×ˢ s).image (fun p => p.2 - p.1)

private theorem mem_covered {i j k w : ℕ} {s : Finset ℕ} (hj : j ∈ s)
    (hk : k < w) (heq : i + k = j) : i ∈ covered s w := by
  apply Finset.mem_image.mpr
  exact ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, hj⟩, by dsimp; omega⟩

private theorem card_covered_le (s : Finset ℕ) (w : ℕ) : (covered s w).card ≤ w * s.card := by
  simpa [covered, Finset.card_product] using
    (Finset.card_image_le (s := (Finset.range w) ×ˢ s) (f := fun p => p.2 - p.1))

/-- In a run of four good steps, at least one middle step is a nonzero center.
The final three indices account for all incomplete windows. -/
theorem length_le_of_centers (N : ℕ) (bad centers : Finset ℕ)
    (window : ∀ i, i + 3 < N → (∃ k < 4, i + k ∈ bad) ∨
      i + 1 ∈ centers ∨ i + 2 ∈ centers) :
    N ≤ 4 * bad.card + 2 * centers.card + 3 := by
  have cover : Finset.range N ⊆ covered bad 4 ∪
      (covered (centers.image (· - 1)) 2 ∪ Finset.Ico (N - 3) N) := by
    intro i hi
    have hiN := Finset.mem_range.mp hi
    by_cases hwin : i + 3 < N
    · rcases window i hwin with ⟨k, hk, hbad⟩ | hc | hc
      · exact Finset.mem_union_left _ (mem_covered hbad hk rfl)
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact mem_covered (Finset.mem_image.mpr ⟨i + 1, hc, by omega⟩)
          (k := 0) (by decide) rfl
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact mem_covered (Finset.mem_image.mpr ⟨i + 2, hc, by omega⟩)
          (k := 1) (by decide) rfl
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hiN⟩))
  have first := Finset.card_le_card cover
  have second := Finset.card_union_le (covered bad 4)
    (covered (centers.image (· - 1)) 2 ∪ Finset.Ico (N - 3) N)
  have third := Finset.card_union_le (covered (centers.image (· - 1)) 2) (Finset.Ico (N - 3) N)
  have x := card_covered_le bad 4
  have y := card_covered_le (centers.image (· - 1)) 2
  have z := Finset.card_image_le (s := centers) (f := (· - 1))
  simp only [Finset.card_range, Nat.card_Ico] at first third
  omega

private theorem monotone_prefix {N : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, i + 1 < N → f i ≤ f (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (ih (by omega)) (step j hj)

private theorem antitone_prefix {N : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, i < N → f (i + 1) ≤ f i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    f j ≤ f i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (step j (by omega)) (ih (by omega))

private theorem total_drop_le (N : ℕ) (d : ℕ → ℕ) (dec : ∀ i < N, d (i + 1) ≤ d i) :
    (∑ i ∈ Finset.range N, (d i - d (i + 1))) + d N = d 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have eq := ih (fun i hi => dec i (by omega))
    have h := dec N (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- The whole high-slope portion has at most `2500 L⁵` grouped crossings. All trajectory
assumptions concern one step, except for the initial bound, the coarse sum bound, and
the gcd consequence that two consecutive remainders cannot both vanish. The outgoing
slope of the final step may be at or below the cutoff. -/
theorem high_length_le (N L : ℕ) (x y d b : ℕ → ℕ) (hL : 1 ≤ L)
    (hinit : d 0 ≤ L ^ 6)
    (hhigh : ∀ i < N, 8 * L ^ 5 < d i)
    (hsize : ∀ i < N, x i + y i ≤ 4 * L ^ 12)
    (hres : ∀ i < N, b i = min (y i % d i) (d i - y i % d i))
    (hdec : ∀ i < N, d (i + 1) ≤ d i)
    (hinc : ∀ i < N, x i + y i ≤ x (i + 1) + y (i + 1))
    (hbad : ∀ i < N, L < b i → L ≤ d i - d (i + 1))
    (hgood : ∀ i < N, b i ≤ L →
      x (i + 1) = b i ∧ x (i + 1) + y (i + 1) = x i + y i + d i ∧
      ((y i % d i = b i ∧ d i = d (i + 1) + 2 * b i) ∨
       (y i % d i + b i = d i ∧ d i = d (i + 1) + 4 * b i)))
    (hzero : ∀ i, i + 1 < N → b i = 0 → 0 < b (i + 1)) :
    N ≤ 2500 * L ^ 5 := by
  classical
  let bad := (Finset.range N).filter (fun i => L < b i)
  let centers := (Finset.range N).filter fun i =>
    0 < i ∧ i + 1 < N ∧ b (i - 1) ≤ L ∧ b i ≤ L ∧ b (i + 1) ≤ L ∧ 0 < b i
  have isbad {i} : i ∈ bad ↔ i < N ∧ L < b i := by simp [bad]
  have iscenter {i} : i ∈ centers ↔ i < N ∧ 0 < i ∧ i + 1 < N ∧
      b (i - 1) ≤ L ∧ b i ≤ L ∧ b (i + 1) ≤ L ∧ 0 < b i := by simp [centers]
  have cost : bad.card * L ≤ d 0 := calc
    bad.card * L = ∑ _i ∈ bad, L := by simp
    _ ≤ ∑ i ∈ bad, (d i - d (i + 1)) := Finset.sum_le_sum fun i hi =>
      hbad i (isbad.mp hi).1 (isbad.mp hi).2
    _ ≤ ∑ i ∈ Finset.range N, (d i - d (i + 1)) := Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _)
    _ ≤ d 0 := by have e := total_drop_le N d hdec; omega
  have cbad : bad.card ≤ L ^ 5 := by
    apply Nat.le_of_mul_le_mul_right _ hL
    calc
      bad.card * L ≤ d 0 := cost
      _ ≤ L ^ 6 := hinit
      _ = L ^ 5 * L := by ring
  let Q := fun i => (x i + y i) / d i
  have qmono (i) (hi : i + 1 < N) : Q i ≤ Q (i + 1) :=
    Nat.div_le_div (hinc i (by omega)) (hdec i (by omega)) (by have := hhigh _ hi; omega)
  have qstrict (i) (hi : i + 1 < N) (hs : b i ≤ L) : Q i < Q (i + 1) := by
    have hh := hgood i (by omega) hs
    have hp : 0 < d i := by have := hhigh i (by omega); omega
    have hp' : 0 < d (i + 1) := by have := hhigh _ hi; omega
    change (x i + y i) / d i < (x (i + 1) + y (i + 1)) / d (i + 1)
    rw [hh.2.1]
    calc
      _ < (x i + y i + d i) / d i := by rw [Nat.add_div_right _ hp]; omega
      _ ≤ _ := Nat.div_le_div_left (hdec i (by omega)) hp'
  have existsLabel (i) (hi : i ∈ centers) :
      ∃ (h a m : ℕ) (t : ℤ), (h = 2 ∨ h = 4) ∧ (a = 1 ∨ a = 2) ∧
        m ≤ 32 * L ^ 3 ∧ -(4 * (L : ℤ)) ≤ t ∧ t ≤ 4 * L ∧
        (h : ℤ) * b i * (Q i + a : ℕ) = (m : ℤ) * d (i + 1) + t := by
    obtain ⟨hiN, hpos, hn, hprev, hcur, hnext, hbpos⟩ := iscenter.mp hi
    have ep := (hgood (i - 1) (by omega) hprev).1
    rw [show i - 1 + 1 = i by omega] at ep
    have ⟨ex, es, branch⟩ := hgood i hiN hcur
    apply exists_center_label (x i) (y i) (d i) (b i) (d (i + 1)) (y (i + 1)) L hL
      (by omega) ⟨hbpos, hcur⟩ (hsize i hiN) (hhigh i hiN) (hhigh _ hn)
      (by omega) branch
    rw [hres _ hn] at hnext
    exact min_le_iff.mp hnext
  choose! h a m t hh ha hm htlo hthi eqn using existsLabel
  have ccenter := card_centers_le centers L hL Q (fun i => d (i + 1)) b h a m t
    (by
      intro i hi j hj hij
      obtain ⟨_, _, hn, _, hsm, _, _⟩ := iscenter.mp hi
      exact lt_of_lt_of_le (qstrict i hn hsm)
        (monotone_prefix qmono (by omega) (iscenter.mp hj).1))
    (by intro i hi j hj hij; exact antitone_prefix hdec (by omega) (by have := iscenter.mp hj; omega))
    (by intro i hi; have := iscenter.mp hi; omega) hh ha hm
    (fun i hi => ⟨htlo i hi, hthi i hi⟩) eqn
  have cover := length_le_of_centers N bad centers (by
    intro i hi
    by_cases H : ∃ k < 4, i + k ∈ bad
    · exact Or.inl H
    right
    have allgood (k) (hk : k < 4) : b (i + k) ≤ L := by
      by_contra! h
      exact H ⟨k, hk, isbad.mpr ⟨by omega, h⟩⟩
    have h0 := allgood 0 (by decide)
    have h1 := allgood 1 (by decide)
    have h2 := allgood 2 (by decide)
    have h3 := allgood 3 (by decide)
    by_cases hz : b (i + 1) = 0
    · right
      have hn := hzero (i + 1) (by omega) hz
      apply iscenter.mpr
      refine ⟨by omega, by omega, by omega, ?_, h2, h3, hn⟩
      rwa [show i + 2 - 1 = i + 1 by omega]
    · left
      apply iscenter.mpr
      refine ⟨by omega, by omega, by omega, ?_, h1, h2, Nat.pos_of_ne_zero hz⟩
      rwa [show i + 1 - 1 = i by omega])
  have p : 0 < L ^ 5 := by positivity
  omega

end A078109CrossingCount

/-!
# Time until the first unit slope for OEIS A078109

The finite trajectory is grouped at large slopes using the cutoff determined by
`scale n`. The decreasing integer `2*d + [b=0]` counts visits to each size band.
-/

namespace A078109TrajectoryBound

private theorem scale_exists (n : ℕ) : ∃ l : ℕ, 2 ≤ l ∧ 2 * n - 1 ≤ l ^ 6 := by
  refine ⟨2 * n + 2, by omega, ?_⟩
  calc
    _ ≤ 2 * n + 2 := by omega
    _ = (2 * n + 2) ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 6)

/-- Choose the scale before the trajectory, whose grouping depends on it. -/
noncomputable def scale (n : ℕ) : ℕ := Nat.find (scale_exists n)

theorem scale_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ scale n ∧ 2 * n - 1 ≤ (scale n) ^ 6 ∧ (scale n) ^ 6 ≤ 128 * n := by
  let L := scale n
  have hs : 2 ≤ L ∧ 2 * n - 1 ≤ L ^ 6 := Nat.find_spec (scale_exists n)
  refine ⟨hs.1, hs.2, ?_⟩
  change L ^ 6 ≤ 128 * n
  by_cases h : L = 2
  · rw [h]; norm_num; omega
  · have hmin := Nat.find_min (scale_exists n) (m := L - 1) (show L - 1 < L by omega)
    have hp : (L - 1) ^ 6 < 2 * n - 1 := by by_contra! e; exact hmin ⟨by omega, e⟩
    calc
      L ^ 6 ≤ (2 * (L - 1)) ^ 6 := by gcongr; omega
      _ = 64 * (L - 1) ^ 6 := by ring
      _ ≤ 128 * n := by omega

private theorem elapsed_le {T : ℕ → ℕ} {J : ℕ} (price : ℕ → ℕ)
    (step : ∀ i < J, T (i + 1) ≤ T i + price i) :
    T J ≤ T 0 + ∑ i ∈ Finset.range J, price i := by
  induction J with
  | zero => simp
  | succ j ih =>
    have a := ih (fun i hi => step i (by omega))
    have b := step j (by omega)
    rw [Finset.sum_range_succ]
    omega

private theorem rank_drop {J : ℕ} (r : ℕ → ℕ) (hr : ∀ i < J, r (i + 1) < r i)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) : j - i + r j ≤ r i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj' ih =>
    have a := ih (by omega)
    have b := hr j (by omega)
    omega

private theorem band_exists (d L k : ℕ) (hd : 1 < d) (hdk : d ≤ L ^ k) :
    ∃ j < k, L ^ j < d ∧ d ≤ L ^ (j + 1) := by
  induction k with
  | zero => simp at hdk; omega
  | succ k ih =>
    by_cases h : d ≤ L ^ k
    · obtain ⟨j, hj, e⟩ := ih h
      exact ⟨j, by omega, e⟩
    · exact ⟨k, by omega, by omega, hdk⟩

/-- Six successive power bands control the sum of the integer quotients, using an
injective rank bounded by twice the slope plus one. -/
private theorem six_bands (J L M : ℕ) (d r : ℕ → ℕ) (hL : 0 < L)
    (hslope : ∀ i < J, 1 < d i ∧ d i ≤ L ^ 6)
    (hrd : ∀ i < J, r i ≤ 2 * d i + 1)
    (hinj : Set.InjOn r (Finset.range J : Set ℕ)) :
    (∑ i ∈ Finset.range J, M / d i) ≤ 24 * L * M := by
  classical
  let inBand := fun j i => L ^ j < d i ∧ d i ≤ L ^ (j + 1)
  let term := fun i j => if inBand j i then M / L ^ j else 0
  have row (i) (hi : i ∈ Finset.range J) : M / d i ≤ ∑ j ∈ Finset.range 6, term i j := by
    obtain ⟨hlo, hhi⟩ := hslope i (Finset.mem_range.mp hi)
    obtain ⟨j, hj, hb⟩ := band_exists (d i) L 6 hlo hhi
    have p : 0 < L ^ j := by positivity
    calc
      _ ≤ M / L ^ j := Nat.div_le_div_left (by omega) p
      _ = term i j := by simp [term, inBand, hb]
      _ ≤ _ := Finset.single_le_sum (fun k _ => Nat.zero_le (term i k)) (Finset.mem_range.mpr hj)
  have col (j : ℕ) : (∑ i ∈ Finset.range J, term i j) ≤ 4 * L * M := by
    let band := (Finset.range J).filter (inBand j)
    have hrange : Set.MapsTo r band (Finset.range (2 * L ^ (j + 1) + 2)) := by
      intro i hi
      obtain ⟨hiJ, _, upper⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_range.mpr (by have := hrd i (Finset.mem_range.mp hiJ); omega)
    have cnt := Finset.card_le_card_of_injOn r hrange (hinj.mono (show ↑band ⊆ (Finset.range J : Set ℕ)
      from Finset.filter_subset _ _))
    simp only [Finset.card_range] at cnt
    have pp : 0 < L ^ (j + 1) := by positivity
    have cap : band.card ≤ 4 * L ^ (j + 1) := by omega
    calc
      _ = band.card * (M / L ^ j) := by
        simpa [term, band] using (Finset.sum_filter (s := Finset.range J) (inBand j)
          (fun _ => M / L ^ j)).symm
      _ ≤ (4 * L ^ (j + 1)) * (M / L ^ j) := Nat.mul_le_mul_right _ cap
      _ = (4 * L) * ((M / L ^ j) * L ^ j) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  calc
    _ ≤ _ := Finset.sum_le_sum row
    _ = ∑ j ∈ Finset.range 6, ∑ i ∈ Finset.range J, term i j := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range 6, (4 * L * M) := Finset.sum_le_sum fun j _ => col j
    _ = _ := by simp; ring

private theorem growth_on {S : ℕ → ℕ} {i j A : ℕ} (hij : i ≤ j)
    (growth : ∀ k, i ≤ k → k < j → S (k + 1) ≤ S k + A) :
    S j ≤ S i + (j - i) * A := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have p := ih (fun k hk hjk => growth k hk (by omega))
    have q := growth j hj (by omega)
    rw [show j + 1 - i = j - i + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

/-- A finite high-grouped trajectory starting at sum two reaches its first unit slope,
including the allowance for starting the square-root clock, within `3×10⁹ n²`.
The public `scale_bounds` gives a scale that satisfies the three initial size hypotheses. -/
theorem quadratic_clock (n J L : ℕ) (x y d b time : ℕ → ℕ)
    (hL : 2 ≤ L) (hseed : 2 * n - 1 ≤ L ^ 6) (hscale : L ^ 6 ≤ 128 * n)
    (hd0 : d 0 ≤ 2 * n - 1) (hs0 : x 0 + y 0 = 2) (ht0 : time 0 = 0)
    (hunit : d J = 1) (hpre : ∀ i < J, 1 < d i)
    (hres : ∀ i < J, b i = min (y i % d i) (d i - y i % d i))
    (hdec : ∀ i < J, d (i + 1) ≤ d i)
    (hstrict : ∀ i < J, 0 < b i → d (i + 1) < d i)
    (hzero : ∀ i, i + 1 < J → b i = 0 → 0 < b (i + 1))
    (hinc : ∀ i < J, x i + y i ≤ x (i + 1) + y (i + 1))
    (hgrowth : ∀ i < J, x (i + 1) + y (i + 1) ≤ x i + y i + d i)
    (htime : ∀ i < J, time (i + 1) ≤ time i + 2 * ((x i + y i) / d i) + 3)
    (hbad : ∀ i < J, 8 * L ^ 5 < d i → L < b i → L ≤ d i - d (i + 1))
    (hgood : ∀ i < J, 8 * L ^ 5 < d i → b i ≤ L →
      x (i + 1) = b i ∧ x (i + 1) + y (i + 1) = x i + y i + d i ∧
      ((y i % d i = b i ∧ d i = d (i + 1) + 2 * b i) ∨
       (y i % d i + b i = d i ∧ d i = d (i + 1) + 4 * b i))) :
    time J + 4 * (x J + y J) + 10 ≤ 3000000000 * n ^ 2 := by
  classical
  let S i := x i + y i
  let rank i := 2 * d i + if b i = 0 then 1 else 0
  have rhi (i) : rank i ≤ 2 * d i + 1 := by dsimp [rank]; split <;> omega
  have rlo (i) : 2 * d i ≤ rank i := by dsimp [rank]; omega
  have rstep (i) (hi : i < J) : rank (i + 1) < rank i := by
    by_cases e : d (i + 1) < d i
    · have := rhi (i + 1); have := rlo i; omega
    have bi : b i = 0 := by by_contra! H; exact e (hstrict i hi (by omega))
    have hij : i + 1 < J := by
      have hp := hpre i hi
      by_contra! he
      have ej : i + 1 = J := by omega
      rw [ej, hunit] at e
      omega
    have bn : b (i + 1) ≠ 0 := (hzero i hij bi).ne'
    simp [rank, bi, bn]
    have := hdec i hi
    omega
  have dist {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) := rank_drop rank rstep hij hj
  have slope {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) : d j ≤ d i := by
    have := dist hij hj
    have := rlo j
    have := rhi i
    omega
  have lpos : 0 < L := by omega
  have p6 : 2 ≤ L ^ 6 := calc
    2 ≤ L := hL
    _ = L ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right lpos (by decide : 1 ≤ 6)
  have p11 : 0 < L ^ 11 := by positivity
  have dtop (i) (hi : i ≤ J) : d i ≤ L ^ 6 := le_trans (slope (Nat.zero_le i) hi) (by omega)
  have jtop : J ≤ 2 * L ^ 6 + 1 := by
    have e := dist (Nat.zero_le J) le_rfl
    have e' := rhi 0
    simp only [Nat.sub_zero] at e
    omega
  have rough (i) (hi : i ≤ J) : S i ≤ 4 * L ^ 12 := by
    have gi := growth_on (S := S) (i := 0) (A := L ^ 6) (Nat.zero_le i) (by
      intro k _ hk
      exact (hgrowth k (by omega)).trans (Nat.add_le_add_left (dtop k (by omega)) _))
    change S 0 = 2 at hs0
    rw [Nat.sub_zero, hs0] at gi
    have upper := Nat.mul_le_mul_right (L ^ 6) (show i ≤ 2 * L ^ 6 + 1 by omega)
    have p := Nat.pow_le_pow_right lpos (by decide : 6 ≤ 12)
    nlinarith only [gi, upper, p, p6]
  let D := 8 * L ^ 5
  have dex : 0 < D := by dsimp [D]; positivity
  have hit : ∃ i : ℕ, i ≤ J ∧ d i ≤ D := ⟨J, le_rfl, by omega⟩
  let H := Nat.find hit
  have hh : H ≤ J ∧ d H ≤ D := Nat.find_spec hit
  have high (i) (hi : i < H) : D < d i := by
    by_contra! e
    exact Nat.find_min hit hi ⟨by omega, e⟩
  have hlen : H ≤ 2500 * L ^ 5 := A078109CrossingCount.high_length_le H L x y d b
    lpos (by omega) high (fun i hi => rough i (by omega)) (fun i hi => hres i (by omega))
    (fun i hi => hdec i (by omega)) (fun i hi => hinc i (by omega))
    (fun i hi => hbad i (by omega) (high i hi)) (fun i hi => hgood i (by omega) (high i hi))
    (fun i hi => hzero i (by omega))
  have highSum := growth_on (S := S) (i := 0) (A := L ^ 6) (Nat.zero_le H) (by
    intro k _ hk
    exact (hgrowth k (by omega)).trans (Nat.add_le_add_left (dtop k (by omega)) _))
  have lowSum := growth_on (S := S) (A := D) hh.1 (by
    intro k hk hkj
    exact (hgrowth k hkj).trans (Nat.add_le_add_left ((slope hk (by omega)).trans hh.2) _))
  have lowLen : J - H ≤ 4 * D := by
    have e := dist hh.1 le_rfl
    have e' := rhi H
    omega
  let M := 3000 * L ^ 11
  have sJ : S J ≤ M := by
    change S 0 = 2 at hs0
    rw [Nat.sub_zero, hs0] at highSum
    have a := Nat.mul_le_mul_right (L ^ 6) hlen
    have c := Nat.mul_le_mul_right D lowLen
    have p := Nat.pow_le_pow_right lpos (by decide : 10 ≤ 11)
    dsimp [D, M] at lowSum c ⊢
    nlinarith only [highSum, lowSum, a, c, p, p11]
  have sAll (i) (hi : i ≤ J) : S i ≤ M := by
    have inc (j : ℕ) (hij : i ≤ j) (hj : j ≤ J) : S i ≤ S j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (hinc j (by omega))
    exact (inc J hi le_rfl).trans sJ
  have rinj : Set.InjOn rank (Finset.range J : Set ℕ) := by
    intro i hi j hj e
    have hiJ := Finset.mem_range.mp hi
    have hjJ := Finset.mem_range.mp hj
    rcases le_total i j with h | h
    · have := dist h (by omega)
      omega
    · have := dist h (by omega)
      omega
  have bands := six_bands J L M d rank lpos
    (fun i hi => ⟨hpre i hi, dtop i (by omega)⟩) (fun i _ => rhi i) rinj
  have timed := elapsed_le (T := time) (J := J) (fun i => 2 * (M / d i) + 3) (by
    intro i hi
    have q := Nat.div_le_div_right (c := d i) (sAll i (by omega))
    have inc := htime i hi
    change time (i + 1) ≤ time i + 2 * (S i / d i) + 3 at inc
    omega)
  simp only [ht0, Nat.zero_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, Nat.nsmul_eq_mul] at timed
  have p6' := Nat.pow_le_pow_right lpos (by decide : 6 ≤ 12)
  have p11' := Nat.pow_le_pow_right lpos (by decide : 11 ≤ 12)
  have htotal : time J + 4 * (S J) + 10 ≤ 160000 * L ^ 12 := by
    dsimp [M] at bands sJ timed
    nlinarith only [timed, bands, sJ, jtop, p6, p6', p11']
  have sq := Nat.mul_le_mul hscale hscale
  change time J + 4 * (S J) + 10 ≤ _
  nlinarith only [htotal, sq, Nat.zero_le (n ^ 2)]

end A078109TrajectoryBound

open OMA.S_oeis_a078109 RecurrenceClock RecurrenceSteps RecurrenceBridge

theorem OMA.root : type_of% @OMA.S_oeis_a078109.main := by
  classical
  constructor
  · refine ⟨3000000000, ?_⟩
    intro n hn
    let L := A078109TrajectoryBound.scale n
    obtain ⟨hL,hseed,hscale⟩ := A078109TrajectoryBound.scale_bounds n hn
    change 2 ≤ L at hL
    have hL1 : 1 ≤ L := by omega
    let a := states n L
    have valid' (i : ℕ) : Represents (fun k => u (2*n) (k+1)) (a i) ∧ (a i).d%2=1 :=
      valid n L hn hL1 i
    have facts (i : ℕ) : LocalFacts L (a i) (a (i+1)) := local_facts _ hL1 _ (valid' i).2
    have exists_unit : ∃ i, (a i).d=1 := unit_reached n L hn hL1
    let J := Nat.find exists_unit
    have unit : (a J).d=1 := Nat.find_spec exists_unit
    have before (i : ℕ) (hi : i<J) : 1 < (a i).d := by
      have hne : (a i).d ≠ 1 := Nat.find_min exists_unit hi
      have ho := (valid' i).2
      omega
    have bound := A078109TrajectoryBound.quadratic_clock n J L
      (fun i => (a i).x) (fun i => (a i).y) (fun i => (a i).d)
      (fun i => (a i).b) (fun i => (a i).time)
      hL hseed hscale (le_refl _) rfl rfl unit before (fun _ _ => rfl)
      (fun i _ => (facts i).decreases) (fun i _ => (facts i).strict)
      (fun i hi hz => no_double_zero hL1 (valid' i).2 (before i (by omega))
        (primitive n L i hn hL1 (before i (by omega))) hz)
      (fun i _ => (facts i).grows) (fun i _ => (facts i).grows_le)
      (fun i _ => (facts i).cost) (fun i _ _ => (facts i).drop)
      (fun i _ => (facts i).good)
    have hv := (valid' J).1
    change At _ (a J).time (a J).x (a J).y (a J).d at hv
    rw [unit] at hv
    have hb := unit_boundary (source_orbit _) hv
    refine ⟨_, _, ?_, boundary_clock hb⟩
    omega
  · exact fun n _ => RecurrenceCycle.odd_settles n

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a078109_R1.H1 := OMA.root.1
