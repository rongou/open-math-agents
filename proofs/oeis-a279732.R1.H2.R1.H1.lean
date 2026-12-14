import OMAReductions.R_oeis_a279732_R1_H2_R1


/-!
Triangular forcing seeds for OEIS A279732 (Remy Sigrist).
The definitions of the canonical mechanism follow minimumnz's parent R1.
Its realization was already announced by minimumnz and rothsa; no new
realization result is claimed here. The new argument transports a finite
first-crossing barrier through weighted triangular costs and reduces H2
to forcing seeds at unbounded weights. That remaining assertion is not
proved here. The transport and canonical bridge were independently checked
on paper and then compiled with the exact parent import.
-/

namespace A279732Canonical

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma two_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  exact Nat.mul_div_cancel' h

@[simp] lemma tri_zero : tri 0 = 0 := by norm_num [tri]

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  have h := two_tri n
  have h' := two_tri (n + 1)
  nlinarith

lemma le_tri (n : ℕ) : n ≤ tri n := by
  have h := two_tri n
  nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ n + 1 by omega)]

lemma tri_strictMono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_succ]
  omega

def rank (x : ℕ) : ℕ := Nat.findGreatest (fun b => tri b ≤ x) x
def rem (x : ℕ) : ℕ := x - tri (rank x)

lemma rank_tri_le (x : ℕ) : tri (rank x) ≤ x := by
  exact Nat.findGreatest_spec (P := fun b => tri b ≤ x) (m := 0)
    (Nat.zero_le x) (by simp)

lemma lt_tri_rank_succ (x : ℕ) : x < tri (rank x + 1) := by
  by_contra h
  have ht : tri (rank x + 1) ≤ x := by omega
  have hb : rank x + 1 ≤ x := (le_tri _).trans ht
  have := Nat.findGreatest_is_greatest (P := fun b => tri b ≤ x)
    (n := x) (k := rank x + 1) (by unfold rank; omega) hb
  exact this ht

lemma decomp (x : ℕ) : x = tri (rank x) + rem x ∧ rem x ≤ rank x := by
  have h := rank_tri_le x
  have h' := lt_tri_rank_succ x
  rw [tri_succ] at h'
  unfold rem
  omega

lemma rank_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rank x = b := by
  have hd := decomp x
  rcases lt_trichotomy (rank x) b with h | h | h
  · have hh := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
    rw [tri_succ] at hh
    omega
  · exact h
  · have hh := tri_strictMono.monotone (show b + 1 ≤ rank x by omega)
    rw [tri_succ] at hh
    omega

lemma rem_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rem x = u := by
  rw [rem, rank_eq hx hu, hx]
  omega

@[simp] lemma rank_zero : rank 0 = 0 := rank_eq (b := 0) (u := 0) (by simp) (by omega)
@[simp] lemma rem_zero : rem 0 = 0 := by simp [rem]

lemma rank_pos {x : ℕ} (hx : 0 < x) : 0 < rank x := by
  have h := lt_tri_rank_succ x
  by_contra hn
  have hz : rank x = 0 := by omega
  simp [hz, tri] at h
  omega

lemma rem_lt {x : ℕ} (hx : 0 < x) : rem x < x := by
  have hd := decomp x
  have hp := rank_pos hx
  have hle := le_tri (rank x)
  omega

def cost : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
      let b := rank (x + 1)
      let q := cost (rem (x + 1))
      (b + q.1, b + q.2 + q.1)
termination_by x => x
decreasing_by exact rem_lt (by omega)

def A (x : ℕ) : ℕ := (cost x).1
def C (x : ℕ) : ℕ := (cost x).2

@[simp] lemma A_zero : A 0 = 0 := by simp [A, cost]
@[simp] lemma C_zero : C 0 = 0 := by simp [C, cost]

lemma cost_step {x : ℕ} (hx : 0 < x) :
    A x = rank x + A (rem x) ∧ C x = rank x + C (rem x) + A (rem x) := by
  cases x with
  | zero => omega
  | succ x => simp [A, C, cost]

lemma cost_tri (b u : ℕ) (hb : 0 < b) (hu : u ≤ b) :
    A (tri b + u) = b + A u ∧ C (tri b + u) = b + C u + A u := by
  have hp : 0 < tri b + u := by have := le_tri b; omega
  simpa only [rank_eq (x := tri b + u) rfl hu, rem_eq (x := tri b + u) rfl hu]
    using cost_step hp

lemma cost_linear (x : ℕ) : A x ≤ x ∧ C x ≤ 2 * x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hx : x = 0
      · subst x; simp
      have hp : 0 < x := by omega
      have hs := cost_step hp
      have hd := decomp x
      have hi := ih (rem x) (rem_lt hp)
      have hb := rank_pos hp
      have ht := two_tri (rank x)
      constructor
      · have := le_tri (rank x)
        omega
      · have hbb : rank x ≤ (rank x)^2 := Nat.le_self_pow (by omega) _
        nlinarith

def r : ℕ → ℕ
  | 0 => 0
  | j + 1 => rem (j + 1 - C (r j))

lemma twice_le_tri_add_one (u : ℕ) : 2 * u ≤ tri u + 1 := by
  have ht := two_tri u
  rcases u with _ | _ | u
  · simp
  · norm_num [tri]
  · nlinarith

lemma remainder_budget (j : ℕ) : tri (r j) ≤ j := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
      have hc := (cost_linear (r j)).2
      have ht := twice_le_tri_add_one (r j)
      have hb : C (r j) ≤ j + 1 := by omega
      have hd := decomp (j + 1 - C (r j))
      have hm := tri_strictMono.monotone hd.2
      change tri (rem (j + 1 - C (r j))) ≤ j + 1
      omega

lemma recurrence (j : ℕ) : ∃ h : ℕ,
    j + 1 = tri h + C (r j) + r (j + 1) ∧ r (j + 1) ≤ h := by
  have ht := remainder_budget j
  have h2 := twice_le_tri_add_one (r j)
  have hc := (cost_linear (r j)).2
  have hb : C (r j) ≤ j + 1 := by omega
  have hd := decomp (j + 1 - C (r j))
  refine ⟨rank (j + 1 - C (r j)), ?_, ?_⟩
  · change j + 1 = tri (rank (j + 1 - C (r j))) + C (r j) +
      rem (j + 1 - C (r j))
    omega
  · exact hd.2

end A279732Canonical




namespace A279732Forcing

/-- Every finite path below `K` reaches the level without overshooting it.
The next state would be `K + h - F (x h)`, so the last inequality is the
barrier excluding a strict overshoot. -/
def Forces (F : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ (h : ℕ) (x : ℕ → ℕ),
    (∀ i ≤ h, x i < K) →
    (∀ i < h, x (i + 1) + F (x i) = K + i) →
    h ≤ F (x h)

/-- A shifted terminal interval transports the first-crossing barrier. -/
theorem transport {F G : ℕ → ℕ} {T K B E M : ℕ}
    (hB : 0 < B) (hmargin : M + E + 1 ≤ K)
    (hbound : ∀ x < T + K, F x ≤ B + M)
    (hlower : ∀ x < T + K, T + K ≤ x + B + M → B ≤ F x + E)
    (hblock : ∀ w < K, F (T + w) = B + G w)
    (hforce : Forces G K) : Forces F (T + K) := by
  intro h x hx hrec
  by_cases hh0 : h = 0
  · omega
  have hl : ∀ i, 1 ≤ i → i ≤ h → T + K + i - 1 ≤ x i + B + M := by
    intro i hi hih
    have he := hrec (i - 1) (by omega)
    have hb := hbound (x (i - 1)) (hx _ (by omega))
    have hi' : i - 1 + 1 = i := by omega
    rw [hi'] at he
    omega
  by_cases hh : h < B
  · have hlh := hl h (by omega) le_rfl
    have hw := hlower (x h) (hx h le_rfl) (by omega)
    by_contra hn
    have hTx : T ≤ x h := by omega
    have he := hblock (x h - T) (by have := hx h le_rfl; omega)
    have hs : T + (x h - T) = x h := by omega
    rw [hs] at he
    omega
  · have hBh : B ≤ h := by omega
    let w : ℕ → ℕ := fun i => x (B + i) - T
    have hwlow : ∀ i ≤ h - B, T ≤ x (B + i) := by
      intro i hi
      have he := hl (B + i) (by omega) (by omega)
      omega
    have hwlt : ∀ i ≤ h - B, w i < K := by
      intro i hi
      have he := hx (B + i) (by omega)
      dsimp [w]
      omega
    have hwF : ∀ i ≤ h - B, F (x (B + i)) = B + G (w i) := by
      intro i hi
      have he := hblock (w i) (hwlt i hi)
      have hs : T + w i = x (B + i) := by
        have := hwlow i hi
        dsimp [w]
        omega
      rwa [hs] at he
    have hwrec : ∀ i < h - B, w (i + 1) + G (w i) = K + i := by
      intro i hi
      have he := hrec (B + i) (by omega)
      have hf := hwF i (by omega)
      have hs := hwlow (i + 1) (by omega)
      have hi' : B + i + 1 = B + (i + 1) := by omega
      rw [hi', hf] at he
      dsimp [w] at *
      omega
    have hc := hforce (h - B) w hwlt hwrec
    have hf := hwF (h - B) le_rfl
    have hs : B + (h - B) = h := by omega
    rw [hs] at hf
    omega

end A279732Forcing


namespace A279732Forcing

open A279732Canonical

def F (d x : ℕ) : ℕ := C x + d * A x

lemma F_decomp (d x : ℕ) :
    F d x = (d + 1) * rank x + F (d + 1) (rem x) := by
  by_cases hx : x = 0
  · subst x; simp [F]
  have hs := cost_step (show 0 < x by omega)
  simp only [F]
  rw [hs.1, hs.2]
  ring

lemma F_tri (d b u : ℕ) (hu : u ≤ b) :
    F d (tri b + u) = (d + 1) * b + F (d + 1) u := by
  rw [F_decomp, rank_eq rfl hu, rem_eq rfl hu]

lemma rank_le_F (d x : ℕ) : (d + 1) * rank x ≤ F d x := by
  rw [F_decomp]
  omega

lemma rank_le_of_le_block {x K : ℕ} (hx : x ≤ tri K + K) : rank x ≤ K := by
  by_contra hn
  have ht := tri_strictMono.monotone (show K + 1 ≤ rank x by omega)
  have hd := rank_tri_le x
  rw [tri_succ] at ht
  omega

lemma le_rank_of_tri_le {b x : ℕ} (hx : tri b ≤ x) : b ≤ rank x := by
  by_contra hn
  have ht := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
  have hd := lt_tri_rank_succ x
  omega

lemma F_bound_block {d K M : ℕ}
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M) :
    ∀ x ≤ tri K + K, F d x ≤ (d + 1) * K + M := by
  intro x hx
  have hr := rank_le_of_le_block hx
  have hd := decomp x
  have hm := hmax (rem x) (hd.2.trans hr)
  have hp := Nat.mul_le_mul_left (d + 1) hr
  rw [F_decomp]
  omega

theorem weighted_transport {d K M : ℕ}
    (hmargin : M + (d + 1) * (d + 2) + 1 ≤ K)
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M)
    (hforce : Forces (F (d + 1)) K) :
    Forces (F d) (tri K + K) := by
  have hK : 0 < K := by omega
  have hdK : d + 2 ≤ K := by nlinarith
  apply transport (B := (d + 1) * K) (E := (d + 1) * (d + 2))
    (M := M) (by positivity) hmargin
  · intro x hx
    exact F_bound_block hmax x (by omega)
  · intro x hx hl
    let b := K - d - 2
    have hb : b + d + 2 = K := by dsimp [b]; omega
    have htK := two_tri K
    have htb := two_tri b
    have htri : tri b ≤ x := by nlinarith
    have hr := le_rank_of_tri_le htri
    have hf := rank_le_F d x
    have hm := Nat.mul_le_mul_left (d + 1) hr
    nlinarith
  · intro w hw
    exact F_tri d K w (by omega)
  · exact hforce

/-- A finite forcing seed with enough margin for its next triangular lift. -/
def Seed (d K : ℕ) : Prop :=
  (∀ x ≤ K, F d x + d * (d + 1) + 1 ≤ K) ∧ Forces (F d) K

lemma seed_pos {d K : ℕ} (h : Seed d K) : 0 < K := by
  have := h.1 0 (Nat.zero_le K)
  omega

def liftIndex (K : ℕ) : ℕ := tri K + K

theorem seed_lift {d K : ℕ} (h : Seed (d + 1) K) :
    Seed d (liftIndex K) := by
  have hseed : ∀ x ≤ K, F (d + 1) x + (d + 1) * (d + 2) + 1 ≤ K := by
    intro x hx
    simpa [Nat.add_assoc] using h.1 x hx
  let M := K - ((d + 1) * (d + 2) + 1)
  have hmargin : M + (d + 1) * (d + 2) + 1 ≤ K := by
    have := hseed 0 (Nat.zero_le K)
    dsimp [M]
    omega
  have hmax : ∀ x ≤ K, F (d + 1) x ≤ M := by
    intro x hx
    have := hseed x hx
    dsimp [M]
    omega
  constructor
  · intro x hx
    have hb := F_bound_block hmax x hx
    have ht := two_tri K
    have hK : 2 * d + 2 ≤ K := by nlinarith
    have hsq := Nat.mul_le_mul_left K hK
    dsimp [liftIndex] at *
    nlinarith
  · exact weighted_transport hmargin hmax h.2

end A279732Forcing

namespace A279732Forcing

open A279732Canonical

lemma canonical_step {j : ℕ} (hj : 0 < j) :
    r j = rem (j - C (r (j - 1))) := by
  cases j with
  | zero => omega
  | succ j => simp [r]

lemma canonical_le_of_lt_tri_succ {j K : ℕ} (hj : j < tri (K + 1)) :
    r j ≤ K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K + 1 ≤ r j by omega)
  omega

lemma canonical_lt_of_lt_tri {j K : ℕ} (hj : j < tri K) : r j < K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K ≤ r j by omega)
  omega

theorem canonical_zero_of_forcing {K : ℕ} (hK : 0 < K)
    (hmax : ∀ x ≤ K, C x < K) (hf : Forces C K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  have hTK : 0 < tri K := (Nat.zero_lt_of_lt hK).trans_le (le_tri K)
  let x : ℕ → ℕ := fun i => r (tri K + i - 1)
  have hxl : ∀ i ≤ K, x i ≤ K := by
    intro i hi
    apply canonical_le_of_lt_tri_succ
    rw [tri_succ]
    omega
  have hex : ∃ h, C (x h) ≤ h := ⟨K, (hmax _ (hxl K le_rfl)).le⟩
  let h := Nat.find hex
  have hhit : C (x h) ≤ h := Nat.find_spec hex
  have hhK : h ≤ K := Nat.find_min' hex ((hmax _ (hxl K le_rfl)).le)
  have hpre : ∀ i < h, i < C (x i) := by
    intro i hi
    have := Nat.find_min hex hi
    omega
  have hstep : ∀ i ≤ K, r (tri K + i) = rem (tri K + i - C (x i)) := by
    intro i hi
    exact canonical_step (by omega)
  have hrec : ∀ i < h, x (i + 1) + C (x i) = K + i := by
    intro i hi
    have hc := hmax (x i) (hxl i (by omega))
    have hp := hpre i hi
    have ht := tri_succ (K - 1)
    have hk' : K - 1 + 1 = K := by omega
    rw [hk'] at ht
    have he : tri K + i - C (x i) = tri (K - 1) + (K + i - C (x i)) := by
      omega
    have hu : K + i - C (x i) ≤ K - 1 := by omega
    have hr := rem_eq he hu
    have hs := hstep i (by omega)
    rw [hr] at hs
    change r (tri K + i) + C (x i) = K + i
    rw [hs]
    omega
  have hxlt : ∀ i ≤ h, x i < K := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      exact canonical_lt_of_lt_tri (by omega)
    · have he := hrec (i - 1) (by omega)
      have hp := hpre (i - 1) (by omega)
      have hi' : i - 1 + 1 = i := by omega
      rw [hi'] at he
      omega
  have hbarrier := hf h x hxlt hrec
  have hcost : C (x h) = h := by omega
  refine ⟨tri K + h, by omega, ?_, ?_⟩
  · rw [tri_succ]
    omega
  · rw [hstep h hhK, hcost]
    exact rem_eq (b := K) (u := 0) (by omega) (Nat.zero_le K)

theorem canonical_zero_of_seed {K : ℕ} (h : Seed 0 K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  apply canonical_zero_of_forcing (seed_pos h)
  · intro x hx
    have := h.1 x hx
    simpa [F] using this
  · simpa only [Forces, F, Nat.zero_mul, Nat.add_zero] using h.2

def liftMany : ℕ → ℕ → ℕ
  | 0, K => K
  | n + 1, K => liftMany n (liftIndex K)

theorem seed_lift_many (n d K : ℕ) (h : Seed (d + n) K) :
    Seed d (liftMany n K) := by
  induction n generalizing d K with
  | zero => simpa [liftMany] using h
  | succ n ih =>
      have hs : Seed ((d + n) + 1) K := by
        simpa [Nat.add_assoc] using h
      exact ih d (liftIndex K) (seed_lift hs)

lemma liftMany_ge (n K : ℕ) (hK : 0 < K) : K + n ≤ liftMany n K := by
  induction n generalizing K with
  | zero => simp [liftMany]
  | succ n ih =>
      have hg : K + 1 ≤ liftIndex K := by
        have := le_tri K
        dsimp [liftIndex]
        omega
      have hh := ih (liftIndex K) (by omega)
      change K + (n + 1) ≤ liftMany n (liftIndex K)
      omega

end A279732Forcing

open A279732Canonical A279732Forcing

private theorem lifts_eq_iterate (d K : ℕ) :
    liftMany d K = (fun k : ℕ => k * (k + 1) / 2 + k)^[d] K := by
  induction d generalizing K with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, liftMany, ih]
    rfl

theorem OMA.solution : OMA.R_oeis_a279732_R1_H2_R1.H1 := by
  refine ⟨A,C,r,A_zero,C_zero,rfl,cost_tri,recurrence,?_⟩
  intro d K h
  change Seed d K at h
  have hl : Seed 0 (liftMany d K) := by
    apply seed_lift_many d 0 K
    simpa using h
  obtain ⟨j,hlo,hhi,hz⟩ := canonical_zero_of_seed hl
  have hg := liftMany_ge d K (seed_pos h)
  have hb := le_tri (liftMany d K)
  refine ⟨j, by omega, ?_, ?_, hz⟩
  · simpa only [tri,lifts_eq_iterate] using hlo
  · simpa only [tri,lifts_eq_iterate] using hhi
