import OMAStatements.S_oeis_a145300

/-! Shevelev's limit reduces to finding a prime just below a translated
square. The window length in H2 is measured in the original prime scale. -/

namespace OMA.R_oeis_a145300_R1

open OMA.S_oeis_a145300 Filter Real
open scoped Topology

/-- Factor-pair description of the perfect-square test for odd primes. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → 3 ≤ p → q.Prime → p ≤ q →
  (IsSquare (⌈Real.sqrt ((q*p : ℕ):ℝ)⌉₊^2-q*p) ↔ Real.sqrt q-Real.sqrt p<Real.sqrt 2)

/-- Backward prime intervals at the translated-square endpoints. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ p n ≤ q ∧
  (q:ℝ) < (Real.sqrt (p n)+Real.sqrt 2)^2 ∧
  (Real.sqrt (p n)+Real.sqrt 2)^2-(q:ℝ) < ε*Real.sqrt (p n)

lemma three_le_prime {n : ℕ} (hn : 2≤n) : 3≤p n := by
  unfold p
  rw [← Nat.nth_prime_one_eq_three]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

/-- The supremum in the definition is attained and is exactly the last
prime in the indicated half-open interval. -/
lemma last_prime (cut : H1) {n : ℕ} (hn : 2≤n) :
    IsGreatest {q : ℕ | q.Prime ∧ p n ≤ q ∧
      (q:ℝ)<(Real.sqrt (p n)+Real.sqrt 2)^2} (a n) := by
  let S := {q : ℕ | q.Prime ∧ IsSquare (⌈Real.sqrt ((q*p n:ℕ):ℝ)⌉₊^2-q*p n)}
  let u := Real.sqrt (p n)+Real.sqrt 2
  have hu : 0<u := by dsimp [u];positivity
  have hp : (p n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h3 := three_le_prime hn
  have equiv (q : ℕ) (hq : q.Prime) (hpq : p n ≤ q) :
      q ∈ S ↔ (q:ℝ)<u^2 := by
    change (_ ∧ _) ↔ _
    rw [and_iff_right hq,cut _ _ hp h3 hq hpq,← Real.sqrt_lt' hu]
    dsimp [u];constructor <;> intro h <;> linarith
  have below : (p n:ℝ)<u^2 := by
    rw [← Real.sqrt_lt' hu];dsimp [u];linarith [Real.one_lt_sqrt_two]
  have pm := (equiv _ hp le_rfl).mpr below
  have bound : S ⊆ Set.Iic ⌈u^2⌉₊ := by
    intro q hq
    change q ≤ ⌈u^2⌉₊
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    by_cases hle : p n≤q
    · exact ((equiv q hq.1 hle).mp hq).le
    · exact (show (q:ℝ)≤p n by exact_mod_cast (show q≤p n by omega)).trans below.le
  have fin := (Set.finite_Iic _).subset bound
  have hm : a n ∈ S := (show S.Nonempty from ⟨p n,pm⟩).csSup_mem fin
  have pa : p n ≤ a n := le_csSup fin.bddAbove pm
  refine ⟨⟨hm.1,pa,(equiv _ hm.1 pa).mp hm⟩,?_⟩
  intro q hq
  exact le_csSup fin.bddAbove ((equiv _ hq.1 hq.2.1).mpr hq.2.2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145300.main := by
  intro cut cover
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [cover ε he,eventually_ge_atTop 2] with n h hn
  obtain ⟨q,hq,hpq,qu,near⟩ := h
  have hg := last_prime cut hn
  have qa := hg.2 (show q ∈ _ from ⟨hq,hpq,qu⟩)
  have qa' : Real.sqrt q≤Real.sqrt (a n) := Real.sqrt_le_sqrt (by exact_mod_cast qa)
  let u := Real.sqrt (p n)+Real.sqrt 2
  have hu : 0<u := by dsimp [u];positivity
  have au : Real.sqrt (a n)<u := (Real.sqrt_lt' hu).mpr hg.1.2.2
  have uq : Real.sqrt q<u := (Real.sqrt_lt' hu).mpr qu
  have ps : 0<Real.sqrt (p n) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<p n by have := three_le_prime hn;omega))
  have l : Real.sqrt (p n) ≤ u+Real.sqrt q := by
    dsimp [u];linarith [Real.sqrt_nonneg (2:ℝ),Real.sqrt_nonneg (q:ℝ)]
  have diff : u-Real.sqrt q<ε := by
    change u^2-(q:ℝ)<ε*Real.sqrt (p n) at near
    have sq := Real.sq_sqrt (show 0≤(q:ℝ) by positivity)
    have prod := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr uq.le)
    exact (lt_of_mul_lt_mul_right (by nlinarith : (u-Real.sqrt q)*Real.sqrt (p n)<ε*Real.sqrt (p n)) ps.le)
  rw [Real.dist_eq,abs_lt]
  dsimp [u] at au diff
  constructor <;> linarith

/-- The covering condition is necessary as well as sufficient. -/
lemma cover_of_limit (cut : H1) (lim : type_of% @OMA.S_oeis_a145300.main) : H2 := by
  intro ε he
  have close := Metric.tendsto_nhds.mp lim (ε/4) (by positivity)
  filter_upwards [close,eventually_ge_atTop 2] with n h hn
  have hg := (last_prime cut hn).1
  refine ⟨a n,hg.1,hg.2.1,hg.2.2,?_⟩
  let u := Real.sqrt (p n)+Real.sqrt 2
  have pos : 0<u := by dsimp [u];positivity
  have au := (Real.sqrt_lt' pos).mpr hg.2.2
  have s : Real.sqrt 2 ≤ Real.sqrt (p n) := Real.sqrt_le_sqrt (by exact_mod_cast (show 2≤p n by have := three_le_prime hn;omega))
  have upper : u+Real.sqrt (a n) ≤ 4*Real.sqrt (p n) := by dsimp [u] at *;linarith
  rw [Real.dist_eq,abs_lt] at h
  have deficit : u-Real.sqrt (a n)<ε/4 := by dsimp [u];linarith [h.1]
  have positive : 0<u+Real.sqrt (a n) := by positivity
  have b1 := mul_lt_mul_of_pos_right deficit positive
  have b2 := mul_le_mul_of_nonneg_left upper (by positivity : 0≤ε/4)
  change u^2-(a n:ℝ)<ε*Real.sqrt (p n)
  nlinarith [Real.sq_sqrt (show 0≤(a n:ℝ) by positivity)]

/-- The normalized error is bounded by one consecutive prime square-root
gap, namely the gap that contains the translated endpoint. -/
lemma crossing {n : ℕ} (hn : 2≤n) (cut : H1) :
    ∃ k : ℕ, n-1 ≤ k ∧ Nat.nth Nat.Prime k = a n ∧
      Real.sqrt (p n)+Real.sqrt 2 ≤ Real.sqrt (Nat.nth Nat.Prime (k+1)) := by
  have g := last_prime cut hn
  let k := Nat.count Nat.Prime (a n)
  have ak : Nat.nth Nat.Prime k = a n := Nat.nth_count g.1.1
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have nk : n-1≤k := mono.le_iff_le.mp (ak ▸ g.1.2.1)
  refine ⟨k,nk,ak,?_⟩
  by_contra! lt
  have larger : a n < Nat.nth Nat.Prime (k+1) := by rw [← ak];exact mono (by omega)
  have u0 : 0<Real.sqrt (p n)+Real.sqrt 2 := by positivity
  have back := g.2 (show Nat.nth Nat.Prime (k+1) ∈ _ from
    ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,g.1.2.1.trans larger.le,(Real.sqrt_lt' u0).mp lt⟩)
  omega

/-- Convergence of consecutive prime square-root gaps (the A079296
conjecture) suffices for Shevelev's ordinary limit. -/
lemma limit_of_prime_gaps (cut : H1)
    (gaps : Tendsto (fun k : ℕ => Real.sqrt (Nat.nth Nat.Prime (k+1))-
      Real.sqrt (Nat.nth Nat.Prime k)) atTop (𝓝 0)) :
    type_of% @OMA.S_oeis_a145300.main := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,small⟩ := eventually_atTop.mp (gaps.eventually_lt_const he)
  filter_upwards [eventually_ge_atTop (N+2)] with n hn
  have hn2 : 2≤n := by omega
  obtain ⟨k,nk,ak,next⟩ := crossing hn2 cut
  have gap := small k (by omega)
  rw [ak] at gap
  have u0 : 0<Real.sqrt (p n)+Real.sqrt 2 := by positivity
  have upper := (Real.sqrt_lt' u0).mpr (last_prime cut hn2).1.2.2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a145300_R1
