import OMAStatements.S_mo_284101

open Filter Set Topology TopologicalSpace MeasureTheory
open OMA.S_mo_284101

namespace OMA.Mo284101

-- A sample of length k is chosen by k successive cofinite quantifiers.
def Good : ℕ → (List ℕ → Prop) → Prop
  | 0, P => P []
  | k + 1, P => ∀ᶠ n in atTop, Good k (fun s => P (n :: s))

def Rich : ℕ → (List ℕ → Prop) → Prop
  | 0, P => P []
  | k + 1, P => ∃ᶠ n in atTop, Rich k (fun s => P (n :: s))

theorem good_mono (k : ℕ) {P Q : List ℕ → Prop} (h : ∀ s, P s → Q s) :
    Good k P → Good k Q := by
  induction k generalizing P Q with
  | zero => exact h []
  | succ k ih => exact fun hp => hp.mono fun n hn => ih (fun s => h (n :: s)) hn

theorem good_and (k : ℕ) {P Q : List ℕ → Prop} :
    Good k P → Good k Q → Good k (fun s => P s ∧ Q s) := by
  induction k generalizing P Q with
  | zero => exact And.intro
  | succ k ih => exact fun hp hq => (hp.and hq).mono fun _ h => ih h.1 h.2

theorem good_true (k : ℕ) : Good k (fun _ => True) := by
  induction k with
  | zero => trivial
  | succ k ih => exact Eventually.of_forall fun _ => ih

theorem rich_true (k : ℕ) : Rich k (fun _ => True) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    change ∃ᶠ _ : ℕ in atTop, Rich k (fun _ => True)
    simpa using ih

theorem rich_dual (k : ℕ) (P : List ℕ → Prop) :
    Rich k P ↔ ¬ Good k (fun s => ¬ P s) := by
  induction k generalizing P with
  | zero => simp [Good, Rich]
  | succ k ih => simp only [Good, Rich, Filter.Frequently, ih, not_not]

theorem rich_split (k l M : ℕ) (P : List ℕ → Prop) (h : Rich (k + l) P) :
    ∃ (s : List ℕ) (N : ℕ), s.length = k ∧ M ≤ N ∧
      (∀ a ∈ s, M ≤ a ∧ a < N) ∧ Rich l (fun t => P (s ++ t)) := by
  induction k generalizing P M with
  | zero =>
    exact ⟨[], M, rfl, le_rfl, by simp, by simpa using h⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    change ∃ᶠ n in atTop, Rich (k + l) (fun s => P (n :: s)) at h
    obtain ⟨n, hn, hpn⟩ := frequently_atTop.mp h M
    obtain ⟨s, N, hs, hMN, hb, hr⟩ := ih (n + 1) _ hpn
    refine ⟨n :: s, N, by simp [hs], by omega, ?_, hr⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hn, by omega⟩
    · obtain ⟨h₁, h₂⟩ := hb a ha
      exact ⟨by omega, h₂⟩

def prefixCount (s : List ℕ) (t : ℕ) : ℕ :=
  (s.filter fun a => decide (a ≤ t)).length

theorem prefixCount_le (s : List ℕ) (t : ℕ) : prefixCount s t ≤ s.length :=
  List.length_filter_le _ _

theorem prefixCount_zero {s : List ℕ} {t : ℕ} (h : ∀ a ∈ s, t < a) :
    prefixCount s t = 0 := by
  unfold prefixCount
  have he : s.filter (fun a => decide (a ≤ t)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simpa using (not_le_of_gt (h a ha)))
  rw [he]
  rfl

theorem prefixCount_all {s : List ℕ} {t : ℕ} (h : ∀ a ∈ s, a ≤ t) :
    prefixCount s t = s.length := by
  unfold prefixCount
  rw [List.filter_eq_self.mpr]
  intro a ha
  simpa using h a ha

theorem prefixCount_append (s b : List ℕ) (t : ℕ) :
    prefixCount (s ++ b) t = prefixCount s t + prefixCount b t := by
  simp [prefixCount, List.filter_append]

theorem prefixCount_cons (a : ℕ) (s : List ℕ) (t : ℕ) :
    prefixCount (a :: s) t = (if a ≤ t then 1 else 0) + prefixCount s t := by
  split_ifs with h <;> simp [prefixCount, h, Nat.add_comm]

-- Choose one entry of the shorter sample, then a block of r entries of the longer one.
theorem close_samples (k r M : ℕ) (P Q : List ℕ → Prop)
    (hP : Rich k P) (hQ : Rich (k * r) Q) :
    ∃ a b : List ℕ, P a ∧ Q b ∧ a.length = k ∧ b.length = k * r ∧
      (∀ x ∈ a, M ≤ x) ∧ (∀ x ∈ b, M ≤ x) ∧
      ∀ t, prefixCount b t ≤ prefixCount a t * r ∧
        prefixCount a t * r ≤ prefixCount b t + r := by
  induction k generalizing P Q M with
  | zero =>
    exact ⟨[], [], hP, by simpa only [Nat.zero_mul, Rich] using hQ, rfl, by simp,
      by simp, by simp, by simp [prefixCount]⟩
  | succ k ih =>
    change ∃ᶠ n in atTop, Rich k (fun s => P (n :: s)) at hP
    obtain ⟨x, hMx, hx⟩ := frequently_atTop.mp hP M
    rw [Nat.succ_mul, Nat.add_comm] at hQ
    obtain ⟨s, N, hs, hN, hNs, hQ⟩ := rich_split r (k * r) (x + 1) Q hQ
    obtain ⟨a, b, ha, hb, hal, hbl, haN, hbN, hdist⟩ :=
      ih N _ _ hx hQ
    refine ⟨x :: a, s ++ b, ha, hb, by simp [hal], by simp [hs, hbl, Nat.succ_mul, Nat.add_comm],
      ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hMx
      · have := haN y hy
        omega
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · have := (hNs y hy).1
        omega
      · have := hbN y hy
        omega
    · intro t
      rw [prefixCount_cons, prefixCount_append]
      obtain ⟨hd₁, hd₂⟩ := hdist t
      by_cases ht : N ≤ t
      · have hxt : x ≤ t := by omega
        have hst := prefixCount_all (t := t) fun y hy => (hNs y hy).2.le.trans ht
        rw [if_pos hxt, hst, hs, Nat.add_mul, Nat.one_mul]
        omega
      · have hat := prefixCount_zero (t := t) fun y hy => lt_of_lt_of_le (by omega) (haN y hy)
        have hbt := prefixCount_zero (t := t) fun y hy => lt_of_lt_of_le (by omega) (hbN y hy)
        rw [hat, hbt]
        by_cases hxt : x ≤ t
        · have hbnd := prefixCount_le s t
          rw [hs] at hbnd
          simp [hxt, hbnd]
        · have hst := prefixCount_zero (t := t) fun y hy => lt_of_lt_of_le (by omega) (hNs y hy).1
          simp [hxt, hst]

theorem rich_of_good (k : ℕ) {P : List ℕ → Prop} (h : Good k P) : Rich k P := by
  induction k generalizing P with
  | zero => exact h
  | succ k ih => exact (h.mono fun _ hn => ih hn).frequently

noncomputable def stepValue (k : ℕ) (s : List ℕ) (t : ℕ) : ℝ :=
  min 1 ((prefixCount s t : ℝ) / (k : ℝ))

noncomputable def profile (p : ℕ × List ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (stepValue (2 ^ p.1) p.2) continuous_of_discreteTopology 1 (by
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact min_le_left _ _
      · exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

def Sample := Set.range profile

noncomputable instance : MetricSpace Sample := inferInstanceAs (MetricSpace (Set.range profile))

instance : Countable Sample := (Set.countable_range profile).to_subtype

noncomputable def point (n : ℕ) (s : List ℕ) : Sample :=
  ⟨profile (n, s), ⟨(n, s), rfl⟩⟩

theorem point_apply (n : ℕ) (s : List ℕ) (hs : s.length = 2 ^ n) (t : ℕ) :
    (point n s).val t = (prefixCount s t : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  change stepValue (2 ^ n) s t = _
  unfold stepValue
  apply min_eq_right
  have hp : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  exact_mod_cast (prefixCount_le s t).trans_eq hs

-- Use a cofinite quantifier over the powers of two so that the sample sizes divide.
def sampleFilter : Filter Sample where
  sets := {U | ∀ᶠ n in atTop, Good (2 ^ n) (fun s => point n s ∈ U)}
  univ_sets := Eventually.of_forall fun n => good_true (2 ^ n)
  sets_of_superset hU hUV := hU.mono fun n hn => good_mono (2 ^ n) (fun _ hx => hUV hx) hn
  inter_sets hU hV := (hU.and hV).mono fun n hn => good_and (2 ^ n) hn.1 hn.2

theorem sample_neBot : sampleFilter.NeBot := by
  rw [Filter.neBot_iff]
  intro he
  have h : (∅ : Set Sample) ∈ sampleFilter := by rw [he]; simp
  change ∀ᶠ n in atTop, Good (2 ^ n) (fun s => point n s ∈ (∅ : Set Sample)) at h
  obtain ⟨n, hn⟩ := h.exists
  apply (rich_dual (2 ^ n) (fun _ => True)).1 (rich_true (2 ^ n))
  exact good_mono (2 ^ n) (fun _ hx => False.elim hx) hn

theorem measurable_eventually_nat {Y : Type} [MeasurableSpace Y]
    (P : ℕ → Y → Prop) (hP : ∀ n, MeasurableSet {y | P n y}) :
    MeasurableSet {y | ∀ᶠ n in atTop, P n y} := by
  have he : {y | ∀ᶠ n in atTop, P n y} = ⋃ N : ℕ, ⋂ n : ℕ, {y | N ≤ n → P n y} := by
    ext y
    simp [eventually_atTop]
  rw [he]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
  by_cases hn : N ≤ n
  · simpa [hn] using hP n
  · simp [hn]

theorem measurable_good {Y : Type} [MeasurableSpace Y]
    (k : ℕ) (P : List ℕ → Y → Prop) (hP : ∀ s, MeasurableSet {y | P s y}) :
    MeasurableSet {y | Good k (fun s => P s y)} := by
  induction k generalizing P with
  | zero => exact hP []
  | succ k ih =>
    exact measurable_eventually_nat _ fun n => ih (fun s => P (n :: s)) fun s => hP (n :: s)

theorem sample_analytic : IsAnalyticFilter sampleFilter := by
  change AnalyticSet {f : Sample → Bool | ∀ᶠ n in atTop,
    Good (2 ^ n) (fun s => f (point n s) = true)}
  let _ : PolishSpace (Sample → Bool) := PolishSpace.mk
  apply MeasurableSet.analyticSet
  apply measurable_eventually_nat
  intro n
  apply measurable_good
  intro s
  exact (isClosed_singleton.preimage (continuous_apply (point n s))).measurableSet

theorem positive_rich {A : Set Sample} (hA : IsPositive sampleFilter A) :
    ∃ᶠ n in atTop, Rich (2 ^ n) (fun s => point n s ∈ A) := by
  by_contra hn
  have hC : Aᶜ ∈ sampleFilter := by
    change ∀ᶠ n in atTop, Good (2 ^ n) (fun s => point n s ∈ Aᶜ)
    have h : ∀ᶠ n in atTop, ¬ Rich (2 ^ n) (fun s => point n s ∈ A) := by
      simpa only [Filter.Frequently, not_not] using hn
    exact h.mono fun n hn => by
      by_contra hbad
      exact hn ((rich_dual (2 ^ n) _).2 hbad)
  obtain ⟨x, hx, hxc⟩ := hA _ hC
  exact hxc hx

theorem sample_not_cauchy : ¬ Cauchy sampleFilter := by
  intro hc
  obtain ⟨U, hU, hsmall⟩ := (Metric.cauchy_iff.mp hc).2 1 zero_lt_one
  change ∀ᶠ n in atTop, Good (2 ^ n) (fun s => point n s ∈ U) at hU
  obtain ⟨n, hn⟩ := hU.exists
  have hr := rich_of_good (2 ^ n) hn
  obtain ⟨a, N, ha, _, hNa, haU⟩ :=
    rich_split (2 ^ n) 0 0 _ (by simpa only [Nat.add_zero] using hr)
  obtain ⟨b, _, hb, _, hNb, hbU⟩ :=
    rich_split (2 ^ n) 0 (N + 1) _ (by simpa only [Nat.add_zero] using hr)
  have haU' : point n a ∈ U := by simpa [Rich] using haU
  have hbU' : point n b ∈ U := by simpa [Rich] using hbU
  have hd := hsmall _ haU' _ hbU'
  have he : dist ((point n a).val N) ((point n b).val N) ≤ dist (point n a) (point n b) :=
    BoundedContinuousFunction.dist_coe_le_dist N
  rw [point_apply n a ha, point_apply n b hb,
    prefixCount_all (fun x hx => (hNa x hx).2.le),
    prefixCount_zero (fun x hx => (hNb x hx).1), ha] at he
  simp at he
  exact (not_lt_of_ge he) hd

theorem close_points {i j : ℕ} (hij : i ≤ j) {A B : Set Sample}
    (hA : Rich (2 ^ i) (fun s => point i s ∈ A))
    (hB : Rich (2 ^ j) (fun s => point j s ∈ B)) :
    ∃ a ∈ A, ∃ b ∈ B, dist a b ≤ 1 / ((2 ^ i : ℕ) : ℝ) := by
  let k := (2 : ℕ) ^ i
  let r := (2 : ℕ) ^ (j - i)
  have hkr : k * r = (2 : ℕ) ^ j := by
    dsimp [k, r]
    rw [mul_comm]
    exact Nat.pow_sub_mul_pow 2 hij
  have hB' : Rich (k * r) (fun s => point j s ∈ B) := hkr.symm ▸ hB
  obtain ⟨a, b, ha, hb, hal, hbl, _, _, hdist⟩ :=
    close_samples k r 0 _ _ hA hB'
  have hk : (0 : ℝ) < k := by dsimp [k]; positivity
  have hr : (0 : ℝ) < r := by dsimp [r]; positivity
  refine ⟨point i a, ha, point j b, hb, ?_⟩
  change dist (point i a).val (point j b).val ≤ 1 / (k : ℝ)
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro t
  rw [point_apply i a hal, point_apply j b (hbl.trans hkr), ← hkr]
  change dist ((prefixCount a t : ℝ) / (k : ℝ))
    ((prefixCount b t : ℝ) / ((k * r : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_mul, Real.dist_eq]
  have hmul : 0 < (k : ℝ) * (r : ℝ) := mul_pos hk hr
  have hn : ∀ u : ℝ, u / (k : ℝ) = (u * (r : ℝ)) / ((k : ℝ) * (r : ℝ)) := by
    intro u
    field_simp
  rw [hn (prefixCount a t), hn 1, ← sub_div, one_mul]
  have hl : (prefixCount b t : ℝ) ≤ (prefixCount a t : ℝ) * (r : ℝ) := by
    exact_mod_cast (hdist t).1
  have hu : (prefixCount a t : ℝ) * (r : ℝ) ≤ (prefixCount b t : ℝ) + (r : ℝ) := by
    exact_mod_cast (hdist t).2
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) hmul.le)]
  exact (div_le_div_iff_of_pos_right hmul).2 (sub_le_iff_le_add'.2 hu)

theorem sample_no_separation {A B : Set Sample}
    (hA : IsPositive sampleFilter A) (hB : IsPositive sampleFilter B)
    {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, ∃ b ∈ B, dist a b < ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨i, hi, hAi⟩ := frequently_atTop.mp (positive_rich hA) n
  obtain ⟨j, hj, hBj⟩ := frequently_atTop.mp (positive_rich hB) i
  obtain ⟨a, ha, b, hb, hdist⟩ := close_points hj hAi hBj
  refine ⟨a, ha, b, hb, hdist.trans_lt ?_⟩
  push_cast
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_lt_iff₀ hp]
  exact (div_lt_iff₀ hε).1 (hn.trans_le (pow_le_pow_right₀ (by norm_num) hi)) |>.trans_eq (mul_comm _ _)

end OMA.Mo284101

open OMA.Mo284101

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284101.main) := by
  intro h
  obtain ⟨A, B, hA, hB, ε, hε, hsep⟩ :=
    (h Sample sampleFilter sample_neBot sample_analytic).1 sample_not_cauchy
  obtain ⟨a, ha, b, hb, hd⟩ := sample_no_separation hA hB hε
  exact (not_lt_of_ge (hsep a ha b hb)) hd
