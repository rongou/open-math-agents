import OMAStatements.S_oeis_a002410
import Mathlib.Order.OrderIsoNat
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter Topology
open scoped BigOperators
namespace OMA.S_oeis_a002410

private theorem composite_family (i : ℕ) : OddComposite (9 * (2*i+1)) := by
  refine ⟨⟨9*i+4, by omega⟩, by omega, ?_⟩
  intro h
  have hd : 3 ∣ 9 * (2*i+1) := ⟨3*(2*i+1), by ring⟩
  rcases (Nat.dvd_prime h).mp hd with h | h <;> omega

private theorem weight_nonneg (m : ℕ) : 0 ≤ weight m := by
  unfold weight
  positivity

private theorem weight_inj {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : weight a = weight b) : a = b := by
  have e : a * 2^b.primeFactorsList.length = b * 2^a.primeFactorsList.length := by
    unfold weight at h
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  wlog hle : a.primeFactorsList.length ≤ b.primeFactorsList.length generalizing a b
  · exact (this hb ha h.symm e.symm (by omega)).symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, pow_add, ← mul_assoc, mul_right_comm a] at e
  have e' : a * 2^k = b := Nat.eq_of_mul_eq_mul_right (by positivity) e
  cases k with
  | zero => simpa using e'
  | succ k =>
    obtain ⟨j, hj⟩ := hb
    rw [pow_succ, ← mul_assoc] at e'
    omega

private theorem list_bound (l : List ℕ) (h : ∀ p ∈ l, 3 ≤ p) :
    8^l.length ≤ l.prod^2 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hp' : 8 ≤ p^2 := by nlinarith
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, List.prod_cons, pow_succ, mul_pow, mul_comm (p^2)]
    exact Nat.mul_le_mul hl hp'

-- Each odd prime contributes at least its own value to the cube of the weight.
private theorem weight_bound {m : ℕ} (hm : OddComposite m) : (m : ℝ) ≤ weight m ^ 3 := by
  have hm0 : m ≠ 0 := by have := hm.2.1; omega
  have h := list_bound m.primeFactorsList (fun p hp => by
    have hp2 := (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hn := hm.1.not_two_dvd_nat
    by_contra! hn'
    exact hn ((show p = 2 by omega) ▸ Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hm0] at h
  have hr : (8:ℝ)^m.primeFactorsList.length ≤ (m:ℝ)^2 := by exact_mod_cast h
  unfold weight
  rw [div_pow, ← pow_mul, mul_comm _ 3, pow_mul]
  norm_num
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ m by positivity)]

private def W : Set ℝ := weight '' {m | OddComposite m}

private theorem finite_lower (x : ℝ) : (W ∩ Set.Iio x).Finite := by
  apply ((Set.finite_le_nat ⌊(max x 0)^3⌋₊).image weight).subset
  rintro y ⟨⟨m, hm, rfl⟩, hy⟩
  refine ⟨m, ?_, rfl⟩
  apply Nat.le_floor
  exact (weight_bound hm).trans (pow_le_pow_left₀ (weight_nonneg _) (hy.le.trans (le_max_left _ _)) _)

private noncomputable def rank (x : ℝ) : ℕ := (W ∩ Set.Iio x).ncard

private theorem rank_strict : StrictMonoOn rank W := by
  intro a ha b _ hab
  apply Set.ncard_lt_ncard _ (finite_lower _)
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx => ⟨hx.1, hx.2.trans hab⟩, ?_⟩
  intro he
  have hm : a ∈ W ∩ Set.Iio b := ⟨ha, hab⟩
  rw [← he] at hm
  exact (lt_irrefl a) hm.2

private theorem sorted_exists : ∃ g, Sorted g := by
  let S := rank '' W
  have hi : Set.Infinite S := by
    apply Set.infinite_of_injective_forall_mem
      (f := fun i : ℕ => rank (weight (9*(2*i+1))))
    · intro i j h
      have h' := weight_inj (composite_family i).1 (composite_family j).1
        (rank_strict.injOn ⟨_, composite_family i, rfl⟩ ⟨_, composite_family j, rfl⟩ h)
      omega
    · intro i
      exact ⟨_, ⟨_, composite_family i, rfl⟩, rfl⟩
  let : Infinite S := hi.to_subtype
  let e := Nat.Subtype.orderIsoOfNat S
  have hex (n : ℕ) : ∃ m, OddComposite m ∧ rank (weight m) = (e n : ℕ) := by
    obtain ⟨_, ⟨m, hm, rfl⟩, he⟩ := (e n).2
    exact ⟨m, hm, he⟩
  choose g hg hge using hex
  refine ⟨g, hg, ?_, ?_⟩
  · intro i j hij
    have hh : rank (weight (g i)) < rank (weight (g j)) := by
      rw [hge, hge]
      exact e.strictMono hij
    by_contra! hn
    exact hh.not_ge (rank_strict.monotoneOn ⟨_, hg j, rfl⟩ ⟨_, hg i, rfl⟩ hn)
  · intro m hm
    obtain ⟨n, hn⟩ := e.surjective ⟨rank (weight m), ⟨_, ⟨m, hm, rfl⟩, rfl⟩⟩
    refine ⟨n, weight_inj (hg n).1 hm.1 (rank_strict.injOn ⟨_, hg n, rfl⟩ ⟨_, hm, rfl⟩ ?_)⟩
    exact (hge n).trans (congrArg Subtype.val hn)

private theorem sorted_unique {g f : ℕ → ℕ} (hg : Sorted g) (hf : Sorted f) : f = g := by
  let j (n : ℕ) : ℕ := (hg.2.2 (f n) (hf.1 n)).choose
  have hj (n) : g (j n) = f n := (hg.2.2 (f n) (hf.1 n)).choose_spec
  have hmono : StrictMono j := by
    intro a b hab
    apply hg.2.1.lt_iff_lt.mp
    simpa only [hj] using hf.2.1 hab
  have hsurj : Function.Surjective j := by
    intro a
    obtain ⟨n, hn⟩ := hf.2.2 (g a) (hg.1 a)
    exact ⟨n, hg.2.1.injective (by simp only [hj, hn])⟩
  let e := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono j hmono) hsurj
  have hident (n : ℕ) : j n = n := by
    apply le_antisymm _ (hmono.id_le n)
    have hh := e.symm.strictMono.id_le (e n)
    rw [e.symm_apply_apply] at hh
    exact hh
  funext n
  simpa only [hident] using (hj n).symm

private theorem prime_sums_unbounded (A : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≠ 2) ∧ A < ∑ p ∈ s, (1:ℝ)/p := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := A+1) (fun p => Set.indicator_nonneg (fun _ _ => by positivity) _)
  intro u
  let v := u.filter Nat.Prime
  have hv : (∑ p ∈ u, Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1:ℝ)/n) p) =
      ∑ p ∈ v, (1:ℝ)/p := by
    rw [Finset.sum_filter]
    simp [Set.indicator]
  rw [hv]
  have hb := h (v.erase 2) (fun p hp => by
    have hh := Finset.mem_erase.mp hp
    exact ⟨(Finset.mem_filter.mp hh.2).2, hh.1⟩)
  by_cases h2 : 2 ∈ v
  · rw [← Finset.sum_erase_add v _ h2]
    norm_num at hb ⊢
    linarith
  · rw [Finset.erase_eq_of_notMem h2] at hb
    linarith

private def divisorCount (s : Finset ℕ) (r : ℕ) : ℕ :=
  (s.filter fun p => p ∣ 2*r+1).card

private theorem residue_count {p B : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hd : p ∣ B) :
    B / p ≤ ((Finset.range B).filter (fun r => p ∣ 2*r+1)).card := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two ho
  have hk' : k < p := by omega
  rw [← Finset.card_range (B/p)]
  apply Finset.card_le_card_of_injOn (fun j => k+p*j)
  · intro j hj
    have hlt := Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have hh : p * (j+1) ≤ p * (B/p) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_div_cancel' hd, Nat.mul_succ] at hh
      change k + p*j < B
      omega
    · refine ⟨1+2*j, ?_⟩
      calc
        2 * (k + p*j) + 1 = (2*k+1) + 2*(p*j) := by ring
        _ = p*(1+2*j) := by rw [← hk]; ring
  · intro a _ b _ hab
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    change k + p*a = k + p*b at hab
    omega

-- Count incidences between residues and prime divisors in both orders.
private theorem count_sum {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    {B : ℕ} (hd : ∀ p ∈ s, p ∣ B) :
    (∑ p ∈ s, (1:ℝ)/p) * B ≤ (∑ r ∈ Finset.range B, divisorCount s r : ℕ) := by
  classical
  have he : (∑ r ∈ Finset.range B, divisorCount s r) =
      ∑ p ∈ s, ((Finset.range B).filter (fun r => p ∣ 2*r+1)).card := by
    simp only [divisorCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [he, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have he' : (1:ℝ)/p * B = (B/p : ℕ) := by
    have h := Nat.mul_div_cancel' (hd p hp)
    have hc : (p:ℝ) * (B/p : ℕ) = B := by exact_mod_cast h
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p hp).1.ne_zero
    field_simp
    linarith
  rw [he']
  exact_mod_cast residue_count (hs p hp).1 (hs p hp).2 (hd p hp)

private theorem le_two_pow (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^k := by positivity
    omega

private theorem family_weight {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    {B : ℕ} (hd : ∀ p ∈ s, p ∣ B) {r t N : ℕ} (hr : r < B)
    (ht : t < N * divisorCount s r) :
    weight (9 * (2*(r+B*t)+1)) ≤ 18 * (B:ℝ) * N := by
  let m := 9 * (2*(r+B*t)+1)
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hc : divisorCount s r ≤ m.primeFactorsList.length := by
    refine (Finset.card_le_card (t := m.primeFactorsList.toFinset) ?_).trans (List.toFinset_card_le _)
    intro p hp
    obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
    have hpBt : p ∣ 2*(B*t) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hd p hp) _) _
    rw [List.mem_toFinset, Nat.mem_primeFactorsList hm]
    refine ⟨(hs p hp).1, dvd_mul_of_dvd_right ?_ _⟩
    convert dvd_add hpr hpBt using 1
    ring
  have hb : divisorCount s r ≤ 2^m.primeFactorsList.length :=
    (le_two_pow _).trans (Nat.pow_le_pow_right (by decide) hc)
  have hmt : m ≤ 18*B*(t+1) := by
    dsimp [m]
    rw [mul_assoc, Nat.mul_succ B t]
    omega
  have hh : m ≤ 18*B*N*2^m.primeFactorsList.length := calc
    m ≤ 18*B*(t+1) := hmt
    _ ≤ 18*B*(N*divisorCount s r) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 18*B*(N*2^m.primeFactorsList.length) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by ring
  change (m:ℝ) / (2:ℝ)^m.primeFactorsList.length ≤ _
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast hh

-- A residue with k of the chosen prime divisors supplies N * k distinct candidates.
private theorem sorted_bound {g : ℕ → ℕ} (hg : Sorted g) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) {B N n : ℕ} (hB : 0 < B)
    (hd : ∀ p ∈ s, p ∣ B) (hn : n < N * ∑ r ∈ Finset.range B, divisorCount s r) :
    weight (g n) ≤ 18 * (B:ℝ) * N := by
  classical
  by_contra! h
  let F := (Finset.range B).sigma (fun r => Finset.range (N * divisorCount s r))
  let f (x : ℕ × ℕ) := 9 * (2*(x.1+B*x.2)+1)
  let j (x : Sigma fun _ : ℕ => ℕ) := (hg.2.2 (f (x.1,x.2)) (composite_family _)).choose
  have hj (x) : g (j x) = f (x.1,x.2) :=
    (hg.2.2 (f (x.1,x.2)) (composite_family _)).choose_spec
  have hcard : F.card ≤ (Finset.range n).card := by
    apply Finset.card_le_card_of_injOn j
    · intro x hx
      obtain ⟨hr, ht⟩ := Finset.mem_sigma.mp hx
      apply Finset.mem_range.mpr
      apply hg.2.1.lt_iff_lt.mp
      rw [hj]
      exact (family_weight hs hd (Finset.mem_range.mp hr) (Finset.mem_range.mp ht)).trans_lt h
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
      have hval := congrArg g he
      simp only [hj, f] at hval
      have hab : a+B*b = c+B*d := by omega
      have ha' : a < B := Finset.mem_range.mp (Finset.mem_sigma.mp ha).1
      have hc' : c < B := Finset.mem_range.mp (Finset.mem_sigma.mp hc).1
      have hr := congrArg (· % B) hab
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hc'] at hr
      have ht := congrArg (· / B) hab
      rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hc', zero_add, zero_add] at ht
      subst c
      subst d
      rfl
  simp only [F, Finset.card_sigma, Finset.card_range, ← Finset.mul_sum] at hcard
  omega

private theorem weight_limit {g : ℕ → ℕ} (hg : Sorted g) :
    Tendsto (fun n : ℕ => weight (g n)/(n+1:ℕ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (weight_nonneg _) (by positivity))
  · intro ε hε
    obtain ⟨s, hs, hsum⟩ := prime_sums_unbounded (36/ε)
    let B := ∏ p ∈ s, p
    have hB : 0 < B := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
    have hd (p) (hp : p ∈ s) : p ∣ B := Finset.dvd_prod_of_mem id hp
    let D := ∑ r ∈ Finset.range B, divisorCount s r
    have hc : (∑ p ∈ s, (1:ℝ)/p) * B ≤ (D:ℝ) := count_sum hs hd
    have hDB : 36*(B:ℝ) < ε*D := by
      have hh : (36:ℝ) < (∑ p ∈ s, (1:ℝ)/p) * ε := (div_lt_iff₀ hε).mp hsum
      have hBr : (0:ℝ) < B := by exact_mod_cast hB
      calc
        36*(B:ℝ) < ((∑ p ∈ s, (1:ℝ)/p) * ε) * B := mul_lt_mul_of_pos_right hh hBr
        _ = ε * ((∑ p ∈ s, (1:ℝ)/p) * B) := by ring
        _ ≤ ε * D := mul_le_mul_of_nonneg_left hc hε.le
    have hD : 0 < D := by
      by_contra! h
      have he : D = 0 := by omega
      rw [he] at hDB
      simp only [Nat.cast_zero, mul_zero] at hDB
      exact hDB.not_ge (by positivity)
    filter_upwards [eventually_ge_atTop D] with n hn
    have hw := sorted_bound hg hs hB hd (Nat.lt_mul_of_div_lt
      (show n / D < n / D + 1 by omega) hD)
    have hnD : (D:ℝ) ≤ n := by exact_mod_cast hn
    have hm : ((n/D : ℕ):ℝ) * D ≤ n := by exact_mod_cast Nat.div_mul_le_self n D
    have hN : (((n/D + 1 : ℕ):ℝ)) * D ≤ 2*n := by
      push_cast
      nlinarith
    have hn0 : (0:ℝ) < n := by exact_mod_cast hD.trans_le hn
    have hDr : (0:ℝ) < D := by exact_mod_cast hD
    apply (div_lt_iff₀ (by positivity)).2
    refine lt_of_mul_lt_mul_right ?_ hDr.le
    calc
      weight (g n) * D ≤ (18*(B:ℝ)*((n/D+1:ℕ):ℝ))*D :=
        mul_le_mul_of_nonneg_right hw hDr.le
      _ ≤ (18*(B:ℝ))*(2*n) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ = (36*(B:ℝ))*n := by ring
      _ < (ε*D)*n := mul_lt_mul_of_pos_right hDB hn0
      _ ≤ (ε*((n+1:ℕ):ℝ))*D := by push_cast; nlinarith [mul_pos hε hDr]

private theorem index_atTop : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)

private theorem sqrt_sublinear : Sublinear sqrtTerm := by
  have h := (Real.tendsto_sqrt_atTop.comp index_atTop).inv_tendsto_atTop
  have h' := h.div_const 2
  simp only [zero_div] at h'
  refine h'.congr fun n => ?_
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hs := Real.sq_sqrt hn.le
  have hp := Real.sqrt_pos.2 hn
  dsimp [sqrtTerm]
  field_simp
  nlinarith

private theorem log_sublinear : Sublinear logTerm := by
  have hlog : Tendsto (fun n : ℕ => Real.log (((n+1:ℕ):ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (index_atTop.atTop_add tendsto_const_nhds)
  have h := hlog.inv_tendsto_atTop.const_mul (1/Real.pi)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  dsimp [logTerm]
  have hn : (((n+1:ℕ):ℝ)) ≠ 0 := by positivity
  have hl : Real.log (((n+1:ℕ):ℝ)+1) ≠ 0 := by
    apply (Real.log_pos ?_).ne'
    have hpos : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    linarith
  field_simp

private theorem prediction_limit {g : ℕ → ℕ} (hg : Sorted g)
    {c : ℕ → ℝ} (hc : Sublinear c) :
    Tendsto (fun n : ℕ => prediction g c n/(n+1:ℕ)) atTop (𝓝 (-(1:ℝ)/2)) := by
  have h := (((weight_limit hg).const_mul (2*Real.pi)).sub
    (tendsto_const_nhds (x := (1:ℝ)/2))).add hc
  simp only [mul_zero, zero_sub, add_zero] at h
  rw [← neg_div] at h
  refine h.congr fun n => ?_
  have hn : (((n+1:ℕ):ℝ)) ≠ 0 := by positivity
  simp only [prediction, add_div, sub_div, mul_div_assoc]
  field_simp

end OMA.S_oeis_a002410

open OMA.S_oeis_a002410 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002410.main := by
  obtain ⟨g, hg⟩ := sorted_exists
  refine ⟨⟨g, hg, fun _ hf => sorted_unique hg hf⟩, sqrt_sublinear, log_sublinear, ?_⟩
  intro f hf
  refine ⟨weight_limit hf, fun c hc => ⟨prediction_limit hf hc, ?_⟩⟩
  have hh := (tendsto_order.mp (prediction_limit hf hc)).2 (-(1:ℝ)/4) (by norm_num)
  filter_upwards [hh] with n hn z _
  have h := (div_lt_iff₀ (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)).mp hn
  have hfl : (0:ℝ) ≤ (⌊z.im+1/2⌋₊:ℝ) := by positivity
  linarith
