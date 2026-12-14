import OMAStatements.S_oeis_a007414

-- A007414 (Kløve), @vick33. The third input is the prime number theorem in fixed-ratio intervals.
namespace OMA.R_oeis_a007414_R1
open OMA.S_oeis_a007414 Filter

/-- Distinct almost-equal ternary primes cover odd numbers above (3+ε)p, and
adjoining p covers every even number above (4+ε)p. -/
def H1 : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    ((Odd m ∧ (3+ε)*(nthPrime (n+1):ℝ) ≤ m) ∨ (4+ε)*(nthPrime (n+1):ℝ) ≤ m) →
      IsSumOfDistinctPrimesGe (nthPrime (n+1)) m

/-- Balanced binary Goldbach at the one-third threshold, with distinct primes. -/
def H2 : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ m : ℕ in atTop, Even m →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q+r=m ∧ (m:ℝ) ≤ (3+ε)*q

/-- A fixed proportional interval about m/c contains a prime of arbitrarily large index. -/
def H3 : Prop := ∀ c ε : ℝ, 3≤c → c<4 → 0<ε → ε<4-c → ∀ K : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ n ≥ K, (c+ε/2)*(nthPrime (n+1):ℝ) ≤ m ∧ (m:ℝ) ≤ (c+ε)*(nthPrime (n+1):ℝ)

private theorem index_le_prime (n : ℕ) : n ≤ nthPrime (n+1) := by
  simpa [nthPrime] using (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n

private theorem card_bound (p m : ℕ) (s : Finset ℕ) (h : ∀ q∈s, q.Prime ∧ p≤q)
    (hs : s.sum id=m) : s.card*p ≤ m := by
  rw [← hs]
  simpa using Finset.sum_le_sum (s:=s) (f:=fun _ => p) (g:=id) (fun x hx => (h x hx).2)

private theorem three_obstruction (p : ℕ) (hp : p.Prime) (hl : 2<p) :
    ¬IsSumOfDistinctPrimesGe p (3*p) := by
  rintro ⟨s,h,hs⟩
  have hc := card_bound p (3*p) s h hs
  have hc' : s.card ≤ 3 := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    nlinarith
  have ho : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  interval_cases hcard : s.card
  · have := Finset.card_eq_zero.mp hcard
    simp [this] at hs; omega
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hcard
    simp at hs
    have ha := (h a (by simp)).1
    rw [hs] at ha
    exact Nat.not_prime_mul (by decide) (by omega) ha
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨ha,hpa⟩ := h a (by simp)
    obtain ⟨hb,hpb⟩ := h b (by simp)
    have h1 := ha.eq_two_or_odd.resolve_left (by omega)
    have h2 := hb.eq_two_or_odd.resolve_left (by omega)
    simp [hab] at hs
    omega
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 := (h a (by simp)).2
    have h2 := (h b (by simp)).2
    have h3 := (h c (by simp)).2
    simp [hab,hac,hbc] at hs
    omega

/-- Below 4p an even positive sum of distinct odd primes ≥p is necessarily a strict binary pair. -/
theorem binary_below_four {p m : ℕ} (hp : 2<p) (hm : Even m) (hm0 : 0 < m) (hb : m<4*p)
    (hrep : IsSumOfDistinctPrimesGe p m) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q+r=m ∧ p≤q := by
  obtain ⟨s,h,hs⟩ := hrep
  obtain ⟨k,hk⟩ := hm
  have hc := card_bound p m s h hs
  have hc' : s.card ≤ 3 := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    omega
  interval_cases hcard : s.card
  · have := Finset.card_eq_zero.mp hcard
    simp [this] at hs; omega
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨ha,hpa⟩ := h a (by simp)
    have := ha.eq_two_or_odd.resolve_left (by omega)
    simp at hs
    omega
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨ha,hpa⟩ := h a (by simp)
    obtain ⟨hb,hpb⟩ := h b (by simp)
    simp [hab] at hs
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨a,b,ha,hb,hh,hs,hpa⟩
    · exact ⟨b,a,hb,ha,hh,by omega,hpb⟩
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨ha,hpa⟩ := h a (by simp)
    obtain ⟨hb,hpb⟩ := h b (by simp)
    obtain ⟨hc,hpc⟩ := h c (by simp)
    have h1 := ha.eq_two_or_odd.resolve_left (by omega)
    have h2 := hb.eq_two_or_odd.resolve_left (by omega)
    have h3 := hc.eq_two_or_odd.resolve_left (by omega)
    simp [hab,hac,hbc] at hs
    omega

private theorem missing_bounded (h : H1) :
    ∀ᶠ n : ℕ in atTop, BddAbove {m : ℕ | ¬IsSumOfDistinctPrimesGe (nthPrime (n+1)) m} := by
  filter_upwards [h 1 (by norm_num)] with n hn
  refine ⟨5*nthPrime (n+1),?_⟩
  rintro m hm
  by_contra! hh
  apply hm
  apply hn m (Or.inr ?_)
  exact_mod_cast (show 5*nthPrime (n+1) ≤ m by omega)

theorem eventual_lower (h : H1) : ∀ᶠ n : ℕ in atTop, 3*nthPrime (n+1) ≤ a (n+1) := by
  filter_upwards [missing_bounded h,eventually_ge_atTop 3] with n hn h3
  have hp : (nthPrime (n+1)).Prime := Nat.prime_nth_prime _
  exact le_csSup hn (three_obstruction _ hp (by have := index_le_prime n; omega))

theorem upper_of_balanced (hc : H1) (c : ℝ) (hc3 : 3≤c)
    (hg : ∀ ε : ℝ, 0<ε → ∀ᶠ m : ℕ in atTop, Even m →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q+r=m ∧ (m:ℝ) ≤ (c+ε)*q) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (a (n+1):ℝ) ≤ (c+ε)*(nthPrime (n+1):ℝ) := by
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hg ε hε)
  filter_upwards [hc ε hε,missing_bounded hc,eventual_lower hc,eventually_ge_atTop (max 3 M)] with n hcov hbd hlo hn
  let p := nthPrime (n+1)
  have hpn : n ≤ p := index_le_prime n
  have hp : (p:ℝ)>0 := by exact_mod_cast (show 0<p by omega)
  have hpp : p.Prime := Nat.prime_nth_prime _
  have hx : ¬IsSumOfDistinctPrimesGe p (a (n+1)) :=
  Nat.sSup_mem ⟨3*p,three_obstruction p hpp (by omega)⟩ hbd
  change (a (n+1):ℝ) ≤ (c+ε)*p
  apply le_of_not_gt
  intro hgt
  have hh : (c+ε)*(p:ℝ) ≤ a (n+1) := hgt.le
  apply hx
  by_cases ho : Odd (a (n+1))
  · apply hcov _ (Or.inl ⟨ho,?_⟩)
    exact (mul_le_mul_of_nonneg_right (by linarith : 3+ε≤c+ε) hp.le).trans hh
  
  have he := Nat.not_odd_iff_even.mp ho
  have hm : M ≤ a (n+1) := by change 3*p ≤ a (n+1) at hlo; omega
  obtain ⟨q,r,hq,hr,hlt,hs,hbal⟩ := hM _ hm he
  have hpp' : (p:ℝ) ≤ q := (le_of_mul_le_mul_left (hh.trans hbal) (by linarith : 0<c+ε))
  have hpq : p≤q := by exact_mod_cast hpp'
  refine ⟨{q,r},?_,by simpa [hlt.ne] using hs⟩
  intro w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact ⟨hq,hpq⟩
  · exact ⟨hr,by omega⟩

theorem balanced_of_upper (hc : H1) (hshort : H3) (c : ℝ) (h3 : 3≤c) (h4 : c<4)
    (hupp : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (a (n+1):ℝ) ≤ (c+ε)*(nthPrime (n+1):ℝ)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ m : ℕ in atTop, Even m →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q+r=m ∧ (m:ℝ) ≤ (c+ε)*q := by
  intro ε he
  let δ : ℝ := min ε ((4-c)/2)
  have hd : 0<δ := lt_min he (by linarith)
  have hde : δ≤ε := min_le_left _ _
  have hd1 : δ<4-c := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hupp (δ/4) (by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (missing_bounded hc)
  filter_upwards [hshort c δ h3 h4 hd hd1 (max 3 (max A B))] with m hm
  intro hme
  obtain ⟨n,hn,hu,hl'⟩ := hm
  let p := nthPrime (n+1)
  have hpn : n≤p := index_le_prime n
  have hn3 : 2<p := by omega
  have hp : 0<(p:ℝ) := by positivity
  have hau := hA n (by omega)
  change (a (n+1):ℝ)≤(c+δ/4)*p at hau
  change (c+δ/2)*(p:ℝ) ≤ m at hu
  change (m:ℝ) ≤ (c+δ)*p at hl'
  have ham' : (a (n+1):ℝ) < m := by nlinarith [mul_pos hd hp]
  have ham : a (n+1) < m := by exact_mod_cast ham'
  have h4' : (m:ℝ)<4*p := by nlinarith [mul_pos (sub_pos.mpr hd1) hp]
  have h4m : m<4*p := by exact_mod_cast h4'
  have hr : IsSumOfDistinctPrimesGe p m := by
    by_contra hh
    exact (not_le_of_gt ham) (le_csSup (hB n (by omega)) hh)
  obtain ⟨q,r,hq,hr,hqr,hs,hpq⟩ := binary_below_four hn3 hme (by omega) h4m hr
  refine ⟨q,r,hq,hr,hqr,hs,?_⟩
  have hcast : (p:ℝ)≤q := by exact_mod_cast hpq
  calc (m:ℝ) ≤ (c+δ)*p := hl'
       _ ≤ (c+δ)*q := mul_le_mul_of_nonneg_left hcast (by linarith)
       _ ≤ (c+ε)*q := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- At every 3≤c<4 this characterizes the Frobenius upper limit by the balance of binary Goldbach. -/
theorem threshold_iff (hc : H1) (hs : H3) (c : ℝ) (h3 : 3≤c) (h4 : c<4) :
    (∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (a (n+1):ℝ) ≤ (c+ε)*(nthPrime (n+1):ℝ)) ↔
    (∀ ε : ℝ, 0<ε → ∀ᶠ m : ℕ in atTop, Even m →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q+r=m ∧ (m:ℝ) ≤ (c+ε)*q) :=
  ⟨balanced_of_upper hc hs c h3 h4,upper_of_balanced hc c h3⟩

theorem of_balanced : H1 → H2 → type_of% @OMA.S_oeis_a007414.main := by
  intro hc hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [upper_of_balanced hc 3 (by norm_num) hg ε hε,eventual_lower hc,
      eventually_ge_atTop 1] with n hup hlo hn
  let p := nthPrime (n+1)
  have hpn : n≤p := index_le_prime n
  have hp : (p:ℝ)>0 := by exact_mod_cast (show 0<p by omega)
  change (a (n+1):ℝ) ≤ (3+ε)*p at hup
  have low : (3:ℝ)*p ≤ a (n+1) := by exact_mod_cast hlo
  change dist ((a (n+1):ℝ)/(3*p)) 1 < ε
  rw [Real.dist_eq,abs_lt]
  have hden : 0<(3:ℝ)*p := by positivity
  constructor
  · have h' : 1-ε<(a (n+1):ℝ)/(3*p) := (lt_div_iff₀ hden).mpr (by nlinarith [mul_pos hε hp])
    linarith
  · have h' : (a (n+1):ℝ)/(3*p)<1+ε := (div_lt_iff₀ hden).mpr (by nlinarith [mul_pos hε hp])
    linarith

theorem balanced_of_limit (hc : H1) (hs : H3) (hl : type_of% @OMA.S_oeis_a007414.main) : H2 := by
  apply balanced_of_upper hc hs 3 (by norm_num) (by norm_num)
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hl (ε/3) (by positivity),eventually_ge_atTop 1] with n hn h1
  let p := nthPrime (n+1)
  have hpn : n≤p := index_le_prime n
  have hp : (p:ℝ)>0 := by exact_mod_cast (show 0<p by omega)
  change dist ((a (n+1):ℝ)/(3*p)) 1 < ε/3 at hn
  rw [Real.dist_eq,abs_lt] at hn
  have h := (div_lt_iff₀ (show 0<(3:ℝ)*p by positivity)).mp
    (show (a (n+1):ℝ)/(3*p)<1+ε/3 by linarith [hn.2])
  change (a (n+1):ℝ)≤(3+ε)*p
  nlinarith

theorem klove_iff_balanced (hc : H1) (hp : H3) :
    (type_of% @OMA.S_oeis_a007414.main) ↔ H2 := ⟨balanced_of_limit hc hp,of_balanced hc⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007414.main :=
  fun hc hb _ => of_balanced hc hb

end OMA.R_oeis_a007414_R1
