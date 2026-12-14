import OMAStatements.S_oeis_a048963

-- Reduction oeis-a048963.R1 of A048963. Credit: @vick33.
-- The cyclic subgroup interval strategy was previously sketched by @perturbedmuffin.
-- The finite Parseval identity, character root gap, and interval rounding lemma were
-- developed by the coordinating Codex worker. The Fourier interval estimate H2 is
-- proven below. The final theorem takes only a weakened form of the published
-- Kurlberg-Pomerance positive-proportion theorem. Mathlib's explicit Chebyshev
-- prime counting bound suffices for the transfer, independently of PNT.
-- Kurlberg-Pomerance, On the periods of the linear congruential and power generators,
-- Lemma 20, gives ord_p(10) > p^0.677 for a positive proportion of primes.
-- Thus L(x) ≫ x^1.677/log x by PNT. Fourier inversion on every interval gives
-- absolute complete-orbit count error O(sqrt(p) log p). The two statements below
-- isolate these published and elementary inputs from the digit sequence.

open Filter Finset
open scoped BigOperators Topology ComplexConjugate

namespace OMA.R_oeis_a048963_R1
open OMA.S_oeis_a048963

def H1 : Prop := ∀ᶠ m : ℕ in atTop,
  (Nat.nth Nat.Prime m : ℝ)^(8/5:ℝ) ≤ (OMA.S_oeis_a048963.concatPrefix m).length

def H2 : Prop := ∃ K : ℝ, 1≤K ∧ ∀ (p : ℕ) (_ : p.Prime) [NeZero p]
    (H : Finset (ZMod p)) (M v : ℕ), 0<M → v<M →
    (∀ t : ZMod p, t≠0 → ‖∑ x ∈ H, ZMod.stdAddChar (t*x)‖≤Real.sqrt p) →
    |(((H.filter (fun h => M*h.val/p=v)).card:ℕ):ℝ) - (H.card:ℝ)/(M:ℝ)| ≤ K*(p:ℝ)^(11/20:ℝ)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048963.main := by
  intro lengthInput intervalInput
  let pp (n : ℕ) := Nat.nth Nat.Prime n
  let row (n : ℕ) := primeReciprocalPeriodDigits n
  let L (n : ℕ) := (concatPrefix n).length

  have row_length_bounds (n : ℕ) : 0 < (row n).length ∧ (row n).length ≤ pp n := by
    let p := pp n
    have hp : p.Prime := Nat.prime_nth_prime n
    have : Fact p.Prime := ⟨hp⟩
    change 0 < (if p=2 ∨ p=5 then [0] else _).length ∧ (if p=2 ∨ p=5 then [0] else _).length ≤ p
    split_ifs with h
    · simp only [List.length_cons,List.length_nil,zero_add]
      exact ⟨by decide,hp.one_lt.le⟩
    · have hh : (10 : ZMod p) ≠ 0 := by
        intro hz
        have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
        rw [show (10:ℕ)=2*5 by decide] at hd
        rcases hp.dvd_mul.mp hd with ha|ha
        · exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ha))
        · exact h (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp ha))
      simp only [List.length_ofFn]
      exact ⟨orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hh).isOfFinOrder,
        (Nat.le_of_dvd (by have := hp.one_lt;omega) (ZMod.orderOf_dvd_card_sub_one hh)).trans (Nat.sub_le ..)⟩

  have prefix_succ (n : ℕ) : concatPrefix (n+1)=concatPrefix n ++ row n := by
    simp [concatPrefix, List.range_succ, row]
  have L_succ (n : ℕ) : L (n+1)=L n+(row n).length := by
    simp [L,prefix_succ]
  have L_strict : StrictMono L :=
    strictMono_nat_of_lt_succ fun n => by rw [L_succ];exact Nat.lt_add_of_pos_right (row_length_bounds n).1

  have prefix_getD_mono {n m i : ℕ} (hm : n ≤ m) (hi : i < L n) :
      (concatPrefix m).getD i 0 = (concatPrefix n).getD i 0 := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [prefix_succ,List.getD_append _ _ _ _ (hi.trans_le (L_strict.monotone hm)),ih]

  have digit_in_row {n i : ℕ} (hi : i<(row n).length) :
      digitAt (L n+i)=(row n).getD i 0 := by
    have hL : n≤L n := L_strict.id_le n
    have hk : L n+i<L (n+1) := by rw [L_succ];omega
    unfold digitAt
    rw [prefix_getD_mono (n:=n+1) (by omega) hk, prefix_succ,
      List.getD_append_right _ _ _ _ (show (concatPrefix n).length≤L n+i by exact Nat.le_add_right ..)]
    simp [L]

  let hit (w : List ℕ) (f : ℕ → ℕ) (i : ℕ) : ℝ :=
    if (List.range w.length).map (fun j => f (i+j))=w then 1 else 0
  let cyc (n : ℕ) (j : ℕ) : ℕ := (row n).getD (j%(row n).length) 0
  let count (w : List ℕ) (N : ℕ) : ℝ := ∑ i ∈ range N, hit w digitAt i
  let cyclicCount (w : List ℕ) (n : ℕ) : ℝ :=
    ∑ i ∈ range (row n).length, hit w (cyc n) i

  have hit_mem (w : List ℕ) (f : ℕ → ℕ) (i : ℕ) : hit w f i=0 ∨ hit w f i=1 := by
    unfold hit
    split <;> simp
  have hit_internal (w : List ℕ) {n i : ℕ} (hi : i+w.length≤(row n).length) :
      hit w digitAt (L n+i)=hit w (cyc n) i := by
    unfold hit
    have eq : (List.range w.length).map (fun j => digitAt (L n+i+j)) =
        (List.range w.length).map (fun j => cyc n (i+j)) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      have hr : i+j<(row n).length := by omega
      rw [Nat.add_assoc,digit_in_row hr]
      simp [cyc,Nat.mod_eq_of_lt hr]
    rw [eq]

  have boundary_error (w : List ℕ) (n : ℕ) :
      |count w (L (n+1))-count w (L n)-cyclicCount w n|≤w.length := by
    let l := (row n).length
    let f := fun i => hit w digitAt (L n+i)-hit w (cyc n) i
    have he : count w (L (n+1))-count w (L n)-cyclicCount w n = ∑ i ∈ range l, f i := by
      simp [count,cyclicCount,L_succ,Finset.sum_range_add,f,Finset.sum_sub_distrib,l]
    have first : ∑ i ∈ range (l-w.length), f i=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := Finset.mem_range.mp hi
      exact sub_eq_zero.mpr (hit_internal w (by change i+w.length≤l;omega))
    have rest : l=l-w.length+(l-(l-w.length)) := by omega
    rw [he,rest,Finset.sum_range_add,first,zero_add]
    calc
      _ ≤ ∑ j ∈ range (l-(l-w.length)), |f (l-w.length+j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ range (l-(l-w.length)), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp [f]
        rcases hit_mem w digitAt _ with h|h <;> rcases hit_mem w (cyc n) _ with h'|h' <;> rw [h,h'] <;> norm_num
      _ ≤ (w.length : ℝ) := by simp;exact_mod_cast (show l ≤ w.length+(l-w.length) by omega)

  have exists_row (N : ℕ) : ∃ m, N < L (m+1) := ⟨N, (Nat.lt_succ_self N).trans_le (L_strict.id_le _)⟩
  let rowIndex (N : ℕ) := Nat.find (exists_row N)
  have rowIndex_bounds (N : ℕ) : L (rowIndex N)≤N ∧ N < L (rowIndex N+1) := by
    refine ⟨?_,Nat.find_spec (exists_row N)⟩
    rcases hm : rowIndex N with _|m
    · simp [L,concatPrefix]
    · by_contra! h
      have := Nat.find_min' (exists_row N) h
      change rowIndex N ≤ m at this
      omega
  have rowIndex_tendsto : Tendsto rowIndex atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (L m)] with N hN
    have hh := (rowIndex_bounds N).2
    by_contra! h
    have h' := L_strict.monotone (show rowIndex N+1 ≤ m by omega)
    omega

  have local_to_complete (w : List ℕ) (a K : ℝ) (hK : 0≤K)
      (h : ∀ i, |cyclicCount w i - ((row i).length:ℝ)*a| ≤ K*(pp i : ℝ)^(11/20:ℝ))
      (m : ℕ) :
      |count w (L m)-(L m : ℝ)*a| ≤ (m : ℝ)*(K*(pp m : ℝ)^(11/20:ℝ)+w.length) := by
    induction m with
    | zero => simp [L,concatPrefix,count]
    | succ m ih =>
      let f := fun j : ℕ => K*(pp j : ℝ)^(11/20:ℝ)+(w.length:ℝ)
      have hmono : f m ≤ f (m+1) := by
        dsimp [f]
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hK
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ m)
      have he : count w (L (m+1))-(L (m+1):ℝ)*a =
          (count w (L m)-(L m:ℝ)*a) +
          ((count w (L (m+1))-count w (L m)-cyclicCount w m) +
          (cyclicCount w m-((row m).length:ℝ)*a)) := by
        rw [L_succ]
        push_cast
        ring
      rw [he]
      calc
        _ ≤ |count w (L m)-(L m:ℝ)*a|+
          (|count w (L (m+1))-count w (L m)-cyclicCount w m|+
          |cyclicCount w m-((row m).length:ℝ)*a|) :=
            (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
        _ ≤ (m : ℝ)*f m+f m := by
          dsimp [f]
          linarith [boundary_error w m,h m]
        _ = ((m:ℝ)+1)*f m := by ring
        _ ≤ (((m+1:ℕ):ℝ))*f (m+1) := by
          push_cast
          exact mul_le_mul_of_nonneg_left hmono (by positivity)

  have partial_error (w : List ℕ) {a : ℝ} (ha : 0≤a) (ha' : a≤1)
      (B t : ℕ) : |count w (B+t)-count w B-(t:ℝ)*a| ≤ t := by
    have he : count w (B+t)-count w B-(t:ℝ)*a =
        ∑ i ∈ range t, (hit w digitAt (B+i)-a) := by
      simp [count,sum_range_add,sum_sub_distrib]
    rw [he]
    calc
      _ ≤ ∑ j ∈ range t, |hit w digitAt (B+j)-a| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ range t, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        rcases hit_mem w digitAt (B+i) with he|he <;> rw [he,abs_le] <;> constructor <;> linarith
      _ = _ := by simp

  /- Kurlberg-Pomerance, Lemma 20, and the prime number theorem imply the lower bound here. -/
  let lengthLowerBound : Prop := ∀ᶠ m : ℕ in atTop, (pp m : ℝ)^(8/5:ℝ) ≤ L m

  /- Complete-row cyclic discrepancies have the square-root bound up to a logarithm,
  by the additive Fourier interval estimate. This weaker 11/20 power is sufficient. -/
  let cyclicEstimate : Prop := ∃ K : ℝ, 0≤K ∧ ∀ (w : List ℕ), w≠[] → (∀ d ∈ w, d<10) → ∀ i,
      |cyclicCount w i - ((row i).length:ℝ)*(1/(10:ℝ)^w.length)| ≤ K*(pp i : ℝ)^(11/20:ℝ)

  have all_prefixes (h₁ : lengthLowerBound) (h₂ : cyclicEstimate) (w : List ℕ) (hw : w≠[]) (digits : ∀ d ∈ w, d<10) :
      Tendsto (fun N => count w N/(N:ℝ)) atTop (𝓝 (1/(10:ℝ)^w.length)) := by
    obtain ⟨K,hK,hloc⟩ := h₂
    let a := 1/(10:ℝ)^w.length
    have ha : 0≤a := by dsimp [a]; positivity
    have ha' : a≤1 := by dsimp [a]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    let C := K+(w.length:ℝ)+1
    have hprime : Tendsto (fun m => (pp m:ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    have hvan : Tendsto (fun N => C*(pp (rowIndex N):ℝ)^(-(1/20):ℝ)) atTop (𝓝 0) := by
      have hz := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).comp (hprime.comp rowIndex_tendsto)
      simpa [Function.comp_def] using hz.const_mul C
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [rowIndex_tendsto.eventually h₁, hvan (Iio_mem_nhds hε), eventually_gt_atTop 0]
      with N hmass hsmall hN
    let m := rowIndex N
    let p : ℝ := pp m
    have hp : 1≤p := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime m).one_lt.le
    have hp0 : 0<p := by linarith
    have hm : (m:ℝ)≤p := by dsimp [p]; exact_mod_cast (Nat.add_two_le_nth_prime m |>.trans' (Nat.le_add_right ..))
    have hr := rowIndex_bounds N
    change L m≤N ∧ N<L (m+1) at hr
    have ht : N-L m ≤ (row m).length := by rw [L_succ] at hr;omega
    have ht' : ((N-L m:ℕ):ℝ)≤p := by dsimp [p]; exact_mod_cast ht.trans (row_length_bounds m).2
    have hP : 1≤p^(11/20:ℝ) := Real.one_le_rpow hp (by norm_num)
    have he := local_to_complete w a K hK (hloc w hw digits) m
    have hf := partial_error w ha ha' (L m) (N-L m)
    rw [Nat.add_sub_of_le hr.1] at hf
    have eq : count w N-(N:ℝ)*a = (count w (L m)-(L m:ℝ)*a) +
        (count w N-count w (L m)-((N-L m:ℕ):ℝ)*a) := by
      rw [Nat.cast_sub hr.1]
      ring
    have bound : |count w N-(N:ℝ)*a| ≤ C*p^(31/20:ℝ) := by
      rw [eq]
      refine (abs_add_le ..).trans ((add_le_add he hf).trans ?_)
      change (m:ℝ)*(K*p^(11/20:ℝ)+w.length)+_≤_
      have hpos : 0≤K*p^(11/20:ℝ)+(w.length:ℝ) := by positivity
      have hpd : p*p^(11/20:ℝ) = p^(31/20:ℝ) := by
        rw [show (31/20:ℝ)=1+11/20 by norm_num,Real.rpow_add hp0,Real.rpow_one]
      have haux := mul_le_mul_of_nonneg_right hm hpos
      have hwp := mul_le_mul_of_nonneg_left hP (by positivity : 0≤(w.length:ℝ))
      dsimp [C]
      rw [← hpd]
      nlinarith [mul_nonneg (by positivity : 0≤p) (sub_nonneg.mpr hwp),
        mul_nonneg (by positivity : 0≤p) (sub_nonneg.mpr hP)]
    have hN0 : (0:ℝ)<N := by exact_mod_cast hN
    have hC : 0≤C := by dsimp [C];positivity
    have hden : p^(8/5:ℝ)≤(N:ℝ) := hmass.trans (by exact_mod_cast hr.1)
    have hrpow : p^(31/20:ℝ)/p^(8/5:ℝ)=p^(-(1/20):ℝ) := by
      rw [← Real.rpow_sub hp0]; norm_num
    change dist (count w N/(N:ℝ)) a<ε
    have diff : count w N/(N:ℝ)-a=(count w N-(N:ℝ)*a)/(N:ℝ) := by field_simp
    rw [Real.dist_eq, diff, abs_div, abs_of_pos hN0]
    calc
      _ ≤ (C*p^(31/20:ℝ))/(N:ℝ) := by
        apply div_le_div_of_nonneg_right _ hN0.le
        simpa [mul_comm] using bound
      _ ≤ (C*p^(31/20:ℝ))/p^(8/5:ℝ) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp0 _) hden
      _ = C*p^(-(1/20):ℝ) := by rw [mul_div_assoc,hrpow]
      _ < ε := hsmall

  have normality (h₁ : lengthLowerBound) (h₂ : cyclicEstimate) : type_of% @OMA.S_oeis_a048963.main := by
    intro w hw hd
    have hc : ∀ N, count w N =
        (((Finset.range N).filter (fun i => (List.range w.length).map (fun j => digitAt (i+j))=w)).card : ℝ) := by
      intro N
      classical
      simp [count,hit,Finset.sum_boole]
    simpa only [← hc] using all_prefixes h₁ h₂ w hw hd

  let longDigit (p j : ℕ) := (10^(j+1)/p)%10
  let period (p : ℕ) := orderOf (10 : ZMod p)

  have power_period (p : ℕ) : 10^(period p) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    exact pow_orderOf_eq_one (10 : ZMod p)

  have quotient_scaled (p i r : ℕ) :
      10^(i+r)/p/10^r=10^i/p := by
    rw [Nat.div_div_eq_div_mul,pow_add,Nat.mul_div_mul_right _ _ (by positivity)]

  have quotient_shift (p i k : ℕ) (hp : 0<p) :
      10^(i+k)/p = 10^k*(10^i/p)+(10^k*(10^i%p))/p := by
    have he : 10^(i+k)=10^k*(10^i%p)+p*(10^k*(10^i/p)) := by
      conv_lhs => rw [pow_add,← Nat.mod_add_div (10^i) p]
      ring
    rw [he,Nat.add_mul_div_left _ _ hp,add_comm]
  have longDigit_remainder (p i : ℕ) (hp : 0<p) :
      longDigit p i = (10*(10^i%p))/p := by
    unfold longDigit
    rw [quotient_shift p i 1 hp,pow_one,Nat.add_comm, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
  have period_reduce {p j : ℕ} : 10^(j%period p) ≡ 10^j [MOD p] := by
    change _ %p=_
    conv_rhs => rw [← Nat.mod_add_div j (period p), pow_add,pow_mul]
    have h := (power_period p).pow (j/period p)
    simpa [Nat.ModEq] using ((Nat.ModEq.refl (10^(j%period p))).mul h).symm

  have row_format (n : ℕ) (hexc : pp n≠2 ∧ pp n≠5) :
      row n = List.ofFn (fun j : Fin (period (pp n)) =>
        (((10^period (pp n)-1)/pp n)/10^(period (pp n)-1-j.val))%10) := by
    simp [row,primeReciprocalPeriodDigits,pp,period,hexc.1,hexc.2] at *

  have one_row_digit {n i : ℕ} (hexc : pp n≠2 ∧ pp n≠5) (hi : i < period (pp n)) :
      (row n).getD i 0=longDigit (pp n) i := by
    let p:=pp n
    let d:=period p
    have hp := Nat.prime_nth_prime n
    have hp' : 1<p := hp.one_lt
    have hper := power_period p
    have hrem : (10^d)%p = 1 := by
      change _%p = 1%p at hper
      rwa [Nat.mod_eq_of_lt hp'] at hper
    have hdiv : (10^d-1)/p=10^d/p := by
      have eq := Nat.mod_add_div (10^d) p
      rw [hrem] at eq
      rw [show 10^d-1 = p*(10^d/p) by omega,Nat.mul_div_cancel_left _ (by omega)]
    have he : i+1+(d-1-i)=d := by change i<d at hi;omega
    rw [row_format n hexc, List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
    change ((10^d-1)/p/10^(d-1-i))%10=(10^(i+1)/p)%10
    have hscale := quotient_scaled p (i+1) (d-1-i)
    rw [he] at hscale
    rw [hdiv,hscale]

  have cyclic_longDigit {n : ℕ} (hexc : pp n≠2 ∧ pp n≠5) (j : ℕ) :
      cyc n j = longDigit (pp n) j := by
    let p:=pp n
    have hp : 0<p := (Nat.prime_nth_prime n).pos
    have hlen : (row n).length=period p := by simp [row_format n hexc,p]
    have hd : 0<period p := hlen ▸ (row_length_bounds n).1
    unfold cyc
    rw [hlen,one_row_digit hexc (Nat.mod_lt _ hd)]
    rw [longDigit_remainder _ _ hp,longDigit_remainder _ _ hp]
    exact congrArg (fun r => 10*r/p) (period_reduce (j:=j) (p:=p))

  let digitWord (f : ℕ → ℕ) (i k : ℕ) := (List.range k).map fun j => f (i+j)
  let value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

  have block_division (p i k : ℕ) :
      value (digitWord (longDigit p) i k)+10^k*(10^i/p)=10^(i+k)/p := by
    induction k with
    | zero => simp [value,digitWord]
    | succ k ih =>
      have he : 10^(i+k+1)/p/10=10^(i+k)/p := by simpa using quotient_scaled p (i+k) 1
      have hrep := Nat.mod_add_div (10^(i+k+1)/p) 10
      rw [he] at hrep
      have hword : value (digitWord (longDigit p) i (k+1)) =
          longDigit p (i+k)+10*value (digitWord (longDigit p) i k) := by
        simp [value,digitWord,List.range_succ,Nat.ofDigits]
      rw [hword,pow_succ]
      rw [show longDigit p (i+k)=(10^(i+(k+1))/p)%10 by simp [longDigit,Nat.add_assoc]]
      rw [Nat.add_assoc i k 1] at hrep
      rw [← ih] at hrep
      nlinarith

  have block_remainder (p i k : ℕ) (hp : 0<p) :
      value (digitWord (longDigit p) i k)=10^k*(10^i%p)/p := by
    have h := block_division p i k
    rw [quotient_shift p i k hp] at h
    omega

  have word_iff_value (p i : ℕ) (w : List ℕ) (hd : ∀ d ∈ w, d<10) :
      digitWord (longDigit p) i w.length=w ↔ value (digitWord (longDigit p) i w.length)=value w := by
    refine ⟨fun h => congrArg value h,fun h => ?_⟩
    apply List.reverse_inj.mp
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) (by simp [digitWord]) _ _ h
    · intro j hj
      have h' := List.mem_reverse.mp hj
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h'
      exact Nat.mod_lt _ (by decide)
    · intro j hj
      exact hd j (List.mem_reverse.mp hj)

  have finite_parseval {p : ℕ} [NeZero p] (H : Finset (ZMod p)) :
      (∑ a : ZMod p, ‖∑ h ∈ H, ZMod.stdAddChar (a*h)‖^2) = (p : ℝ)*H.card := by
    classical
    have hc (z : ZMod p) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
      simp [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
    have orth (x y : ZMod p) :
        ∑ a : ZMod p, ZMod.stdAddChar ((x-y)*a) = if x=y then (p : ℂ) else 0 := by
      by_cases h : x=y
      · simp [h]
      · simp only [h, if_false]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
    have expand (a : ZMod p) :
        ((‖∑ h ∈ H, ZMod.stdAddChar (a*h)‖ : ℝ) : ℂ)^2 =
          ∑ x ∈ H, ∑ y ∈ H, ZMod.stdAddChar ((y-x)*a) := by
      rw [← Complex.mul_conj']
      simp only [map_sum, sum_mul, mul_sum, hc, ← AddChar.map_add_eq_mul]
      congr 1
      ext x
      congr 1
      ext y
      congr 1
      ring
    apply Complex.ofReal_injective
    push_cast
    simp_rw [expand]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ H, ∑ y ∈ H, ∑ a : ZMod p, ZMod.stdAddChar ((y-x)*a) := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp_rw [orth]
        simp [mul_comm]

  let orbit (p : ℕ) [NeZero p] := (range (period p)).image (fun i => (10:ZMod p)^i)
  let coeff {p : ℕ} [NeZero p] (H : Finset (ZMod p)) (t : ZMod p) :=
    ∑ x ∈ H, ZMod.stdAddChar (t*x)

  have orbit_card (p : ℕ) [NeZero p] : (orbit p).card=period p := by
    classical
    dsimp only [orbit]
    rw [card_image_of_injOn,card_range]
    intro i hi j hj h
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h

  have orbit_closed {p : ℕ} [NeZero p] (hd : 0<period p) {x y : ZMod p}
      (hx : x∈orbit p) (hy : y∈orbit p) : x*y∈orbit p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i+j)%period p, mem_range.mpr (Nat.mod_lt _ hd),
      by rw [pow_mod_orderOf, pow_add]⟩

  have coeff_mul_eq {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p))
      (mul_cl : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H) {u : ZMod p} (hu : u∈H) (hu0 : u≠0)
      (t : ZMod p) : coeff H (t*u)=coeff H t := by
    classical
    have inj : Function.Injective (fun y : ZMod p => u*y) := mul_right_injective₀ hu0
    have stable : H.image (fun y => u*y)=H := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
        exact mul_cl u hu v hv
      · rw [card_image_of_injective _ inj]
    unfold coeff
    simp_rw [mul_assoc]
    conv_rhs => rw [←stable, sum_image (fun _ _ _ _ h => inj h)]

  have square_root_bound {p : ℕ} [Fact p.Prime] (H : Finset (ZMod p)) (hne : H.Nonempty)
      (hzero : (0:ZMod p)∉H) (mul_cl : ∀ a ∈ H, ∀ b ∈ H, a*b ∈ H) {t : ZMod p} (ht : t≠0) :
      ‖coeff H t‖ ≤ Real.sqrt p := by
    classical
    have inj : Function.Injective (fun y : ZMod p => t*y) := mul_right_injective₀ ht
    have ene : ∑ a ∈ H.image (fun y => t*y), ‖coeff H a‖^2 = (H.card:ℝ)*‖coeff H t‖^2 := by
      rw [sum_image (fun _ _ _ _ he => inj he)]
      calc
        _ = ∑ _u ∈ H, ‖coeff H t‖^2 := by
          apply sum_congr rfl
          intro u hu
          rw [coeff_mul_eq H mul_cl hu (fun he => hzero (he ▸ hu))]
        _ = _ := by simp
    have hb : (H.card:ℝ)*‖coeff H t‖^2 ≤ (p:ℝ)*H.card := by
      rw [←ene, ← finite_parseval H]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hc : 0<(H.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hsq := (le_of_mul_le_mul_left (show (H.card:ℝ)*‖coeff H t‖^2 ≤ (H.card:ℝ)*p by linarith) hc)
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq

  have orbit_bound {p : ℕ} [Fact p.Prime] (ha : (10:ZMod p)≠0) {t : ZMod p} (ht : t≠0) :
      ‖coeff (orbit p) t‖ ≤ Real.sqrt p := by
    have hd : 0<period p := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr ha).isOfFinOrder
    apply square_root_bound _ _ _ (fun _ hx _ hy => orbit_closed hd hx hy) ht
    · exact card_pos.mp (by rwa [orbit_card])
    · intro hin
      obtain ⟨i,_,hi⟩ := mem_image.mp hin
      exact pow_ne_zero i ha hi

  have cyclic_orbit_count (n : ℕ) (hexc : pp n≠2 ∧ pp n≠5) (w : List ℕ)
      (hd : ∀ a ∈ w, a<10) :
      let p:=pp n
      have : NeZero p := ⟨(Nat.prime_nth_prime n).ne_zero⟩
      cyclicCount w n = ((orbit p).filter (fun h => 10^w.length*h.val/p=value w)).card := by
    let p:=pp n
    have : NeZero p := ⟨(Nat.prime_nth_prime n).ne_zero⟩
    have hp : 0<p := (Nat.prime_nth_prime n).pos
    have hlen : (row n).length=period p := by simp [row_format n hexc,p]
    have hcf : (cyc n) = longDigit p := funext (cyclic_longDigit hexc)
    have he (i : ℕ) : hit w (cyc n) i =
          if 10^w.length*((10:ZMod p)^i).val/p=value w then 1 else 0 := by
      rw [hcf]
      unfold hit
      change (if digitWord (longDigit p) i w.length=w then _ else _) = _
      simp only [word_iff_value p i w hd,block_remainder p i w.length hp]
      have hv : ((10:ZMod p)^i).val=10^i%p := by
        exact (ZMod.val_natCast p (10^i)) ▸ (by push_cast; rfl)
      rw [hv]
    change cyclicCount w n = (((orbit p).filter _).card:ℝ)
    dsimp only [cyclicCount]
    rw [hlen]
    simp_rw [he]
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    dsimp only [orbit]
    rw [Finset.sum_image]
    intro i hi j hj he
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he

  /- A finite Fourier interval estimate over Z/p, independent of digit strings or primes in order.
  The conventional square-root times logarithm bound implies this exponent. -/
  let intervalEstimate : Prop := ∃ K : ℝ, 1≤K ∧ ∀ (p : ℕ) (_ : p.Prime) [NeZero p]
      (H : Finset (ZMod p)) (M v : ℕ), 0<M → v<M →
      (∀ t : ZMod p, t≠0 → ‖coeff H t‖≤Real.sqrt p) →
      |(((H.filter (fun h => M*h.val/p=v)).card:ℕ):ℝ) - (H.card:ℝ)/(M:ℝ)| ≤ K*(p:ℝ)^(11/20:ℝ)

  have cyclic_estimate_of_fourier (h : intervalEstimate) : cyclicEstimate := by
    obtain ⟨K,hK,hs⟩ := h
    refine ⟨K,by linarith,?_⟩
    intro w hw hd n
    let p:=pp n
    have hp : p.Prime := Nat.prime_nth_prime n
    have : Fact p.Prime := ⟨hp⟩
    by_cases exc : pp n=2 ∨ pp n=5
    · have row0 : row n=[0] := by simp [row,primeReciprocalPeriodDigits,pp] at *;tauto
      have he : cyclicCount w n=0 ∨ cyclicCount w n=1 := by
        simpa [cyclicCount,row0] using hit_mem w (cyc n) 0
      have hpos : 0≤1/(10:ℝ)^w.length := by positivity
      have hle : 1/(10:ℝ)^w.length ≤1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hpow : 1≤(pp n:ℝ)^(11/20:ℝ) := Real.one_le_rpow
        (by exact_mod_cast hp.one_lt.le) (by norm_num)
      have hk' : 1≤K*(pp n:ℝ)^(11/20:ℝ) := one_le_mul_of_one_le_of_one_le hK hpow
      rw [row0]
      simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one,one_mul]
      rcases he with he|he <;> rw [he,abs_le] <;> constructor <;> linarith
    · have hexc : pp n≠2 ∧ pp n≠5 := by tauto
      have hz : (10:ZMod p)≠0 := by
        intro hz
        have hh : p∣2*5 := (ZMod.natCast_eq_zero_iff 10 p).mp (by simpa using hz)
        rcases hp.dvd_mul.mp hh with h|h
        · exact hexc.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact hexc.2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)
      have hv : value w < 10^w.length := by
        simpa [value] using Nat.ofDigits_lt_base_pow_length (b:=10) (l:=w.reverse) (by decide) (by simpa using hd)
      have hf := hs p hp (orbit p) (10^w.length) (value w) (by positivity) hv
        (fun _ ht => orbit_bound hz ht)
      rw [cyclic_orbit_count n hexc w hd]
      have hlen : (row n).length=period p := by simp [row_format n hexc,p]
      rw [orbit_card] at hf
      push_cast at hf
      simpa [hlen,div_eq_mul_inv,p] using hf
  exact normality lengthInput (cyclic_estimate_of_fourier intervalInput)

end OMA.R_oeis_a048963_R1

open Finset
namespace OMA.R_oeis_a048963_R1
theorem residue_interval_size (p M v : ℕ) (hp : 0<p) (hM : 0<M) (hv : v<M) :
    |((((Finset.range p).filter (fun h => M*h/p=v)).card : ℕ) : ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1 := by
  let L : ℝ := (p:ℝ)*v/M
  let U : ℝ := (p:ℝ)*(v+1)/M
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hpr : (0:ℝ)<p := by exact_mod_cast hp
  have width : U - L = (p:ℝ)/M := by dsimp [U,L]; ring
  have hlpos : 0 ≤ L := by dsimp [L]; positivity
  have hup : U ≤ p := by
    apply (div_le_iff₀ hm).2
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv : (v:ℝ)+1 ≤ M) hpr.le
  have hle : L ≤ U := by linarith [div_pos hpr hm]
  have hceil : ⌈L⌉₊ ≤ ⌈U⌉₊ := Nat.ceil_mono hle
  have hcap : ⌈U⌉₊ ≤ p := Nat.ceil_le.mpr hup
  have eql : ((Finset.range p).filter (fun h => M*h/p=v)) = Finset.Ico ⌈L⌉₊ ⌈U⌉₊ := by
    ext x
    simp only [mem_filter,mem_range,mem_Ico]
    have low : (v ≤ M*x/p) ↔ ⌈L⌉₊ ≤ x := by
      rw [Nat.le_div_iff_mul_le hp,Nat.ceil_le,div_le_iff₀ hm]
      simpa only [mul_comm] using (show (v*p ≤ M*x) ↔ (v:ℝ)*p ≤ M*x by exact_mod_cast Iff.rfl)
    have high : (M*x/p < v+1) ↔ x < ⌈U⌉₊ := by
      rw [Nat.div_lt_iff_lt_mul hp,Nat.lt_ceil,lt_div_iff₀ hm]
      exact_mod_cast (show M*x<(v+1)*p ↔ x*M<p*(v+1) by rw [mul_comm x M,mul_comm p])
    constructor
    · rintro ⟨_,hx⟩
      exact ⟨low.mp hx.ge,high.mp (by omega)⟩
    · rintro ⟨hlo,hhi⟩
      exact ⟨lt_of_lt_of_le hhi hcap,by have := low.mpr hlo; have := high.mpr hhi; omega⟩
  rw [eql,Nat.card_Ico,Nat.cast_sub hceil,←width]
  have hl1 := Nat.le_ceil L
  have hu1 := Nat.le_ceil U
  have hl2 := Nat.ceil_lt_add_one hlpos
  have hu2 := Nat.ceil_lt_add_one (hlpos.trans hle)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end OMA.R_oeis_a048963_R1



namespace OMA.R_oeis_a048963_R1
theorem root_gap {p : ℕ} [NeZero p] (t : ZMod p) (h : 2*t.val ≤ p) :
    4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖ := by
  have hp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let x : ℝ := Real.pi * t.val / p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hval : 2*(t.val:ℝ) ≤ p := by exact_mod_cast h
  have hxpi : x ≤ Real.pi / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hval) Real.pi_pos.le]
  have hsin := Real.mul_le_sin hx hxpi
  have hz : ZMod.stdAddChar t = Complex.exp (Complex.I * ((2*x : ℝ):ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hz,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*x/2=x by ring,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])))]
  calc
    4*(t.val:ℝ)/(p:ℝ) = 2 * (2/Real.pi*x) := by
      dsimp [x]
      field_simp [Real.pi_ne_zero,hp.ne']
      ring
    _ ≤ _ := by linarith
end OMA.R_oeis_a048963_R1


open Filter Finset 
open scoped BigOperators Topology ComplexConjugate
namespace OMA.R_oeis_a048963_R1

set_option maxHeartbeats 1500000 in
theorem interval_of_rounding
    (rounding : ∀ p M v : ℕ, 0<p → 0<M → v<M →
      |((((Finset.range p).filter (fun h => M*h/p=v)).card : ℕ):ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1) : H2 := by
  let F {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (t : ZMod p) :=
    ∑ x ∈ S, ZMod.stdAddChar (t*x)

  have inversion_count {p : ℕ} [NeZero p] (H I : Finset (ZMod p)) :
      ∑ t : ZMod p, F H t * F I (-t) = (p:ℂ)*(H∩I).card := by
    classical
    have orth (x y : ZMod p) : ∑ t : ZMod p, ZMod.stdAddChar ((x-y)*t) =
        if x=y then (p:ℂ) else 0 := by
      by_cases h : x=y
      · simp [h]
      · simp only [h,if_false]
        exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr h))
    have expd (t : ZMod p) : F H t * F I (-t) =
        ∑ x ∈ H, ∑ y ∈ I, ZMod.stdAddChar ((x-y)*t) := by
      simp only [F,sum_mul,mul_sum,← AddChar.map_add_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      congr 1
      ring
    simp_rw [expd]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ H, ∑ y ∈ I, ∑ t : ZMod p, ZMod.stdAddChar ((x-y)*t) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp_rw [orth]
        simp [mul_comm]

  have discrepancy_from_mass {p : ℕ} [NeZero p] (H I : Finset (ZMod p)) {A B : ℝ} (hA : 0≤A)
      (bound : ∀ t : ZMod p, t≠0 → ‖F H t‖≤A)
      (mass : ∑ t ∈ (univ.erase (0:ZMod p)), ‖F I (-t)‖ ≤ B) :
      |(p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card| ≤ A*B := by
    classical
    have hi := inversion_count H I
    have hzero (S : Finset (ZMod p)) : F S 0=(S.card:ℂ) := by simp [F]
    rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),neg_zero,hzero,hzero] at hi
    have ee : ∑ t ∈ univ.erase (0:ZMod p), F H t * F I (-t) =
        ((p:ℂ)*(H∩I).card-(H.card:ℂ)*I.card) := by linear_combination hi
    have en : |(p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card| =
        ‖((p:ℂ)*(H∩I).card-(H.card:ℂ)*I.card)‖ := by
      norm_cast
    rw [en,←ee]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ t ∈ univ.erase (0:ZMod p), A*‖F I (-t)‖ := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (bound i (mem_erase.mp hi).1) (norm_nonneg _)
      _ = A*∑ t ∈ univ.erase (0:ZMod p), ‖F I (-t)‖ := (mul_sum ..).symm
      _ ≤ A*B := mul_le_mul_of_nonneg_left mass hA






  let segment {p : ℕ} [NeZero p] (a l : ℕ) : Finset (ZMod p) :=
    (range l).image (fun j => ((a+j:ℕ):ZMod p))

  have bucket_segment (p M v : ℕ) [NeZero p] (hm : 0<M) (hv : v<M) :
      ∃ a l, a+l≤p ∧ univ.filter (fun h : ZMod p => M*h.val/p=v) = segment a l := by
    let a := (v*p) ⌈/⌉ M
    let b := ((v+1)*p) ⌈/⌉ M
    have hp := NeZero.pos p
    have ab : a≤b := (gc_mul_ceilDiv hm).monotone_l (Nat.mul_le_mul_right _ (Nat.le_succ v))
    have bp : b≤p := (ceilDiv_le_iff_le_mul hm).mpr (Nat.mul_le_mul_right _ (by omega))
    refine ⟨a,b-a,by omega,?_⟩
    ext x
    have xp := ZMod.val_lt x
    have iff' : M*x.val/p=v ↔ a≤x.val ∧ x.val<b := by
      change _ ↔ v*p ⌈/⌉ M ≤ x.val ∧ x.val < (v+1)*p ⌈/⌉ M
      rw [ceilDiv_le_iff_le_mul hm,lt_iff_not_ge,ceilDiv_le_iff_le_mul hm,not_le,
        ← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp]
      omega
    simp only [mem_filter,mem_univ,true_and,iff',segment,mem_image,mem_range]
    constructor
    · intro ⟨hl,hu⟩
      refine ⟨x.val-a,by omega,?_⟩
      rw [Nat.add_sub_of_le hl,ZMod.natCast_zmod_val]
    · rintro ⟨j,hj,h⟩
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : a+j<p)] at hh
      omega

  have segment_geom {p : ℕ} [NeZero p] (a l : ℕ) (hl : a+l≤p) (t : ZMod p) :
      ‖F (segment a l) t‖*‖1-ZMod.stdAddChar t‖ ≤ 2 := by
    classical
    have inj : Set.InjOn (fun j : ℕ => ((a+j:ℕ):ZMod p)) (range l : Set ℕ) := by
      intro x hx y hy he
      have h₁ := Finset.mem_range.mp hx
      have h₂ := Finset.mem_range.mp hy
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : a+x<p),ZMod.val_natCast_of_lt (by omega : a+y<p)] at hh
      omega
    have expand : F (segment a l) t = ZMod.stdAddChar (t*(a:ZMod p)) *
        ∑ j ∈ range l, (ZMod.stdAddChar t)^j := by
      dsimp only [F,segment]
      rw [sum_image inj,mul_sum]
      apply sum_congr rfl
      intro j hj
      push_cast
      rw [mul_add,AddChar.map_add_eq_mul]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
    have hn (z : ZMod p) : ‖ZMod.stdAddChar z‖=1 := Circle.norm_coe _
    rw [expand,norm_mul,hn,one_mul,← norm_mul,geom_sum_mul_neg]
    calc
      _ ≤ ‖(1:ℂ)‖+‖ZMod.stdAddChar t^l‖ := norm_sub_le .. 
      _ = _ := by simp [norm_pow,hn];norm_num

  have F_neg_norm {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (t : ZMod p) :
      ‖F S (-t)‖=‖F S t‖ := by
    have eq : F S (-t)=conj (F S t) := by
      simp only [F,map_sum,neg_mul]
      apply sum_congr rfl
      intro h hh
      simp [ZMod.stdAddChar_apply,←Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]
    rw [eq,Complex.norm_conj]

  have harmonic_freq {p : ℕ} [NeZero p] :
      ∑ t ∈ univ.erase (0:ZMod p), (t.val:ℝ)⁻¹ ≤ 1+Real.log p := by
    classical
    let Q := univ.erase (0:ZMod p)
    have incl : Q.image ZMod.val ⊆ Icc 1 p := by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      have hzero := (ZMod.val_eq_zero t).not.mpr (mem_erase.mp ht).1
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hzero,(ZMod.val_lt t).le⟩
    calc
      _ = ∑ j ∈ Q.image ZMod.val, (j:ℝ)⁻¹ := (sum_image (ZMod.val_injective p).injOn).symm
      _ ≤ ∑ j ∈ Icc 1 p, (j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
      _ = (harmonic p : ℝ) := by rw [harmonic_eq_sum_Icc];push_cast;rfl
      _ ≤ _ := harmonic_le_one_add_log p






  have segment_mass {p : ℕ} [NeZero p] (a l : ℕ) (hl : a+l≤p)
      (gap : ∀ t : ZMod p, 2*t.val≤p → 4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖) :
      ∑ t ∈ univ.erase (0:ZMod p), ‖F (segment a l) (-t)‖ ≤ (p:ℝ)*(1+Real.log p) := by
    classical
    let I : Finset (ZMod p) := segment a l
    let Q := univ.erase (0:ZMod p)
    have hp0 : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
    have sm (t : ZMod p) (ht : t≠0) (half : 2*t.val ≤ p) :
        ‖F I t‖ ≤ (p:ℝ)/2*(t.val:ℝ)⁻¹ := by
      have tv : (0:ℝ)<t.val := by exact_mod_cast (Nat.pos_of_ne_zero ((ZMod.val_eq_zero t).not.mpr ht))
      rw [← div_eq_mul_inv, le_div_iff₀ tv]
      have h := (mul_le_mul_of_nonneg_left (gap t half) (norm_nonneg (F I t))).trans (segment_geom a l hl t)
      have h' : ‖F I t‖*(4*(t.val:ℝ)) ≤ 2*p := by
        rwa [← mul_div_assoc,div_le_iff₀ hp0] at h
      linarith
    have each (t : ZMod p) (ht : t≠0) :
        ‖F I (-t)‖ ≤ (p:ℝ)/2*((t.val:ℝ)⁻¹+((-t).val:ℝ)⁻¹) := by
      by_cases h : 2*t.val≤p
      · rw [F_neg_norm]
        refine (sm t ht h).trans ?_
        rw [mul_add];exact le_add_of_nonneg_right (by positivity)
      · have : NeZero t := ⟨ht⟩
        have hh : 2*(-t).val≤p := by rw [ZMod.val_neg_of_ne_zero]; have := ZMod.val_lt t;omega
        refine (sm (-t) (neg_ne_zero.mpr ht) hh).trans ?_
        rw [mul_add];exact le_add_of_nonneg_left (by positivity)
    have hneg : ∑ t ∈ Q, ((-t).val:ℝ)⁻¹ = ∑ t ∈ Q, (t.val:ℝ)⁻¹ := by
      apply Finset.sum_nbij' (fun t => -t) (fun t => -t)
      · intro t ht; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ht).1,mem_univ _⟩
      · intro t ht; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ht).1,mem_univ _⟩
      · simp
      · simp
      · simp
    calc
      _ ≤ ∑ t ∈ Q, (p:ℝ)/2*((t.val:ℝ)⁻¹+((-t).val:ℝ)⁻¹) :=
        sum_le_sum (fun t ht => each t (mem_erase.mp ht).1)
      _ = (p:ℝ)*(∑ t ∈ Q, (t.val:ℝ)⁻¹) := by rw [←mul_sum,sum_add_distrib,hneg];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left harmonic_freq hp0.le

  have bucket_card (p M v : ℕ) [NeZero p] :
      (univ.filter (fun h : ZMod p => M*h.val/p=v)).card =
      ((range p).filter (fun h => M*h/p=v)).card := by
    classical
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x),(mem_filter.mp hx).2⟩
    · intro x _ y _ he
      exact ZMod.val_injective _ he
    · intro x hx
      have h := mem_range.mp (mem_filter.mp hx).1
      refine ⟨(x:ZMod p),?_,ZMod.val_natCast_of_lt h⟩
      simpa [ZMod.val_natCast_of_lt h] using (mem_filter.mp hx).2






  have finite_estimate (p : ℕ) [NeZero p] (H : Finset (ZMod p)) (M v : ℕ)
      (hm : 0<M) (hv : v<M)
      (gap : ∀ t : ZMod p, 2*t.val≤p → 4*(t.val:ℝ)/(p:ℝ) ≤ ‖(1:ℂ)-ZMod.stdAddChar t‖)
      (rounding : |((((range p).filter (fun h => M*h/p=v)).card : ℕ):ℝ) - (p:ℝ)/(M:ℝ)| ≤ 1)
      (hb : ∀ t : ZMod p, t≠0 → ‖F H t‖ ≤ Real.sqrt p) :
      |(((H.filter (fun h => M*h.val/p=v)).card:ℕ):ℝ) - (H.card:ℝ)/(M:ℝ)| ≤ 22*(p:ℝ)^(11/20:ℝ) := by
    classical
    let I := univ.filter (fun h : ZMod p => M*h.val/p=v)
    obtain ⟨a,l,hp,hi⟩ := bucket_segment p M v hm hv
    have hp0 : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
    have hm0 : (0:ℝ)<M := by exact_mod_cast hm
    have hI : I=segment a l := hi
    have E := discrepancy_from_mass H I (Real.sqrt_nonneg p) hb
      (by simpa only [hI] using segment_mass a l hp gap)
    have he : |((H∩I).card:ℝ) - (H.card:ℝ)*I.card/p| ≤ Real.sqrt p*(1+Real.log p) := by
      have eq : ((H∩I).card:ℝ) - (H.card:ℝ)*I.card/p =
          ((p:ℝ)*(H∩I).card-(H.card:ℝ)*I.card)/p := by field_simp
      rw [eq,abs_div,abs_of_pos hp0,div_le_iff₀ hp0]
      linarith only [E,show Real.sqrt (p:ℝ)*((p:ℝ)*(1+Real.log p))=Real.sqrt p*(1+Real.log p)*p by ring]
    have hround : |(I.card:ℝ)-(p:ℝ)/(M:ℝ)|≤1 := by simpa [I,bucket_card] using rounding
    have hf : (H.card:ℝ)≤p := by exact_mod_cast (Finset.card_le_univ H).trans_eq (ZMod.card p)
    have hfrac : (H.card:ℝ)/p ≤ 1 := (div_le_one hp0).mpr hf
    have hround' : |(H.card:ℝ)*I.card/p-(H.card:ℝ)/M| ≤ 1 := by
      have eq : (H.card:ℝ)*I.card/p-(H.card:ℝ)/M = (H.card:ℝ)/p*((I.card:ℝ)-(p:ℝ)/M) := by
        field_simp
      rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤(H.card:ℝ)/p)]
      calc
        _ ≤ ((H.card:ℝ)/p)*1 := mul_le_mul_of_nonneg_left hround (by positivity)
        _ ≤ 1 := by simpa using hfrac
    have hi' : H.filter (fun h => M*h.val/p=v) = H∩I := by ext x; simp [I]
    rw [hi']
    have ht := abs_sub_le ((H∩I).card:ℝ) ((H.card:ℝ)*I.card/p) ((H.card:ℝ)/M)
    refine (ht.trans (add_le_add he hround')).trans ?_
    have hp1 : (1:ℝ)≤p := by exact_mod_cast NeZero.pos p
    have hε := Real.log_natCast_le_rpow_div p (show (0:ℝ)<1/20 by norm_num)
    have hsmall : 1≤(p:ℝ)^(1/20:ℝ) := Real.one_le_rpow hp1 (by norm_num)
    have hbig : 1≤(p:ℝ)^(11/20:ℝ) := Real.one_le_rpow hp1 (by norm_num)
    have hroot := Real.sqrt_nonneg (p:ℝ)
    have eq : Real.sqrt (p:ℝ)*(p:ℝ)^(1/20:ℝ)=(p:ℝ)^(11/20:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add hp0];norm_num
    have aux : 1+Real.log p ≤ 21*(p:ℝ)^(1/20:ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left aux hroot]
  refine ⟨22,by norm_num,?_⟩
  intro p hp inst H M v hM hv hb
  exact finite_estimate p H M v hM hv (fun t ht => root_gap t ht)
    (rounding p M v hp.pos hM hv) hb
end OMA.R_oeis_a048963_R1

namespace OMA.R_oeis_a048963_R1
open Filter Finset Classical
open scoped BigOperators Topology
open OMA.S_oeis_a048963

/- Kurlberg-Pomerance, Lemma 20, has exponent 0.677. Its positive lower
proportion directly implies this premise with the weaker exponent 2/3. -/
set_option maxHeartbeats 800000 in
theorem length_of_published_order_theorem
    (hk : ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop,
      n ≤ D*((range n).filter (fun i =>
        (Nat.nth Nat.Prime i : ℝ)^(2/3:ℝ) ≤
          ((orderOf (10:ZMod (Nat.nth Nat.Prime i))):ℝ))).card) : H1 := by
  let pp (n : ℕ) := Nat.nth Nat.Prime n
  let row (n : ℕ) := primeReciprocalPeriodDigits n
  let L (n : ℕ) := (concatPrefix n).length

  have prefix_succ (n : ℕ) : concatPrefix (n+1)=concatPrefix n ++ row n := by
    simp [concatPrefix, List.range_succ, row]
  have L_succ (n : ℕ) : L (n+1)=L n+(row n).length := by
    simp [L,prefix_succ]
  let period (p : ℕ) := orderOf (10 : ZMod p)

  have row_format (n : ℕ) (hexc : pp n≠2 ∧ pp n≠5) :
      row n = List.ofFn (fun j : Fin (period (pp n)) =>
        (((10^period (pp n)-1)/pp n)/10^(period (pp n)-1-j.val))%10) := by
    simp [row,primeReciprocalPeriodDigits,pp,period,hexc.1,hexc.2] at *






  have pi_at_prime (n : ℕ) : (pp n).primeCounting=n+1 := by
    have hp := Nat.prime_nth_prime n
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ,if_pos hp]
    simp [pp,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

  have index_lower (n : ℕ) (hn : 2≤n) :
      Real.log 2/400*(pp n:ℝ)^(99/100:ℝ) ≤ n := by
    let p:=pp n
    have hp := (Nat.prime_nth_prime n).one_lt
    have hp' : (1:ℝ)<p := by exact_mod_cast hp
    have h2p : (2:ℝ)≤p := by exact_mod_cast hp
    have h0 := Real.log_pos hp'
    have hl := Chebyshev.pi_ge p
    have hg := (div_le_iff₀ h0).mp hl
    have hlog : Real.log ((p:ℝ)+1) ≤ Real.log 2+Real.log p := by
      rw [←Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [show p.primeCounting=n+1 by exact pi_at_prime n] at hg
    push_cast at hg
    have he : Real.log 2*(p:ℝ)/2 ≤ ((n:ℝ)+2)*Real.log p := by
      nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (sub_nonneg.mpr h2p)]
    have he' : Real.log 2*(p:ℝ)/2 ≤ (2*n)*Real.log p := by
      exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+2≤2*n by omega)) h0.le)
    have hlog' := Real.log_natCast_le_rpow_div p (show (0:ℝ)<1/100 by norm_num)
    have hrat := mul_le_mul_of_nonneg_left hlog' (by positivity : 0≤2*(n:ℝ))
    have ep : (p:ℝ)^(99/100:ℝ)*(p:ℝ)^(1/100:ℝ)=p := by
      rw [←Real.rpow_add (by positivity)];norm_num
    have hs : (0:ℝ)<(p:ℝ)^(1/100:ℝ) := by positivity
    apply le_of_mul_le_mul_right (a:=(p:ℝ)^(1/100:ℝ)) _ hs
    change Real.log 2/400*((p:ℝ)^(99/100:ℝ)) * _ ≤ _
    nlinarith [he'.trans hrat]

  have length_sum (n : ℕ) : (L n:ℝ)= ∑ i ∈ range n, ((row i).length:ℝ) := by
    induction n with
    | zero => simp [L,concatPrefix]
    | succ n ih => rw [L_succ,Nat.cast_add,ih,sum_range_succ]







  let Good (i : ℕ) : Prop :=
    (pp i:ℝ)^(2/3:ℝ) ≤ ((orderOf (10:ZMod (pp i))):ℝ)

  /- The positive lower proportion of Lemma 20 of Kurlberg-Pomerance, with the exponent
  weakened from 0.677 to 2/3. Replacing a real proportion by a positive inverse integer is harmless. -/
  let largeOrders : Prop := ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop,
    n ≤ D*((range n).filter (Good)).card

  have order_le_length (i : ℕ) : orderOf (10:ZMod (pp i)) ≤ (row i).length := by
    by_cases e : pp i=2 ∨ pp i=5
    · have hr : row i=[0] := by simp [row,primeReciprocalPeriodDigits,pp] at *;tauto
      rw [hr];rcases e with e|e
      · rw [e,show (10:ZMod 2)=0 by decide];simp
      · have h5 : (10:ZMod 5)=0 := by decide
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        rw [e,h5,orderOf_zero];simp
    · have hh : pp i≠2 ∧ pp i≠5 := by tauto
      simp [row_format i hh,period]

  have many_large_lengths (D n : ℕ) (hD : 0<D) (hn : 4*D≤n)
      (hg : n ≤ D*((range n).filter (Good)).card) :
      (n:ℝ)/(4*D) * ((n:ℝ)/(4*D))^(2/3:ℝ) ≤ L n := by
    classical
    let G:=(range n).filter Good
    let a:=n/(2*D)
    let T:=G \ range a
    have ha : a≤n := Nat.div_le_self ..
    have hcnt : G.card ≤ a+T.card := by
      have hu : G⊆range a ∪ T := by intro i hi; by_cases h : i∈range a <;> simp [T,h,hi]
      simpa using (card_le_card hu).trans (card_union_le ..)
    have Dpos : (0:ℝ)<D := by exact_mod_cast hD
    have haub : (a:ℝ)≤(n:ℝ)/(2*D) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast (Nat.div_mul_le_self n (2*D))
    have hal : (n:ℝ)/(4*D)≤a := by
      have hr := Nat.lt_mul_div_succ n (by omega : 0<2*D)
      have hpos : 1≤a := by apply (Nat.le_div_iff_mul_le (by omega : 0<2*D)).mpr;omega
      have h0 : (n:ℝ) < 2*D*((a:ℝ)+1) := by exact_mod_cast hr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg Dpos.le (show (0:ℝ)≤(a:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hpos))]
    have ht : (n:ℝ)/(4*D) ≤ T.card := by
      apply (div_le_iff₀ (by positivity)).mpr
      have g1 : (n:ℝ) ≤ (D:ℝ)*G.card := by exact_mod_cast hg
      have g2 : (G.card:ℝ)≤(a:ℝ)+T.card := by exact_mod_cast hcnt
      have g3 := mul_le_mul_of_nonneg_left g2 Dpos.le
      have g4 := (le_div_iff₀ (by positivity : 0<2*(D:ℝ))).mp haub
      nlinarith
    have hval (i : ℕ) (hi : i∈T) : ((n:ℝ)/(4*D))^(2/3:ℝ) ≤ (row i).length := by
      have h := mem_sdiff.mp hi
      have hgood : Good i := by simpa using (mem_filter.mp h.1).2
      have ai : a ≤ i := by simpa using h.2
      have hi' : (i:ℝ)≤pp i := by exact_mod_cast (Nat.add_two_le_nth_prime i |>.trans' (Nat.le_add_right ..))
      have low : (n:ℝ)/(4*D) ≤ pp i := hal.trans ((show (a:ℝ) ≤ i by exact_mod_cast ai).trans hi')
      refine (Real.rpow_le_rpow (by positivity) low (by norm_num : (0:ℝ)≤2/3)).trans ?_
      exact hgood.trans (by exact_mod_cast order_le_length i)
    rw [length_sum]
    calc
      _ ≤ (T.card:ℝ)*((n:ℝ)/(4*D))^(2/3:ℝ) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = ∑ _i ∈ T, ((n:ℝ)/(4*D))^(2/3:ℝ) := by simp
      _ ≤ ∑ i ∈ T, ((row i).length:ℝ) := sum_le_sum hval
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset ..)) (fun _ _ _ => by positivity)







  have length_from_large_orders (hk : largeOrders) :
      ∀ᶠ n : ℕ in atTop, (pp n:ℝ)^(8/5:ℝ) ≤ L n := by
    obtain ⟨D,hD,hg⟩ := hk
    let c := Real.log 2/(1600*(D:ℝ))
    have Dpos : (0:ℝ)<D := by exact_mod_cast hD
    have hc : 0<c := by dsimp [c];positivity
    have hprime : Tendsto (fun n => (pp n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    have hpow : Tendsto (fun n => (pp n:ℝ)^(1/20:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp hprime
    have ck : 0<c^(5/3:ℝ) := by positivity
    filter_upwards [hg,eventually_ge_atTop (4*D),hpow.eventually_ge_atTop (1/c^(5/3:ℝ))] with n hn hn' hbig
    let p : ℝ := pp n
    let y := (n:ℝ)/(4*D)
    have hy : 0≤y := by dsimp [y];positivity
    have hp0 : 0<p := by dsimp [p]; exact_mod_cast (Nat.prime_nth_prime n).pos
    have hindex := index_lower n (by omega)
    have hcy : c*p^(99/100:ℝ) ≤ y := by
      dsimp [y]; apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ = Real.log 2/400*(pp n:ℝ)^(99/100:ℝ) := by dsimp [c,p]; field_simp;ring
        _ ≤ _ := hindex
    have hlow := many_large_lengths D n hD hn' hn
    have hsplit : p^(8/5:ℝ)*p^(1/20:ℝ)=p^(33/20:ℝ) := by
      rw [←Real.rpow_add hp0];norm_num
    have h99 : (p^(99/100:ℝ))^(5/3:ℝ)=p^(33/20:ℝ) := by
      rw [←Real.rpow_mul hp0.le];norm_num
    have hfinal : y^(5/3:ℝ) = y*y^(2/3:ℝ) := by
      rw [show (5/3:ℝ)=1+2/3 by norm_num,Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num),Real.rpow_one]
    have hconst := (div_le_iff₀ ck).mp hbig
    calc
      p^(8/5:ℝ) ≤ (c^(5/3:ℝ))*p^(33/20:ℝ) := by
        rw [←hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hconst (by positivity : 0≤p^(8/5:ℝ))]
      _ = (c*p^(99/100:ℝ))^(5/3:ℝ) := by rw [Real.mul_rpow hc.le (by positivity),h99]
      _ ≤ y^(5/3:ℝ) := Real.rpow_le_rpow (by positivity) hcy (by norm_num)
      _ ≤ L n := by rw [hfinal];exact hlow
  exact length_from_large_orders hk

end OMA.R_oeis_a048963_R1


namespace OMA.R_oeis_a048963_R1
open Filter Finset Classical

theorem finite_fourier_interval_estimate : H2 := interval_of_rounding residue_interval_size

/-- All remaining number-theoretic input is the positive lower proportion of
Kurlberg-Pomerance, Lemma 20. The published exponent 0.677 exceeds 2/3. -/
theorem normality_from_large_orders
    (hk : ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop,
      n ≤ D*((range n).filter (fun i =>
        (Nat.nth Nat.Prime i : ℝ)^(2/3:ℝ) ≤
          ((orderOf (10:ZMod (Nat.nth Nat.Prime i))):ℝ))).card) :
    type_of% @OMA.S_oeis_a048963.main :=
  main (length_of_published_order_theorem hk) finite_fourier_interval_estimate

end OMA.R_oeis_a048963_R1
