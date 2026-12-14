import OMAStatements.S_oeis_a081884

/-!
# Exact dyadic stopping-time laws for approximate squaring

For T(x)=x ceil(x), start at N+r/2^m with fixed odd r between 0 and 2^m.
The first hit of an integer on step j≥1 has exact natural density
choose(j+m-2,m-1) / 2^(j+m-1). Every finite-horizon event is periodic in
the starting whole part. The nonterminating set has density zero and the
sum of the survival probabilities is m+1. This identifies the mean of
the limiting distribution, without exchanging the two limits in the
catalogue conjecture.

At denominator two, b(N,1)=1+v_2(N) and the exact sum for N=1,...,X is
2X minus the number of ones in the binary expansion of X. Both catalogue
assertions at m=1 follow. For larger denominators we flag two remaining
requirements: global termination and uniform negligibility of the
untruncated excess over a high time cutoff. Their conjunction is
equivalent to the full statement.

Source: OEIS A081884, registered by @Dugongue. We credit J. C. Lagarias
and N. J. A. Sloane, Approximate Squaring, Experimental Mathematics 13
(2004), 113–128, for denominator two and the arithmetic-progression and
density results that motivate the dyadic calculation.
-/

namespace ApproximateSquare
open OMA.S_oeis_a081884

/-- Condition the integer part of x=N+r/D on N=u+D*t. -/
private def whole (D r u t : ℕ) := (u+D*t)*(u+D*t+1) + r*t + (r*(u+1))/D

private def frac (D r u : ℕ) := (r*(u+1)) % D

theorem actual_step (D r u t : ℕ) (hr : 0<r) (hD : r<D) :
    step (((u+D*t : ℕ) : ℚ) + r/D) =
      (whole D r u t : ℚ) + (frac D r u : ℚ)/D := by
  have hd : 0 < (D:ℚ) := by exact_mod_cast (show 0<D by omega)
  have c : ⌈(r:ℚ)/D⌉ = (1:ℤ) := by
    apply Int.ceil_eq_iff.mpr
    constructor
    · simpa using div_pos (by exact_mod_cast hr : (0:ℚ)<r) hd
    · norm_num only [Int.cast_one,div_le_iff₀ hd,one_mul]; exact_mod_cast hD.le
  have E := Nat.mod_add_div (r*(u+1)) D
  have e : (frac D r u : ℚ)+(D:ℚ)*((r*(u+1)/D:ℕ):ℚ)=(r:ℚ)*(u+1) := by
    unfold frac
    exact_mod_cast E
  simp only [step,Int.ceil_natCast_add,c,Int.cast_add,Int.cast_natCast,Int.cast_one]
  unfold whole
  push_cast
  field_simp
  nlinarith [e]

private theorem whole_add (D r u t k : ℕ) :
    whole D r u (t+k) = whole D r u t + k*(D*(2*u+1+D*(2*t+k))+r) := by
  unfold whole
  ring

theorem cylinder_iff (D r u b t v : ℕ) (hd : Even D) (hr : Odd r) :
    whole D r u t ≡ whole D r u v [MOD 2^b] ↔ t ≡ v [MOD 2^b] := by
  have ordered (x y : ℕ) (hxy : x≤y) :
      whole D r u x ≡ whole D r u y [MOD 2^b] ↔ x ≡ y [MOD 2^b] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hxy
    let c := D*(2*u+1+D*(2*x+k))+r
    have hc : Odd c := (hd.mul_right _).add_odd hr
    have cop : (2^b).Coprime c := hc.coprime_two_left.pow_left b
    rw [whole_add]
    change whole D r u x ≡ whole D r u x + k*c [MOD 2^b] ↔ x ≡ x+k [MOD 2^b]
    constructor
    · intro h
      have h1 : 0 ≡ k*c [MOD 2^b] := Nat.ModEq.add_left_cancel' (whole D r u x) (by simpa using h)
      have h2 : 0 ≡ k [MOD 2^b] := Nat.ModEq.cancel_right_of_coprime cop (by simpa using h1)
      simpa using h2.add_left x
    · intro h
      have h2 : 0 ≡ k [MOD 2^b] := Nat.ModEq.add_left_cancel' x (by simpa using h)
      simpa using (h2.mul_right c).add_left (whole D r u x)
  obtain h|h := le_total t v
  · exact ordered t v h
  · exact ⟨fun h' => ((ordered v t h).mp h'.symm).symm,fun h' => ((ordered v t h).mpr h'.symm).symm⟩

/-- Inside a single low-digit branch the next whole part permutes every dyadic residue class. -/
theorem branch_bijective (D r u b : ℕ) (hD : Even D) (hr : Odd r) :
    Function.Bijective (fun t : Fin (2^b) =>
      (⟨whole D r u t % 2^b,Nat.mod_lt _ (by positivity)⟩ : Fin (2^b))) := by
  apply Finite.injective_iff_bijective.mp
  intro t v eq
  have h := (cylinder_iff D r u b t v hD hr).mp (congrArg Fin.val eq)
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt v.isLt] using h)

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884

/-- The whole trajectory through depth t is insensitive, modulo integers at the
last step, to a change of the starting whole part by any multiple of D^t. -/
theorem translate_iter (D : ℕ) (hd : 0 < D) (t : ℕ) (a b : ℤ) :
    ∃ q : ℤ, (step^[t]) ((a:ℚ)/D + ((b*(D:ℤ)^t : ℤ):ℚ)) =
      (step^[t]) ((a:ℚ)/D) + (q:ℚ) := by
  induction t generalizing a b with
  | zero => exact ⟨b,by simp⟩
  | succ t ih =>
    let h : ℤ := b*(D:ℤ)^(t+1)
    let c : ℤ := ⌈(a:ℚ)/D⌉
    let b' : ℤ := b*((D:ℤ)*c + a + (D:ℤ)*h)
    have hd' : (D:ℚ) ≠ 0 := by positivity
    have base : step ((a:ℚ)/D) = ((a*c:ℤ):ℚ)/D := by
      change (a:ℚ)/D*(c:ℚ) = _
      push_cast; ring
    have first : step ((a:ℚ)/D+(h:ℚ)) = ((a*c:ℤ):ℚ)/D + ((b'*(D:ℤ)^t : ℤ):ℚ) := by
      simp only [step,Int.ceil_add_intCast]
      change ((a:ℚ)/D+h)*((c+h:ℤ):ℚ) = _
      dsimp only [b',h]
      push_cast
      field_simp
      ring
    obtain ⟨q,hq⟩ := ih (a*c) b'
    refine ⟨q,?_⟩
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,base]
    change (step^[t]) (step ((a:ℚ)/D+(h:ℚ))) = _
    rwa [first]

theorem integer_period (D : ℕ) (hd : 0 < D) (r : ℕ) (t : ℕ) (N : ℕ) :
    ((step^[t]) (((N+D^t:ℕ):ℚ) + (r:ℚ)/D)).den =
      ((step^[t]) ((N:ℚ) + (r:ℚ)/D)).den := by
  have hd' : (D:ℚ)≠0 := by positivity
  obtain ⟨q,E⟩ := translate_iter D hd t ((N:ℤ)*D+r) 1
  have z : ((((N:ℤ)*D+r:ℤ):ℚ)/D)= (N:ℚ)+(r:ℚ)/D := by push_cast; field_simp
  rw [z] at E
  have x : (((N+D^t:ℕ):ℚ)+(r:ℚ)/D) = (N:ℚ)+(r:ℚ)/D + ((1*(D:ℤ)^t:ℤ):ℚ) := by
    push_cast; ring
  rw [x,E]
  simp

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884

/-- Indicator of still having a nonintegral value after h iterations. -/
private def live (D r h N : ℕ) : ℚ := if ((step^[h]) ((N:ℚ)+(r:ℚ)/D)).den = 1 then 0 else 1

private def mean (d : ℕ) (f : ℕ → ℚ) : ℚ := (∑ x : Fin d, f x)/(d:ℚ)

theorem mean_congr {d : ℕ} {f g : ℕ → ℚ} (h : ∀ x < d, f x = g x) :
    mean d f = mean d g := by
  unfold mean
  congr 1
  exact Finset.sum_congr rfl (fun x _ => h x x.isLt)

theorem mean_blocks (d z : ℕ) (f : ℕ → ℚ) :
    mean (z*d) f = mean d (fun u => mean z (fun t => f (u+d*t))) := by
  have h := (@finProdFinEquiv z d).sum_comp (fun x : Fin (z*d) => f x)
  change ∑ x : Fin z × Fin d, f (x.2.val+d*x.1.val) = _ at h
  rw [Fintype.sum_prod_type,Finset.sum_comm] at h
  unfold mean
  rw [←h,←Finset.sum_div]
  push_cast
  ring

theorem live_period (D r h : ℕ) (hd : 0<D) : Function.Periodic (live D r h) (D^h) := by
  intro n
  unfold live
  rw [integer_period D hd]

theorem live_mod {e b : ℕ} (r h n : ℕ) (hb : e*h ≤ b) :
    live (2^e) r h (n % 2^b) = live (2^e) r h n := by
  have per := live_period (2^e) r h (by positivity)
  rw [←pow_mul] at per
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hb
  have hp : Function.Periodic (live (2^e) r h) (2^b) := by
    rw [ha,pow_add,mul_comm]
    exact per.nat_mul _
  have hh := hp.nat_mul (n/2^b) (n%2^b)
  change live (2^e) r h (n%2^b + (n/2^b)*2^b) = _ at hh
  rw [mul_comm (n/2^b),Nat.mod_add_div] at hh
  exact hh.symm

theorem mean_permuted (b : ℕ) (g f : ℕ → ℚ) (p : Fin (2^b) ≃ Fin (2^b))
    (h : ∀ t : Fin (2^b), g t = f (p t)) : mean (2^b) g = mean (2^b) f := by
  unfold mean; congr 1
  exact (Finset.sum_congr rfl (fun i _ => h i)).trans (p.sum_comp (fun j => f j.val))

theorem mean_branch {e b : ℕ} (r u h : ℕ) (he : 0<e) (hr : Odd r) (hbound : e*h ≤ b) :
    mean (2^b) (fun t => live (2^e) (frac (2^e) r u) h (whole (2^e) r u t)) =
    mean (2^b) (live (2^e) (frac (2^e) r u) h) := by
  have evenD : Even (2^e) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) he.ne'
  let p := Equiv.ofBijective _ (branch_bijective (2^e) r u b evenD hr)
  apply mean_permuted _ _ _ p
  intro t
  exact (live_mod _ _ _ hbound).symm

theorem first_block {e b : ℕ} (r h : ℕ) (he : 0<e) (hr : Odd r)
    (hpos : 0<r) (hfrac : r<2^e) (hb : e*h≤b) :
    mean (2^(b+e)) (live (2^e) r (h+1)) =
    mean (2^e) (fun u => mean (2^b) (live (2^e) (frac (2^e) r u) h)) := by
  rw [pow_add,mean_blocks]
  apply mean_congr; intro u _
  rw [←mean_branch r u h he hr hb]
  apply mean_congr; intro t _
  simp only [live, Function.iterate_succ_apply,actual_step _ _ _ _ hpos hfrac]

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884

private theorem residue_perm (e r : ℕ) (hr : Odd r) :
    Function.Bijective (fun u : Fin (2^e) => (⟨frac (2^e) r u, Nat.mod_lt _ (by positivity)⟩ : Fin (2^e))) := by
  apply Finite.injective_iff_bijective.mp
  intro u v eq
  have h : r*(u.val+1) ≡ r*(v.val+1) [MOD 2^e] := congrArg Fin.val eq
  have H := Nat.ModEq.cancel_left_of_coprime (hr.coprime_two_left.pow_left e) h
  have h' : u.val ≡ v.val [MOD 2^e] := Nat.ModEq.add_right_cancel' 1 H
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using h')

/-- Average over both the fractional numerators and starting whole parts. -/
private def mix (e h b : ℕ) := mean (2^e) fun r => mean (2^b) (live (2^e) r h)

theorem first_mix {e b : ℕ} (r h : ℕ) (he : 0<e) (hr : Odd r)
    (hpos : 0<r) (hfrac : r<2^e) (hb : e*h≤b) :
    mean (2^(b+e)) (live (2^e) r (h+1)) = mix e h b := by
  rw [first_block r h he hr hpos hfrac hb]
  let p := Equiv.ofBijective _ (residue_perm e r hr)
  exact mean_permuted e _ _ p (fun _ => rfl)

/-- Even fractional numerators describe the same rational at half the denominator. -/
theorem live_even (e r h N : ℕ) :
    live (2^(e+1)) (2*r) h N = live (2^e) r h N := by
  unfold live
  have E : ((2*r:ℕ):ℚ)/(2^(e+1):ℕ) = (r:ℚ)/(2^e:ℕ) := by
    push_cast; rw [pow_succ]; field_simp
  rw [E]

private theorem integral_iter (n : ℤ) (h : ℕ) :
    ∃ z : ℤ, (step^[h]) (n:ℚ) = z := by
  induction h generalizing n with
  | zero => exact ⟨n,rfl⟩
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    have E : step (n:ℚ) = ((n*n:ℤ):ℚ) := by simp [step]
    rw [E]; exact ih _

theorem live_zero (D h N : ℕ) : live D 0 h N = 0 := by
  obtain ⟨z,E⟩ := integral_iter (N:ℤ) h
  simp only [Int.cast_natCast] at E
  simp [live,E]

theorem mix_zero (h b : ℕ) : mix 0 h b = 0 := by simp [mix,mean,live_zero]

theorem live_start {D r : ℕ} (hr : 0<r) (hd : r<D) (N : ℕ) : live D r 0 N = 1 := by
  have hd' : D ≠ 0 := by omega
  have ne : ¬D∣r := Nat.not_dvd_of_pos_of_lt hr hd
  have E := (Rat.den_div_natCast_eq_one_iff r D hd').not.mpr ne
  simp [live,E]

theorem mix_split (e h b : ℕ) (p : ℚ)
    (hodd : ∀ r, Odd r → r<2^(e+1) → mean (2^b) (live (2^(e+1)) r h) = p) :
    mix (e+1) h b = (mix e h b+p)/2 := by
  unfold mix
  rw [pow_succ,mean_blocks]
  unfold mean
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,zero_add]
  have even (t : Fin (2^e)) : (∑ x : Fin (2^b), live (2^e*2) (2*t.val) h x) =
      ∑ x : Fin (2^b), live (2^e) t.val h x := by simp only [←pow_succ,live_even]
  simp_rw [even]
  have odd (t : Fin (2^e)) : (∑ x : Fin (2^b), live (2^e*2) (1+2*t.val) h x)/(2^b:ℕ) = p := by
    apply hodd
    · exact ⟨t,by omega⟩
    · rw [pow_succ]; have := t.isLt; omega
  simp_rw [odd]
  simp

end ApproximateSquare

namespace ApproximateSquare

private def halve (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | e+1 => (halve f e + f (e+1))/2

/-- Given exponent e, the finite-depth survival probability obeys the fair-coin recursion. -/
private def survival : ℕ → ℕ → ℚ
  | 0, e => if e=0 then 0 else 1
  | h+1, e => halve (survival h) e

private theorem mixed_from_odd (h b e : ℕ) (f : ℕ → ℚ) (hb : e*h≤b)
    (hyp : ∀ i s : ℕ, 0 < i → Odd s → s < 2^i → i*h ≤ b → mean (2^b) (live (2^i) s h) = f i) :
    mix e h b = halve f e := by
  induction e with
  | zero => exact mix_zero _ _
  | succ e ih =>
    rw [mix_split e h b (f (e+1)) (fun r hodd hr => hyp _ _ (by omega) hodd hr hb)]
    change _ = (halve f e + f (e+1))/2
    rw [ih ((Nat.mul_le_mul_right _ (by omega : e≤e+1)).trans hb)]

theorem finite_law (h e r b : ℕ) (he : 0<e) (hr : Odd r) (hfrac : r<2^e) (hb : e*h≤b) :
    mean (2^b) (live (2^e) r h) = survival h e := by
  induction h generalizing e r b with
  | zero =>
    have hp : 0<r := Nat.pos_of_ne_zero (by intro eq; subst r; simp at hr)
    simp [survival,he.ne',mean,live_start hp hfrac]
  | succ h ih =>
    have hp : 0<r := Nat.pos_of_ne_zero (by intro eq; subst r; simp at hr)
    rw [Nat.mul_succ] at hb
    have hsplit : b = (b-e)+e := by omega
    conv_lhs => rw [hsplit]
    rw [first_mix r h he hr hp hfrac (by omega),survival]
    exact mixed_from_odd h (b-e) e (survival h) (by omega) (fun i s hi hs hf hb' => ih i s (b-e) hi hs hf hb')

theorem survival_recurrence (e h : ℕ) :
    2*survival (h+1) (e+1) = survival (h+1) e + survival h (e+1) := by
  simp only [survival,halve]
  ring

end ApproximateSquare

namespace ApproximateSquare
open Filter

private theorem halve_bounds (f : ℕ → ℚ) (hf : ∀ i, 0≤f i ∧ f i≤1) (e : ℕ) :
    0≤halve f e ∧ halve f e≤1 := by
  induction e with
  | zero => simp [halve]
  | succ e ih => rw [halve]; have := hf (e+1); constructor <;> linarith

theorem law_bounds (h e : ℕ) : 0 ≤ survival h e ∧ survival h e≤1 := by
  induction h generalizing e with
  | zero => by_cases he : e=0 <;> simp [survival,he]
  | succ h ih => exact halve_bounds _ ih _

private def prob (e h : ℕ) : ℝ := (survival h e : ℝ)
private def partialMean (e H : ℕ) : ℝ := ∑ j ∈ Finset.range H, prob e j

private theorem prob_rec (e h : ℕ) :
    2*prob (e+1) (h+1) = prob e (h+1)+prob (e+1) h := by
  unfold prob
  exact_mod_cast survival_recurrence e h

private theorem prob_bounds (e h : ℕ) : 0≤prob e h ∧ prob e h≤1 := by
  constructor
  · unfold prob; exact_mod_cast (law_bounds h e).1
  · unfold prob; exact_mod_cast (law_bounds h e).2

private theorem prob_zero (h : ℕ) : prob 0 h = 0 := by cases h <;> simp [prob,survival,halve]

private theorem partial_rec (e H : ℕ) :
    partialMean (e+1) H = partialMean e H + 2 - prob e 0 + prob e H - 2*prob (e+1) H := by
  induction H with
  | zero => simp [partialMean,prob,survival]
  | succ H ih =>
    have A (i : ℕ) : partialMean i (H+1) = partialMean i H+prob i H := Finset.sum_range_succ _ _
    rw [A,A,ih]
    linarith [prob_rec e H]

private theorem partial_bounded (e H : ℕ) : partialMean e H ≤ 3*e := by
  induction e with
  | zero => simp [partialMean,prob_zero]
  | succ e ih => rw [partial_rec]; push_cast; linarith [(prob_bounds e 0).1,(prob_bounds e H).2,(prob_bounds (e+1) H).1]

theorem survival_summable (e : ℕ) : Summable (prob e) :=
  summable_of_sum_range_le (fun h => (prob_bounds e h).1) (fun H => partial_bounded e H)

theorem tail_vanishes (e : ℕ) : Tendsto (prob e) atTop (nhds 0) :=
  (survival_summable e).tendsto_atTop_zero

theorem expected_lifetime (e : ℕ) (he : 0<e) :
    Tendsto (partialMean e) atTop (nhds ((e:ℝ)+1)) := by
  have all (i : ℕ) : Tendsto (partialMean i) atTop (nhds (if i=0 then 0 else (i:ℝ)+1)) := by
    induction i with
    | zero => change Tendsto (fun H => ∑ j ∈ Finset.range H, prob 0 j) atTop _
              simpa [prob_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds 0))
    | succ i ih =>
      have lim := (((ih.add_const 2).sub_const (prob i 0)).add (tail_vanishes i)).sub ((tail_vanishes (i+1)).const_mul 2)
      have val : (if i=0 then 0 else (i:ℝ)+1)+2-prob i 0+0-2*0 = (i+1:ℕ)+1 := by
        by_cases eq : i=0 <;> simp [eq,prob,survival] <;> ring
      rw [val] at lim
      simp only [Nat.succ_ne_zero,if_false]
      exact lim.congr' (Filter.Eventually.of_forall fun h => (partial_rec i h).symm)
  simpa [he.ne'] using all e

end ApproximateSquare

namespace ApproximateSquare
open Filter

private def total (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, f k

private theorem block (f : ℕ → ℝ) (d : ℕ) (hf : Function.Periodic f d) (q r : ℕ) :
    total f (q*d+r) = q*total f d + total f r := by
  have shift (q a : ℕ) : total f (q*d+a) = total f (q*d) + total f a := by
    unfold total; rw [Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl
    intro i _
    simpa [add_comm, Nat.cast_id] using hf.nat_mul q i
  have whole (q : ℕ) : total f (q*d) = q*total f d := by
    induction q with
    | zero => simp [total]
    | succ q ih => rw [Nat.succ_mul,shift,ih]; push_cast;ring
  rw [shift,whole]

/-- Empirical frequencies of bounded periodic observables converge to their period average. -/
theorem periodic_mean {d : ℕ} (hd : 0<d) (f : ℕ → ℝ) (hf : Function.Periodic f d)
    (bound : ∀ a, 0≤f a ∧ f a≤1) :
    Tendsto (fun n => total f n/n) atTop (nhds (total f d/d)) := by
  let c := total f d/d
  have hb (n : ℕ) : 0≤total f n ∧ total f n≤n := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => (bound i).1)
    · calc
        total f n ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun i _ => (bound i).2
        _ = _ := by simp
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have cf : (d:ℝ)*c = total f d := by dsimp [c]; field_simp
  have cb : 0≤c ∧ c≤1 := ⟨div_nonneg (hb _).1 dp.le,(div_le_one dp).mpr (hb _).2⟩
  have err (n : ℕ) : |total f n-(n:ℝ)*c|≤d := by
    let r := n%d
    let q := n/d
    have hn : q*d+r=n := by dsimp [q,r]; rw [mul_comm,add_comm,Nat.mod_add_div]
    have hr : (r:ℝ)≤d := by exact_mod_cast (Nat.mod_lt n hd).le
    have f1 := block f d hf q r
    rw [hn,←cf] at f1
    have eq : (q:ℝ)*d+r=n := by exact_mod_cast hn
    have rem : total f n-(n:ℝ)*c = total f r-(r:ℝ)*c := by rw [f1,←eq]; ring
    rw [rem,abs_le]
    constructor
    · linarith [(hb r).1, mul_le_mul_of_nonneg_left cb.2 (Nat.cast_nonneg r : (0:ℝ)≤r)]
    · linarith [(hb r).2, mul_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r) cb.1]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_const_div_atTop_nhds_zero_nat (d:ℝ))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change |total f n/n-c| ≤ (d:ℝ)/n
  have eq : total f n/n-c = (total f n-(n:ℝ)*c)/n := by field_simp
  rw [eq,abs_div,abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (err n) hpos.le

theorem live_density (e r h : ℕ) (he : 0<e) (hr : Odd r) (hf : r<2^e) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, (live (2^e) r h k : ℝ))/(n:ℝ)) atTop
      (nhds (survival h e : ℝ)) := by
  let D:=2^e
  have period : Function.Periodic (fun k => (live D r h k:ℝ)) (D^h) := fun k =>
    congrArg (fun x : ℚ => (x:ℝ)) (live_period D r h (by dsimp [D]; positivity) k)
  have p := periodic_mean (d:=D^h) (by dsimp [D]; positivity) _ period (fun k => by unfold live; split <;> norm_num)
  have v := finite_law h e r (e*h) he hr hf (le_refl _)
  have av : total (fun k => (live D r h k:ℝ)) (D^h)/((D^h:ℕ):ℝ) = (survival h e:ℝ) := by
    dsimp only [total,D]
    simp only [←pow_mul]
    unfold mean at v
    rw [←Fin.sum_univ_eq_sum_range]
    exact_mod_cast v
  rwa [av] at p

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884

private def first (x : ℚ) (t : ℕ) := IsLeast {j : ℕ | ((step^[j]) x).den = 1} t

private theorem move_first {x : ℚ} {t : ℕ} (hn : x.den≠1) (ht : first (step x) t) :
    first x (t+1) := by
  constructor
  · simpa only [Set.mem_setOf_eq, Function.iterate_succ_apply] using ht.1
  · intro j hj
    cases j with
    | zero => exact False.elim (hn hj)
    | succ j =>
      have g : ((step^[j]) (step x)).den = 1 := by simpa only [Set.mem_setOf_eq, Function.iterate_succ_apply] using hj
      exact Nat.succ_le_succ (ht.2 g)

private theorem half_start (n : ℕ) : ((n:ℚ)+1/2).den ≠ 1 := by norm_num

private theorem half_step (n : ℕ) : step ((n:ℚ)+1/2) = ((n:ℚ)+1/2)*(n+1) := by
  have c : ⌈(1/2:ℚ)⌉ = (1:ℤ) := by apply Int.ceil_eq_iff.mpr; norm_num
  simp only [step,Int.ceil_natCast_add,c,Int.cast_add,Int.cast_natCast,Int.cast_one]

theorem half_first (v u : ℕ) (hu : Odd u) :
    IsLeast {j : ℕ | ((step^[j]) ((((2^v*u:ℕ):ℚ))+1/2)).den=1} (v+1) := by
  change first _ _
  induction v generalizing u with
  | zero =>
    simp only [pow_zero,one_mul]
    apply move_first (half_start u)
    obtain ⟨k,hk⟩ := hu
    have E : step ((u:ℚ)+1/2) = (( (2*k+1)*(2*k+2)+(k+1):ℕ):ℚ) := by
      rw [half_step,hk]; push_cast; ring
    rw [E]
    exact ⟨Rat.den_natCast _,fun _ _ => Nat.zero_le _⟩
  | succ v ih =>
    let n:=2^v*u
    change first _ ((v+1)+1)
    apply move_first (half_start _)
    have hodd : Odd (4*n+3) := ⟨2*n+1,by omega⟩
    have E : step ((((2^(v+1)*u:ℕ):ℚ))+1/2) = (((2^v*(u*(4*n+3)):ℕ):ℚ))+1/2 := by
      rw [half_step]; dsimp [n]; push_cast; ring
    rw [E]; exact ih _ (hu.mul hodd)

theorem terminates_half (n : ℕ) (hn : 0<n) :
    ∃ t : ℕ, ((step^[t]) ((n:ℚ)+1/(2:ℚ)^1)).den=1 := by
  obtain ⟨v,u,hu,E⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [E,pow_one]
  exact ⟨_,(half_first v u hu).1⟩

theorem time_half (v u : ℕ) (hu : Odd u) : b (2^v*u) 1 = v+1 := by
  simpa only [b,pow_one] using (half_first v u hu).csInf_eq

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884 Filter

theorem time_factor (k : ℕ) (hk : 0<k) : b k 1 = k.factorization 2 + 1 := by
  obtain ⟨v,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have h0 : u≠0 := by intro eq; subst u; simp at hu
  have h2 : ¬2∣u := fun d => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr d)
  rw [time_half _ _ hu,Nat.factorization_mul (by positivity) h0,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd h2,add_zero]

theorem half_total (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, b k 1) + (Nat.digits 2 n).sum = 2*n := by
  have F (j : ℕ) : (∑ k ∈ Finset.Icc 1 j, b k 1) = j + j.factorial.factorization 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1≤j+1),ih,time_factor _ (by omega),Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_pos j).ne',Finsupp.add_apply]
      omega
  have S := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  simp only [Nat.reduceSubDiff,one_mul] at S
  rw [F]
  have := Nat.digit_sum_le 2 n
  omega

private theorem weight_small : Tendsto (fun n : ℕ => ((Nat.digits 2 n).sum:ℝ)/n) atTop (nhds 0) := by
  have bound (n : ℕ) (hn : n≠0) : ((Nat.digits 2 n).sum:ℝ) ≤ Real.logb 2 n + 1 := by
    have seq (L : List ℕ) (h : ∀ x ∈ L, x<2) : L.sum ≤ L.length := by
      induction L with
      | nil => simp
      | cons x xs ih =>
        have hx := h x (by simp)
        have ht := ih (fun y hy => h y (by simp [hy]))
        simp only [List.sum_cons,List.length_cons]; omega
    have h := seq (Nat.digits 2 n) (fun x hx => Nat.digits_lt_base (by decide) hx)
    rw [Nat.length_digits 2 n (by decide) hn] at h
    have g : ((Nat.digits 2 n).sum:ℝ) ≤ (Nat.log 2 n:ℝ)+1 := by exact_mod_cast h
    exact g.trans (by simpa [add_comm] using add_le_add_right (Real.natLog_le_logb n 2) 1)
  have small : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)/(n:ℝ)) atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b:=2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have L := small.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  simp only [add_zero] at L
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ L
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [←add_div]
  exact div_le_div_of_nonneg_right (bound n (by omega)) (Nat.cast_nonneg _)

theorem half_average :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (b k 1:ℝ))/(((1+1:ℕ):ℝ)*n)) atTop (nhds 1) := by
  have lim := (tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ))).sub (weight_small.div_const 2)
  simp only [zero_div,sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (n:ℝ)≠0 := by positivity
  have H : (∑ k ∈ Finset.Icc 1 n, (b k 1:ℝ)) + ((Nat.digits 2 n).sum:ℝ) = 2*n := by exact_mod_cast half_total n
  change 1 - ((Nat.digits 2 n).sum:ℝ)/n/2 = _
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
  field_simp
  linarith

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884 Filter

private def initial (e k : ℕ) : ℚ := (k:ℚ)+1/(2:ℚ)^e

private def reaches (e k : ℕ) : Prop := ∃ t : ℕ, ((step^[t]) (initial e k)).den=1

private theorem persistent {x : ℚ} (hx : x.den=1) (d : ℕ) : ((step^[d]) x).den=1 := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    let y := (step^[d]) x
    have hy : ((y.num:ℤ):ℚ) = y := (Rat.den_eq_one_iff y).mp ih
    change (step y).den = 1
    rw [←hy]
    have E (z : ℤ) : step (z:ℚ) = ((z*z:ℤ):ℚ) := by simp [step]
    rw [E]; exact Rat.den_intCast _

theorem first_hit_iff (e k t : ℕ) (hr : reaches e k) :
    ((step^[t]) (initial e k)).den=1 ↔ b k e ≤ t := by
  let S : Set ℕ := {j | ((step^[j]) (initial e k)).den=1}
  have least : IsLeast S (b k e) := Nat.sInf_mem (s:=S) hr |> fun hf => ⟨hf, fun _ h => Nat.sInf_le h⟩
  constructor
  · exact fun h => least.2 h
  · intro le
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    rw [hd,Nat.add_comm,Function.iterate_add_apply]
    exact persistent least.1 d

theorem cap_sum (e k H : ℕ) (hr : reaches e k) :
    ∑ h ∈ Finset.range H, (live (2^e) 1 h k:ℝ) = (min (b k e) H:ℕ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ,ih]
    have E : live (2^e) 1 H k = if b k e≤H then 0 else 1 := by
      simp only [live,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      change (if ((step^[H]) (initial e k)).den=1 then _ else _) = _
      simp only [first_hit_iff e k H hr]
    rw [E]
    by_cases le : b k e≤H
    · simp [le,Nat.min_eq_left le,Nat.min_eq_left (by omega : b k e≤H+1)]
    · simp [le,Nat.min_eq_right (by omega : H≤b k e),Nat.min_eq_right (by omega : H+1≤b k e)]

private theorem one_based (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = (∑ k ∈ Finset.range n, f k)+f n-f 0 := by
  rw [←Finset.Ico_succ_right_eq_Icc]
  change (∑ k ∈ Finset.Ico 1 (n+1), f k) = _
  rw [Finset.sum_Ico_eq_sub _ (by omega : 1≤n+1),Finset.sum_range_succ]
  simp

private theorem one_density (e h : ℕ) (he : 0<e) :
    Tendsto (fun n => (∑ k ∈ Finset.Icc 1 n,(live (2^e) 1 h k:ℝ))/(n:ℝ)) atTop (nhds (prob e h)) := by
  let f := fun k : ℕ => (live (2^e) 1 h k : ℝ)
  have bound (n : ℕ) : 0≤f n ∧ f n≤1 := by dsimp [f,live]; split <;> norm_num
  have small : Tendsto (fun n => f n/(n:ℝ)) atTop (nhds 0) :=
    squeeze_zero (fun n => div_nonneg (bound n).1 (Nat.cast_nonneg n))
      (fun n => div_le_div_of_nonneg_right (bound n).2 (Nat.cast_nonneg n)) (tendsto_const_div_atTop_nhds_zero_nat 1)
  have E := ((live_density e 1 h he (by decide)
    (Nat.one_lt_pow (by omega) (by decide))).add small).sub (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  simp only [add_zero,sub_zero] at E
  apply E.congr'
  filter_upwards with n
  rw [one_based]
  dsimp [f]
  ring

theorem capped_mean (e H : ℕ) (he : 0<e) (hr : ∀ k, 0<k → reaches e k) :
    Tendsto (fun n => (∑ k ∈ Finset.Icc 1 n, ((min (b k e) H : ℕ):ℝ))/(n:ℝ)) atTop
      (nhds (partialMean e H)) := by
  have lim := tendsto_finsetSum (Finset.range H) (fun h _ => one_density e h he)
  apply lim.congr'
  filter_upwards with n
  simp only [←Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact cap_sum e k H (hr k (Finset.mem_Icc.mp hk).1)

end ApproximateSquare

namespace ApproximateSquare

/-- Probability that the first hit occurs on step h+1 (e+1 is the denominator exponent). -/
private def mass (e h : ℕ) : ℚ := survival h (e+1)-survival (h+1) (e+1)

private theorem at_zero (h : ℕ) : survival h 0=0 := by cases h <;> rfl

private theorem mass_axis (h : ℕ) : mass 0 h = 1/2^(h+1) := by
  induction h with
  | zero => norm_num [mass,survival,halve]
  | succ h ih =>
    unfold mass at *
    have a := survival_recurrence 0 h
    have b := survival_recurrence 0 (h+1)
    rw [at_zero] at a b
    rw [pow_succ]
    rw [div_mul_eq_div_div]
    linarith

private theorem mass_first (e : ℕ) : mass e 0 = 1/2^(e+1) := by
  induction e with
  | zero => exact mass_axis 0
  | succ e ih =>
    have z (j : ℕ) : survival 0 (j+1)=1 := by simp [survival]
    unfold mass at *
    rw [z] at ih ⊢
    have a := survival_recurrence (e+1) 0
    rw [z] at a
    rw [pow_succ,div_mul_eq_div_div]
    linarith

theorem first_hit_binomial (e h : ℕ) : mass e h = (Nat.choose (h+e) e:ℚ)/2^(h+e+1) := by
  induction h generalizing e with
  | zero => simpa using mass_first e
  | succ h outer =>
    induction e with
    | zero => simpa using mass_axis (h+1)
    | succ e inner =>
      have a := survival_recurrence (e+1) h
      have b := survival_recurrence (e+1) (h+1)
      have layer : 2*mass (e+1) (h+1)=mass e (h+1)+mass (e+1) h := by unfold mass;linarith
      have pas := Nat.choose_succ_succ (h+e+1) e
      rw [inner,outer,show h+1+e=h+e+1 by omega,show h+(e+1)=h+e+1 by omega] at layer
      rw [show h+1+(e+1)=h+e+1+1 by omega,pas,Nat.cast_add,pow_succ (2:ℚ) (h+e+1+1),div_mul_eq_div_div,add_div]
      linarith

end ApproximateSquare

namespace ApproximateSquare
open OMA.S_oeis_a081884 Filter

private theorem natural_stays_integer {x : ℚ} (hi : x.den=1) : (step x).den=1 := by
  have hy := (Rat.den_eq_one_iff x).mp hi
  rw [←hy]
  have eq (z : ℤ) : step (z:ℚ)=((z*z:ℤ):ℚ) := by simp [step]
  rw [eq]
  exact Rat.den_intCast _

/-- Unconditional natural density of first hitting on step h+1, at every fixed odd numerator. -/
theorem exact_hit_density (e h r : ℕ) (hr : Odd r) (hf : r<2^(e+1)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      if let x := (k:ℚ)+(r:ℚ)/2^(e+1)
         ((step^[h]) x).den≠1 ∧ ((step^[h+1]) x).den=1 then (1:ℝ) else 0)/(n:ℝ))
      atTop (nhds ((Nat.choose (h+e) e:ℝ)/2^(h+e+1))) := by
  have eq (k : ℕ) : (live (2^(e+1)) r h k:ℝ)-(live (2^(e+1)) r (h+1) k:ℝ) =
      (if let x:ℚ := k+(r:ℚ)/2^(e+1)
          ((step^[h]) x).den≠1 ∧ ((step^[h+1]) x).den=1 then (1:ℝ) else 0) := by
    let x:ℚ := k+(r:ℚ)/2^(e+1)
    have E : (step^[h+1]) x = step ((step^[h]) x) := Function.iterate_succ_apply' _ _ _
    unfold live
    push_cast
    by_cases a : ((step^[h]) x).den=1
    · have b : ((step^[h+1]) x).den=1 := E ▸ natural_stays_integer a
      dsimp only [x] at a b
      simp only [ne_eq,a,b,not_true_eq_false,not_false_eq_true,false_and,true_and,and_self,if_true,if_false,Rat.cast_zero,Rat.cast_one,sub_zero,sub_self] <;> norm_num
    · by_cases b : ((step^[h+1]) x).den=1 <;> dsimp only [x] at a b <;> simp only [ne_eq,a,b,not_true_eq_false,not_false_eq_true,false_and,true_and,and_self,if_true,if_false,Rat.cast_zero,Rat.cast_one,sub_zero,sub_self] <;> norm_num
  have L := (live_density (e+1) r h (by omega) hr hf).sub (live_density (e+1) r (h+1) (by omega) hr hf)
  have value : (survival h (e+1):ℝ)-(survival (h+1) (e+1):ℝ) = (Nat.choose (h+e) e:ℝ)/2^(h+e+1) := by
    have B := congrArg (fun q : ℚ => (q:ℝ)) (first_hit_binomial e h)
    simpa [mass] using B
  rw [value] at L
  apply L.congr'
  filter_upwards with n
  dsimp only
  rw [←sub_div,←Finset.sum_sub_distrib]
  simp_rw [eq]

/-- The starts of nonterminating trajectories have natural density zero without a termination assumption. -/
theorem exceptional_density (e r : ℕ) (he : 0<e) (hr : Odd r) (hf : r<2^e) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, @ite ℝ
      (∀ t : ℕ, ((step^[t]) ((k:ℚ)+(r:ℚ)/2^e)).den≠1) (Classical.propDecidable _) 1 0)/(n:ℝ)) atTop (nhds 0) := by
  classical
  let g : ℕ → ℝ := fun k => if ∀ t : ℕ, ((step^[t]) ((k:ℚ)+(r:ℚ)/2^e)).den≠1 then 1 else 0
  have upper (h n : ℕ) : (∑ k ∈ Finset.range n, g k)/(n:ℝ) ≤
      (∑ k ∈ Finset.range n, (live (2^e) r h k:ℝ))/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro k _
    dsimp only [g]
    split
    next fail =>
      have H := fail h
      simp [live,H]
    next _ =>
      unfold live; split <;> norm_num
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨h,hh⟩ := ((tendsto_order.mp (tail_vanishes e)).2 ε ep).exists
  have hε : (survival h e:ℝ) < ε := hh
  filter_upwards [(tendsto_order.mp (live_density e r h he hr hf)).2 ε hε] with n hn
  change dist ((∑ k ∈ Finset.range n,g k)/(n:ℝ)) 0 < ε
  have nonneg (k : ℕ) : 0 ≤ g k := by dsimp [g];split <;> norm_num
  rw [Real.dist_0_eq_abs,abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun k _ => nonneg k)) (Nat.cast_nonneg _))]
  exact (upper h n).trans_lt hn

end ApproximateSquare

namespace OMA.R_oeis_a081884_R1
open OMA.S_oeis_a081884 ApproximateSquare Filter

private noncomputable def raw (m n : ℕ) : ℝ := (∑ k ∈ Finset.Icc 1 n, (b k m:ℝ))/n
private noncomputable def cap (m H n : ℕ) : ℝ := (∑ k ∈ Finset.Icc 1 n, ((min (b k m) H:ℕ):ℝ))/n
private noncomputable def excess (m H n : ℕ) : ℝ := (∑ k ∈ Finset.Icc 1 n, ((b k m-H:ℕ):ℝ))/n

private theorem decomp (m H n : ℕ) : raw m n = cap m H n + excess m H n := by
  unfold raw cap excess
  rw [←add_div,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact_mod_cast (show b k m = min (b k m) H + (b k m-H) by omega)

private theorem parallel_limit (m : ℕ) :
    Tendsto (raw m) atTop (nhds ((m:ℝ)+1)) ↔
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,(b k m:ℝ))/(((m+1:ℕ):ℝ)*n)) atTop (nhds 1) := by
  have pos : (m:ℝ)+1≠0 := by positivity
  constructor
  · intro lim
    have L := lim.div_const ((m:ℝ)+1)
    rw [div_self pos] at L
    exact L.congr' (Eventually.of_forall (fun n => by dsimp [raw]; push_cast; rw [div_div,mul_comm (n:ℝ)]))
  · intro lim
    have L := lim.mul_const ((m:ℝ)+1)
    rw [one_mul] at L
    apply L.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [raw]; push_cast
    have nz : (n:ℝ)≠0 := by positivity
    field_simp

/-- Does each starting point with denominator at least four reach an integer? -/
def H1 : Prop := ∀ m k : ℕ, 2 ≤ m → 1 ≤ k → ∃ t : ℕ,
  ((step^[t]) ((k:ℚ)+1/(2:ℚ)^m)).den=1

/-- The average number of steps beyond a high cutoff becomes arbitrarily small. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
  (∑ k ∈ Finset.Icc 1 n, ((b k m-H:ℕ):ℝ))/(n:ℝ) ≤ ε

theorem necessary (claim : type_of% @OMA.S_oeis_a081884.main) : H1 ∧ H2 := by
  refine ⟨fun m k hm hk => (claim m (by omega)).1 k hk,?_⟩
  intro m hm ε hε
  have src := claim m (by omega)
  have rawlim := (parallel_limit m).mpr src.2
  have hcap := expected_lifetime m (by omega)
  have below := (tendsto_order.mp hcap).1 ((m:ℝ)+1-ε) (by linarith)
  filter_upwards [below] with H hH
  have caplim := capped_mean m H (by omega) src.1
  have limit := rawlim.sub caplim
  have h := (tendsto_order.mp limit).2 ε (by linarith)
  filter_upwards [h] with n hn
  change raw m n - cap m H n < ε at hn
  change excess m H n ≤ ε
  linarith [decomp m H n]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081884.main := by
  intro h1 h2 m hm
  by_cases one : m=1
  · subst m; exact ⟨terminates_half,half_average⟩
  have two : 2 ≤ m := by omega
  have hit := fun k hk => h1 m k two hk
  refine ⟨hit,(parallel_limit m).mp ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have pos : 0<ε/3 := by linarith
  have nearby := Metric.tendsto_nhds.mp (expected_lifetime m (by omega)) (ε/3) pos
  obtain ⟨H,discard,close⟩ := ((h2 m two (ε/3) pos).and nearby).exists
  have caplim := Metric.tendsto_nhds.mp (capped_mean m H (by omega) hit) (ε/3) pos
  filter_upwards [discard,caplim] with n small tight
  change excess m H n ≤ ε/3 at small
  change dist (cap m H n) (partialMean m H) < ε/3 at tight
  rw [Real.dist_eq,abs_lt] at close tight ⊢
  have nonneg : 0≤excess m H n := by unfold excess; positivity
  constructor <;> linarith [decomp m H n]

end OMA.R_oeis_a081884_R1
