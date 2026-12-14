import OMAStatements.S_mo_326148

/-!
# Mixing promises for word counts

The finite average of the total deficit is total variation. Counting endpoints
with a prescribed deficit gives both upper and lower bounds on their fraction.
Uniformly sampled words of length up to n mix the exact-length laws with
weights proportional to the number of words. On the complete Cayley graph
the word counts satisfy a two-term recursion, giving exact finite-time formulas.
For a positive transition block, removing one word per endpoint leaves a
nonnegative remainder and yields a geometric contraction.
-/

open Filter
open scoped BigOperators Classical Topology
noncomputable section
open OMA.S_mo_326148
namespace CayleyMix

section


theorem mean_const {G : Type*} [Fintype G] [Nonempty G] (a : ℝ) :
    mean (fun _ : G => a) = a := by
  simp [mean,nsmul_eq_mul,mul_div_cancel_left₀,_root_.ne_of_gt Fintype.card_pos]

theorem mean_add {G : Type*} [Fintype G] (f g : G → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

theorem mean_sub {G : Type*} [Fintype G] (f g : G → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_mul {G : Type*} [Fintype G] (c : ℝ) (f : G → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  simp [mean,← Finset.mul_sum,mul_div_assoc]

theorem mean_le {G : Type*} [Fintype G] {f g : G → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem fraction_bounds {G : Type*} [Fintype G] [Nonempty G] (P : G → Prop) :
    0 ≤ fraction P ∧ fraction P ≤ 1 := by
  constructor
  · rw [← mean_const (G:=G) 0]
    exact mean_le (fun x => by change 0 ≤ if P x then _ else _; split <;> norm_num)
  · rw [← mean_const (G:=G) 1]
    exact mean_le (fun x => by change (if P x then _ else _) ≤ 1; split <;> norm_num)

theorem tv_deficit {G : Type*} [Fintype G] [Nonempty G] {r : G → ℝ} (h : mean r = 1) :
    variation r = mean (fun x => max (1-r x) 0) := by
  have id (x : G) : |r x-1| = (r x - 1) + 2 * max (1-r x) 0 := by
    rcases le_total (r x) 1 with le|le
    · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]; ring
  simp only [variation,id,mean_add,mean_sub,mean_const,mean_mul,h]; ring

theorem promises {G : Type*} [Fintype G] [Nonempty G] {r : G → ℝ} (hr : ∀ g, 0 ≤ r g)
    (hm : mean r = 1) {η : ℝ} (hη : 0 < η) (hu : η < 1) :
    η * bad r η ≤ 2 * variation r ∧ η * low r η ≤ variation r ∧
    variation r ≤ η + (1-η) * low r η := by
  constructor
  · unfold bad fraction variation
    rw [← mean_mul]
    have h : mean (fun x => η * (if η ≤ |r x - 1| then 1 else 0)) ≤
        mean (fun x => |r x - 1|) := by
      apply mean_le
      intro x
      split_ifs with k <;> simp_all [abs_nonneg]
    linarith
  rw [tv_deficit hm]
  unfold low fraction
  constructor
  · rw [← mean_mul]
    apply mean_le
    intro x
    split_ifs with k
    · simp only [mul_one]; exact le_max_of_le_left (by linarith)
    · simp
  · rw [← mean_mul]
    conv_rhs => lhs; rw [← mean_const (G:=G) η]
    rw [← mean_add]
    apply mean_le
    intro x
    split_ifs with k <;> simp only [mul_one,mul_zero] <;> apply max_le <;> linarith [hr x]

end

section


theorem total_words {G : Type*} [Fintype G] [Group G] (S : Finset G) (n : ℕ) :
    ∑ g : G, words S n g = S.card^n := by
  simp only [words,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem total_through {G : Type*} [Fintype G] [Group G] (S : Finset G) (n : ℕ) :
    ∑ g : G, through S n g = volume S.card n := by
  simp only [through,volume]
  rw [Finset.sum_comm]
  simp [total_words]

theorem volume_pos (d n : ℕ) : 0 < volume d n := by
  have h := Finset.single_le_sum (f:=fun t => d^t) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  change 1 ≤ volume d n
  simpa [volume] using h

theorem exact_mean {G : Type*} [Fintype G] [Group G] (S : Finset G) (h : S.Nonempty) (n : ℕ) :
    mean (exactDensity S n) = 1 := by
  have card : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pos : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp only [mean,exactDensity,← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,total_words,
    Nat.cast_pow]
  field_simp

theorem through_mean {G : Type*} [Fintype G] [Group G] (S : Finset G) (n : ℕ) :
    mean (throughDensity S n) = 1 := by
  have card : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pos : (volume S.card n : ℝ) ≠ 0 := by exact_mod_cast (volume_pos S.card n).ne'
  simp only [mean,throughDensity,← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,total_through]
  field_simp

theorem words_zero {G : Type*} [Group G] (S : Finset G) (g : G) :
    words S 0 g = if g=1 then 1 else 0 := by
  by_cases h : g = 1 <;> simp [words,endpoint,h,eq_comm]

theorem words_succ {G : Type*} [Group G] (S : Finset G) (n : ℕ) (g : G) :
    words S (n+1) g = ∑ s : ↥S, words S n (s.val⁻¹ * g) := by
  let test (w : Fin (n+1) → ↥S) : ℕ := if endpoint S (n+1) w = g then 1 else 0
  have eq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ↥S)) test
  simp only [words,Finset.card_filter]
  change ∑ w, test w = _
  rw [← eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro w _
  simp [test,Fin.consEquiv,endpoint,eq_inv_mul_iff_mul_eq]

end

section


theorem mean_sum {G I : Type*} [Fintype G] (s : Finset I) (r : I → G → ℝ) :
    mean (fun g => ∑ i ∈ s, r i g) = ∑ i ∈ s, mean (r i) := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem mean_perm {G H : Type*} [Fintype G] [Fintype H] (e : G ≃ H) (f : H → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  simp only [mean,Equiv.sum_comp e f,Fintype.card_congr e]

theorem variation_le_one {G : Type*} [Fintype G] [Nonempty G] {r : G → ℝ}
    (hr : ∀g,0≤r g) (hm : mean r=1) : variation r ≤ 1 := by
  rw [tv_deficit hm]
  conv_rhs => rw [← mean_const (G:=G) 1]
  apply mean_le
  intro x
  exact max_le (by linarith [hr x]) zero_le_one

theorem mix_bound {G I : Type*} [Fintype G] (s : Finset I) (w : I → ℝ)
    (r : I → G → ℝ) (hw : ∀ i ∈ s, 0≤w i) (hw1 : ∑ i ∈ s,w i = 1) :
    variation (fun x => ∑ i ∈ s,w i * r i x) ≤ ∑ i ∈ s,w i * variation (r i) := by
  have point (x : G) : |(∑ i ∈ s, w i * r i x)-1| ≤ ∑ i ∈ s,w i * |r i x-1| := by
    have id : (∑ i ∈ s, w i * r i x)-1 = ∑ i ∈ s,w i * (r i x - 1) := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hw1]
    rw [id]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_mul,abs_of_nonneg (hw i hi)]
  unfold variation
  have av := mean_le point
  rw [mean_sum] at av
  simp_rw [mean_mul] at av
  calc
    _ ≤ (∑ i ∈ s,w i * mean (fun x => |r i x-1|))/2 := by linarith
    _ = _ := by simp [Finset.sum_div,mul_div_assoc]

theorem through_mix {G : Type*} [Fintype G] [Group G] (S : Finset G) (hs : S.Nonempty)
    (n : ℕ) (g : G) :
    throughDensity S n g = ∑ i ∈ Finset.range (n+1),
      ((S.card : ℝ)^i / volume S.card n) * exactDensity S i g := by
  have pos : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have vol : (volume S.card n : ℝ) ≠ 0 := by exact_mod_cast (volume_pos S.card n).ne'
  simp only [throughDensity,through,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,exactDensity]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem through_bound {G : Type*} [Fintype G] [Group G] (S : Finset G) (hs : S.Nonempty)
    (n : ℕ) : variation (throughDensity S n) ≤ ∑ i ∈ Finset.range (n+1),
      ((S.card : ℝ)^i / volume S.card n) * variation (exactDensity S i) := by
  rw [show throughDensity S n = _ from funext (through_mix S hs n)]
  apply mix_bound
  · exact fun i _ => by positivity
  · simp only [← Finset.sum_div,volume,Nat.cast_sum,Nat.cast_pow]
    apply div_self
    exact_mod_cast (volume_pos S.card n).ne'

theorem through_late {G : Type*} [Fintype G] [Group G] (S : Finset G) (hs : S.Nonempty)
    {m n : ℕ} {ε : ℝ} (he : 0≤ε) (late : ∀ t, m≤t → variation (exactDensity S t)≤ε) :
    variation (throughDensity S n) ≤ ε + (∑ i ∈ Finset.range m, (S.card : ℝ)^i) / volume S.card n := by
  let w (i : ℕ) := (S.card : ℝ)^i / volume S.card n
  have wp (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have w1 : ∑ i ∈ Finset.range (n+1),w i = 1 := by
    simp only [w,← Finset.sum_div,volume,Nat.cast_sum,Nat.cast_pow]
    exact div_self (by exact_mod_cast (volume_pos S.card n).ne')
  apply (through_bound S hs n).trans
  calc
    ∑ i ∈ Finset.range (n+1), w i * variation (exactDensity S i)
      ≤ ∑ i ∈ Finset.range (n+1), (w i * ε + (if i < m then w i else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i < m
        · rw [if_pos h]
          have v := variation_le_one (r:=exactDensity S i) (fun x => by unfold exactDensity; positivity) (exact_mean S hs i)
          nlinarith [mul_le_mul_of_nonneg_left v (wp i),mul_nonneg (wp i) he]
        · rw [if_neg h,add_zero]
          exact mul_le_mul_of_nonneg_left (late i (by omega)) (wp i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,w1,one_mul]
      apply add_le_add_right
      rw [← Finset.sum_filter,Finset.sum_div]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · exact fun i _ _ => wp i

end

section


theorem density_succ {G : Type*} [Fintype G] [Group G] (S : Finset G) (h : S.Nonempty)
    (n : ℕ) (g : G) : exactDensity S (n+1) g =
    ∑ s : ↥S, (1/(S.card:ℝ)) * exactDensity S n (s.val⁻¹*g) := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp only [exactDensity,words_succ,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,pow_succ]
  apply Finset.sum_congr rfl
  intro s _
  field_simp

theorem tv_antitone {G : Type*} [Fintype G] [Group G] (S : Finset G) (h : S.Nonempty) :
    Antitone (fun n => variation (exactDensity S n)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  have hw : (∑ _ : ↥S, (1/(S.card:ℝ))) = 1 := by simp [nsmul_eq_mul,hc]
  have bound := mix_bound (Finset.univ : Finset ↥S) (fun _ => 1/(S.card:ℝ))
    (fun s x => exactDensity S n (s.val⁻¹*x)) (fun _ _ => by positivity) hw
  have eq (s : ↥S) : variation (fun x => exactDensity S n (s.val⁻¹*x)) =
      variation (exactDensity S n) := by
    unfold variation
    exact congrArg (fun a : ℝ => a/2) (mean_perm (Equiv.mulLeft s.val⁻¹) (fun x => |exactDensity S n x - 1|))
  simp only [eq,← Finset.sum_mul,hw,one_mul] at bound
  simpa only [← density_succ S h] using bound

theorem post_mix {G : Type*} [Fintype G] [Group G] (S : Finset G) (h : S.Nonempty)
    {m n : ℕ} {ε η : ℝ} (mix : mixesAt S ε m) (hmn : m≤n) (hp : 0 < η) (hu : η < 1) :
    η * bad (exactDensity S n) η ≤ 2*ε ∧
    η * bad (throughDensity S n) η ≤ 2*(ε +
      (∑ i ∈ Finset.range m,(S.card:ℝ)^i) / volume S.card n) := by
  have late (t : ℕ) (ht : m≤t) : variation (exactDensity S t)≤ε :=
    (tv_antitone S h ht).trans mix.1
  have he : 0≤ε := le_trans (by unfold variation mean; positivity) mix.1
  constructor
  · exact (promises (fun g => by unfold exactDensity; positivity) (exact_mean S h n) hp hu).1.trans
      (by linarith [late n hmn])
  · exact (promises (fun g => by unfold throughDensity; positivity) (through_mean S n) hp hu).1.trans
      (by linarith [through_late S h he late (n:=n)])

end

section


theorem card_group : Fintype.card C19 = 19 := ZMod.card 19

theorem card_moves : allMoves.card = 18 := by simp [allMoves,Finset.card_erase_of_mem,card_group]

theorem complete_step (n : ℕ) (g : C19) :
    words allMoves (n+1) g + words allMoves n g = 18^n := by
  rw [words_succ]
  have hv : ∑ s : ↥allMoves, words allMoves n (s.val⁻¹*g) =
      ∑ s ∈ Finset.univ.erase (1:C19), words allMoves n (s⁻¹*g) := Finset.sum_coe_sort allMoves (fun s : C19 => words allMoves n (s⁻¹*g))
  rw [hv]
  let f (s : C19) := words allMoves n (s⁻¹*g)
  have undo := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ (1:C19))
  have changeVar := Equiv.sum_comp ((Equiv.inv C19).trans (Equiv.mulRight g)) (words allMoves n)
  calc
    _ = ∑ s : C19, f s := by simpa only [f,inv_one,one_mul] using undo
    _ = ∑ x : C19, words allMoves n x := changeVar
    _ = _ := by rw [total_words,card_moves]

theorem complete_formula (n : ℕ) (g : C19) :
    19 * (words allMoves n g : ℝ) = (18:ℝ)^n + (-1:ℝ)^n * ((if g=1 then 19 else 0)-1) := by
  induction n with
  | zero => rw [words_zero]; split_ifs <;> norm_num
  | succ n ih =>
    have step : (words allMoves (n+1) g : ℝ) + words allMoves n g = (18:ℝ)^n := by
      exact_mod_cast complete_step n g
    rw [pow_succ,pow_succ]; nlinarith

theorem density_formula (n : ℕ) (g : C19) :
    exactDensity allMoves n g = 1 + (-(1/18 : ℝ))^n * ((if g=1 then 19 else 0)-1) := by
  unfold exactDensity
  rw [card_group,card_moves]
  push_cast
  rw [complete_formula]
  have e : -(1/18:ℝ) = (-1:ℝ)/18 := by norm_num
  rw [e,div_pow]
  field_simp

theorem complete_tv (n : ℕ) :
    variation (exactDensity allMoves n) = (18/19 : ℝ) * (1/18 : ℝ)^n := by
  let k := (1/18 : ℝ)^n
  have ab (g : C19) : |exactDensity allMoves n g - 1| =
      k + (if g=1 then 17*k else 0) := by
    rw [density_formula]
    simp only [add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : 0≤(1/18:ℝ))]
    by_cases e : g=1 <;> simp [e,k] <;> ring
  simp only [variation,mean,ab,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    card_group,Finset.sum_ite_eq',Finset.mem_univ,if_true,nsmul_eq_mul]
  dsimp [k]; ring

end

section


theorem late_limit {G : ℕ → Type*} [∀j,Fintype (G j)] [∀j,Nonempty (G j)]
    (r : (j : ℕ) → G j → ℝ) (hr : ∀j x,0≤r j x) (hm : ∀j,mean (r j)=1)
    {η : ℝ} (hη : 0 < η) (hu : η < 1) (h : Tendsto (fun j => variation (r j)) atTop (𝓝 0)) :
    Tendsto (fun j => bad (r j) η) atTop (𝓝 0) := by
  have top : Tendsto (fun j => 2 * variation (r j) / η) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul h).div_const η
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
  · intro j; exact (fraction_bounds _).1
  · intro j
    apply (le_div_iff₀ hη).2
    linarith [(promises (hr j) (hm j) hη hu).1]

theorem early_limit {G : ℕ → Type*} [∀j,Fintype (G j)] [∀j,Nonempty (G j)]
    (r : (j : ℕ) → G j → ℝ) (hr : ∀j x,0≤r j x) (hm : ∀j,mean (r j)=1)
    {η : ℝ} (hη : 0 < η) (hu : η < 1) (h : Tendsto (fun j => variation (r j)) atTop (𝓝 1)) :
    Tendsto (fun j => low (r j) η) atTop (𝓝 1) := by
  have hp : 0 < 1-η := by linarith
  have base : Tendsto (fun j => (variation (r j)-η)/(1-η)) atTop (𝓝 1) := by
    simpa only [div_self hp.ne'] using ((h.sub_const η).div_const (1-η))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le base tendsto_const_nhds
  · intro j
    apply (div_le_iff₀ hp).2
    linarith [(promises (hr j) (hm j) hη hu).2.2]
  · intro j; exact (fraction_bounds _).2

end

section


theorem moves_nonempty : allMoves.Nonempty := Finset.card_pos.mp (by rw [card_moves]; decide)

theorem mixing_eight : mixesAt allMoves (1/10^9) 8 := by
  constructor
  · rw [complete_tv]; norm_num
  · intro t ht
    have h := tv_antitone allMoves moves_nonempty (show t ≤ 7 by omega)
    change variation (exactDensity allMoves 7) ≤ variation (exactDensity allMoves t) at h
    exact lt_of_lt_of_le (by rw [complete_tv]; norm_num) h

theorem counts_seven (g : C19) :
    1/2 < exactDensity allMoves 7 g ∧ 1/2 < throughDensity allMoves 7 g ∧
    (18:ℝ)^7/(2*19) < through allMoves 7 g := by
  have exactf := complete_formula 7 g
  have le : words allMoves 7 g ≤ through allMoves 7 g :=
    Finset.single_le_sum (f:=fun t => words allMoves t g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self 7))
  have le' : (words allMoves 7 g : ℝ) ≤ through allMoves 7 g := by exact_mod_cast le
  have size : volume 18 7 = 648232975 := by norm_num [volume,Finset.sum_range_succ]
  simp only [throughDensity,exactDensity,card_moves,card_group,size]
  have raw : 612220014 ≤ 19*(words allMoves 7 g : ℝ) := by
    split at exactf <;> norm_num at exactf <;> linarith
  norm_num
  exact ⟨by linarith,by linarith,by linarith⟩

theorem cumulative_formula (n : ℕ) (g : C19) :
    19 * (through allMoves n g : ℝ) =
      ((18:ℝ)^(n+1)-1)/17 + ((1-(-1:ℝ)^(n+1))/2) * ((if g=1 then 19 else 0)-1) := by
  simp only [through,Nat.cast_sum,Finset.mul_sum,complete_formula,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [geom_sum_eq (by norm_num : (18:ℝ)≠1),geom_sum_eq (by norm_num : (-1:ℝ)≠1)]
  ring

theorem prefix_limit (g : C19) :
    Tendsto (fun n : ℕ => 19*(through allMoves n g : ℝ)/(18:ℝ)^n) atTop (𝓝 (18/17)) := by
  let c : ℝ := (if g=1 then 19 else 0)-1
  have form (n : ℕ) : 19*(through allMoves n g : ℝ)/18^n =
      18/17 + (-1/17+c/2)*(1/18:ℝ)^n + (c/2)*(-(1/18:ℝ))^n := by
    rw [cumulative_formula]
    dsimp [c]
    rw [show -(1/18:ℝ)=(-1:ℝ)/18 by norm_num]
    simp only [div_pow,one_pow,pow_succ (18:ℝ) n,pow_succ (-1:ℝ) n]
    field_simp
    <;> ring
  simp_rw [form]
  have hp : Tendsto (fun n : ℕ => (1/18:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn : Tendsto (fun n : ℕ => (-(1/18:ℝ))^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  simpa using ((tendsto_const_nhds (x:=(18/17:ℝ))).add (hp.const_mul (-1/17+c/2))).add (hn.const_mul (c/2))

end

section


theorem words_join {G : Type*} [Group G] [Fintype G] (S : Finset G) (n m : ℕ) (g : G) :
    words S (n+m) g = ∑ x : G, words S n x * words S m (x⁻¹*g) := by
  induction n generalizing g with
  | zero => simp [words_zero,ite_mul]
  | succ n ih =>
    rw [Nat.succ_add,words_succ]
    simp_rw [ih,words_succ,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have changeVar := Equiv.sum_comp (Equiv.mulLeft s.val)
      (fun x : G => words S n (s.val⁻¹*x) * words S m (x⁻¹*g))
    simpa [mul_assoc] using changeVar

theorem density_join {G : Type*} [Group G] [Fintype G] (S : Finset G) (hs : S.Nonempty)
    (n m : ℕ) (g : G) :
    exactDensity S (n+m) g = ∑ x : G, ((words S n x:ℝ) / (S.card:ℝ)^n) * exactDensity S m (x⁻¹*g) := by
  simp only [exactDensity,words_join,Nat.cast_sum,Nat.cast_mul,pow_add,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  field_simp

theorem mass_sum {G : Type*} [Group G] [Fintype G] (S : Finset G) (hs : S.Nonempty) (n : ℕ) :
    (∑ x : G, (words S n x:ℝ)/(S.card:ℝ)^n) = 1 := by
  have hc : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simp [← Finset.sum_div,← Nat.cast_sum,total_words,hc]

theorem zero_center {G : Type*} [Group G] [Fintype G] (r : G → ℝ) (hr : mean r=1) (g : G) :
    (∑ x : G, (r (x⁻¹*g)-1)) = 0 := by
  have h := Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g)) r
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have total : (∑ x, r x) = Fintype.card G := by simpa using (div_eq_iff hc).mp hr
  rw [Finset.sum_sub_distrib]
  simpa [total] using sub_eq_zero.mpr (h.trans total)

theorem block_contract {G : Type*} [Group G] [Fintype G] (S : Finset G) (hs : S.Nonempty)
    (L m : ℕ) (reach : ∀x,0 < words S L x) :
    variation (exactDensity S (L+m)) ≤
      (1 - (Fintype.card G:ℝ)/(S.card:ℝ)^L) * variation (exactDensity S m) := by
  let r := exactDensity S m
  let c : ℝ := 1/(S.card:ℝ)^L
  let p (x : G) : ℝ := (words S L x:ℝ)/(S.card:ℝ)^L
  have weights : ∑ x,p x = 1 := mass_sum S hs L
  have pc (x : G) : 0 ≤ p x - c := by
    unfold p c
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast reach x) (by positivity))
  have ws : ∑ x : G, (p x-c) = 1-(Fintype.card G:ℝ)/(S.card:ℝ)^L := by
    rw [Finset.sum_sub_distrib,weights]
    simp [c,nsmul_eq_mul,div_eq_mul_inv]
  have decomp (g : G) : exactDensity S (L+m) g - 1 = ∑ x, (p x-c) * (r (x⁻¹*g)-1) := by
    have z := zero_center r (exact_mean S hs m) g
    rw [density_join S hs]
    change (∑ x,p x * r (x⁻¹*g))-1 = _
    symm
    calc
      _ = (∑ x,p x * (r (x⁻¹*g)-1)) - c * ∑ x,(r (x⁻¹*g)-1) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => sub_mul _ _ _)
      _ = _ := by
        rw [z,mul_zero,sub_zero]
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,weights]
  have bound (g : G) : |exactDensity S (L+m) g-1| ≤ ∑ x, (p x-c) * |r (x⁻¹*g)-1| := by
    rw [decomp]
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    exact Finset.sum_congr rfl (fun x _ => by rw [abs_mul,abs_of_nonneg (pc x)])
  have av := mean_le bound
  rw [mean_sum] at av
  simp_rw [mean_mul] at av
  have e (x : G) : mean (fun g => |r (x⁻¹*g)-1|) = mean (fun g => |r g-1|) :=
    mean_perm (Equiv.mulLeft x⁻¹) (fun g => |r g-1|)
  simp_rw [e,← Finset.sum_mul,ws] at av
  change _ / 2 ≤ _ * (mean (fun g => |r g-1|) / 2)
  linarith

theorem block_bound {G : Type*} [Fintype G] [Group G] (S : Finset G) (hs : S.Nonempty)
    (L k : ℕ) (reach : ∀x, 0 < words S L x) :
    variation (exactDensity S (L*k)) ≤ (1-(Fintype.card G:ℝ)/(S.card:ℝ)^L)^k := by
  have count : Fintype.card G ≤ S.card^L := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : G => 1)
      (g:=fun x => words S L x) (fun x _ => Nat.succ_le_iff.mpr (reach x))
    simpa [total_words] using h
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hfac : 0 ≤ 1-(Fintype.card G:ℝ)/(S.card:ℝ)^L :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast count))
  induction k with
  | zero => simp only [mul_zero,pow_zero]; exact variation_le_one (fun x => by unfold exactDensity; positivity) (exact_mean S hs 0)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,pow_succ']
    exact (block_contract S hs L (L*k) reach).trans (mul_le_mul_of_nonneg_left ih hfac)

end

section


theorem join_positive {G : Type*} [Fintype G] [Group G] (S : Finset G) {a b : G} {j k : ℕ}
    (h : 0 < words S j a) (t : 0 < words S k b) : 0 < words S (j+k) (a*b) := by
  rw [words_join]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun x : G => words S j x * words S k (x⁻¹*(a*b)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  simpa [← mul_assoc] using Nat.mul_pos h t

theorem pad_once {G : Type*} [Fintype G] [Group G] (S : Finset G)
    (replace : ∀s : ↥S, 0 < words S 2 s.val) (n : ℕ) (g : G) (h : 0 < words S (n+1) g) :
    0 < words S (n+2) g := by
  rw [words_succ,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  obtain ⟨s,_,hit⟩ := h
  simpa [Nat.add_comm,← mul_assoc] using join_positive S (replace s) hit

theorem pad_to {G : Type*} [Fintype G] [Group G] (S : Finset G)
    (replace : ∀s : ↥S, 0 < words S 2 s.val) {m D : ℕ} {g : G}
    (hm : 0 < m) (hmd : m≤D) (h : 0 < words S m g) : 0 < words S D g := by
  induction D,hmd using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact pad_once S replace t g ih

end

section


theorem exponential_bound {a : ℝ} (k : ℕ) (ha : 0≤1-a) (z : ℝ) (hz : (k:ℝ)*(-a) ≤ z) :
    (1-a)^k ≤ Real.exp z := by
  calc
    _ ≤ (Real.exp (-a))^k := pow_le_pow_left₀ ha (Real.one_sub_le_exp_neg a) _
    _ = Real.exp ((k:ℝ)*(-a)) := (Real.exp_nat_mul (-a) k).symm
    _ ≤ _ := Real.exp_le_exp.mpr hz

theorem exp_small : Real.exp (-21) ≤ 1/10^9 := by
  have ht : (27/10:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : 0≤(27/10:ℝ)) ht 21
  have id : Real.exp 21 = (Real.exp 1)^21 := by simpa using Real.exp_nat_mul (1:ℝ) 21
  have high : (10:ℝ)^9 ≤ Real.exp 21 := by
    rw [id]; exact (by norm_num : (10:ℝ)^9 ≤ (27/10:ℝ)^21).trans hp
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) high

theorem numeric_inputs {q d : ℕ} (hq : q=43252003274489856000) (hd : d=18) :
    0 ≤ 1 - (q:ℝ)/(d:ℝ)^20 ∧ (6200000:ℝ)*(-((q:ℝ)/(d:ℝ)^20)) ≤ -21 := by
  rw [hq,hd]
  norm_num

theorem cube_rate {q d : ℕ} (hq : q=43252003274489856000) (hd : d=18) :
    (1 - (q:ℝ)/(d:ℝ)^20)^6200000 ≤ 1/10^9 := by
  have h := numeric_inputs hq hd
  exact (exponential_bound 6200000 h.1 (-21) h.2).trans exp_small

end

section


theorem close_some_time {G : Type*} [Fintype G] [Group G] (S : Finset G)
    (hs : S.Nonempty) (L : ℕ) (reach : ∀ g, 0 < words S L g) (b : ℝ) (hb : 0 < b) :
    ∃ n, variation (exactDensity S n) < b := by
  have count : Fintype.card G ≤ S.card^L := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : G => 1)
      (g:=fun x => words S L x) (fun x _ => Nat.succ_le_iff.mpr (reach x))
    simpa [total_words] using h
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hq : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : 0 ≤ 1-(Fintype.card G:ℝ)/(S.card:ℝ)^L :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast count))
  have hu : 1-(Fintype.card G:ℝ)/(S.card:ℝ)^L < 1 := by
    have hd : 0 < (Fintype.card G:ℝ)/(S.card:ℝ)^L := by positivity
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hl hu
  obtain ⟨k,hk⟩ := ((tendsto_order.mp hpow).2 b hb).exists
  exact ⟨L*k, (block_bound S hs L k reach).trans_lt hk⟩

theorem pointwise_variation {G : Type*} [Fintype G] [Nonempty G] (r : G → ℝ) (x : G) :
    |r x - 1| ≤ 2 * (Fintype.card G : ℝ) * variation r := by
  have b := Finset.single_le_sum (f:=fun y : G => |r y-1|)
    (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have hq : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold variation mean
  apply b.trans_eq
  field_simp [hq]
  <;> ring

theorem before_half {G : Type*} [Fintype G] [Group G] (S : Finset G)
    (hs : S.Nonempty) (L : ℕ) (reach : ∀ g, 0 < words S L g)
    (nondiv : ∀ n : ℕ, ¬ Fintype.card G ∣ S.card^n) :
    ∃ N : ℕ, (∀ g, 1/2 < exactDensity S N g) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ m, N < m ∧ mixesAt S ε m := by
  have hq : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  obtain ⟨N,hN⟩ := close_some_time S hs L reach (1/(4*(Fintype.card G:ℝ))) (by positivity)
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*(Fintype.card G:ℝ))).mp hN
  refine ⟨N,?_,variation (exactDensity S N),?_,?_⟩
  · intro g
    have h := (abs_le.mp (pointwise_variation (exactDensity S N) g)).1
    linarith only [h,hh]
  · by_contra! h
    have ha := pointwise_variation (exactDensity S N) (1:G)
    have hz : 2*(Fintype.card G:ℝ)*variation (exactDensity S N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have he := abs_nonpos_iff.mp (ha.trans hz)
    have eq : exactDensity S N 1 = 1 := by linarith
    unfold exactDensity at eq
    have eqr := (div_eq_iff (by positivity : (S.card:ℝ)^N ≠ 0)).mp eq
    rw [one_mul] at eqr
    have eqn : Fintype.card G * words S N 1 = S.card^N := by exact_mod_cast eqr
    exact nondiv N ⟨words S N 1,eqn.symm⟩
  · intro ε hp hu
    have exists_time : ∃ t, variation (exactDensity S t) ≤ ε := by
      obtain ⟨t,ht⟩ := close_some_time S hs L reach ε hp
      exact ⟨t,ht.le⟩
    classical
    let m := Nat.find exists_time
    have hm : variation (exactDensity S m) ≤ ε := Nat.find_spec exists_time
    refine ⟨m,?_,hm,?_⟩
    · by_contra! h
      exact (not_le.mpr hu) (((tv_antitone S hs h).trans hm))
    · intro t ht
      exact lt_of_not_ge (Nat.find_min exists_time ht)

end

section


theorem cube_parameters {G : Type*} [Fintype G] [Group G] (S : Finset G)
    (q : Fintype.card G=43252003274489856000) (d : S.card=18)
    (diam : ∀g, ∃k≤20, 0 < words S k g) (loop : 0 < words S 2 1)
    (replace : ∀s : ↥S, 0 < words S 2 s.val) :
    variation (exactDensity S 124000000) ≤ 1/10^9 ∧
    (∃ N : ℕ, (∀ g, 1/2 < exactDensity S N g ∧
      (18:ℝ)^N / (2 * Fintype.card G) < through S N g) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ m, N < m ∧ mixesAt S ε m) := by
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have reach (g : G) : 0 < words S 20 g := by
    rcases diam g with ⟨k,hk,hit⟩
    by_cases h : k=0
    · subst k
      by_cases he : g=1
      · subst g; exact pad_to S replace (by decide : 0 < 2) (by decide) loop
      · simp [words_zero,he] at hit
    · exact pad_to S replace (by omega) hk hit
  have rate := cube_rate q d
  have hb := block_bound S hs 20 6200000 reach
  refine ⟨hb.trans rate,?_⟩
  have nondiv (n : ℕ) : ¬ Fintype.card G ∣ S.card^n := by
    rw [q,d]
    intro h
    have hf : 5 ∣ (18:ℕ)^n := dvd_trans (by decide : 5 ∣ (43252003274489856000:ℕ)) h
    exact (by decide : ¬ 5 ∣ (18:ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hf)
  obtain ⟨N,half,small⟩ := before_half S hs 20 reach nondiv
  refine ⟨N,fun g => ⟨half g,?_⟩,small⟩
  have h := half g
  unfold exactDensity at h
  rw [d] at h
  have hq : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hn := (lt_div_iff₀ (by positivity)).mp h
  have included : words S N g ≤ through S N g :=
    Finset.single_le_sum (f:=fun k => words S k g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self N))
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr included)
  apply (div_lt_iff₀ (by positivity)).mpr
  norm_num only [Nat.cast_ofNat] at hn
  linarith only [hn]

end

section




end

end CayleyMix

open CayleyMix

theorem OMA.solution : type_of% @OMA.S_mo_326148.main := by
  refine ⟨?_,⟨card_moves,mixing_eight,complete_tv,counts_seven,prefix_limit⟩,?_⟩
  · intro G _ _ S hs
    refine ⟨words_succ S,fun n => ⟨total_words S n,total_through S n⟩,?_,?_,block_bound S hs,cube_parameters S⟩
    · intro n η hp hu
      exact promises (fun g => by unfold exactDensity; positivity) (exact_mean S hs n) hp hu
    · intro m n ε η h hmn hp hu
      exact post_mix S hs h hmn hp hu
  · intro G _ _ r hr hm η hη hu
    exact ⟨late_limit r hr hm hη hu,early_limit r hr hm hη hu⟩
