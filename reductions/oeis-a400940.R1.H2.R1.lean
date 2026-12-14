import OMAReductions.R_oeis_a400940_R1

/-!
# The halving Recamán walk via three estimates with no chosen column

Credit: @Ethant35. The walk and its odd-column criterion are due to
Zlatko Damijanić (OEIS A400939). We use the step, positivity and envelope
lemmas from the parent reduction by @minimumnz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a400940.R1.lean#L17-L50 (via LTS Wiki)

Write x for the zero-based walk and y(i) = x(2i+1) + 2i+3. Whenever
y(i) is even, the old term is odd so this proposed sum is accepted.

1. Charge y(i) to the drop in a two-step block, with a quadratic budget.
   Positive upper density of blocks with a fall then supplies arbitrarily
   large mass, summing the counts below p*q with weight 1/q over dyadic q.
2. Each next-bit imbalance corrects one level of the binary sieve exactly.
   A one-sided bound at cofinally many endpoints keeps its output unbounded.
3. Work modulo an odd p. The inverse of q rotates the sifted candidates
   into the residues of their quotients. If a residue is missed, every
   collection of whole scales has nonconstant Fourier modes with total
   norm at least the mass. A single strict gap on a selection suffices.

The quotient lies in [1,p], so its residue determines it. This gives
arbitrarily late entries even without a previous visit. All three
estimates below are hypotheses. The companion discovery step follows too.
-/

namespace OMA.R_oeis_a400940_R1_H2_R1

open OMA.S_oeis_a400940 Finset ZMod AddChar

/-- A positive upper density of disjoint two-step blocks containing a fall. -/
def H1 : Prop :=
  let x := fun k => (history k).headD 1
  ∃ A : ℕ, 0 < A ∧ ∀ B : ℕ, ∃ n ≥ B,
    n ≤ A * ((range n).filter fun i =>
      x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1)).card

-- The candidate y i is the sum proposed after time 2i+1.
-- A dyadic divisibility condition sufficient to make it even forces an addition.

lemma forced_add (i b : ℕ)
    (hd : 2^(b+1) ∣ (history (2*i+1)).headD 1 + (2*i+3)) :
    ¬ ((history (2*i+1)).headD 1 % 2 = 0 ∧
      (history (2*i+1)).headD 1 / 2 ∉ history (2*i+1)) ∧
    (history (2*i+2)).headD 1 = (history (2*i+1)).headD 1 + (2*i+3) := by
  have ev := dvd_trans (show 2 ∣ (2:ℕ)^(b+1) by rw [pow_succ]; exact dvd_mul_left _ _) hd
  have h : ¬ ((history (2*i+1)).headD 1 % 2 = 0 ∧
      (history (2*i+1)).headD 1 / 2 ∉ history (2*i+1)) := fun he => by
    have := he.1
    omega
  exact ⟨h, by rw [show 2*i+2 = (2*i+1)+1 by omega, R_oeis_a400940_R1.step, if_neg h]⟩

lemma upper_step (k : ℕ) :
    (history (k+1)).headD 1 ≤ (history k).headD 1 + (k+2) ∧
    ((history (k+1)).headD 1 < (history k).headD 1 →
      2*(history (k+1)).headD 1 ≤ (history k).headD 1) := by
  rw [R_oeis_a400940_R1.step]
  split <;> omega

/-- Charge an entire proposed sum to the loss incurred in its two-step block.
The potential 2*x telescopes over adjacent blocks. -/
lemma pair_cost (i : ℕ) :
    let x := fun k => (history k).headD 1
    (if x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1) then x (2*i+1) + (2*i+3) else 0)
      + 2*x (2*i+2) ≤ 2*x (2*i) + (8*i+10) := by
  have ha := upper_step (2*i)
  have hb := upper_step (2*i+1)
  rw [show 2*i+1+1 = 2*i+2 by omega] at hb
  dsimp only
  split <;> omega

lemma fall_cost (n : ℕ) :
    let x := fun k => (history k).headD 1
    let D := (range n).filter fun i => x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1)
    ∑ i ∈ D, (x (2*i+1) + (2*i+3)) ≤ 10*n*n := by
  let x := fun k => (history k).headD 1
  let g := fun i => if x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1) then
    x (2*i+1) + (2*i+3) else 0
  have aux (k : ℕ) : ∑ i ∈ range k, g i + 2*x (2*k) ≤ 10*k*k + 2 := by
    induction k with
    | zero => simp [x, history]
    | succ k ih =>
      rw [sum_range_succ, show 2*(k+1) = 2*k+2 by omega]
      have h : g k + 2*x (2*k+2) ≤ 2*x (2*k) + (8*k+10) := pair_cost k
      nlinarith only [ih, h, Nat.zero_le k]
  dsimp only
  rw [sum_filter]
  change ∑ i ∈ range n, g i ≤ 10*n*n
  have h : 0 < x (2*n) := R_oeis_a400940_R1.positive _
  have := aux n
  omega

lemma plenty_small {A n p q : ℕ} (hA : 0 < A) (hn : 0 < n)
    (hp : 20*A ≤ p) (hq : n ≤ q)
    (many : let x := fun k => (history k).headD 1
            n ≤ A * ((range n).filter fun i =>
              x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1)).card) :
    n ≤ 2*A * ((range (p*q)).filter fun i =>
      (history (2*i+1)).headD 1 + (2*i+3) ≤ p*q).card := by
  let x := fun k => (history k).headD 1
  let y := fun i => x (2*i+1) + (2*i+3)
  let D := (range n).filter fun i => x (2*i+1) < x (2*i) ∨ x (2*i+2) < x (2*i+1)
  let G := D.filter fun i => y i ≤ p*q
  let U := D.filter fun i => ¬ y i ≤ p*q
  have su : U ⊆ D := filter_subset _ _
  have high : U.card * (p*n) ≤ 10*n*n := by
    calc
      _ = ∑ _ ∈ U, p*n := by simp
      _ ≤ ∑ i ∈ U, y i := by
        apply sum_le_sum
        intro i hi
        exact (Nat.mul_le_mul_left p hq).trans (le_of_not_ge (mem_filter.mp hi).2)
      _ ≤ ∑ i ∈ D, y i := sum_le_sum_of_subset_of_nonneg su (by intros; omega)
      _ ≤ _ := fall_cost n
  have small : 2*A*U.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 10*n by omega)
    calc
      _ = U.card * (20*A*n) := by ring
      _ ≤ U.card * (p*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
      _ ≤ 10*n*n := high
      _ = _ := by ring
  have hsub : G ⊆ (range (p*q)).filter fun i => y i ≤ p*q := by
    intro i hi
    obtain ⟨hi, hh⟩ := mem_filter.mp hi
    have hin := mem_range.mp (mem_filter.mp hi).1
    have le : n ≤ p*q := hq.trans (by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
  have splitD : G.card + U.card = D.card := card_filter_add_card_filter_not _
  change n ≤ A * D.card at many
  rw [← splitD, mul_add] at many
  apply le_trans _ (Nat.mul_le_mul_left (2*A) (card_le_card hsub))
  nlinarith only [many,small]

lemma unbounded_mass (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {δ : ℝ} (hδ : 0 < δ) (good : ∀ K, ∃ b ≥ K, δ ≤ f b) (B : ℕ) (T : ℝ) :
    ∃ N : ℕ, ∀ M ≥ N, T < ∑ b ∈ Ico B M, f b := by
  have monoS {i j : ℕ} (h : i ≤ j) :
      ∑ b ∈ Ico B i, f b ≤ ∑ b ∈ Ico B j, f b :=
    sum_le_sum_of_subset_of_nonneg (by
      intro b hb
      exact mem_Ico.mpr ⟨(mem_Ico.mp hb).1,(mem_Ico.mp hb).2.trans_le h⟩)
      (fun b _ _ => hf b)
  have partialS (t : ℕ) : ∃ N ≥ B, (t : ℝ)*δ ≤ ∑ b ∈ Ico B N, f b := by
    induction t with
    | zero => exact ⟨B,le_rfl,by simp⟩
    | succ t ih =>
      obtain ⟨N,hN,hm⟩ := ih
      obtain ⟨b,hb,he⟩ := good N
      refine ⟨b+1,by omega,?_⟩
      rw [sum_Ico_succ_top (hN.trans hb), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (hm.trans (monoS hb)) he
  obtain ⟨t,ht⟩ := exists_nat_gt (T / δ)
  obtain ⟨N,_,hN⟩ := partialS t
  exact ⟨N,fun _ h => ((div_lt_iff₀ hδ).mp ht).trans_le (hN.trans (monoS h))⟩

/-- The growth premise can ignore all residues, and even consecutive falls
in the same pair. At cofinally many dyadic scales there is constant mass. -/
lemma population (h : H1) :
    let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
    ∃ L : ℕ, ∀ p ≥ L, ∀ (B : ℕ) (T : ℝ), ∃ N : ℕ, ∀ M ≥ N,
      T < ∑ b ∈ Ico B M,
        (((range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)).card : ℝ) / 2^(b+1) := by
  obtain ⟨A,hA,h⟩ := h
  dsimp only
  refine ⟨20*A,?_⟩
  intro p hp B T
  apply unbounded_mass _ (by intros; positivity) (show 0 < 1 / (4*(A : ℝ)) by positivity) _ B T
  intro K
  obtain ⟨n,hn,many⟩ := h (2^K)
  have pn : 0 < n := lt_of_lt_of_le (by positivity) hn
  let b := Nat.log 2 n
  have bK : K ≤ b := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pn.ne').mpr hn
  refine ⟨b,bK,?_⟩
  let q := 2^(b+1)
  have hq : n ≤ q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have qn : q ≤ 2*n := by
    dsimp [q]
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 pn.ne')
  have hcount := plenty_small hA pn hp hq many
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast
  apply qn.trans
  exact (Nat.mul_le_mul_left 2 hcount).trans (le_of_eq (by dsimp only [q]; ring))

/-- The total signed bias of next bits on divisibility by shorter
powers of two. This one-sided estimate permits a fixed fractional loss
and an arbitrary initial cost for each choice of cutoff and tail.
It is needed only along a cofinal sequence of endpoints. -/
def H2 : Prop :=
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  ∃ L : ℕ, ∀ p ≥ L, ∀ B : ℕ, ∃ α C : ℝ, α < 1 ∧ ∀ R : ℕ, ∃ N ≥ R,
    let S := fun b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
    let D := fun b : ℕ => ∑ j ∈ range (b+1), (2:ℝ)^j *
      ∑ i ∈ S b with 2^j ∣ y i, (-1:ℝ)^(y i / 2^j)
    0 - (∑ b ∈ Ico B N, D b / 2^(b+1)) ≤ C + α * ∑ b ∈ Ico B N, ((S b).card : ℝ) / 2^(b+1)

lemma binary_kernel (v c : ℕ) :
    1 + (∑ j ∈ range c, (2:ℝ)^j *
        (if 2^j ∣ v then (-1:ℝ)^(v / 2^j) else 0)) =
      if 2^c ∣ v then (2:ℝ)^c else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    by_cases hd : 2^c ∣ v
    · rw [if_pos hd, if_pos hd, pow_succ]
      simp only [← Nat.dvd_div_iff_mul_dvd hd]
      by_cases he : 2 ∣ v / 2^c
      · rw [if_pos he]
        obtain ⟨j,hj⟩ := he
        rw [hj, pow_mul, neg_one_sq, one_pow, pow_succ]
        ring
      · rw [if_neg he]
        have ho := Nat.two_dvd_ne_zero.mp he
        have heq : v / 2^c = 2*(v/2^c/2)+1 := by omega
        rw [heq, pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
    · have h : ¬ 2^(c+1) ∣ v := fun he => hd (dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) he)
      simp only [if_neg h, if_neg hd, mul_zero, add_zero]

lemma binary_count (S : Finset ℕ) (y : ℕ → ℕ) (c : ℕ) :
    ((S.filter fun i => 2^c ∣ y i).card : ℝ) =
    (S.card : ℝ) / 2^c +
      (∑ j ∈ range c, (2:ℝ)^j * ∑ i ∈ S with 2^j ∣ y i, (-1:ℝ)^(y i / 2^j)) / 2^c := by
  rw [← add_div, eq_div_iff (by positivity)]
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  have hc : (S.card : ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [hc, ← sum_add_distrib]
  simp_rw [binary_kernel]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Arbitrary quantitative bounds on the dyadically sifted population,
still without specifying a residue, let alone a column. -/
lemma sifted (growth : H1) (bias : H2) :
    let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
    ∃ L : ℕ, ∀ p ≥ L, ∀ (B : ℕ) (K : ℝ), ∃ N : ℕ,
      K < ∑ b ∈ Ico B N, (((range (p*2^(b+1))).filter fun i =>
        y i ≤ p*2^(b+1) ∧ 2^(b+1) ∣ y i).card : ℝ) := by
  obtain ⟨L,hl⟩ := population growth
  obtain ⟨J,hj⟩ := bias
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  refine ⟨max L J,?_⟩
  intro p hp B K
  obtain ⟨α,C,hα,hd⟩ := hj p (by omega) B
  obtain ⟨R,hR⟩ := hl p (by omega) B ((K+C)/(1-α))
  obtain ⟨N,hN,hbias⟩ := hd R
  refine ⟨N,?_⟩
  let S := fun b : ℕ => (range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1)
  let D := fun b : ℕ => ∑ j ∈ range (b+1), (2:ℝ)^j *
    ∑ i ∈ S b with 2^j ∣ y i, (-1:ℝ)^(y i / 2^j)
  let M := ∑ b ∈ Ico B N, ((S b).card : ℝ) / 2^(b+1)
  let E := ∑ b ∈ Ico B N, D b / 2^(b+1)
  have hm : (K+C)/(1-α) < M := hR N hN
  have he : 0 - E ≤ C + α * M := hbias
  have hs : K < M + E := by
    have h := (div_lt_iff₀ (sub_pos.mpr hα)).mp hm
    linarith
  refine hs.trans_eq ?_
  dsimp only [M,E]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hc := binary_count (S b) y (b+1)
  rw [show ((S b).filter fun i => 2^(b+1) ∣ y i) =
      ((range (p*2^(b+1))).filter fun i => y i ≤ p*2^(b+1) ∧ 2^(b+1) ∣ y i) from
        filter_filter _ _ _] at hc
  exact hc.symm

/-- For arbitrarily large odd moduli, sufficient mass passing the sieve
permits a selection of whole scales whose nonconstant Fourier modes have
total norm below the constant mode. A selection must retain every sifted
candidate at every scale it uses. Multiplication by m+1 is the inverse of
doubling modulo 2m+1. No column is specified. -/
def H3 : Prop :=
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  ∀ P : ℕ, ∃ m : ℕ, P ≤ 2*m+1 ∧ ∀ B : ℕ, ∃ K : ℝ, ∀ N : ℕ,
    let p := 2*m+1
    let E := fun b : ℕ => (range (p*2^(b+1))).filter fun i =>
      y i ≤ p*2^(b+1) ∧ 2^(b+1) ∣ y i
    K < (∑ b ∈ Ico B N, ((E b).card : ℝ)) → ∃ A ⊆ Ico B N,
    let F := fun a : ZMod p => ∑ b ∈ A, ∑ i ∈ E b,
      stdAddChar ((m+1 : ZMod p)^(b+1) * (y i : ZMod p) * a)
    (∑ a ∈ univ.erase (0 : ZMod p), ‖F a‖) < ∑ b ∈ A, ((E b).card : ℝ)

lemma twist (m b v : ℕ) (hv : 2^b ∣ v) :
    (m+1 : ZMod (2*m+1))^b * (v : ZMod (2*m+1)) =
      ((v / 2^b : ℕ) : ZMod (2*m+1)) := by
  have h : (m+1 : ZMod (2*m+1)) * 2 = 1 := by
    have hz : ((2*m+1 : ℕ) : ZMod (2*m+1)) = 0 := ZMod.natCast_self _
    push_cast at hz
    calc
      _ = 2 * (m : ZMod (2*m+1)) + 1 + 1 := by ring
      _ = 1 := by rw [hz,zero_add]
  have e : (v : ZMod (2*m+1)) =
      (2 : ZMod (2*m+1))^b * ((v / 2^b : ℕ) : ZMod (2*m+1)) := by
    have hx := congrArg (fun w : ℕ => (w : ZMod (2*m+1))) (Nat.mul_div_cancel' hv).symm
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hx
  rw [e, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- A missing residue forces the other modes, after rotation, to cancel
the entire mass of the zero mode. The finite family may have repetitions. -/
lemma all_residues {p : ℕ} [NeZero p] (A : Finset ℕ) (E : ℕ → Finset ℕ)
    (z : ℕ → ℕ → ZMod p)
    (gap : (∑ a ∈ univ.erase (0 : ZMod p),
      ‖∑ b ∈ A, ∑ i ∈ E b, stdAddChar (z b i * a)‖) < ∑ b ∈ A, ((E b).card : ℝ))
    (u : ZMod p) : ∃ b ∈ A, ∃ i ∈ E b, z b i = u := by
  by_contra! missing
  let F := fun a : ZMod p => ∑ b ∈ A, ∑ i ∈ E b, stdAddChar (z b i * a)
  let G := fun a : ZMod p => F a * stdAddChar (-u * a)
  have ann : ∑ a, G a = 0 := by
    dsimp [G,F]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun b hb => ?_
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    simp_rw [← AddChar.map_add_eq_mul, ← add_mul, ← sub_eq_add_neg]
    exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar p (sub_ne_zero.mpr (missing b hb i hi)))
  have gz : G 0 = ((∑ b ∈ A, (E b).card : ℕ) : ℂ) := by
    simp [G,F,AddChar.map_zero_eq_one,Nat.cast_sum]
  have both := (add_sum_erase univ G (mem_univ 0)).trans ann
  have absG : ‖∑ a ∈ univ.erase (0 : ZMod p), G a‖ = ∑ b ∈ A, ((E b).card : ℝ) := by
    rw [eq_neg_of_add_eq_zero_right both, norm_neg, gz, Complex.norm_natCast, Nat.cast_sum]
  apply gap.not_ge
  rw [← absG]
  exact norm_sum_le_of_le _ (fun a _ => by
    change ‖F a * stdAddChar (-u * a)‖ ≤ ‖F a‖
    rw [norm_mul, AddChar.norm_apply, mul_one])

lemma exact_value {p u v q : ℕ} [NeZero p] (pu : 0 < u) (up : u < p) (hq : 0 < q)
    (hv : v ≤ p*q) (hd : q ∣ v) (he : ((v/q : ℕ) : ZMod p) = (u : ZMod p)) :
    v = q*u := by
  have com : v/q ≤ p := Nat.le_of_mul_le_mul_right
    (by rw [Nat.div_mul_cancel hd]; exact hv) hq
  have a := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt up] at a
  have e : v/q = u := by
    rcases com.eq_or_lt with h | h
    · rw [h, Nat.mod_self] at a
      omega
    · exact (Nat.mod_eq_of_lt h).symm.trans a
  rw [← e, Nat.mul_div_cancel' hd]

/-- The three estimates imply a stronger, simultaneous statement, with no
condition of prior discovery and no primality or parity condition on u. -/
lemma high_proposal (growth : H1) (bias : H2) (modes : H3) {u : ℕ} (hu : 0 < u)
    (B : ℕ) :
    ∃ b ≥ B, ∃ i : ℕ, (history (2*i+1)).headD 1 + (2*i+3) = 2^(b+1)*u := by
  obtain ⟨L,hL⟩ := sifted growth bias
  obtain ⟨m,hm,ht⟩ := modes (max L (u+1))
  let p := 2*m+1
  obtain ⟨K,hK⟩ := ht B
  obtain ⟨N,hN⟩ := hL p (by dsimp [p]; omega) B K
  obtain ⟨A,hA,hs⟩ := hK N hN
  let y := fun i => (history (2*i+1)).headD 1 + (2*i+3)
  let E := fun b : ℕ => (range (p*2^(b+1))).filter fun i =>
    y i ≤ p*2^(b+1) ∧ 2^(b+1) ∣ y i
  let z := fun b i : ℕ => (m+1 : ZMod p)^(b+1) * (y i : ZMod p)
  obtain ⟨b,hb,i,hi,hz⟩ := all_residues A E z hs (u : ZMod p)
  obtain ⟨hy,hd⟩ := (mem_filter.mp hi).2
  have hu' : u < p := by dsimp [p]; omega
  refine ⟨b,(mem_Ico.mp (hA hb)).1,i,exact_value hu hu' (by positivity) hy hd ?_⟩
  exact (twist m (b+1) (y i) hd).symm.trans hz

lemma late_entry (growth : H1) (bias : H2) (modes : H3) {u : ℕ} (hu : 0 < u)
    (L : ℕ) :
    ∃ i : ℕ, L ≤ 2*i+2 ∧
    ¬ ((history (2*i+1)).headD 1 % 2 = 0 ∧
       (history (2*i+1)).headD 1 / 2 ∉ history (2*i+1)) ∧
    ∃ e : ℕ, (history (2*i+2)).headD 1 = 2^e*u := by
  obtain ⟨b,hb,i,hy⟩ := high_proposal growth bias modes hu ((L+1)*(L+2))
  obtain ⟨ha,hs⟩ := forced_add i b ⟨u,hy⟩
  have v := hs.trans hy
  refine ⟨i,?_,ha,b+1,v⟩
  by_contra! h
  have he := R_oeis_a400940_R1.envelope (2*i+2)
  rw [v] at he
  have hi := Nat.mul_le_mul (show 2*i+2+1 ≤ L+1 by omega) (show 2*i+2+2 ≤ L+2 by omega)
  have hl : 2^(b+1) ≤ 2^(b+1)*u := by
    simpa using Nat.mul_le_mul_left (2^(b+1)) (show 1 ≤ u from hu)
  have := Nat.lt_two_pow_self (n := b+1)
  omega

/-- The same inputs suffice for the companion discovery problem. -/
theorem discovery (growth : H1) (bias : H2) (modes : H3) : R_oeis_a400940_R1.H1 := by
  intro u odd
  have p : 0 < u := by obtain ⟨a,ha⟩ := odd; omega
  obtain ⟨i,_,h⟩ := late_entry growth bias modes p 0
  exact ⟨(2*i+1)+1,h⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a400940_R1.H2 := by
  intro growth bias modes u odd _ L
  have p : 0 < u := by obtain ⟨a,ha⟩ := odd; omega
  obtain ⟨i,hi,h⟩ := late_entry growth bias modes p L
  exact ⟨(2*i+1)+1,hi,h⟩

end OMA.R_oeis_a400940_R1_H2_R1
