import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

/-!
# The leading Sidon upper bound at square inputs

For every `m ≥ 10^8`, a Sidon subset of `[1, m^2]` has at most
`m + √m` elements. The existing Lindström bound restricts a hypothetical
violation to cardinality `m + ⌊√m⌋ + 1`.

The long-window variance estimate forces at least nine tenths of
`⌊√m⌋` elements into each end interval. Windows of half that length
then have too much variance, contradicting uniqueness of positive
Sidon differences.

See Balogh, Füredi and Roy, *An upper bound on the size of Sidon sets*,
Amer. Math. Monthly 130 (2023), 437–445, and the parent reduction
for the square-input Lindström bound.
-/

open Finset

private def inWindow (w e x : ℕ) : Prop := x ≤ e ∧ e < x + w

private instance (w e x : ℕ) : Decidable (inWindow w e x) :=
  inferInstanceAs (Decidable (x ≤ e ∧ e < x+w))

private def window (S : Finset ℕ) (w e : ℕ) : Finset ℕ :=
  S.filter (inWindow w e)

private def windowCount (S : Finset ℕ) (w e : ℕ) : ℕ := (window S w e).card

private theorem count_true {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ S, (if p x then 1 else 0 : ℕ)) = (S.filter p).card := by
  rw [← sum_filter]
  simp

private theorem firstMoment (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Icc 1 N) (w : ℕ) :
    ∑ e ∈ Icc 1 (N+w), windowCount S w e = S.card*w := by
  calc
    _ = ∑ e ∈ Icc 1 (N+w), ∑ x ∈ S, (if inWindow w e x then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro e _
      exact (count_true S (inWindow w e)).symm
    _ = ∑ x ∈ S, ∑ e ∈ Icc 1 (N+w), (if inWindow w e x then 1 else 0 : ℕ) := sum_comm
    _ = _ := by
      have hterm (x : ℕ) (hx : x ∈ S) :
          (∑ e ∈ Icc 1 (N+w), (if inWindow w e x then 1 else 0 : ℕ)) = w := by
        rw [count_true]
        have he : (Icc 1 (N+w)).filter (fun e => inWindow w e x) = Ico x (x+w) := by
          apply Finset.ext
          intro e
          obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp (hS hx)
          rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
          unfold inWindow
          omega
        rw [he, Nat.card_Ico]
        omega
      rw [sum_congr rfl hterm]
      simp

private def pairWeight (w : ℕ) (p : ℕ × ℕ) : ℕ :=
  w - (max p.1 p.2 - min p.1 p.2)

private theorem secondMoment_eq (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Icc 1 N) (w : ℕ) :
    ∑ e ∈ Icc 1 (N+w), (windowCount S w e)^2 = ∑ p ∈ S ×ˢ S, pairWeight w p := by
  have hs (e : ℕ) : (windowCount S w e)^2 =
      ∑ p ∈ S ×ˢ S, (if inWindow w e p.1 ∧ inWindow w e p.2 then 1 else 0 : ℕ) := by
    rw [count_true]
    have he :
        (S ×ˢ S).filter (fun p => inWindow w e p.1 ∧ inWindow w e p.2) =
          window S w e ×ˢ window S w e := by
      ext p
      simp [window, and_assoc, and_left_comm, and_comm]
    rw [he, card_product, pow_two]
    rfl
  rw [sum_congr rfl (fun e _ => hs e), sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp (hS (mem_product.mp hp).1)
  obtain ⟨hy₁, hy₂⟩ := mem_Icc.mp (hS (mem_product.mp hp).2)
  rw [count_true]
  have he :
      (Icc 1 (N+w)).filter (fun e => inWindow w e p.1 ∧ inWindow w e p.2) =
        Ico (max p.1 p.2) (min p.1 p.2+w) := by
    apply Finset.ext
    intro e
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    unfold inWindow
    omega
  rw [he, Nat.card_Ico, pairWeight]
  omega

private theorem triangularSum (w : ℕ) :
    2 * (∑ d ∈ Icc 1 w, (w - d)) = w * (w-1) := by
  have hs : (∑ d ∈ Icc 1 w, (w - d)) = ∑ d ∈ range w, d := by
    refine sum_bij (s := Icc 1 w) (t := range w) (f := fun d : ℕ => w-d)
      (g := fun d : ℕ => d) (fun d _ => w-d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_Icc] at hd
      exact mem_range.mpr (by omega)
    · intro a ha b hb he
      rw [mem_Icc] at ha hb
      omega
    · intro d hd
      rw [mem_range] at hd
      exact ⟨w-d, mem_Icc.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hs]
  have hsum (k : ℕ) : 2 * (∑ d ∈ range (k+1), d) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      ring
  cases w with
  | zero => simp
  | succ k => simpa [Nat.mul_comm] using hsum k

private theorem pairWeight_sum_bound (S : Finset ℕ) (hSid : IsSidon (S : Set ℕ)) (w : ℕ) :
    ∑ p ∈ S ×ˢ S, pairWeight w p ≤ S.card*w + w*(w-1) := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  let D := S.image (fun a => (a,a))
  have hpartition : S ×ˢ S = D ∪ (P ∪ Q) := by
    ext ⟨a,b⟩
    simp only [mem_product, mem_union, mem_filter, P, Q, D, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨ha,hb⟩
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inr (Or.inl ⟨⟨ha,hb⟩, h⟩)
      · exact Or.inl ⟨a,ha,rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨⟨ha,hb⟩, h⟩)
    · rintro (⟨x,hx,rfl,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩)
      · exact ⟨hx,hx⟩
      · exact h
      · exact h
  have hPQ : Disjoint P Q := by
    rw [disjoint_left]
    intro p hp hq
    exact (not_lt_of_gt (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have hD : Disjoint D (P ∪ Q) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    rcases mem_union.mp hq with hh | hh <;> exact lt_irrefl _ (mem_filter.mp hh).2
  have hds : ∑ p ∈ D, pairWeight w p = S.card * w := by
    unfold D
    rw [sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    simp [pairWeight]
  have hswap : ∑ p ∈ Q, pairWeight w p = ∑ p ∈ P, pairWeight w p := by
    refine sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      have h := mem_filter.mp hp
      have hm := mem_product.mp h.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm.2,hm.1⟩, h.2⟩
    · intro p _ q _ he
      exact Prod.swap_injective he
    · intro p hp
      have h := mem_filter.mp hp
      have hm := mem_product.mp h.1
      exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hm.2,hm.1⟩,h.2⟩, Prod.swap_swap _⟩
    · intro ⟨a,b⟩ _
      simp [pairWeight, min_comm, max_comm]
  let short := P.filter (fun p => p.2-p.1 < w)
  have hshort : ∑ p ∈ P, pairWeight w p = ∑ p ∈ short, pairWeight w p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    have hp' := (mem_filter.mp hp).2
    have hw' : w ≤ p.2-p.1 := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨hp,h⟩)
    simp [pairWeight, max_eq_right hp'.le, min_eq_left hp'.le, Nat.sub_eq_zero_of_le hw']
  have hdiff : Set.InjOn (fun p : ℕ × ℕ => p.2-p.1) (short : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    have hx' := mem_filter.mp (mem_filter.mp (mem_coe.mp hx)).1
    have hy' := mem_filter.mp (mem_filter.mp (mem_coe.mp hy)).1
    have hxS := mem_product.mp hx'.1
    have hyS := mem_product.mp hy'.1
    have hp := Finset.IsSidon.eq_of_tsub hSid hxS.2 hxS.1 hyS.2 hyS.1 hx'.2 hy'.2 h
    exact Prod.ext hp.2 hp.1
  have hsum : (∑ p ∈ short, pairWeight w p) ≤ (∑ d ∈ Icc 1 w, (w - d)) := by
    have hform : ∀ p ∈ short, pairWeight w p = w-(p.2-p.1) := by
      intro p hp
      have h := (mem_filter.mp (mem_filter.mp hp).1).2
      simp [pairWeight, max_eq_right h.le, min_eq_left h.le]
    rw [sum_congr rfl hform, ← sum_image hdiff]
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      have h₀ := (mem_filter.mp (mem_filter.mp hp).1).2
      have h₁ := (mem_filter.mp hp).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact fun _ _ _ => Nat.zero_le _
  rw [hpartition, sum_union hD, sum_union hPQ, hds, hswap, hshort]
  have hs := triangularSum w
  omega

private theorem secondMoment (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Icc 1 N)
    (hSid : IsSidon (S : Set ℕ)) (w : ℕ) :
    ∑ e ∈ Icc 1 (N+w), (windowCount S w e)^2 ≤ S.card*w + w*(w-1) := by
  rw [secondMoment_eq S hS]
  exact pairWeight_sum_bound S hSid w

private noncomputable def variance (S : Finset ℕ) (N w : ℕ) (c : ℝ) : ℝ :=
  ∑ e ∈ Icc 1 (N+w), ((windowCount S w e : ℝ)-c)^2

private theorem variance_upper (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Icc 1 N)
    (hSid : IsSidon (S : Set ℕ)) (w : ℕ) (hw : 1 ≤ w) (c : ℝ) :
    variance S N w c ≤ S.card*w + (w : ℝ)*(w-1) - 2*c*S.card*w + (N+w : ℕ)*c^2 := by
  have h₁ := congrArg (fun k : ℕ => (k : ℝ)) (firstMoment S hS w)
  have h₂ := Nat.cast_le (α := ℝ).mpr (secondMoment S hS hSid w)
  push_cast at h₁
  push_cast [Nat.cast_sub hw] at h₂
  calc
    _ = (∑ e ∈ Icc 1 (N+w), (windowCount S w e : ℝ)^2) -
        2*c*S.card*w + (N+w : ℕ)*c^2 := by
      unfold variance
      calc
        _ = ∑ e ∈ Icc 1 (N+w),
            ((windowCount S w e : ℝ)^2 - (2*c)*(windowCount S w e : ℝ) + c^2) := by
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, sum_const, nsmul_eq_mul, Nat.card_Icc]
          simp [mul_assoc]
    _ ≤ _ := by linarith only [h₂]

private theorem variance_lower (S : Finset ℕ) (N w : ℕ) (c : ℝ)
    (U : Finset ℕ) (hU : U ⊆ Icc 1 (N+w)) (d : ℝ)
    (hd : ∀ e ∈ U, d ≤ ((windowCount S w e : ℝ)-c)^2) :
    (U.card : ℝ) * d ≤ variance S N w c := by
  have h := sum_le_sum hd
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _))

private theorem square_variance_bound (S : Finset ℕ) (m t z : ℕ)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hS : S ⊆ Icc 1 (m^2))
    (hSid : IsSidon (S : Set ℕ)) (hc : S.card = m+t+1) :
    variance S (m^2) (m*z) z ≤ (m*z : ℕ) * ((m : ℝ)+t-(2*(t : ℝ)+2-z)*z) := by
  have hw : 1 ≤ m*z := Nat.mul_pos hm hz
  have h := variance_upper S hS hSid (m*z) hw z
  rw [hc] at h
  push_cast at h ⊢
  nlinarith only [h]

private def leftPart (S : Finset ℕ) (len : ℕ) : Finset ℕ :=
  S.filter fun a => a ≤ len

private def rightPart (S : Finset ℕ) (N len : ℕ) : Finset ℕ :=
  S.filter fun a => N+1 ≤ a+len

private theorem endpoint_mass (S : Finset ℕ) (N u t len : ℕ)
    (hu : 0 < u) (ht : 10000 ≤ t) (hlen : u ≤ 25*len)
    (hvariance : variance S N u t ≤ (u : ℝ)*t)
    (U P : Finset ℕ) (hU : U ⊆ Icc 1 (N+u)) (hcard : U.card = len)
    (hs : ∀ e ∈ U, window S u e ⊆ P) : (9 / 10 : ℝ)*t ≤ P.card := by
  by_contra! hP
  have hlow := variance_lower S N u t U hU (((t : ℝ)/10)^2) (by
    intro e he
    have hcount : (windowCount S u e : ℝ) ≤ P.card :=
      Nat.cast_le.mpr (card_le_card (hs e he))
    have hdev : (t : ℝ)/10 ≤ t - windowCount S u e := by linarith
    calc
      _ ≤ ((t : ℝ)-windowCount S u e)^2 := pow_le_pow_left₀ (by positivity) hdev 2
      _ = _ := by ring)
  rw [hcard] at hlow
  have ht' : (5000 : ℝ) ≤ t := by exact_mod_cast (show 5000 ≤ t by omega)
  have hpow : (50 : ℝ)*t ≤ ((t : ℝ)/10)^2 := by
    have hp := mul_le_mul_of_nonneg_right ht' (show (0:ℝ) ≤ t by positivity)
    nlinarith only [hp]
  have hlen' : (u : ℝ)/25 ≤ len := by
    have h : (u : ℝ) ≤ 25*(len : ℝ) := by exact_mod_cast hlen
    linarith
  have hcontr : 2*(u : ℝ)*t ≤ variance S N u t := by
    calc
      _ = ((u : ℝ)/25)*(50*t) := by ring
      _ ≤ (len : ℝ)*((t : ℝ)/10)^2 := mul_le_mul hlen' hpow (by positivity) (by positivity)
      _ ≤ _ := hlow
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hup : (0 : ℝ) < u := by exact_mod_cast hu
  have huT : 0 < (u : ℝ)*t := mul_pos hup htpos
  linarith only [hvariance, hcontr, huT]

private theorem masses_at_ends (S : Finset ℕ) (N u t len : ℕ)
    (hu : 0 < u) (ht : 10000 ≤ t) (hlen : u ≤ 25*len)
    (hsmall : len ≤ u) (hvariance : variance S N u t ≤ (u : ℝ)*t) :
    (9 / 10 : ℝ)*t ≤ (leftPart S len).card ∧
    (9 / 10 : ℝ)*t ≤ (rightPart S N len).card := by
  constructor
  · apply endpoint_mass S N u t len hu ht hlen hvariance (Icc 1 len) (leftPart S len)
    · intro e he
      rw [mem_Icc] at he ⊢
      omega
    · rw [Nat.card_Icc]
      omega
    · intro e he a ha
      obtain ⟨_, he'⟩ := mem_Icc.mp he
      obtain ⟨haS, ha₁, _⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨haS, ha₁.trans he'⟩
  · let U := Icc (N+u-len+1) (N+u)
    apply endpoint_mass S N u t len hu ht hlen hvariance U (rightPart S N len)
    · intro e he
      rw [mem_Icc] at he ⊢
      omega
    · rw [Nat.card_Icc]
      omega
    · intro e he a ha
      obtain ⟨he₁, _⟩ := mem_Icc.mp he
      obtain ⟨haS, _, ha₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨haS, by omega⟩

private theorem half_variance_lower (S : Finset ℕ) {N t v len : ℕ} (hS : S ⊆ Icc 1 N)
    (hpos : 1 ≤ len) (hlen : len ≤ v) (hv : v < N) {s : ℝ} (hs : s ≤ (t : ℝ)/2)
    (hleft : (9/10 : ℝ)*t ≤ (leftPart S len).card)
    (hright : (9/10 : ℝ)*t ≤ (rightPart S N len).card) :
    2*((v : ℝ)-len+1)*(((2/5 : ℝ)*t)^2) ≤ variance S N v s := by
  let L := Icc len v
  let R := Icc N (N+v-len)
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro e heL heR
    rw [mem_Icc] at heL heR
    omega
  have hL (e : ℕ) (he : e ∈ L) : leftPart S len ⊆ window S v e := by
    intro a ha
    obtain ⟨haS, haL⟩ := mem_filter.mp ha
    obtain ⟨ha₀, _⟩ := mem_Icc.mp (hS haS)
    obtain ⟨_, _⟩ := mem_Icc.mp he
    exact mem_filter.mpr ⟨haS, by change a ≤ e ∧ e < a+v; omega⟩
  have hR (e : ℕ) (he : e ∈ R) : rightPart S N len ⊆ window S v e := by
    intro a ha
    obtain ⟨haS, haR⟩ := mem_filter.mp ha
    obtain ⟨_, ha₁⟩ := mem_Icc.mp (hS haS)
    obtain ⟨he₀, he₁⟩ := mem_Icc.mp he
    have h : N+1 ≤ a+len := haR
    exact mem_filter.mpr ⟨haS, by change a ≤ e ∧ e < a+v; omega⟩
  have hsub : L ∪ R ⊆ Icc 1 (N+v) := by
    intro e he
    rcases mem_union.mp he with hl | hr
    · obtain ⟨_, _⟩ := mem_Icc.mp hl
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, _⟩ := mem_Icc.mp hr
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hpoint (e : ℕ) (he : e ∈ L ∪ R) :
      (((2/5 : ℝ)*t)^2) ≤ ((windowCount S v e : ℝ)-s)^2 := by
    have hcount : (9/10 : ℝ)*t ≤ windowCount S v e := by
      rcases mem_union.mp he with h | h
      · exact hleft.trans (Nat.cast_le.mpr (card_le_card (hL e h)))
      · exact hright.trans (Nat.cast_le.mpr (card_le_card (hR e h)))
    have hdev : (2/5 : ℝ)*t ≤ (windowCount S v e : ℝ)-s := by linarith
    exact pow_le_pow_left₀ (by positivity) hdev 2
  have hh := variance_lower S N v s (L ∪ R) hsub (((2/5 : ℝ)*t)^2) hpoint
  have hcard : (L ∪ R).card = 2*(v+1-len) := by
    rw [card_union_of_disjoint hdisj]
    change (Icc len v).card + (Icc N (N+v-len)).card = _
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  rw [hcard] at hh
  push_cast [Nat.cast_sub (by omega : len ≤ v+1)] at hh
  simpa only [add_sub_right_comm] using hh

private theorem refinedCardBound (S : Finset ℕ) (m : ℕ) (hm : 100000000 ≤ m)
    (hS : S ⊆ Icc 1 (m^2)) (hSid : IsSidon (S : Set ℕ))
    (hrough : (S.card : ℝ) ≤ (m : ℝ)+Real.sqrt m+1) :
    (S.card : ℝ) ≤ (m : ℝ)+Real.sqrt m := by
  let t := Nat.sqrt m
  let u := m*t
  let s := t/2
  let v := m*s
  let len := u/20
  have ht : 10000 ≤ t := Nat.le_sqrt'.mpr (by simpa using hm)
  have hr₁ : (t : ℝ) ≤ Real.sqrt m := by
    calc
      _ = Real.sqrt ((t : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' m)
  have hr₂ : Real.sqrt m < (t : ℝ)+1 := by
    calc
      _ < Real.sqrt (((t : ℝ)+1)^2) := (Real.sqrt_lt_sqrt_iff (by positivity)).mpr (by
        exact_mod_cast Nat.lt_succ_sqrt' m)
      _ = _ := Real.sqrt_sq (by positivity)
  by_contra! hlt
  have hc : S.card = m+t+1 := by
    have h₁ : (m+t : ℝ) < S.card := by linarith
    have h₂ : (S.card : ℝ) < (m+t+2 : ℝ) := by linarith
    exact_mod_cast (by
      have ha : m+t < S.card := by exact_mod_cast h₁
      have hb : S.card < m+t+2 := by exact_mod_cast h₂
      omega : S.card = m+t+1)
  have htR : (10000 : ℝ) ≤ t := by exact_mod_cast ht
  have hmUpper : (m : ℝ) ≤ (t : ℝ)^2+2*t := by
    exact_mod_cast (by simpa only [pow_two, two_mul, add_assoc] using Nat.sqrt_le_add m :
      m ≤ t^2+2*t)
  have hm₁ : 1 ≤ m := by omega
  have ht₁ : 1 ≤ t := by omega
  have hs₁ : 1 ≤ s := by dsimp [s]; omega
  have hu : 0 < u := Nat.mul_pos hm₁ ht₁
  have huBig : 1000 ≤ u := by
    dsimp [u]
    have hh := Nat.mul_le_mul_right t hm₁
    omega
  have hlenUpper : len ≤ u := Nat.div_le_self _ _
  have hlen25 : u ≤ 25*len := by dsimp [len]; omega
  have hlen₁ : 1 ≤ len := by dsimp [len]; omega
  have hlenR : (len : ℝ) ≤ (u : ℝ)/20 := Nat.cast_div_le
  have hsUpper : (s : ℝ) ≤ (t : ℝ)/2 := Nat.cast_div_le
  have hsLower : (499/1000 : ℝ)*t ≤ s := by
    have hn : t ≤ 2*s+1 := by dsimp [s]; omega
    have h := (show (t : ℝ) ≤ 2*(s : ℝ)+1 by exact_mod_cast hn)
    linarith
  have hvUpper : (v : ℝ) ≤ (u : ℝ)/2 := by
    push_cast [v,u]
    nlinarith [mul_le_mul_of_nonneg_left hsUpper (show (0 : ℝ) ≤ m by positivity)]
  have hvLower : (499/1000 : ℝ)*u ≤ v := by
    push_cast [v,u]
    nlinarith [mul_le_mul_of_nonneg_left hsLower (show (0 : ℝ) ≤ m by positivity)]
  have hlenv : len ≤ v := by
    exact_mod_cast (show (len : ℝ) ≤ v by linarith [show (0 : ℝ) ≤ u by positivity])
  have hvN : v < m^2 := by
    have hsu : s ≤ t := Nat.div_le_self _ _
    have htm : t < m := Nat.sqrt_lt_self (by omega)
    change m*s < m^2
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (hsu.trans_lt htm) hm₁
  have hlong : variance S (m^2) u t ≤ (u : ℝ)*t := by
    refine (square_variance_bound S m t t hm₁ ht₁ hS hSid hc).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hmUpper]) (by positivity)
  obtain ⟨hleft,hright⟩ :=
    masses_at_ends S (m^2) u t len hu ht hlen25 hlenUpper hlong
  have hsmallBound : variance S (m^2) v s ≤ (13/100 : ℝ)*u*t^2 := by
    have htDiff : (0:ℝ) ≤ (t : ℝ)-s := by linarith
    have hts : (t : ℝ)-s ≤ (501/1000 : ℝ)*t := by linarith
    have hsq := pow_le_pow_left₀ htDiff hts 2
    have hsmall : 3*(t : ℝ) ≤ (3/10000 : ℝ)*t^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right htR (show (0 : ℝ) ≤ t by positivity)]
    have hcoeff : (m : ℝ)+t-(2*(t : ℝ)+2-s)*s ≤ (26/100 : ℝ)*t^2 := by
      nlinarith only [hmUpper, hsq, hsmall, show (0 : ℝ) ≤ s by positivity]
    calc
      _ ≤ (v : ℝ)*((m : ℝ)+t-(2*(t : ℝ)+2-s)*s) :=
        square_variance_bound S m t s hm₁ hs₁ hS hSid hc
      _ ≤ (v : ℝ)*((26/100 : ℝ)*t^2) := mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ ≤ ((u : ℝ)/2)*((26/100 : ℝ)*t^2) := mul_le_mul_of_nonneg_right hvUpper (by positivity)
      _ = _ := by ring
  have hlargeBound : (14/100 : ℝ)*u*t^2 ≤ variance S (m^2) v s := by
    have hlen' : (449/1000 : ℝ)*u ≤ (v : ℝ)-len+1 := by linarith
    calc
      _ ≤ 2*((449/1000 : ℝ)*u)*(((2/5 : ℝ)*t)^2) := by
        nlinarith only [mul_nonneg (show (0 : ℝ) ≤ u by positivity) (sq_nonneg (t : ℝ))]
      _ ≤ 2*((v : ℝ)-len+1)*(((2/5 : ℝ)*t)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen' (by norm_num)) (by positivity)
      _ ≤ _ := half_variance_lower S hS hlen₁ hlenv hvN hsUpper hleft hright
  have hpos : (0:ℝ) < (u : ℝ)*t^2 := by positivity
  nlinarith only [hsmallBound,hlargeBound,hpos]

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1.H1 := by
  refine ⟨100000000, ?_⟩
  intro m hm
  have hr (S : Finset ℕ) (hS : S ⊆ Icc 1 (m^2)) (hSid : IsSidon (S : Set ℕ)) :
      (S.card : ℝ) ≤ (m : ℝ)+Real.sqrt m := by
    apply refinedCardBound S m hm hS hSid
    exact (Nat.cast_le.mpr (OMA.R_Erdos30_erdos_30_R2.card_le_h hSid hS)).trans
      (OMA.R_Erdos30_erdos_30_R2.square_upper m)
  dsimp [Erdos30.h, Finset.maxSidonSubsetCard]
  have hsup :
      ((Icc 1 (m^2)).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).sup
        Finset.card ≤ Nat.floor ((m : ℝ)+Real.sqrt m) := by
    apply Finset.sup_le
    intro S hS
    obtain ⟨hsub,hSid⟩ := mem_filter.mp hS
    exact Nat.le_floor (hr S (mem_powerset.mp hsub) hSid)
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))
