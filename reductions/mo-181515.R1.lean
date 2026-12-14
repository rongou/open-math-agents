import OMAStatements.S_mo_181515

namespace OMA.R_mo_181515_R1
open OMA.S_mo_181515 Filter Finset
open scoped Topology Classical

/-- A logarithmic upper bound outside a set of relative density zero.
No parity information is required. -/
def H1 : Prop :=
  ∃ B : ℝ, 0 < B ∧ Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, if hp : 0 < paleyPrime i then
      (if B * Real.log (paleyPrime i) < (cliqueNumber (paleyPrime i) hp : ℝ)
        then (1:ℝ) else 0) else (0:ℝ)) / n)
    atTop (𝓝 0)

/-- Convergence for independent vertex samples at some fixed retention
probabilities arbitrarily close to one. No uniformity in q is required. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ q L : ℝ, r ≤ q ∧ q < 1 ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, if hp : 0 < paleyPrime i then
      let p := paleyPrime i
      letI : NeZero p := ⟨hp.ne'⟩
      ∑ f : ZMod p → Bool,
        let S := univ.filter (fun v => f v = true)
        let C := S.powerset.filter fun (A : Finset (ZMod p)) =>
          (A : Set (ZMod p)).Pairwise fun x y => IsSquare (x-y)
        (∏ v, if f v then q else 1-q) * (if Even (C.sup Finset.card) then 1 else 0)
      else (0:ℝ)) / n) atTop (𝓝 L)

section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem hit (q : ℝ) (A : Finset V) :
    (∑ f : V → Bool, (∏ v, if f v then q else 1-q) *
      (if A ⊆ univ.filter (fun v => f v = true) then 1 else 0)) = q ^ A.card := by
  let g := fun (v : V) (b : Bool) => (if b then q else 1-q) *
    (if v ∈ A → b = true then (1:ℝ) else 0)
  have eq (f : V → Bool) : (∏ v, if v ∈ A → f v = true then (1:ℝ) else 0) =
      if A ⊆ univ.filter (fun v => f v = true) then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun v _ => if_pos fun hv => (mem_filter.mp (h hv)).2
    · rename_i h
      obtain ⟨v,hv,hf⟩ := Finset.not_subset.mp h
      exact prod_eq_zero (mem_univ v) (if_neg fun e => hf (mem_filter.mpr ⟨mem_univ _,e hv⟩))
  calc
    _ = ∑ f : V → Bool, ∏ v, g v (f v) := by
      apply sum_congr rfl
      intro f _
      simp only [g,prod_mul_distrib,eq]
    _ = ∏ v, if v ∈ A then q else 1 := by
      rw [← Fintype.prod_sum (κ := fun _ : V => Bool) g]
      apply prod_congr rfl
      intro v _
      by_cases h : v ∈ A <;> simp [g,h]
    _ = _ := by simp

end

/-- A second-moment bound for a statistic that agrees with its fixed
value whenever at least one of a family of events occurs. -/
theorem deviations {Ω I : Type} [Fintype Ω] [Fintype I] [Nonempty I]
    (w : Ω → ℝ) (Y : I → Ω → ℝ) (f : Ω → ℝ) (c u D : ℝ)
    (hu : 0 < u) (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (mean : ∀ i, ∑ x, w x * Y i x = u)
    (pair : ∀ i, ∑ j, ∑ x, w x * (Y i x * Y j x) ≤ (Fintype.card I:ℝ)*u^2 + D*u)
    (bounded : ∀ x, |c-f x| ≤ 1) (agree : ∀ x i, Y i x ≠ 0 → c = f x) :
    |c - ∑ x, w x * f x| ≤ min 1 (D / (Fintype.card I * u)) := by
  let m := (Fintype.card I:ℝ) * u
  have hm : 0 < m := mul_pos (by exact_mod_cast Fintype.card_pos) hu
  let X := fun x => ∑ i, Y i x
  have first : ∑ x, w x * X x = m := by
    simp only [X,mul_sum]
    rw [sum_comm]
    simp [mean,m]
  have second : ∑ x, w x * (X x)^2 ≤ m^2 + D*m := by
    calc
      _ = ∑ i, ∑ j, ∑ x, w x * (Y i x * Y j x) := by
        simp only [X,pow_two,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact sum_congr rfl fun x _ => by rw [mul_comm (Y j x)]
      _ ≤ ∑ _i : I, ((Fintype.card I:ℝ)*u^2 + D*u) := sum_le_sum fun i _ => pair i
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold m; ring
  have variance : ∑ x, w x * (X x - m)^2 ≤ D*m := by
    have expand (x : Ω) : w x * (X x - m)^2 =
        w x * X x ^ 2 - 2*m*(w x * X x) + w x*m^2 := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,first,total]
    linarith
  have tr : |c - ∑ x, w x * f x| ≤ ∑ x, w x * |c-f x| := by
    have h : c - ∑ x, w x * f x = ∑ x, w x * (c-f x) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]
    rw [h]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (hw x)]
  apply tr.trans
  refine le_min ?_ ?_
  · simpa only [mul_one,total] using (sum_le_sum (s := univ)
      (fun x _ => mul_le_mul_of_nonneg_left (bounded x) (hw x)))
  · apply (le_div_iff₀ hm).mpr
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc,← pow_two,sum_mul]
    refine le_trans (b := ∑ x, w x * (X x - m)^2) (sum_le_sum ?_) variance
    intro x _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw x)
    by_cases h : c = f x
    · rw [h,sub_self,abs_zero,zero_mul]
      exact sq_nonneg _
    · have h0 : X x = 0 := sum_eq_zero fun i _ => by
        by_contra hn
        exact h (agree x i hn)
      rw [h0,zero_sub,neg_sq]
      exact mul_le_of_le_one_left (sq_nonneg _) (bounded x)

section
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

theorem overlap (A : Finset V) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (a : V) :
    let T := fun i => A.image (fun v => v + i)
    ∑ b, q ^ (T a ∪ T b).card ≤ (Fintype.card V:ℝ)*(q^A.card)^2 + (A.card:ℝ)^2*q^A.card := by
  intro T
  have size (i : V) : (T i).card = A.card := card_image_of_injective _ (add_left_injective i)
  let D := (A ×ˢ A).image (fun z => z.1 + a - z.2)
  have cardD : (D.card:ℝ) ≤ (A.card:ℝ)^2 := by
    have d : D.card ≤ A.card * A.card := card_image_le.trans (card_product A A).le
    rw [sq]; exact_mod_cast d
  calc
    _ ≤ ∑ b : V, ((q^A.card)^2 + if b ∈ D then q^A.card else 0) := by
      apply sum_le_sum
      intro b _
      split
      · apply le_add_of_nonneg_of_le (sq_nonneg _)
        apply pow_le_pow_of_le_one hq.le hq1.le
        exact (size a).symm.le.trans (card_le_card subset_union_left)
      · rename_i h
        have dis : Disjoint (T a) (T b) := by
          apply Finset.disjoint_left.mpr
          intro z ha hb
          obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
          obtain ⟨y,hy,hyx⟩ := mem_image.mp hb
          exact h (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,by
            change x + a - y = b
            rw [← hyx,add_sub_cancel_left]⟩)
        rw [card_union_of_disjoint dis,size,size,pow_add,sq,add_zero]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right cardD (pow_nonneg hq.le _)) _

theorem survives (A : Finset V) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (F : (V → Bool) → ℝ) (c : ℝ) (bound : ∀ f, |c-F f| ≤ 1)
    (agree : ∀ f i, A.image (fun v => v+i) ⊆ univ.filter (fun v => f v = true) → c = F f) :
    |c - ∑ f : V → Bool, (∏ v, if f v then q else 1-q) * F f| ≤
      min 1 ((A.card:ℝ)^2 / (Fintype.card V * q^A.card)) := by
  let T := fun i => A.image (fun v => v + i)
  let S := fun f : V → Bool => univ.filter (fun v => f v = true)
  let Y := fun (i : V) (f : V → Bool) => if T i ⊆ S f then (1:ℝ) else 0
  refine deviations _ Y F c (q^A.card) ((A.card:ℝ)^2) (pow_pos hq _) ?_ ?_ ?_ ?_ bound ?_
  · intro f
    apply prod_nonneg
    intro v _
    split
    · exact hq.le
    · exact sub_nonneg.mpr hq1.le
  · simpa using hit q (∅ : Finset V)
  · intro i
    have h : (T i).card = A.card := card_image_of_injective _ (add_left_injective i)
    exact (hit q (T i)).trans (congrArg (fun k : ℕ => q^k) h)
  · intro i
    refine le_trans (sum_le_sum ?_) (overlap A q hq hq1 i)
    intro j _
    apply le_of_eq
    refine Eq.trans ?_ (hit q (T i ∪ T j))
    apply sum_congr rfl
    intro f _
    change _ * (Y i f * Y j f) = _ * (if T i ∪ T j ⊆ S f then 1 else 0)
    by_cases h : T i ⊆ S f <;> simp [Y,union_subset_iff,h]
  · intro f i h
    apply agree f i
    exact of_not_not fun e => h (if_neg e)

end

theorem finite_bound (p : ℕ) (hp : 0 < p) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    letI : NeZero p := ⟨hp.ne'⟩
    let k := cliqueNumber p hp
    |(if Even k then (1:ℝ) else 0) - ∑ f : ZMod p → Bool,
      let S := univ.filter (fun v => f v = true)
      let C := S.powerset.filter fun (A : Finset (ZMod p)) =>
        (A : Set (ZMod p)).Pairwise fun x y => IsSquare (x-y)
      (∏ v, if f v then q else 1-q) * (if Even (C.sup Finset.card) then 1 else 0)| ≤
        min 1 ((k:ℝ)^2 / (p * q^k)) := by
  let : NeZero p := ⟨hp.ne'⟩
  let C := fun S : Finset (ZMod p) => S.powerset.filter fun (A : Finset (ZMod p)) =>
    (A : Set (ZMod p)).Pairwise fun x y => IsSquare (x-y)
  let k := cliqueNumber p hp
  have hn : (C univ).Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨A,hA,hk⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  change k = A.card at hk
  let S := fun f : ZMod p → Bool => univ.filter (fun v => f v = true)
  let F := fun f : ZMod p → Bool => if Even ((C (S f)).sup Finset.card) then (1:ℝ) else 0
  have h := (mem_filter.mp hA).2
  have same (f : ZMod p → Bool) (i : ZMod p)
      (sub : A.image (fun v => v+i) ⊆ S f) : k = (C (S f)).sup Finset.card := by
    apply le_antisymm
    · rw [hk,← card_image_of_injective A (add_left_injective i)]
      apply le_sup (f := Finset.card)
      refine mem_filter.mpr ⟨mem_powerset.mpr sub,?_⟩
      intro x hx y hy ne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [add_sub_add_right_eq_sub]
      exact h ha hb (fun e => ne (by rw [e]))
    · change _ ≤ (C univ).sup Finset.card
      apply Finset.sup_le
      intro B hB
      exact le_sup (f := Finset.card) (mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ B),(mem_filter.mp hB).2⟩)
  have res := survives A q hq hq1 F (if Even k then 1 else 0)
    (by intro f; unfold F; split <;> split <;> norm_num)
    (by intro f i sub; unfold F; rw [same f i sub])
  rw [ZMod.card,← hk] at res
  exact res

open Real

theorem size_bound (k : ℕ) (p B q : ℝ) (hp : 0 < p) (hB : 0 < B)
    (hq : exp (-(1 / (2*B))) ≤ q) :
    min 1 ((k:ℝ)^2 / (p*q^k)) ≤
      (if B*log p < k then 1 else 0) + (2*B)^2 * ((log p/2)^2 * exp (-(log p/2))) := by
  split
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    have low : exp (-(log p/2)) ≤ q^k := by
      refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hq k)
      rw [← Real.exp_nat_mul,exp_le_exp]
      have hk := le_of_not_gt h
      field_simp
      linarith
    have den : exp (log p/2) ≤ p*q^k := by
      calc
        _ = exp (log p) * exp (-(log p/2)) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := by rw [exp_log hp]; exact mul_le_mul_of_nonneg_left low hp.le
    rw [zero_add]
    apply (min_le_right _ _).trans
    calc
      _ ≤ (B*log p)^2 / exp (log p/2) := by
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg k) (le_of_not_gt h) _)
          (exp_pos _) den
      _ = _ := by rw [exp_neg];ring

theorem smooth_error (B : ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n,
      (2*B)^2 * ((log (paleyPrime i)/2)^2 * exp (-(log (paleyPrime i)/2)))) / (n:ℝ))
      atTop (𝓝 0) := by
  have prm : Tendsto paleyPrime atTop atTop :=
    (Nat.nth_strictMono (p := fun p => p.Prime ∧ p % 4 = 1)
      (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide))).tendsto_atTop
  have t : Tendsto (fun i => log (paleyPrime i)/2) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp prm)).atTop_div_const (by norm_num)
  have a := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp t).const_mul ((2*B)^2)
  rw [mul_zero] at a
  simpa only [div_eq_inv_mul,Function.comp_apply] using a.cesaro

theorem average (a b e h : ℕ → ℝ) (L : ℝ)
    (he : Tendsto (fun n : ℕ => (∑ i ∈ range n, e i) / n) atTop (𝓝 0))
    (hh : Tendsto (fun n : ℕ => (∑ i ∈ range n, h i) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => (∑ i ∈ range n, b i) / n) atTop (𝓝 L))
    (point : ∀ i, |a i - b i| ≤ e i + h i) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / n) atTop (𝓝 L) := by
  have t : Tendsto (fun n : ℕ => (∑ i ∈ range n, (a i - b i)) / n) atTop (𝓝 0) := by
    have z := he.add hh
    rw [zero_add] at z
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
      (fun i => norm_nonneg _) ?_
    intro n
    simp only [sub_zero, Real.norm_eq_abs,abs_div, Nat.abs_cast,← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => point i)
  simpa only [sum_sub_distrib,sub_div,sub_add_cancel,zero_add] using t.add hb
theorem main : H1 → H2 → type_of% @OMA.S_mo_181515.main := by
  rintro ⟨B,hB,tail⟩ samples
  let r := exp (-(1/(2*B)))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨q,L,hq,hq1,limit⟩ := samples r (exp_pos _) hr
  have pos : 0 < q := (exp_pos _).trans_le hq
  let a := fun i : ℕ =>
    if (if hp : 0 < paleyPrime i then Even (cliqueNumber (paleyPrime i) hp) else False)
    then (1:ℝ) else 0
  let b := fun i : ℕ => if hp : 0 < paleyPrime i then
      let p := paleyPrime i
      letI : NeZero p := ⟨hp.ne'⟩
      ∑ f : ZMod p → Bool,
        let S := univ.filter (fun v => f v = true)
        let C := S.powerset.filter fun (A : Finset (ZMod p)) =>
          (A : Set (ZMod p)).Pairwise fun x y => IsSquare (x-y)
        (∏ v, if f v then q else 1-q) * (if Even (C.sup Finset.card) then 1 else 0)
      else (0:ℝ)
  let e := fun i : ℕ => if hp : 0 < paleyPrime i then
      (if B * Real.log (paleyPrime i) < (cliqueNumber (paleyPrime i) hp : ℝ)
        then (1:ℝ) else 0) else (0:ℝ)
  let h := fun i : ℕ =>
    (2*B)^2 * ((log (paleyPrime i)/2)^2 * exp (-(log (paleyPrime i)/2)))
  have point : ∀ i, |a i - b i| ≤ e i + h i := by
    intro i
    by_cases hp : 0 < paleyPrime i
    · simp only [a,b,e,dif_pos hp]
      exact (finite_bound _ hp q pos hq1).trans
        (size_bound _ _ B q (by exact_mod_cast hp) hB hq)
    · simp only [a,b,e,dif_neg hp,if_false,sub_zero,abs_zero,zero_add]
      unfold h
      positivity
  refine ⟨L,?_⟩
  have eq : evenCliqueProportion = fun n : ℕ => (∑ i ∈ range n, a i) / n := by
    funext n
    unfold evenCliqueProportion a
    rw [sum_boole]
  rw [eq]
  exact average a b e h L tail (smooth_error B) limit point

end OMA.R_mo_181515_R1
