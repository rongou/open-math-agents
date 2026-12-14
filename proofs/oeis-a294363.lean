import OMAStatements.S_oeis_a294363
namespace OMA.S_oeis_a294363
open Finset Filter
open Finset Filter Real

private theorem pc_nonneg (m n) : 0 ≤ powerCoeff m n := by
  induction m generalizing n with
  | zero => simp [powerCoeff]; split <;> norm_num
  | succ m ih => exact sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (ih k)
private theorem pc_one (n : ℕ) : powerCoeff 1 n = n.divisors.card := by
  change (∑ k ∈ range (n+1), ((n-k).divisors.card:ℝ) * (if k=0 then 1 else 0)) = _
  simp [mul_ite]
private theorem ordinary_pos (n) : 0 < ordinary n := by
  cases n with
  | zero => simp [ordinary,powerCoeff]
  | succ n =>
    apply sum_pos' (fun i _ => div_nonneg (pc_nonneg _ _) (by positivity))
    refine ⟨1,mem_range.2 (by omega),?_⟩
    rw [pc_one]
    exact div_pos (by exact_mod_cast card_pos.2 ⟨1,Nat.one_mem_divisors.2 (by omega)⟩) (by positivity)
private def pref (g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), g j
/-- The finite triangular sum, first by total and then by its first index. -/
private theorem pref_conv (g h : ℕ → ℝ) (n : ℕ) :
    pref (fun l => ∑ k ∈ range (l+1), h (l-k)*g k) n =
    ∑ k ∈ range (n+1), g k*pref h (n-k) := by
  induction n with
  | zero => simp [pref,mul_comm]
  | succ n ih =>
    unfold pref at *
    rw [Finset.sum_range_succ,ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.reduceAdd, sum_range_one]
    have ee : (∑ k ∈ range (n+1), g k * (∑ j ∈ range (n+1-k+1), h j)) =
        (∑ k ∈ range (n+1), g k * (∑ j ∈ range (n-k+1), h j)) +
        ∑ k ∈ range (n+1), g k*h (n+1-k) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro k hk
      have hk' := mem_range.mp hk
      rw [show n+1-k+1=(n-k+1)+1 by omega,Finset.sum_range_succ,mul_add]
      rw [show n+1-k=n-k+1 by omega]
    rw [ee,Finset.sum_range_succ (f := fun k => h (n+1-k)*g k)]
    simp [mul_comm,add_assoc]
/-- Reindex positive divisors by their complementary factors. -/
private theorem divisor_sum (w : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k.divisors.card:ℝ)*w k) =
    ∑ d ∈ Icc 1 n, ∑ j ∈ Icc 1 (n/d), w (d*j) := by
  classical
  have term (k) (hk : k ∈ Icc 1 n) : (k.divisors.card:ℝ)*w k =
      ∑ d ∈ Icc 1 n, if d ∣ k then w k else 0 := by
    rw [← sum_filter]
    have he : (Icc 1 n).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      obtain ⟨hk1,hkn⟩ := mem_Icc.1 hk
      constructor
      · rintro ⟨_,h⟩; exact ⟨h,by omega⟩
      · rintro ⟨h,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hkn⟩,h⟩
    simp [he]
  rw [sum_congr rfl term,Finset.sum_comm]
  apply sum_congr rfl; intro d hd
  have hd' : 0<d := (mem_Icc.1 hd).1
  rw [← sum_filter]
  symm
  apply sum_of_injOn (fun j => d*j)
  · intro j _ j' _ e; exact Nat.eq_of_mul_eq_mul_left hd' e
  · intro j hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hd' (mem_Icc.1 hj).1,
      by have h := (Nat.le_div_iff_mul_le hd').1 (mem_Icc.1 hj).2; simpa [Nat.mul_comm] using h⟩,dvd_mul_right _ _⟩
  · intro k hk hne
    obtain ⟨hk1,hdvd⟩ := mem_filter.1 hk
    obtain ⟨j,rfl⟩ := hdvd
    exfalso
    apply hne
    refine ⟨j,mem_Icc.2 ⟨?_,?_⟩,rfl⟩
    · by_contra! he
      have hj : j=0 := by omega
      have hh := (mem_Icc.1 hk1).1
      simp [hj] at hh
    · apply (Nat.le_div_iff_mul_le hd').2
      simpa [Nat.mul_comm] using (mem_Icc.1 hk1).2
  · simp

private def divisorWeight (k : ℕ) : ℝ := k.divisors.card
private theorem range_to_Icc {F : ℕ → ℝ} (h0 : F 0=0) (n : ℕ) :
    (∑ i ∈ range (n+1), F i) = ∑ i ∈ Icc 1 n, F i := by
  rw [Nat.range_succ_eq_Icc_zero, ← sum_erase_add _ _ (mem_Icc.2 ⟨le_rfl,Nat.zero_le _⟩),
      h0,add_zero]
  congr 1
private theorem sum_harmonic (n : ℕ) : ∑ j ∈ Icc 1 n, (j:ℝ)⁻¹ = (harmonic n:ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; rfl
private theorem pref_divisors {M n : ℕ} (hm : M ≤ n) :
    n*(log (M+1)-1) ≤ pref divisorWeight n := by
  have hlog := log_add_one_le_harmonic M
  push_cast at hlog
  have hbase : (n:ℝ)*(harmonic M:ℝ) - M ≤ pref divisorWeight n := by
    calc
      _ = ∑ j ∈ Icc 1 M, ((n:ℝ)/j-1) := by
        rw [sum_sub_distrib,show (∑ j ∈ Icc 1 M, (n:ℝ)/j) = n*(harmonic M:ℝ) by
          simp_rw [div_eq_mul_inv]; rw [← mul_sum,sum_harmonic]]
        simp
      _ ≤ ∑ j ∈ Icc 1 M, ((n/j:ℕ):ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' : 0<j := (mem_Icc.1 hj).1
        have hh : n < (n/j+1)*j := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n hj'
        have hhr : (n:ℝ) < (((n/j:ℕ):ℝ)+1)*j := mod_cast hh
        have hjr : (0:ℝ)<j := mod_cast hj'
        linarith [(div_lt_iff₀ hjr).2 hhr]
      _ ≤ ∑ j ∈ Icc 1 n, ((n/j:ℕ):ℝ) := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_Icc.2 ⟨(mem_Icc.1 hj).1,(mem_Icc.1 hj).2.trans hm⟩) (by intros; positivity)
      _ = pref divisorWeight n := by
        have h := divisor_sum (fun _ => 1) n
        unfold pref; rw [range_to_Icc (F := divisorWeight) (by simp [divisorWeight])]; simpa [divisorWeight] using h.symm
  have hh : (M:ℝ) ≤ n := mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]
private def step (M : ℕ) (c : ℝ) (n : ℕ) := if M≤n then c else 0
private theorem pref_step_le {M : ℕ} {c : ℝ} (hc : 0≤c) (hc' : c≤log (M+1)-1) (n : ℕ) :
    pref (step M c) n ≤ pref divisorWeight n := by
  by_cases h : M≤n
  · have hM : 0 < M := by
      by_contra! e
      have hm : M=0 := by omega
      rw [hm] at hc'; norm_num at hc'; linarith
    have he : pref (step M c) n = ((n+1-M:ℕ):ℝ)*c := by
      unfold pref step
      rw [← sum_filter]
      have seteq : (range (n+1)).filter (fun k => M≤k) = Icc M n := by ext k; simp; omega
      simp [seteq]
    rw [he]
    exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1-M ≤ n by omega)) hc).trans
      (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg n))).trans (pref_divisors h)
  · have he : pref (step M c) n = 0 := by
      apply sum_eq_zero; intro k hk; exact if_neg (by have := mem_range.mp hk; omega)
    rw [he]; exact sum_nonneg (fun k _ => Nat.cast_nonneg _)
private theorem pref_swap (g h : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), g k*pref h (n-k)) = ∑ k ∈ range (n+1), h k*pref g (n-k) := by
  rw [← pref_conv, ← pref_conv]
  apply sum_congr rfl; intro l _
  dsimp only
  rw [← sum_range_reflect (fun k => g (l-k)*h k)]
  apply sum_congr rfl; intro k hk
  have := mem_range.mp hk
  simp only [Nat.add_sub_cancel]
  rw [show l-(l-k)=k by omega,mul_comm]
private theorem pc_pref_lower {M : ℕ} {c : ℝ} (hc : 0≤c) (hc' : c≤log (M+1)-1) (m l : ℕ) :
    c^m*((l+m).choose m : ℝ) ≤ pref (powerCoeff m) (m*M+l) := by
  induction m generalizing l with
  | zero => simp [pref,powerCoeff]
  | succ m ih =>
    let n := (m+1)*M+l
    change _ ≤ pref (fun j => ∑ k ∈ range (j+1), divisorWeight (j-k)*powerCoeff m k) n
    rw [pref_conv]
    calc
      _ = ∑ j ∈ range (l+1), c*(c^m*((l-j+m).choose m:ℝ)) := by
        rw [← sum_range_reflect (fun j => c*(c^m*((l-j+m).choose m:ℝ)))]
        have hh : (∑ j ∈ range (l+1), c*(c^m*((l-(l+1-1-j)+m).choose m:ℝ))) =
            c^(m+1) * ∑ j ∈ range (l+1), ((j+m).choose m:ℝ) := by
          rw [mul_sum]; apply sum_congr rfl; intro j hj
          rw [show l-(l+1-1-j)=j by have := mem_range.mp hj; omega,pow_succ]; ring
        rw [hh]; congr 1; exact_mod_cast (Nat.sum_range_add_choose l m).symm
      _ ≤ ∑ j ∈ range (l+1), step M c (M+j)*pref (powerCoeff m) (n-(M+j)) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' := mem_range.mp hj
        have he : n-(M+j)=m*M+(l-j) := by dsimp [n]; rw [Nat.succ_mul]; omega
        simp only [step, Nat.le_add_right, ite_true,he]
        exact mul_le_mul_of_nonneg_left (ih (l-j)) hc
      _ ≤ ∑ k ∈ range (n+1), step M c k*pref (powerCoeff m) (n-k) := by
        let G (k : ℕ) := step M c k*pref (powerCoeff m) (n-k)
        change (∑ j ∈ range (l+1), G (M+j)) ≤ ∑ k ∈ range (n+1), G k
        rw [← sum_image (g := (fun j => M+j)) (f := G) (by intro i _ j _ h; exact Nat.add_left_cancel h)]
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk; obtain ⟨j,hj,rfl⟩ := mem_image.1 hk
          apply mem_range.2; have := mem_range.mp hj; dsimp [n]; rw [Nat.succ_mul]; omega
        · intro k _ _; apply mul_nonneg _ (sum_nonneg (fun j _ => pc_nonneg m j))
          unfold step; split <;> positivity
      _ ≤ _ := by
        rw [pref_swap]; exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
          (pref_step_le hc hc' _) (pc_nonneg _ _))
private theorem lower (n m M : ℕ) (c : ℝ) (hc : 0≤c) (hc' : c≤log (M+1)-1)
    (hn : m*M+1≤n) (hm : m+1≤n) :
    (c*((n-1-m*M:ℕ):ℝ))^m / ((m.factorial:ℝ)*(m+1).factorial) ≤ ordinary n := by
  let l := n-1-m*M
  have hel : m*M+l=n-1 := by dsimp [l]; omega
  have ha := pc_pref_lower hc hc' m l
  rw [hel] at ha
  have hbin : (l:ℝ)^m / (m.factorial:ℝ) ≤ ((l+m).choose m:ℝ) := by
    have hb := Nat.pow_le_choose (α := ℝ) m (l+m)
    rw [show l+m+1-m=l+1 by omega] at hb
    exact (div_le_div_of_nonneg_right (by gcongr; exact_mod_cast Nat.le_succ l) (by positivity)).trans hb
  have hlast : pref (powerCoeff m) (n-1) ≤ powerCoeff (m+1) n := by
    calc
      _ ≤ ∑ k ∈ range (n-1+1), ((n-k).divisors.card:ℝ)*powerCoeff m k := by
        apply Finset.sum_le_sum; intro k hk
        have hk' := mem_range.mp hk
        have hp : 0<(n-k).divisors.card := card_pos.2 ⟨1,Nat.one_mem_divisors.2 (by omega)⟩
        exact le_mul_of_one_le_left (pc_nonneg _ _) (by exact_mod_cast hp)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (pc_nonneg _ _))
  calc
    _ = (c^m * ((l:ℝ)^m/m.factorial)) / (m+1).factorial := by rw [mul_pow]; ring
    _ ≤ powerCoeff (m+1) n / (m+1).factorial := by
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hbin (pow_nonneg hc _)).trans
        (ha.trans hlast)) (by positivity)
    _ ≤ _ := single_le_sum (f := fun m => powerCoeff m n / (m.factorial:ℝ))
      (fun i _ => div_nonneg (pc_nonneg _ _) (by positivity)) (mem_range.2 (by omega))

private def value (q : ℝ) (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range (n+1), f k*q^k
private theorem val_nonneg {q : ℝ} (hq : 0≤q) {f : ℕ → ℝ} (hf : ∀ j, 0≤f j) (n) :
    0 ≤ value q f n := sum_nonneg (fun _ _ => mul_nonneg (hf _) (pow_nonneg hq _))
private theorem val_pow (q : ℝ) (hq : 0≤q) (m n : ℕ) :
    value q (powerCoeff m) n ≤ (value q divisorWeight n)^m := by
  induction m with
  | zero => simp [value,powerCoeff,ite_mul]
  | succ m ih =>
    have h1 : value q (powerCoeff (m+1)) n =
        pref (fun l => ∑ k ∈ range (l+1),
          (divisorWeight (l-k)*q^(l-k))*(powerCoeff m k*q^k)) n := by
      apply sum_congr rfl; intro l hl
      rw [powerCoeff,sum_mul]
      apply sum_congr rfl; intro k hk
      have he : q^l=q^(l-k)*q^k := by rw [← pow_add]; congr 1; have := mem_range.mp hk; omega
      rw [he]; unfold divisorWeight; ring
    rw [h1,pref_conv (fun k => powerCoeff m k*q^k) (fun k => divisorWeight k*q^k),pow_succ]
    calc
      _ ≤ ∑ k ∈ range (n+1), (powerCoeff m k*q^k)*value q divisorWeight n := by
        apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pc_nonneg _ _) (pow_nonneg hq _))
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
      _ = value q (powerCoeff m) n * value q divisorWeight n := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (val_nonneg hq (fun k => Nat.cast_nonneg _) _)
private theorem coeff_bound (q : ℝ) (hq : 0≤q) (n : ℕ) :
    ordinary n*q^n ≤ exp (value q divisorWeight n) := by
  rw [ordinary,sum_mul]
  refine (Finset.sum_le_sum ?_).trans (sum_le_exp_of_nonneg
    (val_nonneg hq (fun j => Nat.cast_nonneg _) n) (n+1))
  intro m _
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (?_ : powerCoeff m n*q^n ≤ (value q divisorWeight n)^m) (by positivity)
  exact (single_le_sum (f := fun k => powerCoeff m k*q^k)
    (fun i _ => mul_nonneg (pc_nonneg _ _) (pow_nonneg hq _))
    (mem_range.2 (Nat.lt_succ_self n))).trans (val_pow q hq m n)
private theorem geom_positive (v : ℝ) (hv : 0≤v) (hv' : v<1) (n : ℕ) :
    (∑ j ∈ Icc 1 n, v^j) ≤ v/(1-v) := by
  have hi : (Icc 1 n).image (fun j => j-1) ⊆ range n := by
    intro k hk; obtain ⟨j,hj,rfl⟩ := mem_image.1 hk; have hj' := mem_Icc.1 hj; apply mem_range.2; omega
  have eq : (∑ j ∈ Icc 1 n, v^j) = ∑ j ∈ (Icc 1 n).image (fun j => j-1), v*v^j := by
    rw [sum_image]
    · apply sum_congr rfl; intro j hj
      rw [← pow_succ']; congr 1; have := mem_Icc.1 hj; omega
    · intro i hi j hj he; change i-1=j-1 at he; have := mem_Icc.1 hi; have := mem_Icc.1 hj; omega
  rw [eq,div_eq_mul_inv]
  calc
    _ ≤ ∑ j ∈ range n, v*v^j := sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
    _ = v*∑ j ∈ range n, v^j := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hv
      rw [← tsum_geometric_of_lt_one hv hv']
      exact (hasSum_geometric_of_lt_one hv hv').summable.sum_le_tsum _ (fun j _ => pow_nonneg hv j)
private theorem lambert (n : ℕ) (T : ℝ) (hT : 1≤T) :
    value (exp (-1/T)) divisorWeight n ≤ T*(3+log T) := by
  have hT' : 0<T := by linarith
  let q := exp (-1/T)
  have hq : 0<q := exp_pos _
  have hq' : q<1 := by apply exp_lt_one_iff.2; exact div_neg_of_neg_of_pos (by norm_num) hT'
  let M := ⌊T⌋₊
  have eq (d : ℕ) : q^d = exp (-(d:ℝ)/T) := by
    dsimp [q]; rw [← exp_nat_mul]; congr 1; ring
  have term (d : ℕ) (hd : 0<d) : q^d/(1-q^d) = 1/(exp ((d:ℝ)/T)-1) := by
    have hpos : (0:ℝ)<d := mod_cast hd
    have he := one_lt_exp_iff.2 (div_pos hpos hT')
    rw [eq,neg_div,exp_neg]; field_simp
  have head (d : ℕ) (hd : 0<d) : q^d/(1-q^d) ≤ T/d := by
    rw [term _ hd]
    have hpos : (0:ℝ)<d := mod_cast hd
    have e := add_one_le_exp ((d:ℝ)/T)
    have hden : 0<exp ((d:ℝ)/T)-1 := sub_pos.2 (one_lt_exp_iff.2 (div_pos hpos hT'))
    apply (div_le_div_iff₀ hden hpos).2
    have hh := (div_le_iff₀ hT').1 (show (d:ℝ)/T ≤ exp ((d:ℝ)/T)-1 by linarith)
    linarith
  have tail (d : ℕ) (hd : M<d) : q^d/(1-q^d) ≤ 2*q^d := by
    have hd' : T < d := (Nat.floor_lt (by linarith : 0≤T)).1 hd
    have hden : 2 ≤ exp ((d:ℝ)/T) := by
      have := add_one_le_exp ((d:ℝ)/T); have := (one_lt_div hT').2 hd'; linarith
    have hqd : q^d ≤ 1/2 := by
      rw [eq,neg_div,exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hden
    apply (div_le_iff₀ (by linarith : 0<1-q^d)).2
    nlinarith [mul_nonneg (pow_nonneg hq.le d) (show 0≤1-2*q^d by linarith)]
  have qgeom : q/(1-q) ≤ T := by simpa using head 1 (by decide)
  have h1 : value q divisorWeight n ≤ ∑ d ∈ Icc 1 n, q^d/(1-q^d) := by
    unfold value
    rw [range_to_Icc (F := fun k => divisorWeight k * q^k) (by simp [divisorWeight])]
    change (∑ k ∈ Icc 1 n, (k.divisors.card:ℝ)*q^k) ≤ _
    rw [divisor_sum (fun k => q^k)]
    apply Finset.sum_le_sum; intro d hd
    simp_rw [pow_mul]
    exact geom_positive _ (pow_nonneg hq.le _) (pow_lt_one₀ hq.le hq' (by have := mem_Icc.1 hd; omega)) _
  calc
    _ ≤ _ := h1
    _ ≤ ∑ d ∈ Icc 1 n, ((if d≤M then T/d else 0)+2*q^d) := by
      apply Finset.sum_le_sum; intro d hd
      by_cases h : d≤M
      · rw [if_pos h]; exact (head d (mem_Icc.1 hd).1).trans (le_add_of_nonneg_right (by positivity))
      · rw [if_neg h,zero_add]; exact tail d (by omega)
    _ ≤ T*(harmonic M:ℝ)+2*T := by
      rw [sum_add_distrib,← mul_sum,← sum_filter]
      apply add_le_add
      · rw [← sum_harmonic,mul_sum]
        simp_rw [div_eq_mul_inv]
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd; obtain ⟨h1,h2⟩ := mem_filter.1 hd; exact mem_Icc.2 ⟨(mem_Icc.1 h1).1,h2⟩
        · intros; positivity
      · exact mul_le_mul_of_nonneg_left ((geom_positive q hq.le hq' n).trans qgeom) (by norm_num)
    _ ≤ _ := by
      have hh := harmonic_floor_le_one_add_log T hT
      change (harmonic M : ℝ) ≤ 1+log T at hh
      nlinarith [mul_le_mul_of_nonneg_left hh hT'.le]
private theorem upper (n : ℕ) (T : ℝ) (hT : 1≤T) :
    log (ordinary n) ≤ n/T + T*(3+log T) := by
  have h := coeff_bound (exp (-1/T)) (exp_pos _).le n
  have hh := log_le_log (mul_pos (ordinary_pos _) (pow_pos (exp_pos _) _)) h
  rw [log_mul (ordinary_pos _).ne' (pow_ne_zero _ (exp_pos _).ne'),log_pow,
      log_exp,log_exp] at hh
  rw [show (n:ℝ)*(-1/T) = -(n/T) by ring] at hh
  calc
    _ ≤ n/T + value (exp (-1/T)) divisorWeight n := by linarith
    _ ≤ _ := by linarith [lambert n T hT]

private theorem afact (m : ℕ) (hm : m ≠ 0) :
    log (m.factorial : ℝ) ≤
      (m:ℝ)*log m - m + log (2*m) / 2 + log (Stirling.stirlingSeq 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, log_div (by positivity) (by positivity),
    log_exp] at h
  linarith

private theorem afact_low (y A : ℝ) (m : ℕ) (hm : m ≠ 0) (hA : 0 < A)
    (h : A^m/((m.factorial:ℝ)*(m+1).factorial) ≤ y) :
    m * log (A / (m:ℝ)^2) + 2*m - log (2*m) -
      log ((m:ℝ)+1) - 2*log (Stirling.stirlingSeq 1) ≤ log y := by
  have hreal : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have ha := log_le_log (show 0<A^m/((m.factorial:ℝ)*(m+1).factorial) by positivity) h
  rw [log_div (by positivity) (by positivity), log_pow,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at ha
  rw [log_div hA.ne' (by positivity), log_pow]
  have H := afact m hm
  push_cast at H ⊢
  linear_combination 2 * H + ha

private theorem log_scale_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => log (f n) / f n) atTop (nhds 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf

private theorem to_top_of_log_ratio {f g : ℕ → ℝ} {r : ℝ} (hr : 0<r)
    (hf : ∀ᶠ n in atTop, 0 < f n) (hg : Tendsto g atTop atTop)
    (hh : Tendsto (fun n => log (f n) / g n) atTop (nhds r)) :
    Tendsto f atTop atTop := by
  have hz := hh.pos_mul_atTop hr hg
  have H : Tendsto (fun n => log (f n)) atTop atTop := hz.congr' (by
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne')
  exact (tendsto_exp_atTop.comp H).congr' (by
    filter_upwards [hf] with n hn
    exact exp_log hn)
private noncomputable def al (n : ℕ) : ℝ := log n
private noncomputable def ascale (n : ℕ) : ℝ := sqrt ((n:ℝ)*al n/2)
private noncomputable def atilt (n : ℕ) : ℝ := n / ascale n
private noncomputable def acut (n : ℕ) : ℝ := atilt n / al n

private theorem alTop : Tendsto al atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem asTop : Tendsto ascale atTop atTop := by
  exact tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ alTop).atTop_div_const (by norm_num : (0:ℝ)<2))

private theorem asPos (n : ℕ) (hn : 1 < n) : 0 < ascale n := by
  have h : 0 < al n := log_pos (by exact_mod_cast hn)
  unfold ascale
  positivity

private theorem alogs : Tendsto (fun n => log (ascale n) / al n) atTop (nhds (1/2:ℝ)) := by
  have ll := log_scale_atTop alTop
  have c := (tendsto_const_nhds (x := log 2)).div_atTop alTop
  convert ((tendsto_const_nhds (x := (1:ℝ))).add ll |>.sub c |>.div_const 2).congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  dsimp [ascale]
  rw [log_sqrt (by positivity), log_div (by positivity) (by norm_num),
    log_mul hn'.ne' hl.ne']
  change _ = (al n + _ - _) / 2 / al n
  field_simp [hl.ne']

private theorem alogt : Tendsto (fun n => log (atilt n) / al n) atTop (nhds (1/2:ℝ)) := by
  convert ((tendsto_const_nhds (x := (1:ℝ))).sub alogs).congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  dsimp [atilt]
  rw [log_div hn'.ne' (asPos n hn).ne']
  change _ = (al n - _) / al n
  field_simp [hl.ne']

private theorem alogu : Tendsto (fun n => log (acut n) / al n) atTop (nhds (1/2:ℝ)) := by
  convert (alogt.sub (log_scale_atTop alTop)).congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  have ht : 0 < atilt n := div_pos hn' (asPos n hn)
  dsimp [acut]
  rw [log_div ht.ne' hl.ne', sub_div]

private theorem atTopTilt : Tendsto atilt atTop atTop := by
  apply to_top_of_log_ratio (r:=1/2) (by norm_num) _ alTop alogt
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact div_pos (by exact_mod_cast (by omega : 0<n)) (asPos n hn)

private theorem acTop : Tendsto acut atTop atTop := by
  apply to_top_of_log_ratio (r:=1/2) (by norm_num) _ alTop alogu
  filter_upwards [atTopTilt.eventually_gt_atTop 0, alTop.eventually_gt_atTop 0] with n ht hl
  exact div_pos ht hl
private noncomputable def am (n : ℕ) : ℕ := ⌊ascale n⌋₊
private noncomputable def aM (n : ℕ) : ℕ := ⌊acut n⌋₊
private noncomputable def ar (n : ℕ) := n - 1 - am n * aM n
private noncomputable def ac (n : ℕ) := log (acut n) - 1

private theorem amRat : Tendsto (fun n => (am n:ℝ) / ascale n) atTop (nhds 1) :=
  tendsto_nat_floor_div_atTop.comp asTop
private theorem amTop : Tendsto (fun n => (am n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp asTop)

private theorem asSq (n : ℕ) (hn : 1 < n) : ascale n ^ 2 = n * al n / 2 := by
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  exact sq_sqrt (by positivity)

private theorem amProd : Tendsto (fun n => ((am n:ℝ)*aM n)/n) atTop (nhds 0) := by
  have hu : Tendsto (fun n => (aM n:ℝ)/acut n) atTop (nhds 1) := tendsto_nat_floor_div_atTop.comp acTop
  have H := (amRat.mul hu).div_atTop alTop
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  simp only [acut,atilt]
  field_simp [hn'.ne',hl.ne',(asPos n hn).ne']

private theorem amSmall : ∀ᶠ n in atTop, am n * aM n + 1 ≤ n ∧ am n + 1 ≤ n := by
  filter_upwards [amProd.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (1:ℕ), acTop.eventually_ge_atTop 1] with n h hn hM
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h1 : 1 ≤ aM n := Nat.le_floor (by simpa using hM)
  have h2 : am n*aM n < n := by exact_mod_cast (show (am n:ℝ)*aM n < n by
    simpa using (div_lt_iff₀ hn').mp h)
  have h3 := Nat.le_mul_of_pos_right (am n) h1
  omega

private theorem arRat : Tendsto (fun n => (ar n:ℝ)/n) atTop (nhds 1) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 1) |>.sub amProd
  convert H.congr' ?_ using 1
  · norm_num
  filter_upwards [amSmall,eventually_gt_atTop (1:ℕ)] with n h hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  dsimp [ar]
  rw [Nat.cast_sub (by omega : am n*aM n ≤ n-1),Nat.cast_sub (by omega : 1≤n),Nat.cast_one,Nat.cast_mul]
  field_simp [hn'.ne']

private theorem acRat : Tendsto (fun n => ac n/al n) atTop (nhds (1/2:ℝ)) := by
  have h := alogu.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop alTop)
  simpa [ac,sub_div] using h

private theorem aTermRat : Tendsto (fun n => (ac n * ar n)/(am n:ℝ)^2) atTop (nhds 1) := by
  have h := ((acRat.mul arRat).mul_const 2).div (amRat.pow 2) (by norm_num)
  convert h.congr' ?_ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop (1:ℕ),amTop.eventually_gt_atTop 0] with n hn hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  dsimp
  rw [div_pow]
  field_simp [hn'.ne',hl.ne',(asPos n hn).ne',hm.ne']
  nlinarith only [asSq n hn, congrArg (fun x : ℝ => ac n * ar n * x) (asSq n hn)]
private theorem aLogSmall {q : ℕ → ℝ} {k : ℝ} (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / ascale n) atTop (nhds k)) :
    Tendsto (fun n => log (q n) / ascale n) atTop (nhds 0) := by
  have h := (log_scale_atTop hq).mul hr
  convert h.congr' ?_ using 1
  · simp
  filter_upwards [hq.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

private noncomputable def alow (n : ℕ) : ℝ :=
  ((am n:ℝ)/ascale n * log (ac n * ar n / (am n:ℝ)^2) +
    2*((am n:ℝ)/ascale n) - log (2*(am n:ℝ))/ascale n -
    log ((am n:ℝ)+1)/ascale n - 2*log (Stirling.stirlingSeq 1)/ascale n)/2

private theorem alowLim : Tendsto alow atTop (nhds 1) := by
  have z := aTermRat.log (by norm_num)
  have m2 : Tendsto (fun n => (2:ℝ)*am n / ascale n) atTop (nhds 2) := by
    simpa [mul_div_assoc] using amRat.const_mul 2
  have m1 : Tendsto (fun n => ((am n:ℝ)+1) / ascale n) atTop (nhds 1) := by
    simpa [add_div] using amRat.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop asTop)
  have log2 := aLogSmall (amTop.const_mul_atTop (by norm_num : (0:ℝ)<2)) m2
  have log1 := aLogSmall (amTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))) m1
  have cc := (tendsto_const_nhds (x:=2*log (Stirling.stirlingSeq 1))).div_atTop asTop
  convert (((((amRat.mul z).add (amRat.const_mul 2)).sub log2).sub log1).sub cc).div_const 2 using 1 <;> first | rfl | norm_num

private noncomputable def aup (n : ℕ) : ℝ :=
    1/2 + 3 / al n + log (atilt n) / al n

private theorem aupLim : Tendsto aup atTop (nhds 1) := by
  convert ((tendsto_const_nhds (x:= (1/2:ℝ))).add ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop alTop)).add alogt using 1 <;> first | rfl | norm_num

private theorem analyticLimit
    (upper : ∀ (n : ℕ) (T : ℝ), 1 ≤ T → log (ordinary n) ≤ n/T + T*(3+log T))
    (lower : ∀ (n m M : ℕ) (c : ℝ), 0≤c → c≤log (M+1)-1 → m*M+1≤n → m+1≤n →
      (c*((n-1-m*M:ℕ):ℝ))^m / ((m.factorial:ℝ)*(m+1).factorial) ≤ ordinary n) :
    Statement := by
  have hlow : ∀ᶠ n in atTop, alow n ≤ log (ordinary n)/(2*ascale n) := by
    have hc := (tendsto_log_atTop.comp acTop).eventually_gt_atTop 1
    filter_upwards [eventually_gt_atTop (1:ℕ),hc,acTop.eventually_gt_atTop 0,
      amTop.eventually_gt_atTop 0,amSmall,arRat.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hc hu hm hs hr
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    have hm' : am n ≠ 0 := by exact_mod_cast hm.ne'
    have hcp : 0 < ac n := sub_pos.mpr hc
    have hcc : ac n ≤ log ((aM n:ℝ)+1)-1 :=
      sub_le_sub_right (log_le_log hu (Nat.lt_floor_add_one (acut n)).le) 1
    have H := lower n (am n) (aM n) (ac n) hcp.le hcc hs.1 hs.2
    have H' := afact_low _ _ (am n) hm' (mul_pos hcp ((div_pos_iff_of_pos_right hn').mp hr)) H
    unfold alow
    have hsp := asPos n hn
    change _ ≤ _ at H'
    field_simp [hsp.ne']
    simpa only [ar, mul_add, mul_comm (am n:ℝ) 2] using H'
  have hup : ∀ᶠ n in atTop, log (ordinary n)/(2*ascale n) ≤ aup n := by
    filter_upwards [eventually_gt_atTop (1:ℕ),atTopTilt.eventually_ge_atTop 1] with n hn ht
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    have hs := asPos n hn
    have hl : 0 < al n := log_pos (by exact_mod_cast hn)
    have H := div_le_div_of_nonneg_right (upper n _ ht) (show 0 ≤ 2*ascale n by positivity)
    refine H.trans_eq ?_
    unfold aup
    conv_lhs => rw [show (n:ℝ)/atilt n=ascale n by unfold atilt; field_simp]
    change (_ + ((n:ℝ)/ascale n)*_) / _ = _
    field_simp [hs.ne',hl.ne']
    nlinarith only [asSq n hn,congrArg (fun x : ℝ => (3 + log (atilt n)) * x) (asSq n hn)]
  have H := tendsto_of_tendsto_of_tendsto_of_le_of_le' alowLim aupLim hlow hup
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hl : 0 < al n := log_pos (by exact_mod_cast hn)
  have hs := asPos n hn
  have he : sqrt (2*n*log n)=2*ascale n := by
    apply (sqrt_eq_iff_eq_sq (by change 0 ≤ 2*n*al n; positivity) (by positivity)).mpr
    change 2*n*al n = _
    nlinarith only [asSq n hn]
  simp [a,he,Nat.factorial_ne_zero,mul_div_cancel_left₀]

theorem result : Statement := analyticLimit upper lower

end OMA.S_oeis_a294363
theorem OMA.solution : type_of% @OMA.S_oeis_a294363.main := OMA.S_oeis_a294363.result
