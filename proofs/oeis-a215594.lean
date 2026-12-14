import OMAStatements.S_oeis_a215594

open Finset Polynomial Filter OMA.S_oeis_a215594
namespace A215

abbrev hit (k j : ℕ) : Prop := j = low k ∨ j = high k

def w (s : Bool) (j : ℕ) : ℚ :=
  if ∃ k ∈ range (j+1), hit k j then
    if s ∧ ∃ k ∈ range (j+1), hit k j ∧ k%2=1 then -1 else 1
  else 0

def Bounded (a : ℕ → ℚ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |(a j : ℝ)| ≤ C
noncomputable def ev (a : ℕ → ℚ) (n : ℕ) : ℝ := ∑' j : ℕ, (a j : ℝ)*(1/(n:ℝ))^j
noncomputable abbrev theta (s : Bool) := ev (w s)
noncomputable def val (p : Polynomial ℚ) (x : ℚ) : ℝ := (p.eval x : ℚ)

lemma low_step (k : ℕ) : low (k+1) = high k + 2*k+1 := by
  simp only [low,high,Nat.choose_succ_succ,Nat.choose_one_right]
  ring
lemma low_high (k : ℕ) : low k ≤ high k := by simp [high]
lemma low_mono : Monotone low := monotone_nat_of_le_succ (fun k => by
  rw [low_step]; have := low_high k; omega)
lemma low_ge (k : ℕ) : k ≤ low k := by simp [low]
lemma signed_order {k l j u : ℕ} (h : k < l) (hj : hit k j) (hu : hit l u) : j < u := by
  have h' := low_mono (show k+1 ≤ l by omega)
  rw [low_step] at h'
  have := low_high k
  have := low_high l
  rcases hj with rfl|rfl <;> rcases hu with rfl|rfl <;> omega
lemma hit_unique {k l j : ℕ} (a : hit k j) (b : hit l j) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact (lt_irrefl _ (signed_order h a b)).elim
  · exact h
  · exact (lt_irrefl _ (signed_order h b a)).elim
lemma separation {k l j : ℕ} (hj : hit l j) : j ≤ low k ∨ j = high k ∨ low (k+1) ≤ j := by
  rcases lt_trichotomy l k with h|rfl|h
  · exact Or.inl (signed_order h hj (Or.inl rfl)).le
  · rcases hj with rfl|rfl
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl rfl)
  · have h' := low_mono (show k+1 ≤ l by omega)
    exact Or.inr (Or.inr (h'.trans (hj.elim (fun e => e ▸ le_rfl) (fun e => e ▸ low_high l))))
lemma hit_exp (z : ℤ) : hit z.natAbs (exponent z) := by
  cases z
  · exact Or.inl rfl
  · exact Or.inr rfl
lemma exp_inj : Function.Injective exponent := by
  intro z v h
  have hv := hit_exp v
  rw [←h] at hv
  have he := hit_unique (hit_exp z) hv
  cases z with
  | ofNat k =>
    cases v with
    | ofNat l => exact congrArg Int.ofNat he
    | negSucc l =>
      change k=l+1 at he
      subst k
      change low (l+1) = high (l+1) at h
      simp only [high] at h
      omega
  | negSucc k =>
    cases v with
    | ofNat l =>
      change k+1=l at he
      subst l
      change high (k+1) = low (k+1) at h
      simp only [high] at h
      omega
    | negSucc l =>
      change k+1=l+1 at he
      exact congrArg Int.negSucc (by omega)
lemma w_support {s : Bool} {n : ℕ} (h : w s n ≠ 0) : ∃ k, hit k n := by
  unfold w at h
  split_ifs at h with e _ <;> try contradiction
  all_goals obtain ⟨k,_,hk⟩ := e; exact ⟨k,hk⟩
lemma w_at (s : Bool) {k j : ℕ} (h : hit k j) : w s j = if s then (-1)^k else 1 := by
  have lj : k ≤ j := h.elim (fun e => e ▸ low_ge k) (fun e => e ▸ (low_ge k).trans (low_high k))
  have km : k ∈ range (j+1) := mem_range.mpr (by omega)
  have parity : (∃ l ∈ range (j+1),hit l j ∧ l%2=1) ↔ k%2=1 := by
    constructor
    · rintro ⟨l,_,hl,p⟩; rwa [hit_unique hl h] at p
    · exact fun p => ⟨k,km,h,p⟩
  simp only [w,if_pos (show ∃ l ∈ range (j+1),hit l j from ⟨k,km,h⟩),parity]
  cases s <;> simp [neg_one_pow_eq_ite,Nat.even_iff]
  split_ifs <;> simp_all
lemma theta_eq (s : Bool) (n : ℕ) : theta s n = ramanujan s n := by
  let f (j : ℕ) := (w s j:ℝ)*(1/(n:ℝ))^j
  have inc : Function.support f ⊆ Set.range exponent := by
    intro j hj
    have h : w s j ≠ 0 := fun e => hj (by simp [f,e])
    obtain ⟨k,hk⟩ := w_support h
    rcases hk with rfl|rfl
    · exact ⟨.ofNat k,rfl⟩
    · cases k with
      | zero => exact ⟨.ofNat 0,rfl⟩
      | succ k => exact ⟨.negSucc k,rfl⟩
  change (∑' j, f j) = _
  rw [← exp_inj.tsum_eq inc]
  apply tsum_congr
  intro z
  dsimp only [f]
  rw [w_at s (hit_exp z)]
  cases s <;> simp
lemma w_le (s : Bool) (j : ℕ) : |(w s j : ℝ)| ≤ 1 := by unfold w; split_ifs <;> norm_num
lemma bounds_w (s : Bool) : Bounded (w s) := ⟨1,by norm_num,w_le s⟩
lemma orig_eq (n : ℕ) : theta true n / theta false n = originalValue n := by
  rw [theta_eq,theta_eq]
  rfl

lemma summ {a : ℕ → ℚ} (h : Bounded a) {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun j : ℕ => (a j : ℝ)*(1/(n:ℝ))^j) := by
  obtain ⟨C,hC,ha⟩ := h
  have hx : |1/(n:ℝ)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast (show 1<n by omega))
  apply Summable.of_norm_bounded ((summable_geometric_of_abs_lt_one hx).mul_left C)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1/(n:ℝ))^j)]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)
lemma ev_add {a b : ℕ → ℚ} (ha : Bounded a) (hb : Bounded b) {n : ℕ} (hn : 2 ≤ n) :
    ev (fun j => a j+b j) n = ev a n + ev b n := by
  unfold ev
  rw [←(summ ha hn).tsum_add (summ hb hn)]
  simp only [Rat.cast_add,add_mul]
lemma add_bound {a b : ℕ → ℚ} (ha : Bounded a) (hb : Bounded b) : Bounded (fun j => a j+b j) := by
  obtain ⟨C,hC,h⟩ := ha; obtain ⟨D,hD,g⟩ := hb
  exact ⟨C+D,add_nonneg hC hD,fun j => by push_cast; exact (abs_add_le _ _).trans (add_le_add (h j) (g j))⟩

def shift (i : ℕ) (a : ℕ → ℚ) (j : ℕ) := if i≤j then a (j-i) else 0
noncomputable def mix (p : Polynomial ℚ) (a : ℕ → ℚ) (j : ℕ) : ℚ := ∑ i ∈ p.support, p.coeff i*shift i a j
lemma mix_bound {a : ℕ → ℚ} (h : Bounded a) (p : Polynomial ℚ) : Bounded (mix p a) := by
  obtain ⟨C,hC,ha⟩ := h
  refine ⟨∑ i ∈ p.support, |(p.coeff i:ℝ)| *C,by positivity,fun j => ?_⟩
  unfold mix
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold shift
  split_ifs <;> simp [ha,hC]
lemma shift_sum {a : ℕ → ℚ} (h : Bounded a) (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun j : ℕ => (shift i a j:ℝ)*(1/(n:ℝ))^j) ((1/(n:ℝ))^i*ev a n) := by
  rw [←hasSum_nat_add_iff' i]
  have e : (∑ j ∈ range i,(shift i a j:ℝ)*(1/(n:ℝ))^j)=0 := by
    apply sum_eq_zero; intro j hj
    simp [shift,not_le.mpr (mem_range.mp hj)]
  rw [e,sub_zero]
  have e' : (fun j : ℕ => (shift i a (j+i):ℝ)*(1/(n:ℝ))^(j+i)) =
      (fun j : ℕ => (1/(n:ℝ))^i*((a j:ℝ)*(1/(n:ℝ))^j)) := by
    funext j; simp [shift,pow_add]; ring
  rw [e']
  exact (summ h hn).hasSum.mul_left _
lemma mix_eval {a : ℕ → ℚ} (h : Bounded a) (p : Polynomial ℚ) {n : ℕ} (hn : 2 ≤ n) :
    ev (mix p a) n = val p (1/n)*ev a n := by
  have s (i : ℕ) (_ : i ∈ p.support) := (shift_sum h i hn).mul_left (p.coeff i:ℝ)
  have e := hasSum_sum s
  have v : val p (1/n)*ev a n = ∑ i ∈ p.support,(p.coeff i:ℝ)*((1/(n:ℝ))^i*ev a n) := by
    rw [val,Polynomial.eval_eq_sum,Polynomial.sum]
    push_cast
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro i _; ring
  rw [v,←e.tsum_eq]
  apply tsum_congr
  intro j
  unfold mix
  push_cast
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro i _; ring
lemma mix_isolated (p : Polynomial ℚ) (s : Bool) {k i D : ℕ} (dp : p.natDegree ≤ D)
    (di : i ≤ D) (kd : D < k) : mix p (w s) (high k+i) = p.coeff i * w s (high k) := by
  unfold mix
  rw [Finset.sum_eq_single i]
  · rw [shift,if_pos (by omega),Nat.add_sub_cancel]
  · intro u hu hui
    have du := (le_natDegree_of_mem_supp u hu).trans dp
    suffices shift u (w s) (high k+i) = 0 by rw [this,mul_zero]
    unfold shift
    split_ifs with h
    · by_contra! hz
      obtain ⟨l,hl⟩ := w_support hz
      rcases separation (k:=k) hl with a|a|a
      · dsimp [high] at a h; omega
      · omega
      · rw [low_step] at a; omega
    · rfl
  · intro h; simp [notMem_support_iff.mp h]
lemma independent (p q : Polynomial ℚ) (nz : p ≠ 0 ∨ q ≠ 0) :
    ∃ j, mix p (w true) j + mix q (w false) j ≠ 0 := by
  by_contra! z
  let D := max p.natDegree q.natDegree
  have dp : p.natDegree ≤ D := le_max_left _ _
  have dq : q.natDegree ≤ D := le_max_right _ _
  have both (i : ℕ) : p.coeff i = 0 ∧ q.coeff i = 0 := by
    by_cases di : i≤D
    · let k := 2*(D+1)
      have kd : D<k := by dsimp [k]; omega
      have ke : k%2=0 := by dsimp [k]; omega
      have eq (k : ℕ) (hk : D < k) : p.coeff i * (-1)^k + q.coeff i = 0 := by
        have h := z (high k+i)
        simpa only [mix_isolated p true dp di hk,mix_isolated q false dq di hk,w_at _ (show hit k (high k) from Or.inr rfl),ite_true,Bool.false_eq_true,ite_false,mul_one] using h
      have h₀ := eq k kd
      have h₁ := eq (k+1) (by omega)
      simp [Nat.even_iff,ke] at h₀ h₁
      constructor <;> linarith
    · exact ⟨coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)⟩
  exact nz.elim (fun h => h (Polynomial.ext fun i => by simpa using (both i).1))
    (fun h => h (Polynomial.ext fun i => by simpa using (both i).2))

lemma ev_tail {a : ℕ → ℚ} {C : ℝ} (hc : 0 ≤ C) (hb : ∀ j, |(a j:ℝ)| ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    |ev a n| ≤ 2*C := by
  have h := summ (a:=a) ⟨C,hc,hb⟩ hn
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ 1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ) ≤ 1/2 := by gcongr
  have hs := summable_geometric_of_abs_lt_one (show |1/(n:ℝ)| < 1 by rw [abs_of_nonneg hx]; linarith)
  calc |ev a n| = ‖∑'j,(a j:ℝ)*(1/(n:ℝ))^j‖ := (Real.norm_eq_abs _).symm
       _ ≤ ∑' j, ‖(a j:ℝ)*(1/(n:ℝ))^j‖ := norm_tsum_le_tsum_norm h.norm
       _ ≤ ∑' j, C*(1/(n:ℝ))^j := h.norm.tsum_le_tsum (fun j => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx j)]
          exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg hx j)) (hs.mul_left C)
       _ = C*(1-1/(n:ℝ))⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hx (by linarith)]
       _ ≤ 2*C := by
         rw [←div_eq_mul_inv]
         apply (div_le_iff₀ (by linarith)).2
         nlinarith [mul_nonneg hc (sub_nonneg.mpr hy)]
lemma scaled (a : ℕ → ℚ) (h : Bounded a) (L n : ℕ) (hn : 2 ≤ n) :
    ev a n*(n:ℝ)^L = (∑ j ∈ range L, (a j:ℝ)*(n:ℝ)^(L-j)) + ev (fun j => a (j+L)) n := by
  have e := (summ h hn).sum_add_tsum_nat_add L
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tail : (∑' j : ℕ,(a (j+L):ℝ)*(1/(n:ℝ))^(j+L)) = ev (fun j => a (j+L)) n*(1/(n:ℝ))^L := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr; intro j; rw [pow_add]; ring
  rw [tail] at e
  change _=ev a n at e
  have pre : (∑ j ∈ range L,(a j:ℝ)*(1/(n:ℝ))^j)*(n:ℝ)^L =
      ∑ j ∈ range L,(a j:ℝ)*(n:ℝ)^(L-j) := by
    rw [sum_mul]
    apply sum_congr rfl; intro j hj
    have p : (n:ℝ)^L=(n:ℝ)^(L-j)*(n:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
    rw [p,div_pow,one_pow]
    field_simp
  rw [←e,add_mul,pre,div_pow,one_pow]
  congr 1
  field_simp
lemma leading {a : ℕ → ℚ} (hb : Bounded a) (k : ℕ) (hz : ∀ j<k,a j=0) :
    Tendsto (fun n : ℕ => ev a n*(n:ℝ)^k) atTop (nhds (a k:ℝ)) := by
  obtain ⟨C,hC,ha⟩ := hb
  have hl : Tendsto (fun n : ℕ => 2*C/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [eventually_ge_atTop 2] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he := scaled a ⟨C,hC,ha⟩ (k+1) n hn
  rw [sum_range_succ,show (∑ j ∈ range k, (a j:ℝ)*(n:ℝ)^(k+1-j)) = 0 by
    apply sum_eq_zero; intro j hj; simp [hz j (mem_range.mp hj)],zero_add] at he
  simp only [Nat.add_sub_cancel_left,pow_succ] at he
  have eq : ev a n*(n:ℝ)^k-(a k:ℝ) = ev (fun j => a (j+(k+1))) n/n := by
    apply (eq_div_iff np.ne').mpr
    linear_combination he
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos np]
  exact div_le_div_of_nonneg_right (ev_tail hC (fun j => ha (j+(k+1))) hn) np.le

def smallCoeff (s : Bool) (j : ℕ) : ℚ :=
  match j with
  | 0 | 7 | 13 => 1
  | 1 | 4 | 18 | 27 => if s then -1 else 1
  | _ => 0
lemma small_table : ∀ (s : Bool) (j : Fin 29), w s j = smallCoeff s j := by decide +kernel
noncomputable def realApprox (s : Bool) (x : ℝ) :=
  x^29+x^22+x^16+(if s then (-1:ℝ) else 1)*(x^28+x^25+x^11+x^2)
lemma theta_bounds (s : Bool) (n : ℕ) (hn : 2 ≤ n) :
    |ramanujan s n*(n:ℝ)^29-realApprox s n| ≤ 4 := by
  rw [←theta_eq]
  have he := scaled (w s) (bounds_w s) 29 n hn
  have ht := ev_tail (a:=fun j => w s (j+29)) (by norm_num : (0:ℝ)≤1) (fun j => w_le s _) hn
  have eq : ∑ j ∈ range 29, (w s j:ℝ)*(n:ℝ)^(29-j) = realApprox s n := by
    trans ∑ j ∈ range 29, (smallCoeff s j:ℝ)*(n:ℝ)^(29-j)
    · apply sum_congr rfl; intro j hj; rw [← small_table s ⟨j,mem_range.mp hj⟩]
    · cases s <;> norm_num [realApprox,Finset.sum_range_succ,smallCoeff] <;> ring
  rw [he,eq,add_sub_cancel_left]
  linarith only [ht]

noncomputable def line (a b : Polynomial ℚ) (n : ℕ) := val a n * theta true n + val b n * theta false n
def Shape (f : ℕ → ℝ) (z : ℤ) (c : ℚ) := Tendsto (fun n : ℕ => f n/(n:ℝ)^z) atTop (nhds (c:ℝ))
def HasLead (f : ℕ → ℝ) := ∃ z : ℤ, ∃ c : ℚ, c ≠ 0 ∧ Shape f z c
lemma reflected (p : Polynomial ℚ) (D n : ℕ) (hd : p.natDegree ≤ D) (hn : 0<n) :
    val (reflect D p) (1/n)*(n:ℝ)^D = val p n := by
  have nz : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  let _ : Invertible (n:ℚ) := invertibleOfNonzero nz
  have h := eval₂_reflect_mul_pow (RingHom.id ℚ) (n:ℚ) D p hd
  simp only [invOf_eq_inv,eval₂_id] at h
  unfold val
  simpa only [one_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using congrArg ((↑):ℚ→ℝ) h
lemma line_lead (p q : Polynomial ℚ) (nz : p≠0 ∨ q≠0) : HasLead (line p q) := by
  let D := max p.natDegree q.natDegree
  let P := reflect D p
  let Q := reflect D q
  have nz' : P≠0 ∨ Q≠0 := by simpa [P,Q,reflect_eq_zero_iff] using nz
  let a := fun j => mix P (w true) j + mix Q (w false) j
  have h : ∃ k, a k≠0 := independent P Q nz'
  let k := Nat.find h
  have z : ∀ j<k, a j=0 := fun j hj => not_ne_iff.mp (Nat.find_min h hj)
  have bound := add_bound (mix_bound (bounds_w true) P) (mix_bound (bounds_w false) Q)
  have v := leading (a:=a) bound k z
  refine ⟨(D:ℤ)-k,a k,Nat.find_spec h,v.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have en := ev_add (mix_bound (bounds_w true) P) (mix_bound (bounds_w false) Q) hn
  change ev a n=_ at en
  rw [mix_eval (bounds_w true) P hn,mix_eval (bounds_w false) Q hn] at en
  change ev a n=val P (1/n)*theta true n+val Q (1/n)*theta false n at en
  have r := reflected p D n (le_max_left _ _) (by omega)
  have s := reflected q D n (le_max_right _ _) (by omega)
  change val P _*_=val p _ at r
  change val Q _*_=val q _ at s
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [line,en,←r,←s,zpow_sub₀ np.ne',zpow_natCast,zpow_natCast]
  field_simp

lemma period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ r t : ℕ, ∃ z : ℤ,
    P.eval ((D*t+r:ℕ):ℚ) = P.eval (r:ℚ)+(z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,p1⟩ := hp; obtain ⟨K,hK,q1⟩ := hq
    refine ⟨D*K,by positivity,?_⟩; intro r t
    obtain ⟨v,hv⟩ := p1 r (K*t); obtain ⟨w,hw⟩ := q1 r (D*t)
    rw [←Nat.mul_assoc] at hv; rw [←Nat.mul_assoc,Nat.mul_comm K D] at hw
    exact ⟨v+w,by rw [eval_add,eval_add,hv,hw]; push_cast; ring⟩
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩; intro r t
    have powstep (i : ℕ) : ∃ a : ℤ, ((c.den*t+r:ℕ):ℤ)^i = (r:ℤ)^i+(c.den:ℤ)*a := by
      induction i with
      | zero => exact ⟨0,by simp⟩
      | succ i ih =>
        obtain ⟨k,hk⟩ := ih
        refine ⟨(t:ℤ)*(r:ℤ)^i+k*((c.den*t+r:ℕ):ℤ),?_⟩
        rw [pow_succ,pow_succ,hk]; push_cast; ring
    obtain ⟨z,hz⟩ := powstep i
    have hq : ((c.den*t+r:ℕ):ℚ)^i = (r:ℚ)^i+(c.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    rw [eval_monomial,eval_monomial,hq]
    push_cast
    linear_combination (z:ℚ)*c.mul_den_eq_num

lemma floor_side (y : ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hs : (∀ᶠ n in atTop, 0 < e n) ∨ (∀ᶠ n in atTop, e n < 0)) :
    ∃ z : ℤ, ∀ᶠ n in atTop, ⌊y+e n⌋ = z := by
  rcases hs with hp|hm
  · refine ⟨⌊y⌋,?_⟩
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    filter_upwards [hp,he.eventually_lt_const (by linarith : 0 < (⌊y⌋:ℝ)+1-y)] with n hp ht
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  · refine ⟨⌈y⌉-1,?_⟩
    have h1 := Int.ceil_lt_add_one y
    have h2 := Int.le_ceil y
    filter_upwards [hm,he.eventually_const_lt (by linarith : (⌈y⌉:ℝ)-1-y < 0)] with n hm ht
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith,by linarith⟩

lemma shape_sign {f : ℕ → ℝ} {z : ℤ} {c : ℚ} (hc : c ≠ 0) (h : Shape f z c) :
    (∀ᶠ n in atTop, 0 < f n) ∨ (∀ᶠ n in atTop, f n < 0) := by
  have nz : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    filter_upwards [h.eventually_lt_const neg,eventually_ge_atTop 1] with n hn hp
    simpa using (div_lt_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
  · left
    filter_upwards [h.eventually_const_lt pos,eventually_ge_atTop 1] with n hn hp
    simpa using (lt_div_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
lemma shape_ne {f : ℕ → ℝ} (hf : HasLead f) : ∀ᶠ n in atTop, f n ≠ 0 := by
  obtain ⟨z,c,hc,h⟩ := hf
  rcases shape_sign hc h with e|e
  · exact e.mono fun _ q => q.ne'
  · exact e.mono fun _ q => q.ne
lemma small_shape {f : ℕ → ℝ} {z : ℤ} {c : ℚ} (h : Shape f z c) (hn : z < 0) :
    Tendsto f atTop (nhds 0) := by
  have v := h.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) hn).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hp
  exact div_mul_cancel₀ _ (by positivity)
lemma order_drop {f : ℕ → ℝ} {z u : ℤ} {c : ℚ} (hc : c≠0) (h : Shape f u c)
    (small : Tendsto (fun n : ℕ => f n/(n:ℝ)^z) atTop (nhds 0)) : u < z := by
  by_contra! ne
  rcases eq_or_lt_of_le ne with rfl|lt
  · exact hc (by exact_mod_cast tendsto_nhds_unique h small)
  · have a := small.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) (show z-u<0 by omega)).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at a
    have eq : (fun n : ℕ => f n/(n:ℝ)^z*(n:ℝ)^(z-u)) =ᶠ[atTop] (fun n : ℕ => f n/(n:ℝ)^u) := by
      filter_upwards [eventually_ge_atTop 1] with n hp
      rw [zpow_sub₀ (by positivity : (n:ℝ)≠0)]
      field_simp
    exact hc (by exact_mod_cast tendsto_nhds_unique h (a.congr' eq))
lemma polynomial_part (f : ℕ → ℝ) (hyp : ∀ P : Polynomial ℚ, HasLead (fun n => f n-val P n)) :
    ∃ P : Polynomial ℚ, Tendsto (fun n => f n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<f n-val P n) ∨ (∀ᶠ n in atTop, f n-val P n<0)) := by
  have go (j : ℕ) : ∀ (P : Polynomial ℚ) (z : ℤ) (c : ℚ), z<(j:ℤ) → c≠0 →
      Shape (fun n => f n-val P n) z c →
      ∃ Q : Polynomial ℚ, Tendsto (fun n => f n-val Q n) atTop (nhds 0) ∧
      ((∀ᶠ n in atTop, 0<f n-val Q n) ∨ (∀ᶠ n in atTop, f n-val Q n<0)) := by
    induction j with
    | zero =>
      intro P z c hz hc hs
      exact ⟨P,small_shape hs (by omega),shape_sign hc hs⟩
    | succ j ih =>
      intro P z c hz hc hs
      by_cases hn : z<0
      · exact ⟨P,small_shape hs hn,shape_sign hc hs⟩
      let Q := P+monomial z.toNat c
      obtain ⟨v,d,hd,he⟩ := hyp Q
      have sm : Tendsto (fun n : ℕ => (f n-val Q n)/(n:ℝ)^z) atTop (nhds 0) := by
        have h := hs.sub (tendsto_const_nhds (x:=(c:ℝ)))
        rw [sub_self] at h
        apply h.congr'
        filter_upwards [eventually_ge_atTop 1] with n hp
        simp only [Q,val,eval_add,eval_monomial,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
        have ez : (n:ℝ)^z = (n:ℝ)^z.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg (by omega)]
        rw [ez]
        field_simp
        ring
      have less := order_drop hd he sm
      exact ih Q v d (by omega) hd he
  obtain ⟨z,c,hc,hs⟩ := hyp 0
  exact go (z.toNat+1) 0 z c (by omega) hc hs

structure Mob where
  a : Polynomial ℚ
  b : Polynomial ℚ
  c : Polynomial ℚ
  d : Polynomial ℚ
  reg : a*d-b*c≠0

noncomputable def quotient (M : Mob) (n : ℕ) := line M.a M.b n / line M.c M.d n
noncomputable def lower (M : Mob) (P : Polynomial ℚ) : Mob :=
  ⟨M.a-P*M.c,M.b-P*M.d,M.c,M.d,by convert M.reg using 1; ring⟩
noncomputable def swap (M : Mob) : Mob :=
  ⟨M.c,M.d,M.a,M.b,by intro e; apply M.reg; linear_combination -e⟩
noncomputable def start : Mob := ⟨1,0,0,1,by simp⟩
lemma den_lead (M : Mob) : HasLead (line M.c M.d) := by
  apply line_lead
  by_contra! e
  exact M.reg (by simp [e.1,e.2])
lemma mob_lead (M : Mob) : HasLead (quotient M) := by
  have top : M.a ≠ 0 ∨ M.b ≠ 0 := by by_contra! e; exact M.reg (by simp [e.1,e.2])
  obtain ⟨u,c,hc,h⟩ := line_lead M.a M.b top
  obtain ⟨v,d,hd,k⟩ := den_lead M
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨u-v,c/d,div_ne_zero hc hd,?_⟩
  unfold Shape
  rw [Rat.cast_div]
  apply (h.div k hd').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (line M.a M.b n/(n:ℝ)^u)/(line M.c M.d n/(n:ℝ)^v) = _
  rw [quotient,zpow_sub₀ (by positivity : (n:ℝ)≠0)]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
lemma lower_eq (M : Mob) (P : Polynomial ℚ) :
    ∀ᶠ n in atTop, quotient (lower M P) n = quotient M n-val P n := by
  filter_upwards [shape_ne (den_lead M)] with n hn
  have top : line (M.a-P*M.c) (M.b-P*M.d) n =
      line M.a M.b n-val P n*line M.c M.d n := by simp [line,val]; ring
  change line (M.a-P*M.c) (M.b-P*M.d) n / line M.c M.d n = _
  rw [top,quotient]; field_simp
lemma quotient_start (n : ℕ) : quotient start n = originalValue n := by
  simpa [quotient,start,line,val] using orig_eq n
lemma quotient_swap (M : Mob) (n : ℕ) : quotient (swap M) n = (quotient M n)⁻¹ := by simp [quotient,swap]

def res {D : ℕ} (h : 0<D) (n : ℕ) : Fin D := ⟨n%D,Nat.mod_lt _ h⟩
lemma digit (M : Mob) :
    ∃ (D : ℕ) (hD : 0<D) (Q : Fin D → Polynomial ℚ), ∀ᶠ n in atTop,
      let q := Q (res hD n)
      ((⌊quotient M n⌋:ℤ):ℚ) = q.eval (n:ℚ) ∧ Int.fract (quotient M n) ≠ 0 ∧
      (Int.fract (quotient M n))⁻¹ = quotient (swap (lower M q)) n := by
  obtain ⟨P,he,hs⟩ := polynomial_part (quotient M) (fun P => by
    obtain ⟨z,c,hc,hs⟩ := mob_lead (lower M P)
    exact ⟨z,c,hc,hs.congr' ((lower_eq M P).mono fun n h => by simp only [h])⟩)
  obtain ⟨D,hD,per⟩ := period P
  let e := fun n : ℕ => quotient M n-val P n
  choose z floor using fun r : Fin D => floor_side (val P r.val) e he hs
  let Q := fun r : Fin D => P-C (P.eval (r.val:ℚ))+C (z r:ℚ)
  refine ⟨D,hD,Q,?_⟩
  have all' : ∀ᶠ n : ℕ in atTop, ∀ r : Fin D,
      ⌊val P r.val+e n⌋ = z r ∧ quotient (lower M (Q r)) n = quotient M n-val (Q r) n ∧
      quotient (lower M (Q r)) n ≠ 0 :=
    eventually_all.mpr fun r => (floor r).and ((lower_eq M (Q r)).and (shape_ne (mob_lead _)))
  filter_upwards [all'] with n hn
  let r : Fin D := res hD n
  obtain ⟨h1,h2,h3⟩ := hn r
  obtain ⟨v,hv⟩ := per r.val (n/D)
  change P.eval (((D*(n/D)+n%D):ℕ):ℚ)=_ at hv
  rw [Nat.div_add_mod] at hv
  have vr : val P n=val P r.val+v := by unfold val; exact_mod_cast hv
  have eq : quotient M n=(val P r.val+e n)+v := by dsimp [e]; linarith
  have ff : ⌊quotient M n⌋=z r+v := by rw [eq,Int.floor_add_intCast,h1]
  have pq : ((⌊quotient M n⌋:ℤ):ℚ)=(Q r).eval (n:ℚ) := by
    simp only [Q,eval_add,eval_sub,eval_C,hv,ff,Int.cast_add]
    ring
  have pa : (⌊quotient M n⌋:ℝ)=val (Q r) n := by unfold val; exact_mod_cast pq
  have er : Int.fract (quotient M n)=quotient (lower M (Q r)) n := by rw [Int.fract,pa,h2]
  exact ⟨pq,er ▸ h3,by rw [quotient_swap,er]⟩

def Built (i : ℕ) : Prop := ∃ (D : ℕ) (hD : 0<D) (M : Fin D → Mob), ∀ᶠ n in atTop,
  complete (originalValue n) i = some (quotient (M (res hD n)) n)
lemma advance (i : ℕ) (h : Built i) : Built (i+1) ∧
    EventualQP (fun n => (complete (originalValue n) i).map Int.floor) := by
  classical
  obtain ⟨D,hd,M,hit⟩ := h
  choose J hj Q dq using fun r : Fin D => digit (M r)
  let K := D * ∏ r : Fin D, J r
  have hp : 0<K := Nat.mul_pos hd (Finset.prod_pos fun r _ => hj r)
  have dd : D∣K := dvd_mul_right _ _
  have fd (r : Fin D) : J r∣K := dvd_trans (Finset.dvd_prod_of_mem J (Finset.mem_univ r)) (dvd_mul_left _ _)
  let R := fun j : ℕ => res hd j
  let poly := fun j : ℕ => Q (R j) (res (hj (R j)) j)
  let mx := fun j : ℕ => swap (lower (M (R j)) (poly j))
  have red (n : ℕ) : R (n%K)=R n := Fin.ext (Nat.mod_mod_of_dvd _ dd)
  have redF (n : ℕ) (r : Fin D) : res (hj r) (n%K)=res (hj r) n := Fin.ext (Nat.mod_mod_of_dvd _ (fd r))
  have pick (n : ℕ) : poly (n%K)=poly n := by
    have same (u v : Fin D) (e : u=v) : Q u (res (hj u) (n%K))=Q v (res (hj v) n) := by subst v; rw [redF]
    exact same _ _ (red n)
  have good : ∀ᶠ n in atTop,
      complete (originalValue n) (i+1)=some (quotient (mx (n%K)) n) ∧
      ∃ z : ℤ, (complete (originalValue n) i).map Int.floor=some z ∧ (z:ℚ)=(poly (n%K)).eval (n:ℚ) := by
    filter_upwards [hit,eventually_all.mpr dq] with n occ ev
    obtain ⟨fq,ne,nxt⟩ := ev (R n)
    change ((⌊quotient (M (R n)) n⌋:ℤ):ℚ)=(poly n).eval (n:ℚ) at fq
    change _=quotient (mx n) n at nxt
    change complete (originalValue n) i=some (quotient (M (R n)) n) at occ
    have mxred : mx (n%K)=mx n := by simp only [mx,red,pick]
    rw [mxred,pick]
    exact ⟨by simp [complete,occ,ne,nxt],⌊quotient (M (R n)) n⌋,by simp [occ],fq⟩
  refine ⟨⟨K,hp,fun r => mx r.val,good.mono fun n e => e.1⟩,K,hp,fun r => poly r.val,?_⟩
  exact eventually_atTop.mp (good.mono fun n e => e.2)
lemma built (i : ℕ) : Built i := by
  induction i with
  | zero => exact ⟨1,by decide,fun _ => start,Eventually.of_forall fun n => by simp [complete,quotient_start]⟩
  | succ i ih => exact (advance i ih).1
lemma parity_comp {f : ℕ → Option ℤ} (h : EventualQP f) (b : ℕ) : EventualQP (fun n => f (2*n+b)) := by
  obtain ⟨D,hd,P,N,H⟩ := h
  let S : Polynomial ℚ := 2*X+C (b:ℚ)
  let r := fun n : ℕ => res hd (2*n+b)
  have eq (m : ℕ) : r (m%D)=r m := by
    apply Fin.ext
    change (2*(m%D)+b)%D=(2*m+b)%D
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod]
  refine ⟨D,hd,fun u => (P (r u.val)).comp S,N,?_⟩
  intro m hm
  obtain ⟨z,fz,pz⟩ := H (2*m+b) (by omega)
  refine ⟨z,fz,?_⟩
  change (z:ℚ)=((P (r (m%D))).comp S).eval (m:ℚ)
  rw [eq,eval_comp]
  simpa [S,r,res] using pz
end A215

namespace A215Cert
abbrev P := List ℤ

def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def neg (p : P) : P := p.map (fun a => -a)
def mul : P → P → P
  | [], _ => []
  | a::p, q => plus (q.map (a * ·)) (0 :: mul p q)
def pow (p : P) : ℕ → P
  | 0 => [1]
  | k+1 => mul p (pow p k)
def sub (p q : P) := plus p (neg q)
def norm (p : P) := p.map (fun a => (|a| : ℤ))
def nn (p : P) : Bool := p.all (fun a => decide (0 ≤ a))
def pos (p : P) : Bool := decide (0 < p.headD 0) && nn p

noncomputable def ev {R : Type*} [Ring R] (x : R) : P → R
  | [] => 0
  | a::p => (a:R) + x * ev x p
@[simp] lemma ev_plus {R : Type*} [CommRing R] (x : R) (p q : P) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih => cases q <;> simp [ev,plus,ih] <;> ring
@[simp] lemma ev_neg {R : Type*} [CommRing R] (x : R) (p : P) : ev x (neg p) = -ev x p := by
  induction p with
  | nil => simp [ev,neg]
  | cons a p ih => simp only [neg,List.map_cons,ev,Int.cast_neg]; change -(a:R) + x * ev x (neg p) = _; rw [ih]; ring
@[simp] lemma ev_scale {R : Type*} [CommRing R] (x : R) (p : P) (a : ℤ) :
    ev x (p.map (a * ·)) = (a:R) * ev x p := by
  induction p with
  | nil => simp [ev]
  | cons b p ih => simp [ev,ih]; ring
@[simp] lemma ev_mul {R : Type*} [CommRing R] (x : R) (p q : P) : ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => simp only [mul,ev_plus,ev_scale,ev,Int.cast_zero,zero_add,ih]; ring
@[simp] lemma ev_pow {R : Type*} [CommRing R] (x : R) (p : P) (n : ℕ) : ev x (pow p n) = ev x p ^ n := by
  induction n with
  | zero => simp [pow,ev]
  | succ n ih => simp [pow,ih,pow_succ,mul_comm]
@[simp] lemma ev_sub {R : Type*} [CommRing R] (x : R) (p q : P) : ev x (sub p q) = ev x p - ev x q := by
  simp [sub,sub_eq_add_neg]
lemma ev_nn (x : ℝ) (hx : 0 ≤ x) (p : P) (h : nn p) : 0 ≤ ev x p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [nn,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have h0 : 0 ≤ (a:ℝ) := by exact_mod_cast h.1
    exact add_nonneg h0 (mul_nonneg hx (ih h.2))
lemma ev_pos (x : ℝ) (hx : 0 ≤ x) (p : P) (h : pos p) : 0 < ev x p := by
  cases p with
  | nil => contradiction
  | cons a p =>
    simp only [pos,nn,List.headD_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have ha' : (0:ℤ) < a := of_decide_eq_true h.1
    have ha : 0 < (a:ℝ) := by exact_mod_cast ha'
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hx (ev_nn x hx p h.2.2))
lemma ev_abs (x : ℝ) (hx : 0 ≤ x) (p : P) : |ev x p| ≤ ev x (norm p) := by
  induction p with
  | nil => simp [norm,ev]
  | cons a p ih =>
    change |(a:ℝ)+x*ev x p| ≤ ((|a| : ℤ):ℝ)+x*ev x (norm p)
    rw [Int.cast_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hx]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih hx) _

def margin (u v A B : P) : P := sub (plus (mul u A) (mul v B)) (mul [4] (plus (norm u) (norm v)))
lemma certify {x y z : ℝ} (hx : 0 ≤ x) (u v A B : P)
    (hy : |y-ev x A| ≤ 4) (hz : |z-ev x B| ≤ 4) (hc : pos (margin u v A B)) :
    0 < ev x u*y + ev x v*z := by
  have h := ev_pos x hx _ hc
  simp only [margin,ev_sub,ev_plus,ev_mul] at h
  simp only [ev,Int.cast_ofNat,mul_zero,add_zero] at h
  have bound (p : P) (v : ℝ) (hv : |v| ≤ 4) : -(ev x p * v) ≤ 4 * ev x (norm p) := by
    calc
      _ ≤ |ev x p * v| := neg_le_abs _
      _ = |ev x p| * |v| := abs_mul _ _
      _ ≤ ev x (norm p)*4 := mul_le_mul (ev_abs x hx p) hv (abs_nonneg _) ((abs_nonneg _).trans (ev_abs x hx p))
      _ = _ := mul_comm _ _
  linarith only [h,bound u _ hy,bound v _ hz]

def approx (s : Bool) (x : P) : P :=
  plus (plus (pow x 29) (pow x 22)) (plus (pow x 16)
    (mul [if s then -1 else 1] (plus (plus (pow x 28) (pow x 25)) (plus (pow x 11) (pow x 2)))))
lemma ev_approx (s : Bool) (x : ℝ) (p : P) : ev x (approx s p) = A215.realApprox s (ev x p) := by
  cases s <;> simp [approx,A215.realApprox,ev] <;> ring

def digits (m : P) (extra : List P) : List P :=
  let b := sub m [1]
  [[], [1], b, [2], sub (mul [2] (pow m 2)) [1], [1], [1], b,
   plus (mul [4] m) [2], b, [2], mul [2] (plus (pow m 2) m),
   mul [2] (plus (sub (mul [8] (pow m 3)) (mul [8] (pow m 2))) (sub (mul [6] m) [3]))] ++ extra
abbrev Pair := P × P

def pdiff (p q : Pair) : Pair := (sub p.1 q.1, sub p.2 q.2)
def times (a : P) (p : Pair) : Pair := (mul a p.1,mul a p.2)
def rs (d : List P) : ℕ → Pair × Pair
  | 0 => (([1],[]),([],[1]))
  | i+1 => let (p,q) := rs d i; (q, pdiff p (times (d.getD i []) q))

noncomputable def lin (x y z : ℝ) (p : Pair) := ev x p.1*y + ev x p.2*z
lemma lin_diff (x y z : ℝ) (p q : Pair) : lin x y z (pdiff p q) = lin x y z p - lin x y z q := by
  simp [lin,pdiff]; ring
lemma lin_times (x y z : ℝ) (a : P) (p : Pair) : lin x y z (times a p) = ev x a * lin x y z p := by
  simp [lin,times]; ring
lemma ev_cast_real (t : ℕ) (p : P) : ((ev (t:ℤ) p : ℤ) : ℝ) = ev (t:ℝ) p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp [ev,ih]

def ends (m : P) (d : List P) (N : ℕ) : Bool :=
  let (p,q) := rs d (N+1)
  let v := pdiff p q
  let x := mul [2] m
  let A := approx true x
  let B := approx false x
  pos (margin q.1 q.2 A B) && pos (margin v.1 v.2 A B)
def valid (m : P) (d : List P) (N : ℕ) : Prop :=
  ends m d N ∧ ∀ i : Fin N, nn (sub (d.getD (i.val+1) []) [1]) = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma certificates : valid [2,1] (digits [2,1] []) 12 ∧
    valid [5,2] (digits [5,2] [[2,1],[1],[1],[1]]) 16 ∧
    valid [6,2] (digits [6,2] [[3,1],[7],[1],[1,1]]) 16 := by
  unfold valid
  decide +kernel

lemma endpoint {f : ℝ} (a : ℕ → ℤ) (r : ℕ → ℝ) (N : ℕ)
    (start : f = r 0/r 1) (step : ∀ i, r i = (a i:ℝ)*r (i+1)+r (i+2))
    (dg : ∀ i ≤ N, 0 < i → 1 ≤ a i)
    (last : 0 < r (N+2)) (ord : r (N+2) < r (N+1)) :
    ∀ i ≤ N, (complete f i).map Int.floor = some (a i) := by
  let Good (i : ℕ) := 0 < r (i+2) ∧ r (i+2) < r (i+1)
  have back : ∀ K ≤ N, Good K → ∀ j ≤ K, Good j := by
    intro K
    induction K with
    | zero =>
      intro _ h j hj
      have : j=0 := by omega
      simpa [this] using h
    | succ K ih =>
      intro kn next j hj
      rcases hj.lt_or_eq with hj|rfl
      · obtain ⟨lp,up⟩ := next
        have di : (1:ℝ) ≤ a (K+1) := by exact_mod_cast dg (K+1) kn (by omega)
        have rp : 0 < r (K+2) := lt_trans lp up
        have notsmall := mul_nonneg (sub_nonneg.mpr di) rp.le
        exact ih (by omega) ⟨rp,by linarith [step (K+1)]⟩ j (by omega)
      · exact next
  have allGood := back N le_rfl ⟨last,ord⟩
  have facts (i : ℕ) (hi : i ≤ N) : ⌊r i/r (i+1)⌋ = a i ∧
      Int.fract (r i/r (i+1)) = r (i+2)/r (i+1) ∧ r (i+2)/r (i+1) ≠ 0 := by
    obtain ⟨bp,bs⟩ := allGood i hi
    have cp := bp.trans bs
    have fr := div_pos bp cp
    have fl := (div_lt_one cp).mpr bs
    have eq : r i/r (i+1) = (a i:ℝ)+r (i+2)/r (i+1) := by rw [step i]; field_simp
    have d : ⌊r i/r (i+1)⌋ = a i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    exact ⟨d,by rw [Int.fract,d,eq]; ring,fr.ne'⟩
  have forward (i : ℕ) (hi : i ≤ N) : complete f i = some (r i/r (i+1)) := by
    induction i with
    | zero => simp [complete,start]
    | succ i ih =>
      obtain ⟨_,h,hne⟩ := facts i (by omega)
      simp [complete,ih (by omega),h,hne]
  intro i hi
  simp [forward i hi,(facts i hi).1]

lemma path (t : ℕ) (m : P) (d : List P) (N n : ℕ) (h : valid m d N)
    (hn : 2 ≤ n) (he : (n:ℝ) = ev (t:ℝ) (mul [2] m)) :
    ∀ i ≤ N, (complete (originalValue n) i).map Int.floor = some (ev (t:ℤ) (d.getD i [])) := by
  let y := ramanujan true n*(n:ℝ)^29
  let z := ramanujan false n*(n:ℝ)^29
  let r := fun i => lin (t:ℝ) y z (rs d i).1
  have rnext (i : ℕ) : r (i+1) = lin (t:ℝ) y z (rs d i).2 := rfl
  have bound (s : Bool) : |ramanujan s n*(n:ℝ)^29-ev (t:ℝ) (approx s (mul [2] m))| ≤ 4 := by
    rw [ev_approx,←he]
    exact A215.theta_bounds s n hn
  have en := h.1
  simp only [ends,Bool.and_eq_true] at en
  have last : 0 < r (N+2) := certify (Nat.cast_nonneg t) _ _ _ _ (bound true) (bound false) en.1
  have ord := certify (Nat.cast_nonneg t) _ _ _ _ (bound true) (bound false) en.2
  change 0 < lin (t:ℝ) y z (pdiff (rs d (N+1)).1 (rs d (N+1)).2) at ord
  rw [lin_diff,←rnext] at ord
  have hn' : 0 < n := by omega
  apply endpoint (fun i => ev (t:ℤ) (d.getD i [])) r N
  · simp only [r,rs,lin,ev,Int.cast_one,mul_zero,add_zero,zero_mul,zero_add,one_mul]
    unfold originalValue y z
    rw [mul_div_mul_right _ _ (by positivity : (n:ℝ)^29 ≠ 0)]
  · intro i
    change r i = _*r (i+1)+lin (t:ℝ) y z (pdiff (rs d i).1 (times (d.getD i []) (rs d i).2))
    rw [lin_diff,lin_times,ev_cast_real,←rnext]
    change r i = _ + (r i - _)
    ring
  · intro i hi hp
    have h' := ev_nn (t:ℝ) (Nat.cast_nonneg t) _ (h.2 ⟨i-1,by omega⟩)
    simp only [show i-1+1=i by omega,ev_sub,ev,Int.cast_one,mul_zero,add_zero,←ev_cast_real] at h'
    exact_mod_cast (show (1:ℝ) ≤ ((ev (t:ℤ) (d.getD i []) : ℤ) : ℝ) by linarith)
  · exact last
  · exact sub_pos.mp ord

lemma concrete (m : ℕ) (hm : 2 ≤ m) :
    (complete (originalValue (2*m)) 4).map Int.floor = some (2*(m:ℤ)^2-1) ∧
    (complete (originalValue (2*m)) 11).map Int.floor = some (2*((m:ℤ)^2+m)) ∧
    (complete (originalValue (2*m)) 12).map Int.floor = some (2*(8*(m:ℤ)^3-8*(m:ℤ)^2+6*m-3)) := by
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm] at et
  subst m
  have h := path t [2,1] (digits [2,1] []) 12 (2*(t+2)) certificates.1 (by omega) (by simp [ev]; ring)
  refine ⟨?_,?_,?_⟩
  · rw [h 4 (by decide)]; congr 1; change ev (t:ℤ) [7,8,2,0,0] = _; norm_num [ev]; ring
  · rw [h 11 (by decide)]; congr 1; change ev (t:ℤ) [12,10,2,0,0] = _; norm_num [ev]; ring
  · rw [h 12 (by decide)]; congr 1; change ev (t:ℤ) [82,140,80,16,0,0,0] = _; norm_num [ev]; ring

lemma sixteenth (m : ℕ) (hm : 5 ≤ m) :
    (complete (originalValue (2*m)) 16).map Int.floor = some (if m%2=1 then 1 else ((m/2:ℕ):ℤ)-2) := by
  by_cases odd : m%2=1
  · let t := (m-5)/2
    have e : m = 2*t+5 := by dsimp [t]; omega
    rw [if_pos odd,e,path t [5,2] (digits [5,2] [[2,1],[1],[1],[1]]) 16 (2*(2*t+5)) certificates.2.1
      (by omega) (by simp [ev]; ring) 16 (by decide)]
    rfl
  · let t := (m-6)/2
    have e : m = 2*t+6 := by dsimp [t]; omega
    have d : m/2 = t+3 := by omega
    rw [if_neg odd,d,e,path t [6,2] (digits [6,2] [[3,1],[7],[1],[1,1]]) 16 (2*(2*t+6)) certificates.2.2
      (by omega) (by simp [ev]; ring) 16 (by decide)]
    congr 1
    change ev (t:ℤ) [1,1] = _
    simp [ev]
    ring
end A215Cert

theorem OMA.solution : type_of% @OMA.S_oeis_a215594.main := by
  unfold Statement
  refine ⟨?_, A215Cert.concrete, A215Cert.sixteenth⟩
  intro i b
  exact A215.parity_comp (A215.advance i (A215.built i)).2 b.val