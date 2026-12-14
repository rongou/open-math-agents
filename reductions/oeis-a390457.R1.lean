import OMAStatements.S_oeis_a390457

/-!
# Irrationality and widely separated floor exceptions for OEIS A390457

Jesus Pineiro Sanchez proposed the floor identity in OEIS A390457 (November
2025). Sudharsan Rajendiran registered the Lean statement. General background
on irrational decimal concatenations is Theorem 2 of J.-C. Schlage-Puchta,
Acta Arith. 126 (2007), https://arxiv.org/abs/1105.1451 .
The project note by @NOELOO6 on PR 78535 proves a quantitative density bound
using rapidly decreasing prefix errors. The argument below gives a direct
integer-carry proof of irrationality and a fixed-gap obstruction even when
the set of exceptions has zero density.

The limit K exists and is irrational independently of the floor identity.
For K=P/Q, the positive integers P*D-Q*C stay bounded by Q on every
prefix C/D. Their products with the next decimal block widths approximate
Q*K^n with bounded error. Adjacent cross-products have bounded differences,
but both have arbitrarily large common powers of ten on a tail. Equality
would force every power of Q to divide one fixed positive integer.

If failures occur arbitrarily late at both n and n+d, the two corresponding
integer values approximate K^n and K^(n+d) beyond every fixed exponential
accuracy. Their ratios give Liouville approximations whenever K^d is
irrational. In particular, infinitely many adjacent failures force K to
be transcendental. The all-exponents identity remains open.
-/

namespace OMA.PowerConcatenation
open OMA.S_oeis_a390457 Filter

private def C (i : ℕ) := (st (i+1)).1
private def D (i : ℕ) := 10^(st (i+1)).2
private def u (i : ℕ) := a (i+2)
private def W (i : ℕ) := 10^(Nat.digits 10 (u i)).length
private noncomputable def x (i : ℕ) : ℝ := (C i:ℝ)/D i
private noncomputable def upper (i : ℕ) : ℝ := ((C i:ℝ)+1)/D i
private noncomputable def K : ℝ := ⨆ i : ℕ, x i

theorem term_form (i : ℕ) : u i = (C i)^(i+2)/(D i)^(i+2) := by
  simp [u,a,nextTerm,C,D,← pow_mul]

theorem append (i : ℕ) : C (i+1) = C i*W i+u i ∧ D (i+1) = D i*W i := by
  simp [C,D,W,u,st,a,nextTerm,pow_add]

theorem denominator_pos (i : ℕ) : 0 < D i := by unfold D; positivity

theorem digit_bound (i : ℕ) : u i < W i := Nat.lt_base_pow_length_digits (by decide)

theorem denominator_le_code (i : ℕ) : D i ≤ C i := by
  induction i with
  | zero => decide
  | succ i ih => rw [(append i).1,(append i).2]; exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_add_right _ _)

theorem term_pos (i : ℕ) : 0 < u i := by
  rw [term_form]
  apply Nat.div_pos (Nat.pow_le_pow_left (denominator_le_code i) _) (pow_pos (denominator_pos i) _)

theorem weight_lower (i : ℕ) : 10 ≤ W i := by
  have hp := term_pos i
  have hb := digit_bound i
  unfold W at hb ⊢
  generalize hlen : (Nat.digits 10 (u i)).length = j at hb ⊢
  cases j with
  | zero => rw [pow_zero] at hb; omega
  | succ d => rw [pow_succ]; nlinarith [show 0 < (10:ℕ)^d by positivity]

theorem denominator_growth (i : ℕ) : 10^i ≤ D i := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,(append i).2]; exact Nat.mul_le_mul ih (weight_lower i)

theorem prefix_order (i : ℕ) : x i < x (i+1) ∧ upper (i+1) ≤ upper i ∧ x i < upper i := by
  have dp : (0:ℝ) < D i := by exact_mod_cast denominator_pos i
  have wp : (0:ℝ) < W i := by exact_mod_cast (Nat.zero_lt_of_lt (weight_lower i))
  have tp : (0:ℝ) < u i := by exact_mod_cast term_pos i
  have dw : (u i:ℝ)+1 ≤ W i := by exact_mod_cast digit_bound i
  unfold x upper
  rw [(append i).1,(append i).2]
  push_cast
  constructor
  · apply (div_lt_div_iff₀ dp (mul_pos dp wp)).mpr
    nlinarith
  constructor
  · apply (div_le_div_iff₀ (mul_pos dp wp) dp).mpr
    nlinarith [mul_le_mul_of_nonneg_right dw dp.le]
  · exact div_lt_div_of_pos_right (by linarith) dp

theorem prefix_mono : Monotone x := (strictMono_nat_of_lt_succ (fun i => (prefix_order i).1)).monotone

theorem upper_anti : Antitone upper := antitone_nat_of_succ_le (fun i => (prefix_order i).2.1)

theorem initial_interval : x 1 = 11/10 ∧ upper 1 = 12/10 := by
  have c : C 1=11 := by decide
  have d : D 1=10 := by decide
  norm_num [x,upper,c,d]

theorem prefix_bounded : BddAbove (Set.range x) :=
  ⟨upper 0,fun _ ⟨i,hi⟩ => hi ▸ (prefix_order i).2.2.le.trans (upper_anti (Nat.zero_le i))⟩

theorem prefix_tendsto : Tendsto x atTop (nhds K) := tendsto_atTop_ciSup prefix_mono prefix_bounded

theorem enclosure (i : ℕ) : x i < K ∧ K ≤ upper i := by
  constructor
  · exact (prefix_order i).1.trans_le (le_ciSup prefix_bounded (i+1))
  · apply ciSup_le
    intro j
    rcases le_total j i with h | h
    · exact (prefix_mono h).trans (prefix_order i).2.2.le
    · exact (prefix_order j).2.2.le.trans (upper_anti h)

theorem limit_size : 1 < K ∧ K < 2 := by
  have h := enclosure 1
  rw [initial_interval.1,initial_interval.2] at h
  constructor <;> linarith

theorem registered_prefix (i : ℕ) : kk (i+2) = x i := by simp [kk,x,C,D]

theorem registered_limit : Tendsto kk atTop (nhds K) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [registered_prefix] using prefix_tendsto

end OMA.PowerConcatenation

namespace OMA.PowerConcatenation

theorem rounded (i : ℕ) : (u i:ℝ) ≤ (x i)^(i+2) ∧ (x i)^(i+2)<(u i:ℝ)+1 := by
  let n := i+2
  have dp : 0 < (D i)^n := pow_pos (denominator_pos i) n
  have ht : u i=(C i)^n/(D i)^n := term_form i
  have lo : (u i)*(D i)^n ≤ (C i)^n := by rw [ht]; exact Nat.div_mul_le_self _ _
  have hi : (C i)^n < (u i+1)*(D i)^n := by
    rw [ht,mul_comm]
    exact Nat.lt_mul_div_succ _ dp
  have dp' : 0 < (D i:ℝ)^n := by exact_mod_cast dp
  change (u i:ℝ) ≤ ((C i:ℝ)/D i)^n ∧ ((C i:ℝ)/D i)^n < (u i:ℝ)+1
  rw [div_pow]
  exact ⟨(le_div_iff₀ dp').mpr (by exact_mod_cast lo),(div_lt_iff₀ dp').mpr (by exact_mod_cast hi)⟩

theorem power_spread {t y : ℝ} (hy : 0 ≤ y) (ht : y ≤ t) (top : t ≤ 2) (n : ℕ) :
    t^n - y^n ≤ (t-y)*4^n := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have y4 : y^n ≤ 4^n := pow_le_pow_left₀ hy (by linarith) n
    have diff := pow_le_pow_left₀ hy ht n
    have a := mul_le_mul_of_nonneg_left ih (hy.trans ht)
    have b := mul_le_mul_of_nonneg_right y4 (sub_nonneg.mpr ht)
    have c := mul_le_mul_of_nonneg_right top (mul_nonneg (sub_nonneg.mpr ht) (by positivity : 0≤(4:ℝ)^n))
    simp only [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by positivity : 0≤(4:ℝ)^n)]

theorem scaled_prefix_error (i : ℕ) : (K-x i)*(D i) ≤ 1 := by
  have d : (0:ℝ)<D i := by exact_mod_cast denominator_pos i
  have upperBound := (enclosure i).2
  unfold upper at upperBound
  have hi := (le_div_iff₀ d).mp upperBound
  have lo : x i*(D i) = C i := by unfold x; field_simp
  nlinarith

theorem growth_error (i : ℕ) : (u i:ℝ) ≤ K^(i+2) ∧ K^(i+2) < (u i:ℝ)+17 := by
  have xp : 0 ≤ x i := by unfold x; positivity
  have gap := sub_nonneg.mpr (enclosure i).1.le
  have spread := power_spread xp (enclosure i).1.le limit_size.2.le (i+2)
  have small : (4:ℝ)^(i+2) ≤ 16*D i := by
    rw [pow_add]
    norm_num
    have p : (4:ℕ)^i ≤ D i := (Nat.pow_le_pow_left (by decide : 4 ≤ 10) _).trans (denominator_growth i)
    have r : (4:ℝ)^i ≤ D i := by exact_mod_cast p
    linarith
  have smaller := mul_le_mul_of_nonneg_left small gap
  have sc := scaled_prefix_error i
  obtain ⟨lo,hi⟩ := rounded i
  exact ⟨lo.trans (pow_le_pow_left₀ xp (enclosure i).1.le _),by nlinarith⟩

theorem terms_grow (B : ℕ) : ∃ j : ℕ, ∀ i ≥ j, B < u i := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((B:ℝ)+17) limit_size.1
  refine ⟨j,?_⟩
  intro i ij
  have g := growth_error i
  have p := pow_le_pow_right₀ limit_size.1.le (show j ≤ i+2 by omega)
  exact_mod_cast (show (B:ℝ)<u i by linarith)

end OMA.PowerConcatenation

namespace OMA.PowerConcatenation

private def carry (P Q i : ℕ) : ℕ := P*D i - Q*C i
private def blockValue (P Q i : ℕ) : ℕ := W i * carry P Q i

theorem carry_bounds {P Q : ℕ} (hq : 0<Q) (ratio : K*(Q:ℝ)=P) (i : ℕ) :
    Q*C i + carry P Q i = P*D i ∧ 0 < carry P Q i ∧ carry P Q i ≤ Q := by
  have Dp : (0:ℝ)<D i := by exact_mod_cast denominator_pos i
  have Qp : (0:ℝ)<Q := by exact_mod_cast hq
  have e := enclosure i
  have lo := (div_lt_iff₀ Dp).mp e.1
  have hi := (le_div_iff₀ Dp).mp e.2
  have lo' : Q*C i < P*D i := by
    exact_mod_cast (show (Q:ℝ)*C i < (P:ℝ)*D i by nlinarith [mul_lt_mul_of_pos_left lo Qp,congrArg (fun z : ℝ => z*D i) ratio])
  have hi' : P*D i ≤ Q*C i+Q := by
    exact_mod_cast (show (P:ℝ)*D i ≤ (Q:ℝ)*C i+Q by nlinarith [mul_le_mul_of_nonneg_left hi Qp.le,congrArg (fun z : ℝ => z*D i) ratio])
  unfold carry
  omega

theorem carry_step {P Q : ℕ} (hq : 0<Q) (ratio : K*(Q:ℝ)=P) (i : ℕ) :
    blockValue P Q i = Q*u i + carry P Q (i+1) := by
  have E := (carry_bounds hq ratio (i+1)).1
  rw [(append i).1,(append i).2] at E
  have B := congrArg (fun z : ℕ => W i*z) (carry_bounds hq ratio i).1
  unfold blockValue
  nlinarith

theorem block_error {P Q : ℕ} (hq : 0<Q) (ratio : K*(Q:ℝ)=P) (i : ℕ) :
    |(blockValue P Q i:ℝ) - Q*K^(i+2)| ≤ 17*Q := by
  rw [carry_step hq ratio]
  push_cast
  have ec := growth_error i
  have ub : (carry P Q (i+1):ℝ) ≤ Q := by exact_mod_cast (carry_bounds hq ratio (i+1)).2.2
  have qq : (0:ℝ) ≤ Q := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ec.1 qq,mul_le_mul_of_nonneg_left ec.2.le qq,
    show (0:ℝ) ≤ carry P Q (i+1) by positivity]

theorem adjacent_block_error {P Q : ℕ} (hq : 0<Q) (ratio : K*(Q:ℝ)=P) (i : ℕ) :
    |(Q:ℝ)*blockValue P Q (i+1) - P*blockValue P Q i| ≤ 17*Q*(P+Q) := by
  let v := blockValue P Q
  let e (j : ℕ) : ℝ := (v j:ℝ)-Q*K^(j+2)
  have ep (j : ℕ) : |e j| ≤ 17*Q := block_error hq ratio j
  have link : (Q:ℝ)*v (i+1)-P*v i = Q*e (i+1)-P*e i := by
    dsimp [e]
    rw [show i+1+2=(i+2)+1 by omega,pow_succ]
    nlinarith [congrArg (fun t : ℝ => t*(Q:ℝ)*K^(i+2)) ratio]
  change |(Q:ℝ)*v (i+1)-P*v i| ≤ _
  rw [link]
  calc
    _ ≤ |(Q:ℝ)*e (i+1)| + |(P:ℝ)*e i| := abs_sub _ _
    _ ≤ Q*(17*Q)+P*(17*Q) := by
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ)≤Q),abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ)≤P)]
      gcongr <;> apply ep
    _ = _ := by ring

theorem eventual_common_divisor (B : ℕ) :
    ∃ d : ℕ, B<d ∧ ∃ N : ℕ, ∀ i ≥ N, d ∣ W i := by
  obtain ⟨h,big⟩ := pow_unbounded_of_one_lt B (by decide : 1<(10:ℕ))
  obtain ⟨N,large⟩ := terms_grow (10^h)
  refine ⟨10^h,big,N,?_⟩
  intro i hi
  have g := (large i hi).trans (digit_bound i)
  unfold W at g ⊢
  exact pow_dvd_pow _ (by
    by_contra! lt
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<10) lt.le)) g)

theorem exact_blocks {P Q : ℕ} (hq : 0<Q) (ratio : K*(Q:ℝ)=P) :
    ∃ N : ℕ, ∀ i ≥ N, Q*blockValue P Q (i+1)=P*blockValue P Q i := by
  let B := 17*Q*(P+Q)
  obtain ⟨d,large,N,common⟩ := eventual_common_divisor B
  refine ⟨N,?_⟩
  intro i hi
  let X := Q*blockValue P Q (i+1)
  let Y := P*blockValue P Q i
  have xd : d ∣ X := (common (i+1) (by omega)).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have yd : d ∣ Y := (common i hi).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have b := abs_le.mp (adjacent_block_error hq ratio i)
  have xy : X ≤ Y+B := by
    exact_mod_cast (show (Q:ℝ)*blockValue P Q (i+1) ≤ (P:ℝ)*blockValue P Q i+17*Q*(P+Q) by linarith)
  have yx : Y ≤ X+B := by
    exact_mod_cast (show (P:ℝ)*blockValue P Q i ≤ (Q:ℝ)*blockValue P Q (i+1)+17*Q*(P+Q) by linarith)
  change X=Y
  rcases lt_trichotomy X Y with lt | eq | gt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub yd xd)
    omega
  · exact eq
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub xd yd)
    omega

end OMA.PowerConcatenation

namespace OMA.PowerConcatenation

theorem no_nonintegral_ratio {P Q : ℕ} (large : 1<Q) (cop : P.Coprime Q)
    (ratio : K*(Q:ℝ)=P) : False := by
  let v := blockValue P Q
  have qp : 0<Q := by omega
  obtain ⟨N,succ_eq⟩ := exact_blocks qp ratio
  have chain (j : ℕ) : Q^j * v (N+j) = P^j*v N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step : Q*v (N+j+1)=P*v (N+j) := succ_eq (N+j) (by omega)
      calc
        _ = Q^j*(Q*v (N+j+1)) := by rw [pow_succ]; ac_rfl
        _ = Q^j*(P*v (N+j)) := by rw [step]
        _ = P*(Q^j*v (N+j)) := by ring
        _ = P^(j+1)*v N := by rw [ih,pow_succ]; ring
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (v N) large
  have dvd : Q^j ∣ P^j*v N := ⟨v (N+j),(chain j).symm⟩
  have vg : Q^j ∣ v N := ((cop.symm.pow_left _).pow_right _).dvd_of_dvd_mul_left dvd
  have pos : 0 < v N :=
    Nat.mul_pos (Nat.zero_lt_of_lt (weight_lower N)) (carry_bounds qp ratio N).2.1
  exact (not_lt_of_ge (Nat.le_of_dvd pos vg)) hj

theorem limit_irrational : Irrational K := by
  rintro ⟨q,hq⟩
  have h0 : (0:ℝ)<(q:ℝ) := by rw [hq]; linarith [limit_size.1]
  have q0 : 0<q := by exact_mod_cast h0
  have nn : (q.num.natAbs : ℤ)=q.num := by
    have := Rat.num_pos.mpr q0
    omega
  have den : (0:ℝ)<q.den := by exact_mod_cast q.pos
  have ratio : K*(q.den:ℝ)=q.num.natAbs := by
    have num : (q.num.natAbs:ℝ) = (q.num:ℝ) := by
      calc
        _ = ((q.num.natAbs : ℤ):ℝ) := (Int.cast_natCast _).symm
        _ = (q.num:ℝ) := congrArg (fun z : ℤ => (z:ℝ)) nn
    rw [num,← hq,Rat.cast_def]
    field_simp
  have qbig : 1 < q.den := by
    by_contra! small
    have d : q.den = 1 := by have := q.pos; omega
    rw [d,Nat.cast_one,mul_one] at ratio
    have lo : 1 < q.num.natAbs := by exact_mod_cast (ratio ▸ limit_size.1)
    have hi : q.num.natAbs < 2 := by exact_mod_cast (ratio ▸ limit_size.2)
    omega
  exact no_nonintegral_ratio qbig q.reduced ratio

end OMA.PowerConcatenation

namespace OMA.PowerConcatenation

theorem denominator_superexponential {V : ℕ} (vp : 0<V) :
    ∃ N : ℕ, ∀ i ≥ N, V^(i+2) < D i := by
  obtain ⟨s,hs⟩ := terms_grow (2*V)
  have dominate (j : ℕ) : (2*V)^j ≤ D (s+j) := by
    induction j with
    | zero => simp only [pow_zero, Nat.add_zero]; exact denominator_pos s
    | succ j ih =>
      rw [pow_succ,← Nat.add_assoc,(append (s+j)).2]
      exact Nat.mul_le_mul ih ((hs _ (Nat.le_add_right _ _)).le.trans (digit_bound _).le)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (V^(s+2)) (by decide : 1 < (2:ℕ))
  refine ⟨s+L,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ i by omega)
  have h2 : V^(s+2) < 2^j := hL.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ = V^(s+2)*V^j := by rw [← pow_add]; congr 1; omega
    _ < 2^j*V^j := Nat.mul_lt_mul_of_pos_right h2 (pow_pos vp _)
    _ = (2*V)^j := (mul_pow _ _ _).symm
    _ ≤ _ := dominate j

theorem power_error_superexponential {A : ℕ} (ap : 0<A) :
    ∃ N : ℕ, ∀ i ≥ N, (K^(i+2)-(x i)^(i+2))*(A:ℝ)^(i+2)<1 := by
  obtain ⟨N,hN⟩ := denominator_superexponential (show 0<4*A by positivity)
  refine ⟨N,?_⟩
  intro i hi
  have xp : 0 ≤ x i := by unfold x; positivity
  have sp := power_spread xp (enclosure i).1.le limit_size.2.le (i+2)
  have cap : (4*(A:ℝ))^(i+2)<D i := by exact_mod_cast hN i hi
  have p : 0 ≤ (A:ℝ)^(i+2) := by positivity
  have gap := sub_pos.mpr (enclosure i).1
  have lo := mul_le_mul_of_nonneg_right sp p
  have hi' := mul_lt_mul_of_pos_left cap gap
  rw [mul_pow] at hi'
  nlinarith [scaled_prefix_error i]

private def failure (i : ℕ) := u i ≠ ⌊K^(i+2)⌋₊

theorem miss_size {i : ℕ} (h : failure i) :
    (u i:ℝ)+1 ≤ K^(i+2) ∧ K^(i+2)-((u i:ℝ)+1)<K^(i+2)-(x i)^(i+2) := by
  have low := (growth_error i).1
  have hn : u i ≤ ⌊K^(i+2)⌋₊ := Nat.le_floor low
  change u i ≠ ⌊K^(i+2)⌋₊ at h
  have hs : u i + 1 ≤ ⌊K^(i+2)⌋₊ := by omega
  have hr := (Nat.le_floor_iff (show 0≤K^(i+2) by
    exact pow_nonneg (by linarith [limit_size.1]) _)).mp hs
  push_cast at hr
  exact ⟨hr,by linarith [(rounded i).2]⟩

end OMA.PowerConcatenation

namespace OMA.PowerConcatenation

theorem product_control {h i B : ℕ} {m : ℝ} (b : 1 ≤ B) (hm : 0 ≤ m) (bound : m ≤ K^(i+2)) :
    (B:ℝ)*m^h ≤ ((B*2^h:ℕ):ℝ)^(i+2) := by
  have h2 := pow_le_pow_left₀ (show 0 ≤ K by linarith [limit_size.1]) limit_size.2.le (i+2)
  have estimate := pow_le_pow_left₀ hm (bound.trans h2) h
  have eq : ((2:ℝ)^(i+2))^h=(2^h)^(i+2) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [eq] at estimate
  push_cast
  rw [mul_pow]
  have b' : 1 ≤ (B:ℝ) := by exact_mod_cast b
  have p : (B:ℝ) ≤ (B:ℝ)^(i+2) := by
    simpa using pow_le_pow_right₀ b' (show 1 ≤ i+2 by omega)
  exact mul_le_mul p estimate (pow_nonneg hm _) (by positivity)

theorem fixed_gap_misses_liouville (d : ℕ) (irr : Irrational (K^d))
    (freq : ∀ N : ℕ, ∃ i ≥ N, failure i ∧ failure (i+d)) : Liouville (K^d) := by
  intro h
  let B : ℕ := 2^d
  let A : ℕ := B*2^h
  have bp : 0 < B := by dsimp [B]; positivity
  have ap : 0 < A := by dsimp [A]; positivity
  obtain ⟨N,small⟩ := power_error_superexponential ap
  obtain ⟨i,hi,f,g⟩ := freq N
  let m : ℕ := u i+1
  let n : ℕ := u (i+d)+1
  have mb : 1 < m := by have := term_pos i; dsimp [m]; omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have mh : 0 < (m:ℝ)^h := pow_pos mp _
  have hm : (m:ℝ) ≤ K^(i+2) := by simpa [m] using (miss_size f).1
  have hn : (n:ℝ) ≤ K^(i+d+2) := by simpa [n] using (miss_size g).1
  have cap : (B:ℝ)*(m:ℝ)^h ≤ (A:ℝ)^(i+2) := product_control (h:=h) bp mp.le hm
  have cap' : (B:ℝ)*(m:ℝ)^h ≤ (A:ℝ)^(i+d+2) := cap.trans
    (pow_le_pow_right₀ (show 1 ≤ (A:ℝ) by exact_mod_cast (show 1 ≤ A from ap)) (by omega))
  have e (j : ℕ) (hj : j ≥ N) (fails : failure j) :
      (K^(j+2)-((u j:ℝ)+1))*(A:ℝ)^(j+2) < 1 :=
    (mul_lt_mul_of_pos_right (miss_size fails).2 (by positivity)).trans (small j hj)
  have e1 : (K^(i+2)-(m:ℝ))*((B:ℝ)*(m:ℝ)^h) < 1 :=
    (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hm)).trans_lt (by simpa only [m,Nat.cast_add,Nat.cast_one] using e i hi f)
  have e2 : (K^(i+d+2)-(n:ℝ))*((B:ℝ)*(m:ℝ)^h) < 1 :=
    (mul_le_mul_of_nonneg_left cap' (sub_nonneg.mpr hn)).trans_lt (by simpa only [n,Nat.cast_add,Nat.cast_one] using e (i+d) (by omega) g)
  have ident : K^d*(m:ℝ)-(n:ℝ) =
      (K^(i+d+2)-(n:ℝ))-K^d*(K^(i+2)-(m:ℝ)) := by
    rw [show i+d+2=(i+2)+d by omega,pow_add]; ring
  have kl : 0 ≤ K := by linarith [limit_size.1]
  have kk : 0 ≤ K^d := pow_nonneg kl _
  have lg := mul_nonneg (sub_nonneg.mpr hm) mh.le
  have lg' := mul_nonneg (sub_nonneg.mpr hn) mh.le
  have top : K^d ≤ (B:ℝ) := by simpa [B] using pow_le_pow_left₀ kl limit_size.2.le d
  have bound : |K^d*(m:ℝ)-(n:ℝ)| * (m:ℝ)^h < 1 := by
    rw [ident,← abs_of_pos mh,← abs_mul,abs_lt]
    have one : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B from bp)
    have a := mul_le_mul_of_nonneg_right top lg
    have b := mul_le_mul_of_nonneg_right one lg'
    constructor <;> nlinarith [mul_nonneg kk lg]
  refine ⟨(n:ℤ),(m:ℤ),by exact_mod_cast mb,irr.ne_rational _ _,?_⟩
  simp only [Int.cast_natCast]
  rw [show K^d-(n:ℝ)/m=(K^d*m-n)/m by field_simp,abs_div,abs_of_pos mp]
  apply (lt_div_iff₀ mh).mpr
  rw [div_mul_eq_mul_div]
  exact (div_lt_one mp).mpr (bound.trans_le (by exact_mod_cast mb.le))

theorem adjacent_misses_liouville
    (freq : ∀ N : ℕ, ∃ i ≥ N, failure i ∧ failure (i+1)) : Liouville K := by
  simpa using fixed_gap_misses_liouville 1 (by simpa using limit_irrational) freq

theorem adjacent_misses_transcendental
    (freq : ∀ N : ℕ, ∃ i ≥ N, failure i ∧ failure (i+1)) : Transcendental ℤ K :=
  (adjacent_misses_liouville freq).transcendental

theorem algebraic_exception_spacing (alg : IsAlgebraic ℤ K) (L : ℕ)
    (irr : ∀ d : ℕ, 0 < d → d ≤ L → Irrational (K^d)) :
    ∃ N : ℕ, ∀ i ≥ N, failure i → ∀ d : ℕ, 0 < d → d ≤ L → ¬failure (i+d) := by
  induction L with
  | zero => exact ⟨0,by intros; omega⟩
  | succ L ih =>
    obtain ⟨N,hN⟩ := ih (fun d hd dl => irr d hd (by omega))
    have sparse : ¬(∀ M : ℕ, ∃ i ≥ M, failure i ∧ failure (i+(L+1))) := by
      intro freq
      exact (fixed_gap_misses_liouville (L+1) (irr _ (by omega) (by omega)) freq).transcendental (alg.pow _)
    push Not at sparse
    obtain ⟨M,hM⟩ := sparse
    refine ⟨max N M,?_⟩
    intro i hi bad d pos small
    rcases Nat.eq_or_lt_of_le small with eq | lt
    · subst d; exact hM _ ((le_max_right _ _).trans hi) bad
    · exact hN _ ((le_max_left _ _).trans hi) bad _ pos (by omega)

end OMA.PowerConcatenation

namespace OMA.R_oeis_a390457_R1
open OMA.PowerConcatenation OMA.S_oeis_a390457 Filter

/-- Every proper positive power of the limit avoids the integers. -/
def H1 : Prop := ∀ k : ℝ, Tendsto kk atTop (nhds k) → ∀ i z : ℕ, k^(i+2) ≠ z

/-- The indicated integer inequality involves only finite decimal prefixes. -/
def H2 : Prop := ∀ i j : ℕ, (st (j+1)).1^(i+2) < (a (i+2)+1)*(10^(st (j+1)).2)^(i+2)

/-- Every limit permitted by the original problem exists uniquely and is irrational. -/
theorem decimal_limit_exists_irrational : ∃! k : ℝ, Tendsto kk atTop (nhds k) ∧ Irrational k :=
  ⟨K,⟨registered_limit,limit_irrational⟩,fun _ h => tendsto_nhds_unique h.1 registered_limit⟩

/-- Recurrent failures spaced by d force every irrational d-th power of the limit to be Liouville. -/
theorem decimal_gap_obstruction {k : ℝ} (lim : Tendsto kk atTop (nhds k)) (d : ℕ)
    (irr : Irrational (k^d)) (occur : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧
      a n ≠ ⌊k^n⌋₊ ∧ a (n+d) ≠ ⌊k^(n+d)⌋₊) : Liouville (k^d) := by
  obtain rfl : k=K := tendsto_nhds_unique lim registered_limit
  apply fixed_gap_misses_liouville _ irr
  intro N
  obtain ⟨n,hn,_,first,second⟩ := occur (N+2)
  refine ⟨n-2,by omega,?_,?_⟩
  · simpa only [OMA.PowerConcatenation.failure,u,show n-2+2=n by omega] using first
  · simpa only [OMA.PowerConcatenation.failure,u,show n-2+d+2=n+d by omega] using second

theorem finite_prefix_test (i j : ℕ) :
    C j^(i+2)<(u i+1)*D j^(i+2) ↔ (x j)^(i+2)<(u i:ℝ)+1 := by
  unfold x
  rw [div_pow,div_lt_iff₀ (show 0<(D j:ℝ)^(i+2) from pow_pos (by exact_mod_cast denominator_pos j) _)]
  exact_mod_cast Iff.rfl

theorem necessary (proof : type_of% @OMA.S_oeis_a390457.main) : H1 ∧ H2 := by
  have valid (i : ℕ) : u i = ⌊K^(i+2)⌋₊ := proof K registered_limit (i+2) (by omega)
  have positive (i : ℕ) : 0≤x i := by unfold x; positivity
  constructor
  · intro k hk i z isInt
    obtain rfl : k=K := tendsto_nhds_unique hk registered_limit
    have same := valid i
    rw [isInt,Nat.floor_natCast] at same
    have strict := pow_lt_pow_left₀ (enclosure i).1 (positive i) (by omega : i+2 ≠ 0)
    rw [isInt,← same] at strict
    exact (not_lt_of_ge (rounded i).1) strict
  · intro i j
    apply (finite_prefix_test _ _).mpr
    have le := pow_le_pow_left₀ (positive j) (enclosure j).1.le (i+2)
    apply le.trans_lt
    rw [valid i]
    exact Nat.lt_floor_add_one _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390457.main := by
  intro noninteger tests k hk n hn
  obtain rfl : k=K := tendsto_nhds_unique hk registered_limit
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      change a 1 = ⌊K^1⌋₊
      rw [pow_one]
      have a1 : a 1=1 := by decide
      rw [a1,eq_comm]
      exact (Nat.floor_eq_iff (by linarith [limit_size.1])).mpr (by
        norm_num; exact ⟨limit_size.1.le,limit_size.2⟩)
    | succ i =>
      change u i = ⌊K^(i+2)⌋₊
      have bound : K^(i+2) ≤ (u i:ℝ)+1 := le_of_tendsto (prefix_tendsto.pow (i+2))
        (Eventually.of_forall (fun j => ((finite_prefix_test _ _).mp (tests i j)).le))
      have ne : K^(i+2) ≠ (u i:ℝ)+1 := by simpa using noninteger K registered_limit i (u i+1)
      exact ((Nat.floor_eq_iff (pow_nonneg (by linarith [limit_size.1]) _)).mpr
        ⟨(growth_error i).1,lt_of_le_of_ne bound ne⟩).symm

end OMA.R_oeis_a390457_R1
