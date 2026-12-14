import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-! # Source constraints and ordinary successor runs in the 16381 branch

Two Fermat prime factors impose explicit constraints on the repeated odd
prime divisors. With three such divisors, exact orders and the physical
mass give the third prime, the binary-index sieve, and restrictions on
the second Fermat component. Separately, bounded many ordinary successor
breaks and repeated prime divisors imply a uniform bound on the
two-adic exponent, without bounding the lengths of individual runs. -/

section

/- A bounded third repeated prime in the 16381 alternative.

The genuine simple-prime product excludes the simultaneous ordinary primes
126943 and 131071. The two remaining path forests certify a strict lower
bound of 1.00001 on the kernel product. Admissibility gives at most 950
kernel primes and forces one of them below 480000000.
-/

/- A potential for ordinary prime paths, with discounts for composites
in the two possible short transitions. -/

namespace OMA.Large128.Mod35

private def table (r : ℕ) : ℕ :=
  #[7296,8192,6436,4680,5120,7808,6560,6440,4608,7328,7808,4904,6432,4682,7328,
    7744,8192,6440,4681,7328,6656,7424,6400,4672,7312,5024,8192,6440,4682,7296,
    7808,8192,4608,4682,6400][r%35]!

def coeff (r : ℕ) : ℚ := (table r : ℚ)/4096
def beta (p : ℕ) : ℚ := 1 + coeff p / ((p:ℚ)-1)

private def free (r : ℕ) : Prop := r%5≠0 ∧ r%7≠0
private instance (r : ℕ) : Decidable (free r) := inferInstanceAs (Decidable (_∧_))

private theorem data : ∀ r : Fin 35,
    4608 ≤ table r ∧ table r ≤ 8192 ∧
    (free (2*r.val+34) → 8192 + table (2*r.val+34) ≤ 2*table r) ∧
    (free (8*r.val+34) → 32768 + table (8*r.val+34) ≤ 8*table r) := by
  decide +kernel

private theorem table_res {p r : ℕ} (h : p%35=r%35) : table p=table r := by simp only [table,h]

theorem coeff_congr {p r : ℕ} (h : p ≡ r [MOD 35]) : coeff p=coeff r := by
  unfold coeff
  rw [table_res h]

theorem coeff_bounds (p : ℕ) : 9/8 ≤ coeff p ∧ coeff p ≤ 2 := by
  obtain ⟨lo,hi,_,_⟩ := data ⟨p%35,Nat.mod_lt _ (by decide)⟩
  change 4608 ≤ table (p%35) at lo
  change table (p%35) ≤ 8192 at hi
  rw [table_res (p:=p%35) (r:=p) (Nat.mod_mod ..)] at lo hi
  have lq : (4608:ℚ) ≤ table p := by exact_mod_cast lo
  have hq : (table p:ℚ) ≤ 8192 := by exact_mod_cast hi
  unfold coeff
  constructor <;> linarith only [lq,hq]

theorem bounds {p : ℕ} (hp : 2≤p) :
    1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  obtain ⟨lo,hi⟩ := coeff_bounds p
  have pp : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold beta
  constructor
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [pp, mul_nonneg (show 0≤coeff p-1 by linarith) (show (0:ℚ)≤p by linarith)]
  · have pd : (0:ℚ)<p-1 := by linarith
    apply (le_div_iff₀ pd).mpr
    have mult := div_mul_cancel₀ (coeff p) (ne_of_gt pd)
    linarith only [mul_add (1:ℚ) 0 0,show (1+coeff p/((p:ℚ)-1))*((p:ℚ)-1) = ((p:ℚ)-1)+coeff p by rw [add_mul,one_mul,mult],hi]

private theorem real_step {p c : ℕ} {t : ℚ} (hc : 2≤c) (hp : 2≤p)
    (tpos : 0<t) (sz : t*((c:ℚ)-1)≤(p:ℚ)-1)
    (coeff_step : t + coeff p ≤ t*coeff c) (slope : coeff p ≤ t) :
    (1+1/(c:ℚ))*beta p ≤ beta c := by
  have cq : (2:ℚ)≤c := by exact_mod_cast hc
  have pq : (2:ℚ)≤p := by exact_mod_cast hp
  have h : coeff p / ((p:ℚ)-1) ≤ coeff p / (t*((c:ℚ)-1)) :=
    div_le_div_of_nonneg_left (by linarith [(coeff_bounds p).1]) (mul_pos tpos (by linarith)) sz
  unfold beta
  apply (mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by positivity : 0≤1+1/(c:ℚ))).trans
  have cd : (0:ℚ)<c-1 := by linarith
  have cz : (0:ℚ)<c := by linarith
  field_simp [cd,cz,tpos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr coeff_step) (show (0:ℚ)≤c by linarith),slope]

private theorem ratio {p c : ℕ} (pc : p.Prime) (c2 : c%2=1) (c3 : c%3=1) (p2 : p≠2)
    (p3 : p%3=1) (dv : c∣p+1) (no7 : ¬7∣p+1) :
    p+1=2*c ∨ p+1=8*c ∨ 16*c≤p+1 := by
  obtain ⟨n,eq⟩ := dv
  have pp := Nat.odd_iff.mp (pc.odd_of_ne_two p2)
  have tw := congrArg (·%2) eq
  have th := congrArg (·%3) eq
  rw [Nat.mul_mod,c2,one_mul,Nat.mod_mod] at tw
  rw [Nat.mul_mod,c3,one_mul,Nat.mod_mod] at th
  by_cases low : n<16
  · have alt : n=2 ∨ n=8 ∨ n=14 := by omega
    rcases alt with rfl|rfl|rfl
    · exact Or.inl (eq.trans (Nat.mul_comm c 2))
    · exact Or.inr (Or.inl (eq.trans (Nat.mul_comm c 8)))
    · exact (no7 ⟨2*c,by omega⟩).elim
  · exact Or.inr (Or.inr (eq ▸ (Nat.mul_le_mul_right c (by omega : 16≤n)).trans_eq (Nat.mul_comm n c)))

private theorem table_edge {c p : ℕ} (pp : p.Prime) (large : 7<p) (t : ℕ)
    (tcase : t=2 ∨ t=8) (eq : p+1=t*c) : (t:ℚ)+coeff p ≤ t*coeff c := by
  let r : Fin 35 := ⟨c%35,Nat.mod_lt _ (by decide)⟩
  have cr : c ≡ r.val [MOD 35] := (Nat.mod_modEq _ _).symm
  have pr : p ≡ t*r.val+34 [MOD 35] := by
    have eq35 : p+35=t*c+34 := by omega
    have congr := (cr.mul_left t).add_right 34
    rw [←eq35] at congr
    exact (Nat.add_modulus_modEq_iff).mp congr
  have f5 : p%5≠0 := fun eq5 => (by omega : 5≠p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp (Nat.dvd_iff_mod_eq_zero.mpr eq5))
  have f7 : p%7≠0 := fun eq7 => (by omega : 7≠p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp (Nat.dvd_iff_mod_eq_zero.mpr eq7))
  have fr : free (t*r.val+34) := ⟨(pr.of_dvd (by decide : 5∣35)) ▸ f5,
    (pr.of_dvd (by decide : 7∣35)) ▸ f7⟩
  have a := data r
  have rtab : table c=table r.val := table_res cr
  have ptab : table p=table (t*r.val+34) := table_res pr
  unfold coeff
  rw [rtab,ptab]
  rcases tcase with rfl|rfl
  · have hh := a.2.2.1 fr
    have hq : (8192:ℚ) + table (2*r.val+34) ≤ 2*(table r.val:ℚ) := by exact_mod_cast hh
    norm_num only [Nat.cast_ofNat]
    linarith only [hq]
  · have hh := a.2.2.2 fr
    have hq : (32768:ℚ) + table (8*r.val+34) ≤ 8*(table r.val:ℚ) := by exact_mod_cast hh
    norm_num only [Nat.cast_ofNat]
    linarith only [hq]

/-- A large ordinary child only needs the residues of the two primes and
the uniqueness of the supplier of 7. Composite or shared quotients are included. -/
theorem step {c p : ℕ} (cp : c.Prime) (pp : p.Prime) (cl : 7<c) (pl : 7<p)
    (c3 : c%3=1) (p3 : p%3=1) (dv : c∣p+1) (no7 : ¬7∣p+1) :
    (1+1/(c:ℚ))*beta p ≤ beta c := by
  have c2 := Nat.odd_iff.mp (cp.odd_of_ne_two (by omega))
  have raw := ratio pp c2 c3 (by omega) p3 dv no7
  rcases raw with eq|eq|sz
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<2) _ (table_edge pp pl 2 (Or.inl rfl) eq)
      (coeff_bounds p).2
    have h : (p:ℚ)+1=2*(c:ℚ) := by exact_mod_cast eq
    linarith
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<8) _ (table_edge pp pl 8 (Or.inr rfl) eq)
      (by linarith [(coeff_bounds p).2])
    have h : (p:ℚ)+1=8*(c:ℚ) := by exact_mod_cast eq
    linarith
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<16) _
      (by linarith [(coeff_bounds c).1,(coeff_bounds p).2]) (by linarith [(coeff_bounds p).2])
    have h : 16*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sz
    linarith

end OMA.Large128.Mod35

/- A weighted leaf fiber for any positive integer u whose prime factors
are in the repeated support. Four small exponents use a finite table;
all remaining exponents are bounded by the complete geometric tail. -/

namespace OMA.Large128.Mod35
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def smallCost (r k : ℕ) : ℚ :=
  let p := 2^k*r+104
  if 1≤k ∧ p%3=1 ∧ p%5≠0 ∧ p%7≠0 then coeff p/(2:ℚ)^k else 0

private theorem small_table : ∀ r : Fin 105, r.val%5≠0 → r.val%7≠0 →
    ∑k∈range 9,smallCost r k ≤ 319/256 := by
  decide +kernel

private theorem geometric (T : Finset ℕ) (lo : ∀k∈T,9≤k) :
    ∑k∈T,(2:ℚ)/2^k ≤ 1/128 := by
  let n := max 9 (T.sup id + 1)
  have start : 9≤n := le_max_left _ _
  have sub : T⊆Ico 9 n := by
    intro k hk
    have hk' : k ≤ T.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨lo k hk,(Nat.lt_succ_of_le hk').trans_le (le_max_right _ _)⟩
  have formula : ∀ y, 9≤y → (∑k∈Ico 9 y,(2:ℚ)/2^k) = 1/128-4/2^y := by
    intro y h
    induction y,h using Nat.le_induction with
    | base => norm_num
    | succ m h ih => rw [sum_Ico_succ_top h,ih,pow_succ]; ring
  have inc := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (2:ℚ)/2^k) sub
    (fun _ _ _ => by positivity)
  rw [formula n start] at inc
  linarith only [inc,show (0:ℚ)≤4/2^n by positivity]

private theorem exponent_sum (T : Finset ℕ) (r : Fin 105) (r5 : r.val%5≠0) (r7 : r.val%7≠0) :
    ∑k∈T,(if k<9 then smallCost r k else (2:ℚ)/2^k) ≤ 321/256 := by
  let W (k : ℕ) : ℚ := if k<9 then smallCost r k else 2/2^k
  let A := T.filter (fun k => k<9)
  let H := T.filter (fun k => ¬k<9)
  have a : ∑k∈A,W k ≤ 319/256 := by
    have sub : A ⊆ range 9 := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have inc := sum_le_sum_of_subset_of_nonneg (f:=smallCost r) sub (fun k _ _ => by
      unfold smallCost
      dsimp only
      split_ifs <;> first | positivity | exact div_nonneg (le_trans (by norm_num) (coeff_bounds _).1) (by positivity))
    have ident : ∑k∈A,W k = ∑k∈A,smallCost r k :=
      sum_congr rfl fun k hk => if_pos (mem_filter.mp hk).2
    rw [ident]
    exact inc.trans (small_table r r5 r7)
  have h : ∑k∈H,W k ≤ 1/128 := by
    have ident : ∑k∈H,W k = ∑k∈H,(2:ℚ)/2^k :=
      sum_congr rfl fun k hk => if_neg (mem_filter.mp hk).2
    rw [ident]
    exact geometric H (fun k hk => by have := (mem_filter.mp hk).2; omega)
  have part := T.sum_filter_add_sum_filter_not (fun k => k<9) W
  change (∑k∈A,W k)+(∑k∈H,W k) = ∑k∈T,W k at part
  change ∑k∈T,W k ≤ _
  linarith only [a,h,part]

private theorem leaf_weight {u k q : ℕ} (hu : 2≤u) (hk : 1≤k) (lq : 7<q)
    (eq : q+1=2^k*u) :
    (beta q-1)*((u:ℚ)-1) ≤ coeff q/(2:ℚ)^k := by
  have uq : (2:ℚ)≤u := by exact_mod_cast hu
  have qq : (7:ℚ)<q := by exact_mod_cast lq
  have kt : (2:ℚ)≤2^k := by
    exact_mod_cast ((by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hk))
  have cast : (q:ℚ)+1=(2:ℚ)^k*(u:ℚ) := by exact_mod_cast eq
  have sz : (2:ℚ)^k*((u:ℚ)-1)≤(q:ℚ)-1 := by linarith only [kt,cast]
  have ud : 0<(u:ℚ)-1 := by linarith
  have frac := div_le_div_of_nonneg_left (by linarith [(coeff_bounds q).1] : 0≤coeff q)
    (mul_pos (by positivity : (0:ℚ)<2^k) ud) sz
  calc (beta q-1)*((u:ℚ)-1) = coeff q/((q:ℚ)-1)*((u:ℚ)-1) := by unfold beta; ring
       _ ≤ coeff q/((2:ℚ)^k*((u:ℚ)-1))*((u:ℚ)-1) := mul_le_mul_of_nonneg_right frac ud.le
       _ = coeff q/(2:ℚ)^k := by field_simp

private theorem source_res {u k q : ℕ} (eq : q+1=2^k*u) :
    q ≡ 2^k*(u%105)+104 [MOD 105] := by
  have base : u ≡ u%105 [MOD 105] := (Nat.mod_modEq _ _).symm
  have lift := (base.mul_left (2^k)).add_right 104
  have shift : q+105=2^k*u+104 := by omega
  rw [←shift] at lift
  exact Nat.add_modulus_modEq_iff.mp lift

/-- The product bound only depends on the displayed prime and residue data,
including for composite u and for arbitrarily large exponents k. -/
theorem fiber {u : ℕ} (hu : 25000≤u) (u5 : ¬5∣u) (u7 : ¬7∣u) (Q : Finset ℕ)
    (data : ∀q∈Q,q.Prime ∧ 7<q ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∏q∈Q,beta q) ≤ 1+(251:ℚ)/(200*((u:ℚ)-1)) := by
  classical
  choose! k positive eq using fun q hq => (data q hq).2.2.2
  let r : Fin 105 := ⟨u%105,Nat.mod_lt _ (by decide)⟩
  let A (k : ℕ) : ℚ := if k<9 then smallCost r k else 2/2^k
  have inj : Set.InjOn k Q := by
    intro x hx y hy same
    have ex := eq x hx
    rw [same] at ex
    have ey := eq y hy
    omega
  have term : ∀q∈Q,(beta q-1)*((u:ℚ)-1) ≤ A (k q) := by
    intro q hq
    obtain ⟨qp,big,res,_⟩ := data q hq
    apply (leaf_weight (by omega) (positive q hq) big (eq q hq)).trans
    by_cases small : k q<9
    · have shift := source_res (eq q hq)
      have freeq (p : ℕ) (hp : p.Prime) (lt : p<q) : q%p≠0 := fun mod =>
        lt.ne ((Nat.prime_dvd_prime_iff_eq hp qp).mp (Nat.dvd_iff_mod_eq_zero.mpr mod))
      have p3 : (2^(k q)*r.val+104)%3=1 := Eq.trans (Eq.symm (shift.of_dvd (by decide : 3∣105))) res
      have p5 : (2^(k q)*r.val+104)%5≠0 := (shift.of_dvd (by decide : 5∣105)) ▸ freeq 5 (by decide) (by omega)
      have p7 : (2^(k q)*r.val+104)%7≠0 := (shift.of_dvd (by decide : 7∣105)) ▸ freeq 7 (by decide) big
      rw [show A (k q)=smallCost r (k q) from if_pos small]
      unfold smallCost
      rw [if_pos ⟨positive q hq,p3,p5,p7⟩,coeff_congr (shift.of_dvd (by decide : 35∣105))]
    · dsimp only [A]
      rw [if_neg small]
      exact div_le_div_of_nonneg_right (coeff_bounds q).2 (by positivity)
  have reg (p : ℕ) (pd : p∣105) (nd : ¬p∣u) : r.val%p≠0 := by
    have h := (Nat.mod_modEq u 105).of_dvd pd
    exact fun z => nd (Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Eq.symm h) z))
  have total := exponent_sum (Q.image k) r (reg 5 (by decide) u5) (reg 7 (by decide) u7)
  change ∑t∈Q.image k,A t ≤ _ at total
  rw [sum_image inj] at total
  have s := (sum_le_sum term).trans total
  rw [←sum_mul] at s
  let M : ℚ := ∑q∈Q,(beta q-1)
  let V : ℚ := ∏q∈Q,beta q
  change M*((u:ℚ)-1) ≤ 321/256 at s
  have nonneg : ∀q∈Q,0≤beta q-1 := by
    intro q hq
    have large := (data q hq).2.1
    have lower := (bounds (by omega : 2≤q)).1
    have : (0:ℚ)≤1/q := by positivity
    linarith
  have ppos : 0≤V := prod_nonneg (fun q hq => by linarith [nonneg q hq])
  have prodle := one_sub_sum_mul_prod_le Q (fun q => beta q-1) nonneg
  simp only [add_sub_cancel] at prodle
  change (1-M)*V≤1 at prodle
  have ug : (25000:ℚ)≤u := by exact_mod_cast hu
  have up : 0<(u:ℚ)-1 := by linarith
  have small : M≤(321/256)/((u:ℚ)-1) := (le_div_iff₀ up).mpr s
  have room : (1:ℚ)-(321/256)/((u:ℚ)-1)>0 := by
    have := (div_lt_iff₀ up).mpr (by linarith : (321/256:ℚ)<1*((u:ℚ)-1))
    linarith
  have rat : V ≤ 1/(1-(321/256)/((u:ℚ)-1)) := by
    apply (le_div_iff₀ room).mpr
    nlinarith only [prodle, mul_nonneg (sub_nonneg.mpr small) ppos]
  apply rat.trans
  rw [div_le_iff₀ room]
  field_simp
  linarith

end OMA.Large128.Mod35

/- Weighted kernel-leaf and Mersenne path bounds for the H3 hypotheses of reduction 44122.

The dyadic exponent, the repeated-prime product, the finite Mersenne weights,
the Mersenne tail, and the kernel-leaf weights enter independently.
The coefficient of the modular fiber table is a free rational parameter.
-/


/- Weighted kernel leaves and independent Mersenne weights for the 128-modulo-256 branch. -/

namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

abbrev oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

abbrev FiberData (N : Finset ℕ) (u : ℕ) :=
  u≠0 ∧ u≠1 ∧ ∀r : ℕ, r.Prime → r∣u → r∈N

abbrev KernelLeaf (N : Finset ℕ) (q : ℕ) :=
  2∣q+1 ∧ (q+1)%3=2 ∧ oddPart q≠1 ∧ ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N

abbrev KernelBound (N P : Finset ℕ) (β : ℕ → ℚ) (F : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) → ∏q∈L, β q ≤ F

abbrev MersenneBound (P : Finset ℕ) (β : ℕ → ℚ) (M : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, ∃k : ℕ, q+1=2^k) → ∏q∈L, β q ≤ M

abbrev FiberPoints (u : ℕ) (A : Finset ℕ) :=
  ∀q∈A, (q+1)%3=2 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u

abbrev FiberBound (N P : Finset ℕ) (β x : ℕ → ℚ) :=
  ∀u : ℕ, FiberData N u → 3≤u → u%3≠0 → ∀A : Finset ℕ, A⊆P →
    FiberPoints u A → ∏q∈A, β q ≤ 1+x u

abbrev EdgeBound (N P : Finset ℕ) (β : ℕ → ℚ) :=
  ∀p∈P, ∀c∈P, c∣p+1 →
    (∀d : ℕ, d.Prime → d≠2 → d∉N → d∣p+1 → c≤d) →
    β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c

abbrev Balance (m K K' : ℕ) (P : Finset ℕ) :=
  (2^m+1)*K'*(∏p∈P, (p+1))=2^(m+1)*K*(∏p∈P, p)

theorem fiber_inputs {N : Finset ℕ} (floor : ∀z∈N, 25000≤z) {u : ℕ} (hu : FiberData N u) :
    25001≤u ∧ ¬3∣u ∧ ¬5∣u ∧ ¬7∣u := by
  have le := floor _ (hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u))
  have upper := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
  have off {r : ℕ} (rp : r.Prime) (rl : r<25000) : ¬r∣u :=
    fun rd => (not_le_of_gt rl) (floor r (hu.2.2 r rp rd))
  have n2 := off Nat.prime_two (by decide)
  exact ⟨by omega,off Nat.prime_three (by decide),off (by norm_num) (by decide),off (by norm_num) (by decide)⟩

theorem fiber_floor {A : Finset ℕ} {u : ℕ} (ul : 25001≤u) (pts : FiberPoints u A) :
    ∀q∈A,50000≤q := by
  intro q hq
  obtain ⟨_,k,hk,eq⟩ := pts q hq
  have ge : 2^1≤2^k := Nat.pow_le_pow_right (by decide) hk
  have big := Nat.mul_le_mul_right u ge
  omega

theorem product_from_sum {ι : Type*} [DecidableEq ι] (U : Finset ι) (x : ι → ℚ) {D : ℚ}
    (nn : ∀u∈U, 0≤x u) (lt1 : D<1) (mass : ∑u∈U,x u ≤ D) :
    ∏u∈U,(1+x u) ≤ 1/(1-D) := by
  have crude := one_sub_sum_mul_prod_le U x nn
  have pos : 0 ≤ ∏u∈U,(1+x u) := Finset.prod_nonneg fun u hu => by linarith [nn u hu]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-D≤1-∑u∈U,x u) pos]

/-- An additive bound on the excess of the actual leaf weights gives a direct product bound. -/
theorem nleaf_additive {N P : Finset ℕ} {β : ℕ → ℚ} {D : ℚ} (lt1 : D<1)
    (one : ∀q∈P,1≤β q) (mass : ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) →
      ∑q∈L,(β q-1) ≤ D) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  have h := product_from_sum L (fun q => β q-1)
    (fun q hq => by linarith [one q (sub hq)]) lt1 (mass L sub leaf)
  simpa only [add_sub_cancel] using h

/-- Group the original weights by odd part. A caller may provide a different product
estimate on every fiber or restrict it to the actual simple primes in P. -/
theorem nleaf3 {N P : Finset ℕ} {β x : ℕ → ℚ} {D : ℚ}
    (no3 : 3∉N) (positive : ∀q∈P, 0≤β q) (nn : ∀u, FiberData N u → 0≤x u)
    (lt1 : D<1) (mass : ∀U : Finset ℕ, (∀u∈U, FiberData N u) → ∑u∈U, x u ≤ D)
    (fiber : FiberBound N P β x) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  let U := L.image oddPart
  have data : ∀q∈L, oddPart q≠0 ∧ ¬2∣oddPart q ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*oddPart q := by
    intro q hq
    have nz : q+1≠0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 nz).ne',Nat.not_dvd_ordCompl Nat.prime_two nz,
      Nat.prime_two.factorization_pos_of_dvd nz (leaf q hq).1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have actual : ∀u∈U, FiberData N u ∧ 3≤u ∧ u%3≠0 := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨nz,odd,_,_⟩ := data q hq
    obtain ⟨_,_,ne,smooth⟩ := leaf q hq
    have factors : ∀r : ℕ, r.Prime → r∣oddPart q → r∈N := fun r rp rd =>
      smooth r rp (fun e => odd (e ▸ rd)) (rd.trans (Nat.ordCompl_dvd (q+1) 2))
    exact ⟨⟨nz,ne,factors⟩,by omega,fun d => no3 (factors 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero d))⟩
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine (Finset.prod_le_prod (g:=fun u : ℕ => 1+x u)
    (fun u _ => Finset.prod_nonneg fun q hq => positive q (sub (Finset.mem_filter.mp hq).1)) ?_).trans
    (product_from_sum U x (fun u hu => nn u (actual u hu).1) lt1 (mass U fun u hu => (actual u hu).1))
  intro u hu
  obtain ⟨du,ul,u3⟩ := actual u hu
  apply fiber u du ul u3 _ (fun q hq => sub (Finset.mem_filter.mp hq).1)
  intro q hq
  obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,_,hk,eq⟩ := data q hqL
  exact ⟨(leaf q hqL).2.1,_,hk,by simpa only [hqu] using eq⟩

end OMA.WeightedLeaf128

/- The path-product estimate with three independent rational bounds. -/
namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

/-- The exact dyadic and repeated-prime factors multiply independent upper bounds on
Mersenne leaves and on the true weights of all the other leaves. -/
theorem masterU_exact {m K K' : ℕ} {N P : Finset ℕ} {β : ℕ → ℚ} {M F : ℚ}
    (hP : ∀p∈P, p.Prime ∧ p≠2) (hN : ∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z)
    (hK : ∀c : ℕ, c.Prime → c∣K → c∈N) (E : Balance m K K' P)
    (hB : ∀p∈P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (h4 : EdgeBound N P β) (hF : KernelBound N P β F) (hM : MersenneBound P β M) :
    2 ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(M*F) := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => oddPart q≠1) β
  have hzleaves : ∏q∈(P.filter (fun q => g q∉P)).filter (fun q => oddPart q≠1), β q ≤ F := by
    apply hF _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,hne⟩ := Finset.mem_filter.mp hq
    have prime := hP q (hLP q hqL)
    have h2 : 2∣q+1 := by
      rcases prime.1.eq_two_or_odd with e|o
      · exact absurd e prime.2
      · omega
    have hn3 : ¬3∣q+1 := fun d => by
      have := (hN 3 (hleaf q hqL 3 Nat.prime_three (by decide) d)).2.1
      omega
    have hnq : ¬3∣q := fun d => by
      have eq := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime.1).mp d).symm
      have odd3 : oddPart 3=1 := by
        change 4/2^(4:ℕ).factorization 2=1
        rw [show (4:ℕ)=2^2 by decide,Nat.prime_two.factorization_pow]
        norm_num
      exact hne (eq ▸ odd3)
    exact ⟨h2,by omega,hne,hleaf q hqL⟩
  have hmleaves : ∏q∈(P.filter (fun q => g q∉P)).filter (fun q => ¬oddPart q≠1), β q ≤ M := by
    apply hM _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1)
    intro q hq
    have one : oddPart q=1 := not_not.mp (Finset.mem_filter.mp hq).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    exact ⟨_,by simpa only [one,mul_one] using eq.symm⟩
  have prodLeaves : ∏q∈P.filter (fun q => g q∉P), β q ≤ M*F := by
    rw [←hsplit,mul_comm M F]
    have f0 : 0≤F := (Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le).trans hzleaves
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le) f0
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have ratio0 : 0≤(K':ℚ)/K := div_nonneg (Nat.cast_nonneg _) hKq.le
  calc 2 = (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,(1+1/(p:ℚ))) := hEq.symm
       _ ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(M*F) :=
         mul_le_mul_of_nonneg_left (hpath.trans prodLeaves) (mul_nonneg (by positivity) ratio0)

/-- Round each factor separately. In H3 the exponent lower bound b is 128. -/
theorem masterU {m K K' b : ℕ} {N P : Finset ℕ} {β : ℕ → ℚ} {M F C : ℚ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (E : Balance m K K' P)
    (hB : ∀p∈P,1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (h4 : EdgeBound N P β) (hF : KernelBound N P β F) (hM : MersenneBound P β M)
    (hm : b ≤ m) (hC : (K':ℚ)/K ≤ C) : 2 ≤ (1+1/(2:ℚ)^b)*C*(M*F) := by
  have f0 : 0≤F := by
    have h := hF ∅ (by simp) (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  have m0 : 0≤M := by
    have h := hM ∅ (by simp) (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  have powers : (2:ℚ)^b ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
  have reciprocal : 1/(2:ℚ)^m ≤ 1/(2:ℚ)^b := one_div_le_one_div_of_le (by positivity) powers
  have dy : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^b := by linarith
  exact (masterU_exact hP hN hK E hB h4 hF hM).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul dy hC (by positivity) (by positivity)) (mul_nonneg m0 f0))

end OMA.WeightedLeaf128

/- The exact kernel ratio and reciprocal masses at the H3 support floor. -/
namespace OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem ratio_25000 {N Z : Finset ℕ} (hZ : Z⊆N) (hNb : ∀z∈N, 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) :
    ∏z∈Z,(1+1/(z:ℚ)^2) ≤ 1+1/625000000 := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (25000 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 125000 * (5 / (z : ℚ)) = 1 / 25000 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 125000 * (5 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

theorem smooth_25000 {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/5000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 5001 / 5000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_mass {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/25000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/5000)) :=
      mul_le_mul_of_nonneg_left (smooth_25000 hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/25000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_25000 {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/25000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/25000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_mass hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)


/-- Adapt a modular table, stated solely for prime rows, to the actual weighted forest.
The comparison between beta and the table is used only at q at least 50000. -/
theorem fiber_table {N P : Finset ℕ} {β γ : ℕ → ℚ} {C : ℚ}
    (floor : ∀z∈N,25000≤z) (pr : ∀p∈P,p.Prime)
    (nn : ∀p∈P,0≤β p) (compare : ∀p∈P,50000≤p → β p≤γ p)
    (table : ∀u : ℕ, 25000≤u → ¬5∣u → ¬7∣u → ∀A : Finset ℕ,
      (∀q∈A, q.Prime ∧ 7<q ∧ q%3=1 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u) →
      ∏q∈A, γ q ≤ 1+C/((u:ℚ)-1)) : FiberBound N P β (fun u => C/((u:ℚ)-1)) := by
  intro u du _ _ A sub points
  obtain ⟨ug,_,u5,u7⟩ := fiber_inputs floor du
  have large := fiber_floor ug points
  refine (Finset.prod_le_prod (fun q hq => nn q (sub hq))
    (fun q hq => compare q (sub hq) (large q hq))).trans (table u (by omega) u5 u7 A ?_)
  intro q hq
  obtain ⟨rem,e⟩ := points q hq
  exact ⟨pr q (sub hq),by have := large q hq; omega,by omega,e⟩

end OMA.WeightedLeaf128

/- The Mersenne roots before exponent 31 and the contribution of the entire remaining tail. -/
namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

def mersenneFront : Finset ℕ := {3,7,31,127,8191,131071,524287}

private def properFactor (k : ℕ) : ℕ :=
  if 2∣k then 3 else if 3∣k then 7 else if k=11 then 23 else if k=23 then 47
  else if k=25 then 31 else 233

private theorem finite_front : ∀k : Fin 31, 2^(k:ℕ)-1∈mersenneFront ∨
    2^(k:ℕ)-1<2 ∨ (2≤properFactor k ∧ properFactor k<2^(k:ℕ)-1 ∧ properFactor k∣2^(k:ℕ)-1) := by
  decide +kernel

private theorem front_table (k : Fin 31) (pp : (2^(k:ℕ)-1).Prime) : 2^(k:ℕ)-1∈mersenneFront := by
  rcases finite_front k with mem|tiny|⟨lo,hi,dv⟩
  · exact mem
  · exact (not_lt_of_ge pp.two_le tiny).elim
  · rcases (Nat.dvd_prime pp).mp dv with one|self <;> omega

theorem mersenne_front_or_large {q k : ℕ} (prime : q.Prime) (eq : q+1=2^k) :
    q∈mersenneFront ∨ 2^31-1≤q := by
  by_cases small : k<31
  · have e : q=2^k-1 := by omega
    exact Or.inl (e ▸ front_table ⟨k,small⟩ (e ▸ prime))
  · have ge : 2^31≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact Or.inr (by omega)

/-- All small Mersenne primes have their individual weights. From exponent 31
onwards the general path bound and the doubling tail cover all remaining roots. -/
theorem mersenne_front31 {P : Finset ℕ} {β : ℕ → ℚ} (pr : ∀q∈P,q.Prime)
    (bounds : ∀q∈P,0≤β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (ones : ∀q∈mersenneFront,1≤β q) :
    MersenneBound P β ((∏q∈mersenneFront, β q)*((2:ℚ)^31/(2^31-4))) := by
  intro L sub isM
  let T := L.filter fun q => q∉mersenneFront
  have mem (q : ℕ) (hq : q∈T) : q∈L ∧ 2^31-1≤q := by
    obtain ⟨hqL,off⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,e⟩ := isM q hqL
    exact ⟨hqL,(mersenne_front_or_large (pr q (sub hqL)) e).resolve_left off⟩
  have upper : ∏q∈T,β q ≤ ∏q∈T,(((q:ℚ)+1)/((q:ℚ)-1)) :=
    Finset.prod_le_prod (fun q hq => (bounds q (sub (mem q hq).1)).1)
      (fun q hq => (bounds q (sub (mem q hq).1)).2)
  have tail : ∏q∈T,β q ≤ (2:ℚ)^31/(2^31-4) := by
    have t := tail_bound T.card T (2^31-1) rfl (by decide) (fun q hq => (mem q hq).2)
      (fun q hq r hr lt => by
        obtain ⟨k,e⟩ := isM q (mem q hq).1
        obtain ⟨j,e'⟩ := isM r (mem r hr).1
        have kj : k<j := by
          by_contra! contra
          have := Nat.pow_le_pow_right (n:=2) (by decide) contra
          omega
        have le := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
        rw [pow_succ] at le
        omega)
    exact upper.trans (t.trans (by norm_num))
  have front : ∏q∈L.filter (fun q => q∈mersenneFront),β q ≤ ∏q∈mersenneFront,β q :=
    Finset.prod_le_prod_of_subset_of_one_le (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => (bounds q (sub (Finset.mem_filter.mp hq).1)).1) (fun q hq _ => ones q hq)
  rw [←Finset.prod_filter_mul_prod_filter_not L (fun q => q∈mersenneFront) β]
  exact mul_le_mul front tail (Finset.prod_nonneg fun q hq => (bounds q (sub (mem q hq).1)).1)
    (Finset.prod_nonneg fun q hq => (ones q hq).trans' zero_le_one)

/-- The explicit evaluation shortens numerical applications. -/
theorem mersenne_front_value (β : ℕ → ℚ) :
    (∏q∈mersenneFront, β q) = β 3*β 7*β 31*β 127*β 8191*β 131071*β 524287 := by
  rw [mersenneFront]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  ring

end OMA.WeightedLeaf128

/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

theorem product_simple_le_two {n : ℕ} (hn : IsUnitaryPerfect n) {X : Finset ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let W : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hW (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ W p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    apply (le_div_iff₀ (pow_pos hp0 _)).2
    simp
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have bal : ∏ p ∈ n.primeFactors, W p = 2 := by
    dsimp [W]
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ 2 (by exact_mod_cast hn0)
  have sub : X ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hx p hp).1, (hx p hp).2.1, hn0⟩
  calc
    ∏ p ∈ X, weight p = ∏ p ∈ X, W p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [W, weight, (hx p hp).2.2]
    _ ≤ ∏ p ∈ n.primeFactors, W p := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => le_trans zero_le_one (hW p (sub hp))) (fun p hp _ => hW p hp)
    _ = 2 := bal


end OMA.Large128.Mass

/- The small simple primes and the possible short parents on their paths. -/
namespace OMA.Large128.With16381
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381}
def heads : Finset ℕ := {223,607,3967,16381}
def spent : Finset ℕ := {3,5,7,19,31,8191}

structure Forest (N P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime ∧ p≠2
  nfloor : ∀c∈N,25000≤c
  haveFixed : fixed⊆P
  small : ∀p∈P,p<50000 → p∈fixed
  child : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P, c∣p+1 → c∈P
  unique : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P,∀s∈P,c∣p+1 → c∣s+1 → p=s
  square : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P, ¬c*c∣p+1

theorem of_balance {m K K' : ℕ} {N P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (floor : ∀c∈N,25000≤c)
    (inside : fixed⊆P) (small : ∀p∈P,p<50000 → p∈fixed)
    (factors : ∀c, c.Prime → c∣K → c∈N)
    (bal : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) : Forest N P := by
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts pr factors bal
  exact ⟨pr,floor,inside,small,child,unique,square⟩

def supplier (c : ℕ) := if c=3 then 5 else if c=5 then 19 else
  if c=7 then 223 else if c=19 then 607 else if c=31 then 3967 else 16381

theorem fixed_parent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈spent) (dv : c∣p+1) : p=supplier c := by
  obtain ⟨cp,c2,cl,sm,cs⟩ := (by
    intro q qm
    simp only [spent,Finset.mem_insert,Finset.mem_singleton] at qm
    rcases qm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [supplier,fixed]
    : ∀c∈spent,c.Prime ∧ c≠2 ∧ c<25000 ∧ supplier c∈fixed ∧ c∣supplier c+1) c cm
  exact F.unique c cp c2 (fun m => (Nat.not_le_of_lt cl) (F.nfloor _ m)) p pm (supplier c)
    (F.haveFixed sm) dv cs

theorem residue {N P : Finset ℕ} (F : Forest N P) {p : ℕ}
    (pm : p∈P) (lt : 50000≤p) : p%3=1 := by
  have spare : ¬3∣p+1 := fun d => by
    have e := fixed_parent F pm (by decide : 3∈spent) d
    change p=5 at e
    omega
  have no3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (F.prime p pm).1).mp d
    omega
  omega

private theorem high_parent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈P) (floor : 223≤c) (not8191 : c≠8191) (dv : c∣p+1) : 50000≤p := by
  by_contra! small
  have fixedp := F.small p pm small
  have cert : ∀x∈fixed, ∃k∈Finset.range 14, ∃v∈({1,3,5,7,19,31,8191}:Finset ℕ),
      x+1=2^k*v := by decide +kernel
  obtain ⟨k,_,v,m,eq⟩ := cert p fixedp
  rw [eq] at dv
  rcases (F.prime c cm).1.dvd_mul.mp dv with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 Nat.prime_two).mp
      ((F.prime c cm).1.dvd_of_dvd_pow h)
    omega
  · by_cases special : v=8191
    · exact not8191 ((Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 (by norm_num : Nat.Prime 8191)).mp (special ▸ h))
    have bounds := (by decide : ∀v∈({1,3,5,7,19,31,8191}:Finset ℕ),v≠8191 → 0<v ∧ v≤31) v m special
    have le := Nat.le_of_dvd bounds.1 h
    omega

/-- Under the cutoff every odd cofactor other than the selected child must be a
single, strictly larger fixed prime. -/
theorem parent_shape {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈P) (floor : 223≤c) (not8191 : c≠8191) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z)
    (bound : p+1 < 2*c*25000) :
    50000≤p ∧ p%3=1 ∧ ∃k : Fin 16, ∃t∈insert 1 heads,
      (t=1 ∨ c<t) ∧ p=2^k.val*c*t-1 := by
  have large := high_parent F pm cm floor not8191 dv
  refine ⟨large,residue F pm large,?_⟩
  obtain ⟨k,v,ov,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
  have c2 : ¬c∣2^k := fun d =>
    (F.prime c cm).2 ((Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 Nat.prime_two).mp
      ((F.prime c cm).1.dvd_of_dvd_pow d))
  have vc := (F.prime c cm).1.dvd_mul.mp (eq ▸ dv : c∣2^k*v)
  obtain ⟨t,et⟩ := vc.resolve_left c2
  have ot : Odd t := (Nat.odd_mul.mp (et ▸ ov : Odd (c*t))).2
  have tp : 0<t := by
    by_contra! zero
    have e : t=0 := by omega
    simp [e] at ot
  have eprod : 2^k*c*t=p+1 := by rw [eq,et]; ring
  have kop : 0<k := by
    by_contra! zero
    have e : k=0 := by omega
    rw [e,pow_zero,one_mul] at eq
    have even := Nat.odd_iff.mp ((F.prime p pm).1.odd_of_ne_two (F.prime p pm).2)
    have o := Nat.odd_iff.mp ov
    omega
  have two : (2:ℕ)≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) kop)
  have than : t<25000 := by
    have mult : 2*c*t≤p+1 := by
      rw [←eprod]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul_right c two)
    by_contra! bad
    have more := Nat.mul_le_mul_left (2*c) bad
    omega
  have kb : k<16 := by
    by_contra! high
    have powbound : (2:ℕ)^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) high
    have a := Nat.mul_le_mul_right c powbound
    have pos : 1≤t := tp
    have b : 2^k*c ≤ 2^k*c*t := by simpa only [mul_one] using Nat.mul_le_mul_left (2^k*c) pos
    norm_num at a
    omega
  have hd (z : ℕ) (zp : z.Prime) (zt : z∣t) : z∈heads ∧ c<z := by
    have z2 : z≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ot) (even_iff_two_dvd.mpr zt)
    have zl := Nat.le_of_dvd tp zt
    have off : z∉N := fun m => by have h := F.nfloor _ m; omega
    have zd : z∣p+1 := by rw [←eprod]; exact zt.mul_left (2^k*c)
    have zP := F.child z zp z2 off p pm zd
    have zm := F.small z zP (by omega)
    have le := minimal z zp z2 off zd
    have nh : z≠c := by
      rintro rfl
      have ds : z*z∣p+1 := by
        obtain ⟨j,jt⟩ := zt
        refine ⟨2^k*j,?_⟩
        rw [←eprod,jt]; ring
      exact F.square z zp z2 off p pm ds
    have other : z≠8191 := by
      rintro rfl
      have e := fixed_parent F pm (by decide : 8191∈spent) zd
      change p=16381 at e
      omega
    have head : z∈heads := (by decide : ∀z∈fixed,223≤z → z≠8191 → z∈heads) z zm (by omega) other
    exact ⟨head,by omega⟩
  have repr : p=2^k*c*t-1 := by omega
  by_cases one : t=1
  · exact ⟨⟨k,kb⟩,t,by simp [one],Or.inl one,repr⟩
  obtain ⟨z,zp,zt⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨zm,zl⟩ := hd z zp zt
  obtain ⟨s,ts⟩ := zt
  have so : s=1 := by
    by_contra notone
    obtain ⟨y,yp,ys⟩ := Nat.exists_prime_and_dvd notone
    have sd : s∣t := ⟨z,ts.trans (mul_comm _ _)⟩
    have yl := (hd y yp (ys.trans sd)).2
    have sp : 0<s := by
      by_contra! bot
      have zz : s=0 := by omega
      simp [zz] at ts
      omega
    have ysle := Nat.le_of_dvd sp ys
    have zbig : 223≤z := by omega
    have sbig : 223 ≤ s := by omega
    have mult := Nat.mul_le_mul zbig sbig
    omega
  have same : t=z := by simpa [so] using ts
  exact ⟨⟨k,kb⟩,t,Finset.mem_insert_of_mem (same ▸ zm),Or.inr (same ▸ zl),repr⟩

end OMA.Large128.With16381

/- Rational weights on the fixed chains and the first Mersenne prime roots. -/
namespace OMA.Large128.With16381.Without126943
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

abbrev w (q : ℕ) : ℚ := 1+1/(q:ℚ)
abbrev B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

structure Profile where
  child : ℕ
  num : ℕ
  den : ℕ
  barrier : ℕ
  next : ℕ
deriving DecidableEq

def profiles : Finset Profile := [
  ⟨223,707712800000,707712324999,2979837,1769281⟩,
  ⟨607,15175000,15174999,30349999,19886533⟩,
  ⟨3967,406220800000,406220574999,3610835,2031103⟩,
  ⟨16381,838707200000,838707174999,67093892,33548287⟩,
  ⟨131071,16777088,16777083,6710835,4194271⟩,
  ⟨524287,1073739776,1073738751,2095102,1048573⟩,
  ⟨1048573,1073738752,1073738751,2147477503,0⟩,
  ⟨1769281,707712400000,707712324999,18872079,14154247⟩,
  ⟨2031103,406220600000,406220574999,32496348,16248823⟩,
  ⟨4194271,16777084,16777083,33554167,0⟩,
  ⟨14154247,707712350000,707712324999,56614723,28308493⟩,
  ⟨16248823,406220575000,406220574999,812441149999,0⟩,
  ⟨19886533,1272738112,1272738111,2545476223,0⟩,
  ⟨28308493,707712325000,707712324999,1415424649999,0⟩,
  ⟨33548287,838707175000,838707174999,1677414349999,0⟩].toFinset

def baseWeight : ℕ → ℚ
  | 223 => w 223 * (707712800000/707712324999)
  | 607 => w 607 * (15175000/15174999)
  | 3967 => w 3967 * (406220800000/406220574999)
  | 16381 => w 16381 * (838707200000/838707174999)
  | 131071 => w 131071 * (16777088/16777083)
  | 524287 => w 524287 * (1073739776/1073738751)
  | 1048573 => w 1048573 * (1073738752/1073738751)
  | 1769281 => w 1769281 * (707712400000/707712324999)
  | 2031103 => w 2031103 * (406220600000/406220574999)
  | 4194271 => w 4194271 * (16777084/16777083)
  | 14154247 => w 14154247 * (707712350000/707712324999)
  | 16248823 => w 16248823 * (406220575000/406220574999)
  | 19886533 => w 19886533 * (1272738112/1272738111)
  | 28308493 => w 28308493 * (707712325000/707712324999)
  | 33548287 => w 33548287 * (838707175000/838707174999)
  | p => B p

def altered : Finset ℕ := insert 126943 (insert 127 (spent ∪ profiles.image Profile.child))

private def specialWeight : ℕ → ℚ
  | 3 => w 3*w 5*w 19*baseWeight 607
  | 5 => w 5*w 19*baseWeight 607
  | 19 => w 19*baseWeight 607
  | 7 => w 7*baseWeight 223
  | 31 => w 31*baseWeight 3967
  | 8191 => w 8191*baseWeight 16381
  | 126943 => 1
  | 127 => 1
  | c => baseWeight c

def beta (c : ℕ) : ℚ := if c∈altered then specialWeight c else B c

private abbrev E (r : Profile) : ℚ := (r.num:ℚ)/r.den

private theorem weights : ∀c∈altered, c≠127 → c≠126943 → w c≤beta c ∧ beta c≤B c := by decide +kernel

private theorem numeric : ∀r∈profiles, 223≤r.child ∧ r.child≠8191 ∧ 2≤r.barrier ∧
    r.barrier<2*r.child*25000 ∧ B r.barrier≤E r ∧
    beta r.child=w r.child*E r ∧ (r.next≠0 → beta r.next≤E r) := by decide +kernel

private def divisors : Finset ℕ := {5,7,11,13,17,19,23,29,37,233,397,677,1483,11083,68699}

/-- For each short candidate outside the exceptional edge, one small factor
disproves primality. All arithmetic is bounded by sixteen dyadic exponents. -/
private theorem certificate : ∀r∈profiles, ∀k : Fin 16, ∀t∈insert 1 heads,
    let p := 2^k.val*r.child*t-1
    (t=1 ∨ r.child<t) → 50000≤p → p%3=1 → p<r.barrier → p≠126943 → p≠r.next →
      ∃s∈divisors, 1 < s ∧ s<p ∧ s∣p := by decide +kernel

theorem bounds {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P) :
    w p≤beta p ∧ beta p≤B p := by
  by_cases m : p∈altered
  · apply weights p m
    · rintro rfl
      exact (by decide : 127∉fixed) (F.small 127 pm (by decide))
    · rintro rfl
      exact miss pm
  · rw [beta,if_neg m]
    exact ⟨one_add_le_B (F.prime p pm).1.two_le,le_rfl⟩

theorem edge {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) (changed : beta c ≠ B c) :
    w c*beta p≤beta c := by
  have m : c∈altered := by
    by_contra bad
    exact changed (by simp [beta,bad])
  rcases Finset.mem_insert.mp m with eq|m
  · exact (miss (eq ▸ cm)).elim
  rcases Finset.mem_insert.mp m with eq|m
  · subst c
    exact ((by decide : 127∉fixed) (F.small _ cm (by decide))).elim
  rcases Finset.mem_union.mp m with small|row
  · have eq := fixed_parent F pm small dv
    rw [eq]
    exact (by decide +kernel : ∀c∈spent,w c*beta (supplier c)≤beta c) c small
  obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp row
  obtain ⟨floor,other,bar,lim,ratio,weight,follow⟩ := numeric r rm
  rw [weight]
  apply mul_le_mul_of_nonneg_left _ (show 0≤w r.child by positivity)
  by_cases large : r.barrier≤p
  · exact (bounds F miss p pm).2.trans ((B_anti bar large).trans ratio)
  · have small : p+1<2*r.child*25000 := by omega
    obtain ⟨hi,res,k,t,tm,ord,repr⟩ := parent_shape F pm cm floor other dv minimal small
    have ep : p=r.next := by
      by_contra off
      have factors := certificate r rm k t tm
      change (t=1 ∨ r.child<t) → 50000≤2^k.val*r.child*t-1 →
        (2^k.val*r.child*t-1)%3=1 → 2^k.val*r.child*t-1<r.barrier →
        2^k.val*r.child*t-1≠126943 → 2^k.val*r.child*t-1≠r.next →
          ∃s∈divisors, 1 < s ∧ s<2^k.val*r.child*t-1 ∧ s∣2^k.val*r.child*t-1 at factors
      rw [←repr] at factors
      obtain ⟨s,_,one,sm,div⟩ := factors ord hi res (by omega) (fun e => miss (e ▸ pm)) off
      rcases (Nat.dvd_prime (F.prime p pm).1).mp div with eq|eq <;> omega
    have nonzero : r.next≠0 := by omega
    rw [ep]
    exact follow nonzero

def front : Finset ℕ := {3,7,31,127,8191,131071,524287}

theorem front_one : ∀ p∈front, 1≤beta p := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step two_mul_le)
def combined (q : ℕ) : ℚ := if q<50000 then beta q else min (beta q) (Mod35.beta q)

theorem combined_le_fixed (q : ℕ) : combined q≤beta q := by
  unfold combined
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem combined_le_mod {q : ℕ} (hi : 50000≤q) : combined q≤Mod35.beta q := by
  simp only [combined,if_neg (Nat.not_lt_of_ge hi),min_le_right]

theorem combined_bounds {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (q : ℕ) (qm : q∈P) :
    w q≤combined q ∧ combined q≤B q := by
  have pair := bounds F miss q qm
  refine ⟨?_,(combined_le_fixed q).trans pair.2⟩
  unfold combined
  split
  · exact pair.1
  · exact le_min pair.1 (Mod35.bounds (F.prime q qm).1.two_le).1

theorem combined_edge {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) :
    w c*combined p≤combined c := by
  have wc : 0≤w c := by positivity
  have pmul := two_mul_le (F.prime c cm).1 (F.prime c cm).2 (F.prime p pm).1 (F.prime p pm).2 dv
  have fixed : w c*combined p≤beta c := by
    by_cases defaultWeight : beta c=B c
    · rw [defaultWeight]
      exact (mul_le_mul_of_nonneg_left (combined_bounds F miss p pm).2 wc).trans
        (B_step (F.prime c cm).1.two_le pmul)
    · exact (mul_le_mul_of_nonneg_left (combined_le_fixed p) wc).trans (edge F miss p pm c cm dv minimal defaultWeight)
  by_cases small : c<50000
  · simpa only [combined,if_pos small] using fixed
  · have ch : 50000≤c := by omega
    have ph : 50000≤p := by omega
    have no7 : ¬7∣p+1 := fun d => by
      have e := fixed_parent F pm (by decide : 7∈spent) d
      change p=223 at e
      omega
    have step := Mod35.step (F.prime c cm).1 (F.prime p pm).1 (by omega) (by omega)
      (residue F cm ch) (residue F pm ph) dv no7
    rw [show combined c=min (beta c) (Mod35.beta c) from if_neg small]
    exact le_min fixed ((mul_le_mul_of_nonneg_left (combined_le_mod ph) wc).trans step)

theorem combined_front_one : ∀q∈front,1≤combined q := by decide +kernel

theorem numerical_contradiction :
    (1+1/(2:ℚ)^128)*(1+1/625000000)*
      (((∏p∈front,combined p)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2 := by
  decide +kernel

end OMA.Large128.With16381.Without126943

/- Rational weights on the fixed chains and the first Mersenne prime roots. -/
namespace OMA.Large128.With16381.Without131071
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

abbrev w (q : ℕ) : ℚ := 1+1/(q:ℚ)
abbrev B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

structure Profile where
  child : ℕ
  num : ℕ
  den : ℕ
  barrier : ℕ
  next : ℕ
deriving DecidableEq

def profiles : Finset Profile := [
  ⟨223,7077128,7077123,2830851,1769281⟩,
  ⟨607,9943267,9943266,19886533,0⟩,
  ⟨3967,8124416,8124351,249982,126943⟩,
  ⟨16381,16774144,16774143,33548287,0⟩,
  ⟨126943,8124352,8124351,16248703,0⟩,
  ⟨524287,1073739776,1073738751,2095102,1048573⟩,
  ⟨1048573,1073738752,1073738751,2147477503,0⟩,
  ⟨1769281,7077124,7077123,14154247,0⟩].toFinset

def baseWeight : ℕ → ℚ
  | 223 => w 223 * (7077128/7077123)
  | 607 => w 607 * (9943267/9943266)
  | 3967 => w 3967 * (8124416/8124351)
  | 16381 => w 16381 * (16774144/16774143)
  | 126943 => w 126943 * (8124352/8124351)
  | 524287 => w 524287 * (1073739776/1073738751)
  | 1048573 => w 1048573 * (1073738752/1073738751)
  | 1769281 => w 1769281 * (7077124/7077123)
  | p => B p

def altered : Finset ℕ := insert 131071 (insert 127 (spent ∪ profiles.image Profile.child))

private def specialWeight : ℕ → ℚ
  | 3 => w 3*w 5*w 19*baseWeight 607
  | 5 => w 5*w 19*baseWeight 607
  | 19 => w 19*baseWeight 607
  | 7 => w 7*baseWeight 223
  | 31 => w 31*baseWeight 3967
  | 8191 => w 8191*baseWeight 16381
  | 131071 => 1
  | 127 => 1
  | c => baseWeight c

def beta (c : ℕ) : ℚ := if c∈altered then specialWeight c else B c

private abbrev E (r : Profile) : ℚ := (r.num:ℚ)/r.den

private theorem weights : ∀c∈altered, c≠127 → c≠131071 → w c≤beta c ∧ beta c≤B c := by decide +kernel

private theorem numeric : ∀r∈profiles, 223≤r.child ∧ r.child≠8191 ∧ 2≤r.barrier ∧
    r.barrier<2*r.child*25000 ∧ B r.barrier≤E r ∧
    beta r.child=w r.child*E r ∧ (r.next≠0 → beta r.next≤E r) := by decide +kernel

private def divisors : Finset ℕ := {5,7,11,13,19,29,211,233}

/-- For each short candidate outside the exceptional edge, one small factor
disproves primality. All arithmetic is bounded by sixteen dyadic exponents. -/
private theorem certificate : ∀r∈profiles, ∀k : Fin 16, ∀t∈insert 1 heads,
    let p := 2^k.val*r.child*t-1
    (t=1 ∨ r.child<t) → 50000≤p → p%3=1 → p<r.barrier → p≠131071 → p≠r.next →
      ∃s∈divisors, 1 < s ∧ s<p ∧ s∣p := by decide +kernel

theorem bounds {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P) :
    w p≤beta p ∧ beta p≤B p := by
  by_cases m : p∈altered
  · apply weights p m
    · rintro rfl
      exact (by decide : 127∉fixed) (F.small 127 pm (by decide))
    · rintro rfl
      exact miss pm
  · rw [beta,if_neg m]
    exact ⟨one_add_le_B (F.prime p pm).1.two_le,le_rfl⟩

theorem edge {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) (changed : beta c ≠ B c) :
    w c*beta p≤beta c := by
  have m : c∈altered := by
    by_contra bad
    exact changed (by simp [beta,bad])
  rcases Finset.mem_insert.mp m with eq|m
  · exact (miss (eq ▸ cm)).elim
  rcases Finset.mem_insert.mp m with eq|m
  · subst c
    exact ((by decide : 127∉fixed) (F.small _ cm (by decide))).elim
  rcases Finset.mem_union.mp m with small|row
  · have eq := fixed_parent F pm small dv
    rw [eq]
    exact (by decide +kernel : ∀c∈spent,w c*beta (supplier c)≤beta c) c small
  obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp row
  obtain ⟨floor,other,bar,lim,ratio,weight,follow⟩ := numeric r rm
  rw [weight]
  apply mul_le_mul_of_nonneg_left _ (show 0≤w r.child by positivity)
  by_cases large : r.barrier≤p
  · exact (bounds F miss p pm).2.trans ((B_anti bar large).trans ratio)
  · have small : p+1<2*r.child*25000 := by omega
    obtain ⟨hi,res,k,t,tm,ord,repr⟩ := parent_shape F pm cm floor other dv minimal small
    have ep : p=r.next := by
      by_contra off
      have factors := certificate r rm k t tm
      change (t=1 ∨ r.child<t) → 50000≤2^k.val*r.child*t-1 →
        (2^k.val*r.child*t-1)%3=1 → 2^k.val*r.child*t-1<r.barrier →
        2^k.val*r.child*t-1≠131071 → 2^k.val*r.child*t-1≠r.next →
          ∃s∈divisors, 1 < s ∧ s<2^k.val*r.child*t-1 ∧ s∣2^k.val*r.child*t-1 at factors
      rw [←repr] at factors
      obtain ⟨s,_,one,sm,div⟩ := factors ord hi res (by omega) (fun e => miss (e ▸ pm)) off
      rcases (Nat.dvd_prime (F.prime p pm).1).mp div with eq|eq <;> omega
    have nonzero : r.next≠0 := by omega
    rw [ep]
    exact follow nonzero

def front : Finset ℕ := {3,7,31,127,8191,131071,524287}

theorem front_one : ∀ p∈front, 1≤beta p := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step two_mul_le)
def combined (q : ℕ) : ℚ := if q<50000 then beta q else min (beta q) (Mod35.beta q)

theorem combined_le_fixed (q : ℕ) : combined q≤beta q := by
  unfold combined
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem combined_le_mod {q : ℕ} (hi : 50000≤q) : combined q≤Mod35.beta q := by
  simp only [combined,if_neg (Nat.not_lt_of_ge hi),min_le_right]

theorem combined_bounds {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (q : ℕ) (qm : q∈P) :
    w q≤combined q ∧ combined q≤B q := by
  have pair := bounds F miss q qm
  refine ⟨?_,(combined_le_fixed q).trans pair.2⟩
  unfold combined
  split
  · exact pair.1
  · exact le_min pair.1 (Mod35.bounds (F.prime q qm).1.two_le).1

theorem combined_edge {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) :
    w c*combined p≤combined c := by
  have wc : 0≤w c := by positivity
  have pmul := two_mul_le (F.prime c cm).1 (F.prime c cm).2 (F.prime p pm).1 (F.prime p pm).2 dv
  have fixed : w c*combined p≤beta c := by
    by_cases defaultWeight : beta c=B c
    · rw [defaultWeight]
      exact (mul_le_mul_of_nonneg_left (combined_bounds F miss p pm).2 wc).trans
        (B_step (F.prime c cm).1.two_le pmul)
    · exact (mul_le_mul_of_nonneg_left (combined_le_fixed p) wc).trans (edge F miss p pm c cm dv minimal defaultWeight)
  by_cases small : c<50000
  · simpa only [combined,if_pos small] using fixed
  · have ch : 50000≤c := by omega
    have ph : 50000≤p := by omega
    have no7 : ¬7∣p+1 := fun d => by
      have e := fixed_parent F pm (by decide : 7∈spent) d
      change p=223 at e
      omega
    have step := Mod35.step (F.prime c cm).1 (F.prime p pm).1 (by omega) (by omega)
      (residue F cm ch) (residue F pm ph) dv no7
    rw [show combined c=min (beta c) (Mod35.beta c) from if_neg small]
    exact le_min fixed ((mul_le_mul_of_nonneg_left (combined_le_mod ph) wc).trans step)

theorem combined_front_one : ∀q∈front,1≤combined q := by decide +kernel

theorem numerical_contradiction :
    (1+1/(2:ℚ)^128)*(1+1/625000000)*
      (((∏p∈front,combined p)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2 := by
  decide +kernel

end OMA.Large128.With16381.Without131071

/- Smooth reciprocal mass with the smaller admissible product in the 16381 branch. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem smooth_ten {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/100000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 100001 / 100000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_ten {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/500000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/100000)) :=
      mul_le_mul_of_nonneg_left (smooth_ten hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/500000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_ten {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/500000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/500000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_ten hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)



end OMA.Large128.With16381

/- Admissibility converts the thin-product lower bound into a quantitative kernel witness. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem kernel_witness {N : Finset ℕ} (gap : ∀z∈N,N.card+3≤z)
    (admissible : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (mass : (100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ))) :
    N.card≤950 ∧ ∃z∈N,z<480000000 := by
  let g := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))-1
  have identity : ∀z∈N, g z=((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    have nonzero : (z:ℚ)-2-(N.card:ℚ)≠0 := by linarith
    dsimp [g]
    field_simp
    ring
  have nn : ∀z∈N,0≤g z := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    rw [identity z hz]
    exact div_nonneg (by positivity) (by linarith)
  have card : N.card≤950 := by
    by_contra! many
    have big : (951:ℚ)≤N.card := by exact_mod_cast many
    have cmp : ∏z∈N,(1+5/(z:ℚ)) ≤ ∏z∈N,(1+(5/954)*g z) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z hz
      have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
      rw [identity z hz]
      have fac : 1≤(5/954:ℚ)*((N.card:ℚ)+3)/5 := by linarith
      have den : 0<(z:ℚ)-2-(N.card:ℚ) := by linarith
      have z0 : 0<(z:ℚ) := by linarith
      have lo : 5/(z:ℚ) ≤ 5/((z:ℚ)-2-(N.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) den (by linarith)
      have prod := mul_le_mul_of_nonneg_right fac (div_nonneg (by norm_num : (0:ℚ)≤5) den.le)
      rw [one_mul] at prod
      calc 1+5/(z:ℚ) ≤ 1+(5/954)*((N.card:ℚ)+3)/5*(5/((z:ℚ)-2-(N.card:ℚ))) := by linarith
           _ = 1+5/954*(((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ))) := by ring
    have limit := cmp.trans (prod_one_add_mul_le N g (5/954) (by norm_num) (by norm_num) nn)
    have raw : ∏z∈N,(1+g z) = ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
      Finset.prod_congr rfl fun z _ => by dsimp [g]; ring
    rw [raw] at limit
    linarith
  refine ⟨card,?_⟩
  by_contra! high
  have sum : ∑z∈N,5/(z:ℚ) ≤ 950*(5/480000000) := by
    calc ∑z∈N,5/(z:ℚ) ≤ ∑_z∈N,(5/480000000 : ℚ) := by
           apply Finset.sum_le_sum
           intro z hz
           exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast high z hz)
         _ = (N.card:ℚ)*(5/480000000) := by simp
         _ ≤ 950*(5/480000000) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
  have up := product_from_sum N (fun z => 5/(z:ℚ)) (fun _ _ => by positivity) (by norm_num) sum
  exact (not_lt_of_ge (up.trans (by norm_num))) mass

end OMA.Large128.With16381

/- A new repeated prime in the branch with 16381. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem thin_contradiction {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : (K':ℚ)/K ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (thin : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000)
    (β : ℕ → ℚ) (bounds : ∀q∈P,1+1/(q:ℚ)≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (edge : EdgeBound N P β) (compare : ∀q∈P,50000≤q → β q≤Mod35.beta q)
    (ones : ∀q∈mersenneFront,1≤β q)
    (cap : (1+1/(2:ℚ)^128)*(1+1/625000000)*
        (((∏q∈mersenneFront,β q)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2) :
    False := by
  have pos : ∀p∈P, 0≤β p := fun p hp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds p hp).1
  have fib : FiberBound N P β (fun u => (251/200)/((u:ℚ)-1)) := by
    apply fiber_table F.nfloor (fun p hp => (F.prime p hp).1) pos compare
    intro u hu u5 u7 A pts
    simpa only [div_div] using Mod35.fiber hu u5 u7 A pts
  have leaves := nleaf_ten (fun z hz => ⟨(hN z hz).1,F.nfloor z hz⟩) thin pos
    (by norm_num : (0:ℚ)≤251/200) (by norm_num) fib
  have mers := mersenne_front31 (fun p hp => (F.prime p hp).1)
    (fun p hp => ⟨pos p hp,(bounds p hp).2⟩) ones
  have rat := ratio.trans (ratio_25000 (Z:=N) Finset.Subset.rfl F.nfloor (thin.trans (by norm_num)))
  exact (not_lt_of_ge (masterU F.prime hN hK E bounds edge leaves mers hm rat)) cap

theorem mass_gt_ten {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : (K':ℚ)/K ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (split : 126943∉P ∨ 131071∉P) : (100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ)) := by
  by_contra! thin
  rcases split with miss|miss
  · exact thin_contradiction F hN hK ratio E hm thin Without126943.combined
      (Without126943.combined_bounds F miss)
      (fun p hp c hc d mn _ => Without126943.combined_edge F miss p hp c hc d mn)
      (fun _ _ hi => Without126943.combined_le_mod hi) Without126943.combined_front_one
      Without126943.numerical_contradiction
  · exact thin_contradiction F hN hK ratio E hm thin Without131071.combined
      (Without131071.combined_bounds F miss)
      (fun p hp c hc d mn _ => Without131071.combined_edge F miss p hp c hc d mn)
      (fun _ _ hi => Without131071.combined_le_mod hi) Without131071.combined_front_one
      Without131071.numerical_contradiction

private theorem simple_exponent {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pr : q.Prime) (odd : q≠2) (qn : q∣n) (simple : q∉S) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' qn
  by_contra bad
  exact simple ((hS q).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

/-- The two simple factors cannot both fit the ordinary product once 16381 is present. -/
theorem not_both {n : ℕ} {N P : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (mem : ∀q : ℕ,q∈P ↔ q.Prime ∧ q≠2 ∧ q∣n ∧ q∉N) (base : fixed⊆P) :
    126943∉P ∨ 131071∉P := by
  by_contra! both
  have sub : insert 126943 (insert 131071 fixed)⊆P :=
    Finset.insert_subset both.1 (Finset.insert_subset both.2 base)
  have max := Mass.product_simple_le_two (X:=insert 126943 (insert 131071 fixed)) h (fun p hp => by
    obtain ⟨pp,p2,pn,out⟩ := (mem p).mp (sub hp)
    exact ⟨pp,pn,simple_exponent h hS pp p2 pn out⟩)
  exact (by decide +kernel : ¬(∏q∈insert 126943 (insert 131071 fixed),Mass.weight q)≤2) max

/-- The actual hypotheses for the 16381 alternative imply a repeated prime
between 25000 and 480 million, distinct from both known factors of the seventh Fermat number. -/
theorem actual {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈N,25000≤z ∧ N.card+3≤z) (fd : ∀p∈Mass.fixed,p∣n)
    (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈insert 16381 Mass.fixed) (d16381 : 16381∣n) :
    ((100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ))) ∧ N.card≤950 ∧
      ∃z∈N,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z<480000000 := by
  have hm : 128≤padicValNat 2 n := by omega
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,pr,hK,_,ratio,E,mem⟩ := setup7 h hS two
  have eq : fixed=insert 16381 Mass.fixed := by decide +kernel
  have cert : ∀p∈fixed,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inside : fixed⊆P := by
    intro p hp
    obtain ⟨pp,p2,cut⟩ := cert p hp
    rw [eq] at hp
    have pn : p∣n := (Finset.mem_insert.mp hp).elim (fun v => v ▸ d16381) (fd p)
    exact (mem p).mpr ⟨pp,p2,pn,fun ins => (not_le_of_gt cut) (size p ins).1⟩
  have low : ∀p∈P,p<50000 → p∈fixed := by
    intro p hp cut
    obtain ⟨pp,p2,pn,notN⟩ := (mem p).mp hp
    exact eq ▸ localPrimes p pp p2 pn (simple_exponent h hS pp p2 pn notN) cut
  have F := of_balance pr (fun z hz => (size z hz).1) inside low hK E
  have lb := mass_gt_ten F (fun z hz => ⟨((hS z).mp hz).1,le_trans (by decide) (size z hz).1,
    (size z hz).2⟩) hK ratio E hm (not_both h hS mem inside)
  obtain ⟨card,z,hz,hi⟩ := kernel_witness (fun p hp => (size p hp).2) adm lb
  exact ⟨lb,card,z,hz,((hS z).mp hz).1,((hS z).mp hz).2.2,(size z hz).1,hi⟩

end OMA.Large128.With16381

/- The literal H3 antecedent of the registered split forces a small repeated prime. -/
namespace OMA.Large128.With16381

theorem h3_witness : ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 16381 F) → 16381∣n → ¬19423∣n →
    ((100001:ℚ)/100000 < ∏z∈S,(1+5/(z:ℚ))) ∧ S.card≤950 ∧
      ∃z∈S,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z<480000000 := by
  intro n S
  dsimp only
  intro h hs size fd phase adm _ _ _ _ _ _ _ _ _ _ _ _ small hit _
  exact actual h hs size fd phase adm small hit

end OMA.Large128.With16381

end

section

namespace OMA.Large128Pow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.Large128Pow

namespace OMA.Large128Lucas
open OMA.Large128Pow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.Large128Lucas



namespace OMA.Large128Certs

open OMA.Large128Lucas

theorem c2 : Nat.Prime 2 := by norm_num

theorem c3 : Nat.Prime 3 := by norm_num

theorem c5 : Nat.Prime 5 := by norm_num

theorem c7 : Nat.Prime 7 := by norm_num

theorem c11 : Nat.Prime 11 := by norm_num

theorem c13 : Nat.Prime 13 := by norm_num

theorem c17 : Nat.Prime 17 := by norm_num

theorem c31 : Nat.Prime 31 := by norm_num

theorem c37 : Nat.Prime 37 := by norm_num

theorem c47 : Nat.Prime 47 := by norm_num

theorem c59 : Nat.Prime 59 := by norm_num

theorem c139 : Nat.Prime 139 := by norm_num

theorem c167 : Nat.Prime 167 := by norm_num

theorem c283 : Nat.Prime 283 := by norm_num

theorem c389 : Nat.Prime 389 := by norm_num

theorem c1783 : Nat.Prime 1783 := by norm_num

theorem c2203 : Nat.Prime 2203 := by norm_num

theorem c2711 : Nat.Prime 2711 := by norm_num

theorem c12497 : Nat.Prime 12497 := by norm_num

theorem c92849 : Nat.Prime 92849 := by norm_num

theorem c225601 : Nat.Prime 225601 := by norm_num

theorem c994501 : Nat.Prime 994501 := by norm_num

theorem c2429057 : Nat.Prime 2429057 := by norm_num

theorem c6939437 : Nat.Prime 6939437 := by norm_num

set_option maxRecDepth 32768 in
theorem c31382963 : Nat.Prime 31382963 := by
  apply certify 31382963 2 25 [2,13,13,92849] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,13,13,92849]:List ℕ), q=2 ∨ q=13 ∨ q=92849 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c92849
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c55515497 : Nat.Prime 55515497 := by
  apply certify 55515497 3 26 [2,2,2,6939437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,6939437]:List ℕ), q=2 ∨ q=6939437 := by decide +kernel
    rcases h q hq with rfl|rfl
    · exact c2
    · exact c6939437
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c59932673 : Nat.Prime 59932673 := by
  apply certify 59932673 3 26 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59]:List ℕ), q=2 ∨ q=31 ∨ q=59 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c31
    · exact c59
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c84546817 : Nat.Prime 84546817 := by
  apply certify 84546817 7 27 [2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c169093633 : Nat.Prime 169093633 := by
  apply certify 169093633 5 28 [2,2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c902404001 : Nat.Prime 902404001 := by
  apply certify 902404001 3 30 [2,2,2,2,2,5,5,5,225601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,5,5,5,225601]:List ℕ), q=2 ∨ q=5 ∨ q=225601 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c225601
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c1471861481 : Nat.Prime 1471861481 := by
  apply certify 1471861481 3 31 [2,2,2,5,37,994501] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,5,37,994501]:List ℕ), q=2 ∨ q=5 ∨ q=37 ∨ q=994501 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c37
    · exact c994501
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c733803839347 : Nat.Prime 733803839347 := by
  apply certify 733803839347 2 40 [2,3,2203,55515497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,3,2203,55515497]:List ℕ), q=2 ∨ q=3 ∨ q=2203 ∨ q=55515497 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2203
    · exact c55515497
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c4072970629036927147729 : Nat.Prime 4072970629036927147729 := by
  apply certify 4072970629036927147729 7 72 [2,2,2,2,3,11,167,31382963,1471861481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,3,11,167,31382963,1471861481]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=167 ∨ q=31382963 ∨ q=1471861481 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c167
    · exact c31382963
    · exact c1471861481
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply certify 5704689200685129054721 21 73 [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=12497 ∨ q=733803839347 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c12497
    · exact c733803839347
  · decide +kernel

end OMA.Large128Certs

/- Consequences of the actual unitary divisor product in the 128 modulo 256 branch. -/
namespace OMA.Large128
open Finset OMA.Large128Certs

abbrev Q : ℕ := 5704689200685129054721
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀ p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
abbrev Floor (S : Finset ℕ) := ∀ p∈S, 25000≤p
abbrev Listed (p : ℕ) := p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967
abbrev Small (n : ℕ) := ∀p:ℕ, p.Prime → p∣n → p<5057 → Listed p
abbrev valuation (n p : ℕ) := padicValNat 2 (n.factorization p)

theorem divides_component {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (cd : c∣b^n.factorization b+1) : c∣n := by
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have dv : c∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^n.factorization p) bm)
    simpa only [Nat.add_comm] using cd
  exact (cp.dvd_mul.mp dv).resolve_left fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)

private theorem nonsquare {n p : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (pp : p.Prime) (p2 : p≠2) (low : p<25000) : ¬p^2∣n :=
  fun d => (not_le_of_gt low) (floor p ((hs p).mpr ⟨pp,p2,d⟩))

theorem small_exponent {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (low : p<25000) :
    n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  have ns := nonsquare hs floor pp p2 low
  have nb : ¬2≤n.factorization p := fun e => ns ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  omega

theorem even_member {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (ev : Even (n.factorization p)) : p∈S := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  obtain ⟨k,hk⟩ := ev
  exact (hs p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

private theorem dyadic_index {e : ℕ} (ep : 0<e) :
    ∃u : ℕ, Odd u ∧ e=2^(padicValNat 2 e)*u := by
  let u := e/2^(e.factorization 2)
  have nu : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have eq : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  exact ⟨u,Nat.odd_iff.mpr (by omega),by simpa only [Nat.factorization_def _ Nat.prime_two] using eq.symm⟩

theorem dyadic_divisor {b e : ℕ} (ep : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  obtain ⟨u,odd,eq⟩ := dyadic_index ep
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,←eq] at d

theorem phase_divisor {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (phase : valuation n b=s)
    (fd : c∣b^(2^s)+1) : c∣n := by
  have d := dyadic_divisor (b:=b) (bp.factorization_pos_of_dvd h.2.ne' bn)
  change b^(2^(valuation n b))+1∣b^(n.factorization b)+1 at d
  rw [phase] at d
  exact divides_component h bp bn cp c2 (fd.trans d)

theorem low_obstruction {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (fd : c∣b^(2^s)+1) : valuation n b≠s :=
  fun phase => off (small c cp (phase_divisor h bp bn cp c2 phase fd) low)

theorem shifted_simple_impossible {n b c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (bp : b.Prime) (b2 : b≠2)
    (below : b<25000) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (step : c∣b+1) : ¬b∣n := by
  intro bn
  have e := small_exponent h hs floor bp b2 bn below
  exact off (small c cp (divides_component h bp bn cp c2 (by simpa only [e,pow_one] using step)) low)

private theorem odd_shift {b e c : ℕ} (odd : Odd e) (d : c∣b+1) : c∣b^e+1 :=
  d.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow b 1)

theorem even_forbidden {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (off : ¬c∣n) (step : c∣b+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  · exact (off (divides_component h bp bn cp c2 (odd_shift odd step))).elim

theorem even_paid {n b f c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (bp : b.Prime) (bn : b∣n)
    (fp : f.Prime) (f2 : f≠2) (fn' : f∣n) (flow : f<25000) (bf : b≠f)
    (cp : c.Prime) (c2 : c≠2) (clow : c<25000) (cb : c∣b+1) (cf : c∣f+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  exfalso
  have one := small_exponent h hs floor fp f2 fn' flow
  have left : c∣1+b^n.factorization b := by simpa only [Nat.add_comm] using odd_shift odd cb
  have right : c∣1+f^n.factorization f := by simpa only [one,pow_one,Nat.add_comm] using cf
  have sub : ({b,f}:Finset ℕ)⊆n.primeFactors := by
    intro p mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
    · have e := Finset.mem_singleton.mp mem
      exact e ▸ Nat.mem_primeFactors.mpr ⟨fp,fn',h.2.ne'⟩
  have dv : (∏p∈({b,f}:Finset ℕ), (1+p^n.factorization p))∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_pair bf] at dv
  have twice : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul left right).trans dv
  have cop : (c^2).Coprime 2 := (Nat.coprime_pow_left_iff (by decide : 0<2) c 2).mpr
    (cp.coprime_iff_not_dvd.mpr fun dc => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dc))
  exact nonsquare hs floor cp c2 clow (cop.dvd_of_dvd_mul_left twice)

end OMA.Large128
namespace OMA.Large128.FirstFermat
abbrev P : ℕ := 59649589127497217
end OMA.Large128.FirstFermat

end

section

/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (qp : q.Prime) (q2 : q≠2)
    (div : q∣1+p^n.factorization p) : q∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  have all : q∣2*n := prod_eq_two_mul h ▸
    div.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  exact (qp.dvd_mul.mp all).resolve_left (fun x => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp x))

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (sp : s.Prime) (sn : s∣n) (distinct : p≠s)
    (cp : c.Prime) (c2 : c≠2)
    (dc : c∣1+p^n.factorization p) (ds : c∣1+s^n.factorization s) : c^2∣n := by
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair distinct,prod_eq_two_mul h] at two
  have sq : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

end OMA.ElevenIndexPairs

end

section

/- Divisibility restrictions on the odd index in the 128 modulo 256 branch of #44122. -/
namespace OMA.ElevenIndexPairs

open Finset

def smallPrimes : Finset ℕ := {2,3,5,7,19,31,223,607,3967}
def suppliers : Finset ℕ := {5,19,223,607,3967}

structure Row where
  index : ℕ
  prime : ℕ
  charge : ℕ
deriving DecidableEq

/-- The charge either cannot divide n, or already divides the successor of a distinct simple prime. -/
def Checks (w : Row) : Prop :=
  w.prime≠2 ∧ w.prime∣2^(128*w.index)+1 ∧
  w.charge.Prime ∧ w.charge≠2 ∧ w.charge<5057 ∧ w.charge∣w.prime+1 ∧
  (w.charge∉smallPrimes ∨ ∃ s∈suppliers, w.prime≠s ∧ w.charge∣s+1)

instance (w : Row) : Decidable (Checks w) := by unfold Checks; infer_instance

def Valid (w : Row) : Prop := w.prime.Prime ∧ Checks w

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  floor : ∀z∈S, 25000≤z
  small : ∀q : ℕ, q.Prime → q∣n → q<5057 → q∈smallPrimes
  fixed : ∀s∈suppliers, s.Prime ∧ s∣n ∧ s<25000 ∧ s≠2
  residue : padicValNat 2 n % 256 = 128

private theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pn : p∣n) (p2 : p≠2) (off : p∉S) : n.factorization p=1 := by
  have low : 1≤n.factorization p :=
    (pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mp (by simpa using pn)
  have high : ¬2≤n.factorization p := fun z =>
    off ((D.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr z⟩)
  omega

/-- A residue witness whose index divides a/128 forces an actual repeated prime in n. -/
theorem forced {n : ℕ} {S : Finset ℕ} (D : Data n S) {w : Row} (valid : Valid w)
    (dv : w.index ∣ padicValNat 2 n/128) : w.prime∈S := by
  obtain ⟨pp,p2,seed,cp,c2,small,charge,bad⟩ := valid
  have a8 := D.residue
  let u := padicValNat 2 n/128
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have au : padicValNat 2 n=128*u := by dsimp [u]; omega
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨k,eq⟩ := dv
  have eq' : u = w.index*k := eq
  have odd := (Nat.odd_mul.mp (eq' ▸ hu : Odd (w.index*k))).2
  have next := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(128*w.index)) 1
  have root : w.prime∣2^padicValNat 2 n+1 := by
    rw [au,eq',←Nat.mul_assoc,pow_mul]
    exact seed.trans (by simpa only [one_pow] using next)
  have pm := component D.perfect Nat.prime_two h2 pp p2 (by
    rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm]; exact root)
  by_contra off
  have ep := simple D pp pm p2 off
  have atP : w.charge∣1+w.prime^n.factorization w.prime := by simpa [ep,Nat.add_comm] using charge
  rcases bad with missing|⟨s,mem,ne,cs⟩
  · exact missing (D.small _ cp (component D.perfect pp pm cp c2 atP) small)
  · obtain ⟨sp,sn,low,s2⟩ := D.fixed s mem
    have os : s∉S := fun m => (Nat.not_le_of_lt low) (D.floor s m)
    have es := simple D sp sn s2 os
    have atS : w.charge∣1+s^n.factorization s := by simpa [es,Nat.add_comm] using cs
    have sq := collision D.perfect pp pm sp sn ne cp c2 atP atS
    have lower := D.floor _ ((D.kernel _).mpr ⟨cp,c2,sq⟩)
    omega

def sources : Finset Row := [
  ⟨15,7681,23⟩, ⟨7,10753,19⟩, ⟨9,18433,13⟩, ⟨19,19457,3⟩,
  ⟨51,26113,11⟩, ⟨71,36353,3⟩, ⟨89,45569,3⟩, ⟨101,51713,3⟩,
  ⟨23,70657,7⟩, ⟨149,76289,3⟩, ⟨59,211457,3⟩, ⟨143,219649,5⟩,
  ⟨11,444929,3⟩, ⟨87,534529,5⟩].toFinset

end OMA.ElevenIndexPairs

end

section

/- The two Fermat divisors leave an explicitly bounded third repeated prime. -/
namespace OMA.Large128.With16381.Uniform
open Finset

abbrev fermatP : ℕ := 59649589127497217
abbrev fermatQ : ℕ := 5704689200685129054721

def core : Finset ℕ := {fermatP,fermatQ}

theorem three_shape {S : Finset ℕ} (pS : fermatP∈S) (qS : fermatQ∈S)
    (card : S.card=3) (low : ∀p∈S,25000≤ p)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S,25000≤ z ∧ z≤500000 ∧ z∉core ∧ S=insert z core := by
  have size : core.card< S.card := by rw [card]; decide
  obtain ⟨z,zS,fresh⟩ := exists_mem_notMem_of_card_lt_card size
  have source : core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have sh : insert z core=S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨zS,source⟩)
    (by rw [card,card_insert_of_notMem fresh]; decide)
  refine ⟨z,zS,low z zS,?_,fresh,sh.symm⟩
  by_contra! large
  have zr : (500001:ℚ)≤ z := by exact_mod_cast large
  have cmp : (1:ℚ)+5/z ≤ 1+5/500001 := add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) zr) _
  have pos : 0 ≤ ∏p∈core,(1+5/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  rw [←sh,prod_insert fresh] at mass
  exact (not_lt_of_ge (show (1+5/500001)*(∏p∈core,(1+5/(p:ℚ))) ≤ 100001/100000 by decide +kernel))
    (mass.trans_le (mul_le_mul_of_nonneg_right cmp pos))

end OMA.Large128.With16381.Uniform

end

section

/- A bound on the first remaining prime in terms of the actual kernel size. -/
namespace OMA.Large128.With16381.Uniform
open Finset

theorem ranked_witness {S : Finset ℕ} (pS : fermatP∈S) (qS : fermatQ∈S)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S\core,z<500006*(S.card-2) := by
  let R := S\core
  have sub : core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have card : R.card=S.card-2 := by
    rw [show R=S\core from rfl,card_sdiff_of_subset sub]
    rw [show core.card=2 by decide]
  by_contra! no
  have rem : ∑z∈R,5/(z:ℚ) ≤ 5/500006 := by
    by_cases em : R=∅
    · simp only [em,sum_empty]; norm_num
    have pos : 0<(R.card:ℚ) := by exact_mod_cast card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em)
    have each (z : ℕ) (hz : z∈R) : 5/(z:ℚ) ≤ 5/(500006*(R.card:ℚ)) := by
      have iz : 500006*R.card≤ z := by rw [card]; exact no z hz
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast iz
    calc
      _ ≤ ∑_z∈R,5/(500006*(R.card:ℚ)) := sum_le_sum each
      _ = 5/500006 := by simp only [sum_const,nsmul_eq_mul]; field_simp [pos.ne']
  have split := sum_sdiff (f:=fun p : ℕ => 5/(p:ℚ)) sub
  have total : ∑p∈S,5/(p:ℚ) ≤ 1/100001 := by
    change (∑p∈R,5/(p:ℚ))+(∑p∈core,5/(p:ℚ)) = ∑p∈S,5/(p:ℚ) at split
    rw [←split]
    apply (add_le_add rem (le_rfl : (∑p∈core,5/(p:ℚ))≤_)).trans
    decide +kernel
  have capped := OMA.WeightedLeaf128.product_from_sum S (fun p => 5/(p:ℚ))
    (fun _ _ => by positivity) (by norm_num : (1:ℚ)/100001<1) total
  exact (not_lt_of_ge (capped.trans (by norm_num))) mass

end OMA.Large128.With16381.Uniform

end

section

/- A three-prime kernel allows a single distinct value from the binary sources. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.ElevenIndexPairs

private theorem table : ∀w∈sources,Valid w := by
  have arithmetic : ∀w∈sources,Checks w := by
    set_option maxRecDepth 16384 in decide +kernel
  intro w hw
  refine ⟨?_,arithmetic w hw⟩
  simp only [sources,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem three_indices {n z : ℕ} {S : Finset ℕ} (D : Data n S) (high : z≤500000)
    (sh : S=insert z core) :
    (∀w∈sources,w.index∣ padicValNat 2 n/128 → w.prime=z) ∧
    (sources.filter fun w => w.index∣ padicValNat 2 n/128).card≤1 ∧
    ¬87∣ padicValNat 2 n/128 ∧ ¬143∣ padicValNat 2 n/128 := by
  have outside : ∀w∈sources,w.prime∉core := by decide +kernel
  have unique : ∀v∈sources,∀w∈sources,v.prime=w.prime → v=w := by decide +kernel
  have choose (w : Row) (hw : w∈sources) (wk : w.index∣ padicValNat 2 n/128) : w.prime=z := by
    have h := forced D (table w hw) wk
    rw [sh,mem_insert] at h
    exact h.resolve_right (outside w hw)
  refine ⟨choose,card_le_one.mpr ?_,?_,?_⟩
  · intro v hv w hw
    obtain ⟨v1,v2⟩ := mem_filter.mp hv
    obtain ⟨w1,w2⟩ := mem_filter.mp hw
    exact unique v v1 w w1 ((choose v v1 v2).trans (choose w w1 w2).symm)
  · intro d
    have impossible : 534529=z := choose ⟨87,534529,5⟩ (by decide +kernel) d
    omega
  · intro d
    have d11 := dvd_trans (by decide : 11∣143) d
    have x : 444929=z := choose ⟨11,444929,3⟩ (by decide +kernel) d11
    have y : 219649=z := choose ⟨143,219649,5⟩ (by decide +kernel) d
    omega

end OMA.Large128.With16381.Uniform

end

section

/- Forced additional repeated primes at named binary valuations of the two
Fermat factors. Modular powers and the Lucas primality witnesses are checked
by the kernel. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat OMA.Large128Pow

structure PhaseRow where
  base : ℕ
  order : ℕ
  extra : ℕ
  charge : ℕ
deriving DecidableEq

def phaseRows : Finset PhaseRow := [
  ⟨P,8,1199617,7⟩,
  ⟨P,8,11560961,3⟩,
  ⟨P,14,282314211329,3⟩,
  ⟨P,15,1376257,13⟩,
  ⟨P,15,2424373249,5⟩,
  ⟨P,16,786433,11⟩,
  ⟨P,17,7340033,3⟩,
  ⟨P,18,14155777,7⟩,
  ⟨P,18,101711873,3⟩,
  ⟨P,20,199229441,3⟩,
  ⟨P,24,9227468801,3⟩,
  ⟨P,24,4171486986241,17⟩,
  ⟨P,28,2459405647873,7⟩,
  ⟨Q,4,2429057,3⟩,
  ⟨Q,4,902404001,3⟩,
  ⟨Q,8,59932673,3⟩,
  ⟨Q,10,1714177,17⟩,
  ⟨Q,11,237211649,3⟩,
  ⟨Q,11,2298966017,3⟩,
  ⟨Q,16,1484783617,89⟩,
  ⟨Q,17,5767169,3⟩,
  ⟨Q,18,293839306753,7⟩,
  ⟨Q,20,23068673,3⟩,
  ⟨Q,20,283031633921,3⟩,
  ⟨Q,27,3228473229313,71⟩,
  ⟨Q,28,12348030977,3⟩,
  ⟨Q,28,39683350331393,3⟩].toFinset

private def correct (t : PhaseRow) : Prop :=
  (t.base=P ∨ t.base=Q) ∧ t.extra≠2 ∧ t.extra≠5 ∧ 500000< t.extra ∧ t.extra∉core ∧
    (modPow t.extra t.base (t.order+1) (2^t.order)+1)%t.extra=0 ∧
    t.charge.Prime ∧ t.charge≠2 ∧ t.charge∣ t.extra+1 ∧
    (t.charge=3 ∨ t.charge=5 ∨ t.charge=7 ∨ (t.charge<5057 ∧ ¬Listed t.charge))
private instance (t : PhaseRow) : Decidable (correct t) := by unfold correct; infer_instance

private theorem cert786433 : Nat.Prime 786433 := by norm_num

private theorem cert1199617 : Nat.Prime 1199617 := by norm_num

private theorem cert1376257 : Nat.Prime 1376257 := by norm_num

private theorem cert1714177 : Nat.Prime 1714177 := by norm_num

private theorem cert2711 : Nat.Prime 2711 := by norm_num

private theorem cert2429057 : Nat.Prime 2429057 := by norm_num

private theorem cert5767169 : Nat.Prime 5767169 := by norm_num

private theorem cert7340033 : Nat.Prime 7340033 := by norm_num

private theorem cert1129 : Nat.Prime 1129 := by norm_num

private theorem cert11560961 : Nat.Prime 11560961 := by
  apply OMA.Large128Lucas.certify 11560961 6 24 [2,2,2,2,2,2,2,2,2,2,2,5,1129] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,5,1129]:List ℕ),d=2 ∨ d=5 ∨ d=1129 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact cert1129
  · decide +kernel

private theorem cert14155777 : Nat.Prime 14155777 := by
  apply OMA.Large128Lucas.certify 14155777 7 24 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3]:List ℕ),d=2 ∨ d=3 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
  · decide +kernel

private theorem cert23068673 : Nat.Prime 23068673 := by
  apply OMA.Large128Lucas.certify 23068673 3 25 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,11]:List ℕ),d=2 ∨ d=11 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
  · decide +kernel

private theorem cert59932673 : Nat.Prime 59932673 := by
  apply OMA.Large128Lucas.certify 59932673 3 26 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59]:List ℕ),d=2 ∨ d=31 ∨ d=59 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 59)
  · decide +kernel

private theorem cert101711873 : Nat.Prime 101711873 := by
  apply OMA.Large128Lucas.certify 101711873 3 27 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,97]:List ℕ),d=2 ∨ d=97 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 97)
  · decide +kernel

private theorem cert199229441 : Nat.Prime 199229441 := by
  apply OMA.Large128Lucas.certify 199229441 3 28 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,19]:List ℕ),d=2 ∨ d=5 ∨ d=19 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 19)
  · decide +kernel

private theorem cert1997 : Nat.Prime 1997 := by norm_num

private theorem cert237211649 : Nat.Prime 237211649 := by
  apply OMA.Large128Lucas.certify 237211649 3 28 [2,2,2,2,2,2,2,2,2,2,2,2,29,1997] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,29,1997]:List ℕ),d=2 ∨ d=29 ∨ d=1997 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 29)
    · exact cert1997
  · decide +kernel

private theorem cert225601 : Nat.Prime 225601 := by norm_num

private theorem cert902404001 : Nat.Prime 902404001 := by
  apply OMA.Large128Lucas.certify 902404001 3 30 [2,2,2,2,2,5,5,5,225601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,5,5,5,225601]:List ℕ),d=2 ∨ d=5 ∨ d=225601 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact cert225601
  · decide +kernel

private theorem cert1484783617 : Nat.Prime 1484783617 := by
  apply OMA.Large128Lucas.certify 1484783617 5 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,59]:List ℕ),d=2 ∨ d=3 ∨ d=59 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 59)
  · decide +kernel

private theorem cert4967 : Nat.Prime 4967 := by norm_num

private theorem cert2298966017 : Nat.Prime 2298966017 := by
  apply OMA.Large128Lucas.certify 2298966017 3 32 [2,2,2,2,2,2,2,2,2,2,2,2,113,4967] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,113,4967]:List ℕ),d=2 ∨ d=113 ∨ d=4967 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 113)
    · exact cert4967
  · decide +kernel

private theorem cert2424373249 : Nat.Prime 2424373249 := by
  apply OMA.Large128Lucas.certify 2424373249 31 32 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,19,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,19,59]:List ℕ),d=2 ∨ d=3 ∨ d=11 ∨ d=19 ∨ d=59 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 59)
  · decide +kernel

private theorem cert9227468801 : Nat.Prime 9227468801 := by
  apply OMA.Large128Lucas.certify 9227468801 3 34 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,11]:List ℕ),d=2 ∨ d=5 ∨ d=11 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
  · decide +kernel

private theorem cert12348030977 : Nat.Prime 12348030977 := by
  apply OMA.Large128Lucas.certify 12348030977 5 34 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,23]:List ℕ),d=2 ∨ d=23 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 23)
  · decide +kernel

private theorem cert4637 : Nat.Prime 4637 := by norm_num

private theorem cert282314211329 : Nat.Prime 282314211329 := by
  apply OMA.Large128Lucas.certify 282314211329 3 39 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,929,4637] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,929,4637]:List ℕ),d=2 ∨ d=929 ∨ d=4637 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 929)
    · exact cert4637
  · decide +kernel

private theorem cert283031633921 : Nat.Prime 283031633921 := by
  apply OMA.Large128Lucas.certify 283031633921 3 39 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,7,241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,7,241]:List ℕ),d=2 ∨ d=5 ∨ d=7 ∨ d=241 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 241)
  · decide +kernel

private theorem cert3221 : Nat.Prime 3221 := by norm_num

private theorem cert293839306753 : Nat.Prime 293839306753 := by
  apply OMA.Large128Lucas.certify 293839306753 5 39 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,29,3221] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,29,3221]:List ℕ),d=2 ∨ d=3 ∨ d=29 ∨ d=3221 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 29)
    · exact cert3221
  · decide +kernel

private theorem cert2459405647873 : Nat.Prime 2459405647873 := by
  apply OMA.Large128Lucas.certify 2459405647873 5 42 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,509] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,509]:List ℕ),d=2 ∨ d=3 ∨ d=509 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 509)
  · decide +kernel

private theorem cert3228473229313 : Nat.Prime 3228473229313 := by
  apply OMA.Large128Lucas.certify 3228473229313 5 42 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,19,211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,19,211]:List ℕ),d=2 ∨ d=3 ∨ d=19 ∨ d=211 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 19)
    · exact (by norm_num : Nat.Prime 211)
  · decide +kernel

private theorem cert4171486986241 : Nat.Prime 4171486986241 := by
  apply OMA.Large128Lucas.certify 4171486986241 31 42 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,37]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=37 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 37)
  · decide +kernel

private theorem cert1087 : Nat.Prime 1087 := by norm_num

private theorem cert39683350331393 : Nat.Prime 39683350331393 := by
  apply OMA.Large128Lucas.certify 39683350331393 3 46 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,17,1087] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,17,1087]:List ℕ),d=2 ∨ d=17 ∨ d=1087 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 17)
    · exact cert1087
  · decide +kernel

set_option maxRecDepth 12000 in
private theorem phase_certificate : ∀t∈phaseRows,t.extra.Prime ∧ correct t := by
  have arithmetic : ∀t∈phaseRows,correct t := by decide +kernel
  intro t ht
  refine ⟨?_,arithmetic t ht⟩
  simp only [phaseRows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert1199617
  · exact cert11560961
  · exact cert282314211329
  · exact cert1376257
  · exact cert2424373249
  · exact cert786433
  · exact cert7340033
  · exact cert14155777
  · exact cert101711873
  · exact cert199229441
  · exact cert9227468801
  · exact cert4171486986241
  · exact cert2459405647873
  · exact cert2429057
  · exact cert902404001
  · exact cert59932673
  · exact cert1714177
  · exact cert237211649
  · exact cert2298966017
  · exact cert1484783617
  · exact cert5767169
  · exact cert293839306753
  · exact cert23068673
  · exact cert283031633921
  · exact cert3228473229313
  · exact cert12348030977
  · exact cert39683350331393

theorem phase_row_fields (t : PhaseRow) (ht : t∈phaseRows) : (t.base=P ∨ t.base=Q) ∧ t.extra∉core := by
  obtain ⟨_,src,_,_,_,far,_⟩ := phase_certificate t ht
  exact ⟨src,far⟩

private theorem modular_divisor {b r s : ℕ} (pos : 0< r)
    (eq : (modPow r b (s+1) (2^s)+1)%r=0) : r∣ b^(2^s)+1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [←Nat.mod_add_mod,←modPow_correct r b (s+1) (2^s) pos
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self s))]
  exact eq

set_option maxRecDepth 6000 in
theorem phase_forced {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (five : 5∣ n) (nineteen : 19∣ n) (p223 : 223∣ n)
    (pS : P∈S) (qS : Q∈S) :
    ∀t∈phaseRows,valuation n t.base=t.order → t.extra∈S ∧ Even (n.factorization t.extra) := by
  intro t ht exponent
  obtain ⟨prime,src,nt,nfive,lg,_,mod,cp,c2,step,paid⟩ := phase_certificate t ht
  have bS : t.base∈S := src.elim (fun eq => eq ▸ pS) (fun eq => eq ▸ qS)
  obtain ⟨bp,_,bsq⟩ := (hs t.base).mp bS
  have bn : t.base∣ n := (dvd_pow_self t.base (by decide : 2≠0)).trans bsq
  have rd := phase_divisor h bp bn prime nt exponent (modular_divisor prime.pos mod)
  have even : Even (n.factorization t.extra) := by
    rcases paid with eq|eq|eq|⟨lo,off⟩
    · have edge : 3∣ t.extra+1 := eq ▸ step
      exact even_paid h hs floor prime rd (by decide : Nat.Prime 5) (by decide) five
        (by decide) nfive Nat.prime_three (by decide) (by decide) edge (by decide)
    · have edge : 5∣ t.extra+1 := eq ▸ step
      exact even_paid h hs floor prime rd (by decide : Nat.Prime 19) (by decide) nineteen
        (by decide) (by omega) (by decide : Nat.Prime 5) (by decide) (by decide) edge (by decide)
    · have edge : 7∣ t.extra+1 := eq ▸ step
      exact even_paid h hs floor prime rd (by norm_num : Nat.Prime 223) (by decide) p223
        (by decide) (by omega) (by decide : Nat.Prime 7) (by decide) (by decide) edge (by decide)
    · exact even_forbidden h prime rd cp c2 (fun cn => off (small _ cp cn lo)) step
  exact ⟨even_member h hs prime nt rd even,even⟩

theorem excluded_phases {n z : ℕ} {S : Finset ℕ}
    (high : z≤500000) (shape : S=insert z core)
    (forced : ∀t∈phaseRows,valuation n t.base=t.order → t.extra∈S ∧ Even (n.factorization t.extra)) :
    ∀t∈phaseRows,valuation n t.base≠t.order := by
  intro t ht bad
  obtain ⟨_,_,_,_,large,far,_⟩ := phase_certificate t ht
  have inc := (forced t ht bad).1
  rw [shape,mem_insert] at inc
  exact inc.elim (fun eq => (not_lt_of_ge high) (eq ▸ large)) far

end OMA.Large128.With16381.Uniform

end

section

/- Joint lower bounds for the size of the repeated support, from the two
Fermat valuations and the residual size-dependent mass inequality. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat

theorem paid_front {S C : Finset ℕ} (pS : P∈S) (qS : Q∈S)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ))) (inside : C⊆S\core)
    (large : ∀p∈C,500006*C.card≤ p) : C.card+3≤ S.card := by
  obtain ⟨z,zR,small⟩ := ranked_witness pS qS mass
  by_contra! low
  have n : S.card-2≤ C.card := by omega
  have fresh : z∉C := fun h => (not_lt_of_ge (large z h))
    (small.trans_le (Nat.mul_le_mul_left 500006 n))
  have sub : insert z C⊆S\core := insert_subset_iff.mpr ⟨zR,inside⟩
  have card := card_le_card sub
  have coreSub : core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  rw [card_insert_of_notMem fresh,card_sdiff_of_subset coreSub,show core.card=2 by decide] at card
  omega

def phaseSupport (p q : ℕ) : Finset ℕ :=
  (phaseRows.filter fun t => t.order=(if t.base=P then p else q)).image PhaseRow.extra

def largeSupport (p q : ℕ) : Finset ℕ :=
  (phaseSupport p q).filter fun r => 500006*(phaseSupport p q).card≤ r

theorem joint_rank {n : ℕ} {S : Finset ℕ} (pS : P∈S) (qS : Q∈S)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ)))
    (forced : ∀t∈phaseRows,valuation n t.base=t.order → t.extra∈S ∧ Even (n.factorization t.extra)) :
    let p := valuation n P
    let q := valuation n Q
    phaseSupport p q ⊆ S\core ∧ (largeSupport p q).card+3≤ S.card := by
  dsimp only
  let R := phaseSupport (valuation n P) (valuation n Q)
  have sub : R⊆S\core := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨inTable,order⟩ := mem_filter.mp ht
    obtain ⟨base,excluded⟩ := phase_row_fields t inTable
    have e : valuation n t.base=t.order := by
      rcases base with eq|eq
      · simpa [eq] using order.symm
      · simpa only [eq,if_neg (show Q≠P by decide)] using order.symm
    exact mem_sdiff.mpr ⟨(forced t inTable e).1,excluded⟩
  refine ⟨sub,paid_front pS qS mass ((filter_subset _ R).trans sub) ?_⟩
  intro r hr
  have size := card_le_card (filter_subset (fun x => 500006*R.card≤ x) R)
  exact (Nat.mul_le_mul_left 500006 size).trans (mem_filter.mp hr).2

/-- Any of the six pairs of valuations in the displayed rectangle requires at
least seven distinct repeated odd primes. -/
theorem seven_of_paired_phases {n : ℕ} {S : Finset ℕ}
    (rank : (largeSupport (valuation n P) (valuation n Q)).card+3≤ S.card)
    (p : valuation n P∈({18,24}:Finset ℕ)) (q : valuation n Q∈({11,20,28}:Finset ℕ)) : 7≤ S.card := by
  have cert : ∀a∈({18,24}:Finset ℕ),∀b∈({11,20,28}:Finset ℕ),4≤(largeSupport a b).card := by decide +kernel
  have cap := cert _ p _ q
  omega

end OMA.Large128.With16381.Uniform

end

section

/- Orders of 2 at large repeated primes rule out individual prime divisors of
the odd multiplier in the three-prime kernel. For 3, 5 and 11 the large
primitive factors are from the Cunningham Project's table of 2^(4k)+1;
all factorizations and primality witnesses used here are checked explicitly. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.ElevenIndexPairs

private theorem oddPrime1847 : Nat.Prime 1847 := by norm_num

private theorem oddPrime55411 : Nat.Prime 55411 := by norm_num

private theorem oddPrime914941 : Nat.Prime 914941 := by norm_num

private theorem oddPrime21139 : Nat.Prime 21139 := by norm_num

private theorem oddPrime4500779702563 : Nat.Prime 4500779702563 := by
  apply OMA.Large128Lucas.certify 4500779702563 2 43 [2,3,3,11,13,181,457,21139] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,3,3,11,13,181,457,21139]:List ℕ),d=2 ∨ d=3 ∨ d=11 ∨ d=13 ∨ d=181 ∨ d=457 ∨ d=21139 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 181)
    · exact (by norm_num : Nat.Prime 457)
    · exact oddPrime21139
  · decide +kernel

private theorem oddPrime887 : Nat.Prime 887 := by norm_num

private theorem oddPrime6163 : Nat.Prime 6163 := by norm_num

private theorem oddPrime7219 : Nat.Prime 7219 := by norm_num

private theorem oddPrime35474167 : Nat.Prime 35474167 := by
  apply OMA.Large128Lucas.certify 35474167 3 26 [2,3,3,3,7,13,7219] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,3,3,3,7,13,7219]:List ℕ),d=2 ∨ d=3 ∨ d=7 ∨ d=13 ∨ d=7219 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 13)
    · exact oddPrime7219
  · decide +kernel

private theorem oddPrime141896669 : Nat.Prime 141896669 := by
  apply OMA.Large128Lucas.certify 141896669 2 28 [2,2,35474167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,35474167]:List ℕ),d=2 ∨ d=35474167 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact oddPrime35474167
  · decide +kernel

private theorem oddPrime3592994388016967449 : Nat.Prime 3592994388016967449 := by
  apply OMA.Large128Lucas.certify 3592994388016967449 7 62 [2,2,2,3,193,887,6163,141896669] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,3,193,887,6163,141896669]:List ℕ),d=2 ∨ d=3 ∨ d=193 ∨ d=887 ∨ d=6163 ∨ d=141896669 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 193)
    · exact oddPrime887
    · exact oddPrime6163
    · exact oddPrime141896669
  · decide +kernel

private theorem oddPrime331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 := by
  apply OMA.Large128Lucas.certify 331192380488114152600457428497953408512758882817 5 158 [2,2,2,2,2,2,2,2,2,3,263,55411,914941,4500779702563,3592994388016967449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,3,263,55411,914941,4500779702563,3592994388016967449]:List ℕ),d=2 ∨ d=3 ∨ d=263 ∨ d=55411 ∨ d=914941 ∨ d=4500779702563 ∨ d=3592994388016967449 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 263)
    · exact oddPrime55411
    · exact oddPrime914941
    · exact oddPrime4500779702563
    · exact oddPrime3592994388016967449
  · decide +kernel

private theorem oddPrime14083481 : Nat.Prime 14083481 := by
  apply OMA.Large128Lucas.certify 14083481 3 24 [2,2,2,5,17,139,149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,5,17,139,149]:List ℕ),d=2 ∨ d=5 ∨ d=17 ∨ d=139 ∨ d=149 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 139)
    · exact (by norm_num : Nat.Prime 149)
  · decide +kernel

private theorem oddPrime3288416281349499632641 : Nat.Prime 3288416281349499632641 := by
  apply OMA.Large128Lucas.certify 3288416281349499632641 19 72 [2,2,2,2,2,2,2,2,2,2,3,5,7,11,37,71,223,337,14083481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,3,5,7,11,37,71,223,337,14083481]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=11 ∨ d=37 ∨ d=71 ∨ d=223 ∨ d=337 ∨ d=14083481 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 37)
    · exact (by norm_num : Nat.Prime 71)
    · exact (by norm_num : Nat.Prime 223)
    · exact (by norm_num : Nat.Prime 337)
    · exact oddPrime14083481
  · decide +kernel

private theorem oddPrime509 : Nat.Prime 509 := by norm_num

private theorem oddPrime1019 : Nat.Prime 1019 := by norm_num

private theorem oddPrime1931 : Nat.Prime 1931 := by norm_num

private theorem oddPrime34759 : Nat.Prime 34759 := by norm_num

private theorem oddPrime3323 : Nat.Prime 3323 := by norm_num

private theorem oddPrime2312809 : Nat.Prime 2312809 := by norm_num

private theorem oddPrime1035435153039281 : Nat.Prime 1035435153039281 := by
  apply OMA.Large128Lucas.certify 1035435153039281 3 50 [2,2,2,2,5,7,23,34759,2312809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,5,7,23,34759,2312809]:List ℕ),d=2 ∨ d=5 ∨ d=7 ∨ d=23 ∨ d=34759 ∨ d=2312809 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 23)
    · exact oddPrime34759
    · exact oddPrime2312809
  · decide +kernel

private theorem oddPrime44314553679775148239 : Nat.Prime 44314553679775148239 := by
  apply OMA.Large128Lucas.certify 44314553679775148239 3 66 [2,3,7,1019,1035435153039281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,3,7,1019,1035435153039281]:List ℕ),d=2 ∨ d=3 ∨ d=7 ∨ d=1019 ∨ d=1035435153039281 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 7)
    · exact oddPrime1019
    · exact oddPrime1035435153039281
  · decide +kernel

private theorem oddPrime256315378483819457414377 : Nat.Prime 256315378483819457414377 := by
  apply OMA.Large128Lucas.certify 256315378483819457414377 5 78 [2,2,2,3,241,44314553679775148239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,3,241,44314553679775148239]:List ℕ),d=2 ∨ d=3 ∨ d=241 ∨ d=44314553679775148239 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 241)
    · exact oddPrime44314553679775148239
  · decide +kernel

private theorem oddPrime7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 := by
  apply OMA.Large128Lucas.certify 7771646317471635593256655841281 13 103 [2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,47,256315378483819457414377] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,47,256315378483819457414377]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=47 ∨ d=256315378483819457414377 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 47)
    · exact oddPrime256315378483819457414377
  · decide +kernel

private theorem oddPrime10753 : Nat.Prime 10753 := by norm_num

private theorem oddPrime92641 : Nat.Prime 92641 := by norm_num

private theorem oddPrime1233948474881 : Nat.Prime 1233948474881 := by
  apply OMA.Large128Lucas.certify 1233948474881 13 41 [2,2,2,2,2,2,2,2,2,5,11,11,43,92641] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,5,11,11,43,92641]:List ℕ),d=2 ∨ d=5 ∨ d=11 ∨ d=43 ∨ d=92641 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 43)
    · exact oddPrime92641
  · decide +kernel

private theorem oddPrime1123 : Nat.Prime 1123 := by norm_num

private theorem oddPrime343639 : Nat.Prime 343639 := by norm_num

private theorem oddPrime19183 : Nat.Prime 19183 := by norm_num

private theorem oddPrime1266079 : Nat.Prime 1266079 := by norm_num

private theorem oddPrime593 : Nat.Prime 593 := by norm_num

private theorem oddPrime1187 : Nat.Prime 1187 := by norm_num

private theorem oddPrime1243181 : Nat.Prime 1243181 := by norm_num

private theorem oddPrime306936416177 : Nat.Prime 306936416177 := by
  apply OMA.Large128Lucas.certify 306936416177 3 39 [2,2,2,2,13,1187,1243181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,13,1187,1243181]:List ℕ),d=2 ∨ d=13 ∨ d=1187 ∨ d=1243181 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 13)
    · exact oddPrime1187
    · exact oddPrime1243181
  · decide +kernel

private theorem oddPrime374191355323940796356423706331 : Nat.Prime 374191355323940796356423706331 := by
  apply OMA.Large128Lucas.certify 374191355323940796356423706331 10 99 [2,3,5,23,31,131,343639,1266079,306936416177] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,3,5,23,31,131,343639,1266079,306936416177]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=23 ∨ d=31 ∨ d=131 ∨ d=343639 ∨ d=1266079 ∨ d=306936416177 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 131)
    · exact oddPrime343639
    · exact oddPrime1266079
    · exact oddPrime306936416177
  · decide +kernel

private theorem oddPrime72386545356458958441346486331202082817 : Nat.Prime 72386545356458958441346486331202082817 := by
  apply OMA.Large128Lucas.certify 72386545356458958441346486331202082817 5 126 [2,2,2,2,2,2,2,2,2,2,2,11,31,277,374191355323940796356423706331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,11,31,277,374191355323940796356423706331]:List ℕ),d=2 ∨ d=11 ∨ d=31 ∨ d=277 ∨ d=374191355323940796356423706331 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 277)
    · exact oddPrime374191355323940796356423706331
  · decide +kernel

private theorem oddPrime21698561 : Nat.Prime 21698561 := by
  apply OMA.Large128Lucas.certify 21698561 3 25 [2,2,2,2,2,2,2,2,2,2,2,5,13,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,5,13,163]:List ℕ),d=2 ∨ d=5 ∨ d=13 ∨ d=163 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 13)
    · exact (by norm_num : Nat.Prime 163)
  · decide +kernel

private theorem oddPrime19457 : Nat.Prime 19457 := by norm_num

private theorem oddPrime3919873 : Nat.Prime 3919873 := by norm_num

private theorem oddPrime2281 : Nat.Prime 2281 := by norm_num

private theorem oddPrime1102471169 : Nat.Prime 1102471169 := by
  apply OMA.Large128Lucas.certify 1102471169 3 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,59,2281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,59,2281]:List ℕ),d=2 ∨ d=59 ∨ d=2281 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 59)
    · exact oddPrime2281
  · decide +kernel

private theorem oddPrime16552961 : Nat.Prime 16552961 := by
  apply OMA.Large128Lucas.certify 16552961 11 24 [2,2,2,2,2,2,2,2,2,2,5,53,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,5,53,61]:List ℕ),d=2 ∨ d=5 ∨ d=53 ∨ d=61 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 53)
    · exact (by norm_num : Nat.Prime 61)
  · decide +kernel

private theorem oddPrime1303553 : Nat.Prime 1303553 := by norm_num

private theorem oddPrime15361537 : Nat.Prime 15361537 := by
  apply OMA.Large128Lucas.certify 15361537 17 24 [2,2,2,2,2,2,2,2,2,3,73,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,3,73,137]:List ℕ),d=2 ∨ d=3 ∨ d=73 ∨ d=137 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 73)
    · exact (by norm_num : Nat.Prime 137)
  · decide +kernel

private theorem oddPrime1172993 : Nat.Prime 1172993 := by norm_num

private theorem oddPrime22437889 : Nat.Prime 22437889 := by
  apply OMA.Large128Lucas.certify 22437889 7 25 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,83] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,83]:List ℕ),d=2 ∨ d=3 ∨ d=11 ∨ d=83 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 83)
  · decide +kernel

private theorem oddPrime3407 : Nat.Prime 3407 := by norm_num

private theorem oddPrime931501057 : Nat.Prime 931501057 := by
  apply OMA.Large128Lucas.certify 931501057 5 30 [2,2,2,2,2,2,2,2,2,2,3,89,3407] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,3,89,3407]:List ℕ),d=2 ∨ d=3 ∨ d=89 ∨ d=3407 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 89)
    · exact oddPrime3407
  · decide +kernel

private theorem oddPrime44646401 : Nat.Prime 44646401 := by
  apply OMA.Large128Lucas.certify 44646401 3 26 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,5,109]:List ℕ),d=2 ∨ d=5 ∨ d=109 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 109)
  · decide +kernel

private theorem oddPrime4068353 : Nat.Prime 4068353 := by norm_num

private theorem oddPrime4882433 : Nat.Prime 4882433 := by norm_num

private theorem oddPrime1546241 : Nat.Prime 1546241 := by norm_num

private theorem oddPrime255375361 : Nat.Prime 255375361 := by
  apply OMA.Large128Lucas.certify 255375361 11 28 [2,2,2,2,2,2,2,2,2,2,2,3,3,5,17,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,3,3,5,17,163]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=17 ∨ d=163 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 163)
  · decide +kernel

private theorem oddPrime18558977 : Nat.Prime 18558977 := by
  apply OMA.Large128Lucas.certify 18558977 3 25 [2,2,2,2,2,2,2,2,2,2,2,2,23,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,23,197]:List ℕ),d=2 ∨ d=23 ∨ d=197 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 23)
    · exact (by norm_num : Nat.Prime 197)
  · decide +kernel

private theorem oddPrime2592769 : Nat.Prime 2592769 := by norm_num

private theorem oddPrime32768513 : Nat.Prime 32768513 := by
  apply OMA.Large128Lucas.certify 32768513 3 25 [2,2,2,2,2,2,2,2,2,7,41,223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,7,41,223]:List ℕ),d=2 ∨ d=7 ∨ d=41 ∨ d=223 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 7)
    · exact (by norm_num : Nat.Prime 41)
    · exact (by norm_num : Nat.Prime 223)
  · decide +kernel

private theorem oddPrime703489 : Nat.Prime 703489 := by norm_num

def binaryRows : Finset Row := [
  ⟨3,331192380488114152600457428497953408512758882817,67⟩,
  ⟨5,3288416281349499632641,4909⟩,
  ⟨5,7771646317471635593256655841281,131⟩,
  ⟨7,10753,19⟩,
  ⟨11,1233948474881,3⟩,
  ⟨11,72386545356458958441346486331202082817,3⟩,
  ⟨13,21698561,3⟩,
  ⟨19,19457,3⟩,
  ⟨29,3919873,7⟩,
  ⟨59,1102471169,3⟩,
  ⟨61,16552961,3⟩,
  ⟨67,1303553,3⟩,
  ⟨73,15361537,19⟩,
  ⟨79,1172993,3⟩,
  ⟨83,22437889,5⟩,
  ⟨89,931501057,23⟩,
  ⟨109,44646401,3⟩,
  ⟨137,4068353,3⟩,
  ⟨149,4882433,3⟩,
  ⟨151,1546241,3⟩,
  ⟨163,255375361,11⟩,
  ⟨197,18558977,3⟩,
  ⟨211,2592769,5⟩,
  ⟨223,32768513,3⟩,
  ⟨229,703489,5⟩].toFinset

def excludedBinary : Finset ℕ := {3,5,7,11,13,19,29,59,61,67,73,79,83,89,109,137,149,151,163,197,211,223,229}

set_option maxRecDepth 10000 in
private theorem binary_certificate : ∀w∈binaryRows,Valid w := by
  have numeric : ∀w∈binaryRows,Checks w := by decide +kernel
  intro w hw
  refine ⟨?_,numeric w hw⟩
  simp only [binaryRows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact oddPrime331192380488114152600457428497953408512758882817
  · exact oddPrime3288416281349499632641
  · exact oddPrime7771646317471635593256655841281
  · exact oddPrime10753
  · exact oddPrime1233948474881
  · exact oddPrime72386545356458958441346486331202082817
  · exact oddPrime21698561
  · exact oddPrime19457
  · exact oddPrime3919873
  · exact oddPrime1102471169
  · exact oddPrime16552961
  · exact oddPrime1303553
  · exact oddPrime15361537
  · exact oddPrime1172993
  · exact oddPrime22437889
  · exact oddPrime931501057
  · exact oddPrime44646401
  · exact oddPrime4068353
  · exact oddPrime4882433
  · exact oddPrime1546241
  · exact oddPrime255375361
  · exact oddPrime18558977
  · exact oddPrime2592769
  · exact oddPrime32768513
  · exact oddPrime703489

theorem binary_forced {n : ℕ} {S : Finset ℕ} (D : Data n S) :
    ∀w∈binaryRows,w.index∣ padicValNat 2 n/128 → w.prime∈S := fun w hw => forced D (binary_certificate w hw)

theorem binary_obstructions {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (high : z≤500000) (shape : S=insert z core) :
    ∀d∈excludedBinary,¬d∣ padicValNat 2 n/128 := by
  have cover : ∀d∈excludedBinary,∃w∈binaryRows,w.index=d ∧ w.prime∉core ∧
      (w.prime<25000 ∨ 500000< w.prime) := by decide +kernel
  intro d hd dv
  obtain ⟨w,hw,ix,far,lo|hi⟩ := cover d hd
  · exact (not_lt_of_ge (D.floor _ (forced D (binary_certificate _ hw) (ix ▸ dv)))) lo
  · have inc := forced D (binary_certificate _ hw) (ix ▸ dv)
    rw [shape,mem_insert] at inc
    exact inc.elim (fun hit => (not_lt_of_ge high) (hit ▸ hi)) far

/-- In particular, the two-adic exponent is 128 or is at least 2176. -/
theorem binary_gap {a : ℕ} (rem : a%256=128)
    (no : ∀d∈excludedBinary,¬d∣ a/128) : a=128 ∨ 2176≤ a := by
  by_contra! bad
  let k:=a/128
  have low : k<17 := by dsimp [k]; omega
  have nontrivial : k≠1 := by dsimp [k]; omega
  have odd : k%2=1 := by dsimp [k]; omega
  have short : ∀t : Fin 17,t.val≠1 → t.val%2=1 → ∃d∈excludedBinary,d∣ t.val := by decide +kernel
  obtain ⟨d,hd,dv⟩ := short ⟨k,low⟩ nontrivial odd
  exact no d hd dv

end OMA.Large128.With16381.Uniform

end

section

/- Size, order and binary-index constraints for the physical 16381 branch. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat OMA.ElevenIndexPairs

theorem physical_data {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (low : Floor S) (fixed : ∀p∈Mass.fixed,p∣ n)
    (rem : padicValNat 2 n%256=128) (small : Small n) : Data n S := by
  refine ⟨h,hs,low,?_,?_,rem⟩
  · intro p prime divides tiny
    simpa only [smallPrimes,mem_insert,mem_singleton] using small p prime divides tiny
  · intro p hp
    have inc : suppliers⊆Mass.fixed := by decide
    have cert : ∀q∈suppliers,q.Prime ∧ q<25000 ∧ q≠2 := by
      intro q hq
      simp only [suppliers,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨pr,lo,nt⟩ := cert p hp
    exact ⟨pr,fixed p (inc hp),lo,nt⟩

theorem small_from_local {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S)
    (localSimple : ∀r : ℕ,r.Prime → r≠2 → r∣ n → n.factorization r=1 → r<50000 → r∈insert 16381 Mass.fixed) : Small n := by
  intro r prime divides tiny
  by_cases r2 : r=2
  · exact Or.inl r2
  have e := small_exponent h hs floor prime r2 divides (by omega)
  have hit := localSimple r prime r2 divides e (by omega)
  simp only [Mass.fixed,mem_insert,mem_singleton] at hit
  unfold Listed
  omega

end OMA.Large128.With16381.Uniform

end

section

/- Simple odd components propagate across every factor of the successor.
In the three-prime kernel this forbids three additional binary sources and
pins the third repeated prime at a permitted phase of the first Fermat factor. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat OMA.ElevenIndexPairs OMA.Large128Pow

private theorem pathPrime95003137 : Nat.Prime 95003137 := by
  apply OMA.Large128Lucas.certify 95003137 5 27 [2,2,2,2,2,2,2,2,2,3,3,53,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,3,3,53,389]:List ℕ),d=2 ∨ d=3 ∨ d=53 ∨ d=389 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 53)
    · exact (by norm_num : Nat.Prime 389)
  · decide +kernel

private theorem pathPrime5261 : Nat.Prime 5261 := by norm_num

private theorem pathPrime1175248897 : Nat.Prime 1175248897 := by
  apply OMA.Large128Lucas.certify 1175248897 5 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,17,29,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,17,29,97]:List ℕ),d=2 ∨ d=3 ∨ d=17 ∨ d=29 ∨ d=97 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 97)
  · decide +kernel

private theorem pathPrime587624449 : Nat.Prime 587624449 := by
  apply OMA.Large128Lucas.certify 587624449 7 30 [2,2,2,2,2,2,2,2,2,2,2,2,3,17,29,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,3,17,29,97]:List ℕ),d=2 ∨ d=3 ∨ d=17 ∨ d=29 ∨ d=97 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 17)
    · exact (by norm_num : Nat.Prime 29)
    · exact (by norm_num : Nat.Prime 97)
  · decide +kernel

private theorem pathPrime155137 : Nat.Prime 155137 := by norm_num

private theorem pathPrime77569 : Nat.Prime 77569 := by norm_num

private theorem pathPrime7757 : Nat.Prime 7757 := by norm_num

private theorem pathPrime201891841 : Nat.Prime 201891841 := by
  apply OMA.Large128Lucas.certify 201891841 13 28 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,31,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,31,53]:List ℕ),d=2 ∨ d=3 ∨ d=5 ∨ d=31 ∨ d=53 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 5)
    · exact (by norm_num : Nat.Prime 31)
    · exact (by norm_num : Nat.Prime 53)
  · decide +kernel

private theorem pathPrime9239 : Nat.Prime 9239 := by norm_num

private theorem pathPrime166303 : Nat.Prime 166303 := by norm_num

private theorem pathPrime5197 : Nat.Prime 5197 := by norm_num

abbrev LocalSimple (n : ℕ) := ∀r : ℕ,r.Prime → r≠2 → r∣ n →
  n.factorization r=1 → r<50000 → r∈insert 16381 Mass.fixed

theorem path_simple {n r : ℕ} {S : Finset ℕ} (D : Data n S)
    (rp : r.Prime) (rn : r∣ n) (r2 : r≠2) (outside : r∉S) : n.factorization r=1 := by
  have pos := rp.factorization_pos_of_dvd D.perfect.2.ne' rn
  have high : ¬2≤ n.factorization r := fun z =>
    outside ((D.kernel r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr z⟩)
  omega

theorem path_step {n r c : ℕ} {S : Finset ℕ} (D : Data n S)
    (rp : r.Prime) (r2 : r≠2) (rn : r∣ n) (out : r∉S)
    (cp : c.Prime) (c2 : c≠2) (next : c∣ r+1) : c∣ n :=
  divides_component D.perfect rp rn cp c2 (by simpa only [path_simple D rp rn r2 out,pow_one] using next)

theorem path_terminal {n c : ℕ} {S : Finset ℕ} (D : Data n S) (loc : LocalSimple n)
    (cp : c.Prime) (c2 : c≠2) (lo : c<25000) (absent : c∉insert 16381 Mass.fixed) : ¬c∣ n := by
  intro cn
  have outside : c∉S := fun h => (not_le_of_gt lo) (D.floor _ h)
  exact absent (loc _ cp c2 cn (path_simple D cp cn c2 outside) (by omega))

theorem binary_start {n d r : ℕ} {S : Finset ℕ} (D : Data n S)
    (rp : r.Prime) (r2 : r≠2) (seed : r∣2^(128*d)+1)
    (dv : d∣ padicValNat 2 n/128) : r∣ n := by
  have a8 := D.residue
  let u := padicValNat 2 n/128
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have au : padicValNat 2 n=128*u := by dsimp [u]; omega
  have two : 2∣ n := dvd_of_one_le_padicValNat (by omega : 1≤ padicValNat 2 n)
  obtain ⟨k,hk⟩ := dv
  have eq : u=d*k := hk
  have odd := (Nat.odd_mul.mp (eq ▸ hu : Odd (d*k))).2
  have next := odd.nat_add_dvd_pow_add_pow ((2:ℕ)^(128*d)) 1
  apply divides_component D.perfect Nat.prime_two two rp r2
  rw [Nat.factorization_def n Nat.prime_two,au,eq,←Nat.mul_assoc,pow_mul]
  exact seed.trans (by simpa only [one_pow] using next)

private theorem over_range {r z : ℕ} {S : Finset ℕ} (sh : S=insert z core)
    (zh : z≤500000) (lt : 500000< r) (off : r∉core) : r∉S := by
  rw [sh,mem_insert]
  exact fun hit => hit.elim (fun eq => (not_lt_of_ge zh) (eq ▸ lt)) off

/-- Each numerical path ends in a forbidden small simple odd prime. -/
theorem binary_path_exclusions {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (loc : LocalSimple n) (zh : z≤500000) (sh : S=insert z core) :
    ¬53∣ padicValNat 2 n/128 ∧ ¬97∣ padicValNat 2 n/128 ∧ ¬101∣ padicValNat 2 n/128 := by
  refine ⟨?_,?_,?_⟩
  · intro dv
    have root := binary_start D pathPrime95003137 (by decide) (by decide +kernel) dv
    have child := path_step D pathPrime95003137 (by decide) root (over_range sh zh (by decide) (by decide))
      pathPrime5261 (by decide) (by decide)
    exact path_terminal D loc pathPrime5261 (by decide) (by decide) (by decide) child
  · intro dv
    have root := binary_start D pathPrime1175248897 (by decide) (by decide +kernel) dv
    have next := path_step D pathPrime1175248897 (by decide) root (over_range sh zh (by decide) (by decide))
      pathPrime587624449 (by decide) (by decide)
    have child := path_step D pathPrime587624449 (by decide) next (over_range sh zh (by decide) (by decide))
      (by decide : Nat.Prime 73) (by decide) (by decide)
    exact path_terminal D loc (by decide : Nat.Prime 73) (by decide) (by decide) (by decide) child
  · intro dv
    have choose := (three_indices D zh sh).1
    have known : 51713=z := choose ⟨101,51713,3⟩ (by decide +kernel) dv
    subst z
    have root := binary_start D pathPrime155137 (by decide) (by decide +kernel) dv
    have next := path_step D pathPrime155137 (by decide) root (sh ▸ (by decide))
      pathPrime77569 (by decide) (by decide)
    have child := path_step D pathPrime77569 (by decide) next (sh ▸ (by decide))
      pathPrime7757 (by decide) (by decide)
    exact path_terminal D loc pathPrime7757 (by decide) (by decide) (by decide) child

/-- In phase nine of P the only possible third repeated prime is 166303. -/
theorem phase_nine_third {n z : ℕ} {S : Finset ℕ} (D : Data n S) (loc : LocalSimple n)
    (pS : P∈S) (zh : z≤500000) (sh : S=insert z core) (nine : valuation n P=9) : z=166303 := by
  obtain ⟨pp,_,psq⟩ := (D.kernel _).mp pS
  have pn : P∣ n := (dvd_pow_self P (by decide : 2≠0)).trans psq
  have r := phase_divisor D.perfect pp pn pathPrime201891841 (by decide) nine (by decide +kernel)
  have cn := path_step D pathPrime201891841 (by decide) r (over_range sh zh (by decide) (by decide))
    pathPrime166303 (by decide) (by decide)
  by_contra ne
  have outside : 166303∉S := by rw [sh,mem_insert]; exact fun hit => hit.elim (Ne.symm ne) (by decide)
  have cp := path_step D pathPrime166303 (by decide) cn outside pathPrime5197 (by decide) (by decide)
  exact path_terminal D loc pathPrime5197 (by decide) (by decide) (by decide) cp

end OMA.Large128.With16381.Uniform

end

section

/- A binary-index divisor and the two Fermat phases can contribute distinct
repeated primes simultaneously. A further prime supplies the residual mass. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat OMA.ElevenIndexPairs

def binarySupport (k : ℕ) : Finset ℕ :=
  (binaryRows.filter fun w => w.index∣ k).image Row.prime

def jointSupport (p q k : ℕ) : Finset ℕ := phaseSupport p q ∪ binarySupport k

def jointLarge (p q k : ℕ) : Finset ℕ :=
  (jointSupport p q k).filter fun r => 500006*(jointSupport p q k).card≤ r

theorem index_rank {n k : ℕ} {S : Finset ℕ} (D : Data n S) (pS : P∈S) (qS : Q∈S)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ))) (dv : k∣ padicValNat 2 n/128)
    (phases : phaseSupport (valuation n P) (valuation n Q) ⊆ S\core) :
    let p := valuation n P
    let q := valuation n Q
    jointSupport p q k ⊆ S\core ∧ (jointLarge p q k).card+3≤ S.card := by
  dsimp only
  have off : ∀w∈binaryRows,w.prime∉core := by decide +kernel
  have sub : jointSupport (valuation n P) (valuation n Q) k ⊆ S\core := by
    apply union_subset phases
    intro r hr
    obtain ⟨w,hd,rfl⟩ := mem_image.mp hr
    obtain ⟨hw,ii⟩ := mem_filter.mp hd
    exact mem_sdiff.mpr ⟨binary_forced D w hw (ii.trans dv),off w hw⟩
  let C:=jointSupport (valuation n P) (valuation n Q) k
  refine ⟨sub,paid_front pS qS mass ((filter_subset _ C).trans sub) ?_⟩
  intro r hr
  have size := card_le_card (filter_subset (fun x => 500006*C.card≤ x) C)
  exact (Nat.mul_le_mul_left 500006 size).trans (mem_filter.mp hr).2

/-- Four distinct binary primes and four dyadic primes leave at least three
further repeated primes including the two Fermat factors. -/
theorem eleven_of_index55 {n : ℕ} {S : Finset ℕ}
    (rank : (jointLarge (valuation n P) (valuation n Q) 55).card+3≤ S.card)
    (p : valuation n P∈({18,24}:Finset ℕ)) (q : valuation n Q∈({11,20,28}:Finset ℕ)) : 11≤ S.card := by
  have cert : ∀a∈({18,24}:Finset ℕ),∀b∈({11,20,28}:Finset ℕ),8≤(jointLarge a b 55).card := by decide +kernel
  have cap := cert _ p _ q
  omega

theorem phase_nine_binary {n z : ℕ} {S : Finset ℕ} (D : Data n S) (loc : LocalSimple n)
    (pS : P∈S) (zh : z≤500000) (sh : S=insert z core) (nine : valuation n P=9) :
    ∀w∈sources,¬w.index∣ padicValNat 2 n/128 := by
  have zpin := phase_nine_third D loc pS zh sh nine
  have off : ∀w∈sources,w.prime≠166303 := by decide +kernel
  intro w hw dv
  exact off w hw (((three_indices D zh sh).1 w hw dv).trans zpin)

end OMA.Large128.With16381.Uniform

end

section

/- A high dyadic valuation of a complete prime-power component, including
its odd exponent multiplier, isolates its entire odd cofactor. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.ElevenIndexPairs

/-- Every odd prime of b^e+1 has order divisible by the next power of two
whenever 2^s divides e. -/
theorem component_order {b e r s : ℕ} (rp : r.Prime) (r2 : r≠2)
    (de : 2^s∣ e) (divides : r∣ b^e+1) : 2^(s+1)∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,eq⟩ := de
  have neg : ((b^k:ℕ):ZMod r)^(2^s) = -1 := by
    have z : ((b^e+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
    have ee : e=k*2^s := eq.trans (Nat.mul_comm _ _)
    rw [ee,pow_mul] at z
    push_cast at z ⊢
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have ord : orderOf ((b^k:ℕ):ZMod r)=2^(s+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=s) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : ((b^k:ℕ):ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

def oddComponent (n b : ℕ) : ℕ := (b^(n.factorization b)+1)/2

private theorem component_halves {b e : ℕ} (bo : Odd b) (ee : Even e) :
    2*((b^e+1)/2)=b^e+1 ∧ ¬2∣(b^e+1)/2 := by
  obtain ⟨i,bi⟩ := bo
  obtain ⟨k,hk⟩ := ee
  have sq : b^2%4=1 := by
    have h : b^2=4*(i*i+i)+1 := by rw [bi]; ring
    simp [h]
  have eq : e=2*k := by omega
  have rem : b^e%4=1 := by rw [eq,pow_mul,Nat.pow_mod,sq,one_pow]; decide
  omega

/-- When the order condition rules out all repeated odd primes, the odd
cofactor of the entire component occurs squarefreely in n and is coprime
to the full component of every other prime of n. -/
theorem isolated_off {n b s : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (pos : 1≤ s)
    (de : 2^s∣ n.factorization b) (avoid : ∀r∈S,¬r∣ b^n.factorization b+1) :
    let C := oddComponent n b
    C∣ n ∧ Squarefree C ∧
    (∀r : ℕ,r.Prime → r∣ C → r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1) ∧
    (∀c : ℕ,c.Prime → c∣ n → b≠c → C.Coprime (c^n.factorization c+1)) := by
  dsimp only
  have d2 : 2^1∣2^s := pow_dvd_pow 2 pos
  have ee : Even (n.factorization b) := even_iff_two_dvd.mpr (by simpa using d2.trans de)
  obtain ⟨eq,odd⟩ := component_halves (bp.odd_of_ne_two b2) ee
  change 2*oddComponent n b=b^n.factorization b+1 at eq
  change ¬2∣ oddComponent n b at odd
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have whole : b^n.factorization b+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,Nat.add_comm]
    exact dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) bm
  have small : oddComponent n b∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (eq ▸ whole)
  have src (r : ℕ) (rd : r∣ oddComponent n b) : r∣ b^n.factorization b+1 := by
    rw [←eq]; exact rd.trans (dvd_mul_left _ _)
  have facts (r : ℕ) (rp : r.Prime) (rd : r∣ oddComponent n b) :
      r≠2 ∧ r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1 := by
    have r2 : r≠2 := fun hit => odd (hit ▸ rd)
    have ord := component_order rp r2 de (src _ rd)
    have outside : r∉S := fun hr => avoid _ hr (src _ rd)
    have one : 0< n.factorization r := rp.factorization_pos_of_dvd h.2.ne' (rd.trans small)
    have no : ¬2≤ n.factorization r := fun z => outside
      ((hs r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization h.2.ne').mpr z⟩)
    exact ⟨r2,outside,by omega,ord⟩
  refine ⟨small,Nat.squarefree_iff_prime_squarefree.mpr ?_,fun r rp rd => (facts r rp rd).2,?_⟩
  · intro r rp sq
    have rd : r∣ oddComponent n b := (dvd_mul_right r r).trans sq
    have pair := facts r rp rd
    exact pair.2.1 ((hs r).mpr ⟨rp,pair.1,by simpa only [pow_two] using sq.trans small⟩)
  · intro c cp cn diff
    apply Nat.coprime_of_dvd
    intro r rp rd rc
    have pair := facts r rp rd
    have sq := collision h bp bn cp cn diff rp pair.1 (by simpa only [Nat.add_comm] using src _ rd)
      (by simpa only [Nat.add_comm] using rc)
    exact pair.2.1 ((hs r).mpr ⟨rp,pair.1,sq⟩)

/-- The order test makes the cofactor disjoint from the repeated support. -/
theorem isolated_component {n b s : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (pos : 1≤ s)
    (de : 2^s∣ n.factorization b) (avoid : ∀r∈S,¬2^(s+1)∣ r-1) :
    let C := oddComponent n b
    C∣ n ∧ Squarefree C ∧
    (∀r : ℕ,r.Prime → r∣ C → r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1) ∧
    (∀c : ℕ,c.Prime → c∣ n → b≠c → C.Coprime (c^n.factorization c+1)) :=
  isolated_off h hs bp b2 bn pos de fun r hr rd =>
    avoid r hr (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de rd)

/-- Order above 2^18 is disjoint from each member of a three-prime kernel:
the Fermat factors have v₂(r−1)=9 and the third prime is at most 500000. -/
theorem three_order_avoid {n z s : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (sh : S=insert z core) (zh : z≤500000) (hi : 18≤ s) : ∀r∈S,¬2^(s+1)∣ r-1 := by
  intro r hr dv
  have order : 2^19∣ r-1 := (pow_dvd_pow 2 (by omega : 19≤ s+1)).trans dv
  obtain ⟨rp,_,_⟩ := (hs r).mp hr
  have lb := rp.two_le
  rw [sh,mem_insert] at hr
  rcases hr with rfl|other
  · have cmp := Nat.le_of_dvd (by omega : 0< r-1) order
    norm_num at cmp
    omega
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact (by decide : ¬2^19∣ _-1) order

end OMA.Large128.With16381.Uniform

end

section

/- Exact ordinary prime orders for every divisor of the odd multiplier of
an isolated component, from squarefreeness and the cyclotomic polynomial. -/
namespace OMA.Large128.With16381.Uniform
open Finset Polynomial

/-- At every odd prime which divides both the exponent and the successor, a
second copy divides the successor. -/
theorem odd_square_of_common_exponent {r b e : ℕ} (rp : r.Prime) (r2 : r≠2)
    (re : r∣ e) (rd : r∣ b^e+1) : r^2∣ b^e+1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,eq⟩ := re
  have ek : e=k*r := eq.trans (Nat.mul_comm _ _)
  have short : r∣ b^k+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    rw [ek,pow_mul] at zero
    push_cast at zero
    rw [ZMod.pow_card] at zero
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact zero
  have hx : ¬r∣ b^k := fun dv => rp.not_dvd_one (by simpa using Nat.dvd_sub short dv)
  have val := padicValNat.pow_add_pow (p:=r) (x:=b^k) (y:=1) (rp.odd_of_ne_two r2)
    short hx (rp.odd_of_ne_two r2)
  rw [one_pow,←pow_mul,←ek,padicValNat_self] at val
  have pos := (padicValNat_dvd_iff_le (p:=r) (a:=b^k+1) (by positivity)).mp
    (by simpa using short : r^1∣ b^k+1)
  exact (padicValNat_dvd_iff_le (p:=r) (a:=b^e+1) (by positivity)).mpr (by omega)

/-- Once the odd cofactor is squarefree, its primes cannot divide the exponent. -/
theorem coprime_exponent {b e C : ℕ} (odd : ¬2∣ C) (comp : b^e+1=2*C)
    (sq : Squarefree C) : C.Coprime e := by
  apply Nat.coprime_of_dvd
  intro r rp rc re
  have r2 : r≠2 := fun eq => odd (eq ▸ rc)
  have rd : r∣ b^e+1 := comp ▸ rc.trans (dvd_mul_left _ _)
  have high := odd_square_of_common_exponent rp r2 re rd
  rw [comp] at high
  have cop := ((Nat.prime_two.coprime_iff_not_dvd.mpr fun dv =>
    r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp dv).symm)).symm
  have rc2 := (cop.pow_left 2).dvd_of_dvd_mul_left high
  exact (Nat.squarefree_iff_prime_squarefree.mp sq _ rp) (by simpa only [pow_two] using rc2)

/-- Phi_(2k)(b) divides b^k+1 over the naturals after taking its absolute value. -/
private theorem cyclotomic_plus {b k : ℕ} (hk : 0< k) (hb : 2≤ b) :
    ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs ∣ b^k+1 := by
  have proper : k∈(2*k).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have poly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := map_dvd (evalRingHom (b:ℤ)) poly
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_sub,eval_one] at val
  have twice : (b:ℤ)^(2*k)-1=((b:ℤ)^k-1)*((b:ℤ)^k+1) := by
    rw [Nat.mul_comm,pow_mul]; ring
  rw [twice] at val
  have lb : (1:ℤ)<(b:ℤ)^k := one_lt_pow₀ (by exact_mod_cast (by omega : 1< b)) hk.ne'
  have dvd := (mul_dvd_mul_iff_left (by omega : (b:ℤ)^k-1≠0)).mp val
  have av := Int.natAbs_dvd_natAbs.mpr dvd
  simpa only [←Nat.cast_pow,←Nat.cast_add_one,Int.natAbs_natCast] using av

/-- Every valid subexponent yields its own prime of exact order 2k. -/
theorem exact_order_at_divisor {b e C k : ℕ} (hb : 4≤ b) (hk : 0< k) (div : k∣ e)
    (oddQuotient : Odd (e/k)) (comp : b^e+1=2*C) (odd : ¬2∣ C) (sq : Squarefree C) :
    ∃r : ℕ,r.Prime ∧ r∣ C ∧ orderOf (b:ZMod r)=2*k := by
  let v := ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs
  have gt : 2< v := (show 2≤ b-1 by omega).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*k) (by omega : b≠1))
  have powdiv : b^k+1∣ b^e+1 := by
    have pow1 := oddQuotient.nat_add_dvd_pow_add_pow (b^k) 1
    rwa [one_pow,←pow_mul,Nat.mul_div_cancel' div] at pow1
  have dv : v∣2*C := comp ▸ (cyclotomic_plus hk (by omega : 2≤ b)).trans powdiv
  have shared : ¬v.Coprime C := by
    intro cp
    have lim := Nat.le_of_dvd (by decide : 0<2) (cp.dvd_of_dvd_mul_right dv)
    omega
  obtain ⟨r,rp,rv,rc⟩ := Nat.Prime.not_coprime_iff_dvd.mp shared
  let _ : Fact r.Prime := ⟨rp⟩
  have prime_to := coprime_exponent odd comp sq
  have r2 : r≠2 := fun eq => odd (eq ▸ rc)
  have nr : ¬r∣2*k := by
    intro dv'
    rcases rp.dvd_mul.mp dv' with d2|dk
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d2)
    · exact (Nat.coprime_iff_gcd_eq_one.mp prime_to ▸
        Nat.dvd_gcd rc (dk.trans div) : r∣1) |> rp.not_dvd_one
  let _ : NeZero ((2*k:ℕ):ZMod r) := NeZero.of_not_dvd (ZMod r) nr
  have root : IsRoot (cyclotomic (2*k) (ZMod r)) (b:ZMod r) := by
    have id : (Int.castRingHom (ZMod r)) (b:ℤ)=(b:ZMod r) := by simp
    rw [IsRoot.def,←map_cyclotomic_int (2*k) (ZMod r),eval_map,←id,eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast rv)
  exact ⟨r,rp,rc,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

end OMA.Large128.With16381.Uniform

end

section

/- Each divisor of the odd part of an isolated exponent requires a different
ordinary prime. The ten fixed prime powers use 44 units of the binary valuation. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

def slots (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.erase 2 \ (S∪With16381.fixed)

theorem slots_budget {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (known : ∀p∈With16381.fixed,p∣ n) :
    (slots n S).card+S.card+44≤ padicValNat 2 n+1 := by
  let f := fun p : ℕ => 1+p^n.factorization p
  let F:=With16381.fixed
  let T:=slots n S
  have cert : ∀p∈F,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [F,With16381.fixed,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have incF : F⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(cert p hp).1,known p hp,h.2.ne'⟩
  have incS : S⊆n.primeFactors := by
    intro p hp
    obtain ⟨pp,_,sq⟩ := (hs p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans sq,h.2.ne'⟩
  have incT : T⊆n.primeFactors := (sdiff_subset).trans (erase_subset _ _)
  have fcap : 2^44∣∏p∈F,f p := by
    have equal : ∏p∈F,f p=∏p∈F,(1+p) := by
      refine prod_congr rfl ?_
      intro p hp
      obtain ⟨pp,p2,pl⟩ := cert p hp
      simp only [f,small_exponent h hs floor pp p2 (known p hp) pl,pow_one]
    rw [equal]
    decide +kernel
  have evenCap (A : Finset ℕ) (pt : ∀p∈A,p.Prime ∧ p≠2) : 2^A.card∣∏p∈A,f p := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨pp,nt⟩ := pt p hp
    simpa only [f,Nat.add_comm,←even_iff_two_dvd] using ((pp.odd_of_ne_two nt).pow (n:=n.factorization p)).add_one
  have sCap := evenCap S fun p hp => ⟨((hs p).mp hp).1,((hs p).mp hp).2.1⟩
  have tCap := evenCap T fun p hp => ⟨Nat.prime_of_mem_primeFactors (incT hp),(mem_erase.mp (mem_sdiff.mp hp).1).1⟩
  have sf : Disjoint S F := disjoint_left.mpr fun p hp hf => (not_lt_of_ge (floor p hp)) (cert p hf).2.2
  have tf : Disjoint T (S∪F) := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
  have all := (prod_dvd_prod_of_subset _ _ f (union_subset incT (union_subset incS incF)))
  have combos : 2^(T.card+S.card+44)∣∏p∈T∪(S∪F),f p := by
    rw [prod_union tf,prod_union sf,pow_add,pow_add,mul_assoc]
    exact mul_dvd_mul tCap (mul_dvd_mul sCap fcap)
  have total := combos.trans all
  have ident : (∏p∈n.primeFactors,f p)=2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  rw [ident] at total
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cap := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide : 2≠0) h.2.ne')).mp total
  rwa [padicValNat.mul (by decide) h.2.ne',padicValNat_self,Nat.add_comm 1] at cap

/-- An exact order for every divisor supplies an injection into the prime
factors of the component. -/
theorem divisor_count {b e C u s : ℕ} (hb : 4≤ b) (oddU : Odd u) (phase : e=2^s*u)
    (comp : b^e+1=2*C) (odd : ¬2∣ C) (sq : Squarefree C) :
    u.divisors.card≤ C.primeFactors.card := by
  classical
  have wz : ∀d∈u.divisors,∃r∈C.primeFactors,orderOf (b:ZMod r)=2*(2^s*d) := by
    intro d hd
    obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hd
    obtain ⟨v,hv⟩ := dv
    have dp := Nat.pos_of_mem_divisors hd
    have vo := (Nat.odd_mul.mp (hv ▸ oddU : Odd (d*v))).2
    have eu : e=(2^s*d)*v := by rw [phase,hv,Nat.mul_assoc]
    have kp : 0<2^s*d := by positivity
    obtain ⟨r,rp,rd,order⟩ := exact_order_at_divisor hb kp (show (2^s*d)∣ e from ⟨v,eu⟩)
      (by simpa only [eu,Nat.mul_div_cancel_left _ kp] using vo) comp odd sq
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rd,sq.ne_zero⟩,order⟩
  let choose (d : ℕ) := if hd : d∈u.divisors then (wz d hd).choose else 0
  have good (d : ℕ) (hd : d∈u.divisors) : choose d∈C.primeFactors ∧
      orderOf (b:ZMod (choose d))=2*(2^s*d) := by
    have eq : choose d=(wz d hd).choose := dif_pos hd
    rw [eq]
    exact (wz d hd).choose_spec
  exact card_le_card_of_injOn choose (fun d hd => (good d hd).1) fun d hd f hf eq => by
    have v1 := (good d hd).2
    have v2 := (good f hf).2
    rw [eq] at v1
    have h := Nat.mul_left_cancel (by decide : 0<2) (v1.symm.trans v2)
    exact Nat.mul_left_cancel (by positivity : 0<2^s) h

end OMA.Large128.With16381.Uniform

end

section

/- All isolated repeated components share the same finite budget of
ordinary prime divisors, with explicit loss from the ten fixed primes. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

def oddIndex (n b : ℕ) := n.factorization b/2^(valuation n b)

theorem index_parts {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime) (bn : b∣ n) :
    Odd (oddIndex n b) ∧ n.factorization b=2^(valuation n b)*oddIndex n b := by
  have pos := bp.factorization_pos_of_dvd h.2.ne' bn
  have nd := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have id := Nat.ordProj_mul_ordCompl_eq_self (n.factorization b) 2
  unfold oddIndex
  simp only [valuation,←Nat.factorization_def _ Nat.prime_two]
  exact ⟨Nat.odd_iff.mpr (by omega),id.symm⟩

/-- No prime of the three-member kernel is 1 modulo 2^17.
The three positive possibilities below 500001 are all composite. -/
theorem three_order_avoid16 {n z s : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (sh : S=insert z core) (zh : z≤500000) (hi : 16≤ s) : ∀r∈S,¬2^(s+1)∣ r-1 := by
  intro r hr dv
  have order : 131072∣ r-1 := (pow_dvd_pow 2 (by omega : 17≤ s+1)).trans dv
  obtain ⟨rp,_,_⟩ := (hs r).mp hr
  have lb := rp.two_le
  rw [sh,mem_insert] at hr
  rcases hr with rfl|other
  · obtain ⟨k,hk⟩ := order
    have test : ∀k : Fin 4,¬Nat.Prime (131072*k.val+1) := by
      intro j; fin_cases j <;> norm_num
    have fam : ¬Nat.Prime (131072*k+1) := test ⟨k,by omega⟩
    exact fam ((show r=131072*k+1 by omega) ▸ rp)
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact (by decide : ¬131072∣ _-1) order

/-- The whole prime set of a high component lies in the unspent ordinary
support. Every divisor of the exponent's odd part needs a different member. -/
theorem isolated_slots_off {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (bS : b∈S) (hi : 2≤ valuation n b)
    (avoid : ∀r∈S,¬r∣ b^n.factorization b+1) :
    let C:=oddComponent n b
    (oddIndex n b).divisors.card≤ C.primeFactors.card ∧ C.primeFactors⊆slots n S ∧
    ∀c : ℕ,c.Prime → c≠2 → c∣ n → b≠c → Disjoint C.primeFactors (oddComponent n c).primeFactors := by
  dsimp only
  obtain ⟨bp,b2,bsq⟩ := (hs b).mp bS
  have bn : b∣ n := (dvd_pow_self b (by decide : 2≠0)).trans bsq
  obtain ⟨odd,eq⟩ := index_parts h bp bn
  have de : 2^valuation n b∣ n.factorization b := ⟨_,eq⟩
  obtain ⟨cn,sq,facts,cop⟩ := isolated_off h hs bp b2 bn (by omega) de avoid
  have eb := (bp.odd_of_ne_two b2).pow (n:=n.factorization b)
  have he := even_iff_two_dvd.mp eb.add_one
  have halves : b^n.factorization b+1=2*oddComponent n b := by unfold oddComponent; omega
  have notwo : ¬2∣ oddComponent n b := by
    intro hit
    have nums := facts 2 Nat.prime_two hit
    have bad : 2∣1 := (show 2∣2^(valuation n b+1) by exact dvd_pow_self 2 (by omega)).trans nums.2.2
    exact (by decide : ¬2∣1) bad
  refine ⟨divisor_count (by have := floor _ bS; omega) odd eq halves notwo sq,?_,?_⟩
  · intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨off,_,ord⟩ := facts r rp rd
    have two : r≠2 := fun eq => notwo (eq ▸ rd)
    have dv : 8∣ r-1 := (pow_dvd_pow 2 (by omega : 3≤ valuation n b+1)).trans ord
    have avoidFixed : ∀v∈With16381.fixed,¬8∣ v-1 := by decide +kernel
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨two,Nat.mem_primeFactors.mpr ⟨rp,rd.trans cn,h.2.ne'⟩⟩,
      fun hz => (mem_union.mp hz).elim off fun hf => avoidFixed r hf dv⟩
  · intro c cp c2 cd diff
    have dd := even_iff_two_dvd.mp ((cp.odd_of_ne_two c2).pow (n:=n.factorization c)).add_one
    have coDiv : oddComponent n c∣ c^n.factorization c+1 := by
      unfold oddComponent
      exact Nat.div_dvd_of_dvd dd
    exact (Nat.Coprime.of_dvd_right coDiv (cop c cp cd diff)).disjoint_primeFactors

/-- A sufficient index test for isolation of every root. -/
theorem isolated_slots {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (bS : b∈S) (hi : 2≤ valuation n b)
    (avoid : ∀r∈S,¬2^(valuation n b+1)∣ r-1) :
    let C:=oddComponent n b
    (oddIndex n b).divisors.card≤ C.primeFactors.card ∧ C.primeFactors⊆slots n S ∧
    ∀c : ℕ,c.Prime → c≠2 → c∣ n → b≠c → Disjoint C.primeFactors (oddComponent n c).primeFactors := by
  obtain ⟨bp,b2,sq⟩ := (hs b).mp bS
  have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
  have de : 2^valuation n b∣n.factorization b := ⟨_,(index_parts h bp bn).2⟩
  exact isolated_slots_off h hs floor bS hi fun r hr rd =>
    avoid r hr (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de rd)

end OMA.Large128.With16381.Uniform

end

section

/- An allocation bound for all isolated odd prime-power components. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

theorem family_budget {n : ℕ} {S B : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (fixed : ∀q∈With16381.fixed,q∣ n) (inc : B⊆S)
    (hi : ∀b∈B,2≤ valuation n b) (avoid : ∀b∈B,∀r∈S,¬r∣ b^n.factorization b+1) :
    (∑b∈B,(oddIndex n b).divisors.card)+S.card+44 ≤ padicValNat 2 n+1 := by
  classical
  let A := fun b => (oddComponent n b).primeFactors
  have facts (b : ℕ) (hb : b∈B) := isolated_slots_off h hs floor (inc hb) (hi b hb) (avoid b hb)
  have disjoint : (B : Set ℕ).PairwiseDisjoint A := by
    intro b hb c hc ne
    obtain ⟨cp,c2,sq⟩ := (hs c).mp (inc hc)
    exact (facts b hb).2.2 c cp c2 ((dvd_pow_self c (by decide : 2≠0)).trans sq) ne
  have subset : B.biUnion A⊆slots n S := by
    intro r hr
    obtain ⟨b,hb,hr⟩ := mem_biUnion.mp hr
    exact (facts b hb).2.1 hr
  have sum := sum_le_sum (s:=B) fun b hb => (facts b hb).1
  have eq := card_biUnion disjoint
  have sub := card_le_card subset
  have cap := slots_budget h hs floor fixed
  change (∑b∈B,(oddIndex n b).divisors.card)≤∑b∈B,(A b).card at sum
  omega

/-- In an exact three-prime kernel the congruences force every exponent
divisible by 65536 into the common bound, without an order assumption. -/
theorem three_family_budget {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (fixed : ∀q∈With16381.fixed,q∣ n)
    (card : S.card=3) (zh : z≤500000) (sh : S=insert z core) :
    let B:=S.filter fun b => 16≤ valuation n b
    (∑b∈B,(oddIndex n b).divisors.card)+46≤ padicValNat 2 n := by
  dsimp only
  let B:=S.filter fun b => 16≤ valuation n b
  have cond (b : ℕ) (hb : b∈B) : ∀r∈S,¬r∣ b^n.factorization b+1 := by
    obtain ⟨mem,hi⟩ := mem_filter.mp hb
    obtain ⟨bp,_,sq⟩ := (hs b).mp mem
    have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
    have de : 2^valuation n b∣ n.factorization b := ⟨_,(index_parts h bp bn).2⟩
    intro r hr hit
    exact three_order_avoid16 hs sh zh hi r hr
      (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de hit)
  have cap := family_budget h hs floor fixed (filter_subset _ S : B⊆S)
    (fun b hb => (by have := (mem_filter.mp hb).2; omega)) cond
  omega

end OMA.Large128.With16381.Uniform

end

section

/- The second known Fermat factor can share its full successor with the
three-prime kernel only at explicit residues of its exponent. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128Pow

structure ResidueRow where
  prime : ℕ
  period : ℕ
  residue : ℕ
deriving DecidableEq

def qResidues : Finset ResidueRow := [⟨65537,16,8⟩, ⟨114689,14,7⟩, ⟨147457,36,18⟩, ⟨163841,40,20⟩, ⟨188417,46,23⟩, ⟨286721,70,35⟩, ⟨319489,78,39⟩, ⟨417793,6,3⟩].toFinset

def qExceptions (x : ℕ) : Finset ℕ :=
  (qResidues.filter fun w => x%w.period=w.residue).image ResidueRow.prime

private def possible : Finset ℕ := {40961,65537,114689,147457,163841,188417,270337,286721,319489,417793}
private def period : ℕ → ℕ
  | 40961 => 5
  | 65537 => 16
  | 114689 => 14
  | 147457 => 36
  | 163841 => 40
  | 188417 => 46
  | 270337 => 33
  | 286721 => 70
  | 319489 => 78
  | 417793 => 6
  | _ => 1

private def qPow (r i : ℕ) : ℕ := modPow r (modPow r Q 13 4096) 7 i

set_option maxRecDepth 4096 in
private theorem possible_of_large {r : ℕ} (rp : r.Prime) (lo : 25000≤ r)
    (hi : r≤500000) (ord : 8192∣ r-1) : r∈possible := by
  obtain ⟨k,hk⟩ := ord
  have equal : r=8192*k+1 := by omega
  have bounds : k<62 := by omega
  have cert : ∀j : Fin 62,4≤ j.val → (8192*j.val+1∈possible ∨
    ∃d∈({3,5,7,11,13,17,19,41,43,53,71,79,97,149,277,353,509}:Finset ℕ),1< d ∧ d<8192*j.val+1 ∧ d∣8192*j.val+1) := by decide +kernel
  obtain inc|⟨d,_,d1,high,dv⟩ := cert ⟨k,bounds⟩ (by change 4≤ k; omega)
  · exact equal ▸ inc
  · change d<8192*k+1 at high
    change d∣8192*k+1 at dv
    have de := (Nat.dvd_prime rp).mp (equal ▸ dv)
    omega

set_option maxRecDepth 4096 in
private theorem residue_certificate (r : ℕ) (pr : r∈possible) :
    0< period r ∧ period r<128 ∧ qPow r (period r)=1 ∧
    ∀i : Fin (period r),(qPow r i.val+1)%r=0 → r∈qExceptions i.val := by
  simp only [possible,mem_insert,mem_singleton] at pr
  rcases pr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem zmod_power {r i : ℕ} (rp : r.Prime) (bound : i<128) :
    (qPow r i:ZMod r) = (Q:ZMod r)^(4096*i) := by
  have a := modPow_correct r Q 13 4096 rp.pos (by decide)
  have b := modPow_correct r (modPow r Q 13 4096) 7 i rp.pos (by simpa using bound)
  rw [qPow,b,ZMod.natCast_mod,Nat.cast_pow,a,ZMod.natCast_mod,Nat.cast_pow,pow_mul]

private theorem residue_of_divides {r x : ℕ} (rp : r.Prime) (pr : r∈possible)
    (rd : r∣ Q^(4096*x)+1) : r∈qExceptions x := by
  obtain ⟨pos,bound,per,go⟩ := residue_certificate _ pr
  let g : ZMod r := (Q:ZMod r)^4096
  have periodic : g^(period r)=1 := by
    rw [←pow_mul (Q:ZMod r),←zmod_power rp bound,per,Nat.cast_one]
  have reduce : g^x=g^(x%(period r)) := by
    calc
      g^x=g^(x%(period r)+(period r)*(x/(period r))) := by rw [Nat.mod_add_div]
      _=_ := by rw [pow_add,pow_mul,periodic,one_pow,mul_one]
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at zero
  rw [pow_mul] at zero
  change g^x+1=0 at zero
  rw [reduce] at zero
  have cut : x%period r< period r := Nat.mod_lt _ pos
  have modzero : (qPow r (x%period r)+1)%r=0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,zmod_power rp (cut.trans bound),pow_mul]
    exact zero
  obtain ⟨row,hr,eq⟩ := mem_image.mp (go ⟨_,cut⟩ modzero)
  obtain ⟨hr,slot⟩ := mem_filter.mp hr
  have consistent : ∀w∈qResidues,period w.prime=w.period := by decide +kernel
  refine mem_image.mpr ⟨row,mem_filter.mpr ⟨hr,?_⟩,eq⟩
  have head : period r=row.period := eq ▸ consistent _ hr
  change (x%period r)%row.period=row.residue at slot
  simpa only [head,Nat.mod_mod] using slot

/-- At any exponent divisible by 4096, the only possible repeated divisor
of the full Q component is the third prime z, in the selected residue row. -/
theorem q_residual {n z r : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (sh : S=insert z core) (zh : z≤500000) (mul : 4096∣ n.factorization Q)
    (inside : r∈S) (rd : r∣ Q^n.factorization Q+1) :
    r=z ∧ z∈qExceptions (n.factorization Q/4096) := by
  obtain ⟨rp,nt,_⟩ := (hs r).mp inside
  have ord := component_order (s:=12) rp nt mul rd
  have low := floor r inside
  rw [sh,mem_insert] at inside
  rcases inside with rfl|other
  · have pr := possible_of_large rp low zh ord
    obtain ⟨x,hx⟩ := mul
    rw [hx,Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨rfl,residue_of_divides rp pr (hx ▸ rd)⟩
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact False.elim ((by decide : ¬8192∣ _-1) ord)

theorem q_disjoint {n z : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (sh : S=insert z core) (zh : z≤500000) (mul : 4096∣ n.factorization Q)
    (miss : z∉qExceptions (n.factorization Q/4096)) : ∀r∈S,¬r∣ Q^n.factorization Q+1 :=
  fun _ hr rd => miss (q_residual hs floor sh zh mul hr rd).2

end OMA.Large128.With16381.Uniform

end

section

/- Only seven possible third repeated primes can interfere with the
second Fermat component; a short successor chain excludes the eighth row. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128Pow

private theorem residuePrime1123 : Nat.Prime 1123 := by norm_num

private theorem residuePrime4493 : Nat.Prime 4493 := by norm_num

private theorem residuePrime3533438977 : Nat.Prime 3533438977 := by
  apply OMA.Large128Lucas.certify 3533438977 5 32 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493]:List ℕ),d=2 ∨ d=3 ∨ d=4493 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact residuePrime4493
  · decide +kernel

private theorem residuePrime1766719489 : Nat.Prime 1766719489 := by
  apply OMA.Large128Lucas.certify 1766719489 11 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493]:List ℕ),d=2 ∨ d=3 ∨ d=4493 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact residuePrime4493
  · decide +kernel

private theorem simple_next {n b r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (out : b∉S)
    (rp : r.Prime) (r2 : r≠2) (edge : r∣ b+1) : r∣ n := by
  have pos := bp.factorization_pos_of_dvd h.2.ne' bn
  have notwo : ¬2≤ n.factorization b := fun e => out
    ((hs b).mpr ⟨bp,b2,(bp.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩)
  have one : n.factorization b=1 := by omega
  exact divides_component h bp bn rp r2 (by simpa only [one,pow_one] using edge)

theorem q_no_eighth_residue {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (sh : S=insert z core) (zh : z≤500000) (qS : Q∈S)
    (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q) : n.factorization Q/4096%16≠8 := by
  obtain ⟨x,hx⟩ := mul
  rw [hx,Nat.mul_div_cancel_left _ (by decide)]
  intro residue
  have ox : Odd (x/8) := Nat.odd_iff.mpr (by omega)
  have te : n.factorization Q=32768*(x/8) := by omega
  have seed : 3533438977∣ Q^32768+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have ev := modPow_correct 3533438977 Q 16 32768 (by decide) (by decide)
    rw [←Nat.mod_add_mod,←ev]
    decide +kernel
  have big := ox.nat_add_dvd_pow_add_pow (Q^32768) 1
  rw [one_pow,←pow_mul,←te] at big
  obtain ⟨qp,_,qs⟩ := (hs Q).mp qS
  have qn := (dvd_pow_self Q (by decide : 2≠0)).trans qs
  have top := divides_component h qp qn residuePrime3533438977 (by decide) (seed.trans big)
  have off (r : ℕ) (large : 500000< r) (other : r∉core) : r∉S := by
    rw [sh,mem_insert]
    exact fun hit => hit.elim (fun eq => (not_lt_of_ge zh) (eq ▸ large)) other
  have mid := simple_next h hs residuePrime3533438977 (by decide) top (off _ (by decide) (by decide))
    residuePrime1766719489 (by decide) (by decide)
  exact no53 (simple_next h hs residuePrime1766719489 (by decide) mid (off _ (by decide) (by decide))
    (by decide : Nat.Prime 53) (by decide) (by decide))

def qSeven : Finset ℕ := {114689,147457,163841,188417,286721,319489,417793}

theorem q_only_seven {n z r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (sh : S=insert z core) (zh : z≤500000)
    (qS : Q∈S) (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q)
    (inside : r∈S) (rd : r∣ Q^n.factorization Q+1) :
    r=z ∧ z∈qSeven ∧ z∈qExceptions (n.factorization Q/4096) := by
  obtain ⟨eq,inc⟩ := q_residual hs floor sh zh mul inside rd
  obtain ⟨w,hit,wz⟩ := mem_image.mp inc
  obtain ⟨hw,test⟩ := mem_filter.mp hit
  have check : ∀a∈qResidues,a.prime∈qSeven ∨ (a.period=16 ∧ a.residue=8) := by decide +kernel
  rcases check w hw with yes|⟨pp,yy⟩
  · exact ⟨eq,wz ▸ yes,inc⟩
  · exact False.elim (q_no_eighth_residue h hs sh zh qS no53 mul (by simpa only [pp,yy] using test))

theorem q_seven_slots {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (sh : S=insert z core) (zh : z≤500000)
    (qS : Q∈S) (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q)
    (qval : 12≤ valuation n Q) (outside : z∉qSeven ∨ z∉qExceptions (n.factorization Q/4096)) :
    (oddIndex n Q).divisors.card ≤ (oddComponent n Q).primeFactors.card ∧
    (oddComponent n Q).primeFactors⊆slots n S := by
  have off (r : ℕ) (hr : r∈S) (rd : r∣ Q^n.factorization Q+1) : False := by
    have v := q_only_seven h hs floor sh zh qS no53 mul hr rd
    exact outside.elim (fun ne => ne v.2.1) (fun ne => ne v.2.2)
  obtain ⟨rank,sub,_⟩ := isolated_slots_off h hs floor qS (by omega) off
  exact ⟨rank,sub⟩

end OMA.Large128.With16381.Uniform

end

section

/- Positive odd prime powers and their ordered dyadic successor runs in
a unitary-perfect number. The run estimates and modular state argument
adapt the earlier 257 binary-component proof; the first modulus is now a
prime factor of a full component, and its size bound comes from the total
binary valuation of all successors. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {f D n : ℕ} {p b k : ℕ→ℕ}
    (first : f.Prime) (oddFirst : 2 < f) (firstD : f∣ p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬f ∣ p i) :
    n+1 ≤ (D+1)*f := by
  let : Fact f.Prime := ⟨first⟩
  have nonzero : (2 : ZMod f)≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 f).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod f)=p (j+1)) :
      b i=b j ∧ (p i : ZMod f)=p j := by
    have same : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 same
    have h1 : (2 : ZMod f)^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod f)^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod f)=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod f)=0 := by rw [←hc]; exact (ZMod.natCast_eq_zero_iff _ _).mpr firstD
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod f :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod f => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod f)=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count



theorem bounded_path_length {K B n : ℕ} {p b k : ℕ→ℕ}
    (valid : ∀i≤ n,Odd (p i) ∧ 2< p i)
    (separate : ∀i,0< i → i≤ n → (p 0).Coprime (p i))
    (odd' : ∀i≤ n,Odd (b i)) (cap : ∀i≤ n,b i≤ B)
    (pos : ∀i< n,0< k i)
    (err : ∀i< n,2^(k i)*b i=K+b (i+1))
    (step : ∀i< n,2^(k i)*p i=p (i+1)+1) :
    n ≤ (K+1)*p 0+B := by
  classical
  have short (m : ℕ) (mn : m≤ n) (all : ∀i≤ m,b i≤ K) : m+1≤(K+1)*p 0 :=
    by
      let f := (p 0).minFac
      obtain ⟨odd,large⟩ := valid 0 (by omega)
      have fp := Nat.minFac_prime (by omega : p 0≠1)
      have fd : f∣ p 0 := Nat.minFac_dvd _
      have f2 : f≠2 := by
        intro hit
        have bad : 2∣ p 0 := hit ▸ fd
        obtain ⟨v,hv⟩ := odd
        omega
      have floor : 2< f := by have t : 2≤ f := fp.two_le; omega
      have stop := path_length fp floor fd (fun i hi => ⟨odd' i (by omega),all i hi⟩)
        (fun i hi => err i (by omega)) (fun i hi => step i (by omega))
        (fun i hi him fi => Nat.not_coprime_of_dvd_of_dvd fp.one_lt fd fi (separate i hi (by omega)))
      exact stop.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) fd))
  by_cases all : ∀i≤ n,b i≤ K
  · have := short n le_rfl all
    omega
  push Not at all
  let s := Nat.find all
  obtain ⟨sn,ex⟩ : s≤ n ∧ K< b s := Nat.find_spec all
  have start : s≤(K+1)*p 0 := by
    by_cases z : s=0
    · omega
    have old := short (s-1) (by omega) (fun i hi => by
      have no := Nat.find_min all (show i< s by omega)
      omega)
    omega
  have rise (i : ℕ) (hi : s+i≤ n) : b s+i≤ b (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have si : s+i< n := by omega
      have pw : 2≤(2:ℕ)^(k (s+i)) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (pos _ si)
      have mul := Nat.mul_le_mul_right (b (s+i)) pw
      have recurrence := err _ si
      rw [←Nat.add_assoc s i 1]
      omega
  have endcap := cap n le_rfl
  have total := rise (n-s) (by omega)
  rw [Nat.add_sub_of_le sn] at total
  omega

structure Run where
  n : ℕ
  p : ℕ → ℕ
  k : ℕ → ℕ
  mono : StrictMono p
  valid : ∀i≤ n,Odd (p i) ∧ 2< p i
  step : ∀i< n,2^(k i)*p i=p (i+1)+1

namespace Run

theorem kpos (r : Run) {i : ℕ} (hi : i< r.n) : 0< r.k i := by
  have grow := r.mono (Nat.lt_add_one i)
  have e := r.step i hi
  by_contra! z
  simp [show r.k i=0 by omega] at e
  omega

theorem two_le (r : Run) (i : ℕ) : 2≤ r.p i :=
  (Nat.le_of_lt (r.valid 0 (Nat.zero_le _)).2).trans (r.mono.monotone (Nat.zero_le i))

theorem doubled (r : Run) {i : ℕ} (hi : i< r.n) : 2*r.p i≤ r.p (i+1)+1 := by
  rw [←r.step i hi]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (r.kpos hi))

def invPart (r : Run) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => (r.p i : ℚ)/(r.p i+1) * invPart r (i+1) t

def inv (r : Run) : ℚ := r.invPart 0 (r.n+1)

theorem inv_interval (r : Run) (i t : ℕ) :
    0< r.invPart i t ∧ r.invPart i t≤1 := by
  induction t generalizing i with
  | zero => simp [invPart]
  | succ t ih =>
    have ppos : (0:ℚ)< r.p i := by exact_mod_cast (show 0< r.p i by have := r.two_le i; omega)
    have qpos : (0:ℚ)< r.p i+1 := by positivity
    have z := ih (i+1)
    exact ⟨mul_pos (div_pos ppos qpos) z.1, (mul_le_mul_of_nonneg_left z.2
      (div_nonneg ppos.le qpos.le)).trans (by simpa using (div_le_one qpos).mpr (by linarith : (r.p i : ℚ)≤ r.p i+1))⟩

theorem inv_floor (r : Run) (i t : ℕ) (endp : i+t≤ r.n+1) :
    ((r.p i:ℚ)-1)/(r.p i+1) ≤ r.invPart i t := by
  have non (j : ℕ) : (0:ℚ)< r.p j := by
    have := r.two_le j
    exact_mod_cast (show 0< r.p j by omega)
  induction t generalizing i with
  | zero =>
    change _ ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith
  | succ t ih =>
    cases t with
    | zero =>
      simp only [invPart,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    | succ t =>
      have h := ih (i+1) (by omega)
      change _ ≤ (r.p i:ℚ)/(r.p i+1)*r.invPart (i+1) (t+1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      have edge : (2:ℚ)*r.p i≤ r.p (i+1)+1 := by exact_mod_cast r.doubled (show i< r.n by omega)
      have p1 : (0:ℚ)< r.p i+1 := by positivity
      have p2 : (0:ℚ)< r.p (i+1)+1 := by positivity
      rw [←mul_div_assoc]
      apply (le_div_iff₀ p2).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p1.le
      nlinarith only [edge]

end Run


open Finset

namespace Run

theorem inv_split (r : Run) (s i t : ℕ) :
    r.invPart s (i+t)=r.invPart s i * r.invPart (s+i) t := by
  induction i generalizing s with
  | zero => simp [invPart]
  | succ i ih =>
    rw [Nat.succ_add,invPart,invPart,ih]
    have z : s+1+i=s+(i+1) := by omega
    rw [z,mul_assoc]

def bits (r : Run) (i : ℕ) : ℕ := ∑t∈Finset.range i,r.k t

theorem inv_prefix (r : Run) (i : ℕ) (hi : i≤ r.n) :
    r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i))=r.p i := by
  induction i with
  | zero =>
    simp [invPart,bits,show (r.p 0:ℚ)+1≠0 by positivity]
  | succ i ih =>
    have old := ih (by omega)
    have e : (2:ℚ)^(r.k i)*r.p i=r.p (i+1)+1 := by exact_mod_cast r.step i (show i< r.n by omega)
    have b : r.bits (i+1)=r.bits i+r.k i := Finset.sum_range_succ _ _
    rw [r.inv_split 0 (i+1) 1,Nat.zero_add]
    rw [show r.invPart (i+1) 1=(r.p (i+1):ℚ)/(r.p (i+1)+1) by simp [invPart],b,pow_add]
    calc
      _ = (r.p (i+1)/(r.p (i+1)+1):ℚ)*
        ((2:ℚ)^(r.k i)*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))) := by ring
      _ = _ := by rw [old,e,div_mul_cancel₀ _ (by positivity)]

theorem defect (r : Run) (i t m : ℕ) (hm : m≤ r.p i) (endp : i+t≤ r.n+1) :
    1-r.invPart i t ≤ 2/((m:ℚ)+1) := by
  have fl := r.inv_floor i t endp
  have den : (0:ℚ)<(r.p i:ℚ)+1 := by positivity
  have dn : (0:ℚ)<(m:ℚ)+1 := by positivity
  have d : (m:ℚ)≤ r.p i := by exact_mod_cast hm
  have e : 1-((r.p i:ℚ)-1)/(r.p i+1)=2/((r.p i:ℚ)+1) := by field_simp; ring
  calc
    _ ≤ 1-((r.p i:ℚ)-1)/(r.p i+1) := sub_le_sub_left fl _
    _ = _ := e
    _ ≤ _ := (div_le_div_iff₀ den dn).mpr (by linarith)

end Run

def invRuns : List Run → ℚ
  | [] => 1
  | r::rs => r.inv * invRuns rs

theorem invRuns_interval (rs : List Run) : 0 < invRuns rs ∧ invRuns rs≤1 := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have v := r.inv_interval 0 (r.n+1)
    exact ⟨mul_pos v.1 ih.1, (mul_le_mul_of_nonneg_left ih.2 v.1.le).trans (by simpa using v.2)⟩

/-- Uniform reciprocal deficit beyond an arbitrary cutoff for several
dyadic runs. The lengths of the individual runs may be arbitrarily large. -/
theorem runs_defect (rs : List Run) (m : ℕ) (floor : ∀r∈rs,m≤ r.p 0) :
    1-invRuns rs ≤ (2:ℚ)*rs.length/(m+1) := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have one := r.defect 0 (r.n+1) m (floor r (by simp)) (by omega)
    have rem := ih (fun t ht => floor t (by simp [ht]))
    have v := r.inv_interval 0 (r.n+1)
    have z := invRuns_interval rs
    change 1-r.inv≤ _ at one
    change _ ∧ r.inv≤1 at v
    have pair : 1-r.inv*invRuns rs ≤ (1-r.inv)+(1-invRuns rs) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr z.2)]
    calc
      _ ≤ (1-r.inv)+(1-invRuns rs) := pair
      _ ≤ _ := add_le_add one rem
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The first prime of a row at a large exponent is bounded in terms
of the fixed numerator and the number of successor runs. -/
theorem first_prime {K D a : ℕ} (r : Run) (rs : List Run)
    (Dp : 0< D) (big : 2*D<2^a) (floor : ∀s∈rs,r.p 0≤ s.p 0)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p 0+1 ≤ 4*K*(rs.length+1) := by
  let t : ℚ := (2:ℚ)^a
  have tp : 0< t := by dsimp [t]; positivity
  have dp : (0:ℚ)< D := by exact_mod_cast Dp
  have lg : 2*(D:ℚ)< t := by dsimp [t]; exact_mod_cast big
  have pos : (0:ℚ)< K := by
    by_contra! z
    have inv := (invRuns_interval (r::rs)).1
    change t*K*invRuns (r::rs)=(t+1)*D at balance
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le z) inv.le,balance,
      mul_nonneg tp.le dp.le,dp]
  have v := (invRuns_interval (r::rs)).2
  change t*K*invRuns (r::rs)=(t+1)*D at balance
  have dk : D< K := by
    by_contra! z
    have zd : (K:ℚ)≤ D := by exact_mod_cast z
    nlinarith only [balance, mul_le_mul_of_nonneg_left v (mul_nonneg tp.le pos.le),
      mul_le_mul_of_nonneg_left zd tp.le,dp]
  have gap : (D:ℚ)+1≤ K := by exact_mod_cast dk
  have loss := runs_defect (r::rs) (r.p 0) (by simpa using floor)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at loss
  have pp : (0:ℚ)< r.p 0+1 := by positivity
  have bound := (le_div_iff₀ pp).mp loss
  have err : t≤2*(t*K*(1-invRuns (r::rs))) := by
    nlinarith only [balance,lg,mul_le_mul_of_nonneg_left gap tp.le]
  have bound' := mul_le_mul_of_nonneg_left bound (show 0≤2*(t*K) by positivity)
  have h : t*(r.p 0+1) ≤ t*(4*(K:ℚ)*(rs.length+1)) := by
    nlinarith only [bound',mul_le_mul_of_nonneg_right err pp.le]
  exact_mod_cast (le_of_mul_le_mul_left h tp)

open Finset

namespace Run

def tailInv (r : Run) (rs : List Run) (i : ℕ) : ℚ :=
  r.invPart (i+1) (r.n-i)*invRuns rs

def coeff (r : Run) (D i : ℕ) : ℕ := D*(r.p 0+1)*2^(r.bits i)

theorem prefix_balance {a K D : ℕ} (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (bal : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    (2:ℚ)^a*(K*r.p i:ℕ)*r.tailInv rs i=((2:ℚ)^a+1)*r.coeff D i := by
  have f : i+1+(r.n-i)=r.n+1 := by omega
  have s := r.inv_split 0 (i+1) (r.n-i)
  rw [f,Nat.zero_add] at s
  have e : invRuns (r::rs)=r.invPart 0 (i+1)*r.tailInv rs i := by
    change r.invPart 0 (r.n+1)*invRuns rs=_
    rw [s,mul_assoc]; rfl
  have pref := r.inv_prefix i hi
  push_cast
  calc
    _ = (2:ℚ)^a*K*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))*r.tailInv rs i := by rw [pref]; ring
    _ = ((2:ℚ)^a*K*invRuns (r::rs))*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)) := by rw [e]; ring
    _ = _ := by rw [bal]; simp only [coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem tail_bound (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (ordered : ∀q∈rs,r.p r.n≤ q.p 0) :
    r.tailInv rs i≤1 ∧ 1-r.tailInv rs i≤(2:ℚ)*(rs.length+1)/(r.p i+1) := by
  have h := r.inv_interval (i+1) (r.n-i)
  have v := invRuns_interval rs
  have low := r.defect (i+1) (r.n-i) (r.p i) (r.mono.monotone (by omega)) (by omega)
  have other := runs_defect rs (r.p i) (fun q hq => (r.mono.monotone hi).trans (ordered q hq))
  unfold tailInv
  refine ⟨(mul_le_mul_of_nonneg_left v.2 h.1.le).trans (by simpa using h.2),?_⟩
  have pair := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr v.2)
  calc
    _ ≤ (1-r.invPart (i+1) (r.n-i))+(1-invRuns rs) := by nlinarith only [pair]
    _ ≤ _ := add_le_add low other
    _ = _ := by ring

end Run

private theorem error_bound {p T C K H M : ℕ} {I : ℚ} (tp : 0< T) (cp : 0< C) (kp : 0< K)
    (size : p≤(T+1)*M) (small : I≤1) (defect : 1-I≤(H:ℚ)/(p+1))
    (bal : (T:ℚ)*(K*p:ℕ)*I=(T+1)*C) :
    C< K*p ∧ K*p-C≤ K*(M+H) := by
  have Tpos : (0:ℚ)< T := by exact_mod_cast tp
  have Cpos : (0:ℚ)< C := by exact_mod_cast cp
  have Kpos : (0:ℚ)< K := by exact_mod_cast kp
  have Pnon : (0:ℚ)≤ p := Nat.cast_nonneg _
  have Ppos : (0:ℚ)< p+1 := by positivity
  push_cast at bal
  have less : C< K*p := by
    have h := mul_le_mul_of_nonneg_left small (show 0≤(T:ℚ)*(K*p) by positivity)
    have v : (C:ℚ)< K*p := by
      by_contra! no
      nlinarith only [h,bal,mul_le_mul_of_nonneg_left no Tpos.le,Cpos]
    exact_mod_cast v
  have pbound : (p:ℚ)≤(T+1)*M := by exact_mod_cast size
  have loss := (le_div_iff₀ Ppos).mp defect
  have sh : (p:ℚ)*(1-I)≤ H := by nlinarith only [loss,small]
  have budget : (T+1:ℚ)*((K:ℚ)*p-C)≤(T+1)*(K*(M+H)) := by
    nlinarith only [bal,mul_le_mul_of_nonneg_left pbound Kpos.le,
      mul_le_mul_of_nonneg_left sh (mul_nonneg Tpos.le Kpos.le),mul_nonneg Kpos.le (Nat.cast_nonneg H : (0:ℚ)≤ H)]
  have final := le_of_mul_le_mul_left budget (by positivity)
  have ccast : ((K*p-C:ℕ):ℚ)=(K:ℚ)*p-C := by rw [Nat.cast_sub less.le,Nat.cast_mul]
  refine ⟨less,?_⟩
  exact_mod_cast (show ((K*p-C:ℕ):ℚ)≤ K*(M+H) by rw [ccast]; exact final)

def maxRunPrime (z t : ℕ) : ℕ :=
  let B := z*(4*z*t+2*t)
  let m := 4*z*t
  (z+B)^((z+1)*m+B)*m

/-- One whole initial pure block is bounded, irrespective of the lengths
of every later block and of the exponents on its own dyadic edges. -/
theorem initial_run {a K D z : ℕ} (r : Run) (rs : List Run)
    (Ko : Odd K) (Dp : 0< D) (Kz : K≤ z) (big : 2*D<2^a)
    (ordered : ∀s∈rs,r.p r.n≤ s.p 0) (size : ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p r.n ≤ maxRunPrime z (rs.length+1) ∧
    r.coeff D r.n< K*r.p r.n := by
  let B := z*(4*z*(rs.length+1)+2*(rs.length+1))
  let m := 4*z*(rs.length+1)
  let b (i : ℕ) := K*r.p i-r.coeff D i
  have Kpos : 0< K := by obtain ⟨a,e⟩ := Ko; omega
  have zpos : 0< z := Kpos.trans_le Kz
  have first := first_prime r rs Dp big (fun s hs =>
    (r.mono.monotone (Nat.zero_le r.n)).trans (ordered s hs)) balance
  have start : r.p 0≤ m := by
    have plus := Nat.mul_le_mul_right (rs.length+1) (Nat.mul_le_mul_left 4 Kz)
    dsimp [m]; omega
  have get (i : ℕ) (hi : i≤ r.n) :
      r.coeff D i< K*r.p i ∧ b i≤ B := by
    have h := r.tail_bound rs i hi ordered
    have e := r.prefix_balance rs i hi balance
    have cpos : 0< r.coeff D i := by unfold Run.coeff; positivity
    have raw := error_bound (T:=2^a) (H:=2*(rs.length+1)) (by positivity) cpos Kpos
      ((size i hi).trans (Nat.mul_le_mul_left _ start)) h.1 (by simpa using h.2) (by simpa using e)
    exact ⟨raw.1,raw.2.trans (Nat.mul_le_mul_right _ Kz)⟩
  have res (i : ℕ) (hi : i≤ r.n) : r.coeff D i+b i=K*r.p i := by
    have := (get i hi).1
    dsimp [b]; omega
  have odd (i : ℕ) (hi : i≤ r.n) : Odd (b i) := by
    have op := (r.valid i hi).1
    have o0 := (r.valid 0 (by omega)).1
    have ev : Even (r.coeff D i) := ((o0.add_one.mul_left D).mul_right (2^(r.bits i)))
    have oh := Ko.mul op
    rw [←res i hi] at oh
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := oh
    exact ⟨b i/2,by omega⟩
  have next (i : ℕ) (hi : i< r.n) : 2^(r.k i)*b i=K+b (i+1) := by
    have cw : 2^(r.k i)*r.coeff D i=r.coeff D (i+1) := by
      unfold Run.coeff Run.bits
      rw [Finset.sum_range_succ,pow_add]
      ring
    have v := congrArg (fun q : ℕ => 2^(r.k i)*q) (res i hi.le)
    change 2^(r.k i)*(r.coeff D i+b i)=2^(r.k i)*(K*r.p i) at v
    rw [Nat.mul_add,cw,Nat.mul_left_comm, r.step i hi,Nat.mul_add,Nat.mul_one] at v
    have after := res (i+1) (by omega)
    omega
  have len := bounded_path_length r.valid separate odd (fun i hi => (get i hi).2)
    (fun _ hi => r.kpos hi) next r.step
  have len' : r.n≤(z+1)*m+B :=
    len.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : K+1≤ z+1) start) _)
  have growth (i : ℕ) (hi : i< r.n) : r.p (i+1)≤(z+B)*r.p i := by
    have op : 0< b i := by obtain ⟨t,tv⟩ := odd i hi.le; omega
    have exp := Nat.le_mul_of_pos_right (2^(r.k i)) op
    rw [next i hi] at exp
    have cap := (get (i+1) (by omega)).2
    have size := Nat.mul_le_mul_right (r.p i) (show 2^(r.k i)≤ z+B by omega)
    rw [r.step i hi] at size
    omega
  have all (i : ℕ) (hi : i≤ r.n) : r.p i≤(z+B)^i*m := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      calc
        _ ≤ (z+B)*r.p i := growth i (by omega)
        _ ≤ (z+B)*((z+B)^i*m) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(all _ le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0< z+B) len')),(get _ le_rfl).1⟩

open Finset

def Ordered : List Run → Prop
  | [] => True
  | r::rs => (∀q∈rs,r.p r.n< q.p 0) ∧ Ordered rs

def horizon : ℕ → ℕ → ℕ
  | 0,z => 2*z
  | t+1,z => max (2*z) (horizon t (z*maxRunPrime z (t+1)))

theorem bound_runs (rs : List Run) {a K D z : ℕ}
    (odd : Odd K) (Dp : 0< D) (Dz : D≤ z) (Kz : K≤ z) (ord : Ordered rs)
    (size : ∀r∈rs,∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀r∈rs,∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (eq : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D) : 2^a≤ horizon rs.length z := by
  induction rs generalizing K D z with
  | nil =>
    simp only [invRuns,mul_one] at eq
    have raw : 2^a*K=(2^a+1)*D := by exact_mod_cast eq
    have dp : 0<2^a := by positivity
    have dk : D< K := by
      by_contra! le
      have up := Nat.mul_le_mul_left (2^a) le
      nlinarith only [raw,up,Dp]
    have gap := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt dk)
    change 2^a≤2*z
    nlinarith only [gap,raw,Dz,Nat.zero_le z]
  | cons r rs ih =>
    by_cases short : 2^a≤2*z
    · exact short.trans (le_max_left ..)
    have endOdd := (r.valid r.n le_rfl).1
    have init := initial_run r rs odd Dp Kz (by omega) (fun q hq => (ord.1 q hq).le)
      (size r (by simp)) (separate r (by simp)) eq
    have target := r.prefix_balance rs r.n le_rfl eq
    simp only [Run.tailInv,Nat.sub_self,Run.invPart,one_mul] at target
    have kb := Nat.mul_le_mul Kz init.1
    have next := ih (odd.mul endOdd) (show 0< r.coeff D r.n by unfold Run.coeff; positivity)
      (init.2.le.trans kb) kb ord.2 (fun q hq => size q (by simp [hq])) (fun q hq => separate q (by simp [hq])) target
    exact next.trans (le_max_right ..)

namespace Run

def support (r : Run) : Finset ℕ := (Finset.range (r.n+1)).image r.p

theorem mem_support (r : Run) {q : ℕ} : q∈r.support ↔ ∃i≤ r.n,r.p i=q := by
  simp [support]

theorem support_valid (r : Run) {p : ℕ} (hp : p∈r.support) : Odd p ∧ 2< p := by
  obtain ⟨i,hi,rfl⟩ := r.mem_support.mp hp
  exact r.valid _ hi

def entryInv (p : ℕ) : ℚ := (p:ℚ)/(p+1)

theorem invPart_product (r : Run) (s t : ℕ) :
    r.invPart s t=∏i∈Finset.range t,entryInv (r.p (s+i)) := by
  induction t generalizing s with
  | zero => simp [invPart]
  | succ t ih =>
    rw [Finset.prod_range_succ',invPart,ih]
    simp only [Nat.add_zero,entryInv]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have eq : s+1+i=s+(i+1) := by omega
    rw [eq]

theorem inv_support (r : Run) : r.inv=∏p∈r.support,entryInv p := by
  rw [support,Finset.prod_image r.mono.injective.injOn]
  simpa only [Run.inv,Nat.zero_add] using r.invPart_product 0 (r.n+1)

end Run

def support : List Run → Finset ℕ
  | [] => ∅
  | r::rs => r.support∪support rs

theorem mem_runs {rs : List Run} {p : ℕ} : p∈support rs ↔ ∃r∈rs,p∈r.support := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih => simp [support,ih]

theorem inv_support (rs : List Run) (ord : Ordered rs) :
    invRuns rs=∏p∈support rs,Run.entryInv p := by
  induction rs with
  | nil => simp [invRuns,support]
  | cons r rs ih =>
    have dis : Disjoint r.support (support rs) := by
      apply Finset.disjoint_left.mpr
      intro p head tail
      obtain ⟨i,hi,rfl⟩ := r.mem_support.mp head
      obtain ⟨q,hq,hp⟩ := mem_runs.mp tail
      obtain ⟨j,_,e⟩ := q.mem_support.mp hp
      have x := r.mono.monotone hi
      have y := q.mono.monotone (Nat.zero_le j)
      have z := ord.1 q hq
      omega
    rw [support,Finset.prod_union dis,invRuns,r.inv_support,ih ord.2]



open Finset
open scoped Classical

def Pure (p q : ℕ) : Prop := ∃k : ℕ,2^k*p=q+1

noncomputable def pureBreaks : List ℕ → ℕ
  | x::y::ys => (if Pure x y then 0 else 1)+pureBreaks (y::ys)
  | _ => 0

def gaps : List ℕ → ℕ
  | x::y::ys => (if x∣ y+1 then 0 else 1)+gaps (y::ys)
  | _ => 0

namespace Run

def single (x : ℕ) (h : Odd x ∧ 2< x) : Run where
  n := 0
  p i := x+i
  k _ := 0
  mono := fun _ _ lt => Nat.add_lt_add_left lt x
  valid := fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using h
  step := fun i hi => by omega

theorem single_support (x : ℕ) (h : Odd x ∧ 2< x) : (single x h).support={x} := by
  simp [single,support]

def prepend (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : Run where
  n := r.n+1
  p := fun | 0 => x | i+1 => r.p i
  k := fun | 0 => k | i+1 => r.k i
  mono := strictMono_nat_of_lt_succ (fun | 0 => lt | i+1 => r.mono (Nat.lt_succ_self i))
  valid := fun | 0,_ => xp | i+1,h => r.valid i (by omega)
  step := fun | 0,_ => eq | i+1,h => r.step i (by omega)

theorem prepend_support (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : (r.prepend x k xp lt eq).support=insert x r.support := by
  ext q
  rw [mem_support,Finset.mem_insert,mem_support]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i => exact Or.inr ⟨i,Nat.le_of_succ_le_succ hi,he⟩
  · rintro (rfl|h)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i+1,Nat.succ_le_succ hi,he⟩

end Run

private theorem head_cover (x : ℕ) (xs : List ℕ)
    (sorted : (x::xs).Pairwise (·<·)) (prime : ∀p∈x::xs,Odd p ∧ 2< p) :
    ∃r : Run,∃rs : List Run,r.p 0=x ∧ Ordered (r::rs) ∧
      support (r::rs)=(x::xs).toFinset ∧ (r::rs).length≤1+pureBreaks (x::xs) := by
  classical
  induction xs generalizing x with
  | nil =>
    let r := Run.single x (prime x (by simp))
    refine ⟨r,[],rfl,⟨by simp,trivial⟩,?_,by simp [pureBreaks]⟩
    simp [support,r,Run.single_support]
  | cons y ys ih =>
    have ch := List.pairwise_cons.mp sorted
    have old := ih y ch.2 (fun p hp => prime p (List.mem_cons_of_mem x hp))
    obtain ⟨r,rs,e,ord,covered,count⟩ := old
    have xy := ch.1 y (by simp)
    have xlt : x< r.p 0 := e ▸ xy
    have xp := prime x (by simp)
    by_cases edge : Pure x y
    · obtain ⟨k,hk⟩ := edge
      have eq : 2^k*x=r.p 0+1 := by rw [e]; exact hk
      let v := r.prepend x k xp xlt eq
      refine ⟨v,rs,rfl,⟨ord.1,ord.2⟩,?_,?_⟩
      · change v.support∪support rs=_
        rw [show v.support=insert x r.support from r.prepend_support .., Finset.insert_union]
        change insert x (support (r::rs))=_
        simp only [covered,List.toFinset_cons]
      · simpa only [List.length_cons,pureBreaks,if_pos (show Pure x y from ⟨k,hk⟩),Nat.zero_add] using count
    · let v := Run.single x xp
      refine ⟨v,r::rs,rfl,⟨?_,ord⟩,?_,?_⟩
      · intro q hq
        change x< q.p 0
        rcases List.mem_cons.mp hq with rfl|inRest
        · exact xlt
        · exact (xlt.trans_le (r.mono.monotone (Nat.zero_le r.n))).trans (ord.1 q inRest)
      · change v.support∪support (r::rs)=_
        simp only [show v.support={x} from Run.single_support ..,covered,List.toFinset_cons,Finset.singleton_union]
      · simp only [pureBreaks,if_neg edge,List.length_cons] at count ⊢
        omega

/-- Maximal successive dyadic runs give a cover with at most one more
block than there are non-dyadic consecutive pairs. -/
theorem sorted_cover (U : Finset ℕ) (prime : ∀p∈U,Odd p ∧ 2< p) :
    ∃rs : List Run,Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks (U.sort (·≤·)) := by
  classical
  let l := U.sort (·≤·)
  have mems : l.toFinset=U := Finset.sort_toFinset _ _
  have sorted : l.Pairwise (·<·) := U.sortedLT_sort.pairwise
  have pr (p : ℕ) (hp : p∈l) := prime p (mems ▸ List.mem_toFinset.mpr hp)
  change ∃rs : List Run, Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks l
  cases he : l with
  | nil =>
    have set : U=∅ := by rw [←mems,he]; rfl
    exact ⟨[],trivial,set.symm,by simp [pureBreaks]⟩
  | cons x xs =>
    obtain ⟨r,rs,_,ord,cov,card⟩ := head_cover x xs (he ▸ sorted) (he ▸ pr)
    exact ⟨r::rs,ord,cov.trans (he ▸ mems),card⟩



end OMA.Large128.WholeRuns

end

section

/- The normalization by the simple prime 3 bounds the total binary
divisibility of all successor edges of all prime-power components. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem relative_size {a K D : ℕ} {U : Finset ℕ} (r : Run) (sub : r.support⊆U)
    (odd : Odd K) (valid : ∀p∈U,Odd p)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) :
    ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0 := by
  have totalOdd : Odd (K*(∏p∈U,p)) := odd.mul
    (prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one valid)
  have twoPrime : Nat.Coprime 2 (K*(∏p∈U,p)) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => by obtain ⟨k,hk⟩ := totalOdd; omega)
  have grows (i : ℕ) (hi : i≤ r.n) : r.p i≤2^(r.bits i)*r.p 0 := by
    induction i with
    | zero => simp [Run.bits]
    | succ i ih =>
      have old := ih (by omega)
      have edge := r.step i (by omega : i< r.n)
      have up := Nat.mul_le_mul_left (2^(r.k i)) old
      rw [edge] at up
      have extra : r.bits (i+1)=r.bits i+r.k i := sum_range_succ _ _
      rw [extra,pow_add]
      exact (Nat.le_succ _).trans (up.trans_eq (by ring))
  intro i hi
  let V := (range i).image fun j => r.p (j+1)
  have inc : V⊆U := by
    intro x hv
    obtain ⟨j,jv,rfl⟩ := mem_image.mp hv
    exact sub (r.mem_support.mpr ⟨j+1,by have := mem_range.mp jv; omega,rfl⟩)
  have dv : 2^(r.bits i)∣∏p∈V,(p+1) := by
    dsimp only [V]
    rw [prod_image (f:=fun p : ℕ => p+1) (by
      intro j _ k _ eq
      have h := r.mono.injective eq
      omega)]
    rw [Run.bits,←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j hj
    have e := r.step j (by have := mem_range.mp hj; omega : j< r.n)
    exact ⟨r.p j,e.symm⟩
  have all := dv.trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) inc)
  have total : 2^(r.bits i)∣2^a*(K*(∏p∈U,p)) := by
    rw [←Nat.mul_assoc,←eq]
    exact all.trans (dvd_mul_left _ _)
  have exp := (twoPrime.pow_left _).dvd_of_dvd_mul_right total
  have cap := Nat.le_of_dvd (by positivity : 0<2^a) exp
  exact (grows i hi).trans (Nat.mul_le_mul_right _ (by omega))

def runHorizon (K D g : ℕ) :=
  (range (g+2)).sup fun j => (horizon j (max K D)).log2

/-- This bound is independent of the sizes of the coprime odd input values
and of the lengths of individual adjacency runs. -/
theorem full_component_bound {a K D g : ℕ} {U : Finset ℕ} (odd : Odd K) (dp : 0< D)
    (valid : ∀p∈U,Odd p ∧ 2< p) (cop : (U:Set ℕ).Pairwise Nat.Coprime)
    (few : pureBreaks (U.sort (·≤·))≤ g)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) : a≤ runHorizon K D g := by
  obtain ⟨rs,ord,cover,card⟩ := sorted_cover U valid
  have incl (r : Run) (hr : r∈rs) : r.support⊆U := fun p hp => cover ▸ mem_runs.mpr ⟨r,hr,hp⟩
  have inv : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D := by
    rw [inv_support rs ord,cover]
    have cast := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at cast
    have nz : (∏p∈U,((p:ℚ)+1))≠0 := (prod_pos (fun _ _ => by positivity)).ne'
    simp only [Run.entryInv,prod_div_distrib]
    rw [←mul_div_assoc,div_eq_iff nz]
    exact cast.symm
  have bounded := bound_runs rs odd dp (le_max_right K D) (le_max_left K D) ord
    (fun r hr => relative_size r (incl r hr) odd (fun p hp => (valid p hp).1) eq) (by
      intro r hr i ip hi
      apply cop (incl r hr (r.mem_support.mpr ⟨0,Nat.zero_le _,rfl⟩))
        (incl r hr (r.mem_support.mpr ⟨i,hi,rfl⟩))
      exact (r.mono ip).ne) inv
  have log := (Nat.le_log2 (by have p:=pow_pos (by decide : 0<(2:ℕ)) a; omega)).mpr bounded
  exact log.trans (le_sup (f:=fun j => (horizon j (max K D)).log2) (mem_range.mpr (by omega)))

end OMA.Large128.WholeRuns

end

section

/- The normalized successor identity for complete odd prime-power values
of a unitary-perfect number in which 3 occurs simply. -/
namespace OMA.Large128.WholeRuns
open Finset

def bases (n : ℕ) := (n.primeFactors.erase 2).erase 3

def blocks (n : ℕ) := (bases n).image fun p => p^n.factorization p

private theorem base_facts {n p : ℕ} (np : 0< n) (hp : p∈bases n) :
    p.Prime ∧ 2< p ∧ 0< n.factorization p ∧ Odd (p^n.factorization p) ∧ 2< p^n.factorization p := by
  obtain ⟨_,h2⟩ := mem_erase.mp hp
  obtain ⟨p2,pm⟩ := mem_erase.mp h2
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp pm
  have low := pp.two_le
  have ep := pp.factorization_pos_of_dvd np.ne' pn
  have pw := Nat.pow_le_pow_right (by omega : 0< p) (by omega : 1≤ n.factorization p)
  rw [pow_one] at pw
  exact ⟨pp,by omega,ep,(pp.odd_of_ne_two p2).pow,by omega⟩

private theorem powered_coprime {n p q : ℕ} (np : 0< n) (hp : p∈bases n) (hq : q∈bases n)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (base_facts np hp).1 (base_facts np hq).1).mpr ne).pow_left _).pow_right _

theorem block_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∀w∈blocks n,Odd w ∧ 2< w) ∧ ((blocks n):Set ℕ).Pairwise Nat.Coprime ∧
    (2^(padicValNat 2 n)+1)*2*(∏w∈blocks n,(w+1))=
      2^(padicValNat 2 n)*3*(∏w∈blocks n,w) := by
  have valid (w : ℕ) (hw : w∈blocks n) : Odd w ∧ 2< w := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (base_facts h.2 hp).2.2.2
  have pair : ((blocks n):Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact powered_coprime h.2 hp hq (fun eq => ne (eq ▸ rfl))
  have inj : Set.InjOn (fun p => p^n.factorization p) (bases n) := by
    intro p hp q hq equal
    by_contra ne
    change p^n.factorization p=q^n.factorization q at equal
    have cop := powered_coprime h.2 hp hq ne
    rw [equal,Nat.coprime_self] at cop
    have size := (base_facts h.2 hq).2.2.2.2
    omega
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,h.2.ne'⟩
  have threeM : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,h.2.ne'⟩⟩
  have extract (f : ℕ→ℕ) : ∏p∈n.primeFactors,f p=f 2*(f 3*∏p∈bases n,f p) := by
    rw [←mul_prod_erase n.primeFactors f twoM,←mul_prod_erase (n.primeFactors.erase 2) f threeM]
    rfl
  have pos := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [extract (fun p => p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at pos
  rw [extract (fun p => 1+p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at bal
  have balanced := bal.trans (congrArg (fun t : ℕ => 2*t) pos.symm)
  refine ⟨valid,pair,?_⟩
  simp only [blocks,prod_image inj]
  simp only [Nat.add_comm 1] at balanced
  nlinarith only [balanced]

theorem physical_full_breaks {n g : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) (few : pureBreaks ((blocks n).sort (·≤·))≤ g) :
    padicValNat 2 n ≤ runHorizon 3 2 g := by
  obtain ⟨valid,cop,eq⟩ := block_data h two three simple
  exact full_component_bound (by decide) (by decide) valid cop few eq

end OMA.Large128.WholeRuns

end

section

/- At bounded repeated-prime count the unitary-perfect numbers with a
bounded number of breaks between ordinary dyadic successors form a finite
set. The repeated primes and their exponents can vary freely. -/
namespace OMA.Large128.WholeRuns
open Finset
open scoped Classical

private noncomputable def edgeCost : Option ℕ → ℕ → ℕ
  | none,_ => 0
  | some x,y => if Pure x y then 0 else 1

private noncomputable def scan (p : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => edgeCost p x+scan (some x) xs

private theorem scan_cons (p : ℕ) (l : List ℕ) : scan (some p) l=pureBreaks (p::l) := by
  induction l generalizing p with
  | nil => simp [scan,pureBreaks]
  | cons x xs ih => simp only [scan,edgeCost,ih,pureBreaks]

private theorem scan_nil (l : List ℕ) : scan none l=pureBreaks l := by
  cases l with
  | nil => simp [scan,pureBreaks]
  | cons x xs => simp only [scan,edgeCost,Nat.zero_add,scan_cons]

private theorem cost_le (p : Option ℕ) (x : ℕ) : edgeCost p x≤1 := by
  cases p with
  | none => simp [edgeCost]
  | some p => simp only [edgeCost]; split <;> omega

private theorem scan_change (p q : Option ℕ) (l : List ℕ) : scan p l≤ scan q l+1 := by
  cases l with
  | nil => simp [scan]
  | cons x xs => simp only [scan]; have := cost_le p x; omega

theorem filter_breaks (f : ℕ→Bool) (l : List ℕ) :
    pureBreaks l≤ pureBreaks (l.filter f)+2*(l.filter fun x => !(f x)).length := by
  have scanBound (p : Option ℕ) : scan p l≤ scan p (l.filter f)+2*(l.filter fun x => !(f x)).length := by
    induction l generalizing p with
    | nil => simp [scan]
    | cons x xs ih =>
      cases t : f x with
      | true => simp only [List.filter_cons,t,Bool.not_true,if_true,Bool.false_eq_true,if_false,scan]
                have := ih (some x)
                omega
      | false => simp only [List.filter_cons,t,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,scan]
                 have rest := ih (some x)
                 have start := scan_change (some x) p (xs.filter f)
                 have add := cost_le p x
                 omega
  simpa only [scan_nil] using scanBound none

def ordinaryList (n : ℕ) := ((blocks n).sort (·≤·)).filter fun p => decide p.Prime

theorem ordinary_mem {n p : ℕ} (np : 0< n) :
    p∈ordinaryList n ↔ p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 := by
  constructor
  · intro m
    obtain ⟨ls,test⟩ := List.mem_filter.mp m
    have pp : p.Prime := of_decide_eq_true test
    have inc := ((blocks n).mem_sort (·≤·)).mp ls
    obtain ⟨b,hb,eq⟩ := mem_image.mp inc
    have exp : n.factorization b=1 := by
      by_contra bad
      exact (Nat.Prime.not_prime_pow' bad) (eq ▸ pp)
    rw [exp,pow_one] at eq
    subst b
    obtain ⟨n3,mem⟩ := mem_erase.mp hb
    obtain ⟨n2,prime⟩ := mem_erase.mp mem
    exact ⟨pp,n2,n3,Nat.dvd_of_mem_primeFactors prime,exp⟩
  · rintro ⟨pr,p2,p3,dv,exp⟩
    apply List.mem_filter.mpr
    refine ⟨((blocks n).mem_sort (·≤·)).mpr (mem_image.mpr ⟨p,?_,by simp [exp]⟩),decide_eq_true pr⟩
    exact mem_erase.mpr ⟨p3,mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩⟩⟩

theorem break_bound {n : ℕ} {S : Finset ℕ} (np : 0< n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    pureBreaks ((blocks n).sort (·≤·))≤ pureBreaks (ordinaryList n)+2*S.card := by
  let l := (blocks n).sort (·≤·)
  let bad := l.filter fun x => !(decide x.Prime)
  have inc : bad.toFinset⊆S.image (fun p => p^n.factorization p) := by
    intro x hx
    obtain ⟨hm,abs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (((blocks n).mem_sort (·≤·)).mp hm)
    obtain ⟨_,mem⟩ := mem_erase.mp hp
    obtain ⟨p2,m⟩ := mem_erase.mp mem
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactors.mp m
    have ep := pr.factorization_pos_of_dvd np.ne' pn
    have ne : n.factorization p≠1 := by
      intro eq
      simp [eq,pr] at abs
    refine mem_image.mpr ⟨p,(hs p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization np.ne').mpr (by omega)⟩,rfl⟩
  have cnt := (card_le_card inc).trans card_image_le
  have nd : bad.Nodup := (Finset.sort_nodup _ _).filter _
  rw [List.toFinset_card_of_nodup nd] at cnt
  have old := filter_breaks (fun x => decide x.Prime) l
  change pureBreaks l≤ pureBreaks (ordinaryList n)+2*bad.length at old
  exact old.trans (by omega)

theorem exponent_by_ordinary_breaks {n m g : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (kernelCap : S.card≤ m)
    (chainCap : pureBreaks (ordinaryList n)≤ g) : padicValNat 2 n≤ runHorizon 3 2 (g+2*m) :=
  physical_full_breaks h two three simple ((break_bound h.2 hs).trans (by omega))

theorem finite_by_ordinary_breaks (m g : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
      (∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) ∧
      pureBreaks (ordinaryList n)≤ g}.Finite := by
  let W := ⋃c∈Set.Iic (runHorizon 3 2 (g+2*m)+2),{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=c}
  have fin : W.Finite := (Set.finite_Iic _).biUnion fun c _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors c
  apply fin.subset
  rintro n ⟨h,two,three,simple,⟨S,hs,cap⟩,chain⟩
  have exp := exponent_by_ordinary_breaks h two three simple hs cap chain
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le h
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨h,rfl⟩

end OMA.Large128.WholeRuns

end

section

/- A computable gap count and an equivalent bound for any family in
the 16381 branch or with the same bounded repeated-prime count. -/
namespace OMA.Large128.WholeRuns
open Finset

def oddPredecessor (q : ℕ) := (q+1)/2^(padicValNat 2 (q+1))

theorem pure_iff_predecessor {p q : ℕ} (odd : Odd p) : Pure p q ↔ p=oddPredecessor q := by
  have ny := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  change ¬2∣(q+1)/2^((q+1).factorization 2) at ny
  have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have ov : Odd (oddPredecessor q) := by
    unfold oddPredecessor
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.odd_iff.mpr (by omega)
  have de : 2^(padicValNat 2 (q+1))*oddPredecessor q=q+1 := by
    simpa only [oddPredecessor,Nat.factorization_def _ Nat.prime_two] using eq
  constructor
  · rintro ⟨k,hk⟩
    exact (two_part_unique odd ov (hk.trans de.symm)).2
  · rintro rfl
    exact ⟨_,de⟩

def defects (n : ℕ) :=
  let l:=ordinaryList n
  ((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length

private theorem breaks_zip (l : List ℕ) (odd : ∀p∈l,Odd p) :
    pureBreaks l=((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length := by
  classical
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _=(if Pure x y then 0 else 1)+pureBreaks (y::ys) := rfl
      _=_ := by
        rw [breaks_zip (y::ys) (fun p hp => odd p (List.mem_cons_of_mem x hp)),pure_iff_predecessor (odd x (by simp))]
        by_cases hit : x=oddPredecessor y <;> simp [hit,Nat.add_comm]

theorem defects_eq {n : ℕ} (pos : 0< n) : defects n=pureBreaks (ordinaryList n) :=
  (breaks_zip _ fun p hp => by
    obtain ⟨pp,nt,_⟩ := (ordinary_mem pos).mp hp
    exact pp.odd_of_ne_two nt).symm

private theorem breaks_le_length (l : List ℕ) : pureBreaks l≤ l.length := by
  match l with
  | [] => decide
  | [x] => change 0≤1; decide
  | x::y::ys =>
    have h := breaks_le_length (y::ys)
    simp only [pureBreaks,List.length_cons] at h ⊢
    split <;> omega

theorem defects_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : defects n≤ padicValNat 2 n+1 := by
  rw [defects_eq h.2]
  have l := breaks_le_length (ordinaryList n)
  have nodup : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have sub : (ordinaryList n).toFinset⊆n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    obtain ⟨pp,p2,_,pn,_⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩,p2⟩
  have bound := (card_le_card sub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h)
  rw [List.toFinset_card_of_nodup nodup] at bound
  exact l.trans bound

theorem exponent_iff_defects {m : ℕ} (R : ℕ→Prop) (data : ∀n,R n →
    Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
    ∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) :
    (∃A : ℕ,∀n,R n → padicValNat 2 n≤ A) ↔ (∃g : ℕ,∀n,R n → defects n≤ g) := by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A+1,fun n hn => (defects_le (data n hn).1).trans (Nat.add_le_add_right (bound n hn) _)⟩
  · rintro ⟨g,cap⟩
    refine ⟨runHorizon 3 2 (g+2*m),?_⟩
    intro n hn
    obtain ⟨h,two,three,simple,S,hs,lim⟩ := data n hn
    exact exponent_by_ordinary_breaks h two three simple hs lim ((defects_eq h.2) ▸ cap n hn)

end OMA.Large128.WholeRuns

end

section

/- Direct public expression for consecutive ordinary dyadic successors. -/
namespace OMA.Large128.WholeRuns
open Finset

def publicList (n : ℕ) :=
  (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)

theorem list_eq_public {n : ℕ} (np : 0<n) : ordinaryList n=publicList n := by
  have ls : (ordinaryList n).Pairwise (·≤·) :=
    ((blocks n).pairwise_sort (·≤·)).filter _
  have rs : (publicList n).Pairwise (·≤·) := Finset.pairwise_sort _ _
  have ln : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have rn : (publicList n).Nodup := Finset.sort_nodup _ _
  apply List.Perm.eq_of_pairwise' ls rs
  apply List.perm_ext_iff_of_nodup ln rn |>.mpr
  intro p
  rw [ordinary_mem np]
  simp only [publicList,Finset.mem_sort,mem_filter,mem_erase,Nat.mem_primeFactors]
  have nz := np.ne'
  tauto

theorem count_public {n : ℕ} (np : 0<n) :
    let l:=publicList n
    ((l.zip l.tail).filter fun t => decide (t.1≠(t.2+1)/2^(padicValNat 2 (t.2+1)))).length=defects n := by
  dsimp only
  rw [←list_eq_public np]
  rfl

end OMA.Large128.WholeRuns

end

section

/- The source constraints needed by the registered H1. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128.FirstFermat OMA.ElevenIndexPairs

def commonEvidence (n : ℕ) (S : Finset ℕ) : Prop :=
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let p := padicValNat 2 (n.factorization P)
    let q := padicValNat 2 (n.factorization Q)
    3≤ S.card ∧ S.card≤950 ∧
    (∃z∈S\({P,Q}:Finset ℕ),z<500006*(S.card-2)) ∧
    (p∈({18,24}:Finset ℕ) → q∈({11,20,28}:Finset ℕ) →
      7≤ S.card ∧ (55∣ padicValNat 2 n/128 → 11≤ S.card))

def tripleEvidence (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let e := n.factorization
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let B := S.filter fun b => 16≤ padicValNat 2 (e b)
    let J : Finset ℕ := {3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}
    let E : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
      (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}
    ((∑b∈B,((e b)/2^(padicValNat 2 (e b))).divisors.card)+46≤ a) ∧
    (∀d∈J,¬d∣ a/128) ∧ (a=128 ∨ 2176≤ a) ∧ 4096∣ e Q ∧
    ∃z∈S,z.Prime ∧ 25000≤ z ∧ z≤500000 ∧ S=insert z {P,Q} ∧
      (padicValNat 2 (e P)=9 → z=166303) ∧
      (∀r∈S,r∣ Q^(e Q)+1 → r=z ∧ ∃t∈E,t.1=z ∧ (e Q/4096)%t.2.1=t.2.2)

private theorem q3_impossible {n z : ℕ} {S : Finset ℕ} (D : Data n S) (loc : LocalSimple n)
    (qS : Q∈S) (zh : z≤500000) (sh : S=insert z core) : valuation n Q≠3 := by
  intro three
  obtain ⟨qp,_,square⟩ := (D.kernel Q).mp qS
  have qn := (dvd_pow_self Q (by decide : 2≠0)).trans square
  have prime := OMA.Large128Certs.c4072970629036927147729
  have root := phase_divisor D.perfect qp qn prime (by decide) three (by decide +kernel)
  have outside : 4072970629036927147729∉S := by
    rw [sh,mem_insert]
    exact fun hit => hit.elim (fun equal => (by omega)) (by decide)
  have next := path_step D prime (by decide) root outside (by decide : Nat.Prime 37) (by decide) (by decide)
  exact path_terminal D loc (by decide : Nat.Prime 37) (by decide) (by decide) (by decide) next

theorem public_evidence {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (size : ∀r∈S,25000≤ r ∧ S.card+3≤ r)
    (fixed : ∀r∈Mass.fixed,r∣ n) (rem : padicValNat 2 n%256=128)
    (adm : ∏r∈S,(((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (pS : P∈S) (qS : Q∈S)
    (qcase : valuation n Q=3 ∨ valuation n Q=4 ∨ valuation n Q=8 ∨ 10≤ valuation n Q)
    (loc : LocalSimple n) (hit : 16381∣ n) :
    commonEvidence n S ∧ (S.card=3 → tripleEvidence n S) := by
  have floor (p : ℕ) (hp : p∈S) := (size p hp).1
  have small := small_from_local h hs floor loc
  have D := physical_data h hs floor fixed rem small
  have five : 5∣ n := fixed 5 (by decide)
  have nineteen : 19∣ n := fixed 19 (by decide)
  have p223 : 223∣ n := fixed 223 (by decide)
  obtain ⟨mass,limited,_⟩ := With16381.actual h hs size fixed rem adm loc hit
  have trace := phase_forced h hs floor small five nineteen p223 pS qS
  obtain ⟨phases,rank⟩ := joint_rank pS qS mass trace
  obtain ⟨y,yIn,ysmall⟩ := ranked_witness pS qS mass
  have subCore : core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have yall : insert y core⊆S := insert_subset_iff.mpr ⟨(mem_sdiff.mp yIn).1,subCore⟩
  have lower := card_le_card yall
  rw [card_insert_of_notMem (mem_sdiff.mp yIn).2,show core.card=2 by decide] at lower
  constructor
  · refine ⟨lower,limited,⟨y,yIn,ysmall⟩,?_⟩
    intro vp vq
    refine ⟨seven_of_paired_phases rank vp vq,fun div => ?_⟩
    exact eleven_of_index55 (index_rank D pS qS mass div phases).2 vp vq
  · intro card
    obtain ⟨z,zS,zlo,zhi,_,sh⟩ := three_shape pS qS card floor mass
    have no := excluded_phases zhi sh trace
    have no3 := q3_impossible D loc qS zhi sh
    have no4 : valuation n Q≠4 := no ⟨Q,4,2429057,3⟩ (by decide +kernel)
    have no8 : valuation n Q≠8 := no ⟨Q,8,59932673,3⟩ (by decide +kernel)
    have no10 : valuation n Q≠10 := no ⟨Q,10,1714177,17⟩ (by decide +kernel)
    have no11 : valuation n Q≠11 := no ⟨Q,11,237211649,3⟩ (by decide +kernel)
    have q12 : 12≤ valuation n Q := by omega
    obtain ⟨qp,_,qs⟩ := (hs Q).mp qS
    have qpDiv := (dvd_pow_self Q (by decide : 2≠0)).trans qs
    have qpow : 2^12∣ n.factorization Q :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : (2:ℕ)≠1) (qp.factorization_pos_of_dvd h.2.ne' qpDiv).ne').mpr q12
    have fd (r : ℕ) (hr : r∈With16381.fixed) : r∣ n := by
      have k : With16381.fixed=insert 16381 Mass.fixed := by decide
      rw [k,mem_insert] at hr
      exact hr.elim (fun eq => eq ▸ hit) (fixed r)
    have budget := three_family_budget h hs floor fd card zhi sh
    have avoid := binary_obstructions D zhi sh
    obtain ⟨x53,x97,x101⟩ := binary_path_exclusions D loc zhi sh
    dsimp only [tripleEvidence]
    refine ⟨budget,?_,binary_gap rem avoid,qpow,z,zS,((hs z).mp zS).1,zlo,zhi,sh,
      phase_nine_third D loc pS zhi sh,?_⟩
    · intro d hd
      have same : ({3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}:Finset ℕ)
          =excludedBinary∪{53,97,101} := by decide +kernel
      rw [same,mem_union] at hd
      rcases hd with actual|other
      · exact avoid d actual
      · simp only [mem_insert,mem_singleton] at other
        rcases other with rfl|rfl|rfl <;> assumption
    · intro r hr rd
      have no53 := path_terminal D loc (by decide : Nat.Prime 53) (by decide) (by decide) (by decide)
      obtain ⟨eq,seven,slot⟩ := q_only_seven h hs floor sh zhi qS no53 qpow hr rd
      obtain ⟨w,hw,wz⟩ := mem_image.mp slot
      obtain ⟨row,pos⟩ := mem_filter.mp hw
      have cover : ∀v∈qResidues,v.prime∈qSeven → (v.prime,v.period,v.residue)∈
          ({(114689,14,7),(147457,36,18),(163841,40,20),(188417,46,23),
            (286721,70,35),(319489,78,39),(417793,6,3)}:Finset (ℕ×ℕ×ℕ)) := by decide +kernel
      exact ⟨eq,(w.prime,w.period,w.residue),cover w row (wz ▸ seven),wz,pos⟩

end OMA.Large128.With16381.Uniform

end

open Finset

/-- The physical normalization and uniform transfer for the 16381 branch. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1.H1 := by
  constructor
  · intro n S data
    obtain ⟨h,hs,size,fd,rem,adm,pS,qS,qcase,loc,hit⟩ := data
    exact OMA.Large128.With16381.Uniform.public_evidence h hs size fd rem adm pS qS qcase loc hit
  · intro m g
    refine ⟨OMA.Large128.WholeRuns.runHorizon 3 2 (g+2*m),?_⟩
    intro n S h two three simple hs limit few
    have counts := OMA.Large128.WholeRuns.count_public h.2
    have eq := OMA.Large128.WholeRuns.defects_eq h.2
    exact OMA.Large128.WholeRuns.exponent_by_ordinary_breaks h two three simple hs limit
      (by rwa [←eq,←counts])
