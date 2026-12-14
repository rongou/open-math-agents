import OMAReductions.R_oeis_a001570_R1

-- Step oeis-a001570.R1.H2: hypothesis H2 of reduction oeis-a001570.R1
-- Credit: @ewelinalubas

namespace OeisA001570H2

/-- Eisenstein integers Z[w] with w^2 = w - 1, represented as a + b*w. -/
structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eis

lemma mk_eq {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

def zero : Eis := ⟨0, 0⟩
def one : Eis := ⟨1, 0⟩
def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : Eis) : Eis := ⟨x.a + x.b, -x.b⟩
def tr (x : Eis) : ℤ := 2 * x.a + x.b
def norm (x : Eis) : ℤ := x.a ^ 2 + x.a * x.b + x.b ^ 2

instance : Zero Eis := ⟨zero⟩
instance : One Eis := ⟨one⟩
instance : Neg Eis := ⟨neg⟩
instance : Add Eis := ⟨add⟩
instance : Mul Eis := ⟨mul⟩

@[simp] lemma zero_a : (0 : Eis).a = 0 := rfl
@[simp] lemma zero_b : (0 : Eis).b = 0 := rfl
@[simp] lemma one_a : (1 : Eis).a = 1 := rfl
@[simp] lemma one_b : (1 : Eis).b = 0 := rfl
@[simp] lemma neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Eis) : (-x).b = -x.b := rfl
@[simp] lemma add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
@[simp] lemma mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

instance : CommRing Eis where
  add_assoc x y z := by apply mk_eq <;> dsimp <;> ring
  zero_add x := by apply mk_eq <;> dsimp <;> ring
  add_zero x := by apply mk_eq <;> dsimp <;> ring
  add_comm x y := by apply mk_eq <;> dsimp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply mk_eq <;> dsimp <;> ring
  mul_assoc x y z := by apply mk_eq <;> dsimp <;> ring
  one_mul x := by apply mk_eq <;> dsimp <;> ring
  mul_one x := by apply mk_eq <;> dsimp <;> ring
  left_distrib x y z := by apply mk_eq <;> dsimp <;> ring
  right_distrib x y z := by apply mk_eq <;> dsimp <;> ring
  zero_mul x := by apply mk_eq <;> dsimp <;> ring
  mul_zero x := by apply mk_eq <;> dsimp <;> ring
  mul_comm x y := by apply mk_eq <;> dsimp <;> ring

@[simp] lemma sub_a (x y : Eis) : (x - y).a = x.a - y.a := by tauto
@[simp] lemma sub_b (x y : Eis) : (x - y).b = x.b - y.b := by tauto

@[simp] lemma natCast_a (n : ℕ) : (n : Eis).a = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_b (n : ℕ) : (n : Eis).b = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma intCast_a (z : ℤ) : (z : Eis).a = z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp; omega

@[simp] lemma intCast_b (z : ℤ) : (z : Eis).b = 0 := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp

lemma norm_nonneg (x : Eis) : 0 ≤ x.norm := by
  unfold norm; nlinarith

lemma norm_eq_zero_iff (x : Eis) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 : (2 * x.a + x.b) ^ 2 + 3 * x.b ^ 2 = 0 := by nlinarith
    have hb : x.b = 0 := by nlinarith
    have ha : x.a = 0 := by nlinarith
    apply mk_eq <;> simp [ha, hb]
  · rintro rfl; simp [norm]

lemma norm_pos {x : Eis} (hx : x ≠ 0) : 0 < x.norm := by
  have h1 := norm_nonneg x
  have h2 : x.norm ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  omega

lemma norm_mul (x y : Eis) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]; ring

lemma norm_conj (x : Eis) : (conj x).norm = x.norm := by
  simp only [norm, conj]; ring

lemma norm_pow (x : Eis) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => simp [norm]
  | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

lemma norm_intCast (z : ℤ) : (z : Eis).norm = z ^ 2 := by
  simp [norm]

lemma mul_conj (x : Eis) : x * conj x = (x.norm : Eis) := by
  apply mk_eq <;> simp only [conj, norm, mul_a, mul_b, intCast_a, intCast_b] <;> ring

lemma add_conj (x : Eis) : x + conj x = (x.tr : Eis) := by
  apply mk_eq <;> simp only [conj, tr, add_a, add_b, intCast_a, intCast_b] <;> ring

lemma tr_add (x y : Eis) : (x + y).tr = x.tr + y.tr := by grind [tr, add_a, add_b]

lemma tr_sub (x y : Eis) : (x - y).tr = x.tr - y.tr := by grind [tr, sub_a, sub_b]

lemma tr_intCast_mul (c : ℤ) (x : Eis) : ((c : Eis) * x).tr = c * x.tr := by grind [tr, mul_a, mul_b, intCast_a, intCast_b]

lemma sq_eq_tr_sub_norm (x : Eis) : x ^ 2 = (x.tr : Eis) * x - (x.norm : Eis) := by
  rw [sq]
  apply mk_eq <;> simp only [tr, norm, sub_a, sub_b, mul_a, mul_b, intCast_a, intCast_b] <;> ring

instance : Nontrivial Eis := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : (x * y).norm = 0 := by rw [h]; simp [norm]
    rw [norm_mul, mul_eq_zero] at hn
    rcases hn with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff y).mp hy)

instance : IsDomain Eis := NoZeroDivisors.to_isDomain Eis

/-- Nearest integer quotient for Euclidean division in Z[w]. -/
def nearestQuot (u d : ℤ) : ℤ := (2 * u + d) / (2 * d)

lemma nearestQuot_bound {u d : ℤ} (hd : 0 < d) :
    2 * |u - d * nearestQuot u d| ≤ d := by
  unfold nearestQuot
  have h2d : 0 < 2 * d := by omega
  have hmod := Int.emod_nonneg (2 * u + d) (by omega : 2 * d ≠ 0)
  have hlt := Int.emod_lt_of_pos (2 * u + d) h2d
  have hdiv : (2 * u + d) % (2 * d) = (2 * u + d) - (2 * d) * ((2 * u + d) / (2 * d)) :=
    Int.emod_def (2 * u + d) (2 * d)
  rcases abs_cases (u - d * ((2 * u + d) / (2 * d))) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1] <;> linarith

def edivEis (x y : Eis) : Eis :=
  if y = 0 then 0
  else
    let z := x * conj y
    let d := y.norm
    ⟨nearestQuot z.a d, nearestQuot z.b d⟩

def emodEis (x y : Eis) : Eis := x - y * edivEis x y

lemma norm_emod_lt (x : Eis) {y : Eis} (hy : y ≠ 0) :
    (emodEis x y).norm < y.norm := by
  have hd : 0 < y.norm := norm_pos hy
  set q := edivEis x y
  have hq : q = ⟨nearestQuot (x * conj y).a y.norm, nearestQuot (x * conj y).b y.norm⟩ := by
    simp [q, edivEis, hy]
  set r := emodEis x y
  have hrz : r * conj y = x * conj y - (y.norm : Eis) * q := by
    have h1 : r = x - y * q := rfl
    rw [h1, sub_mul, mul_comm y q, mul_assoc, mul_conj, mul_comm q (y.norm : Eis)]
  have hba : 2 * |(x * conj y).a - y.norm * q.a| ≤ y.norm := by
    rw [hq]; exact nearestQuot_bound hd
  have hbb : 2 * |(x * conj y).b - y.norm * q.b| ≤ y.norm := by
    rw [hq]; exact nearestQuot_bound hd
  set da := (x * conj y).a - y.norm * q.a
  set db := (x * conj y).b - y.norm * q.b
  have hrz_a : (r * conj y).a = da := by aesop
  have hrz_b : (r * conj y).b = db := by aesop
  have hda2 : 4 * da ^ 2 ≤ y.norm ^ 2 := by
    have h1 : (2 * |da|) ^ 2 ≤ y.norm ^ 2 := by nlinarith [abs_nonneg da]
    have h2 : |da| ^ 2 = da ^ 2 := sq_abs da
    grind
  have hdb2 : 4 * db ^ 2 ≤ y.norm ^ 2 := by
    have h1 : (2 * |db|) ^ 2 ≤ y.norm ^ 2 := by nlinarith [abs_nonneg db]
    have h2 : |db| ^ 2 = db ^ 2 := sq_abs db
    grind
  have hdab : 4 * (da * db) ≤ y.norm ^ 2 := by nlinarith
  have hnorm_rz : 4 * (r * conj y).norm ≤ 3 * y.norm ^ 2 := by
    change 4 * ((r * conj y).a ^ 2 + (r * conj y).a * (r * conj y).b + (r * conj y).b ^ 2) ≤ 3 * y.norm ^ 2
    grind
  rw [norm_mul, norm_conj] at hnorm_rz
  nlinarith

noncomputable instance : EuclideanDomain Eis where
  quotient := edivEis
  quotient_zero x := by simp [edivEis]
  remainder := emodEis
  quotient_mul_add_remainder_eq x y := by simp [emodEis]
  r x y := x.norm.toNat < y.norm.toNat
  r_wellFounded := InvImage.wf (fun x : Eis => x.norm.toNat) Nat.lt_wfRel.wf
  remainder_lt x y hy := by
    have h1 := norm_emod_lt x hy
    have h2 := norm_nonneg (emodEis x y)
    omega
  mul_left_not_lt x y hy := by
    have h1 := norm_pos hy
    have h2 := norm_nonneg x
    have h3 : x.norm ≤ (x * y).norm := by
      rw [norm_mul]; nlinarith
    omega

lemma unit_pow_six (u : Eisˣ) : u.val ^ 6 = 1 := by
  have hmul : (u.val * u.inv).norm = (1 : Eis).norm := by
    rw [u.val_inv]
  rw [norm_mul] at hmul
  have hn1 : u.val.norm = 1 := by
    have h0 : (1 : Eis).norm = 1 := by simp [norm]
    rw [h0] at hmul
    have ha := norm_nonneg u.val
    have hpm := Int.eq_one_or_neg_one_of_mul_eq_one hmul
    omega
  set x : Eis := u.val
  have hsq : (2 * x.a + x.b) ^ 2 + 3 * x.b ^ 2 = 4 := by
    unfold norm at hn1; nlinarith
  have hb_cases : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by
    have hlo : -2 < x.b := by nlinarith
    have hhi : x.b < 2 := by nlinarith
    omega
  rcases hb_cases with hb | hb | hb
  · have ha_cases : x.a = 0 ∨ x.a = 1 := by
      have hlo : -1 < x.a := by nlinarith
      have hhi : x.a < 2 := by nlinarith
      omega
    rcases ha_cases with ha | ha
    · have hx : x = ⟨0, -1⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide
    · have hx : x = ⟨1, -1⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide
  · have ha_cases : x.a = -1 ∨ x.a = 1 := by
      have hlo : -2 < x.a := by nlinarith
      have hhi : x.a < 2 := by nlinarith
      have hne : x.a ≠ 0 := by grind
      omega
    rcases ha_cases with ha | ha
    · have hx : x = ⟨-1, 0⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide
    · have hx : x = ⟨1, 0⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide
  · have ha_cases : x.a = -1 ∨ x.a = 0 := by
      have hlo : -2 < x.a := by nlinarith
      have hhi : x.a < 1 := by nlinarith
      omega
    rcases ha_cases with ha | ha
    · have hx : x = ⟨-1, 1⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide
    · have hx : x = ⟨0, 1⟩ := by apply mk_eq <;> assumption
      rw [hx]; decide

end Eis

lemma prime_case_ge_five {A p w : ℕ} (hA : 1 < A) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hw_odd : w % 2 = 1) (heq : 3 * w ^ 2 + 1 = 4 * (A ^ 2) ^ p) : False := by
  set t : ℤ := ((1 : ℤ) - (w : ℤ)) / 2
  have ht2 : 2 * t = 1 - (w : ℤ) := by omega
  set α : Eis := ⟨t, (w : ℤ)⟩
  have htr_α : α.tr = 1 := by grind [Eis.tr]
  have hnorm_α : α.norm = ((A : ℤ) ^ 2) ^ p := by
    have h4 : 4 * α.norm = 3 * (w : ℤ) ^ 2 + 1 := by grind [Eis.norm]
    grind
  have hsum : α + Eis.conj α = 1 := by simp_all [Eis.add_conj]
  let : GCDMonoid Eis := EuclideanDomain.gcdMonoid Eis
  have hgcd : IsUnit (gcd α (Eis.conj α)) :=
    isUnit_of_dvd_one (hsum ▸ dvd_add (gcd_dvd_left α _) (gcd_dvd_right α _))
  have hprod : α * Eis.conj α = (((A : ℤ) ^ 2 : ℤ) : Eis) ^ p := by simp_all [Eis.mul_conj]
  obtain ⟨β₀, hassoc⟩ := exists_associated_pow_of_mul_eq_pow hgcd hprod
  obtain ⟨u, hu⟩ := hassoc
  -- hu : β₀ ^ p * ↑u = α
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | h
      · omega
      · exact h
    have h3 : p % 3 ≠ 0 := by
      intro h3
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hex_β : ∃ β : Eis, β ^ p = α := by
    rcases hp6 with h1 | h5
    · refine ⟨β₀ * (u : Eis), ?_⟩
      rw [mul_pow, ← hu]
      congr 1
      have hdiv : p = 6 * (p / 6) + 1 := by omega
      rw [hdiv, pow_add, pow_mul, Eis.unit_pow_six, one_pow, one_mul, pow_one]
    · set v : Eis := u.inv
      refine ⟨β₀ * v, ?_⟩
      rw [mul_pow, ← hu]
      congr 1
      have hdiv : p = 6 * (p / 6) + 5 := by omega
      have hu6 : v ^ 6 = 1 := Eis.unit_pow_six u⁻¹
      have hvu : v * u.val = 1 := u.inv_val
      have h5' : v ^ 5 = u.val := by grind
      rw [hdiv, pow_add, pow_mul, hu6, one_pow, one_mul, h5']
  obtain ⟨β, hβp⟩ := hex_β
  set s : ℤ := β.tr
  set q : ℤ := β.norm
  have hq_nonneg : 0 ≤ q := Eis.norm_nonneg β
  have hqp : q ^ p = ((A : ℤ) ^ 2) ^ p := by grind [Eis.norm_pow]
  have hq_eq : q = (A : ℤ) ^ 2 := by
    have hA2 : 0 ≤ (A : ℤ) ^ 2 := by positivity
    have h_inj : ∀ x y : ℕ, x ^ p = y ^ p → x = y := fun x y h =>
      Nat.pow_left_injective hp.ne_zero h
    have hnat : q.toNat ^ p = (A ^ 2) ^ p := by grind
    grind
  have hq4 : 4 ≤ q := by nlinarith
  -- Define S n = (β ^ n).tr
  let S : ℕ → ℤ := fun n => (β ^ n).tr
  have hS0 : S 0 = 2 := by simp [S, Eis.tr]
  have hS1 : S 1 = s := by simp [S, s]
  have hS_rec : ∀ n : ℕ, S (n + 2) = s * S (n + 1) - q * S n := by
    intro n
    dsimp only [S]
    have hpow : β ^ (n + 2) = (s : Eis) * β ^ (n + 1) - (q : Eis) * β ^ n := by grind [Eis.sq_eq_tr_sub_norm]
    rw [hpow, Eis.tr_sub, Eis.tr_intCast_mul, Eis.tr_intCast_mul]
  have hSp : S p = 1 := by grind
  -- 1. s | S (2*k + 1) for all k
  have hs_dvd_odd : ∀ k : ℕ, s ∣ S (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp [hS1]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hS_rec]
      exact dvd_sub (dvd_mul_right s _) (dvd_mul_of_dvd_right ih q)
  have hs_dvd_1 : s ∣ 1 := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hp_odd
    grind
  have hs_pm : s = 1 ∨ s = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hs_dvd_1)
  -- 2. q | S n - s ^ n for all n >= 1
  have hS_mod_q : ∀ n : ℕ, 1 ≤ n → q ∣ S n - s ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 1 => simp [hS1]
      | 2 =>
        have hS2 : S 2 = s ^ 2 - 2 * q := by grind
        rw [hS2]
        exact ⟨-2, by ring⟩
      | k + 3 =>
        have h1 := ih (k + 2) (by omega) (by omega)
        obtain ⟨c1, hc1⟩ := h1
        have hrec := hS_rec (k + 1)
        refine ⟨s * c1 - S (k + 1), ?_⟩
        calc S (k + 3) - s ^ (k + 3)
            = s * S (k + 2) - q * S (k + 1) - s * s ^ (k + 2) := by grind
          _ = s * (S (k + 2) - s ^ (k + 2)) - q * S (k + 1) := by ring
          _ = s * (q * c1) - q * S (k + 1) := by rw [hc1]
          _ = q * (s * c1 - S (k + 1)) := by ring
  -- Rule out s = -1
  have hs_eq_one : s = 1 := by
    rcases hs_pm with h1 | hm1
    · exact h1
    · have hdiv := hS_mod_q p (by omega)
      rw [hSp, hm1] at hdiv
      have hpow : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow (hp.odd_of_ne_two (by omega))
      rw [hpow] at hdiv
      have hq2 : q ∣ 2 := by simpa using hdiv
      have hle := Int.le_of_dvd (by norm_num) hq2
      omega
  -- 3. With s = 1, q^2 | S n - (1 - n * q) for all n >= 2
  have hS_mod_q2 : ∀ n : ℕ, 2 ≤ n → q ^ 2 ∣ S n - (1 - (n : ℤ) * q) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hS2 : S 2 = 1 - 2 * q := by grind
      rw [hS2]; simp
    | succ k hk ih =>
      obtain ⟨c, hc⟩ := ih
      have hkm1 : q ∣ S (k - 1) - 1 := by
        have := hS_mod_q (k - 1) (by omega)
        rwa [hs_eq_one, one_pow] at this
      obtain ⟨d, hd⟩ := hkm1
      have hrec : S (k + 1) = S k - q * S (k - 1) := by grind
      refine ⟨c - d, ?_⟩
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk1, hrec]
      calc S k - q * S (k - 1) - (1 - ((k : ℤ) + 1) * q)
          = (S k - (1 - (k : ℤ) * q)) - q * (S (k - 1) - 1) := by ring
        _ = q ^ 2 * c - q * (q * d) := by rw [hc, hd]
        _ = q ^ 2 * (c - d) := by ring
  have hfinal := hS_mod_q2 p (by omega)
  rw [hSp] at hfinal
  have hq2_dvd : q ^ 2 ∣ (p : ℤ) * q := by grind
  have hq_dvd_p : q ∣ (p : ℤ) := by
    obtain ⟨c, hc⟩ := hq2_dvd
    refine ⟨c, ?_⟩
    nlinarith
  have hA2_dvd_p : A ^ 2 ∣ p := by
    rw [hq_eq] at hq_dvd_p
    exact_mod_cast hq_dvd_p
  have hA_dvd_p : A ∣ p := dvd_trans (dvd_pow_self A (by decide : 2 ≠ 0)) hA2_dvd_p
  rcases hp.eq_one_or_self_of_dvd A hA_dvd_p with h1 | hpA
  · omega
  · rw [hpA] at hA2_dvd_p
    have hle := Nat.le_of_dvd hp.pos hA2_dvd_p
    nlinarith [hp.two_le]

end OeisA001570H2

theorem OMA.solution : OMA.R_oeis_a001570_R1.H2 := by
  intro a b u v ha hb hodd hu hv
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  obtain ⟨m, hm⟩ := hpb
  have hm_pos : 0 < m := by grind
  have hp_ne2 : p ≠ 2 := by grind
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  set A : ℕ := a ^ m
  have hA : 1 < A := one_lt_pow₀ ha (by omega)
  have hab : a ^ b = A ^ p := by
    rw [hm, mul_comm, pow_mul]
  rw [hab] at hu hv
  set w : ℕ := u * v
  have hprod : 3 * w ^ 2 + 1 = 4 * (A ^ 2) ^ p := by
    have h1 : 2 * A ^ p = u ^ 2 + 1 := by omega
    have h3z : 3 * ((u : ℤ) * (v : ℤ)) ^ 2 + 1 = 4 * ((A : ℤ) ^ p) ^ 2 := by nlinarith
    have h4z : ((A : ℤ) ^ p) ^ 2 = ((A : ℤ) ^ 2) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
    grind
  have hw_odd : w % 2 = 1 := by
    have : (3 * w ^ 2 + 1) % 2 = 0 := by rw [hprod]; omega
    have hsq := Nat.pow_mod w 2 2
    grind
  by_cases hp3eq : p = 3
  · subst hp3eq
    set t : ℕ := w / 2
    have hwt : w = 2 * t + 1 := by omega
    have ht_pos : 0 < t := by
      by_contra ht0
      have : t = 0 := by omega
      rw [this] at hwt
      have : w = 1 := by omega
      rw [this] at hprod
      have : 2 ≤ A := by omega
      have hA2 : 4 ≤ A ^ 2 := by nlinarith
      have : 4 ^ 3 ≤ (A ^ 2) ^ 3 := Nat.pow_le_pow_left hA2 3
      omega
    have hcube : t ^ 3 + (A ^ 2) ^ 3 = (t + 1) ^ 3 := by grind
    exact fermatLastTheoremThree t (A ^ 2) (t + 1) (by omega) (by positivity) (by omega) hcube
  · have hp5 : 5 ≤ p := by
      have : p ≠ 4 := fun h4 => by grind
      omega
    exact OeisA001570H2.prime_case_ge_five hA hp hp5 hw_odd hprod
