import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @longvvy
/-!
The Vieta descent for shifted components is inspired by the merged
Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.
Here one component is three times a factor. This rules out the parabolic
row and forces either the first cubic term or growth of degree four in
the quotient. A divisor bound excludes the latter. In the cubic case a
second integral parameter gives a small finite congruence certificate.
-/

namespace CrystalThree

private lemma jump (a b k : ℤ) (ha : 1 < a) (hab : a ≤ b)
    (he : (a + b - 1)^2 = k*a*b) :
    ∃ c : ℤ, 1 ≤ c ∧ c < a ∧ b + c = (k-2)*a + 2 ∧
      b*c = (a-1)^2 ∧ (c+a-1)^2 = k*c*a := by
  let c := (k-2)*a + 2 - b
  have h : b*c = (a-1)^2 := by dsimp [c]; linear_combination -he
  have h₁ : 0 < c := pos_of_mul_pos_right (by rw [h]; exact sq_pos_of_pos (by omega)) (by omega)
  have h₂ : c < a := by
    by_contra! hca
    nlinarith [mul_le_mul_of_nonneg_left hca (show 0 ≤ b by omega)]
  refine ⟨c, h₁, h₂, by dsimp [c]; ring, h, ?_⟩
  dsimp [c]
  linear_combination he

private lemma sum_dvd (k : ℤ) (a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : (a+b-1)^2 = k*a*b) : k ∣ a+b-1 := by
  suffices h : ∀ m : ℕ, ∀ u v : ℤ, 1 ≤ u → u ≤ (m:ℤ) → u ≤ v →
      (u+v-1)^2 = k*u*v → k ∣ u+v-1 from h a.toNat a b ha (by omega) hab he
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro u v hu hm huv heq
    by_cases h : u = 1
    · subst u
      have hv : v = k := by
        apply mul_right_cancel₀ (show v ≠ 0 by omega)
        nlinarith
      exact ⟨1, by omega⟩
    obtain ⟨c,hc,hcu,hs,_,hec⟩ := jump u v k (by omega) huv heq
    obtain ⟨j,hj⟩ := ih c u hc (by omega) hcu.le hec
    exact ⟨u-j, by linear_combination hs - hj⟩

private lemma factor_sum (a b k : ℤ) (ha : 1 < a) (hb : 1 < b)
    (he : (a+b-1)^2 = k*a*b) :
    ∃ r : ℤ, (2*a-1)*(2*b-1)+1 = (2*a+2*b-2)*r ∧
      2*a+2*b-2 = k*(r+1) := by
  have h : k ∣ a+b-1 := by
    rcases le_total a b with h | h
    · exact sum_dvd k a b (by omega) h he
    · rw [add_comm]
      exact sum_dvd k b a (by omega) h (by linear_combination he)
  obtain ⟨w,hw⟩ := h
  have hab : a*b = (a+b-1)*w := by
    have hk : k ≠ 0 := by
      rintro rfl
      nlinarith [sq_pos_of_pos (show 0 < a+b-1 by omega)]
    apply mul_left_cancel₀ hk
    linear_combination -he + (a+b-1)*hw
  exact ⟨2*w-1, by linear_combination 4*hab, by linear_combination 2*hw⟩

private lemma get_row (x b : ℤ) (hx : 5 ≤ x) (hb : 12 ≤ b)
    (ho : ∃ u : ℤ, 3*x+1 = 2*u) (hv : ∃ v : ℤ, b+1 = 2*v^2)
    (hd : (3*x+1)*(b+1) ∣ (3*x+b)^2) :
    ∃ k r : ℤ, 5 ≤ k ∧ 3*x*b+1 = (3*x+b)*r ∧ 3*x+b = k*(r+1) ∧
      (3*x+b)^2 = k*((3*x+1)*(b+1)) := by
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := hv
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm _ k] at hk
  have h₃ : 3 ≤ k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show k ≤ 2 by omega)
      (show 0 ≤ (3*x+1)*(b+1) by nlinarith)
    nlinarith [sq_nonneg (3*x-b), mul_nonneg (show 0 ≤ 3*x-5 by omega) (show 0 ≤ b-5 by omega)]
  have hk5 : 5 ≤ k := by
    have hmod : (3*x+b)^2 % 3 = (k*((3*x+1)*(b+1))) % 3 := congrArg (· % 3) hk
    have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by
      have e : v^2 % 3 = 0 ∨ v^2 % 3 = 1 := by
        rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with h|h|h <;>
          rw [sq, Int.mul_emod, h] <;> decide
      omega
    by_contra! h
    rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl <;>
      rcases hb3 with h|h <;>
      simp [sq,Int.add_emod,Int.mul_emod,h] at hmod
  have he : (u+v^2-1)^2 = k*u*v^2 := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    calc
      4*(u+v^2-1)^2 = (2*u+2*v^2-2)^2 := by ring
      _ = k*(2*u*(2*v^2)) := by rw [←hu,←hv]; convert hk using 1; ring
      _ = _ := by ring
  obtain ⟨r,h₁,h₂⟩ := factor_sum u (v^2) k (by omega) (by omega) he
  rw [←hu,←hv] at h₁ h₂
  have heq : 3*x+1+(b+1)-2 = 3*x+b := by ring
  rw [heq] at h₁ h₂
  simp only [add_sub_cancel_right] at h₁
  exact ⟨k,r,hk5,h₁,h₂,hk⟩


set_option maxHeartbeats 1800000 in
private lemma row_gap (g b P : ℤ) (hg : 5 ≤ g) (hb : 3*g ≤ b)
    (hu : ∃ u : ℤ, 3*g+1 = 2*u) (hv : ∃ v : ℤ, b+1 = 2*v)
    (hP : 80 ≤ P) (he : (3*g+b)^2 = P*((3*g+1)*(b+1))) :
    2*b = 9*g^2-6*g-1 ∨ 3*P^4 ≤ 2*(3*g+b) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have h : (u+v-1)^2 = P*u*v := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    calc
      4*(u+v-1)^2 = (2*u+2*v-2)^2 := by ring
      _ = P*(2*u*(2*v)) := by rw [←hu,←hv]; convert he using 1; ring
      _ = _ := by ring
  obtain ⟨w,hw,hwu,ha,hm,h'⟩ := jump u v P (by omega) (by omega) h
  by_cases h1 : w = 1
  · left
    subst w
    nlinarith [congrArg (fun n : ℤ => n^2) hu]
  right
  obtain ⟨r,hr,hrw,hb',hm',h''⟩ := jump w u P (by omega) hwu.le h'
  have hr1 : 1 < r := by
    by_contra! hn
    have hr0 : r = 1 := by omega
    rw [hr0,mul_one] at hm'
    have hl : (w-1)^2 % 3 = 0 ∨ (w-1)^2 % 3 = 1 := by
      rcases (show (w-1)%3=0 ∨ (w-1)%3=1 ∨ (w-1)%3=2 by omega) with hh|hh|hh <;>
        rw [sq, Int.mul_emod, hh] <;> decide
    omega
  obtain ⟨s,hs,hsr,hc,hm'',_⟩ := jump r w P hr1 hrw.le h''
  have hrP : P-3 ≤ r := by
    have : w ≤ (r-1)^2 := by nlinarith only [hm'', mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ s-1 by omega)]
    by_contra! hn
    nlinarith only [this,hc,hsr,hr1, mul_pos (show 0 < P-3-r by omega) (show 0 < r by omega)]
  have hwP : (P-3)^2 ≤ w := by
    nlinarith only [hc,hsr,mul_le_mul_of_nonneg_left hrP (show 0 ≤ P-3 by omega)]
  have huP : (P-3)^3 ≤ u := by
    nlinarith only [hb',hrw,mul_le_mul_of_nonneg_left hwP (show 0 ≤ P-3 by omega)]
  have hvP : (P-3)^4 ≤ v := by
    nlinarith only [ha,hwu,mul_le_mul_of_nonneg_left huP (show 0 ≤ P-3 by omega)]
  have hpow := pow_le_pow_left₀ (show (0:ℤ) ≤ 15*P by omega)
    (show 15*P ≤ 16*(P-3) by omega) 4
  nlinarith only [hvP,hpow,hg,hv,sq_nonneg (P^2)]

private lemma divisor (g y z Q s r A B D : ℤ)
    (ha : A = 3*g+y*z) (hb : B = g*y+3*z) (hd : D = y^2-9)
    (hs : 3*g*(y*z)+1 = A*s) (hr : 3*z*(g*y)+1 = B*r)
    (hq : B = Q*(r+1)) : A ∣ D*(D^2-9*y^2*Q^2) := by
  have h₁ : A ∣ (3*g)^2-1 := ⟨3*g-s, by linear_combination -hs - 3*g*ha⟩
  have h₂ : A ∣ B*(B-Q) := ⟨Q*s, by linear_combination B*hq - Q*hr + Q*hs⟩
  have h₃ : A ∣ D*g*(D*g-y*Q) := by
    have ht : D*g = y*B-3*A := by linear_combination g*hd - y*hb + 3*ha
    rw [ht]
    obtain ⟨k,hk⟩ := h₂
    exact ⟨y^2*k-6*y*B+3*y*Q+9*A, by linear_combination y^2*hk⟩
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨k,hk⟩ := h₃
  have h₄ : A ∣ D*(D*g-y*Q) :=
    ⟨9*g*k-D*(D*g-y*Q)*j, by linear_combination 9*g*hk - D*(D*g-y*Q)*hj⟩
  obtain ⟨l,hl⟩ := h₄
  exact ⟨9*l*(D*g+y*Q)-D^3*j, by linear_combination 9*(D*g+y*Q)*hl - D^3*hj⟩


set_option maxHeartbeats 1500000 in
private lemma small_row (g y z P Q s r : ℤ) (hg : 5 ≤ g) (hy : 17 ≤ y)
    (hz : 0 < z) (hp : 80 ≤ P) (hq : 5 ≤ Q)
    (hs : 3*g*(y*z)+1 = (3*g+y*z)*s) (hr : 3*z*(g*y)+1 = (g*y+3*z)*r)
    (hB : g*y+3*z = Q*(r+1)) (h₁ : y^2 ≤ 4*P) (h₂ : y^2*Q ≤ 18*P)
    (hbig : 3*P^4 ≤ 2*(3*g+y*z)) : False := by
  let A := 3*g+y*z
  let D := y^2-9
  have hA : 0 < A := by
    dsimp [A]
    have : 0 < g := by omega
    have : 0 < y := by omega
    positivity
  have hD : 0 < D := by dsimp [D]; nlinarith
  have dvd := divisor g y z Q s r A (g*y+3*z) D rfl rfl rfl hs hr hB
  have he : D ≠ 3*y*Q := by
    intro e
    have h : y ∣ 9 := ⟨y-3*Q, by dsimp [D] at e; linear_combination -e⟩
    have := Int.le_of_dvd (by decide : (0:ℤ) < 9) h
    omega
  change 3*P^4 ≤ 2*A at hbig
  have hy0 : 0 < y := by omega
  have hQ0 : 0 < Q := by omega
  have hP0 : 0 < P := by omega
  rcases lt_or_gt_of_ne he with hl|hl
  · have hneg : D^2 < 9*y^2*Q^2 := by nlinarith [sq_lt_sq' (by nlinarith : -(3*y*Q) < D) hl]
    have hk := Int.le_of_dvd (neg_pos.mpr (mul_neg_of_pos_of_neg hD (sub_neg.mpr hneg))) (dvd_neg.mpr dvd)
    have hpow := pow_le_pow_left₀ (show 0 ≤ y^2*Q by positivity) h₂ 2
    have hmul := mul_le_mul_of_nonneg_right (show D ≤ y^2 by dsimp [D]; omega)
      (show 0 ≤ 9*y^2*Q^2 by positivity)
    have hu : A ≤ 2916*P^2 := by nlinarith [show 0 < D^3 by positivity]
    nlinarith [mul_le_mul_of_nonneg_right (show 6400 ≤ P^2 by nlinarith) (sq_nonneg P)]
  · have hpos : 9*y^2*Q^2 < D^2 := by nlinarith [sq_lt_sq' (by nlinarith : -D < 3*y*Q) hl]
    have hk := Int.le_of_dvd (mul_pos hD (sub_pos.mpr hpos)) dvd
    have hpow := pow_le_pow_left₀ hD.le (show D ≤ 4*P by dsimp [D]; omega) 3
    have hu : A ≤ 64*P^3 := by nlinarith [show 0 ≤ D*(9*y^2*Q^2) by positivity]
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ P^3 by positivity)]

private lemma balance (a b Q : ℤ) (ha : 0 < a) (hab : a ≤ b) (hq : 5 ≤ Q)
    (he : (a+b)^2 = Q*((a+1)*(b+1))) : 5*a ≤ 2*b ∧ Q*a ≤ 2*b := by
  have hb : 0 < b := by omega
  have h : 5*(a*b) ≤ (a+b)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ a*b by positivity)]
  have hlt : 5*a ≤ 2*b := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ 5*a-2*b by omega) (show 0 ≤ 2*b-a by omega)]
  have half : Q*a ≤ 2*b := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith [mul_le_mul_of_nonneg_right hlt ha.le,mul_le_mul_of_nonneg_right hlt hb.le]
  exact ⟨hlt,half⟩


/-- The cubic left after removing the nonzero factor g from the second equation. -/
private def cubic (g y d : ℤ) : ℤ :=
  let C := 2*y-3
  let L := 27*g+2*y^2-18
  let Z := 27*g-18
  C*L*(g*L-6) - d*(g*y+1)*(g*Z+C) - 9*(Z+y*(g*Z+C))

private def excludes (y d : ℤ) (m : ℕ) : Bool :=
  decide (0 < m) && (List.range m).all fun i => decide (cubic i y d % m ≠ 0)

private def certified (y d : ℤ) : Bool :=
  [3,11,17,13,7,23,19,41,31,53,43,37,61,29,139].any (excludes y d)

private lemma cert_sound {y d : ℤ} (hc : certified y d = true) (g : ℤ) :
    cubic g y d ≠ 0 := by
  obtain ⟨m,_,hm⟩ := List.any_eq_true.mp hc
  obtain ⟨hpos,ht⟩ := Bool.and_eq_true_iff.mp hm
  have hm0 : 0 < (m:ℤ) := by exact_mod_cast (of_decide_eq_true hpos : 0 < m)
  have hi := Int.emod_nonneg g hm0.ne'
  have hi' := Int.emod_lt_of_pos g hm0
  have test := List.all_eq_true.mp ht (g % m).toNat (List.mem_range.mpr (by omega))
  have hne : cubic (g % m) y d % m ≠ 0 := by
    have e := of_decide_eq_true test
    rw [Int.toNat_of_nonneg hi] at e
    exact e
  have e : cubic (g % m) y d ≡ cubic g y d [ZMOD (m:ℤ)] := by
    have hg := Int.mod_modEq g (m:ℤ)
    unfold cubic
    dsimp only
    repeat' first | exact hg | exact Int.ModEq.refl _ | apply Int.ModEq.sub |
      apply Int.ModEq.add | apply Int.ModEq.mul
  intro h
  rw [h] at e
  exact hne (e.eq.trans (Int.zero_emod _))

/-- Enumerate divisors using the complementary divisor, which is at most n/17. -/
private def verifyD (d : ℤ) : Bool :=
  let n := (729+54*d-d^2).natAbs
  decide (n ≠ 0) && (List.range (n / 17 + 1)).all fun j =>
    let y : ℤ := (n / j : ℕ)
    if 0 < j ∧ n % j = 0 ∧ 17 ≤ y ∧ y % 3 ≠ 0 ∧ (y % 8 = 1 ∨ y % 8 = 7)
    then certified y d else true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma finite_check : (List.range 54).all (fun i => verifyD (2*(i:ℤ)+1)) = true := by
  decide +kernel

private lemma cubic_impossible (g y d : ℤ) (hy : 17 ≤ y) (hy3 : y%3 ≠ 0)
    (hy8 : y%8 = 1 ∨ y%8 = 7) (hd : 0 < d) (hd' : d < 108) (ho : d%2 = 1)
    (hdiv : y ∣ 729+54*d-d^2) : cubic g y d ≠ 0 := by
  let n := (729+54*d-d^2).natAbs
  have htest : verifyD d = true := by
    have h := List.all_eq_true.mp finite_check (d/2).toNat (List.mem_range.mpr (by omega))
    rwa [show 2*(((d/2).toNat):ℤ)+1 = d by omega] at h
  obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp htest
  have hn0 : n ≠ 0 := of_decide_eq_true hn
  have hv : y.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr hdiv
  let j := n / y.natAbs
  have hj : n / j = y.natAbs := Nat.div_div_self hv hn0
  have hm : j * y.natAbs = n := Nat.div_mul_cancel hv
  have hj0 : 0 < j := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hv) (by omega)
  have hjn : j ≤ n / 17 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (hm ▸ Nat.mul_le_mul_left j (show 17 ≤ y.natAbs by omega))
  have hv' : n % j = 0 := Nat.mod_eq_zero_of_dvd ⟨y.natAbs,hm.symm⟩
  have hh := List.all_eq_true.mp ht j (List.mem_range.mpr (by omega))
  change (if 0 < j ∧ n % j = 0 ∧ 17 ≤ ((n / j : ℕ):ℤ) ∧ ((n / j : ℕ):ℤ) % 3 ≠ 0 ∧
      (((n / j : ℕ):ℤ) % 8 = 1 ∨ ((n / j : ℕ):ℤ) % 8 = 7)
    then certified ((n / j : ℕ):ℤ) d else true) = true at hh
  rw [hj,Int.natAbs_of_nonneg (show 0 ≤ y by omega),if_pos ⟨hj0,hv',hy,hy3,hy8⟩] at hh
  exact cert_sound hh g


set_option maxHeartbeats 1600000 in
private lemma cubic_case (g y z Q r : ℤ) (hg : 5 ≤ g) (hy : 17 ≤ y)
    (hy3 : y%3 ≠ 0) (hy8 : y%8 = 1 ∨ y%8 = 7) (hgo : g%2 = 1)
    (hq : 5 ≤ Q) (hlim : Q*(g*y) ≤ 2*(3*z))
    (hr : 3*z*(g*y)+1 = (g*y+3*z)*r)
    (hB : g*y+3*z = Q*(r+1))
    (he : (3*z+g*y)^2 = Q*((3*z+1)*(g*y+1)))
    (hc : 2*(y*z) = 9*g^2-6*g-1) : False := by
  -- Modulo g we have 3r = -2y, and Q r(r+1) = 1.
  have h₀ : g ∣ 3*r+2*y :=
    ⟨2*y^2*r-6*y^2*z+27*g*r-18*r, by linear_combination 2*y*hr + 3*r*hc⟩
  obtain ⟨w,hw⟩ := h₀
  have hv : Q*r*(r+1)-1 = g*(3*y*z) := by linear_combination -hr - r*hB
  have hdv : g ∣ 2*y*(2*y-3)*Q-9 :=
    ⟨w*(2*y-3-3*r)*Q+27*y*z, by linear_combination (2*y-3-3*r)*Q*hw + 9*hv⟩
  obtain ⟨d,hd⟩ := hdv
  have hy0 : 0 < y := by omega
  have hg0 : 0 < g := by omega
  have hq0 : 0 < Q := by omega
  have hd0 : 0 < d := by
    apply pos_of_mul_pos_right _ hg0.le
    nlinarith only [hd, mul_le_mul_of_nonneg_right hq
      (show 0 ≤ 2*y*(2*y-3) by nlinarith only [hy]),hy]
  have hd1 : d < 108 := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    apply lt_of_mul_lt_mul_left _ hg0.le
    nlinarith only [hd, mul_le_mul_of_nonneg_right hlim hy0.le,hc,hg,
      congrArg (fun a : ℤ => g*a) hd, show 0 < g*y*Q by positivity]
  have ho : d%2 = 1 := by
    have hm := congrArg (fun t : ℤ => t%2) hd
    change (2*y*(2*y-3)*Q-9)%2 = g*d%2 at hm
    rw [Int.mul_emod g d, hgo] at hm
    have h : 2*y*(2*y-3)*Q = 2*(y*(2*y-3)*Q) := by ring
    rw [h] at hm
    omega
  have hdiv : y ∣ 729+54*d-d^2 :=
    ⟨2*z*d^2-2*(2*y-3)*Q*(9*g*d-81-6*d), by
      linear_combination -(d^2)*hc + (9*g*d-81-6*d)*hd⟩
  apply cubic_impossible g y d hy hy3 hy8 hd0 hd1 ho hdiv
  apply mul_left_cancel₀ hg0.ne'
  have hL : g*(27*g+2*y^2-18)-3 = 2*y*(3*z+g*y) := by linear_combination -3*hc
  have hZ : g*(27*g-18)+(2*y-3) = 2*y*(3*z+1) := by linear_combination -3*hc
  unfold cubic
  dsimp only
  calc
    _ = (2*y-3)*(g*(27*g+2*y^2-18)-3)^2 -
        (g*d+9)*(g*y+1)*(g*(27*g-18)+(2*y-3)) := by ring
    _ = _ := by
      rw [hL,hZ,show g*d+9 = 2*y*(2*y-3)*Q by linarith only [hd]]
      linear_combination (2*y-3)*(2*y)^2*he


set_option maxHeartbeats 1200000 in
private lemma impossible (g y z p q : ℤ)
    (hg : 5 ≤ g) (hy : 17 ≤ y) (hgo : g%2 = 1) (hzo : z%2 = 1)
    (hy3 : y%3 ≠ 0) (hy8 : y%8 = 1 ∨ y%8 = 7) (hord : g*y ≤ 3*z)
    (hv : y*z+1 = 2*q^2) (hu : g*y+1 = 2*p^2)
    (hf : (3*g+1)*(y*z+1) ∣ (3*g+y*z)^2)
    (hh : (3*z+1)*(g*y+1) ∣ (3*z+g*y)^2) : False := by
  have hg0 : 0 < g := by omega
  have hy0 : 0 < y := by omega
  have hgy : 12 ≤ g*y := by nlinarith
  have hz : 5 ≤ z := by nlinarith
  have hz0 : 0 < z := by omega
  have hyz : 3*g ≤ y*z := by nlinarith
  have heven : ∃ u : ℤ, 3*g+1 = 2*u := ⟨(3*g+1)/2, by omega⟩
  obtain ⟨P,s,hp,hs,hA,hP⟩ := get_row g (y*z) hg (by omega) heven ⟨q,hv⟩ hf
  obtain ⟨Q,r,hq,hr,hB,hQ⟩ := get_row z (g*y) hz hgy
    ⟨(3*z+1)/2, by omega⟩ ⟨p,hu⟩ hh
  rw [add_comm (3*z) (g*y)] at hr hB
  have hQ' : (g*y+3*z)^2 = Q*((g*y+1)*(3*z+1)) := by
    rw [add_comm (g*y) (3*z),mul_comm (g*y+1)]; exact hQ
  obtain ⟨hbal,hlim⟩ := balance (g*y) (3*z) Q (by omega) hord hq hQ'
  have hsa : s+1 ≤ 3*g := by
    have : s < 3*g := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 3*g+y*z by omega)
      nlinarith only [hs,hg]
    omega
  have hbound : y*z ≤ 3*g*P := by
    nlinarith only [hg,hA,mul_le_mul_of_nonneg_left hsa (show 0 ≤ P by omega)]
  have hlow : 5*y^2 ≤ 18*P := by
    apply le_of_mul_le_mul_left _ hg0
    nlinarith only [hbound,mul_le_mul_of_nonneg_right hbal hy0.le]
  have hp80 : 80 ≤ P := by nlinarith only [hlow,hy]
  have htwo : y^2*Q ≤ 18*P := by
    apply le_of_mul_le_mul_left _ hg0
    nlinarith only [hbound,mul_le_mul_of_nonneg_right hlim hy0.le]
  rcases row_gap g (y*z) P hg hyz heven ⟨q^2,hv⟩ hp80 hP with hc|hbig
  · exact cubic_case g y z Q r hg hy hy3 hy8 hgo hq hlim hr hB hQ hc
  · exact small_row g y z P Q s r hg hy hz0 hp80 hq hs hr hB (by omega) htwo hbig

end CrystalThree

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g y z p q hg hy hgo _ hzo hord hcop hg8 hy8 _ hv hu hf hh
  have hy3 : y%3 ≠ 0 := by
    intro h
    have := Nat.dvd_gcd (dvd_refl 3) (Nat.dvd_of_mod_eq_zero h)
    rw [hcop.gcd_eq_one] at this
    omega
  have h17 : 17 ≤ y := by omega
  have h5 : 5 ≤ g := by omega
  rw [mul_comm g 3] at hf
  rw [mul_comm (g*y+1) (3*z+1),add_comm (g*y) (3*z)] at hh
  exfalso
  apply CrystalThree.impossible g y z p q
  · exact_mod_cast h5
  · exact_mod_cast h17
  · exact_mod_cast Nat.odd_iff.mp hgo
  · exact_mod_cast Nat.odd_iff.mp hzo
  · exact_mod_cast hy3
  · exact_mod_cast hy8
  · exact_mod_cast hord
  · exact_mod_cast hv
  · exact_mod_cast hu
  · exact_mod_cast hf
  · exact_mod_cast hh
