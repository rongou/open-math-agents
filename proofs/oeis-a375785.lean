import OMAStatements.S_oeis_a375785

-- Credit: @qu1r0ra

namespace OMA.CuboidParity

private lemma q1 (n : ℕ) (hn : 0 < n) :
    Even (3 * n ^ 2).divisors.card := by
  have hN : 3 * n ^ 2 ≠ 0 := by positivity
  have hp : Nat.Prime 3 := by decide
  have h₃ : 3 ∈ (3 * n ^ 2).primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨hp, ⟨n ^ 2, rfl⟩, hN⟩
  have hfactor : (3 * n ^ 2).factorization 3 + 1 = 2 * (n.factorization 3 + 1) := by
    rw [Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow,
      Finsupp.add_apply, hp.factorization_self, Finsupp.smul_apply, nsmul_eq_mul]
    omega
  rw [Nat.card_divisors hN, even_iff_two_dvd]
  exact (show 2 ∣ (3 * n ^ 2).factorization 3 + 1 by
    rw [hfactor]; exact dvd_mul_right _ _).trans
      (Finset.dvd_prod_of_mem (fun p => (3 * n ^ 2).factorization p + 1) h₃)

private lemma q2 (n : ℕ) (hn : 0 < n) :
    Even (((3 * n ^ 2).divisors.filter Odd).card) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hN : 3 * n ^ 2 ≠ 0 := by positivity
    by_cases h : Odd n
    · have hprod : Odd (3 * n ^ 2) := (by decide : Odd (3 : ℕ)).mul h.pow
      have hall : (3 * n ^ 2).divisors.filter Odd = (3 * n ^ 2).divisors := by
        exact Finset.filter_eq_self.mpr fun d hd => hprod.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
      rw [hall]
      exact q1 n hn
    · have he : n % 2 = 0 := by
        rw [Nat.odd_iff] at h
        omega
      let k := n / 2
      have hnk : n = 2 * k := by dsimp [k]; omega
      have hk : 0 < k := by omega
      have hkn : k < n := by omega
      have hK : 3 * k ^ 2 ≠ 0 := by positivity
      have heq : (3 * n ^ 2).divisors.filter Odd = (3 * k ^ 2).divisors.filter Odd := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd, _⟩, ho⟩
          have hmul : 2 ^ 2 * (3 * k ^ 2) = 3 * n ^ 2 := by rw [hnk]; ring
          exact ⟨⟨(ho.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left
            (hmul.symm ▸ hd), hK⟩, ho⟩
        · rintro ⟨⟨hd, _⟩, ho⟩
          refine ⟨⟨dvd_trans hd ?_, hN⟩, ho⟩
          refine ⟨4, ?_⟩
          rw [hnk]
          ring
      rw [heq]
      exact ih k hkn hk

private def q3 (p : ℕ × ℕ) : ℕ := if Odd p.1 then p.1 else p.2

private def q4 (N d : ℕ) : ℕ × ℕ := (min d (N / d), max d (N / d))

theorem q5 (n : ℕ) (hn : 0 < n) :
    Even ((((Finset.Icc 1 (3 * n ^ 2)) ×ˢ (Finset.Icc 1 (3 * n ^ 2))).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ p.1 * p.2 = 3 * n ^ 2 ∧ p.1 % 2 ≠ p.2 % 2).card) := by
  classical
  let N := 3 * n ^ 2
  have hN : 0 < N := by dsimp [N]; positivity
  let F := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ p.1 * p.2 = N ∧ p.1 % 2 ≠ p.2 % 2
  change Even F.card
  have memF {a b : ℕ} : (a,b) ∈ F ↔ 0 < a ∧ 0 < b ∧ a ≤ b ∧ a * b = N ∧ a % 2 ≠ b % 2 := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst, Prod.snd]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hs, heq, hp⟩
      exact ⟨ha, hb, hs, heq, hp⟩
    · rintro ⟨ha, hb, hs, heq, hp⟩
      have haN : a ≤ N := by nlinarith
      have hbN : b ≤ N := by nlinarith
      exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hs, heq, hp⟩
  by_cases he : N % 2 = 0
  · suffices hcard : F.card = (N.divisors.filter Odd).card by
      rw [hcard]
      exact q2 n hn
    have memD {d : ℕ} : d ∈ N.divisors.filter Odd ↔ d ∣ N ∧ Odd d := by
      simp [Nat.mem_divisors, hN.ne']
    refine Finset.card_bij'
      (fun p _ => q3 p) (fun d _ => q4 N d) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hp
      obtain ⟨_, _, _, hab, hp⟩ := memF.mp hp
      apply memD.mpr
      by_cases ha : Odd a
      · exact ⟨by simpa [q3, ha, ← hab] using dvd_mul_right a b,
          by simpa [q3, ha] using ha⟩
      · have hb : Odd b := by rw [Nat.odd_iff] at ha ⊢; omega
        exact ⟨by simpa [q3, ha, ← hab] using dvd_mul_left b a,
          by simpa [q3, ha] using hb⟩
    · intro d hd
      obtain ⟨hdiv, ho⟩ := memD.mp hd
      have hd0 : 0 < d := ho.pos
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdiv
      have hq : 0 < N / d := by
        apply Nat.pos_of_ne_zero
        intro hzero
        exact hN.ne' (by simpa [hzero] using hmul.symm)
      have hqmod : (N / d) % 2 = 0 := by
        have hh := congrArg (fun m : ℕ => m % 2) hmul
        simpa [Nat.mul_mod, Nat.odd_iff.mp ho, he] using hh
      by_cases hle : d ≤ N / d
      · unfold q4
        rw [min_eq_left hle, max_eq_right hle]
        exact memF.mpr ⟨hd0, hq, hle, hmul, by simp [Nat.odd_iff.mp ho, hqmod]⟩
      · have hle' : N / d ≤ d := by omega
        unfold q4
        rw [min_eq_right hle', max_eq_left hle']
        exact memF.mpr ⟨hq, hd0, hle', (show (N / d) * d = N from (mul_comm _ _).trans hmul),
          by simp [Nat.odd_iff.mp ho, hqmod]⟩
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha, hb, hs, hab, hp⟩ := memF.mp hp
      by_cases ho : Odd a
      · have hq : N / a = b := Nat.div_eq_of_eq_mul_left ha (by simpa [mul_comm] using hab.symm)
        simp [q3, ho, q4, hq, min_eq_left hs, max_eq_right hs]
      · have hq : N / b = a := Nat.div_eq_of_eq_mul_left hb (by simpa [mul_comm] using hab.symm)
        simp [q3, ho, q4, hq, min_eq_right hs, max_eq_left hs]
    · intro d hd
      obtain ⟨hdiv, ho⟩ := memD.mp hd
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdiv
      have hqmod : (N / d) % 2 = 0 := by
        have hh := congrArg (fun m : ℕ => m % 2) hmul
        simpa [Nat.mul_mod, Nat.odd_iff.mp ho, he] using hh
      by_cases hle : d ≤ N / d
      · simp [q3, q4, min_eq_left hle, max_eq_right hle, ho]
      · have hle' : N / d ≤ d := by omega
        simp [q3, q4, min_eq_right hle', max_eq_left hle',
          Nat.odd_iff, hqmod]
  · have hempty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hp
      obtain ⟨_, _, _, hab, hp⟩ := memF.mp hp
      have hmod := congrArg (fun c : ℕ => c % 2) hab
      rw [Nat.mul_mod] at hmod
      have hz : a % 2 = 0 ∨ b % 2 = 0 := by omega
      rcases hz with h | h <;> simp [h] at hmod <;> exact he hmod.symm
    simp [hempty]

end OMA.CuboidParity


namespace OMA.CuboidParity

abbrev q6 := ℕ × ℕ × ℕ

def q7 (x y z : ℕ) : ℕ := x * y + y * z + x * z

def q8 (n x y z : ℕ) : Prop := q7 x y z = 3 * n ^ 2

def q9 (n : ℕ) (p : q6) : Prop :=
  0 < p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ q8 n p.1 p.2.1 p.2.2

def q10 (p : q6) : Prop :=
  p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2 % 2 = 1

def q11 (p : q6) : Prop :=
  ¬ (p.1 % 2 = p.2.1 % 2 ∧ p.2.1 % 2 = p.2.2 % 2)

def q12 (n : ℕ) (p : q6) : Prop :=
  p.1 < p.2.1 ∧ q10 p ∧ q8 n p.1 p.2.1 p.2.2

def q13 (n : ℕ) (p : q6) : Prop :=
  0 < p.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 % 2 = 0 ∧
    p.2.1 % 2 = 1 ∧ p.2.2 % 2 = 1 ∧ q8 n p.1 p.2.1 p.2.2

def q14 (n : ℕ) (p : q6) : Prop :=
  0 < p.1 ∧ p.1 ≤ p.2.1 ∧ p.1 % 2 ≠ p.2.1 % 2 ∧ q8 n p.1 p.2.1 p.2.2

def q15 (n : ℕ) (p : q6) : Prop :=
  0 < p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 % 2 = 1 ∧
    p.2.1 % 2 = 0 ∧ p.2.2 % 2 = 0 ∧ q8 (2 * n) p.1 p.2.1 p.2.2

private theorem q16 (a : ℕ) (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rw [pow_two, Nat.mul_mod]
  have hb : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hc : (a % 8) % 2 = 1 := by omega
  generalize a % 8 = b at *
  interval_cases b <;> norm_num at *

private theorem q17 {n a b c : ℕ} (hn : n % 2 = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hab : a ≤ b) (h : q8 n a b c) : (b - a) % 4 = 0 := by
  have hs : (a + b) * (a + c) = a ^ 2 + 3 * n ^ 2 := by
    unfold q8 q7 at h
    nlinarith only [h]
  have hsum : (a ^ 2 + 3 * n ^ 2) % 8 = 4 := by
    have hna := q16 n hn
    have haa := q16 a ha
    omega
  by_contra hdiff
  have hd : (a + b) % 4 = 0 := by omega
  have he : (a + c) % 2 = 0 := by omega
  have hf : (a + b) * (a + c) = 8 * ((a + b) / 4 * ((a + c) / 2)) := by
    have hp : a + b = 4 * ((a + b) / 4) := by omega
    have hq : a + c = 2 * ((a + c) / 2) := by omega
    calc
      (a + b) * (a + c) = (4 * ((a + b) / 4)) * (2 * ((a + c) / 2)) :=
        congrArg₂ (· * ·) hp hq
      _ = _ := by ring
  have hcontra := congrArg (· % 8) (hs.symm.trans hf)
  change (a ^ 2 + 3 * n ^ 2) % 8 = _ at hcontra
  rw [Nat.mul_mod_right] at hcontra
  omega

private theorem q18 {n u v w : ℕ} (hn : n % 2 = 1)
    (hu : u % 2 = 0) (hv : v % 2 = 1) (hw : w % 2 = 1) (hle : v ≤ w)
    (h : q8 n u v w) : (w - v) % 4 = 2 := by
  have hs : (3 * n ^ 2) % 4 = 3 := by
    have ht := q16 n hn
    omega
  have hprod : (u * (v + w)) % 4 = 0 := by
    have hu' : u = 2 * (u / 2) := by omega
    have hvw : v + w = 2 * ((v + w) / 2) := by omega
    have he : u * (v + w) = 4 * (u / 2 * ((v + w) / 2)) := by
      calc
        u * (v + w) = (2 * (u / 2)) * (2 * ((v + w) / 2)) := congrArg₂ (· * ·) hu' hvw
        _ = _ := by ring
    rw [he, Nat.mul_mod_right]
  have hs' : u * (v + w) + v * w = 3 * n ^ 2 := by
    unfold q8 q7 at h
    nlinarith only [h]
  have ht : v * w % 4 = 3 := by omega
  rw [Nat.mul_mod] at ht
  have hv' : v % 4 < 4 := Nat.mod_lt _ (by decide)
  have hw' : w % 4 < 4 := Nat.mod_lt _ (by decide)
  have hv'' : (v % 4) % 2 = 1 := by omega
  have hw'' : (w % 4) % 2 = 1 := by omega
  have hneq : v % 4 ≠ w % 4 := by
    intro he
    rw [← he] at ht
    generalize v % 4 = r at *
    interval_cases r <;> norm_num at *
  omega

private theorem q19 {n u v w : ℕ}
    (hu : u % 2 = 1) (hv : v % 2 = 0) (hw : w % 2 = 0) (hle : v ≤ w)
    (h : q8 (2 * n) u v w) : (w - v) % 4 = 0 := by
  have hs : (v * w) % 4 = 0 := by
    have hv' : v = 2 * (v / 2) := by omega
    have hw' : w = 2 * (w / 2) := by omega
    have he : v * w = 4 * (v / 2 * (w / 2)) := by
      calc
        v * w = (2 * (v / 2)) * (2 * (w / 2)) := congrArg₂ (· * ·) hv' hw'
        _ = _ := by ring
    rw [he, Nat.mul_mod_right]
  have he : u * (v + w) + v * w = 4 * (3 * n ^ 2) := by
    unfold q8 q7 at h
    nlinarith only [h]
  have htemp : u * (v + w) % 4 = 0 := by omega
  by_contra hnd
  have htwo : (v + w) % 4 = 2 := by omega
  rw [Nat.mul_mod, htwo] at htemp
  have hl : u % 4 < 4 := Nat.mod_lt _ (by decide)
  have hr : (u % 4) % 2 = 1 := by omega
  generalize u % 4 = r at *
  interval_cases r <;> norm_num at *

-- For odd n, mark one value of an all-odd triple. The two unmarked q29
-- differ by a positive multiple of four, giving the unique even edge.
def q20 (n : ℕ) (hn : n % 2 = 1) :
    {p : q6 // q12 n p} ≃ {p : q6 // q13 n p} where
  toFun := by
    rintro ⟨⟨a,b,c⟩, hab, ⟨ha,hb,hc⟩, hs⟩
    dsimp only at hab ha hb hc hs
    have hmod := q17 hn ha hb hc hab.le hs
    have hb' : b = a + 2 * ((b - a) / 2) := by omega
    refine ⟨((b-a)/2,a,a+2*c), ?_⟩
    dsimp only [q13]
    refine ⟨by omega, by omega, by omega, ha, by omega, ?_⟩
    generalize (b-a)/2 = u at hb' ⊢
    unfold q8 q7 at hs ⊢
    rw [hb'] at hs
    nlinarith only [hs]
  invFun := by
    rintro ⟨⟨u,v,w⟩, hpos, hle, hu, hv, hw, hs⟩
    dsimp only at hpos hle hu hv hw hs
    have hd := q18 hn hu hv hw hle hs
    have hw' : w = v + 2 * ((w - v) / 2) := by omega
    refine ⟨(v,v+2*u,(w-v)/2), ?_⟩
    dsimp only [q12, q10]
    refine ⟨by omega, ⟨hv, by omega, by omega⟩, ?_⟩
    generalize (w-v)/2 = c at hw' ⊢
    unfold q8 q7 at hs ⊢
    rw [hw'] at hs
    nlinarith only [hs]
  left_inv := by
    rintro ⟨⟨a,b,c⟩, hab, ⟨ha,hb,hc⟩, hs⟩
    dsimp only at hab ha hb hc
    apply Subtype.ext
    change (a, a + 2 * ((b-a)/2), (a+2*c-a)/2) = (a,b,c)
    have h1 : a + 2 * ((b-a)/2) = b := by omega
    have h2 : (a+2*c-a)/2 = c := by omega
    rw [h1,h2]
  right_inv := by
    rintro ⟨⟨u,v,w⟩, hpos, hle, hu, hv, hw, hs⟩
    dsimp only at hle hv hw
    apply Subtype.ext
    change ((v+2*u-v)/2, v, v+2*((w-v)/2)) = (u,v,w)
    have h1 : (v+2*u-v)/2 = u := by omega
    have h2 : v+2*((w-v)/2) = w := by omega
    rw [h1,h2]

-- For doubling, the unmarked q29 have opposite parities. Their difference
-- is the unique odd edge of the larger triple.
def q21 (n : ℕ) :
    {p : q6 // q14 n p} ≃ {p : q6 // q15 n p} where
  toFun := by
    rintro ⟨⟨a,b,c⟩, ha, hab, hmod, hs⟩
    dsimp only at ha hab hmod hs
    refine ⟨(b-a,2*a,2*a+4*c), ?_⟩
    dsimp only [q15]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    unfold q8 q7 at hs ⊢
    have hb : b = a + (b - a) := by omega
    generalize b - a = u at hb ⊢
    rw [hb] at hs
    nlinarith only [hs]
  invFun := by
    rintro ⟨⟨u,v,w⟩, hvpos, hle, hu, hv, hw, hs⟩
    dsimp only at hvpos hle hu hv hw hs
    have hd := q19 hu hv hw hle hs
    have he : w = v + 4 * ((w - v) / 4) := by omega
    have hv' : v = 2 * (v / 2) := by omega
    refine ⟨(v/2,v/2+u,(w-v)/4), ?_⟩
    dsimp only [q14]
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold q8 q7 at hs ⊢
    generalize v / 2 = a at hv' ⊢
    generalize (w-v)/4 = c at he ⊢
    rw [he,hv'] at hs
    nlinarith only [hs]
  left_inv := by
    rintro ⟨⟨a,b,c⟩, ha, hab, hmod, hs⟩
    dsimp only at hab
    apply Subtype.ext
    change (2*a/2, 2*a/2+(b-a), (2*a+4*c-2*a)/4) = (a,b,c)
    simp only [Prod.mk.injEq]
    omega
  right_inv := by
    rintro ⟨⟨u,v,w⟩, hvpos, hle, hu, hv, hw, hs⟩
    dsimp only at hvpos hle hu hv hw hs
    have hd := q19 hu hv hw hle hs
    apply Subtype.ext
    change (v/2+u-v/2, 2*(v/2), 2*(v/2)+4*((w-v)/4)) = (u,v,w)
    simp only [Prod.mk.injEq]
    omega

end OMA.CuboidParity
namespace OMA.CuboidParity

open Finset

def q22 (n : ℕ) (p : q6) : Prop :=
  p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ q8 n p.1 p.2.1 p.2.2

noncomputable def q23 (n : ℕ) (P : q6 → Prop) : Finset q6 := by
  classical
  let side := Finset.Icc 0 (3 * n ^ 2)
  exact (side ×ˢ side ×ˢ side).filter P

private theorem q24 {n x y z : ℕ} (hn : 0 < n)
    (h : q8 n x y z) : x ≤ 3 * n ^ 2 ∧ y ≤ 3 * n ^ 2 ∧ z ≤ 3 * n ^ 2 := by
  unfold q8 q7 at h
  have hpos : 0 < 3 * n ^ 2 := by positivity
  have aux {a b c : ℕ} (hs : a*b+b*c+a*c = 3*n^2) : a ≤ 3*n^2 := by
    by_cases hb : 0 < b
    · have hle := Nat.le_mul_of_pos_right a hb
      omega
    · by_cases hc : 0 < c
      · have hle := Nat.le_mul_of_pos_right a hc
        omega
      · have hb' : b = 0 := by omega
        have hc' : c = 0 := by omega
        simp [hb', hc'] at hs
        omega
  exact ⟨aux h, aux (a := y) (b := x) (c := z) (by nlinarith only [h]),
    aux (a := z) (b := x) (c := y) (by nlinarith only [h])⟩

theorem q25 {P : q6 → Prop} {n : ℕ} (hn : 0 < n)
    (hs : ∀ p : q6, P p → q8 n p.1 p.2.1 p.2.2) (p : q6) :
    p ∈ q23 n P ↔ P p := by
  classical
  rcases p with ⟨a,b,c⟩
  simp only [q23, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le, true_and]
  exact ⟨And.right, fun h => ⟨q24 hn (hs (a,b,c) h), h⟩⟩

theorem q26 {P Q : q6 → Prop} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hP : ∀ p : q6, P p → q8 n p.1 p.2.1 p.2.2)
    (hQ : ∀ p : q6, Q p → q8 m p.1 p.2.1 p.2.2)
    (e : {p // P p} ≃ {p // Q p}) : (q23 n P).card = (q23 m Q).card := by
  refine Finset.card_bij'
    (fun p hp => (e ⟨p, (q25 hn hP p).mp hp⟩).val)
    (fun q hq => (e.symm ⟨q, (q25 hm hQ q).mp hq⟩).val)
    (fun q hq => (q25 hm hQ _).mpr (e _).property)
    (fun p hp => (q25 hn hP _).mpr (e.symm _).property) ?_ ?_
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (q25 hn hP p).mp hp⟩)
  · intro q hq
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, (q25 hm hQ q).mp hq⟩)

-- Insert a q37 edge into two ordered q29. Picking the same distinct value
-- recovers the ordered unmarked pair, including when some q29 coincide.
def q27 (a b c : ℕ) : q6 :=
  if c ≤ a then (c,a,b) else if c ≤ b then (a,c,b) else (a,b,c)

def q28 (p : q6) (c : ℕ) : q6 :=
  if c = p.1 then (p.2.1,p.2.2,c)
  else if c = p.2.1 then (p.1,p.2.2,c)
  else (p.1,p.2.1,c)

def q29 (p : q6) : Finset ℕ := {p.1, p.2.1, p.2.2}

theorem q30 {a b c : ℕ} (h : a ≤ b) :
    (q27 a b c).1 ≤ (q27 a b c).2.1 ∧ (q27 a b c).2.1 ≤ (q27 a b c).2.2 := by
  by_cases hca : c ≤ a <;> by_cases hcb : c ≤ b <;> simp [q27,hca,hcb] <;> omega

theorem q31 (a b c : ℕ) :
    q7 (q27 a b c).1 (q27 a b c).2.1 (q27 a b c).2.2 = q7 a b c := by
  by_cases hca : c ≤ a <;> by_cases hcb : c ≤ b <;> simp [q27,hca,hcb,q7] <;> ring

theorem q32 (a b c : ℕ) : c ∈ q29 (q27 a b c) := by
  by_cases hca : c ≤ a <;> by_cases hcb : c ≤ b <;> simp [q27,hca,hcb,q29]

theorem q33 {a b c : ℕ} (h : a ≤ b) : q28 (q27 a b c) c = (a,b,c) := by
  by_cases hca : c ≤ a
  · simp [q27,q28,hca]
  · have hne : c ≠ a := by omega
    by_cases hcb : c ≤ b
    · simp [q27,q28,hca,hcb,hne]
    · have hne' : c ≠ b := by omega
      simp [q27,q28,hca,hcb,hne,hne']

theorem q34 {x y z c : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hm : c ∈ q29 (x,y,z)) :
    q27 (q28 (x,y,z) c).1 (q28 (x,y,z) c).2.1 c = (x,y,z) := by
  simp only [q29, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h <;> subst c
  · simp [q28, q27, hxy]
  · by_cases he : y = x
    · subst y
      simp [q28, q27, hyz]
    · simp [q28, q27, he, show ¬ y ≤ x by omega, hyz]
  · by_cases he : z = x
    · have he' : y = x := by omega
      subst z
      subst y
      simp [q28, q27]
    · by_cases he' : z = y
      · subst z
        simp [q28, q27, he, show ¬ y ≤ x by omega]
      · simp [q28, q27, he, he', show ¬ z ≤ x by omega, show ¬ z ≤ y by omega]

theorem q35 {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (c : ℕ) :
    (q28 (x,y,z) c).1 ≤ (q28 (x,y,z) c).2.1 := by
  simp only [q28, Prod.fst, Prod.snd]
  split_ifs <;> dsimp only <;> omega

theorem q36 {x y z c : ℕ} (hm : c ∈ q29 (x,y,z)) :
    q7 (q28 (x,y,z) c).1 (q28 (x,y,z) c).2.1 c = q7 x y z := by
  by_cases hcx : c = x
  · subst c
    simp [q28,q7]
    ring
  · by_cases hcy : c = y
    · subst c
      simp [q28,q7,hcx]
      ring
    · have hcz : c = z := by simpa [q29,hcx,hcy] using hm
      subst c
      simp [q28,hcx,hcy]


end OMA.CuboidParity
namespace OMA.CuboidParity

open Finset
open scoped BigOperators

noncomputable def q37 (n : ℕ) (S P : q6 → Prop) :
    Finset (Sigma (fun _ : q6 => ℕ)) := by
  classical
  exact (q23 n S).sigma fun p => (q29 p).filter fun c => P (q28 p c)

theorem q38 (p : q6) (c : ℕ) : (q28 p c).2.2 = c := by
  unfold q28
  split_ifs <;> rfl

theorem q39 {n : ℕ} {S P : q6 → Prop} (hn : 0 < n)
    (hS : ∀ p, S p → q22 n p)
    (hord : ∀ p, P p → p.1 ≤ p.2.1)
    (hP : ∀ p, P p → S (q27 p.1 p.2.1 p.2.2)) :
    (q23 n P).card = (q37 n S P).card := by
  classical
  have hsurface : ∀ p : q6, P p → q8 n p.1 p.2.1 p.2.2 := by
    intro p hp
    have hh := (hS _ (hP _ hp)).2.2
    unfold q8 at *
    rwa [q31] at hh
  have hsurfaceS : ∀ p, S p → q8 n p.1 p.2.1 p.2.2 := fun p hp => (hS p hp).2.2
  refine Finset.card_nbij'
    (fun p => ⟨q27 p.1 p.2.1 p.2.2,p.2.2⟩)
    (fun q => q28 q.1 q.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := (q25 hn hsurface _).mp hp
    simpa [q37, mem_sigma, mem_filter, q25 hn hsurfaceS, q32,
      q33 (hord _ hp'), hP _ hp', hp']
  · rintro ⟨p,c⟩ hp
    simpa [q37, mem_sigma, mem_filter, q25 hn hsurface] using
      ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2 : P (q28 p c))
  · intro p hp
    exact q33 (hord _ ((q25 hn hsurface _).mp hp))
  · rintro ⟨⟨x,y,z⟩,c⟩ hp
    have hh := Finset.mem_sigma.mp hp
    have hsort := hS _ ((q25 hn hsurfaceS _).mp hh.1)
    obtain ⟨hxy, hyz, _⟩ := hsort
    have hc := (Finset.mem_filter.mp hh.2).1
    simp only [q38, q34 hxy hyz hc]

theorem q40 (m x y z : ℕ) :
    q7 x y z ≡ q7 (x % m) (y % m) (z % m) [MOD m] := by
  have hx := (Nat.mod_modEq x m).symm
  have hy := (Nat.mod_modEq y m).symm
  have hz := (Nat.mod_modEq z m).symm
  exact ((hx.mul hy).add (hy.mul hz)).add (hx.mul hz)

theorem q41 {m n x y z : ℕ} (h : q8 n x y z) :
    q7 (x % m) (y % m) (z % m) ≡ 3 * (n % m) ^ 2 [MOD m] := by
  have hl := (q40 m x y z).symm
  rw [show q7 x y z = 3 * n ^ 2 from h] at hl
  exact hl.trans (((Nat.mod_modEq n m).symm.pow 2).mul_left 3)

def q42 (n r : ℕ) (p : q6) : Prop :=
  0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.1 % 2 = r ∧
    p.2.1 % 2 ≠ r ∧ p.2.2 % 2 ≠ r ∧ q8 n p.1 p.2.1 p.2.2

def q43 (p : q6) (r : ℕ) : ℕ :=
  if p.1 % 2 = r then p.1 else if p.2.1 % 2 = r then p.2.1 else p.2.2

theorem q44 {u v w r : ℕ} (hu : u % 2 = r) (hv : v % 2 ≠ r) (hw : w % 2 ≠ r) :
    q43 (q27 v w u) r = u := by
  by_cases h1 : u ≤ v <;> by_cases h2 : u ≤ w <;> simp [q27, h1, h2, q43, hu, hv, hw]

theorem q45 (p : q6) (r : ℕ) : q43 p r ∈ q29 p := by
  by_cases h1 : p.1 % 2 = r <;> by_cases h2 : p.2.1 % 2 = r <;> simp [q43, h1, h2, q29]

theorem q46 {n r : ℕ} {p : q6} (hp : q42 n r p) :
    q9 n (q27 p.2.1 p.2.2 p.1) ∧ q11 (q27 p.2.1 p.2.2 p.1) := by
  rcases p with ⟨u,v,w⟩
  obtain ⟨hu,hv,hvw,hru,hrv,hrw,hs⟩ := hp
  dsimp only at hu hv hvw hru hrv hrw hs
  refine ⟨⟨?_, (q30 hvw).1, (q30 hvw).2, ?_⟩, ?_⟩
  · unfold q27
    split <;> (first | split | skip) <;> dsimp <;> omega
  · unfold q8 at *
    rwa [q31, show q7 v w u = q7 u v w by unfold q7; ring]
  · unfold q27
    split <;> (first | split | skip) <;> simp [q11] <;> omega

theorem q47 {n r : ℕ} {p : q6} (hsp : q9 n p)
    (hex : (p.1 % 2 = r ∧ p.2.1 % 2 ≠ r ∧ p.2.2 % 2 ≠ r) ∨
      (p.1 % 2 ≠ r ∧ p.2.1 % 2 = r ∧ p.2.2 % 2 ≠ r) ∨
      (p.1 % 2 ≠ r ∧ p.2.1 % 2 ≠ r ∧ p.2.2 % 2 = r)) :
    q42 n r (q43 p r,(q28 p (q43 p r)).1,(q28 p (q43 p r)).2.1) := by
  rcases p with ⟨x,y,z⟩
  obtain ⟨hx,hxy,hyz,hs⟩ := hsp
  dsimp only at hx hxy hyz hs hex
  rcases hex with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · simpa [q43, q28, h1] using
      (show q42 n r (x,y,z) from ⟨hx, show 0 < y by omega, hyz, h1, h2, h3, hs⟩)
  · have hne : y ≠ x := by rintro rfl; contradiction
    have hs' : q8 n y x z := by unfold q8 q7 at *; nlinarith only [hs]
    simpa [q43, q28, h1, h2, hne] using
      (show q42 n r (y,x,z) from ⟨show 0 < y by omega, hx, show x ≤ z by omega, h2, h1, h3, hs'⟩)
  · have hne : z ≠ x := by rintro rfl; contradiction
    have hne' : z ≠ y := by rintro rfl; contradiction
    have hs' : q8 n z x y := by unfold q8 q7 at *; nlinarith only [hs]
    simpa [q43, q28, h1, h2, hne, hne'] using
      (show q42 n r (z,x,y) from ⟨show 0 < z by omega, hx, hxy, h3, h1, h2, hs'⟩)

end OMA.CuboidParity
namespace OMA.CuboidParity

open Finset
open scoped BigOperators

def q48 (n : ℕ) (p : q6) : Prop := q9 n p ∧ q10 p

def q49 (n : ℕ) (p : q6) : Prop := q9 n p ∧ q11 p

def q50 (n : ℕ) (p : q6) : Prop :=
  q9 n p ∧ p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2 % 2 = 0

def q51 (n : ℕ) (p : q6) : Prop :=
  q22 n p ∧
    ((p.1 = 0 ∧ p.2.1 % 2 ≠ p.2.2 % 2) ∨
      (0 < p.1 ∧ q11 p ∧ (p.1 = p.2.1 ∨ p.2.1 = p.2.2)))

theorem q52 (n : ℕ) (P Q : q6 → Prop) [DecidablePred Q] :
    q23 n (fun p => P p ∧ Q p) = (q23 n P).filter Q := by
  classical
  ext p
  simp only [q23, mem_filter]
  tauto

theorem q53 {n x y z : ℕ} (h : q8 n x y z) (r : ℕ)
    (hr : r ≤ 1) (hn : n % 2 = 1 - r) :
    ((x % 2 = 1-r ∧ y % 2 = 1-r ∧ z % 2 = 1-r) ↔ ¬ q11 (x,y,z)) ∧
    (q11 (x,y,z) →
      (x % 2 = r ∧ y % 2 ≠ r ∧ z % 2 ≠ r) ∨
      (x % 2 ≠ r ∧ y % 2 = r ∧ z % 2 ≠ r) ∨
      (x % 2 ≠ r ∧ y % 2 ≠ r ∧ z % 2 = r)) := by
  have hrem := @q41 2 n x y z h
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy | hy <;>
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with hz | hz <;>
    rw [hx, hy, hz, hn] at hrem <;>
    norm_num [q7, Nat.ModEq] at hrem <;>
    simp [hx, hy, hz, q11]

def q54 (n r : ℕ) (hr : r ≤ 1) (hn : n % 2 = 1-r) :
    {p : q6 // q42 n r p} ≃ {p : q6 // q49 n p} where
  toFun p := ⟨q27 p.val.2.1 p.val.2.2 p.val.1, q46 p.property⟩
  invFun p := ⟨(q43 p.val r,(q28 p.val (q43 p.val r)).1,
      (q28 p.val (q43 p.val r)).2.1),
    q47 p.property.1 ((q53 p.property.1.2.2.2 r hr hn).2 p.property.2)⟩
  left_inv := by
    rintro ⟨⟨u,v,w⟩,hu,hv,hle,h1,h2,h3,hs⟩
    dsimp only at hle h1 h2 h3
    apply Subtype.ext
    change (q43 (q27 v w u) r, (q28 (q27 v w u) (q43 (q27 v w u) r)).1,
      (q28 (q27 v w u) (q43 (q27 v w u) r)).2.1) = (u,v,w)
    rw [q44 h1 h2 h3, q33 hle]
  right_inv := by
    rintro ⟨⟨x,y,z⟩,hs,hm⟩
    apply Subtype.ext
    exact q34 hs.2.1 hs.2.2.1 (q45 (x,y,z) r)

theorem q55 (n : ℕ) (hn : n % 2 = 1) :
    (q23 n (q13 n)).card = (q23 n (q49 n)).card := by
  have hp : 0 < n := by omega
  have he : q13 n = q42 n 0 := by
    funext p
    apply propext
    unfold q13 q42
    constructor
    · rintro ⟨hu,hle,hru,hrv,hrw,hs⟩
      exact ⟨hu,by omega,hle,hru,by omega,by omega,hs⟩
    · rintro ⟨hu,hv,hle,hru,hrv,hrw,hs⟩
      exact ⟨hu,hle,hru,by omega,by omega,hs⟩
  rw [he]
  exact q26 hp hp (fun _ h => h.2.2.2.2.2.2)
    (fun _ h => h.1.2.2.2) (q54 n 0 (by decide) (by omega))

theorem q56 (n : ℕ) (hn : 0 < n) :
    (q23 (2*n) (q15 n)).card = (q23 (2*n) (q49 (2*n))).card := by
  have hp : 0 < 2*n := by omega
  have he : q15 n = q42 (2*n) 1 := by
    funext p
    apply propext
    unfold q15 q42
    constructor
    · rintro ⟨hv,hle,hru,hrv,hrw,hs⟩
      exact ⟨by omega,hv,hle,hru,by omega,by omega,hs⟩
    · rintro ⟨hu,hv,hle,hru,hrv,hrw,hs⟩
      exact ⟨hv,hle,hru,by omega,by omega,hs⟩
  rw [he]
  exact q26 hp hp (fun _ h => h.2.2.2.2.2.2)
    (fun _ h => h.1.2.2.2) (q54 (2*n) 1 (by decide) (by omega))

theorem q57 (n : ℕ) (hn : n % 2 = 1) :
    (q23 n (q49 n)).card =
      (q37 n (q48 n) (q12 n)).card := by
  have hp : 0 < n := by omega
  rw [← q55 n hn, ← q26 hp hp (fun _ h => h.2.2)
    (fun _ h => h.2.2.2.2.2) (q20 n hn)]
  apply q39 hp
  · exact fun _ h => h.1.2
  · exact fun _ h => h.1.le
  · rintro ⟨a,b,c⟩ ⟨hab,⟨ha,hb,hc⟩,hs⟩
    dsimp only at hab ha hb hc hs
    have hsorted := q30 (c := c) hab.le
    have hsurf : q8 n (q27 a b c).1 (q27 a b c).2.1 (q27 a b c).2.2 :=
      (q31 a b c).trans hs
    refine ⟨⟨?_,hsorted.1,hsorted.2,hsurf⟩,?_⟩ <;> unfold q27 <;>
      split <;> (first | split | skip) <;> simp [q10,ha,hb,hc] <;> omega

theorem q58 (n : ℕ) (hn : 0 < n) :
    (q23 (2*n) (q49 (2*n))).card =
      (q37 n (q22 n) (q14 n)).card := by
  have hp : 0 < 2*n := by omega
  rw [← q56 n hn, ← q26 hn hp (fun _ h => h.2.2.2)
    (fun _ h => h.2.2.2.2.2) (q21 n)]
  apply q39 hn (fun _ h => h) (fun _ h => h.2.1)
  rintro ⟨a,b,c⟩ ⟨ha,hab,hmod,hs⟩
  exact ⟨(q30 hab).1,(q30 hab).2,(q31 a b c).trans hs⟩

theorem q59 (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a375785.a n = (q23 n (q9 n)).card := by
  classical
  unfold OMA.S_oeis_a375785.a
  congr 1
  ext p
  rcases p with ⟨x,y,z⟩
  rw [q25 hn (fun _ h => h.2.2.2)]
  simp only [mem_filter, mem_product, mem_Icc, q9, q8, q7, Prod.fst, Prod.snd]
  constructor
  · omega
  · rintro ⟨hx,hxy,hyz,hs⟩
    have ha := Nat.mul_le_mul_left x hxy
    have hb := Nat.mul_le_mul_left x (hxy.trans hyz)
    have hc := Nat.mul_le_mul hxy (hxy.trans hyz)
    have hd := Nat.mul_le_mul_left y hyz
    have hxn : x ≤ n := (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp (by
      nlinarith only [hs,ha,hb,hc])
    have hyn : y ≤ 2*n := (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp (by
      nlinarith only [hs,hd,Nat.zero_le (n^2),Nat.zero_le (x*y),Nat.zero_le (x*z)])
    have hzn := (q24 hn (show q8 n x y z from hs)).2.2
    omega

theorem q60 (n r : ℕ) (hn : 0 < n) (hr : r ≤ 1) (hnr : n%2 = 1-r) :
    (q23 n (q9 n)).card =
      (q23 n (fun p => q9 n p ∧
        p.1%2=1-r ∧ p.2.1%2=1-r ∧ p.2.2%2=1-r)).card +
      (q23 n (q49 n)).card := by
  classical
  change (q23 n (q9 n)).card = _ +
    (q23 n (fun p => q9 n p ∧ q11 p)).card
  rw [q52, q52]
  have hEq : ((q23 n (q9 n)).filter
      (fun p => p.1%2=1-r ∧ p.2.1%2=1-r ∧ p.2.2%2=1-r)) =
      ((q23 n (q9 n)).filter fun p => ¬ q11 p) := by
    ext p
    simp only [mem_filter]
    rcases p with ⟨x,y,z⟩
    constructor <;> rintro ⟨hp,hq⟩
    · exact ⟨hp, (q53 ((q25 hn (fun _ h => h.2.2.2) _).mp hp).2.2.2
        r hr hnr).1.mp hq⟩
    · exact ⟨hp, (q53 ((q25 hn (fun _ h => h.2.2.2) _).mp hp).2.2.2
        r hr hnr).1.mpr hq⟩
  rw [hEq, add_comm]
  exact (card_filter_add_card_filter_not (s := q23 n (q9 n)) q11).symm

end OMA.CuboidParity
namespace OMA.CuboidParity

open Finset
open scoped BigOperators

noncomputable def q61 (n : ℕ) (p : q6) : ℕ := by
  classical
  exact 1 + ((q29 p).filter fun c => q12 n (q28 p c)).card

noncomputable def q62 (n : ℕ) (p : q6) : ℕ := by
  classical
  exact ((q29 p).filter fun c => q14 n (q28 p c)).card

theorem q63 {n x y z : ℕ} (hp : q48 n (x,y,z)) :
    Odd (q61 n (x,y,z)) ↔ x = y ∧ y = z := by
  classical
  obtain ⟨⟨hx,hxy,hyz,hs⟩,ha,hb,hc⟩ := hp
  dsimp only at hx hxy hyz hs ha hb hc
  have hf : ((q29 (x,y,z)).filter fun c => q12 n (q28 (x,y,z) c)) =
      ((q29 (x,y,z)).filter fun c => (q28 (x,y,z) c).1 < (q28 (x,y,z) c).2.1) := by
    apply filter_congr
    intro c hc'
    have hs' : q8 n (q28 (x,y,z) c).1 (q28 (x,y,z) c).2.1 c := (q36 hc').trans hs
    have ht : q10 (q28 (x,y,z) c) := by
      simp only [q29,mem_insert,mem_singleton] at hc'
      rcases hc' with h | h | h <;> subst c <;>
        simp only [q28] <;> split_ifs <;>
        simp [q10,ha,hb,hc]
    simp only [q12, q38, ht, hs', and_true]
  rw [q61,hf]
  by_cases h1 : x = y
  · subst y
    by_cases h2 : x = z
    · subst z
      simp [q29,q28]
    · have hzx : z ≠ x := Ne.symm h2
      have hxz : x < z := lt_of_le_of_ne hyz h2
      simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hzx,hxz,h2]
  · by_cases h2 : y = z
    · subst z
      have hyx : y ≠ x := Ne.symm h1
      have hxy' : x < y := lt_of_le_of_ne hxy h1
      simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hyx,hxy',h1]
    · have hyx : y ≠ x := Ne.symm h1
      have hzy : z ≠ y := Ne.symm h2
      have hxy' : x < y := lt_of_le_of_ne hxy h1
      have hyz' : y < z := lt_of_le_of_ne hyz h2
      have hxz : x < z := hxy'.trans hyz'
      have hzx : z ≠ x := (Nat.ne_of_lt hxz).symm
      have hh : x ∉ ({y,z} : Finset ℕ) := by simp [h1,Nat.ne_of_lt hxz]
      simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hyx,hzy,hzx,hxy',hyz',hxz,h1,h2,
        Finset.card_insert_of_notMem hh, Finset.card_pair h2]
      exact ⟨2, rfl⟩

-- In the odd case, a noncube all-odd triple and its mixed descendants contribute
-- either two or four cuboids. The cube itself contributes one.
theorem q64 (n : ℕ) (hn : n%2 = 1) : Odd (OMA.S_oeis_a375785.a n) := by
  classical
  have hp : 0 < n := by omega
  have he : (q23 n (q9 n)).card = (q23 n (q48 n)).card +
      (q23 n (q49 n)).card := by
    exact q60 n 0 hp (by decide) (by omega)
  rw [q59 n hp,he,q57 n hn]
  have hs : (q23 n (q48 n)).card + (q37 n (q48 n) (q12 n)).card =
      ∑ p ∈ q23 n (q48 n), q61 n p := by
    unfold q37 q61
    rw [Finset.card_sigma,Finset.sum_add_distrib,← Finset.card_eq_sum_ones]
  rw [hs, Finset.odd_sum_iff_odd_card_odd]
  have hsingleton : ((q23 n (q48 n)).filter fun p => Odd (q61 n p)) = {(n,n,n)} := by
    ext p
    rcases p with ⟨x,y,z⟩
    rw [mem_filter, q25 hp (fun _ h => h.1.2.2.2)]
    simp only [mem_singleton]
    constructor
    · rintro ⟨hc,hw⟩
      obtain ⟨hxy,hyz⟩ := (q63 hc).mp hw
      subst z
      subst y
      have hsx : x^2 = n^2 := by
        have hh := hc.1.2.2.2
        change q7 x x x = 3 * n ^ 2 at hh
        unfold q7 at hh
        nlinarith only [hh]
      have hx : x = n := Nat.pow_left_injective (by decide : 2 ≠ 0) hsx
      simp [hx]
    · intro he
      rw [he]
      have hc : q48 n (n,n,n) :=
        ⟨⟨hp,le_rfl,le_rfl,by unfold q8 q7; ring⟩,hn,hn,hn⟩
      exact ⟨hc,(q63 hc).mpr ⟨rfl,rfl⟩⟩
  rw [hsingleton, Finset.card_singleton]
  decide

-- A parent has an odd number of admissible marks precisely when its two
-- same-parity positive q29 coincide, or its q37 edge is zero.
theorem q65 {n x y z : ℕ} (hn : 0 < n)
    (hp : q22 n (x,y,z)) :
    Odd (q62 n (x,y,z)) ↔ q51 n (x,y,z) := by
  classical
  obtain ⟨hxy,hyz,hs⟩ := hp
  dsimp only at hxy hyz hs
  have hy : 0 < y := by
    by_contra! hy'
    have hy0 : y = 0 := by omega
    have hx0 : x = 0 := by omega
    have hbig : 0 < 3*n^2 := by positivity
    unfold q8 q7 at hs
    simp [hx0,hy0] at hs
    omega
  have hz : 0 < z := by omega
  have hf : ((q29 (x,y,z)).filter fun c => q14 n (q28 (x,y,z) c)) =
      ((q29 (x,y,z)).filter fun c => 0 < (q28 (x,y,z) c).1 ∧
        (q28 (x,y,z) c).1 % 2 ≠ (q28 (x,y,z) c).2.1 % 2) := by
    apply filter_congr
    intro c hc
    have hs' : q8 n (q28 (x,y,z) c).1 (q28 (x,y,z) c).2.1 c := (q36 hc).trans hs
    simp only [q14, q35 hxy hyz, q38, hs', and_true, true_and]
  rw [q62,hf]
  change Odd _ ↔ q22 n (x,y,z) ∧
    ((x = 0 ∧ y % 2 ≠ z % 2) ∨ (0 < x ∧ q11 (x,y,z) ∧ (x=y ∨ y=z)))
  simp only [show q22 n (x,y,z) from ⟨hxy,hyz,hs⟩, true_and]
  by_cases hx : x = 0
  · subst x
    by_cases hzy : z = y
    · subst z
      simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hy.ne',hy]
    · by_cases hpar : y % 2 = z % 2 <;>
        simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hy.ne',hz.ne',hy,hz,hpar,hzy]
  · have hx' : 0 < x := by omega
    by_cases h1 : x = y
    · subst y
      by_cases h2 : x = z
      · subst z
        simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hx,hx',q11]
      · have hzx : z ≠ x := Ne.symm h2
        by_cases hpar : x % 2 = z % 2 <;>
          simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hx,hx',hzx,h2,hpar,q11]
    · by_cases h2 : y = z
      · subst z
        have hyx : y ≠ x := Ne.symm h1
        by_cases hpar : x % 2 = y % 2 <;>
          simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hx,hx',hyx,h1,hpar,q11]
      · have hyx : y ≠ x := Ne.symm h1
        have hzy : z ≠ y := Ne.symm h2
        have hzx : z ≠ x := by omega
        have hxz : x ≠ z := by omega
        rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hrx | hrx <;>
          rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hry | hry <;>
          rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with hrz | hrz <;>
            simp [q29,q28,Finset.filter_insert,Finset.filter_singleton,hx,hx',hy,hyx,hzy,hzx,hxz,h1,h2,
              hrx,hry,hrz,Finset.card_pair, Nat.not_odd_iff_even, q11]

theorem q66 (n : ℕ) (hn : 0 < n)
    (he : Even ((q23 n (q51 n)).card)) :
    Even ((q23 (2*n) (q49 (2*n))).card) := by
  classical
  rw [q58 n hn,q37,Finset.card_sigma]
  change Even (∑ p ∈ q23 n (q22 n), q62 n p)
  rw [Finset.even_sum_iff_even_card_odd]
  convert he using 1
  congr 1
  ext p
  rcases p with ⟨x,y,z⟩
  rw [mem_filter,q25 hn (fun _ h => h.2.2),
    q25 hn (fun _ h => h.1.2.2)]
  constructor
  · rintro ⟨hp,ho⟩
    exact (q65 hn hp).mp ho
  · intro hp
    exact ⟨hp.1,(q65 hn hp.1).mpr hp⟩

theorem q67 (n : ℕ) (hn : 0 < n) :
    (q23 (2*n) (q50 (2*n))).card = (q23 n (q9 n)).card := by
  have hp : 0 < 2*n := by omega
  apply q26 hp hn (fun _ h => h.1.2.2.2) (fun _ h => h.2.2.2)
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    refine ⟨(p.val.1/2,p.val.2.1/2,p.val.2.2/2),?_⟩
    rcases p with ⟨⟨x,y,z⟩,⟨hx,hxy,hyz,hs⟩,ex,ey,ez⟩
    dsimp only at hx hxy hyz hs ex ey ez
    dsimp only [q9]
    refine ⟨by omega,by omega,by omega,?_⟩
    have ehx : x = 2*(x/2) := by omega
    have ehy : y = 2*(y/2) := by omega
    have ehz : z = 2*(z/2) := by omega
    generalize x/2 = a at ehx ⊢
    generalize y/2 = b at ehy ⊢
    generalize z/2 = c at ehz ⊢
    unfold q8 q7 at hs ⊢
    rw [ehx,ehy,ehz] at hs
    nlinarith only [hs]
  · intro p
    refine ⟨(2*p.val.1,2*p.val.2.1,2*p.val.2.2),?_⟩
    rcases p with ⟨⟨a,b,c⟩,ha,hab,hbc,hs⟩
    dsimp only at ha hab hbc hs
    dsimp only [q50,q9]
    refine ⟨⟨by omega,by omega,by omega,?_⟩,by omega,by omega,by omega⟩
    unfold q8 q7 at hs ⊢
    nlinarith only [hs]
  · rintro ⟨⟨x,y,z⟩,h,ex,ey,ez⟩
    dsimp only at ex ey ez
    apply Subtype.ext
    change (2*(x/2),2*(y/2),2*(z/2)) = (x,y,z)
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨⟨a,b,c⟩,h⟩
    apply Subtype.ext
    change ((2*a)/2,(2*b)/2,(2*c)/2) = (a,b,c)
    simp only [Prod.mk.injEq]
    omega

theorem q68 (n : ℕ) (hn : 0 < n)
    (he : Even ((q23 n (q51 n)).card)) :
    Odd (OMA.S_oeis_a375785.a (2*n)) ↔ Odd (OMA.S_oeis_a375785.a n) := by
  have hp : 0 < 2*n := by omega
  have hc : (q23 (2*n) (q9 (2*n))).card =
      (q23 (2*n) (q50 (2*n))).card +
        (q23 (2*n) (q49 (2*n))).card := by
    exact q60 (2*n) 1 hp (by decide) (by omega)
  rw [q59 (2*n) hp,q59 n hn,hc,q67 n hn]
  have hm := Nat.even_iff.mp (q66 n hn he)
  repeat rw [Nat.odd_iff]
  omega

end OMA.CuboidParity
namespace OMA.CuboidParity

open Finset

def q69 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (3*n^2) ×ˢ Finset.Icc 1 (3*n^2)).filter fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ p.1 * p.2 = 3*n^2 ∧ p.1 % 2 ≠ p.2 % 2

theorem q70 {n a b : ℕ} :
    (a,b) ∈ q69 n ↔ 0 < a ∧ a ≤ b ∧ a*b = 3*n^2 ∧ a%2 ≠ b%2 := by
  simp only [q69, mem_filter, mem_product, mem_Icc, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,_⟩,hle,hprod,hpar⟩
    exact ⟨ha,hle,hprod,hpar⟩
  · rintro ⟨ha,hle,hprod,hpar⟩
    have hb : 0 < b := by omega
    have h1 := Nat.le_mul_of_pos_right a hb
    have h2 := Nat.le_mul_of_pos_left b ha
    exact ⟨⟨⟨ha,hprod ▸ h1⟩,⟨hb,hprod ▸ h2⟩⟩,hle,hprod,hpar⟩

def q71 (n : ℕ) (p : q6) : Prop :=
  q22 n p ∧ p.1=0 ∧ p.2.1%2 ≠ p.2.2%2

def q72 (n : ℕ) (p : q6) : Prop :=
  q9 n p ∧ q11 p ∧ (p.1=p.2.1 ∨ p.2.1=p.2.2)

theorem q73 (n : ℕ) (hn : 0 < n) : Even ((q23 n (q71 n)).card) := by
  have hs : ∀ p, q71 n p → q8 n p.1 p.2.1 p.2.2 := fun _ h => h.1.2.2
  have hcard : (q23 n (q71 n)).card = (q69 n).card := by
    refine Finset.card_nbij' Prod.snd (fun p : ℕ × ℕ => (0,p.1,p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ hp
      obtain ⟨⟨hxy,hyz,h⟩,hx,hmod⟩ := (q25 hn hs _).mp hp
      dsimp only at hx hxy hyz h hmod
      subst x
      simp [q8,q7] at h
      have hp' : 0 < 3*n^2 := by positivity
      have hy : 0 < y := by
        by_contra! hy
        have h0 : y = 0 := by omega
        simp [h0] at h
        omega
      exact q70.mpr ⟨hy,hyz,h,hmod⟩
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hab,hprod,hmod⟩ := q70.mp hp
      exact (q25 hn hs _).mpr ⟨⟨Nat.zero_le _,hab,by simpa [q8,q7]⟩,rfl,hmod⟩
    · rintro ⟨x,y,z⟩ hp
      have hx := ((q25 hn hs _).mp hp).2.1
      change x = 0 at hx
      subst x
      rfl
    · rintro ⟨a,b⟩ _
      rfl
  rw [hcard]
  exact q5 n hn

def q74 (p : q6) : ℕ × ℕ :=
  if p.1 = p.2.1 then (p.1,p.2.2) else (p.2.1,p.1)

theorem q75 {n x y z : ℕ} (hp : q72 n (x,y,z)) :
    let d := (q74 (x,y,z)).1
    let t := (q74 (x,y,z)).2
    0 < d ∧ 0 < t ∧ d%2 ≠ t%2 ∧ q8 n d d t ∧ q27 d d t = (x,y,z) := by
  obtain ⟨⟨hx,hxy,hyz,hs⟩,hm,ht⟩ := hp
  dsimp only at hx hxy hyz hs ht
  rcases ht with h | h
  · subst y
    have hmod : x%2 ≠ z%2 := by simpa [q11] using hm
    have hne : z ≠ x := by rintro rfl; contradiction
    have hle : ¬ z ≤ x := by omega
    simp [q74,q27,hle,hs,hx,show 0 < z by omega,hmod]
  · subst z
    have hmod : y%2 ≠ x%2 := by simpa [q11,ne_comm] using hm
    have hne : x ≠ y := by rintro rfl; contradiction
    have hs' : q8 n y y x := by unfold q8 q7 at *; nlinarith only [hs]
    simp [q74,q27,hxy,hx,show 0 < y by omega,hmod,hne,hs']

theorem q76 {n d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (hpar : d%2 ≠ t%2) (hs : q8 n d d t) :
    q72 n (q27 d d t) ∧ q74 (q27 d d t) = (d,t) := by
  have hne : d ≠ t := by rintro rfl; contradiction
  unfold q27
  by_cases he : t ≤ d
  · have hst : q8 n t d d := by unfold q8 q7 at *; nlinarith only [hs]
    simp [if_pos he,q72,q9,q11,q74,hst,ht,he,hne.symm,hpar.symm]
  · simp [if_neg he,q72,q9,q11,q74,hs,hd,show d ≤ t by omega,hpar]

theorem q77 {n d t : ℕ} (hs : q8 n d d t) : d%2 = n%2 := by
  have he := @q41 2 n d d t hs
  rcases (show d%2=0 ∨ d%2=1 by omega) with hd | hd <;>
    rcases (show t%2=0 ∨ t%2=1 by omega) with ht | ht <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn | hn <;>
    rw [hd, ht, hn] at he <;>
    norm_num [q7, Nat.ModEq] at he <;>
    omega

-- Write the q72 q8 equation as d(d+2t)=3n². At even n a mixed
-- q72 triple has d even and corresponds to q69 d/2 and d/2+t.
theorem q78 (n : ℕ) (hn : 0 < n) : Even ((q23 n (q72 n)).card) := by
  have hsurf : ∀ p, q72 n p → q8 n p.1 p.2.1 p.2.2 := fun _ h => h.1.2.2.2
  by_cases hnmod : n%2 = 0
  · let k := n/2
    have hkn : n = 2*k := by dsimp [k]; omega
    have hk : 0 < k := by omega
    have hcard : (q23 n (q72 n)).card = (q69 k).card := by
      refine Finset.card_nbij'
        (fun p => ((q74 p).1/2,(q74 p).1/2+(q74 p).2))
        (fun p : ℕ × ℕ => q27 (2*p.1) (2*p.1) (p.2-p.1)) ?_ ?_ ?_ ?_
      · rintro ⟨x,y,z⟩ hp
        change ((q74 (x,y,z)).1/2,(q74 (x,y,z)).1/2+(q74 (x,y,z)).2) ∈ q69 k
        have h := q75 ((q25 hn hsurf _).mp hp)
        dsimp only at h
        generalize (q74 (x,y,z)).1 = d at h ⊢
        generalize (q74 (x,y,z)).2 = t at h ⊢
        obtain ⟨hd,ht,hpar,hs,_⟩ := h
        have hdmod : d%2=0 := (q77 hs).trans hnmod
        have hdf : d = 2*(d/2) := by omega
        apply q70.mpr
        refine ⟨by omega,by omega,?_,by omega⟩
        generalize d/2 = u at hdf ⊢
        unfold q8 q7 at hs
        rw [hkn,hdf] at hs
        nlinarith only [hs]
      · rintro ⟨u,v⟩ hp
        obtain ⟨hu,huv,hprod,hpar⟩ := q70.mp hp
        apply (q25 hn hsurf _).mpr
        have hd : 0 < 2*u := by omega
        have ht : 0 < v-u := by omega
        have hpar' : (2*u)%2 ≠ (v-u)%2 := by omega
        have hs : q8 n (2*u) (2*u) (v-u) := by
          have hv : v = u+(v-u) := by omega
          generalize v-u = t at hv ⊢
          rw [hkn]
          unfold q8 q7
          rw [hv] at hprod
          nlinarith only [hprod]
        exact (q76 hd ht hpar' hs).1
      · rintro ⟨x,y,z⟩ hp
        have h := q75 ((q25 hn hsurf _).mp hp)
        dsimp only at h ⊢
        generalize (q74 (x,y,z)).1 = d at h ⊢
        generalize (q74 (x,y,z)).2 = t at h ⊢
        obtain ⟨hd,ht,hpar,hs,he⟩ := h
        have hdmod : d%2=0 := (q77 hs).trans hnmod
        rw [show 2*(d/2) = d by omega, show d/2+t-d/2=t by omega]
        exact he
      · rintro ⟨u,v⟩ hp
        obtain ⟨hu,huv,hprod,hpar⟩ := q70.mp hp
        dsimp only
        have hd : 0 < 2*u := by omega
        have ht : 0 < v-u := by omega
        have hpar' : (2*u)%2 ≠ (v-u)%2 := by omega
        have hs : q8 n (2*u) (2*u) (v-u) := by
          have hv : v = u+(v-u) := by omega
          generalize v-u = t at hv ⊢
          rw [hkn]
          unfold q8 q7
          rw [hv] at hprod
          nlinarith only [hprod]
        rw [(q76 hd ht hpar' hs).2]
        simp only [Prod.mk.injEq]
        omega
    rw [hcard]
    exact q5 k hk
  · have hnodd : n%2=1 := by omega
    have hempty : q23 n (q72 n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y,z⟩ hp
      have h := q75 ((q25 hn hsurf _).mp hp)
      dsimp only at h
      generalize (q74 (x,y,z)).1 = d at h
      generalize (q74 (x,y,z)).2 = t at h
      obtain ⟨hd,ht,hpar,hs,_⟩ := h
      have hdo : d%2=1 := (q77 hs).trans hnodd
      have hd4 : d^2%4 = 1 := by have hh := q16 d hdo; omega
      have hn4 : n^2%4 = 1 := by have hh := q16 n hnodd; omega
      have hte : t=2*(t/2) := by omega
      have hs' : d^2+4*(d*(t/2))=3*n^2 := by
        generalize t/2 = u at hte ⊢
        unfold q8 q7 at hs
        rw [hte] at hs
        nlinarith only [hs]
      omega
    simp [hempty]

theorem q79 (n : ℕ) (hn : 0 < n) : Even ((q23 n (q51 n)).card) := by
  classical
  have hr : ∀ p, q71 n p → q8 n p.1 p.2.1 p.2.2 := fun _ h => h.1.2.2
  have ht : ∀ p, q72 n p → q8 n p.1 p.2.1 p.2.2 := fun _ h => h.1.2.2.2
  have he : ∀ p, q51 n p → q8 n p.1 p.2.1 p.2.2 := fun _ h => h.1.2.2
  have hh : q23 n (q51 n) = q23 n (q71 n) ∪ q23 n (q72 n) := by
    ext p
    rw [mem_union,q25 hn he,q25 hn hr,q25 hn ht]
    unfold q51 q71 q72 q22 q9
    tauto
  have hd : Disjoint (q23 n (q71 n)) (q23 n (q72 n)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := ((q25 hn hr p).mp hp).2.1
    have h2 := ((q25 hn ht p).mp hq).1.1
    omega
  rw [hh,Finset.card_union_of_disjoint hd]
  exact (q73 n hn).add (q78 n hn)

end OMA.CuboidParity

theorem OMA.solution : type_of% @OMA.S_oeis_a375785.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hodd : n%2=1
    · exact OMA.CuboidParity.q64 n hodd
    · have hpos : 0 < n/2 := by omega
      have hsmall : n/2 < n := by omega
      have htwo : n = 2*(n/2) := by omega
      have hrec := ih (n/2) hsmall (by omega)
      have hstep := OMA.CuboidParity.q68 (n/2) hpos
        (OMA.CuboidParity.q79 (n/2) hpos)
      nth_rw 1 [htwo]
      exact hstep.mpr hrec
