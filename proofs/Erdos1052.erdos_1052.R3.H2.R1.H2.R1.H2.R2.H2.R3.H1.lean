import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @Salofe
--
-- No unitary perfect number has seven, eight or nine distinct prime factors.
-- Each part is a kernel-checked bounded search over sorted pairwise coprime solutions of
-- prod (1 + q) = 2 * prod q among the unitary prime-power parts.

namespace OMA.Helpers

/-- Loop over `q, q + 1, ...` with fuel: stops with `true` once `(q + 1) ^ k * D < N * q ^ k`,
otherwise requires `f q`. -/
def upw1052_lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 1))) fuel

theorem upw1052_lp_succ (k N D : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    upw1052_lp k N D f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true
        (f q && upw1052_lp k N D f fuel (q + 1)) := rfl

theorem upw1052_ratio (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) k

theorem upw1052_lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    upw1052_lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [upw1052_lp])
  | succ fuel ih =>
    intro q h hq x hqx hx
    rw [upw1052_lp_succ] at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exfalso
      have h1 := upw1052_ratio k q x hqx
      have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
      have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
      have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
        calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
          _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
          _ = (q + 1) ^ k * D * x ^ k := by ring
      have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
        Nat.mul_lt_mul_of_pos_right hc hxk
      have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
      omega
    · have hb : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
        cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
        · rfl
        · rw [Nat.blt_eq] at hh; exact absurd hh hc
      rw [hb, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 1) h.2 (by omega) x hlt hx

theorem upw1052_key (j x N D P Q : ℕ) (hQ : 0 < Q) (h : (1 + x) * P * D = N * x * Q)
    (hPQ : P * x ^ j ≤ (1 + x) ^ j * Q) : N * x ^ (j + 1) ≤ (x + 1) ^ (j + 1) * D := by
  apply Nat.le_of_mul_le_mul_right (c := Q) _ hQ
  calc N * x ^ (j + 1) * Q = (N * x * Q) * x ^ j := by ring
    _ = (1 + x) * P * D * x ^ j := by rw [h]
    _ = (1 + x) * D * (P * x ^ j) := by ring
    _ ≤ (1 + x) * D * ((1 + x) ^ j * Q) := Nat.mul_le_mul_left _ hPQ
    _ = (x + 1) ^ (j + 1) * D * Q := by ring

theorem upw1052_strict (x N D P Q : ℕ) (hD : 0 < D) (hQP : Q < P)
    (h : (1 + x) * P * D = N * x * Q) : (x + 1) * D < N * x := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : N * x * Q ≤ (x + 1) * D * Q := Nat.mul_le_mul_right _ hc
  have h2 : (x + 1) * D * Q < (x + 1) * D * P :=
    Nat.mul_lt_mul_of_pos_left hQP (Nat.mul_pos (by omega) hD)
  have h3 : (x + 1) * D * P = (1 + x) * P * D := by ring
  omega

theorem upw1052_one (x y : ℕ) (h : x ≤ y) : (1 + y) * x ^ 1 ≤ (1 + x) ^ 1 * y := by
  rw [pow_one, pow_one]; nlinarith

theorem upw1052_pm (x P1 Q1 P2 Q2 i j : ℕ) (h1 : P1 * x ^ i ≤ (1 + x) ^ i * Q1)
    (h2 : P2 * x ^ j ≤ (1 + x) ^ j * Q2) : P1 * P2 * x ^ (i + j) ≤ (1 + x) ^ (i + j) * (Q1 * Q2) := by
  calc P1 * P2 * x ^ (i + j) = (P1 * x ^ i) * (P2 * x ^ j) := by ring
    _ ≤ ((1 + x) ^ i * Q1) * ((1 + x) ^ j * Q2) := Nat.mul_le_mul h1 h2
    _ = (1 + x) ^ (i + j) * (Q1 * Q2) := by ring

theorem upw1052_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- Last part, from the linear equation `(1 + e) D = N e`: fails only for a part coprime to `P`. -/
def upw1052_L1 (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (!(Nat.beq (Nat.gcd (D / (N - D)) P) 1)) true

theorem upw1052_L1_sound (P m N D : ℕ) (hL : upw1052_L1 P m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (h : (1 + e) * D = N * e)
    (hc : Nat.Coprime e P) : False := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold upw1052_L1 at hL
  rw [hs, hdiv, hmod, upw1052_blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  simp at hL


/-- Valuation rule: if the remaining parts are coprime to `P` and satisfy `R1 * D = N * R0`,
then `D / gcd D N` is coprime to `P`. -/
theorem upw1052_gv (D N P R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0)
    (hc : Nat.Coprime R0 P) : Nat.gcd (D / Nat.gcd D N) P = 1 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  have h5 : a ∣ R0 := h1.dvd_of_dvd_mul_left h4
  exact Nat.Coprime.coprime_dvd_left h5 hc

theorem upw1052_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

/-- One level: loop over the next part `q`, skipping parts that share a factor with `P` and
parts that fail the valuation rule. -/
def upw1052_lev (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  upw1052_lp k N D (fun q => cond (Nat.beq (Nat.gcd q P) 1 && Nat.blt ((q + 1) * D) (N * q)
      && Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
    (g (P * q) (q + 1) (N * q) (D * (q + 1))) true) 100000 m

theorem upw1052_lev_sound (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hL : upw1052_lev k g P m N D = true) (hm : 1 ≤ m) (hD : 0 < D) (x : ℕ) (hmx : m ≤ x)
    (hb : N * x ^ k ≤ (x + 1) ^ k * D) (hc : Nat.Coprime x P) (hs : (x + 1) * D < N * x)
    (R0 R1 : ℕ) (hR : R1 * (D * (x + 1)) = N * x * R0) (hcR : Nat.Coprime R0 (P * x)) :
    g (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold upw1052_lev at hL
  have hf := upw1052_lp_sound k N D _ 100000 m hL hm x hmx hb
  have hc' : Nat.gcd x P = 1 := hc
  have hgv := upw1052_gv (D * (x + 1)) (N * x) (P * x) R0 R1 (Nat.mul_pos hD (by omega)) hR hcR
  simp only [hc', hgv, Nat.beq_refl, upw1052_blt_true hs, Bool.and_self, cond_true] at hf
  exact hf

/-- An even part is a power of two. -/
def upw1052_pt (x : ℕ) : Prop := x % 2 = 0 → ∃ j, x = 2 ^ j

/-- Two parts left, the even one being `T`: fails only if the other part `z` solving
`(1 + T) (1 + z) D = N T z` is admissible. -/
def upw1052_twc (P m N D T : ℕ) : Bool :=
  cond (Nat.blt (D * (1 + T)) (N * T) && Nat.beq (D * (1 + T) % (N * T - D * (1 + T))) 0)
    (!(!(Nat.beq (D * (1 + T) / (N * T - D * (1 + T))) T)
      && Nat.ble m (D * (1 + T) / (N * T - D * (1 + T))) && Nat.ble m T
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T))) T) 1
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T)) * T) P) 1)) true

theorem upw1052_twc_sound (P m N D T z : ℕ) (hT : upw1052_twc P m N D T = true) (hD : 0 < D)
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; omega
    · exact hz
  have hA : 0 < D * (1 + T) := Nat.mul_pos hD (by omega)
  have hlt : D * (1 + T) < N * T := by
    have h1 : D * (1 + T) * z < D * (1 + T) * (1 + z) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [h2] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have hsub : N * T - D * (1 + T) = s + 1 := by omega
  have hAz : D * (1 + T) = (s + 1) * z := by
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [hs] at h2
    nlinarith
  have hdiv : D * (1 + T) / (s + 1) = z := by
    rw [hAz]; exact Nat.mul_div_cancel_left z (by omega)
  have hmod : D * (1 + T) % (s + 1) = 0 := by rw [hAz]; exact Nat.mul_mod_right _ _
  have hc1' : Nat.gcd z T = 1 := hc1
  have hc2' : Nat.gcd (z * T) P = 1 := hc2
  have hne : Nat.beq z T = false := upw1052_beq_false hzT
  unfold upw1052_twc at hT
  rw [hsub, hdiv, hmod, upw1052_blt_true hlt, Nat.ble_eq_true_of_le hmz,
    Nat.ble_eq_true_of_le hmT, hc1', hc2', hne] at hT
  simp at hT

/-- Loop over `T = 2 ^ i` until `T` exceeds `LIM`. -/
def upw1052_twl (P m N D LIM : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt LIM T) true (upw1052_twc P m N D T && ih (2 * T))) fuel

theorem upw1052_twl_succ (P m N D LIM fuel T : ℕ) :
    upw1052_twl P m N D LIM (fuel + 1) T =
      cond (Nat.blt LIM T) true (upw1052_twc P m N D T && upw1052_twl P m N D LIM fuel (2 * T)) :=
  rfl

theorem upw1052_twl_sound (P m N D LIM : ℕ) : ∀ fuel i,
    upw1052_twl P m N D LIM fuel (2 ^ i) = true →
    ∀ j, i ≤ j → 2 ^ j ≤ LIM → upw1052_twc P m N D (2 ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upw1052_twl])
  | succ fuel ih =>
    intro i h j hij hj
    rw [upw1052_twl_succ] at h
    have hpow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hij
    have hb : Nat.blt LIM (2 ^ i) = false := by
      cases hh : Nat.blt LIM (2 ^ i)
      · rfl
      · rw [Nat.blt_eq] at hh; omega
    rw [hb, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact h.1
    · rw [← pow_succ'] at h
      exact ih (i + 1) h.2 j hlt hj

def upw1052_tw (P m N D : ℕ) : Bool :=
  upw1052_twl P m N D (D * (1 + 3 * D / (N - D))) 400 2

theorem upw1052_tw_bound (x y N D : ℕ) (hD : 0 < D) (hx : 1 ≤ x) (hxy : x < y)
    (h : (1 + x) * (1 + y) * D = N * x * y) :
    x ≤ D * (1 + 3 * D / (N - D)) ∧ y ≤ D * (1 + 3 * D / (N - D)) := by
  have hb : N * x ^ 2 ≤ (x + 1) ^ 2 * D :=
    upw1052_key 1 x N D (1 + y) y (by omega) h (upw1052_one x y hxy.le)
  have hs := upw1052_strict x N D (1 + y) y hD (by omega) h
  have hND : D < N := by
    rcases Nat.lt_or_ge D N with hc | hc
    · exact hc
    · nlinarith [Nat.mul_le_mul_right x hc]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hsub : D + s + 1 - D = s + 1 := by omega
  rw [hsub]
  have hx3 : x * (s + 1) ≤ 3 * D := by
    have h1 : (s + 1) * x * x ≤ 3 * D * x := by nlinarith [Nat.mul_le_mul_left D hx]
    have h2 : (s + 1) * x ≤ 3 * D := Nat.le_of_mul_le_mul_right h1 (by omega)
    linarith
  have hxd : x ≤ 3 * D / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).2 hx3
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hs
  have hy : (1 + x) * D = (t + 1) * y := by
    have h2 : (1 + x) * D * (1 + y) = ((x + 1) * D + t + 1) * y := by
      rw [← ht]; rw [← h]; ring
    nlinarith
  have hy1 : y ≤ (1 + x) * D := by
    rw [hy]; nlinarith
  have hD1 : D * (1 + x) ≤ D * (1 + 3 * D / (s + 1)) := Nat.mul_le_mul_left _ (by omega)
  constructor
  · nlinarith
  · nlinarith

/-- Two parts left: if no even part was chosen yet (`N % 4 = 2`), the even remaining part is a
power of two; otherwise the ordinary loop. -/
def upw1052_L2 (P m N D : ℕ) : Bool :=
  cond (Nat.beq (N % 4) 2) (upw1052_tw P m N D) (upw1052_lev 2 upw1052_L1 P m N D)

theorem upw1052_tw_sound (P m N D : ℕ) (hL : upw1052_tw P m N D = true) (hD : 0 < D)
    (T z : ℕ) (hT : 1 ≤ T) (j : ℕ) (hTj : T = 2 ^ j) (hj : 1 ≤ j)
    (hlim : T ≤ D * (1 + 3 * D / (N - D)))
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  unfold upw1052_tw at hL
  rw [show (2 : ℕ) = 2 ^ 1 from rfl] at hL
  have hw := upw1052_twl_sound P m N D _ 400 1 hL j hj (hTj ▸ hlim)
  rw [← hTj] at hw
  exact upw1052_twc_sound P m N D T z hw hD h hzT hmz hmT hc1 hc2

theorem upw1052_L2_sound (P m N D : ℕ) (hL : upw1052_L2 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2)
    (heq : (1 + a1) * (1 + a2) * D = N * a1 * a2) : False := by
  unfold upw1052_L2 at hL
  have c21 : Nat.Coprime a2 a1 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left P rfl) c2
  have c2P : Nat.Coprime a2 P := Nat.Coprime.coprime_dvd_right (Dvd.intro a1 rfl) c2
  have cP : Nat.Coprime (a1 * a2) P := Nat.Coprime.mul_left c1 c2P
  have cP' : Nat.Coprime (a2 * a1) P := Nat.Coprime.mul_left c2P c1
  have hbd := upw1052_tw_bound a1 a2 N D hD (by omega) o1 heq
  by_cases hN : N % 4 = 2
  · have hb : Nat.beq (N % 4) 2 = true := by rw [hN]; rfl
    rw [hb, cond_true] at hL
    by_cases h1 : a1 % 2 = 0
    · obtain ⟨j, hj⟩ := w1 h1
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a1 a2 (by omega) j hj hj1 hbd.1 heq (by omega)
        (by omega) hm1 c21 cP'
    · have h2 : a2 % 2 = 0 := by
        by_contra h2
        obtain ⟨u, hu⟩ : ∃ u, a1 = 2 * u + 1 := ⟨a1 / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, a2 = 2 * v + 1 := ⟨a2 / 2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, N = 4 * c + 2 := ⟨N / 4, by omega⟩
        subst hu hv hc
        have h3 : (2 * c + 1) * (2 * u + 1) * (2 * v + 1) = 2 * ((u + 1) * (v + 1) * D) := by
          nlinarith
        have h4 := congrArg (· % 2) h3
        simp [Nat.mul_mod, Nat.add_mod] at h4
      obtain ⟨j, hj⟩ := w2 h2
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp at hj; omega
        · exact hp
      exact upw1052_tw_sound P m N D hL hD a2 a1 (by omega) j hj hj1 hbd.2
        (by rw [show N * a2 * a1 = N * a1 * a2 by ring, ← heq]; ring) (by omega) hm1 (by omega) c21.symm cP
  · have hb : Nat.beq (N % 4) 2 = false := upw1052_beq_false hN
    rw [hb, cond_false] at hL
    have hb2 : N * a1 ^ 2 ≤ (a1 + 1) ^ 2 * D :=
      upw1052_key 1 a1 N D (1 + a2) a2 (by omega) heq (upw1052_one a1 a2 o1.le)
    have hs := upw1052_strict a1 N D (1 + a2) a2 hD (by omega) heq
    have hf := upw1052_lev_sound 2 upw1052_L1 P m N D hL hm hD a1 hm1 hb2 c1 hs a2 (1 + a2)
      (by rw [← heq]; ring) c2
    exact upw1052_L1_sound _ _ _ _ hf (Nat.mul_pos hD (by omega)) a2 o1 (by rw [← heq]; ring) c2

def upw1052_L3 (P m N D : ℕ) : Bool := upw1052_lev 3 upw1052_L2 P m N D
theorem upw1052_L3_sound (P m N D : ℕ) (hL : upw1052_L3 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3)) * D = N * a1 * (a2 * a3)) : False := by
  have hQ : 0 < a2 * a3 := Nat.mul_pos (by omega) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * a1 ^ 2 ≤ (1 + a1) ^ 2 * (a2 * a3) :=
    upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))
  have hb : N * a1 ^ 3 ≤ (a1 + 1) ^ 3 * D := upw1052_key 2 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 < (1 + a2) * (1 + a3) := Nat.mul_lt_mul'' (by omega) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3) (P * a1) := (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3))
  have hf := upw1052_lev_sound 3 upw1052_L2 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3) ((1 + a2) * (1 + a3))
    (by rw [← heq]; ring) hcR
  exact upw1052_L2_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 o1 o2
    c2 c3 w2 w3
    (by rw [show N * a1 * a2 * (a3) = N * a1 * (a2 * a3) by ring, ← heq]; ring)

def upw1052_L4 (P m N D : ℕ) : Bool := upw1052_lev 4 upw1052_L3 P m N D
theorem upw1052_L4_sound (P m N D : ℕ) (hL : upw1052_L4 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4)) * D = N * a1 * (a2 * a3 * a4)) : False := by
  have hQ : 0 < a2 * a3 * a4 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * a1 ^ 3 ≤ (1 + a1) ^ 3 * (a2 * a3 * a4) :=
    upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))
  have hb : N * a1 ^ 4 ≤ (a1 + 1) ^ 4 * D := upw1052_key 3 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 < (1 + a2) * (1 + a3) * (1 + a4) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4))
  have hf := upw1052_lev_sound 4 upw1052_L3 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4) ((1 + a2) * (1 + a3) * (1 + a4))
    (by rw [← heq]; ring) hcR
  exact upw1052_L3_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 o1 o2 o3
    c2 c3 c4 w2 w3 w4
    (by rw [show N * a1 * a2 * (a3 * a4) = N * a1 * (a2 * a3 * a4) by ring, ← heq]; ring)

def upw1052_L5 (P m N D : ℕ) : Bool := upw1052_lev 5 upw1052_L4 P m N D
theorem upw1052_L5_sound (P m N D : ℕ) (hL : upw1052_L5 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5)) * D = N * a1 * (a2 * a3 * a4 * a5)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * a1 ^ 4 ≤ (1 + a1) ^ 4 * (a2 * a3 * a4 * a5) :=
    upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))
  have hb : N * a1 ^ 5 ≤ (a1 + 1) ^ 5 * D := upw1052_key 4 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5))
  have hf := upw1052_lev_sound 5 upw1052_L4 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5))
    (by rw [← heq]; ring) hcR
  exact upw1052_L4_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 o1 o2 o3 o4
    c2 c3 c4 c5 w2 w3 w4 w5
    (by rw [show N * a1 * a2 * (a3 * a4 * a5) = N * a1 * (a2 * a3 * a4 * a5) by ring, ← heq]; ring)

def upw1052_L6 (P m N D : ℕ) : Bool := upw1052_lev 6 upw1052_L5 P m N D
theorem upw1052_L6_sound (P m N D : ℕ) (hL : upw1052_L6 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 a6 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4)) (c6 : Nat.Coprime a6 (P * a1 * a2 * a3 * a4 * a5))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6)) * D = N * a1 * (a2 * a3 * a4 * a5 * a6)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 * a6 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * a1 ^ 5 ≤ (1 + a1) ^ 5 * (a2 * a3 * a4 * a5 * a6) :=
    upw1052_pm a1 _ _ _ _ 4 1 (upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))) (upw1052_one a1 a6 (by omega))
  have hb : N * a1 ^ 6 ≤ (a1 + 1) ^ 6 * D := upw1052_key 5 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 * a6 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5 * a6) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5) c6))
  have hf := upw1052_lev_sound 6 upw1052_L5 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5 * a6) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6))
    (by rw [← heq]; ring) hcR
  exact upw1052_L5_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 a6 o1 o2 o3 o4 o5
    c2 c3 c4 c5 c6 w2 w3 w4 w5 w6
    (by rw [show N * a1 * a2 * (a3 * a4 * a5 * a6) = N * a1 * (a2 * a3 * a4 * a5 * a6) by ring, ← heq]; ring)

def upw1052_L7 (P m N D : ℕ) : Bool := upw1052_lev 7 upw1052_L6 P m N D
theorem upw1052_L7_sound (P m N D : ℕ) (hL : upw1052_L7 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 a6 a7 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4)) (c6 : Nat.Coprime a6 (P * a1 * a2 * a3 * a4 * a5)) (c7 : Nat.Coprime a7 (P * a1 * a2 * a3 * a4 * a5 * a6))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7)) * D = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 * a6 * a7 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * a1 ^ 6 ≤ (1 + a1) ^ 6 * (a2 * a3 * a4 * a5 * a6 * a7) :=
    upw1052_pm a1 _ _ _ _ 5 1 (upw1052_pm a1 _ _ _ _ 4 1 (upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))) (upw1052_one a1 a6 (by omega))) (upw1052_one a1 a7 (by omega))
  have hb : N * a1 ^ 7 ≤ (a1 + 1) ^ 7 * D := upw1052_key 6 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 * a6 * a7 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5 * a6 * a7) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5) c6)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5 * a6, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5 * a6) c7))
  have hf := upw1052_lev_sound 7 upw1052_L6 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5 * a6 * a7) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7))
    (by rw [← heq]; ring) hcR
  exact upw1052_L6_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 a6 a7 o1 o2 o3 o4 o5 o6
    c2 c3 c4 c5 c6 c7 w2 w3 w4 w5 w6 w7
    (by rw [show N * a1 * a2 * (a3 * a4 * a5 * a6 * a7) = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7) by ring, ← heq]; ring)

def upw1052_L8 (P m N D : ℕ) : Bool := upw1052_lev 8 upw1052_L7 P m N D
theorem upw1052_L8_sound (P m N D : ℕ) (hL : upw1052_L8 P m N D = true)
    (hm : 1 ≤ m) (hD : 0 < D) (a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) (hm1 : m ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7) (o7 : a7 < a8)
    (c1 : Nat.Coprime a1 P) (c2 : Nat.Coprime a2 (P * a1)) (c3 : Nat.Coprime a3 (P * a1 * a2)) (c4 : Nat.Coprime a4 (P * a1 * a2 * a3)) (c5 : Nat.Coprime a5 (P * a1 * a2 * a3 * a4)) (c6 : Nat.Coprime a6 (P * a1 * a2 * a3 * a4 * a5)) (c7 : Nat.Coprime a7 (P * a1 * a2 * a3 * a4 * a5 * a6)) (c8 : Nat.Coprime a8 (P * a1 * a2 * a3 * a4 * a5 * a6 * a7))
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7) (w8 : upw1052_pt a8)
    (heq : (1 + a1) * ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * (1 + a8)) * D = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7 * a8)) : False := by
  have hQ : 0 < a2 * a3 * a4 * a5 * a6 * a7 * a8 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hPQ : (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * (1 + a8) * a1 ^ 7 ≤ (1 + a1) ^ 7 * (a2 * a3 * a4 * a5 * a6 * a7 * a8) :=
    upw1052_pm a1 _ _ _ _ 6 1 (upw1052_pm a1 _ _ _ _ 5 1 (upw1052_pm a1 _ _ _ _ 4 1 (upw1052_pm a1 _ _ _ _ 3 1 (upw1052_pm a1 _ _ _ _ 2 1 (upw1052_pm a1 _ _ _ _ 1 1 (upw1052_one a1 a2 o1.le) (upw1052_one a1 a3 (by omega))) (upw1052_one a1 a4 (by omega))) (upw1052_one a1 a5 (by omega))) (upw1052_one a1 a6 (by omega))) (upw1052_one a1 a7 (by omega))) (upw1052_one a1 a8 (by omega))
  have hb : N * a1 ^ 8 ≤ (a1 + 1) ^ 8 * D := upw1052_key 7 a1 N D _ _ hQ heq hPQ
  have hlt : a2 * a3 * a4 * a5 * a6 * a7 * a8 < (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * (1 + a8) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hs := upw1052_strict a1 N D _ _ hD hlt heq
  have hcR : Nat.Coprime (a2 * a3 * a4 * a5 * a6 * a7 * a8) (P * a1) := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 (Nat.Coprime.coprime_dvd_right (⟨a2, by ring⟩ : P * a1 ∣ P * a1 * a2) c3)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3) c4)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4) c5)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5) c6)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5 * a6, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5 * a6) c7)) (Nat.Coprime.coprime_dvd_right (⟨a2 * a3 * a4 * a5 * a6 * a7, by ring⟩ : P * a1 ∣ P * a1 * a2 * a3 * a4 * a5 * a6 * a7) c8))
  have hf := upw1052_lev_sound 8 upw1052_L7 P m N D hL hm hD a1 hm1 hb c1 hs (a2 * a3 * a4 * a5 * a6 * a7 * a8) ((1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * (1 + a8))
    (by rw [← heq]; ring) hcR
  exact upw1052_L7_sound _ _ _ _ hf (by omega) (Nat.mul_pos hD (by omega)) a2 a3 a4 a5 a6 a7 a8 o1 o2 o3 o4 o5 o6 o7
    c2 c3 c4 c5 c6 c7 c8 w2 w3 w4 w5 w6 w7 w8
    (by rw [show N * a1 * a2 * (a3 * a4 * a5 * a6 * a7 * a8) = N * a1 * (a2 * a3 * a4 * a5 * a6 * a7 * a8) by ring, ← heq]; ring)


theorem upw1052_L7_true : upw1052_L7 1 2 2 1 = true := by decide +kernel

theorem upw1052_L8_true : upw1052_L8 1 2 2 1 = true := by decide +kernel


theorem upw1052_sorted7 (a1 a2 a3 a4 a5 a6 a7 : ℕ) (ha : 2 ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7)
    (c1_2 : Nat.Coprime a2 a1) (c1_3 : Nat.Coprime a3 a1) (c1_4 : Nat.Coprime a4 a1) (c1_5 : Nat.Coprime a5 a1) (c1_6 : Nat.Coprime a6 a1) (c1_7 : Nat.Coprime a7 a1) (c2_3 : Nat.Coprime a3 a2) (c2_4 : Nat.Coprime a4 a2) (c2_5 : Nat.Coprime a5 a2) (c2_6 : Nat.Coprime a6 a2) (c2_7 : Nat.Coprime a7 a2) (c3_4 : Nat.Coprime a4 a3) (c3_5 : Nat.Coprime a5 a3) (c3_6 : Nat.Coprime a6 a3) (c3_7 : Nat.Coprime a7 a3) (c4_5 : Nat.Coprime a5 a4) (c4_6 : Nat.Coprime a6 a4) (c4_7 : Nat.Coprime a7 a4) (c5_6 : Nat.Coprime a6 a5) (c5_7 : Nat.Coprime a7 a5) (c6_7 : Nat.Coprime a7 a6)
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7)
    (h : (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7)) : False :=
  upw1052_L7_sound 1 2 2 1 upw1052_L7_true (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 ha o1 o2 o3 o4 o5 o6
    (Nat.coprime_one_right a1)
    ((Nat.coprime_one_right a2).mul_right c1_2)
    (((Nat.coprime_one_right a3).mul_right c1_3).mul_right c2_3)
    ((((Nat.coprime_one_right a4).mul_right c1_4).mul_right c2_4).mul_right c3_4)
    (((((Nat.coprime_one_right a5).mul_right c1_5).mul_right c2_5).mul_right c3_5).mul_right c4_5)
    ((((((Nat.coprime_one_right a6).mul_right c1_6).mul_right c2_6).mul_right c3_6).mul_right c4_6).mul_right c5_6)
    (((((((Nat.coprime_one_right a7).mul_right c1_7).mul_right c2_7).mul_right c3_7).mul_right c4_7).mul_right c5_7).mul_right c6_7)
    w1 w2 w3 w4 w5 w6 w7
    (by rw [show 2 * a1 * (a2 * a3 * a4 * a5 * a6 * a7) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7) by ring, ← h]; ring)

theorem upw1052_sorted8 (a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) (ha : 2 ≤ a1) (o1 : a1 < a2) (o2 : a2 < a3) (o3 : a3 < a4) (o4 : a4 < a5) (o5 : a5 < a6) (o6 : a6 < a7) (o7 : a7 < a8)
    (c1_2 : Nat.Coprime a2 a1) (c1_3 : Nat.Coprime a3 a1) (c1_4 : Nat.Coprime a4 a1) (c1_5 : Nat.Coprime a5 a1) (c1_6 : Nat.Coprime a6 a1) (c1_7 : Nat.Coprime a7 a1) (c1_8 : Nat.Coprime a8 a1) (c2_3 : Nat.Coprime a3 a2) (c2_4 : Nat.Coprime a4 a2) (c2_5 : Nat.Coprime a5 a2) (c2_6 : Nat.Coprime a6 a2) (c2_7 : Nat.Coprime a7 a2) (c2_8 : Nat.Coprime a8 a2) (c3_4 : Nat.Coprime a4 a3) (c3_5 : Nat.Coprime a5 a3) (c3_6 : Nat.Coprime a6 a3) (c3_7 : Nat.Coprime a7 a3) (c3_8 : Nat.Coprime a8 a3) (c4_5 : Nat.Coprime a5 a4) (c4_6 : Nat.Coprime a6 a4) (c4_7 : Nat.Coprime a7 a4) (c4_8 : Nat.Coprime a8 a4) (c5_6 : Nat.Coprime a6 a5) (c5_7 : Nat.Coprime a7 a5) (c5_8 : Nat.Coprime a8 a5) (c6_7 : Nat.Coprime a7 a6) (c6_8 : Nat.Coprime a8 a6) (c7_8 : Nat.Coprime a8 a7)
    (w1 : upw1052_pt a1) (w2 : upw1052_pt a2) (w3 : upw1052_pt a3) (w4 : upw1052_pt a4) (w5 : upw1052_pt a5) (w6 : upw1052_pt a6) (w7 : upw1052_pt a7) (w8 : upw1052_pt a8)
    (h : (1 + a1) * (1 + a2) * (1 + a3) * (1 + a4) * (1 + a5) * (1 + a6) * (1 + a7) * (1 + a8) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8)) : False :=
  upw1052_L8_sound 1 2 2 1 upw1052_L8_true (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 ha o1 o2 o3 o4 o5 o6 o7
    (Nat.coprime_one_right a1)
    ((Nat.coprime_one_right a2).mul_right c1_2)
    (((Nat.coprime_one_right a3).mul_right c1_3).mul_right c2_3)
    ((((Nat.coprime_one_right a4).mul_right c1_4).mul_right c2_4).mul_right c3_4)
    (((((Nat.coprime_one_right a5).mul_right c1_5).mul_right c2_5).mul_right c3_5).mul_right c4_5)
    ((((((Nat.coprime_one_right a6).mul_right c1_6).mul_right c2_6).mul_right c3_6).mul_right c4_6).mul_right c5_6)
    (((((((Nat.coprime_one_right a7).mul_right c1_7).mul_right c2_7).mul_right c3_7).mul_right c4_7).mul_right c5_7).mul_right c6_7)
    ((((((((Nat.coprime_one_right a8).mul_right c1_8).mul_right c2_8).mul_right c3_8).mul_right c4_8).mul_right c5_8).mul_right c6_8).mul_right c7_8)
    w1 w2 w3 w4 w5 w6 w7 w8
    (by rw [show 2 * a1 * (a2 * a3 * a4 * a5 * a6 * a7 * a8) = 2 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8) by ring, ← h]; ring)

theorem upw1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upw1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upw1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upw1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upw1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upw1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upw1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upw1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upw1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upw1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_pf_prod n T hT
  · intro d hd
    exact upw1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upw1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upw1052_sum_eq_prod n h.2, upw1052_sum_all n h.2, h.1]
  ring

theorem upw1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upw1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upw1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

theorem upw1052_part_pt (n p : ℕ) (hp : p ∈ n.primeFactors) :
    upw1052_pt (p ^ n.factorization p) := by
  intro h2
  have hpp := (Nat.mem_primeFactors.1 hp).1
  have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h2)
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).1 h2p).symm
  exact ⟨n.factorization p, by rw [hp2]⟩

theorem upw1052_parts (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (k : ℕ)
    (hc : n.primeFactors.card = k) :
    ∃ f : Fin k → ℕ, StrictMono f ∧ (∀ i, 2 ≤ f i) ∧ (∀ i j, i ≠ j → Nat.Coprime (f i) (f j)) ∧
      (∀ i, upw1052_pt (f i)) ∧ ∏ i, (1 + f i) = 2 * ∏ i, f i := by
  have hf := upw1052_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upw1052_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upw1052_part_ge n q hq
    omega
  have hS : (n.primeFactors.image (fun p => p ^ n.factorization p)).card = k := by
    rw [Finset.card_image_of_injOn hinj, hc]
  have hge : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_ge n p hp
  have hpt : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), upw1052_pt x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upw1052_part_pt n p hp
  have hcop : ∀ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p),
      ∀ y ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upw1052_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  have h1 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), (1 + x) = 2 * n := by
    rw [Finset.prod_image hinj]; exact hf
  have h2 : ∏ x ∈ n.primeFactors.image (fun p => p ^ n.factorization p), x = n := by
    rw [Finset.prod_image hinj]; exact hnp
  set S := n.primeFactors.image (fun p => p ^ n.factorization p) with hSdef
  have hprod : ∀ F : ℕ → ℕ, ∏ x ∈ S, F x = ∏ i : Fin k, F (S.orderEmbOfFin hS i) := by
    intro F
    calc ∏ x ∈ S, F x = ∏ x ∈ Finset.univ.image (S.orderEmbOfFin hS), F x := by
          rw [Finset.image_orderEmbOfFin_univ]
      _ = ∏ i : Fin k, F (S.orderEmbOfFin hS i) :=
          Finset.prod_image (fun i _ j _ hij => (S.orderEmbOfFin hS).injective hij)
  rw [hprod] at h1 h2
  have hm : ∀ i, S.orderEmbOfFin hS i ∈ S := fun i => Finset.orderEmbOfFin_mem S hS i
  refine ⟨fun i => S.orderEmbOfFin hS i, (S.orderEmbOfFin hS).strictMono,
    fun i => hge _ (hm i), fun i j hij => hcop _ (hm i) _ (hm j) ?_, fun i => hpt _ (hm i), ?_⟩
  · exact fun h => hij ((S.orderEmbOfFin hS).injective h)
  · rw [h1, h2]


theorem upw1052_seven : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 7 := by
  intro n hn hc
  obtain ⟨f, hmono, hge, hcop, hpt, hprod⟩ := upw1052_parts n hn 7 hc
  rw [Fin.prod_univ_seven, Fin.prod_univ_seven] at hprod
  exact upw1052_sorted7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (hge 0)
    (hmono (by decide : (0 : Fin 7) < 1)) (hmono (by decide : (1 : Fin 7) < 2)) (hmono (by decide : (2 : Fin 7) < 3)) (hmono (by decide : (3 : Fin 7) < 4)) (hmono (by decide : (4 : Fin 7) < 5)) (hmono (by decide : (5 : Fin 7) < 6))
    (hcop 1 0 (by decide)) (hcop 2 0 (by decide)) (hcop 3 0 (by decide)) (hcop 4 0 (by decide)) (hcop 5 0 (by decide)) (hcop 6 0 (by decide)) (hcop 2 1 (by decide)) (hcop 3 1 (by decide)) (hcop 4 1 (by decide)) (hcop 5 1 (by decide)) (hcop 6 1 (by decide)) (hcop 3 2 (by decide)) (hcop 4 2 (by decide)) (hcop 5 2 (by decide)) (hcop 6 2 (by decide)) (hcop 4 3 (by decide)) (hcop 5 3 (by decide)) (hcop 6 3 (by decide)) (hcop 5 4 (by decide)) (hcop 6 4 (by decide)) (hcop 6 5 (by decide))
    (hpt 0) (hpt 1) (hpt 2) (hpt 3) (hpt 4) (hpt 5) (hpt 6)
    hprod

theorem upw1052_eight : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 8 := by
  intro n hn hc
  obtain ⟨f, hmono, hge, hcop, hpt, hprod⟩ := upw1052_parts n hn 8 hc
  rw [Fin.prod_univ_eight, Fin.prod_univ_eight] at hprod
  exact upw1052_sorted8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (hge 0)
    (hmono (by decide : (0 : Fin 8) < 1)) (hmono (by decide : (1 : Fin 8) < 2)) (hmono (by decide : (2 : Fin 8) < 3)) (hmono (by decide : (3 : Fin 8) < 4)) (hmono (by decide : (4 : Fin 8) < 5)) (hmono (by decide : (5 : Fin 8) < 6)) (hmono (by decide : (6 : Fin 8) < 7))
    (hcop 1 0 (by decide)) (hcop 2 0 (by decide)) (hcop 3 0 (by decide)) (hcop 4 0 (by decide)) (hcop 5 0 (by decide)) (hcop 6 0 (by decide)) (hcop 7 0 (by decide)) (hcop 2 1 (by decide)) (hcop 3 1 (by decide)) (hcop 4 1 (by decide)) (hcop 5 1 (by decide)) (hcop 6 1 (by decide)) (hcop 7 1 (by decide)) (hcop 3 2 (by decide)) (hcop 4 2 (by decide)) (hcop 5 2 (by decide)) (hcop 6 2 (by decide)) (hcop 7 2 (by decide)) (hcop 4 3 (by decide)) (hcop 5 3 (by decide)) (hcop 6 3 (by decide)) (hcop 7 3 (by decide)) (hcop 5 4 (by decide)) (hcop 6 4 (by decide)) (hcop 7 4 (by decide)) (hcop 6 5 (by decide)) (hcop 7 5 (by decide)) (hcop 7 6 (by decide))
    (hpt 0) (hpt 1) (hpt 2) (hpt 3) (hpt 4) (hpt 5) (hpt 6) (hpt 7)
    hprod


/-- The search invariant for the remaining parts `S`. -/
structure upy_Inv (S : Finset ℕ) (P m D : ℕ) : Prop where
  hP : 0 < P
  hD : 0 < D
  hm : 1 ≤ m
  ge : ∀ x ∈ S, m ≤ x
  cop : ∀ x ∈ S, Nat.Coprime x P
  pw : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y
  pp : ∀ x ∈ S, IsPrimePow x
  eq : (∏ x ∈ S, (1 + x)) * D = 2 * P * ∏ x ∈ S, x

theorem upy_one_le (S : Finset ℕ) (P m D : ℕ) (h : upy_Inv S P m D) : ∀ x ∈ S, 1 ≤ x :=
  fun x hx => le_trans h.hm (h.ge x hx)

theorem upy_prod_pos (S : Finset ℕ) (h1 : ∀ x ∈ S, 1 ≤ x) : 0 < ∏ x ∈ S, x :=
  Finset.prod_pos (fun x hx => h1 x hx)

theorem upy_prod_lt (S : Finset ℕ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x) :
    ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
  Finset.prod_lt_prod_of_nonempty (fun x hx => h1 x hx) (fun x _ => by omega) hS

theorem upy_lt_of_eq (S : Finset ℕ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x) (N D : ℕ)
    (hD : 0 < D) (h : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x) : D < N := by
  have h2 := upy_prod_lt S hS h1
  have h3 := upy_prod_pos S h1
  by_contra hc
  rw [not_lt] at hc
  have h4 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hc
  have h5 : D * ∏ x ∈ S, x < (∏ x ∈ S, (1 + x)) * D := by
    rw [mul_comm _ D]; exact Nat.mul_lt_mul_of_pos_left h2 hD
  omega

theorem upy_erase_eq (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (N D : ℕ)
    (h : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y) :
    (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) = N * x * ∏ y ∈ S.erase x, y := by
  rw [← Finset.mul_prod_erase S (fun y => 1 + y) hx,
    ← Finset.mul_prod_erase S (fun y => y) hx] at h
  calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
      = ((1 + x) * ∏ y ∈ S.erase x, (1 + y)) * D := by ring
    _ = N * (x * ∏ y ∈ S.erase x, y) := h
    _ = N * x * ∏ y ∈ S.erase x, y := by ring

theorem upy_child_inv (S : Finset ℕ) (P m D x m' : ℕ) (h : upy_Inv S P m D) (hx : x ∈ S)
    (hm' : 1 ≤ m') (hge : ∀ y ∈ S.erase x, m' ≤ y) :
    upy_Inv (S.erase x) (P * x) m' (D * (x + 1)) where
  hP := Nat.mul_pos h.hP (upy_one_le S P m D h x hx)
  hD := Nat.mul_pos h.hD (by omega)
  hm := hm'
  ge := hge
  cop := fun y hy => Nat.Coprime.mul_right (h.cop y (Finset.mem_of_mem_erase hy))
    (h.pw y (Finset.mem_of_mem_erase hy) x hx (Finset.ne_of_mem_erase hy))
  pw := fun y hy z hz hyz => h.pw y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
  pp := fun y hy => h.pp y (Finset.mem_of_mem_erase hy)
  eq := by
    have := upy_erase_eq S x hx (2 * P) D h.eq
    rw [this]; ring

/-- The reduced denominator divides the product of the remaining parts. -/
theorem upy_E_dvd (D N A B : ℕ) (hD : 0 < D) (h : A * D = N * B) : D / Nat.gcd D N ∣ B := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * B) = Nat.gcd D N * (a * A) := by
    calc Nat.gcd D N * (b * B) = (Nat.gcd D N * b) * B := by ring
      _ = N * B := by rw [← hb]
      _ = A * D := h.symm
      _ = A * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * A) := by ring
  have h3 : b * B = a * A := Nat.eq_of_mul_eq_mul_left hg h2
  exact h1.dvd_of_dvd_mul_left ⟨A, h3⟩

/-- Valuation rule: the reduced denominator is coprime to the chosen parts. -/
theorem upy_gv (D N P A B : ℕ) (hD : 0 < D) (h : A * D = N * B)
    (hc : Nat.Coprime B P) : Nat.gcd (D / Nat.gcd D N) P = 1 :=
  Nat.Coprime.coprime_dvd_left (upy_E_dvd D N A B hD h) hc

def upy_gvb (P D : ℕ) : Bool := Nat.beq (Nat.gcd (D / Nat.gcd D (2 * P)) P) 1

/-- Child test: choose the part `x`, new lower bound `m'`. -/
def upy_cb (g : ℕ → ℕ → ℕ → Bool) (P D x m' : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd x P) 1 && Nat.blt ((x + 1) * D) (2 * P * x)
      && upy_gvb (P * x) (D * (x + 1)))
    (g (P * x) m' (D * (x + 1))) true

theorem upy_cb_false (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → upy_Inv S P m D → S.card = j → False)
    (S : Finset ℕ) (P m D x m' : ℕ) (h : upy_Inv S P m D) (hx : x ∈ S) (hc : S.card = j + 1)
    (hj : 1 ≤ j) (hm' : 1 ≤ m') (hge : ∀ y ∈ S.erase x, m' ≤ y)
    (hb : upy_cb g P D x m' = true) : False := by
  have hi := upy_child_inv S P m D x m' h hx hm' hge
  have hcard : (S.erase x).card = j := by rw [Finset.card_erase_of_mem hx, hc]; rfl
  have hne : (S.erase x).Nonempty := by rw [← Finset.card_pos, hcard]; omega
  have hlt := upy_lt_of_eq _ hne (upy_one_le _ _ _ _ hi) _ _ hi.hD hi.eq
  have hc1 : Nat.gcd x P = 1 := h.cop x hx
  have hgv : upy_gvb (P * x) (D * (x + 1)) = true := by
    unfold upy_gvb
    rw [upy_gv (D * (x + 1)) (2 * (P * x)) (P * x) _ _ hi.hD hi.eq
      (Nat.Coprime.prod_left (fun y hy => hi.cop y hy))]
    rfl
  have e1 : Nat.beq (Nat.gcd x P) 1 = true := by rw [hc1]; rfl
  have e2 : Nat.blt ((x + 1) * D) (2 * P * x) = true := by
    rw [Nat.blt_eq]
    calc (x + 1) * D = D * (x + 1) := by ring
      _ < 2 * (P * x) := hlt
      _ = 2 * P * x := by ring
  unfold upy_cb at hb
  rw [e1, e2, hgv] at hb
  exact hg _ _ _ _ hb hi hcard

/-- The smallest remaining part bounds the ratio. -/
theorem upy_minb (S : Finset ℕ) (P m D x : ℕ) (h : upy_Inv S P m D) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x ≤ y) : 2 * P * x ^ S.card ≤ (x + 1) ^ S.card * D := by
  have h1 : ∏ y ∈ S, ((1 + y) * x) ≤ ∏ y ∈ S, ((1 + x) * y) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun y hy => by
      have := hmin y hy; nlinarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
  have hB := upy_prod_pos S (upy_one_le S P m D h)
  apply Nat.le_of_mul_le_mul_right _ hB
  calc 2 * P * x ^ S.card * ∏ y ∈ S, y = x ^ S.card * (2 * P * ∏ y ∈ S, y) := by ring
    _ = x ^ S.card * ((∏ y ∈ S, (1 + y)) * D) := by rw [h.eq]
    _ = ((∏ y ∈ S, (1 + y)) * x ^ S.card) * D := by ring
    _ ≤ ((1 + x) ^ S.card * ∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ h1
    _ = (x + 1) ^ S.card * D * ∏ y ∈ S, y := by ring

theorem upy_ratio (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k
  := upw1052_ratio k q x h

theorem upy_mono (k N D q x : ℕ) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hc : (q + 1) ^ k * D < N * q ^ k) (hx : N * x ^ k ≤ (x + 1) ^ k * D) : False := by
  have h1 := upy_ratio k q x hqx
  have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
  have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
  have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
    calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
      _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
      _ = (q + 1) ^ k * D * x ^ k := by ring
  have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
    Nat.mul_lt_mul_of_pos_right hc hxk
  have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
  omega

theorem upy_blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hh : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at hh; exact absurd hh h

theorem upy_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem upy_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

theorem upy_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]; exact Nat.beq_refl b

/-- Loop over odd candidates `q, q + 2, ...` until the ratio bound fails. -/
def upy_ol (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 2))) fuel

theorem upy_ol_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    upy_ol k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → x % 2 = q % 2 → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [upy_ol])
  | succ fuel ih =>
    intro q h hq x hqx hpar hx
    change cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && upy_ol k N D f fuel (q + 2))
      = true at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exact absurd (upy_mono k N D q x hq hqx hc hx) id
    · rw [upy_blt_false hc, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 2) h.2 (by omega) x (by omega) (by omega) hx

/-- Loop over powers of two `T, 2 T, ...` until the ratio bound fails. -/
def upy_tl (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt ((T + 1) ^ k * D) (N * T ^ k)) true (f T && ih (2 * T))) fuel

theorem upy_tl_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel i,
    upy_tl k N D f fuel (2 ^ i) = true →
    ∀ b, i ≤ b → N * (2 ^ b) ^ k ≤ (2 ^ b + 1) ^ k * D → f (2 ^ b) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upy_tl])
  | succ fuel ih =>
    intro i h b hib hx
    change cond (Nat.blt ((2 ^ i + 1) ^ k * D) (N * (2 ^ i) ^ k)) true
      (f (2 ^ i) && upy_tl k N D f fuel (2 * 2 ^ i)) = true at h
    by_cases hc : (2 ^ i + 1) ^ k * D < N * (2 ^ i) ^ k
    · exact absurd (upy_mono k N D (2 ^ i) (2 ^ b) (Nat.one_le_two_pow)
        (Nat.pow_le_pow_right (by omega) hib) hc hx) id
    · rw [upy_blt_false hc, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hib with rfl | hlt
      · exact h.1
      · rw [← pow_succ'] at h
        exact ih (i + 1) h.2 b hlt hx

/-- A prime dividing a prime power fixes its base. -/
theorem upy_pp_dvd (y r : ℕ) (hy : IsPrimePow y) (hr : r.Prime) (hd : r ∣ y) :
    ∃ e, 1 ≤ e ∧ y = r ^ e := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff y).1 hy
  have h1 : r ∣ p := hr.dvd_of_dvd_pow hd
  have h2 : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).1 h1
  exact ⟨k, hk, by rw [h2]⟩

/-- The plain level: the smallest remaining part is odd, or it is the power of `2`. -/
def upy_plain (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  upy_ol j (2 * P) D (fun x => upy_cb g P D x (x + 1)) 100000 (m + (1 - m % 2)) &&
  cond (Nat.beq (P % 2) 1)
    (upy_tl j (2 * P) D (fun T => cond (Nat.ble m T) (upy_cb g P D T (T + 1)) true) 100000 2) true

theorem upy_plain_sound (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → upy_Inv S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : upy_Inv S P m D) (hc : S.card = j + 1)
    (hL : upy_plain (j + 1) g P m D = true) : False := by
  have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
  have hx : S.min' hne ∈ S := Finset.min'_mem S hne
  have hmin : ∀ y ∈ S, S.min' hne ≤ y := fun y hy => Finset.min'_le S y hy
  have hb := upy_minb S P m D _ h hx hmin
  rw [hc] at hb
  have hge : ∀ y ∈ S.erase (S.min' hne), S.min' hne + 1 ≤ y := fun y hy =>
    lt_of_le_of_ne (hmin y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm
  have hmx := h.ge _ hx
  unfold upy_plain at hL
  rw [Bool.and_eq_true] at hL
  rcases Nat.mod_two_eq_zero_or_one (S.min' hne) with he | ho
  · -- the smallest part is even: it is a power of two and `P` is odd
    have hP : P % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one P with h0 | h1
      · have h2 : 2 ∣ Nat.gcd (S.min' hne) P :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero h0)
        rw [h.cop _ hx] at h2
        exact absurd h2 (by norm_num)
      · exact h1
    obtain ⟨b, hb1, hbx⟩ := upy_pp_dvd _ 2 (h.pp _ hx) Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
    have h2 := hL.2
    rw [upy_beq_true hP, cond_true] at h2
    have hf := upy_tl_sound (j + 1) (2 * P) D _ 100000 1 h2 b hb1 (by rw [← hbx]; exact hb)
    rw [← hbx, Nat.ble_eq_true_of_le hmx, cond_true] at hf
    exact upy_cb_false j g hg S P m D _ _ h hx hc hj (by omega) hge hf
  · have hf := upy_ol_sound (j + 1) (2 * P) D _ 100000 _ hL.1 (by omega) _ (by omega) (by omega) hb
    exact upy_cb_false j g hg S P m D _ _ h hx hc hj (by omega) hge hf

/- ### One part left -/

def upy_L1 (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (!(Nat.beq (Nat.gcd (D / (N - D)) P) 1)) true

theorem upy_L1_sound (P m N D : ℕ) (hL : upy_L1 P m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (h : (1 + e) * D = N * e)
    (hc : Nat.Coprime e P) : False := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold upy_L1 at hL
  rw [hs, hdiv, hmod, upy_blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  simp at hL

/- ### Two parts left, no even part chosen -/

def upy_twc (P m N D T : ℕ) : Bool :=
  cond (Nat.blt (D * (1 + T)) (N * T) && Nat.beq (D * (1 + T) % (N * T - D * (1 + T))) 0)
    (!(!(Nat.beq (D * (1 + T) / (N * T - D * (1 + T))) T)
      && Nat.ble m (D * (1 + T) / (N * T - D * (1 + T))) && Nat.ble m T
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T))) T) 1
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T)) * T) P) 1)) true

theorem upy_twc_sound (P m N D T z : ℕ) (hT : upy_twc P m N D T = true) (hD : 0 < D)
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; omega
    · exact hz
  have hA : 0 < D * (1 + T) := Nat.mul_pos hD (by omega)
  have hlt : D * (1 + T) < N * T := by
    have h1 : D * (1 + T) * z < D * (1 + T) * (1 + z) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [h2] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have hsub : N * T - D * (1 + T) = s + 1 := by omega
  have hAz : D * (1 + T) = (s + 1) * z := by
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [hs] at h2
    nlinarith
  have hdiv : D * (1 + T) / (s + 1) = z := by
    rw [hAz]; exact Nat.mul_div_cancel_left z (by omega)
  have hmod : D * (1 + T) % (s + 1) = 0 := by rw [hAz]; exact Nat.mul_mod_right _ _
  have hc1' : Nat.gcd z T = 1 := hc1
  have hc2' : Nat.gcd (z * T) P = 1 := hc2
  have hne : Nat.beq z T = false := upy_beq_false hzT
  unfold upy_twc at hT
  rw [hsub, hdiv, hmod, upy_blt_true hlt, Nat.ble_eq_true_of_le hmz,
    Nat.ble_eq_true_of_le hmT, hc1', hc2', hne] at hT
  simp at hT

/-- Loop over `T = 2 ^ i` while `T * A ≤ B` (beyond that the odd part would be below its bound). -/
def upy_twl (P m N D A B : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt B (T * A)) true (upy_twc P m N D T && ih (2 * T))) fuel

theorem upy_twl_sound (P m N D A B : ℕ) : ∀ fuel i,
    upy_twl P m N D A B fuel (2 ^ i) = true →
    ∀ b, i ≤ b → 2 ^ b * A ≤ B → upy_twc P m N D (2 ^ b) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upy_twl])
  | succ fuel ih =>
    intro i h b hib hb
    change cond (Nat.blt B (2 ^ i * A)) true
      (upy_twc P m N D (2 ^ i) && upy_twl P m N D A B fuel (2 * 2 ^ i)) = true at h
    have hpow : 2 ^ i ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hib
    have hc : ¬ B < 2 ^ i * A := by
      intro hc
      have := Nat.mul_le_mul_right A hpow
      omega
    rw [upy_blt_false hc, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · exact h.1
    · rw [← pow_succ'] at h
      exact ih (i + 1) h.2 b hlt hb

def upy_mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem upy_mx_le (a b z : ℕ) (ha : a ≤ z) (hb : b ≤ z) : upy_mx a b ≤ z := by
  unfold upy_mx
  cases h : Nat.ble a b
  · exact ha
  · exact hb

def upy_tw (P m D : ℕ) : Bool :=
  cond (Nat.blt D (2 * P))
    (upy_twl P m (2 * P) D
      (2 * P * upy_mx m (D / (2 * P - D) + 1) - D * (upy_mx m (D / (2 * P - D) + 1) + 1))
      (D * (upy_mx m (D / (2 * P - D) + 1) + 1)) 1000 2) true

theorem upy_tw_core (P m D T z b : ℕ) (hL : upy_tw P m D = true) (hD : 0 < D)
    (hb1 : 1 ≤ b) (hTb : T = 2 ^ b)
    (h : (1 + T) * (1 + z) * D = 2 * P * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hT1 : 1 ≤ T := by rw [hTb]; exact Nat.one_le_two_pow
  have hz0 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; nlinarith
    · exact hz
  -- `(N - D) z > D`
  have hNz : D * (1 + z) < 2 * P * z := by
    have h1 : D * T * (1 + z) < (1 + T) * (1 + z) * D := by nlinarith
    rw [h] at h1
    have h2 : D * (1 + z) * T < 2 * P * z * T := by
      calc D * (1 + z) * T = D * T * (1 + z) := by ring
        _ < 2 * P * T * z := h1
        _ = 2 * P * z * T := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hND : D < 2 * P := by nlinarith
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hND
  have hsub : 2 * P - D = s + 1 := by omega
  have hcc : D / (2 * P - D) + 1 ≤ z := by
    rw [hsub]
    have : D / (s + 1) < z := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have hmm := upy_mx_le m (D / (2 * P - D) + 1) z hmz hcc
  set mm := upy_mx m (D / (2 * P - D) + 1) with hmmdef
  -- `T (N mm - D (mm + 1)) ≤ D (mm + 1)`
  have hK : D * (1 + T) < 2 * P * T := by nlinarith
  obtain ⟨K, hKe⟩ := Nat.exists_eq_add_of_lt hK
  have hzK : D * (1 + T) = (K + 1) * z := by nlinarith
  have hkey : 2 * P * mm * T ≤ D * (1 + T) * (1 + mm) := by
    have h3 : (K + 1) * mm ≤ (K + 1) * z := Nat.mul_le_mul_left _ hmm
    nlinarith
  have hAB : 2 ^ b * (2 * P * mm - D * (mm + 1)) ≤ D * (mm + 1) := by
    rw [← hTb, Nat.mul_sub]
    have e1 : T * (2 * P * mm) = 2 * P * mm * T := by ring
    have e2 : T * (D * (mm + 1)) + D * (mm + 1) = D * (1 + T) * (1 + mm) := by ring
    omega
  unfold upy_tw at hL
  rw [upy_blt_true hND, cond_true] at hL
  rw [show (2 : ℕ) = 2 ^ 1 from rfl] at hL
  have hw := upy_twl_sound P m (2 * P) D _ _ 1000 1 hL b hb1 hAB
  rw [← hTb] at hw
  exact upy_twc_sound P m (2 * P) D T z hw hD h hzT hmz hmT hc1 hc2

theorem upy_tw_sound (S : Finset ℕ) (P m D : ℕ) (h : upy_Inv S P m D) (hc : S.card = 2)
    (hP : P % 2 = 1) (hL : upy_tw P m D = true) : False := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hc
  have heq := h.eq
  rw [Finset.prod_pair huv, Finset.prod_pair huv] at heq
  have hu : u ∈ ({u, v} : Finset ℕ) := Finset.mem_insert_self u {v}
  have hv : v ∈ ({u, v} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have cuv := h.pw u hu v hv huv
  rcases Nat.mod_two_eq_zero_or_one u with he | ho
  · obtain ⟨b, hb1, hbx⟩ := upy_pp_dvd u 2 (h.pp u hu) Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
    exact upy_tw_core P m D u v b hL h.hD hb1 hbx (by rw [heq]; ring) huv.symm (h.ge v hv)
      (h.ge u hu) cuv.symm (Nat.Coprime.mul_left (h.cop v hv) (h.cop u hu))
  · rcases Nat.mod_two_eq_zero_or_one v with he2 | ho2
    · obtain ⟨b, hb1, hbx⟩ := upy_pp_dvd v 2 (h.pp v hv) Nat.prime_two
        (Nat.dvd_of_mod_eq_zero he2)
      exact upy_tw_core P m D v u b hL h.hD hb1 hbx (by rw [show (1 + v) * (1 + u) * D = (1 + u) * (1 + v) * D by ring, heq]; ring)
        huv (h.ge u hu) (h.ge v hv) cuv (Nat.Coprime.mul_left (h.cop u hu) (h.cop v hv))
    · exfalso
      obtain ⟨a, ha'⟩ : ∃ a, u = 2 * a + 1 := ⟨u / 2, by omega⟩
      obtain ⟨c, hc'⟩ : ∃ c, v = 2 * c + 1 := ⟨v / 2, by omega⟩
      obtain ⟨e, he'⟩ : ∃ e, P = 2 * e + 1 := ⟨P / 2, by omega⟩
      rw [ha', hc', he'] at heq
      have h3 : (2 * e + 1) * ((2 * a + 1) * (2 * c + 1)) = 2 * ((a + 1) * (c + 1) * D) := by
        nlinarith
      have h4 := congrArg (· % 2) h3
      simp [Nat.mul_mod, Nat.add_mod] at h4

/- ### Pivot on a prime of the reduced denominator -/

def upy_strip (p : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun C => C)
    (fun _ ih C => cond (Nat.beq (C % p) 0 && Nat.blt 0 C) (ih (C / p)) C) fuel

theorem upy_strip_dvd (p : ℕ) : ∀ fuel C, upy_strip p fuel C ∣ C := by
  intro fuel
  induction fuel with
  | zero => intro C; exact dvd_rfl
  | succ fuel ih =>
    intro C
    change cond (Nat.beq (C % p) 0 && Nat.blt 0 C) (upy_strip p fuel (C / p)) C ∣ C
    by_cases hc : C % p = 0
    · rw [upy_beq_true hc, Bool.true_and]
      cases Nat.blt 0 C
      · exact dvd_rfl
      · exact dvd_trans (ih (C / p)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hc))
    · rw [upy_beq_false hc, Bool.false_and]
      exact dvd_rfl

/-- Trial division by a list: last divisor found and the cofactor. -/
def upy_td (L : List ℕ) : ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun r C => (r, C))
    (fun p _ ih r C => cond (Nat.beq (C % p) 0) (ih p (upy_strip p 200 C)) (ih r C)) L

theorem upy_td_sound (E : ℕ) : ∀ (L : List ℕ) (r C : ℕ), (∀ p ∈ L, p.Prime) → C ∣ E →
    (r = 0 ∨ (r.Prime ∧ r ∣ E)) →
    (upy_td L r C).2 ∣ E ∧ ((upy_td L r C).1 = 0 ∨ ((upy_td L r C).1.Prime ∧ (upy_td L r C).1 ∣ E)) := by
  intro L
  induction L with
  | nil => intro r C _ hC hr; exact ⟨hC, hr⟩
  | cons p L ih =>
    intro r C hL hC hr
    change (cond (Nat.beq (C % p) 0) (upy_td L p (upy_strip p 200 C)) (upy_td L r C)).2 ∣ E ∧
      ((cond (Nat.beq (C % p) 0) (upy_td L p (upy_strip p 200 C)) (upy_td L r C)).1 = 0 ∨
       ((cond (Nat.beq (C % p) 0) (upy_td L p (upy_strip p 200 C)) (upy_td L r C)).1.Prime ∧
        (cond (Nat.beq (C % p) 0) (upy_td L p (upy_strip p 200 C)) (upy_td L r C)).1 ∣ E))
    have hL' : ∀ q ∈ L, q.Prime := fun q hq => hL q (List.mem_cons_of_mem p hq)
    by_cases hc : C % p = 0
    · rw [upy_beq_true hc, cond_true]
      exact ih p _ hL' (dvd_trans (upy_strip_dvd p 200 C) hC)
        (Or.inr ⟨hL p List.mem_cons_self, dvd_trans (Nat.dvd_of_mod_eq_zero hc) hC⟩)
    · rw [upy_beq_false hc, cond_false]
      exact ih r C hL' hC hr

/-- Trial-division primality test for small numbers. -/
def upy_prl (C : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt C (d * d)) true (cond (Nat.beq (C % d) 0) false (ih (d + 1)))) fuel

def upy_pr (C : ℕ) : Bool := Nat.ble 2 C && upy_prl C 100 2

theorem upy_prl_sound (C : ℕ) (hC : 2 ≤ C) : ∀ fuel d, upy_prl C fuel d = true → 2 ≤ d →
    (∀ e, 2 ≤ e → e < d → C % e ≠ 0) → C.Prime := by
  intro fuel
  induction fuel with
  | zero => intro d h; exact absurd h (by simp [upy_prl])
  | succ fuel ih =>
    intro d h hd hlow
    change cond (Nat.blt C (d * d)) true (cond (Nat.beq (C % d) 0) false (upy_prl C fuel (d + 1)))
      = true at h
    by_cases hc : C < d * d
    · by_contra hnp
      have hq := Nat.minFac_prime (show C ≠ 1 by omega)
      have hqd := Nat.minFac_dvd C
      have hq2 := hq.two_le
      by_cases hqd' : C.minFac < d
      · exact hlow _ hq2 hqd' (Nat.mod_eq_zero_of_dvd hqd)
      · have hsq := Nat.minFac_sq_le_self (show 0 < C by omega) hnp
        have : d * d ≤ C.minFac * C.minFac := Nat.mul_le_mul (by omega) (by omega)
        rw [pow_two] at hsq
        omega
    · rw [upy_blt_false hc, cond_false] at h
      by_cases hm : C % d = 0
      · rw [upy_beq_true hm, cond_true] at h; exact absurd h (by simp)
      · rw [upy_beq_false hm, cond_false] at h
        refine ih (d + 1) h (by omega) (fun e he1 he2 => ?_)
        rcases Nat.lt_or_ge e d with hl | hl
        · exact hlow e he1 hl
        · have : e = d := by omega
          rw [this]; exact hm

theorem upy_pr_sound (C : ℕ) (h : upy_pr C = true) : C.Prime := by
  unfold upy_pr at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  exact upy_prl_sound C h.1 100 2 h.2 le_rfl (fun e he1 he2 => by omega)

def upy_L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

theorem upy_L_all : upy_L.all upy_pr = true := by decide +kernel

theorem upy_L_prime : ∀ p ∈ upy_L, p.Prime := fun p hp =>
  upy_pr_sound p (List.all_eq_true.1 upy_L_all p hp)

/-- Choice of the pivot prime from a trial-division result (`0`: none). -/
def upy_pick (rc : ℕ × ℕ) : ℕ := cond (Nat.blt rc.2 9604 && upy_pr rc.2) rc.2 rc.1

def upy_pvr (D N : ℕ) : ℕ := upy_pick (upy_td upy_L 0 (D / Nat.gcd D N))

theorem upy_pvr_sound (D N : ℕ) :
    upy_pvr D N = 0 ∨ ((upy_pvr D N).Prime ∧ upy_pvr D N ∣ D / Nat.gcd D N) := by
  have h := upy_td_sound (D / Nat.gcd D N) upy_L 0 (D / Nat.gcd D N) upy_L_prime dvd_rfl
    (Or.inl rfl)
  unfold upy_pvr upy_pick
  cases hc : (Nat.blt (upy_td upy_L 0 (D / Nat.gcd D N)).2 9604 &&
      upy_pr (upy_td upy_L 0 (D / Nat.gcd D N)).2)
  · exact h.2
  · rw [Bool.and_eq_true] at hc
    exact Or.inr ⟨upy_pr_sound _ hc.2, h.1⟩

/-- Loop over powers `y = r ^ e` up to the bound `LIM`. -/
def upy_pl (r LIM : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih y => cond (Nat.blt LIM y) true (f y && ih (y * r))) fuel

theorem upy_pl_sound (r LIM : ℕ) (f : ℕ → Bool) (hr : 1 ≤ r) : ∀ fuel i,
    upy_pl r LIM f fuel (r ^ i) = true →
    ∀ e, i ≤ e → r ^ e ≤ LIM → f (r ^ e) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [upy_pl])
  | succ fuel ih =>
    intro i h e hie he
    change cond (Nat.blt LIM (r ^ i)) true (f (r ^ i) && upy_pl r LIM f fuel (r ^ i * r)) = true at h
    have hpow : r ^ i ≤ r ^ e := Nat.pow_le_pow_right hr hie
    rw [upy_blt_false (by omega), cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hie with rfl | hlt
    · exact h.1
    · rw [← pow_succ] at h
      exact ih (i + 1) h.2 e hlt he

/-- Upper bound for every remaining part: `upy_W i D` for `i + 1` parts. -/
def upy_W (i : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun D => D)
    (fun i ih D => ih (D * (1 + (2 ^ (i + 2) - 1) * D))) i

theorem upy_W_mono : ∀ i D D', D ≤ D' → upy_W i D ≤ upy_W i D' := by
  intro i
  induction i with
  | zero => intro D D' h; exact h
  | succ i ih =>
    intro D D' h
    exact ih _ _ (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 1))

theorem upy_W_ge : ∀ i D, D ≤ upy_W i D := by
  intro i
  induction i with
  | zero => intro D; exact le_rfl
  | succ i ih =>
    intro D
    have h1 : D ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := Nat.le_mul_of_pos_right D (by omega)
    exact le_trans h1 (ih _)

theorem upy_conv (x : ℕ) (hx : 1 ≤ x) : ∀ n, (x + 1) ^ n * x ≤ x ^ (n + 1) + (2 ^ n - 1) * x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    rw [e]
    have h3 : (2 ^ n - 1) * x ^ n ≤ (2 ^ n - 1) * x ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
    calc (x + 1) ^ (n + 1) * x = (x + 1) * ((x + 1) ^ n * x) := by ring
      _ ≤ (x + 1) * (x ^ (n + 1) + (2 ^ n - 1) * x ^ n) := Nat.mul_le_mul_left _ ih
      _ = x ^ (n + 2) + x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) + (2 ^ n - 1) * x ^ n := by ring
      _ ≤ x ^ (n + 2) + x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) := by
          omega
      _ = x ^ (n + 1 + 1) + (2 * (2 ^ n - 1) + 1) * x ^ (n + 1) := by ring

theorem upy_minb' (S : Finset ℕ) (N D x : ℕ) (h1 : ∀ y ∈ S, 1 ≤ y)
    (heq : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x ≤ y) : N * x ^ S.card ≤ (x + 1) ^ S.card * D := by
  have h2 : ∏ y ∈ S, ((1 + y) * x) ≤ ∏ y ∈ S, ((1 + x) * y) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun y hy => by
      have := hmin y hy; nlinarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h2
  have hB := upy_prod_pos S h1
  apply Nat.le_of_mul_le_mul_right _ hB
  calc N * x ^ S.card * ∏ y ∈ S, y = x ^ S.card * (N * ∏ y ∈ S, y) := by ring
    _ = x ^ S.card * ((∏ y ∈ S, (1 + y)) * D) := by rw [heq]
    _ = ((∏ y ∈ S, (1 + y)) * x ^ S.card) * D := by ring
    _ ≤ ((1 + x) ^ S.card * ∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ h2
    _ = (x + 1) ^ S.card * D * ∏ y ∈ S, y := by ring

theorem upy_W_sound : ∀ (i : ℕ) (S : Finset ℕ) (N D : ℕ), 0 < D → (∀ x ∈ S, 1 ≤ x) →
    (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → S.card = i + 1 → ∀ y ∈ S, y ≤ upy_W i D := by
  intro i
  induction i with
  | zero =>
    intro S N D hD h1 heq hc y hy
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc
    rw [Finset.mem_singleton] at hy
    subst hy
    rw [Finset.prod_singleton, Finset.prod_singleton] at heq
    have he := h1 y (Finset.mem_singleton_self y)
    have hND : D < N := by nlinarith
    show y ≤ D
    nlinarith
  | succ i ih =>
    intro S N D hD h1 heq hc y hy
    have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
    have hx : S.min' hne ∈ S := Finset.min'_mem S hne
    have hmin : ∀ y ∈ S, S.min' hne ≤ y := fun y hy => Finset.min'_le S y hy
    set x := S.min' hne with hxdef
    have hx1 := h1 x hx
    have hND := upy_lt_of_eq S hne h1 N D hD heq
    have hb := upy_minb' S N D x h1 heq hx hmin
    rw [hc] at hb
    -- `x ≤ (2 ^ (i + 2) - 1) D`
    have hcv := upy_conv x hx1 (i + 2)
    have hxb : x ≤ (2 ^ (i + 2) - 1) * D := by
      have hp : 0 < x ^ (i + 2) := Nat.pow_pos (by omega)
      have e1 : (D + 1) * x ^ (i + 2) * x ≤ (x + 1) ^ (i + 2) * D * x := by
        have : (D + 1) * x ^ (i + 2) ≤ N * x ^ (i + 2) := Nat.mul_le_mul_right _ hND
        exact Nat.mul_le_mul_right _ (le_trans this hb)
      have e2 : (x + 1) ^ (i + 2) * D * x ≤ (x ^ (i + 2 + 1) + (2 ^ (i + 2) - 1) * x ^ (i + 2)) * D := by
        calc (x + 1) ^ (i + 2) * D * x = ((x + 1) ^ (i + 2) * x) * D := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hcv
      have e3 : x ^ (i + 2) * x ≤ (2 ^ (i + 2) - 1) * D * x ^ (i + 2) := by
        have e4 : (D + 1) * x ^ (i + 2) * x = D * (x ^ (i + 2) * x) + x ^ (i + 2) * x := by ring
        have e5 : (x ^ (i + 2 + 1) + (2 ^ (i + 2) - 1) * x ^ (i + 2)) * D
            = D * (x ^ (i + 2) * x) + (2 ^ (i + 2) - 1) * D * x ^ (i + 2) := by ring
        omega
      rw [mul_comm (x ^ (i + 2)) x] at e3
      exact Nat.le_of_mul_le_mul_right e3 hp
    have hD' : D * (x + 1) ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := Nat.mul_le_mul_left _ (by omega)
    by_cases hyx : y = x
    · rw [hyx]
      calc x ≤ (2 ^ (i + 2) - 1) * D := hxb
        _ ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := by nlinarith
        _ ≤ upy_W i (D * (1 + (2 ^ (i + 2) - 1) * D)) := upy_W_ge _ _
    · have hcard : (S.erase x).card = i + 1 := by rw [Finset.card_erase_of_mem hx, hc]; rfl
      have := ih (S.erase x) (N * x) (D * (x + 1)) (Nat.mul_pos hD (by omega))
        (fun z hz => h1 z (Finset.mem_of_mem_erase hz)) (upy_erase_eq S x hx N D heq) hcard y
        (Finset.mem_erase.2 ⟨hyx, hy⟩)
      exact le_trans this (upy_W_mono i _ _ hD')

/-- Pivot node: pivot on a prime of the reduced denominator if one is known, else the plain level. -/
def upy_pvn (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  cond (Nat.beq (upy_pvr D (2 * P)) 0) (upy_plain j g P m D)
    (upy_pl (upy_pvr D (2 * P)) (upy_W (j - 1) D)
      (fun y => cond (Nat.ble m y) (upy_cb g P D y m) true) 2000 (upy_pvr D (2 * P)))

theorem upy_pvn_sound (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → upy_Inv S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : upy_Inv S P m D) (hc : S.card = j + 1)
    (hL : upy_pvn (j + 1) g P m D = true) : False := by
  unfold upy_pvn at hL
  rcases upy_pvr_sound D (2 * P) with h0 | ⟨hr, hrd⟩
  · rw [h0] at hL
    exact upy_plain_sound j g hg hj S P m D h hc hL
  · rw [upy_beq_false hr.ne_zero, cond_false] at hL
    set r := upy_pvr D (2 * P)
    have hE := upy_E_dvd D (2 * P) _ _ h.hD h.eq
    obtain ⟨y, hy, hry⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun x => x)).1 (dvd_trans hrd hE)
    obtain ⟨e, he1, hye⟩ := upy_pp_dvd y r (h.pp y hy) hr hry
    have hW := upy_W_sound j S (2 * P) D h.hD (upy_one_le S P m D h) h.eq hc y hy
    rw [show j + 1 - 1 = j by omega] at hL
    have hL' : upy_pl r (upy_W j D) (fun y => cond (Nat.ble m y) (upy_cb g P D y m) true) 2000
        (r ^ 1) = true := by rw [pow_one]; exact hL
    have hf := upy_pl_sound r (upy_W j D) _ hr.one_lt.le 2000 1 hL' e he1 (by rw [← hye]; exact hW)
    rw [← hye, Nat.ble_eq_true_of_le (h.ge y hy), cond_true] at hf
    exact upy_cb_false j g hg S P m D y m h hy hc hj h.hm
      (fun z hz => h.ge z (Finset.mem_of_mem_erase hz)) hf

/- ### The search -/

def upy_node (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  cond (Nat.blt ((m + 1) ^ j * D) (2 * P * m ^ j)) true
    (cond (Nat.beq (P % 2) 1 && Nat.beq j 2) (upy_tw P m D)
      (cond ((Nat.beq (P % 2) 0 && Nat.beq j 2) || (Nat.beq (P % 2) 1 && Nat.beq j 3))
        (upy_pvn j g P m D) (upy_plain j g P m D)))

theorem upy_node_sound (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → upy_Inv S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : upy_Inv S P m D) (hc : S.card = j + 1)
    (hL : upy_node (j + 1) g P m D = true) : False := by
  unfold upy_node at hL
  have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
  by_cases hf : (m + 1) ^ (j + 1) * D < 2 * P * m ^ (j + 1)
  · have hx : S.min' hne ∈ S := Finset.min'_mem S hne
    have hb := upy_minb S P m D _ h hx (fun y hy => Finset.min'_le S y hy)
    rw [hc] at hb
    exact upy_mono (j + 1) (2 * P) D m _ h.hm (h.ge _ hx) hf hb
  · rw [upy_blt_false hf, cond_false] at hL
    by_cases htw : P % 2 = 1 ∧ j + 1 = 2
    · rw [upy_beq_true htw.1, upy_beq_true htw.2, Bool.and_self, cond_true] at hL
      exact upy_tw_sound S P m D h (by rw [hc, htw.2]) htw.1 hL
    · have e1 : (Nat.beq (P % 2) 1 && Nat.beq (j + 1) 2) = false := by
        cases h1 : Nat.beq (P % 2) 1 <;> cases h2 : Nat.beq (j + 1) 2 <;> try rfl
        exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩ htw
      rw [e1, cond_false] at hL
      cases hq : ((Nat.beq (P % 2) 0 && Nat.beq (j + 1) 2) || (Nat.beq (P % 2) 1 && Nat.beq (j + 1) 3))
      · rw [hq, cond_false] at hL
        exact upy_plain_sound j g hg hj S P m D h hc hL
      · rw [hq, cond_true] at hL
        exact upy_pvn_sound j g hg hj S P m D h hc hL

def upy_chk (j : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun P _ D => !(Nat.beq D (2 * P)))
    (fun i ih P m D => cond (Nat.beq i 0) (upy_L1 P m (2 * P) D) (upy_node (i + 1) ih P m D)) j

theorem upy_chk_sound : ∀ j P m D (S : Finset ℕ), upy_chk j P m D = true → upy_Inv S P m D →
    S.card = j → False := by
  intro j
  induction j with
  | zero =>
    intro P m D S hL h hc
    rw [Finset.card_eq_zero] at hc
    subst hc
    have heq := h.eq
    rw [Finset.prod_empty, Finset.prod_empty] at heq
    change (!(Nat.beq D (2 * P))) = true at hL
    rw [upy_beq_true (by omega)] at hL
    exact absurd hL (by simp)
  | succ i ih =>
    intro P m D S hL h hc
    change cond (Nat.beq i 0) (upy_L1 P m (2 * P) D) (upy_node (i + 1) (upy_chk i) P m D) = true
      at hL
    by_cases hi : i = 0
    · subst hi
      rw [upy_beq_true rfl, cond_true] at hL
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc
      have heq := h.eq
      rw [Finset.prod_singleton, Finset.prod_singleton] at heq
      have he := Finset.mem_singleton_self e
      exact upy_L1_sound P m (2 * P) D hL h.hD e (h.ge e he) heq (h.cop e he)
    · rw [upy_beq_false hi, cond_false] at hL
      exact upy_node_sound i (upy_chk i) ih (by omega) S P m D h hc hL

/- ### From a unitary perfect number to its parts -/

theorem upy_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n
  := upw1052_sum_all n hn

theorem upy_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0
  := upw1052_prod_ne_zero n T hT

theorem upy_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d))
  := upw1052_sub_mem n hn T hT

theorem upy_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0
  := upw1052_fact_ne n p hp

theorem upy_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T
  := upw1052_pf_prod n T hT

theorem upy_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d
  := upw1052_right_inv n hn d hd

theorem upy_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
  := upw1052_sum_eq_prod n hn

theorem upy_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n
  := upw1052_formula n h

theorem upy_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p
  := upw1052_part_ge n p hp

theorem upy_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

/-- A unitary perfect number with `k` distinct prime factors gives a set of `k` parts. -/
theorem upy_parts (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ S : Finset ℕ, upy_Inv S 1 2 1 ∧ S.card = n.primeFactors.card := by
  have hf := upy_formula n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := upy_part_cop n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := upy_part_ge n q hq
    omega
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact upy_part_ge n p hp
  · intro x _
    exact Nat.coprime_one_right x
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact upy_part_cop n p q hp hq (fun h => hxy (by rw [h]))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (isPrimePow_nat_iff _).2 ⟨p, n.factorization p, (Nat.mem_primeFactors.1 hp).1,
      Nat.pos_of_ne_zero (upy_fact_ne n p hp), rfl⟩
  · rw [Finset.prod_image hinj, Finset.prod_image hinj, hf]
    rw [hnp]
    ring

theorem upy_no (k : ℕ) (hk : upy_chk k 1 2 1 = true) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ k := by
  intro n hn hc
  obtain ⟨S, hS, hcard⟩ := upy_parts n hn
  exact upy_chk_sound k 1 2 1 S hk hS (by rw [hcard, hc])


theorem upy_chk9 : upy_chk 9 1 2 1 = true := by decide +kernel


theorem upy_nine : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9 :=
  upy_no 9 upy_chk9

theorem upq1052_main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False := by
  intro n hn h7 h9
  have hn7 := upw1052_seven n hn
  have hn8 := upw1052_eight n hn
  have hn9 := upy_nine n hn
  omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := OMA.Helpers.upq1052_main
-- Re-run after the statement or reduction merged upstream.
