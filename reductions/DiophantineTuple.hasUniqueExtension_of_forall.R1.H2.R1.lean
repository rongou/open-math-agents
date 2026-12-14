import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1

-- Reduction DiophantineTuple.hasUniqueExtension_of_forall.R1.H2.R1
-- Credit: @Eloitor

/-
# A determinant gap and a descent for the strong Diophantine quintuple conjecture

For a sorted quadruple a < b < c < d let s,t,x,y,z be the positive square roots
associated with ac,bc,ad,bd,cd respectively, and write g = b - a.
Set K = sy - tx and B = ty - sx. The identity B² - g²z² = K² - g²
forces either K = g (the regular extension) or K² > 2gz.
On the other hand K(sy + tx) = g(d - c). Combining the two inequalities
forces g²d > 64a²b²c³ in the irregular case.

The inverse Pell step for the fixed pair b,c expresses every larger extension
as an iterate of regularExtension b c from a seed below c. The gap removes
the first step for every seed and the second for zero. A Pell square identity excludes the second
and third steps from a, using divisibility for the third step. The three
remaining tests concern a single square on these explicitly generated orbits.
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1

open DiophantineTuple

theorem root_of_square {m : ℕ} (hm : IsSquare m) : ∃ t : ℕ, t ^ 2 = m := by
  obtain ⟨t, ht⟩ := hm
  exact ⟨t, by rw [sq, ← ht]⟩

theorem step_formula {b c a t r s : ℕ}
    (ht : t ^ 2 = b*c+1) (hr : r ^ 2 = b*a+1) (hs : s ^ 2 = c*a+1) :
    regularExtension b c a = b+c+a+2*b*c*a+2*t*r*s := by
  unfold regularExtension
  rw [← ht, ← hr, ← hs, ← mul_pow, ← mul_pow, sq, Nat.sqrt_eq]
  ring

theorem step_root {b c a t r s : ℕ}
    (ht : t ^ 2 = b*c+1) (hr : r ^ 2 = b*a+1) (hs : s ^ 2 = c*a+1) :
    (t*r+b*s) ^ 2 = b * regularExtension b c a + 1 := by
  rw [step_formula ht hr hs, add_sq, mul_pow, mul_pow, ht, hr, hs]
  ring

-- Invert the Pell step on the two roots. The inequality makes subtraction exact.
theorem inverse_root {b c d t y z : ℕ} (hbd : b < d)
    (ht : t ^ 2 = b*c+1) (hy : y ^ 2 = b*d+1) (hz : z ^ 2 = c*d+1) :
    ∃ p : ℕ, t*y = b*z+p ∧
      p^2 + b*(2*t*y*z) = b*(b+c+d+2*b*c*d)+1 := by
  have hh : (b*z)^2 < (t*y)^2 := by
    rw [mul_pow, mul_pow, ht, hy, hz]
    nlinarith only [Nat.mul_le_mul_left b hbd.le, Nat.zero_le (b*c)]
  have hle : b*z ≤ t*y := by
    by_contra! h
    exact (not_le_of_gt hh) (Nat.pow_le_pow_left h.le _)
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨p, hp, ?_⟩
  calc
    _ = p^2 + 2*(b*z)*(t*y) := by ring
    _ = (t*y)^2 + (b*z)^2 := by rw [hp]; ring
    _ = _ := by rw [mul_pow, mul_pow, ht, hy, hz]; ring

theorem descend {b c d : ℕ} (hb : 1 < b) (hbc : b < c) (hcd : c < d)
    (hbc' : IsSquare (b*c+1)) (hbd : IsSquare (b*d+1)) (hcd' : IsSquare (c*d+1)) :
    ∃ h : ℕ, h < d ∧ IsSquare (b*h+1) ∧ IsSquare (c*h+1) ∧
      regularExtension b c h = d := by
  obtain ⟨t, ht⟩ := root_of_square hbc'
  obtain ⟨y, hy⟩ := root_of_square hbd
  obtain ⟨z, hz⟩ := root_of_square hcd'
  obtain ⟨p, hp, hp'⟩ := inverse_root (hbc.trans hcd) ht hy hz
  obtain ⟨q, hq, hq'⟩ := inverse_root hcd (show t^2 = c*b+1 by rw [ht, mul_comm b]) hz hy
  rw [mul_right_comm (2*t) z y, add_comm c b, mul_right_comm 2 c b] at hq'
  have hle : 2*t*y*z ≤ b+c+d+2*b*c*d := by
    by_contra! h
    have := Nat.mul_le_mul_left b (show b+c+d+2*b*c*d+1 ≤ 2*t*y*z from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  obtain ⟨h, he⟩ := Nat.exists_eq_add_of_le hle
  rw [he, Nat.mul_add b (2*t*y*z)] at hp'
  rw [he, Nat.mul_add c (2*t*y*z)] at hq'
  have hp2 : p^2 = b*h+1 := by omega
  have hq2 : q^2 = c*h+1 := by omega
  have hrev : t*p+b*q = y := by
    suffices t*p+b*q+(t*b*z+b*c*y) = y+(t*b*z+b*c*y) from Nat.add_right_cancel this
    calc
      _ = t*(b*z+p)+b*(c*y+q) := by ring
      _ = t^2*y+t*b*z := by rw [← hp, ← hq]; ring
      _ = _ := by rw [ht]; ring
  have hstep := step_root ht hp2 hq2
  rw [hrev, hy] at hstep
  have hd : regularExtension b c h = d :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_right_cancel hstep.symm)
  refine ⟨h, ?_, ⟨p, by rw [← sq, hp2]⟩, ⟨q, by rw [← sq, hq2]⟩, hd⟩
  rw [← hd]
  unfold regularExtension
  omega

theorem orbit {b c : ℕ} (hb : 1 < b) (hbc : b < c) (hbc' : IsSquare (b*c+1))
    (d : ℕ) (hbd : IsSquare (b*d+1)) (hcd : IsSquare (c*d+1)) :
    ∃ h n : ℕ, h < c ∧ IsSquare (b*h+1) ∧ IsSquare (c*h+1) ∧
      (regularExtension b c)^[n] h = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases lt_trichotomy d c with hd | rfl | hd
    · exact ⟨d, 0, hd, hbd, hcd, rfl⟩
    · obtain ⟨z,hz⟩ := root_of_square hcd
      rcases le_or_gt z d with h | h
      · nlinarith only [hz, Nat.pow_le_pow_left h 2]
      · nlinarith only [hz, Nat.pow_le_pow_left (show d+1 ≤ z from h) 2, hbc, hb]
    · obtain ⟨u, hu, hu1, hu2, hu3⟩ := descend hb hbc hd hbc' hbd hcd
      obtain ⟨v,n,hv,hv1,hv2,hv3⟩ := ih u hu hu1 hu2
      exact ⟨v,n+1,hv,hv1,hv2, by rw [Function.iterate_succ_apply', hv3, hu3]⟩

theorem step_pair {b c a t r s : ℕ}
    (ht : t^2 = b*c+1) (hr : r^2 = b*a+1) (hs : s^2 = c*a+1) :
    (t*r+b*s)^2 = b * regularExtension b c a + 1 ∧
    (t*s+c*r)^2 = c * regularExtension b c a + 1 := by
  refine ⟨step_root ht hr hs, ?_⟩
  rw [step_formula ht hr hs, add_sq, mul_pow, mul_pow, ht, hr, hs]
  ring

-- If the root pair moves by the unit T + U√(bc), then a*d + U² is a square.
theorem pell_square {a b c d r s T U : ℕ} (hb : 0 < b)
    (hr : r^2 = b*a+1) (hs : s^2 = c*a+1)
    (hT : T^2 = b*c*U^2+1) (hy : (T*r+b*U*s)^2 = b*d+1) :
    a*d+U^2 = (a*T+r*s*U)^2 := by
  apply Nat.eq_of_mul_eq_mul_left hb
  rw [add_sq, mul_pow, mul_pow, mul_pow r s, hr, hs, hT]
  rw [add_sq, mul_pow, mul_pow, mul_pow b U, hr, hs, hT] at hy
  linarith only [congrArg (fun w : ℕ => a*w) hy]

theorem third_square {a b c t r s U : ℕ}
    (hb : 0 < b) (ht : t^2 = b*c+1) (hr : r^2 = b*a+1) (hs : s^2 = c*a+1)
    (hU : U+1 = 4*t^2) :
    ∃ L : ℕ, a * (regularExtension b c)^[3] a + U^2 = L^2 ∧
      L + 2*a*t = U*(a*t+r*s) := by
  let T := t*(4*b*c+1)
  have hu : U = 4*b*c+3 := by linarith only [hU, ht]
  have hT : T^2 = b*c*U^2+1 := by
    unfold T
    rw [mul_pow, ht, hu]
    ring
  obtain ⟨hr1,hs1⟩ := step_pair ht hr hs
  obtain ⟨hr2,hs2⟩ := step_pair ht hr1 hs1
  have hr3 := step_root ht hr2 hs2
  have hrel : t*(t*(t*r+b*s)+b*(t*s+c*r))+b*(t*(t*s+c*r)+c*(t*r+b*s)) =
      T*r+b*U*s := by
    unfold T
    rw [hu]
    calc
      _ = t*(t^2+3*b*c)*r + b*(3*t^2+b*c)*s := by ring
      _ = _ := by rw [ht]; ring
  rw [hrel] at hr3
  exact ⟨_, pell_square hb hr hs hT hr3, by unfold T; rw [hu]; ring⟩

theorem no_pythagorean {a t m : ℕ} (ha : 0 < a) (ht : 0 < t)
    (h : 4*a*t*m+m^2 = 4*t^2) : False := by
  have he : (2*a*t+m)^2 = (2*t)^2*(a^2+1) := by linarith only [h]
  obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (2*t)^2 ∣ (2*a*t+m)^2 from ⟨_,he⟩)
  rw [hv, mul_pow (2*t) v] at he
  have hv2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2*t)^2) he
  rcases le_or_gt v a with hh | hh
  · nlinarith only [hv2,Nat.pow_le_pow_left hh 2]
  · nlinarith only [hv2,ha,Nat.pow_le_pow_left (show a+1 ≤ v from hh) 2]

-- The defect m between two putative square roots forces a multiple of U
-- strictly between zero and 2U. The resulting equality is impossible.
theorem defect_obstruction {a t U m L x A : ℕ} (ha : 0 < a) (hat : a < t)
    (hu : U+1 = 4*t^2) (hA : 2*a*t+1 ≤ A)
    (hL : L+2*a*t = U*A) (hm : L = x+m) (hx : m*(L+x)+1 = U^2) : False := by
  have ht : 0 < t := by omega
  have hb : 4*a*t < U := by
    nlinarith only [hu, Nat.mul_le_mul_right t (show a+1 ≤ t from hat), ht]
  have hU : 1 < U := by nlinarith only [hu,ht]
  have hlarge : (4*a*t+1)*U ≤ 2*L := by
    linarith only [Nat.mul_le_mul_right U hA,hb,hL]
  have hmu : m < U := by
    have hut : U ≤ L := by
      have hpos : 1 ≤ a*t := Nat.mul_pos ha ht
      linarith only [hlarge, Nat.mul_le_mul_right U hpos, hU]
    by_contra! h
    nlinarith only [Nat.mul_le_mul h (show U ≤ L+x by omega), hx]
  have hmb : 4*a*t*m < U := by
    have hle : 4*a*t*U ≤ L+x := by
      linarith only [hlarge,hm,hmu]
    suffices 4*a*t*m*U < U*U from Nat.lt_of_mul_lt_mul_right this
    linarith only [Nat.mul_le_mul_left m hle, hx]
  have hmt : m < t := by
    by_contra! h
    have hle : t ≤ a*m := by nlinarith only [Nat.mul_le_mul (show 1 ≤ a from ha) h]
    nlinarith only [Nat.mul_le_mul_left t hle,hmb,hu]
  have hpos : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, zero_mul] at hx
    nlinarith only [hx,hU]
  have hmul : 2*m*A*U+1 = U*U+(4*a*t*m+m^2) := by
    linarith only [hx,congrArg (fun w : ℕ => 2*m*w) hL,congrArg (fun w : ℕ => m*w) hm]
  have hlo : 1 < 4*a*t*m+m^2 := by
    have hpos' : 0 < a*t*m := by positivity
    nlinarith only [hpos',Nat.zero_le (m^2)]
  have hhi : 4*a*t*m+m^2 < 2*U+1 := by
    linarith only [hmb, Nat.pow_lt_pow_left hmt (by decide : 2 ≠ 0), hu, hU]
  have hk : 2*m*A = U+1 := by
    rcases lt_trichotomy (2*m*A) (U+1) with h | h | h
    · linarith only [Nat.mul_le_mul_right U (show 2*m*A ≤ U by omega),hmul,hlo]
    · exact h
    · linarith only [Nat.mul_le_mul_right U (show U+2 ≤ 2*m*A by omega),hmul,hhi]
  rw [hk] at hmul
  exact no_pythagorean ha ht (by linarith only [hmul,hu] : 4*a*t*m+m^2 = 4*t^2)

theorem no_third {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : IsSquare (b*a+1)) (hca : IsSquare (c*a+1)) (hbc' : IsSquare (b*c+1)) :
    ¬ IsSquare (a * (regularExtension b c)^[3] a + 1) := by
  obtain ⟨r,hr⟩ := root_of_square hba
  obtain ⟨s,hs⟩ := root_of_square hca
  obtain ⟨t,ht⟩ := root_of_square hbc'
  have hat : a < t := by
    by_contra! h
    nlinarith only [ht, Nat.pow_le_pow_left h 2, Nat.mul_le_mul hab.le (hab.trans hbc).le]
  have hrs : a*t < r*s := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    rw [mul_pow, mul_pow, hr, hs, ht] at hh
    nlinarith only [hh, Nat.mul_le_mul_right a hab.le, Nat.zero_le (c*a)]
  let U := 4*b*c+3
  have hu : U+1 = 4*t^2 := by unfold U; rw [ht]; ring
  obtain ⟨L, hsq, hL⟩ := third_square (ha.trans hab) ht hr hs hu
  intro hx
  obtain ⟨x,hx⟩ := root_of_square hx
  have hle : x ≤ L := by
    by_contra! h
    have hu1 : 1 ≤ U := by unfold U; omega
    linarith only [hsq, hx, Nat.pow_lt_pow_left h (by decide : 2 ≠ 0),
      Nat.pow_le_pow_left hu1 2]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hle
  apply defect_obstruction ha hat hu (by linarith only [hrs] : 2*a*t+1 ≤ a*t+r*s) hL hm
  rw [hm] at hsq ⊢
  linarith only [hsq,hx]

theorem no_second {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hba : IsSquare (b*a+1)) (hca : IsSquare (c*a+1)) (hbc : IsSquare (b*c+1)) :
    ¬ IsSquare (a * (regularExtension b c)^[2] a + 1) := by
  obtain ⟨r, hr⟩ := root_of_square hba
  obtain ⟨s, hs⟩ := root_of_square hca
  obtain ⟨t, ht⟩ := root_of_square hbc
  obtain ⟨hr1,hs1⟩ := step_pair ht hr hs
  have hr2 := step_root ht hr1 hs1
  have hrel : t*(t*r+b*s)+b*(t*s+c*r) = (2*b*c+1)*r + b*(2*t)*s := by
    linarith only [congrArg (fun w : ℕ => r*w) ht]
  rw [hrel] at hr2
  have hT : (2*b*c+1)^2 = b*c*(2*t)^2+1 := by rw [mul_pow 2 t,ht]; ring
  let L := a*(2*b*c+1)+r*s*(2*t)
  have he : a * (regularExtension b c)^[2] a + (2*t)^2 = L^2 :=
    pell_square (ha.trans hab) hr hs hT hr2
  have hrs : t ≤ r*s := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [mul_pow, hr, hs, ht] at hh
    have h1 : b ≤ b*a := by simpa using Nat.mul_le_mul_left b (show 1 ≤ a from ha)
    have h2 : c ≤ c*a := by simpa using Nat.mul_le_mul_left c (show 1 ≤ a from ha)
    nlinarith only [hh, Nat.mul_le_mul h1 h2, Nat.zero_le (b*a), Nat.zero_le (c*a)]
  have hlow : (2*t)^2 < 2*L := by
    unfold L
    linarith only [Nat.mul_le_mul_right t hrs, Nat.zero_le (a*b*c), ha]
  intro hx
  obtain ⟨x,hx⟩ := root_of_square hx
  rcases le_or_gt L x with h | h
  · nlinarith only [he,hx,ht,Nat.zero_le (b*c),Nat.pow_le_pow_left h 2]
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
    rw [hv] at he hlow
    nlinarith only [he,hx,hlow,Nat.pow_le_pow_left (show x ≤ v by omega) 2]

-- Two determinants of the four roots, with g = b - a.
-- If K is not g then the second determinant must exceed g*z.
theorem determinant_gap {c d g z K B : ℕ} (hgc : g < c)
    (hcd : c < d) (hz : z^2 = c*d+1) (hne : K ≠ g)
    (hid : B^2 = K^2 + g^2*c*d) : 2*g*z < K^2 := by
  have hb : (g*c)^2 ≤ B^2 := by
    rw [hid, mul_pow, sq c, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ hcd.le) (Nat.le_add_left _ _)
  have he : B^2 + g^2 = K^2 + (g*z)^2 := by
    rw [hid, mul_pow, hz]; ring
  rcases lt_trichotomy B (g*z) with h | h | h
  · have hgb : g*c ≤ B := by
      by_contra! h'
      exact (not_lt_of_ge hb) (Nat.pow_lt_pow_left h' (by decide))
    have hg2 : g*g ≤ B := (Nat.mul_le_mul_left g hgc.le).trans hgb
    nlinarith only [he, hg2, Nat.pow_le_pow_left (show B+1 ≤ g*z from h) 2,
      Nat.zero_le (K^2), Nat.zero_le B]
  · rw [h] at he
    rcases lt_or_gt_of_ne hne with hk | hk
    · nlinarith only [he, Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)]
    · nlinarith only [he, Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)]
  · nlinarith only [he, Nat.pow_le_pow_left (show g*z+1 ≤ B from h) 2, Nat.zero_le (g^2)]

theorem amplify_gap {a b c d g z K V : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hz : z^2 = c*d+1) (hK : 2*g*z < K^2)
    (hV : 4*a*b*c*d ≤ V^2) (hKV : K*V ≤ g*d) :
    64*a^2*b^2*c^3 < g^2*d := by
  have h1 := Nat.mul_lt_mul_of_pos_right hK (show 0 < 4*a*b*c*d by positivity)
  have h2 := Nat.mul_le_mul_left (K^2) hV
  have h3 := Nat.pow_le_pow_left hKV 2
  rw [← mul_pow] at h2
  have h4 : 8*a*b*c*z < g*d := by
    suffices g*d*(8*a*b*c*z) < g*d*(g*d) from Nat.lt_of_mul_lt_mul_left this
    exact lt_of_eq_of_lt (by ring : g*d*(8*a*b*c*z) = 2*g*z*(4*a*b*c*d))
      ((h1.trans_le h2).trans_le h3 |>.trans_eq (sq (g*d)))
  have h5 := Nat.pow_lt_pow_left h4 (by decide : 2 ≠ 0)
  rw [mul_pow, hz, mul_pow g d] at h5
  suffices 64*a^2*b^2*c^3*d < g^2*d*d from Nat.lt_of_mul_lt_mul_right this
  nlinarith only [h5, Nat.zero_le ((8*a*b*c)^2)]


theorem equality_case {a b c d g r s t x : ℕ} (hg : 0 < g) (hbg : b = a+g)
    (hr : r^2 = b*a+1) (hs : s^2 = c*a+1) (ht : t^2 = b*c+1) (hx : x^2 = a*d+1)
    (hk : (t*x+g)^2 + g*c = (t*x)^2 + g*d) :
    d = regularExtension b c a := by
  have hd : d = c+2*t*x+g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [hk]
  have hax : a*t ≤ x := by
    by_contra! h
    rw [hd] at hx
    nlinarith only [hx, Nat.mul_le_mul_right x h.le, Nat.zero_le (a*c),
      Nat.zero_le (a*g), Nat.zero_le (x*x)]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hax
  have hu2 : u^2 = (r*s)^2 := by
    rw [mul_pow, hr, hs]
    rw [hd, hu] at hx
    rw [hbg] at ht ⊢
    linarith only [hx, congrArg (fun w : ℕ => a^2*w) ht]
  have hur : u = r*s := by
    rcases lt_trichotomy u (r*s) with h | h | h
    · exact absurd hu2 (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne
    · exact h
    · exact absurd hu2 (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).ne'
  rw [step_formula ht hr hs, hd, hu, hur, hbg]
  rw [hbg] at ht
  linarith only [congrArg (fun w : ℕ => 2*a*w) ht]

theorem irregular_gap {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hba : IsSquare (b*a+1)) (hca : IsSquare (c*a+1)) (hbc' : IsSquare (b*c+1))
    (had : IsSquare (a*d+1)) (hbd : IsSquare (b*d+1)) (hcd' : IsSquare (c*d+1))
    (hne : d ≠ regularExtension b c a) :
    64*a^2*b^2*c^3 < (b-a)^2*d := by
  obtain ⟨r,hr⟩ := root_of_square hba
  obtain ⟨s,hs⟩ := root_of_square hca
  obtain ⟨t,ht⟩ := root_of_square hbc'
  obtain ⟨x,hx⟩ := root_of_square had
  obtain ⟨y,hy⟩ := root_of_square hbd
  obtain ⟨z,hz⟩ := root_of_square hcd'
  let g := b-a
  have hg : 0 < g := by omega
  have hbg : b = a+g := by omega
  have he : (s*y)^2 + g*c = (t*x)^2 + g*d := by
    rw [mul_pow, mul_pow, hs, hy, ht, hx, hbg]; ring
  have hsy : t*x ≤ s*y := by
    by_contra! h
    have := Nat.mul_le_mul_left g hcd.le
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le hsy
  have hneK : K ≠ g := by
    intro heq
    rw [hK, heq] at he
    exact hne (equality_case hg hbg hr hs ht hx he)
  have heB : (t*y)^2 = (s*x)^2 + g*(c+d) + g*(a+b)*c*d := by
    rw [mul_pow, mul_pow, ht, hy, hs, hx, hbg]; ring
  have hty : s*x ≤ t*y := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hty
  have hid : B^2 = K^2 + g^2*c*d := by
    have hdet : (t*y)^2 + (s*x)^2 = (s*y)^2 + (t*x)^2 + g^2*c*d := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ht, hy, hs, hx, hbg]; ring
    have h1 : (t*y)^2 + (s*x)^2 = B^2 + 2*(s*x)*(t*y) := by rw [hB]; ring
    have h2 : (s*y)^2 + (t*x)^2 = K^2 + 2*(t*x)*(s*y) := by rw [hK]; ring
    linarith only [hdet,h1,h2]
  have hbig := determinant_gap (by omega) hcd hz hneK hid
  have hV : 4*a*b*c*d ≤ (s*y+t*x)^2 := by
    have h1 : a*b*c*d ≤ (t*x)^2 := by
      rw [mul_pow, ht, hx]
      nlinarith only [Nat.zero_le (b*c), Nat.zero_le (a*d)]
    have h2 := Nat.pow_le_pow_left (show 2*(t*x) ≤ s*y+t*x by omega) 2
    linarith only [h1,h2]
  have hKV : K*(s*y+t*x) ≤ g*d := by
    rw [hK] at he ⊢
    linarith only [he, Nat.zero_le (g*c)]
  exact amplify_gap ha (by omega) (by omega) (by omega) hz hbig hV hKV

theorem coarse_gap {a b c d : ℕ} (ha : 0 < a)
    (h : 64*a^2*b^2*c^3 < (b-a)^2*d) : 64*c^3 < d := by
  have h1 := Nat.pow_le_pow_left (show 1 ≤ a from ha) 2
  have h2 := Nat.mul_le_mul_right (64*b^2*c^3) h1
  have h3 := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (Nat.sub_le b a) 2)
  suffices b^2 * (64*c^3) < b^2 * d from Nat.lt_of_mul_lt_mul_left this
  linarith only [h,h2,h3]

theorem root_bound {m n c t : ℕ} (hc : 0 < c) (hm : m ≤ c) (hn : n ≤ 4*c)
    (ht : t^2 = m*n+1) : t ≤ 3*c := by
  by_contra! h
  nlinarith only [ht, Nat.mul_le_mul hm hn, Nat.pow_lt_pow_left h (by decide : 2 ≠ 0),
    Nat.pow_le_pow_left (show 1 ≤ c from hc) 2]

theorem small_step {b c u : ℕ} (hbc : b < c) (hu : u ≤ 4*c)
    (hbc' : IsSquare (b*c+1)) (hbu : IsSquare (b*u+1)) (hcu : IsSquare (c*u+1)) :
    regularExtension b c u ≤ 64*c^3 := by
  obtain ⟨t,ht⟩ := root_of_square hbc'
  obtain ⟨r,hr⟩ := root_of_square hbu
  obtain ⟨s,hs⟩ := root_of_square hcu
  have hc : 0 < c := by omega
  have ht' : t ≤ c := by
    by_contra! h
    nlinarith only [ht, Nat.mul_le_mul_right c hbc.le, Nat.pow_le_pow_left
      (show c+1 ≤ t from h) 2, hc]
  have hr' := root_bound hc hbc.le hu hr
  have hs' := root_bound hc le_rfl hu hs
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul ht' hr') hs'
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_right c hbc.le) hu
  have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show 1 ≤ c from hc) 2)
  rw [step_formula ht hr hs]
  linarith only [h1,h2,h3,hbc,hu,hc]

theorem zero_twice {b c : ℕ} (hbc : b < c) (hbc' : IsSquare (b*c+1)) :
    regularExtension b c (regularExtension b c 0) ≤ 64*c^3 := by
  obtain ⟨t,ht⟩ := root_of_square hbc'
  have ht' : t ≤ c := by
    by_contra! h
    nlinarith only [ht, Nat.mul_le_mul_right c hbc.le, Nat.pow_le_pow_left
      (show c+1 ≤ t from h) 2, hbc, Nat.zero_le b]
  have hz : regularExtension b c 0 = b+c+2*t := by
    rw [step_formula ht (r := 1) (s := 1) (by simp) (by simp)]
    ring
  refine small_step hbc (by omega) ⟨t, by rw [← sq, ht]⟩ ?_ ?_
  · exact ⟨t+b, by rw [hz, ← sq, add_sq, ht]; ring⟩
  · exact ⟨t+c, by rw [hz, ← sq, add_sq, ht]; ring⟩

/-- Return to the orbit starting at a. Distance one gives the regular
extension. Distances two and three are excluded by the Pell square identities. -/
def H1 : Prop :=
  ∀ a b c n : ℕ, 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    4 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] a →
    ¬ IsSquare (a * (regularExtension b c)^[n] a + 1)

/-- The orbit from zero, whose first positive element is b+c+2√(bc+1). -/
def H2 : Prop :=
  ∀ a b c n : ℕ, 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    3 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] 0 →
    ¬ IsSquare (a * (regularExtension b c)^[n] 0 + 1)

/-- A different positive seed from the finite interval below c. -/
def H3 : Prop :=
  ∀ a b c h n : ℕ, 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    0 < h → h < c → h ≠ a → IsSquare (b*h+1) → IsSquare (c*h+1) →
    2 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] h →
    ¬ IsSquare (a * (regularExtension b c)^[n] h + 1)

theorem ordered (h1 : H1) (h2 : H2) (h3 : H3)
    {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hba : IsSquare (b*a+1)) (hca : IsSquare (c*a+1)) (hbc' : IsSquare (b*c+1))
    (had : IsSquare (a*d+1)) (hbd : IsSquare (b*d+1)) (hcd' : IsSquare (c*d+1)) :
    d = regularExtension b c a := by
  by_contra hne
  have gap := irregular_gap ha hab hbc hcd hba hca hbc' had hbd hcd' hne
  have big := coarse_gap ha gap
  obtain ⟨h,n,hlt,hbh,hch,he⟩ := orbit (by omega) hbc hbc' d hbd hcd'
  have hn : 2 ≤ n := by
    by_contra! hsmall
    interval_cases n
    · change h = d at he
      omega
    · change regularExtension b c h = d at he
      exact big.not_ge (he ▸ small_step hbc (by omega : h ≤ 4*c) hbc' hbh hch)
  subst d
  by_cases h0 : h = 0
  · subst h
    rcases eq_or_lt_of_le hn with heq | hgt
    · subst n
      exact big.not_ge (zero_twice hbc hbc')
    exact h2 a b c n ha hab hbc hba hca hbc' hgt gap had
  by_cases heq : h = a
  · subst h
    rcases eq_or_lt_of_le hn with heq | hgt
    · subst n
      exact no_second ha hab hba hca hbc' had
    rcases eq_or_lt_of_le (show 3 ≤ n from hgt) with heq | hgt'
    · subst n
      exact no_third ha hab hbc hba hca hbc' had
    exact h1 a b c n ha hab hbc hba hca hbc' hgt' gap had
  exact h3 a b c h n ha hab hbc hba hca hbc' (by omega) hlt heq hbh hch hn gap had

theorem main : H1 → H2 → H3 → OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1.H2 := by
  intro h1 h2 h3 a b c d e hcard hd he hdmax hemax hne
  let S : Finset ℕ := {a,b,c}
  let f := S.orderEmbOfFin hcard
  have hm : StrictMono f := (S.orderEmbOfFin hcard).strictMono
  have hmem : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have h01 : f 0 < f 1 := hm (by decide)
  have h12 : f 1 < f 2 := hm (by decide)
  have hmax : f 2 ≤ max a (max b c) := by
    have hh := hmem 2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  have unique : ∀ u : ℕ, IsIntegralDiophantineTuple {a,b,c,u} →
      max a (max b c) < u → u = regularExtension (f 1) (f 2) (f 0) := by
    intro u hu hu'
    have hsub : S ⊆ ({a,b,c,u} : Finset ℕ) := by
      simp [S, Finset.insert_subset_iff]
    have m0 := hsub (hmem 0)
    have m1 := hsub (hmem 1)
    have m2 := hsub (hmem 2)
    have mu : u ∈ ({a,b,c,u} : Finset ℕ) := by simp
    have h2u := hmax.trans_lt hu'
    exact ordered h1 h2 h3 (Nat.pos_of_ne_zero (hu.1 _ m0)) h01 h12 h2u
      (hu.2 _ m1 _ m0 h01.ne') (hu.2 _ m2 _ m0 (h01.trans h12).ne')
      (hu.2 _ m1 _ m2 h12.ne) (hu.2 _ m0 _ mu ((h01.trans h12).trans h2u).ne)
      (hu.2 _ m1 _ mu (h12.trans h2u).ne) (hu.2 _ m2 _ mu h2u.ne)
  exact (hne ((unique d hd hdmax).trans (unique e he hemax).symm)).elim

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1
