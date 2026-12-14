import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1
import Mathlib

-- Step mo-268590.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction mo-268590.R1.H1.R1.H3.R1
-- Credit: @shiahn112 (builds on the reduction framework by @parton69)
-- H1 := LargeAt 3: no seven-digit shared-index palindrome in four consecutive bases b..b+3, b >= 72.
-- Proof: digit relations between bases b+1 and b+2, then congruences in bases b and b+3,
-- checked by a certificate over b = 12r+s (ray mode for r >= 12, exact mode for r = 6..11).

namespace Pal7Sol

open OMA.S_mo_268590

/-- A seven-digit palindrome with digits `a b c d c b a` in base `q`. -/
def pv (q a b c d : ℕ) : ℕ := a*(q^6+1)+b*(q^5+q)+c*(q^4+q^2)+d*q^3

theorem sevenDigit {q N : ℕ} (q2 : 2 ≤ q) (hp : NontrivPalindrome q N)
    (len : (Nat.digits q N).length = 7) :
    ∃ a b c d : ℕ, 0 < a ∧ a < q ∧ b < q ∧ c < q ∧ d < q ∧ N = pv q a b c d := by
  have dig : ∃ a b c d e f g, Nat.digits q N = [a,b,c,d,e,f,g] := by
    match h : Nat.digits q N, len with
    | [a,b,c,d,e,f,g], _ => exact ⟨a,b,c,d,e,f,g,rfl⟩
  obtain ⟨a,b,c,d,e,f,g,eq⟩ := dig
  have rev := hp.2
  rw [eq] at rev
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq] at rev
  obtain ⟨hga,hfb,hec,-,-,-,-⟩ := rev
  subst hga hfb hec
  have nz : N ≠ 0 := by rintro rfl; simp at eq
  have last : g ≠ 0 := by
    have h := Nat.getLast_digit_ne_zero q nz
    simpa [eq] using h
  have bounds : ∀ i ∈ Nat.digits q N, i < q := fun i hi => Nat.digits_lt_base (by omega) hi
  refine ⟨g,f,e,d,Nat.pos_of_ne_zero last,bounds g (by simp [eq]),bounds f (by simp [eq]),
    bounds e (by simp [eq]),bounds d (by simp [eq]),?_⟩
  rw [← Nat.ofDigits_digits q N, eq]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, pv]
  ring

theorem pv_split (q a b c d : ℕ) :
    pv q a b c d = (q*a+b)*q^5 + (c*q^4+d*q^3+c*q^2+b*q+a) := by
  unfold pv; ring

theorem digit_step {q d k rest : ℕ} (hd : d < q) (hr : rest < q^k) : d*q^k+rest < q^(k+1) := by
  have h := Nat.mul_le_mul_right (q^k) (Nat.succ_le_of_lt hd)
  rw [Nat.succ_mul, ← pow_succ'] at h
  omega

theorem pv_low_lt {q a b c d : ℕ} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q) (hd : d < q) :
    c*q^4+d*q^3+c*q^2+b*q+a < q^5 := by
  have h0 : a < q^1 := by simpa using ha
  have h1 := digit_step hb h0
  have h2 := digit_step hc h1
  have h3 := digit_step hd h2
  have h4 := digit_step hc h3
  simp only [pow_one] at h1 h4
  have e : c*q^4+d*q^3+c*q^2+b*q+a = c*q^4+(d*q^3+(c*q^2+(b*q+a))) := by ring
  rw [e]; exact h4

theorem pv_top {q a b c d : ℕ} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q) (hd : d < q) :
    pv q a b c d / q^5 = q*a+b := by
  rw [pv_split, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (pv_low_lt hq ha hb hc hd), zero_add]

theorem pv_lead {q a b c d : ℕ} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q) (hd : d < q) :
    pv q a b c d / q^6 = a := by
  have h := pv_top hq ha hb hc hd
  rw [pow_succ, ← Nat.div_div_eq_div_mul, h, Nat.add_comm, Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt hb, zero_add]

theorem pv_mod {q a b c d : ℕ} (ha : a < q) : pv q a b c d % q = a := by
  have : pv q a b c d = a + q*(a*q^5+b*(q^4+1)+c*(q^3+q)+d*q^2) := by unfold pv; ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- The top two digits determine the outer digit pair. -/
theorem pv_digits_eq {q a b c d x y : ℕ} (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q)
    (hd : d < q) (hy : y < q) (h : pv q a b c d / q^5 = q*x+y) : a = x ∧ b = y := by
  rw [pv_top hq ha hb hc hd] at h
  have hm := congrArg (· % q) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hy] at hm
  subst hm
  exact ⟨Nat.eq_of_mul_eq_mul_left hq (by omega), rfl⟩

theorem lengthSeven {N b i : ℕ} (b2 : 2 ≤ b) (i4 : i < 4)
    (lo : (b+3)^6 ≤ N) (hi : N < b^7) : (Nat.digits (b+i) N).length = 7 := by
  have p : (b+i)^6 ≤ N := (Nat.pow_le_pow_left (by omega : b+i ≤ b+3) _).trans lo
  have q : N < (b+i)^7 := hi.trans_le (Nat.pow_le_pow_left (by omega : b ≤ b+i) _)
  have l := (Nat.lt_digits_length_iff (by omega : 1 < b+i) N).mpr p
  have u := (Nat.digits_length_le_iff (by omega : 1 < b+i) N).mpr q
  omega

end Pal7Sol
namespace Pal7Sol

/-- Integer version of the seven-digit palindrome value. -/
def pvZ (q a b c d : ℤ) : ℤ := a*(q^6+1)+b*(q^5+q)+c*(q^4+q^2)+d*q^3

theorem small_dvd_zero {B z : ℤ} (h : B ∣ z) (lo : -B < z) (hi : z < B) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨lo, hi⟩)

/-- The base-`B` middle pair: `w` is fixed by the outer digits and a small integer `v`. -/
theorem vRel {b x y m w X Y : ℤ} (hb : 5 ≤ b) (hx : 1 ≤ x) (xB : x ≤ b) (y0 : 0 ≤ y) (yB : y ≤ b)
    (m0 : 0 ≤ m) (mB : m ≤ b) (w0 : 0 ≤ w) (wB : w ≤ b) (X0 : 0 ≤ X) (XC : X ≤ b+1)
    (h : pvZ (b+1) x y m w = pvZ (b+2) X Y M W) :
    ∃ v : ℤ, -3 ≤ v ∧ v ≤ 3 ∧ w = 2*x-2*y+2*m-X-v*(b+2) ∧ (b+2) ∣ v-3*X-Y := by
  set C := b+2 with hC
  set A := 2*x-2*y+2*m-w with hA
  have e1 : pvZ (b+1) x y m w - A*(1-3*C) =
      C^2*(m*(b^2+3)+w*(b-1)+x*(b^4+2*b^3+3*b^2+3)+y*(b^3+b^2+2*b-2)) := by
    simp only [pvZ, hA, hC]; ring
  have e2 : pvZ C X Y M W - (X+Y*C) = C^2*(M+W*C+M*C^2+Y*C^3+X*C^4) := by
    simp only [pvZ]; ring
  have d2 : C^2 ∣ A*(1-3*C)-(X+Y*C) := by
    have : A*(1-3*C)-(X+Y*C) = C^2*(M+W*C+M*C^2+Y*C^3+X*C^4)
        - C^2*(m*(b^2+3)+w*(b-1)+x*(b^4+2*b^3+3*b^2+3)+y*(b^3+b^2+2*b-2)) := by
      rw [← e1, ← e2, h]; ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have d1 : C ∣ A - X := by
    have : A - X = (A*(1-3*C)-(X+Y*C)) + C*(3*A+Y) := by ring
    rw [this]
    exact dvd_add ((Dvd.intro_left _ (by ring : C*C = C^2)).trans d2 |>.trans (dvd_refl _))
      (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := d1
  have Cpos : 0 < C := by omega
  have klo : -3 ≤ k := by
    by_contra hcon
    have : C*k ≤ C*(-4) := by apply mul_le_mul_of_nonneg_left (by omega) Cpos.le
    nlinarith
  have khi : k ≤ 3 := by
    by_contra hcon
    have : C*4 ≤ C*k := by apply mul_le_mul_of_nonneg_left (by omega) Cpos.le
    nlinarith
  refine ⟨k, klo, khi, by linarith, ?_⟩
  have : A*(1-3*C)-(X+Y*C) = C*(k-3*X-Y) - C^2*(3*k) := by
    have hA' : A = X + C*k := by linarith
    rw [hA']; ring
  rw [this] at d2
  have d3 : C^2 ∣ C*(k-3*X-Y) := by
    have := dvd_add d2 (dvd_mul_right (C^2) (3*k))
    simpa using this
  rw [pow_two] at d3
  exact (mul_dvd_mul_iff_left Cpos.ne').mp d3

/-- The base-`C` middle pair is fixed exactly by the parameter `t`. -/
theorem WRel {b x y m w X Y M W t : ℤ} (hb : 7 ≤ b) (hx : 1 ≤ x) (xB : x ≤ b)
    (X0 : 0 ≤ X) (XC : X ≤ b+1) (Y0 : 0 ≤ Y) (YC : Y ≤ b+1) (M0 : 0 ≤ M) (MC : M ≤ b+1)
    (W0 : 0 ≤ W) (WC : W ≤ b+1) (t0 : 0 ≤ t) (t6 : t ≤ 6) (hy : (b+1) ∣ 3*x+t-y)
    (h : pvZ (b+1) x y m w = pvZ (b+2) X Y M W) :
    W = x+t*(b+1)-2*X-2*Y-2*M := by
  set B := b+1 with hB
  set S := 2*X+2*Y+2*M+W with hS
  have e1 : pvZ (B+1) X Y M W - S*(1+3*B) =
      B^2*(M*(b^2+6*b+12)+W*(b+4)+X*(b^4+10*b^3+39*b^2+72*b+57)+Y*(b^3+8*b^2+23*b+26)) := by
    simp only [pvZ, hS, hB]; ring
  have e2 : pvZ B x y m w - (x+y*B) = B^2*(m+w*B+m*B^2+y*B^3+x*B^4) := by
    simp only [pvZ]; ring
  have hC : b+2 = B+1 := by rw [hB]; ring
  rw [hC] at h
  have d2 : B^2 ∣ S*(1+3*B)-(x+y*B) := by
    have : S*(1+3*B)-(x+y*B) = B^2*(m+w*B+m*B^2+y*B^3+x*B^4)
        - B^2*(M*(b^2+6*b+12)+W*(b+4)+X*(b^4+10*b^3+39*b^2+72*b+57)+Y*(b^3+8*b^2+23*b+26)) := by
      rw [← e1, ← e2, h]; ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have d1 : B ∣ S - x := by
    have : S - x = (S*(1+3*B)-(x+y*B)) - B*(3*S-y) := by ring
    rw [this]
    exact dvd_sub ((Dvd.intro_left _ (by ring : B*B = B^2)).trans d2) (dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := d1
  have Bpos : 0 < B := by omega
  have ulo : 0 ≤ u := by
    by_contra hcon
    have : B*u ≤ B*(-1) := by apply mul_le_mul_of_nonneg_left (by omega) Bpos.le
    nlinarith
  have uhi : u ≤ 6 := by
    by_contra hcon
    have : B*7 ≤ B*u := by apply mul_le_mul_of_nonneg_left (by omega) Bpos.le
    nlinarith
  have : S*(1+3*B)-(x+y*B) = B*(u+3*x-y) + B^2*(3*u) := by
    have hS' : S = x + B*u := by linarith
    rw [hS']; ring
  rw [this] at d2
  have d3 : B^2 ∣ B*(u+3*x-y) := by
    have := dvd_sub d2 (dvd_mul_right (B^2) (3*u))
    simpa using this
  rw [pow_two] at d3
  have d4 : B ∣ u+3*x-y := (mul_dvd_mul_iff_left Bpos.ne').mp d3
  have d5 : B ∣ u - t := by
    have : u - t = (u+3*x-y) - (3*x+t-y) := by ring
    rw [this]; exact dvd_sub d4 hy
  have ut := small_dvd_zero d5 (by omega) (by omega)
  have : u = t := by linarith
  subst this
  linarith


end Pal7Sol

namespace Pal7Sol

/-! ## Affine functions of `r` and polynomials in `r - R0`.

`ex = false`: the checks certify a claim for every integer `r ≥ R0`.
`ex = true`: the checks certify a claim at the single point `r = R0`. -/

structure Aff where
  sl : ℤ
  of : ℤ
deriving DecidableEq

def Aff.ev (a : Aff) (r : ℤ) : ℤ := a.sl*r+a.of
def aadd (a b : Aff) : Aff := ⟨a.sl+b.sl, a.of+b.of⟩
def asc (c : ℤ) (a : Aff) : Aff := ⟨c*a.sl, c*a.of⟩
def acon (c : ℤ) : Aff := ⟨0, c⟩

@[simp] theorem ev_add (a b : Aff) (r : ℤ) : (aadd a b).ev r = a.ev r + b.ev r := by
  simp only [aadd, Aff.ev]; ring
@[simp] theorem ev_sc (c : ℤ) (a : Aff) (r : ℤ) : (asc c a).ev r = c * a.ev r := by
  simp only [asc, Aff.ev]; ring
@[simp] theorem ev_con (c r : ℤ) : (acon c).ev r = c := by simp [acon, Aff.ev]

def nnT (R0 : ℤ) (ex : Bool) (a : Aff) : Bool := (ex || decide (0 ≤ a.sl)) && decide (0 ≤ a.ev R0)

theorem nnT_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0) {a : Aff}
    (h : nnT R0 ex a = true) : 0 ≤ a.ev r := by
  simp only [nnT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rcases h1 with h1 | h1
  · rw [hex h1]; exact h2
  · simp only [Aff.ev] at h2 ⊢
    nlinarith

/-- Quotient guess for `a / q` (with `q.sl = 12` in ray mode). -/
def gq (R0 : ℤ) (ex : Bool) (a q : Aff) : ℤ :=
  if ex then a.ev R0 / q.ev R0 else
    let d := a.sl / q.sl
    if a.sl % q.sl = 0 ∧ a.of < d*q.of then d-1 else d

def remA (R0 : ℤ) (ex : Bool) (a q : Aff) : Aff := aadd a (asc (-(gq R0 ex a q)) q)

def validA (R0 : ℤ) (ex : Bool) (a q : Aff) : Bool :=
  nnT R0 ex (remA R0 ex a q) && nnT R0 ex (aadd (aadd q (asc (-1) (remA R0 ex a q))) (acon (-1)))

theorem rem_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0) {a q : Aff}
    (h : validA R0 ex a q = true) : (remA R0 ex a q).ev r = a.ev r % q.ev r := by
  simp only [validA, Bool.and_eq_true] at h
  have lo := nnT_sound hr hex h.1
  have hi := nnT_sound hr hex h.2
  simp only [ev_add, ev_sc, ev_con] at hi
  have eq : (remA R0 ex a q).ev r = a.ev r - q.ev r * gq R0 ex a q := by
    simp only [remA, ev_add, ev_sc]; ring
  have ha : a.ev r = (remA R0 ex a q).ev r + q.ev r * gq R0 ex a q := by rw [eq]; ring
  rw [ha, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo (by linarith)]

/-! Polynomials as coefficient lists in `w = r - R0`. -/

def evP (w : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c + w * evP w cs

def padd : List ℤ → List ℤ → List ℤ
  | [], cs => cs
  | cs, [] => cs
  | a::as, b::bs => (a+b) :: padd as bs

theorem evP_add (w : ℤ) (as bs : List ℤ) : evP w (padd as bs) = evP w as + evP w bs := by
  induction as generalizing bs with
  | nil => simp [padd, evP]
  | cons a as ih =>
    cases bs with
    | nil => simp [padd, evP]
    | cons b bs => simp only [padd, evP, ih]; ring

def psc (c : ℤ) (cs : List ℤ) : List ℤ := cs.map (c * ·)

theorem evP_sc (w c : ℤ) (cs : List ℤ) : evP w (psc c cs) = c * evP w cs := by
  induction cs with
  | nil => simp [psc, evP]
  | cons a cs ih =>
    simp only [psc, List.map_cons, evP] at ih ⊢
    rw [ih]; ring

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, bs => padd (psc a bs) (0 :: pmul as bs)

theorem evP_mul (w : ℤ) (as bs : List ℤ) : evP w (pmul as bs) = evP w as * evP w bs := by
  induction as with
  | nil => simp [pmul, evP]
  | cons a as ih => simp only [pmul, evP_add, evP_sc, evP, ih]; ring

def psub (as bs : List ℤ) : List ℤ := padd as (psc (-1) bs)

theorem evP_sub (w : ℤ) (as bs : List ℤ) : evP w (psub as bs) = evP w as - evP w bs := by
  simp only [psub, evP_add, evP_sc]; ring

def lift (R0 : ℤ) (ex : Bool) (a : Aff) : List ℤ := if ex then [a.ev R0] else [a.ev R0, a.sl]

theorem evP_lift {R0 r : ℤ} {ex : Bool} (hex : ex = true → r = R0) (a : Aff) :
    evP (r-R0) (lift R0 ex a) = a.ev r := by
  cases ex
  · simp only [lift, Bool.false_eq_true, ↓reduceIte, evP, Aff.ev]; ring
  · have := hex rfl; subst this; simp [lift, evP]

def pnn (ex : Bool) (p : List ℤ) : Bool :=
  if ex then decide (0 ≤ p.headD 0) else p.all (fun c => decide (0 ≤ c))

theorem evP_nonneg {w : ℤ} (hw : 0 ≤ w) {p : List ℤ} (h : ∀ c ∈ p, 0 ≤ c) : 0 ≤ evP w p := by
  induction p with
  | nil => simp [evP]
  | cons c cs ih =>
    simp only [evP]
    have := h c (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    positivity

theorem evP_zero (p : List ℤ) : evP 0 p = p.headD 0 := by
  cases p <;> simp [evP]

theorem pnn_sound {w : ℤ} {ex : Bool} (hw : 0 ≤ w) (hex : ex = true → w = 0) {p : List ℤ}
    (h : pnn ex p = true) : 0 ≤ evP w p := by
  cases ex
  · simp only [pnn, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at h
    exact evP_nonneg hw h
  · rw [hex rfl, evP_zero]
    simpa [pnn] using h

def ppos (ex : Bool) (p : List ℤ) : Bool := decide (0 < p.headD 0) && pnn ex p

theorem ppos_sound {w : ℤ} {ex : Bool} (hw : 0 ≤ w) (hex : ex = true → w = 0) {p : List ℤ}
    (h : ppos ex p = true) : 0 < evP w p := by
  simp only [ppos, Bool.and_eq_true, decide_eq_true_eq] at h
  cases p with
  | nil => simp at h
  | cons c cs =>
    have hn := pnn_sound hw hex h.2
    cases ex
    · simp only [pnn, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at h
      have : 0 ≤ evP w cs := evP_nonneg hw (fun x hx => h.2 x (by simp [hx]))
      simp only [evP, List.headD_cons] at h ⊢
      have := mul_nonneg hw this
      linarith [h.1]
    · rw [hex rfl, evP_zero]; simpa using h.1

def pzero (ex : Bool) (p : List ℤ) : Bool :=
  if ex then decide (p.headD 0 = 0) else p.all (fun c => decide (c = 0))

theorem pzero_sound {w : ℤ} {ex : Bool} (hex : ex = true → w = 0) {p : List ℤ}
    (h : pzero ex p = true) : evP w p = 0 := by
  cases ex
  · simp only [pzero, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at h
    induction p with
    | nil => simp [evP]
    | cons c cs ih =>
      simp only [evP]
      rw [h c (by simp), ih (fun x hx => h x (by simp [hx]))]; ring
  · rw [hex rfl, evP_zero]; simpa [pzero] using h

end Pal7Sol

namespace Pal7Sol

/-! ## The per-case certificate -/

def bA (s : ℕ) : Aff := ⟨12, s⟩
def BA (s : ℕ) : Aff := ⟨12, s+1⟩
def CA (s : ℕ) : Aff := ⟨12, s+2⟩
def DA (s : ℕ) : Aff := ⟨12, s+3⟩
def xA (s j e : ℕ) : Aff := ⟨2*j, ((((s+1)*j+3)/6 : ℕ) : ℤ) - e⟩
def XA (s j E : ℕ) : Aff := ⟨2*j, ((((s+2)*j+3)/6 : ℕ) : ℤ) - E⟩

def pN (q x y c : List ℤ) : List ℤ :=
  let q2 := pmul q q
  let q3 := pmul q q2
  padd (pmul x (padd (pmul q3 q3) [1])) (padd (pmul y (padd (pmul q2 q3) q)) (pmul c q3))

theorem evP_pN (w : ℤ) (q x y c : List ℤ) : evP w (pN q x y c) =
    evP w x * ((evP w q)^6+1) + evP w y * ((evP w q)^5 + evP w q) + evP w c * (evP w q)^3 := by
  simp only [pN, evP_add, evP_mul, evP]; ring

def pow6 (q : List ℤ) : List ℤ := let q3 := pmul q (pmul q q); pmul q3 q3

theorem evP_pow6 (w : ℤ) (q : List ℤ) : evP w (pow6 q) = (evP w q)^6 := by
  simp only [pow6, evP_mul]; ring

def bracketOK (R0 : ℤ) (ex : Bool) (N0B den BQ : List ℤ) (l : Aff) : Bool :=
  pnn ex (psub N0B (pmul (lift R0 ex l) den)) &&
    ppos ex (psub (psub (pmul (padd (lift R0 ex l) [2]) den) N0B) BQ)

def lguess (R0 : ℤ) (ex : Bool) (N0B den : List ℤ) : List Aff :=
  if ex then [⟨0, N0B.headD 0 / den.headD 0⟩] else
    let a1 := N0B.getD 7 0 / den.getD 6 0
    let a0 := (N0B.getD 6 0 - a1 * den.getD 5 0) / den.getD 6 0
    (List.range 9).map fun i => ⟨a1, a0 + (i:ℤ) - 4 - a1*R0⟩

def findL (R0 : ℤ) (ex : Bool) (N0B den BQ : List ℤ) : Option Aff :=
  (lguess R0 ex N0B den).find? (bracketOK R0 ex N0B den BQ)

theorem findL_ok {R0 : ℤ} {ex : Bool} {N0B den BQ : List ℤ} {l : Aff}
    (h : findL R0 ex N0B den BQ = some l) : bracketOK R0 ex N0B den BQ l = true :=
  List.find?_some h

def dguess (R0 : ℤ) (ex : Bool) (num Q : List ℤ) : Aff :=
  if ex then ⟨0, num.headD 0 / Q.headD 0⟩ else
    let d1 := num.getD 5 0 / Q.getD 4 0
    let d0 := (num.getD 4 0 - d1 * Q.getD 3 0) / Q.getD 4 0
    ⟨d1, d0 - d1*R0⟩

/-- One choice of the two top digits `l+dl`, `l2+dl2` and of the quotient `q`. -/
def oneOK (R0 : ℤ) (ex : Bool) (b B C D l l2 alpha beta wc Wc delta : Aff) (dl dl2 : ℕ) (q : ℤ) :
    Bool :=
  let u := aadd (aadd (aadd l (acon dl)) (asc (-1) alpha)) (asc q b)
  let w2 := aadd (asc 2 wc) u
  let M4 := aadd u (asc (-4) delta)
  let W2 := aadd (aadd (asc 2 Wc) (asc (-1) u)) (asc 4 delta)
  let F := aadd (aadd u beta) (asc (-1) (aadd l2 (acon dl2)))
  nnT R0 ex (aadd (asc (-1) u) (acon (-1))) ||
  nnT R0 ex (aadd u (asc (-4) B)) ||
  nnT R0 ex (aadd w2 (asc (-2) B)) ||
  nnT R0 ex (aadd (asc (-1) w2) (acon (-1))) ||
  nnT R0 ex (aadd (asc (-1) M4) (acon (-1))) ||
  nnT R0 ex (aadd M4 (asc (-4) C)) ||
  nnT R0 ex (aadd (asc (-1) W2) (acon (-1))) ||
  nnT R0 ex (aadd W2 (asc (-2) C)) ||
  (validA R0 ex F D && nnT R0 ex (aadd (remA R0 ex F D) (acon (-1))))

def tailOK (R0 : ℤ) (ex : Bool) (b B C D l l2 alpha beta wc Wc delta : Aff) : Bool :=
  nnT R0 ex (aadd (aadd alpha (asc (-1) (aadd l (acon 1)))) (asc 16 b)) &&
  nnT R0 ex (aadd (aadd (asc 17 b) (acon (-1)))
    (asc (-1) (aadd (aadd alpha (asc 4 B)) (asc (-1) l)))) &&
  (List.range 2).all fun dl => (List.range 2).all fun dl2 => (List.range 33).all fun qi =>
    oneOK R0 ex b B C D l l2 alpha beta wc Wc delta dl dl2 ((qi:ℤ) - 16)

def withL (o1 o2 : Option Aff) (k : Aff → Aff → Bool) : Bool :=
  match o1, o2 with
  | some l, some l2 => k l l2
  | _, _ => false

theorem withL_ok {o1 o2 : Option Aff} {k : Aff → Aff → Bool} (h : withL o1 o2 k = true) :
    ∃ l l2, o1 = some l ∧ o2 = some l2 ∧ k l l2 = true := by
  match o1, o2, h with
  | some l, some l2, h => exact ⟨l, l2, rfl, rfl, h⟩

/-- Everything after `v` is known. -/
def deepOK (R0 : ℤ) (ex : Bool) (s t : ℕ) (x X y Y : Aff) (v : ℤ) : Bool :=
  let b := bA s
  let B := BA s
  let C := CA s
  let D := DA s
  let wc := aadd (aadd (aadd (asc 2 x) (asc (-2) y)) (asc (-1) X)) (asc (-v) C)
  let Wc := aadd (aadd (aadd x (asc t B)) (asc (-2) X)) (asc (-2) Y)
  let Bp := lift R0 ex B
  let Cp := lift R0 ex C
  let Q := pmul (pmul Bp Bp) (pmul Cp Cp)
  let N0B := pN Bp (lift R0 ex x) (lift R0 ex y) (lift R0 ex wc)
  let N0C := pN Cp (lift R0 ex X) (lift R0 ex Y) (lift R0 ex Wc)
  let num := psub N0C N0B
  let BQ := pmul Bp Q
  pnn ex (psub num BQ) || pnn ex (psub (psc (-1) num) (pmul Cp Q)) ||
  (let δ := dguess R0 ex num Q
   pzero ex (psub num (pmul (lift R0 ex δ) Q)) &&
   withL (findL R0 ex N0B (pow6 (lift R0 ex b)) BQ) (findL R0 ex N0B (pow6 (lift R0 ex D)) BQ)
     (fun l l2 => tailOK R0 ex b B C D l l2 (aadd (aadd (asc 4 x) (asc (-1) X)) (acon (-2*v)))
        (aadd (aadd (aadd (asc 4 X) (asc (-4) δ)) (asc (-1) x)) (acon (2*t))) wc Wc δ))

def caseOK (R0 : ℤ) (ex : Bool) (s j e E t T : ℕ) : Bool :=
  let B := BA s
  let C := CA s
  let x := xA s j e
  let X := XA s j E
  let iy := aadd (asc 3 x) (acon t)
  let iY := aadd (asc 3 X) (acon T)
  let y := remA R0 ex iy B
  let Y := remA R0 ex iY C
  let iv := aadd (aadd Y (asc 3 X)) (acon 3)
  let vr := remA R0 ex iv C
  validA R0 ex iy B && validA R0 ex iY C && validA R0 ex iv C &&
  (nnT R0 ex (aadd vr (acon (-7))) ||
   ((ex || decide (vr.sl = 0)) && deepOK R0 ex s t x X y Y (vr.ev R0 - 3)))

def gridOK (R0 : ℤ) (ex : Bool) (s : ℕ) : Bool :=
  (List.range 6).all fun j => (List.range 3).all fun e => (List.range 3).all fun E =>
    (List.range 7).all fun t => (List.range 7).all fun T => caseOK R0 ex s (j+1) e E t T

end Pal7Sol

namespace Pal7Sol

/-! ## Soundness of the tail checks -/

theorem oneOK_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0)
    {b B C D l l2 alpha beta wc Wc delta : Aff} {dl dl2 : ℕ} {q : ℤ}
    (h : oneOK R0 ex b B C D l l2 alpha beta wc Wc delta dl dl2 q = true)
    {m M w W : ℤ}
    (hu : l.ev r + dl - alpha.ev r + q * b.ev r = 4*m)
    (hw : wc.ev r + 2*m = w) (hM : m - delta.ev r = M) (hW : Wc.ev r - 2*M = W)
    (m0 : 0 ≤ m) (mB : m < B.ev r) (w0 : 0 ≤ w) (wB : w < B.ev r) (M0 : 0 ≤ M) (MC : M < C.ev r)
    (W0 : 0 ≤ W) (WC : W < C.ev r)
    (hF : D.ev r ∣ 4*m + beta.ev r - (l2.ev r + dl2)) : False := by
  simp only [oneOK, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | ⟨hv, h⟩
  all_goals try (have := nnT_sound hr hex h; simp only [ev_add, ev_sc, ev_con] at this; push_cast at this; linarith)
  have hrem := rem_sound hr hex hv
  have := nnT_sound hr hex h
  simp only [ev_add, ev_sc, ev_con] at this hrem
  push_cast at this hrem
  have e : 4 * m + beta.ev r - (l2.ev r + dl2) =
      l.ev r + dl + -1 * alpha.ev r + q * b.ev r + beta.ev r + -1 * (l2.ev r + dl2) := by linarith
  rw [e] at hF
  rw [Int.emod_eq_zero_of_dvd hF] at hrem
  linarith

theorem tailOK_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0)
    {b B C D l l2 alpha beta wc Wc delta : Aff}
    (h : tailOK R0 ex b B C D l l2 alpha beta wc Wc delta = true)
    {m M w W L L2 : ℤ}
    (bpos : 0 < b.ev r) (hBb : B.ev r = b.ev r + 1)
    (hL : l.ev r ≤ L ∧ L ≤ l.ev r + 1) (hL2 : l2.ev r ≤ L2 ∧ L2 ≤ l2.ev r + 1)
    (hb : b.ev r ∣ alpha.ev r + 4*m - L)
    (hw : wc.ev r + 2*m = w) (hM : m - delta.ev r = M) (hW : Wc.ev r - 2*M = W)
    (m0 : 0 ≤ m) (mB : m < B.ev r) (w0 : 0 ≤ w) (wB : w < B.ev r) (M0 : 0 ≤ M) (MC : M < C.ev r)
    (W0 : 0 ≤ W) (WC : W < C.ev r)
    (hF : D.ev r ∣ 4*m + beta.ev r - L2) : False := by
  simp only [tailOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨qlo, qhi⟩, h⟩ := h
  have qlo' := nnT_sound hr hex qlo
  have qhi' := nnT_sound hr hex qhi
  simp only [ev_add, ev_sc, ev_con] at qlo' qhi'
  obtain ⟨q, hq⟩ := hb
  have q1 : -16 ≤ q := by
    by_contra hc
    have : b.ev r * q ≤ b.ev r * (-17) := mul_le_mul_of_nonneg_left (by omega) bpos.le
    nlinarith
  have q2 : q ≤ 16 := by
    by_contra hc
    have : b.ev r * 17 ≤ b.ev r * q := mul_le_mul_of_nonneg_left (by omega) bpos.le
    nlinarith
  have hdl : (L - l.ev r).toNat < 2 := by omega
  have hdl2 : (L2 - l2.ev r).toNat < 2 := by omega
  have hqi : (q+16).toNat < 33 := by omega
  have one := h _ hdl _ hdl2 _ hqi
  have c1 : (((L - l.ev r).toNat : ℕ) : ℤ) = L - l.ev r := Int.toNat_of_nonneg (by omega)
  have c2 : (((L2 - l2.ev r).toNat : ℕ) : ℤ) = L2 - l2.ev r := Int.toNat_of_nonneg (by omega)
  have c3 : (((q+16).toNat : ℕ) : ℤ) - 16 = q := by rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [c3] at one
  refine oneOK_sound hr hex one (m := m) (M := M) (w := w) (W := W) ?_ hw hM hW m0 mB w0 wB M0 MC
    W0 WC ?_
  · rw [c1]; linarith
  · rw [c2]; simpa using hF

end Pal7Sol

namespace Pal7Sol

theorem bracket_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0)
    {N0B den BQ : List ℤ} {l : Aff} (h : bracketOK R0 ex N0B den BQ l = true) :
    l.ev r * evP (r-R0) den ≤ evP (r-R0) N0B ∧
      evP (r-R0) N0B + evP (r-R0) BQ < (l.ev r + 2) * evP (r-R0) den := by
  have hw : 0 ≤ r - R0 := by linarith
  have hexw : ex = true → r - R0 = 0 := fun e => by rw [hex e]; ring
  simp only [bracketOK, Bool.and_eq_true] at h
  have h1 := pnn_sound hw hexw h.1
  have h2 := ppos_sound hw hexw h.2
  simp only [evP_sub, evP_mul, evP_add, evP_lift hex, evP] at h1 h2
  constructor <;> nlinarith

theorem deepOK_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0) (r1 : 1 ≤ r)
    {s t : ℕ} {x X y Y : Aff} {v : ℤ}
    (h : deepOK R0 ex s t x X y Y v = true)
    {m M w W L L2 : ℤ}
    (hw : w = 2*(x.ev r) - 2*(y.ev r) + 2*m - (X.ev r) - v*(CA s).ev r)
    (hW : W = (x.ev r) + t*(BA s).ev r - 2*(X.ev r) - 2*(Y.ev r) - 2*M)
    (heq : pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w = pvZ ((CA s).ev r) (X.ev r) (Y.ev r) M W)
    (m0 : 0 ≤ m) (mB : m < (BA s).ev r) (w0 : 0 ≤ w) (wB : w < (BA s).ev r)
    (M0 : 0 ≤ M) (MC : M < (CA s).ev r) (W0 : 0 ≤ W) (WC : W < (CA s).ev r)
    (hL : L*((bA s).ev r)^6 ≤ pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w ∧
      pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w < (L+1)*((bA s).ev r)^6)
    (hLd : (bA s).ev r ∣ pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w - L)
    (hL2 : L2*((DA s).ev r)^6 ≤ pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w ∧
      pvZ ((BA s).ev r) (x.ev r) (y.ev r) m w < (L2+1)*((DA s).ev r)^6)
    (hL2d : (DA s).ev r ∣ pvZ ((CA s).ev r) (X.ev r) (Y.ev r) M W - L2) : False := by
  have hw0 : 0 ≤ r - R0 := by linarith
  have hexw : ex = true → r - R0 = 0 := fun e => by rw [hex e]; ring
  set bv := (bA s).ev r with hbv
  have bpos : 0 < bv := by simp only [hbv, bA, Aff.ev]; positivity
  have hB : (BA s).ev r = bv + 1 := by simp only [hbv, bA, BA, Aff.ev]; push_cast; ring
  have hC : (CA s).ev r = bv + 2 := by simp only [hbv, bA, CA, Aff.ev]; push_cast; ring
  have hD : (DA s).ev r = bv + 3 := by simp only [hbv, bA, DA, Aff.ev]; push_cast; ring
  simp only [hB, hC, hD] at heq hL hL2 hLd hL2d mB wB MC WC hw hW
  have Qpos : 0 < (bv+1)^2*(bv+2)^2 := by positivity
  -- the value of `N` along the family
  have hN : pvZ (bv+1) (x.ev r) (y.ev r) m w =
      (x.ev r*((bv+1)^6+1) + (y.ev r)*((bv+1)^5+(bv+1)) + (2*(x.ev r)-2*(y.ev r)-(X.ev r)-v*(bv+2))*(bv+1)^3)
        + m*((bv+1)^2*(bv+2)^2) := by
    rw [hw]; simp only [pvZ]; ring
  have hnum : (X.ev r*((bv+2)^6+1) + (Y.ev r)*((bv+2)^5+(bv+2)) + (x.ev r+t*(bv+1)-2*(X.ev r)-2*(Y.ev r))*(bv+2)^3)
      - (x.ev r*((bv+1)^6+1) + (y.ev r)*((bv+1)^5+(bv+1)) + (2*(x.ev r)-2*(y.ev r)-(X.ev r)-v*(bv+2))*(bv+1)^3)
      = (m - M)*((bv+1)^2*(bv+2)^2) := by
    have h2 : pvZ (bv+2) (X.ev r) (Y.ev r) M W = (X.ev r*((bv+2)^6+1) + (Y.ev r)*((bv+2)^5+(bv+2))
        + (x.ev r+t*(bv+1)-2*(X.ev r)-2*(Y.ev r))*(bv+2)^3) + M*((bv+1)^2*(bv+2)^2) := by
      rw [hW]; simp only [pvZ]; ring
    rw [heq] at hN
    linarith
  simp only [deepOK, Bool.or_eq_true, Bool.and_eq_true] at h
  have eB : evP (r-R0) (lift R0 ex (BA s)) = bv+1 := by rw [evP_lift hex, hB]
  have eC : evP (r-R0) (lift R0 ex (CA s)) = bv+2 := by rw [evP_lift hex, hC]
  have eb : evP (r-R0) (lift R0 ex (bA s)) = bv := by rw [evP_lift hex]
  have eD : evP (r-R0) (lift R0 ex (DA s)) = bv+3 := by rw [evP_lift hex, hD]
  have ewc : (aadd (aadd (aadd (asc 2 x) (asc (-2) y)) (asc (-1) X)) (asc (-v) (CA s))).ev r =
      2*(x.ev r)-2*(y.ev r)-(X.ev r)-v*(bv+2) := by simp only [ev_add, ev_sc, hC]; ring
  have eWc : (aadd (aadd (aadd x (asc (t:ℤ) (BA s))) (asc (-2) X)) (asc (-2) Y)).ev r =
      (x.ev r)+t*(bv+1)-2*(X.ev r)-2*(Y.ev r) := by simp only [ev_add, ev_sc, hB]; ring
  rcases h with (h | h) | ⟨hz, hk⟩
  · have := pnn_sound hw0 hexw h
    simp only [evP_sub, evP_mul, evP_pN, evP_lift hex, hB, hC, ewc, eWc] at this
    have key : 0 ≤ (m - M - (bv+1)) * ((bv+1)^2*(bv+2)^2) := by
      ring_nf at this hnum ⊢; linarith
    have := (mul_nonneg_iff_of_pos_right Qpos).mp key
    linarith
  · have := pnn_sound hw0 hexw h
    simp only [evP_sub, evP_mul, evP_sc, evP_pN, evP_lift hex, hB, hC, ewc, eWc] at this
    have key : 0 ≤ (M - m - (bv+2)) * ((bv+1)^2*(bv+2)^2) := by
      ring_nf at this hnum ⊢; linarith
    have := (mul_nonneg_iff_of_pos_right Qpos).mp key
    linarith
  · have hz' := pzero_sound hexw hz
    simp only [evP_sub, evP_mul, evP_pN, evP_lift hex, hB, hC, ewc, eWc] at hz'
    obtain ⟨l, l2, hl, hl2, ht⟩ := withL_ok hk
    have bl := bracket_sound hr hex (findL_ok hl)
    have bl2 := bracket_sound hr hex (findL_ok hl2)
    simp only [evP_sub, evP_mul, evP_pN, evP_pow6, evP_lift hex, hB, hC, hD, ewc, eWc] at bl bl2
    set δ := dguess R0 ex _ _ with hδ
    have hmM : m - M = δ.ev r := by
      have : (m - M - δ.ev r)*((bv+1)^2*(bv+2)^2) = 0 := by ring_nf at hz' hnum ⊢; linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    rw [hN] at hL hL2 hLd
    have b6 : 0 < bv^6 := by positivity
    have d6 : 0 < (bv+3)^6 := by positivity
    have mQ : 0 ≤ m*((bv+1)^2*(bv+2)^2) := mul_nonneg m0 Qpos.le
    have mQ' : m*((bv+1)^2*(bv+2)^2) ≤ (bv+1)*((bv+1)^2*(bv+2)^2) :=
      mul_le_mul_of_nonneg_right (by omega) Qpos.le
    obtain ⟨bm1, bm2⟩ := bl2
    obtain ⟨bk1, bk2⟩ := bl
    have Lrange : l.ev r ≤ L ∧ L ≤ l.ev r + 1 := by
      constructor
      · by_contra hc
        have : (L+1)*bv^6 ≤ l.ev r * bv^6 := mul_le_mul_of_nonneg_right (by omega) b6.le
        have := hL.2
        ring_nf at *; linarith
      · by_contra hc
        have : (l.ev r + 2)*bv^6 ≤ L * bv^6 := mul_le_mul_of_nonneg_right (by omega) b6.le
        have := hL.1
        ring_nf at *; linarith
    have L2range : l2.ev r ≤ L2 ∧ L2 ≤ l2.ev r + 1 := by
      constructor
      · by_contra hc
        have : (L2+1)*(bv+3)^6 ≤ l2.ev r * (bv+3)^6 := mul_le_mul_of_nonneg_right (by omega) d6.le
        have := hL2.2
        ring_nf at *; linarith
      · by_contra hc
        have : (l2.ev r + 2)*(bv+3)^6 ≤ L2 * (bv+3)^6 := mul_le_mul_of_nonneg_right (by omega) d6.le
        have := hL2.1
        ring_nf at *; linarith
    refine tailOK_sound hr hex ht (m := m) (M := M) (w := w) (W := W) (L := L) (L2 := L2)
      bpos (by rw [hB]) Lrange L2range ?_ ?_ ?_ ?_ m0 (by rw [hB]; exact mB) w0 (by rw [hB]; exact wB)
      M0 (by rw [hC]; exact MC) W0 (by rw [hC]; exact WC) ?_
    · -- base b congruence
      have e : (x.ev r*((bv+1)^6+1) + (y.ev r)*((bv+1)^5+(bv+1)) + (2*(x.ev r)-2*(y.ev r)-(X.ev r)-v*(bv+2))*(bv+1)^3
          + m*((bv+1)^2*(bv+2)^2)) - L
          = ((aadd (aadd (asc 4 x) (asc (-1) X)) (acon (-2*v))).ev r + 4*m - L)
            + bv*(m*(bv^3+4*bv^2+7*bv+6) + (2*(x.ev r)-2*(y.ev r)+2*m-(X.ev r)-v*(bv+2))*(bv^2+3*bv+3)
              + (x.ev r)*(bv^5+6*bv^4+15*bv^3+20*bv^2+15*bv+6) + (y.ev r)*(bv^4+5*bv^3+10*bv^2+10*bv+6) - v) := by
        simp only [ev_add, ev_sc, ev_con]; ring
      rw [e] at hLd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hLd
    · rw [ewc]; rw [hw]; ring
    · rw [← hmM]; ring
    · rw [eWc, hW]
    · -- base D congruence
      have e : pvZ (bv+2) (X.ev r) (Y.ev r) M W - L2
          = (4*m + (aadd (aadd (aadd (asc 4 X) (asc (-4) δ)) (asc (-1) x)) (acon (2*(t:ℤ)))).ev r - L2)
            + (bv+3)*(M*(bv^3+5*bv^2+10*bv+6) + W*(bv^2+3*bv+3)
              + (X.ev r)*(bv^5+9*bv^4+33*bv^3+61*bv^2+57*bv+21) + (Y.ev r)*(bv^4+7*bv^3+19*bv^2+23*bv+12) - t) := by
        simp only [ev_add, ev_sc, ev_con]
        rw [← hmM, hW]; simp only [pvZ]; ring
      rw [e] at hL2d
      rw [hD]
      exact (dvd_add_left (dvd_mul_right _ _)).mp hL2d

end Pal7Sol

namespace Pal7Sol

theorem caseOK_sound {R0 r : ℤ} {ex : Bool} (hr : R0 ≤ r) (hex : ex = true → r = R0) (r1 : 1 ≤ r)
    {s j e E t T : ℕ} (h : caseOK R0 ex s j e E t T = true)
    {x X y Y m M w W L L2 : ℤ}
    (hx : x = (xA s j e).ev r) (hX : X = (XA s j E).ev r)
    (hy : y = (3*x + t) % (12*r+s+1)) (hY : Y = (3*X + T) % (12*r+s+2))
    (hv6 : (Y + 3*X + 3) % (12*r+s+2) ≤ 6)
    (hw : w = 2*x - 2*y + 2*m - X - ((Y + 3*X + 3) % (12*r+s+2) - 3)*(12*r+s+2))
    (hW : W = x + t*(12*r+s+1) - 2*X - 2*Y - 2*M)
    (heq : pvZ (12*r+s+1) x y m w = pvZ (12*r+s+2) X Y M W)
    (m0 : 0 ≤ m) (mB : m < 12*r+s+1) (w0 : 0 ≤ w) (wB : w < 12*r+s+1)
    (M0 : 0 ≤ M) (MC : M < 12*r+s+2) (W0 : 0 ≤ W) (WC : W < 12*r+s+2)
    (hL : L*(12*r+s)^6 ≤ pvZ (12*r+s+1) x y m w ∧ pvZ (12*r+s+1) x y m w < (L+1)*(12*r+s)^6)
    (hLd : (12*r+s) ∣ pvZ (12*r+s+1) x y m w - L)
    (hL2 : L2*(12*r+s+3)^6 ≤ pvZ (12*r+s+1) x y m w ∧
      pvZ (12*r+s+1) x y m w < (L2+1)*(12*r+s+3)^6)
    (hL2d : (12*r+s+3) ∣ pvZ (12*r+s+2) X Y M W - L2) : False := by
  have eB : (BA s).ev r = 12*r+s+1 := by simp only [BA, Aff.ev]; push_cast; ring
  have eC : (CA s).ev r = 12*r+s+2 := by simp only [CA, Aff.ev]; push_cast; ring
  have eb : (bA s).ev r = 12*r+s := by simp only [bA, Aff.ev]
  have eD : (DA s).ev r = 12*r+s+3 := by simp only [DA, Aff.ev]; push_cast; ring
  simp only [caseOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨vy, vY⟩, vv⟩, h⟩ := h
  have yE := rem_sound hr hex vy
  have YE := rem_sound hr hex vY
  simp only [ev_add, ev_sc, ev_con, eB, eC] at yE YE
  rw [← hx, ← hy] at yE
  rw [← hX, ← hY] at YE
  have vE := rem_sound hr hex vv
  simp only [ev_add, ev_sc, ev_con, eC, YE] at vE
  rw [← hX] at vE
  have vE' : (remA R0 ex (aadd (aadd (remA R0 ex (aadd (asc 3 (XA s j E)) (acon ↑T)) (CA s))
      (asc 3 (XA s j E))) (acon 3)) (CA s)).ev r = (Y + 3*X + 3) % (12*r+s+2) := by
    rw [vE]
  rcases h with h | ⟨hsl, h⟩
  · have := nnT_sound hr hex h
    simp only [ev_add, ev_con, vE'] at this
    linarith
  · set vr := remA R0 ex (aadd (aadd (remA R0 ex (aadd (asc 3 (XA s j E)) (acon ↑T)) (CA s))
      (asc 3 (XA s j E))) (acon 3)) (CA s) with hvr
    have vconst : vr.ev R0 = vr.ev r := by
      rcases hsl with h1 | h1
      · rw [hex h1]
      · simp only [Aff.ev, h1]; ring
    refine deepOK_sound hr hex r1 h (m := m) (M := M) (w := w) (W := W) (L := L) (L2 := L2)
      ?_ ?_ ?_ (by omega) (by rw [eB]; exact mB) w0 (by rw [eB]; exact wB) M0
      (by rw [eC]; exact MC) W0 (by rw [eC]; exact WC) ?_ ?_ ?_ ?_
    · simp only [vconst, vE', yE, ← hx, ← hX, eC]; exact hw
    · simp only [YE, ← hx, ← hX, eB]; exact hW
    · simp only [yE, YE, ← hx, ← hX, eB, eC]; exact heq
    · simp only [yE, ← hx, eB, eb]; exact hL
    · simp only [yE, ← hx, eB, eb]; exact hLd
    · simp only [yE, ← hx, eB, eD]; exact hL2
    · simp only [YE, ← hX, eC, eD]; exact hL2d

end Pal7Sol

namespace Pal7Sol

open OMA.S_mo_268590

/-! ## The certificate grids -/

theorem grid_case {R0 : ℤ} {ex : Bool} {s : ℕ} (g : gridOK R0 ex s = true) {j e E t T : ℕ}
    (j1 : 1 ≤ j) (j6 : j ≤ 6) (he : e ≤ 2) (hE : E ≤ 2) (ht : t ≤ 6) (hT : T ≤ 6) :
    caseOK R0 ex s j e E t T = true := by
  simp only [gridOK, List.all_eq_true, List.mem_range] at g
  have := g (j-1) (by omega) e (by omega) E (by omega) t (by omega) T (by omega)
  rwa [Nat.sub_add_cancel j1] at this

/-- The outer digit of a seven-digit palindrome. -/
theorem outer {q N : ℕ} (q2 : 2 ≤ q) (hp : NontrivPalindrome q N)
    (len : (Nat.digits q N).length = 7) : N % q = N / q^6 := by
  obtain ⟨a, b, c, d, -, ha, hb, hc, hd, rfl⟩ := sevenDigit q2 hp len
  rw [pv_mod ha, pv_lead (by omega) ha hb hc hd]

theorem cast_pv (q a b c d : ℕ) : ((pv q a b c d : ℕ) : ℤ) = pvZ q a b c d := by
  simp only [pv, pvZ]; push_cast; ring

theorem div_bounds (N q : ℕ) (hq : 0 < q) :
    ((N / q : ℕ) : ℤ) * q ≤ N ∧ (N : ℤ) < ((N / q : ℕ) + 1) * q := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self N q
  · have := Nat.lt_div_mul_add (a := N) hq
    have h2 : N < (N / q + 1) * q := by rw [Nat.add_mul, one_mul]; exact this
    exact_mod_cast h2

theorem mod_dvd_sub {N q L : ℕ} (h : N % q = L) : (q : ℤ) ∣ (N : ℤ) - L := by
  rw [← h]
  refine ⟨(N / q : ℕ), ?_⟩
  have := Nat.div_add_mod N q
  have : (N : ℤ) = q * (N / q : ℕ) + (N % q : ℕ) := by exact_mod_cast this.symm
  linarith

set_option maxHeartbeats 2000000 in
theorem core (R0 : ℤ) (ex : Bool) (b r s j e E t T N : ℕ) (hbdef : b = 12*r+s) (hs : s < 12)
    (r6 : 6 ≤ r) (hR : R0 ≤ r) (hex : ex = true → (r : ℤ) = R0) (g : gridOK R0 ex s = true)
    (hj0 : 0 < j) (j6 : j ≤ 6) (he : e ≤ 2) (hE : E ≤ 2) (ht : t ≤ 6) (hT : T ≤ 6)
    (lo : (b+3)^6 ≤ N) (hi : N < b^7)
    (top : N / (b+1)^5 = (b+1)*(((b+1)*j+3)/6 - e) + (3*(((b+1)*j+3)/6 - e) + t) % (b+1))
    (next : N / (b+2)^5 = (b+2)*(((b+2)*j+3)/6 - E) + (3*(((b+2)*j+3)/6 - E) + T) % (b+2))
    (all : ∀ i < 4, NontrivPalindrome (b+i) N) : False := by
  have hcase := grid_case g hj0 j6 he hE ht hT
  have b2 : 2 ≤ b := by omega
  have lens := fun i (hi4 : i < 4) => lengthSeven (N := N) b2 hi4 lo hi
  obtain ⟨x', y', m, w, -, hx', hy', hm, hw', hNB⟩ :=
    sevenDigit (by omega : 2 ≤ b+1) (all 1 (by norm_num)) (lens 1 (by norm_num))
  obtain ⟨X', Y', M, W, -, hX', hY', hM, hW', hNC⟩ :=
    sevenDigit (by omega : 2 ≤ b+2) (all 2 (by norm_num)) (lens 2 (by norm_num))
  have h12 : 12 ≤ 2*j*r := by nlinarith
  have xNform : ((b+1)*j+3)/6 = 2*j*r + ((s+1)*j+3)/6 := by
    rw [hbdef]
    have : (12*r+s+1)*j+3 = ((s+1)*j+3) + 6*(2*j*r) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; ring
  have XNform : ((b+2)*j+3)/6 = 2*j*r + ((s+2)*j+3)/6 := by
    rw [hbdef]
    have : (12*r+s+2)*j+3 = ((s+2)*j+3) + 6*(2*j*r) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; ring
  rw [xNform] at top
  rw [XNform] at next
  have dB := pv_digits_eq (by omega) hx' hy' hm hw' (Nat.mod_lt _ (by omega))
    (by rw [← hNB]; exact top)
  have dC := pv_digits_eq (by omega) hX' hY' hM hW' (Nat.mod_lt _ (by omega))
    (by rw [← hNC]; exact next)
  obtain ⟨rfl, rfl⟩ := dB
  obtain ⟨rfl, rfl⟩ := dC
  have ob := outer b2 (by simpa using all 0 (by norm_num)) (by simpa using lens 0 (by norm_num))
  have oD := outer (by omega : 2 ≤ b+3) (all 3 (by norm_num)) (lens 3 (by norm_num))
  have heqN := hNB.symm.trans hNC
  clear top next all lens
  have heqZ := congrArg (fun n : ℕ => (n : ℤ)) heqN
  simp only [cast_pv] at heqZ
  push_cast [Nat.cast_sub (show e ≤ 2*j*r + ((s+1)*j+3)/6 by omega),
    Nat.cast_sub (show E ≤ 2*j*r + ((s+2)*j+3)/6 by omega)] at heqZ
  have hbZ : (b:ℤ) = 12*(r:ℤ)+s := by rw [hbdef]; push_cast; ring
  rw [hbZ] at heqZ
  -- integer names
  generalize hxz : (2*(j:ℤ)*r + (((s:ℤ)+1)*j+3)/6 - e) = xz at heqZ
  generalize hXz : (2*(j:ℤ)*r + (((s:ℤ)+2)*j+3)/6 - E) = Xz at heqZ
  have xr : (2*j*r + ((s+1)*j+3)/6 - e : ℕ) < b+1 := hx'
  have Xr : (2*j*r + ((s+2)*j+3)/6 - E : ℕ) < b+2 := hX'
  have xzb : 1 ≤ xz ∧ xz ≤ 12*(r:ℤ)+s := by
    rw [← hxz]; constructor
    · have : (12:ℤ) ≤ 2*j*r := by exact_mod_cast h12
      have : (e:ℤ) ≤ 2 := by exact_mod_cast he
      have : (0:ℤ) ≤ (((s:ℤ)+1)*j+3)/6 := by positivity
      linarith
    · have h1 : 2*j*r + ((s+1)*j+3)/6 - e ≤ b := by omega
      have h2 : ((2*j*r + ((s+1)*j+3)/6 - e : ℕ) : ℤ) ≤ (b:ℤ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at h2; push_cast at h2 ⊢; rw [hbZ] at h2; linarith
  have Xzb : 0 ≤ Xz ∧ Xz ≤ 12*(r:ℤ)+s+1 := by
    rw [← hXz]; constructor
    · have : (12:ℤ) ≤ 2*j*r := by exact_mod_cast h12
      have : (E:ℤ) ≤ 2 := by exact_mod_cast hE
      have : (0:ℤ) ≤ (((s:ℤ)+2)*j+3)/6 := by positivity
      linarith
    · have h1 : 2*j*r + ((s+2)*j+3)/6 - E ≤ b+1 := by omega
      have h2 : ((2*j*r + ((s+2)*j+3)/6 - E : ℕ) : ℤ) ≤ (b:ℤ)+1 := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at h2; push_cast at h2 ⊢; rw [hbZ] at h2; linarith
  have bz : (72:ℤ) ≤ 12*(r:ℤ)+s := by
    have : (6:ℤ) ≤ r := by exact_mod_cast r6
    have : (0:ℤ) ≤ s := by positivity
    linarith
  have Bpos : (0:ℤ) < 12*(r:ℤ)+s+1 := by positivity
  have Cpos : (0:ℤ) < 12*(r:ℤ)+s+2 := by positivity
  have yb : 0 ≤ (3*xz+t) % (12*(r:ℤ)+s+1) ∧ (3*xz+t) % (12*(r:ℤ)+s+1) < 12*(r:ℤ)+s+1 :=
    ⟨Int.emod_nonneg _ Bpos.ne', Int.emod_lt_of_pos _ Bpos⟩
  have Yb : 0 ≤ (3*Xz+T) % (12*(r:ℤ)+s+2) ∧ (3*Xz+T) % (12*(r:ℤ)+s+2) < 12*(r:ℤ)+s+2 :=
    ⟨Int.emod_nonneg _ Cpos.ne', Int.emod_lt_of_pos _ Cpos⟩
  have mb : (m : ℤ) < 12*(r:ℤ)+s+1 := by rw [← hbZ]; exact_mod_cast hm
  have wb : (w : ℤ) < 12*(r:ℤ)+s+1 := by rw [← hbZ]; exact_mod_cast hw'
  have Mb : (M : ℤ) < 12*(r:ℤ)+s+2 := by rw [← hbZ]; exact_mod_cast hM
  have Wb : (W : ℤ) < 12*(r:ℤ)+s+2 := by rw [← hbZ]; exact_mod_cast hW'
  have heqZ' : pvZ (12*(r:ℤ)+s+1) xz ((3*xz+t) % (12*(r:ℤ)+s+1)) m w =
      pvZ (12*(r:ℤ)+s+2) Xz ((3*Xz+T) % (12*(r:ℤ)+s+2)) M W := heqZ
  obtain ⟨v, v3, v3', hwv, hdv⟩ := vRel (b := 12*(r:ℤ)+s) (x := xz)
    (y := (3*xz+t) % (12*(r:ℤ)+s+1)) (m := m) (w := w) (X := Xz) (Y := (3*Xz+T) % (12*(r:ℤ)+s+2))
    (M := M) (W := W) (by linarith) xzb.1 xzb.2 yb.1 (by linarith) (by positivity) (by linarith)
    (by positivity) (by linarith) Xzb.1 Xzb.2 (by rw [show 12*(r:ℤ)+s+2 = 12*(r:ℤ)+s+2 from rfl]; exact heqZ')
  have hv : ((3*Xz+T) % (12*(r:ℤ)+s+2) + 3*Xz + 3) % (12*(r:ℤ)+s+2) = v + 3 := by
    have hmod : (v+3) ≡ ((3*Xz+T) % (12*(r:ℤ)+s+2) + 3*Xz + 3) [ZMOD (12*(r:ℤ)+s+2)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show ((3*Xz+T) % (12*(r:ℤ)+s+2) + 3*Xz + 3) - (v+3)
        = -(v - 3*Xz - (3*Xz+T) % (12*(r:ℤ)+s+2)) by ring]
      exact dvd_neg.mpr hdv
    rw [← hmod.eq]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  have hdy : (12*(r:ℤ)+s+1) ∣ 3*xz+t-(3*xz+t) % (12*(r:ℤ)+s+1) :=
    ⟨(3*xz+t)/(12*(r:ℤ)+s+1), by rw [Int.emod_def]; ring⟩
  have hW := WRel (b := 12*(r:ℤ)+s) (x := xz) (y := (3*xz+t) % (12*(r:ℤ)+s+1)) (m := m) (w := w)
    (X := Xz) (Y := (3*Xz+T) % (12*(r:ℤ)+s+2)) (M := M) (W := W) (t := t) (by linarith) xzb.1
    xzb.2 Xzb.1 Xzb.2 Yb.1 (by linarith) (by positivity) (by linarith) (by positivity)
    (by linarith) (by positivity) (by exact_mod_cast ht) hdy heqZ'
  -- the exterior bases
  have NB : (N:ℤ) = pvZ (12*(r:ℤ)+s+1) xz ((3*xz+t) % (12*(r:ℤ)+s+1)) m w := by
    rw [hNB, cast_pv]
    push_cast [Nat.cast_sub (show e ≤ 2*j*r + ((s+1)*j+3)/6 by omega)]
    rw [hbZ, hxz]
  have NC : (N:ℤ) = pvZ (12*(r:ℤ)+s+2) Xz ((3*Xz+T) % (12*(r:ℤ)+s+2)) M W := by
    rw [hNC, cast_pv]
    push_cast [Nat.cast_sub (show E ≤ 2*j*r + ((s+2)*j+3)/6 by omega)]
    rw [hbZ, hXz]
  have bpos : 0 < b := by omega
  have hLd := mod_dvd_sub ob
  have hL2d := mod_dvd_sub oD
  obtain ⟨Lb1, Lb2⟩ := div_bounds N (b^6) (by positivity)
  obtain ⟨Ld1, Ld2⟩ := div_bounds N ((b+3)^6) (by positivity)
  generalize ((N / b^6 : ℕ) : ℤ) = Lz at hLd Lb1 Lb2
  generalize ((N / (b+3)^6 : ℕ) : ℤ) = L2z at hL2d Ld1 Ld2
  push_cast at Lb1 Lb2 Ld1 Ld2 hLd hL2d
  rw [hbZ] at Lb1 Lb2 Ld1 Ld2 hLd hL2d
  rw [NB] at Lb1 Lb2 Ld1 Ld2 hLd
  rw [NC] at hL2d
  have hx : xz = (xA s j e).ev r := by
    rw [← hxz]; simp only [xA, Aff.ev]; push_cast; ring
  have hX : Xz = (XA s j E).ev r := by
    rw [← hXz]; simp only [XA, Aff.ev]; push_cast; ring
  exact caseOK_sound (R0 := R0) (r := (r:ℤ)) (by exact_mod_cast hR) hex (by linarith) hcase
    (x := xz) (X := Xz) (m := m) (M := M) (w := w) (W := W) (L := Lz) (L2 := L2z)
    hx hX rfl rfl (by rw [hv]; linarith) (by rw [hv, hwv]; ring) hW heqZ'
    (by positivity) mb (by positivity) wb (by positivity) Mb (by positivity) Wb
    ⟨Lb1, Lb2⟩ hLd ⟨Ld1, Ld2⟩ hL2d

end Pal7Sol

namespace Pal7Sol

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_0 : gridOK 12 false 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_1 : gridOK 12 false 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_2 : gridOK 12 false 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_3 : gridOK 12 false 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_4 : gridOK 12 false 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_5 : gridOK 12 false 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_6 : gridOK 12 false 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_7 : gridOK 12 false 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_8 : gridOK 12 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_9 : gridOK 12 false 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_10 : gridOK 12 false 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gR_11 : gridOK 12 false 11 = true := by decide +kernel

theorem gridR : ∀ s < 12, gridOK 12 false s = true := by
  intro s hs
  interval_cases s
  exacts [gR_0, gR_1, gR_2, gR_3, gR_4, gR_5, gR_6, gR_7, gR_8, gR_9, gR_10, gR_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_0 : gridOK 6 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_1 : gridOK 6 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_2 : gridOK 6 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_3 : gridOK 6 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_4 : gridOK 6 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_5 : gridOK 6 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_6 : gridOK 6 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_7 : gridOK 6 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_8 : gridOK 6 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_9 : gridOK 6 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_10 : gridOK 6 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE6_11 : gridOK 6 true 11 = true := by decide +kernel

theorem gridE6 : ∀ s < 12, gridOK 6 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE6_0, gE6_1, gE6_2, gE6_3, gE6_4, gE6_5, gE6_6, gE6_7, gE6_8, gE6_9, gE6_10, gE6_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_0 : gridOK 7 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_1 : gridOK 7 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_2 : gridOK 7 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_3 : gridOK 7 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_4 : gridOK 7 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_5 : gridOK 7 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_6 : gridOK 7 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_7 : gridOK 7 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_8 : gridOK 7 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_9 : gridOK 7 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_10 : gridOK 7 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE7_11 : gridOK 7 true 11 = true := by decide +kernel

theorem gridE7 : ∀ s < 12, gridOK 7 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE7_0, gE7_1, gE7_2, gE7_3, gE7_4, gE7_5, gE7_6, gE7_7, gE7_8, gE7_9, gE7_10, gE7_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_0 : gridOK 8 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_1 : gridOK 8 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_2 : gridOK 8 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_3 : gridOK 8 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_4 : gridOK 8 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_5 : gridOK 8 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_6 : gridOK 8 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_7 : gridOK 8 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_8 : gridOK 8 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_9 : gridOK 8 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_10 : gridOK 8 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE8_11 : gridOK 8 true 11 = true := by decide +kernel

theorem gridE8 : ∀ s < 12, gridOK 8 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE8_0, gE8_1, gE8_2, gE8_3, gE8_4, gE8_5, gE8_6, gE8_7, gE8_8, gE8_9, gE8_10, gE8_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_0 : gridOK 9 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_1 : gridOK 9 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_2 : gridOK 9 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_3 : gridOK 9 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_4 : gridOK 9 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_5 : gridOK 9 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_6 : gridOK 9 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_7 : gridOK 9 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_8 : gridOK 9 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_9 : gridOK 9 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_10 : gridOK 9 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE9_11 : gridOK 9 true 11 = true := by decide +kernel

theorem gridE9 : ∀ s < 12, gridOK 9 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE9_0, gE9_1, gE9_2, gE9_3, gE9_4, gE9_5, gE9_6, gE9_7, gE9_8, gE9_9, gE9_10, gE9_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_0 : gridOK 10 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_1 : gridOK 10 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_2 : gridOK 10 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_3 : gridOK 10 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_4 : gridOK 10 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_5 : gridOK 10 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_6 : gridOK 10 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_7 : gridOK 10 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_8 : gridOK 10 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_9 : gridOK 10 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_10 : gridOK 10 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE10_11 : gridOK 10 true 11 = true := by decide +kernel

theorem gridE10 : ∀ s < 12, gridOK 10 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE10_0, gE10_1, gE10_2, gE10_3, gE10_4, gE10_5, gE10_6, gE10_7, gE10_8, gE10_9, gE10_10, gE10_11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_0 : gridOK 11 true 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_1 : gridOK 11 true 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_2 : gridOK 11 true 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_3 : gridOK 11 true 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_4 : gridOK 11 true 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_5 : gridOK 11 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_6 : gridOK 11 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_7 : gridOK 11 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_8 : gridOK 11 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_9 : gridOK 11 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_10 : gridOK 11 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gE11_11 : gridOK 11 true 11 = true := by decide +kernel

theorem gridE11 : ∀ s < 12, gridOK 11 true s = true := by
  intro s hs
  interval_cases s
  exacts [gE11_0, gE11_1, gE11_2, gE11_3, gE11_4, gE11_5, gE11_6, gE11_7, gE11_8, gE11_9, gE11_10, gE11_11]

theorem gridAll (r s : ℕ) (hs : s < 12) (r6 : 6 ≤ r) :
    ∃ R0 : ℤ, ∃ ex : Bool, R0 ≤ r ∧ (ex = true → (r:ℤ) = R0) ∧ gridOK R0 ex s = true := by
  by_cases h : 12 ≤ r
  · exact ⟨12, false, by exact_mod_cast h, by simp, gridR s hs⟩
  · have : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, true, by norm_num, by simp, gridE6 s hs⟩
    · exact ⟨7, true, by norm_num, by simp, gridE7 s hs⟩
    · exact ⟨8, true, by norm_num, by simp, gridE8 s hs⟩
    · exact ⟨9, true, by norm_num, by simp, gridE9 s hs⟩
    · exact ⟨10, true, by norm_num, by simp, gridE10 s hs⟩
    · exact ⟨11, true, by norm_num, by simp, gridE11 s hs⟩

end Pal7Sol

theorem OMA.solution : OMA.R_mo_268590_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_mo_268590_R1_H1_R1_H3_R1.H1
  intro b j e E t T z hb
  dsimp only
  intro hB hj0 hjB hjC he hE ht hT lo hi top next all
  norm_num at hB lo hi top next
  have j6 : j ≤ 6 := by nlinarith
  have hbdef : b = 12*(b/12) + b%12 := (Nat.div_add_mod b 12).symm
  have hs : b % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have r6 : 6 ≤ b/12 := by omega
  obtain ⟨R0, ex, hR, hex, g⟩ := Pal7Sol.gridAll (b/12) (b%12) hs r6
  exact Pal7Sol.core R0 ex b (b/12) (b%12) j e E t T _ hbdef hs r6 hR hex g hj0 j6 he hE ht hT
    lo hi top next all
