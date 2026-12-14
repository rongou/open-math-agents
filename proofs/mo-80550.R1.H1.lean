import OMAReductions.R_mo_80550_R1
import Mathlib


-- Credit: @qxy2003
-- A finite lattice search for the single-term inner interval of MathOverflow 80550.
-- The input reduction and its proof for widths through eight are from canonical reduction PR #120702.

open Finset

namespace OMA.R_mo_80550_R1_H1_R1

/-- Pairing factors at the two ends gives a uniform quadratic lower bound. -/
theorem endpoints_le (w t : ℕ) :
    ((t+1)*(t+w))^w ≤ (∏ k ∈ range w, (t+k+1))^2 := by
  let f (j : ℕ) := t+j+1
  calc
    _ = ∏ _k ∈ range w, ((t+1)*(t+w)) := by simp
    _ ≤ ∏ k ∈ range w, (f k * f (w-1-k)) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro k hk
      have hw : w = (w-1-k)+k+1 := by have := mem_range.mp hk; omega
      dsimp [f]
      generalize (w-1-k) = j at hw ⊢
      rw [hw]
      nlinarith [Nat.zero_le (k*j)]
    _ = (∏ k ∈ range w, f k)^2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_range_reflect, pow_two]

/-- An explicit necessary bound on the left endpoint of any potential equality. -/
theorem candidate_bound (i r t : ℕ) (hir : i < r)
    (ht : (∏ k ∈ range (i+1+r), (t+k+1)) < (t+i+1)^(i+1+r)) :
    (r-i)*t + (i+1+r) < (i+1)^2 := by
  let w := i+1+r
  have hweak := endpoints_le w t
  have hstrict : (∏ k ∈ range w, (t+k+1))^2 < ((t+i+1)^w)^2 :=
    Nat.pow_lt_pow_left ht (by decide)
  have he : (t+1)*(t+w) < (t+i+1)^2 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h w
    rw [← Nat.pow_mul, Nat.mul_comm 2 w, Nat.pow_mul] at hp
    omega
  dsimp [w] at he
  have hi : r = i+(r-i) := by omega
  generalize (r-i) = d at hi ⊢
  rw [hi] at he ⊢
  nlinarith

/-- The recursive product supports direct evaluation by the Lean kernel. -/
private def rising (w z : ℕ) : ℕ :=
  match w with
  | 0 => 1
  | n + 1 => rising n z * (z + n + 1)

private theorem rising_eq (w z : ℕ) :
    rising w z = ∏ j ∈ range w, (z+j+1) := by
  induction w with
  | zero => simp [rising]
  | succ n ih => simp [rising, ih, Finset.prod_range_succ]

private def crossingIndex : ℕ → ℕ → ℕ
  | 10, 0 => 5
  | 10, 1 => 13
  | 10, 2 => 32
  | 10, 3 => 150
  | 11, 0 => 53
  | 12, 0 => 4
  | 12, 1 => 8
  | 12, 2 => 15
  | 12, 3 => 26
  | 12, 4 => 47
  | 12, 5 => 110
  | 12, 6 => 2240
  | _, _ => 0

private def left (w _i r t s : ℕ) : ℕ := rising w t * (s+r+1)^w
private def right (w i _r t s : ℕ) : ℕ := rising w s * (t+i+1)^w

private abbrev certificate (i r t : ℕ) (upper : ℕ) :=
  let w := i+1+r
  let k := crossingIndex w t
  0 < i → i < r → 8 < w → w ≤ upper → rising w t < (t+i+1)^w →
    left w i r t k < right w i r t k ∧
      ∀ s : Fin k, right w i r t s < left w i r t s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem table :
    ∀ i : Fin 6, ∀ r : Fin 12, ∀ t : Fin 36, certificate i.val r.val t.val 12 := by
  decide +kernel

/-- The exact strict first crossing for the one-term inner interval, through width twelve. -/
theorem strict_crossing_through_twelve (i r t : ℕ) (hi : 0 < i) (hir : i < r)
    (hwide : 8 < i+1+r) (hsmall : i+1+r ≤ 12)
    (ht : (∏ j ∈ range (i+1+r), (t+j+1)) < (t+i+1)^(i+1+r)) :
    let w := i+1+r
    let P := fun z : ℕ => ∏ j ∈ range w, (z+j+1)
    let k := sInf {s : ℕ | P t * (s+r+1)^w ≤ P s * (t+i+1)^w}
    P t * (k+r+1)^w < P k * (t+i+1)^w := by
  have ib : i < 6 := by omega
  have rb : r < 12 := by omega
  have tb : t < 36 := by
    have B := candidate_bound i r t hir ht
    have D : t ≤ (r-i)*t := calc
      t = 1*t := by simp
      _ ≤ (r-i)*t := Nat.mul_le_mul_right t (by omega)
    have I : (i+1)^2 ≤ 6^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  let w := i+1+r
  let k := crossingIndex w t
  let S : Set ℕ := {s : ℕ | left w i r t s ≤ right w i r t s}
  obtain ⟨hk, hs⟩ := table ⟨i,ib⟩ ⟨r,rb⟩ ⟨t,tb⟩ hi hir hwide hsmall (by simpa [rising_eq] using ht)
  have hmem : k ∈ S := le_of_lt hk
  have mk : sInf S = k := by
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra! h
    have bad := hs ⟨sInf S, h⟩
    have good : left w i r t (sInf S) ≤ right w i r t (sInf S) := Nat.sInf_mem ⟨k,hmem⟩
    exact (not_lt_of_ge good) bad
  have out : left w i r t (sInf S) < right w i r t (sInf S) := mk ▸ hk
  simpa only [S, w, left, right, rising_eq] using out

private theorem bernoulli_nat (a d w : ℕ) :
    (a+d)^(w+1) ≤ a^w*(a+d) + (w*d)*(a+d)^w := by
  let b := a+d
  change b^(w+1) ≤ a^w*b + (w*d)*b^w
  induction w with
  | zero => simp
  | succ k ih =>
    have hk : a^k ≤ b^k := Nat.pow_le_pow_left (show a ≤ b by dsimp [b]; omega) k
    have hm : (a^k*d)*b ≤ (b^k*d)*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right d hk)
    calc
      b^(k+1+1) = b^(k+1)*b := pow_succ _ _
      _ ≤ (a^k*b+(k*d)*b^k)*b := Nat.mul_le_mul_right b ih
      _ = a^(k+1)*b + (a^k*d)*b + (k*d)*b^(k+1) := by dsimp [b]; ring
      _ ≤ a^(k+1)*b + (b^k*d)*b + (k*d)*b^(k+1) := by omega
      _ = _ := by ring

/-- An equality cannot occur beyond this explicit endpoint, even if the
difference between the left fraction and 1 is very small. -/
theorem right_bound (w i r t s : ℕ)
    (ht : (∏ k ∈ range w, (t+k+1)) < (t+i+1)^w)
    (back : (∏ k ∈ range w, (s+k+1)) * (t+i+1)^w ≤
      (∏ k ∈ range w, (t+k+1)) * (s+r+1)^w) :
    ((t+i+1)^w - (∏ k ∈ range w, (t+k+1))) * (s+r+1) ≤ (w*r)*(t+i+1)^w := by
  let A := (t+i+1)^w
  let P := ∏ k ∈ range w, (t+k+1)
  let b := s+r+1
  have base : (s+1)^w ≤ ∏ k ∈ range w, (s+k+1) := by
    calc
      _ = ∏ _k ∈ range w, (s+1) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => by omega)
  have hap : (s+1)^w * A ≤ P*b^w := le_trans (Nat.mul_le_mul_right A base) back
  have he := bernoulli_nat (s+1) r w
  have hb : s+1+r = b := by dsimp [b]; omega
  rw [hb] at he
  have hmul := Nat.mul_le_mul_right A he
  have fact : (A*b)*b^w ≤ (P*b+(w*r)*A)*b^w := calc
    (A*b)*b^w = b^(w+1)*A := by ring
    _ ≤ ((s+1)^w*b+(w*r)*b^w)*A := hmul
    _ = ((s+1)^w*A)*b + ((w*r)*A)*b^w := by ring
    _ ≤ (P*b^w)*b+((w*r)*A)*b^w := Nat.add_le_add_right (Nat.mul_le_mul_right b hap) _
    _ = _ := by ring
  have zero_lt : 0 < b^w := Nat.pow_pos (by dsimp [b]; omega)
  have cut : A*b ≤ P*b + (w*r)*A := Nat.le_of_mul_le_mul_right fact zero_lt
  change (A-P)*b ≤ _
  have hdiff : A = P+(A-P) := by change P < A at ht; omega
  have eqab : A*b = P*b+(A-P)*b := by conv_lhs => rw [hdiff, Nat.add_mul]
  rw [eqab] at cut
  exact Nat.le_of_add_le_add_left cut

/-- The bounded range checked independently by integer arithmetic. -/
def H1 : Prop := ∀ w : ℕ, 12 < w → w ≤ 100 →
  ∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A

/-- The remaining widths, with explicit bounds on both coordinates. -/
def H2 : Prop := ∀ w : ℕ, 100 < w →
  ∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A

theorem main : H1 → H2 → OMA.R_mo_80550_R1.H1 := by
  intro hsmall hlarge i r hi hir t
  dsimp only
  intro wide hleft
  let w := i+1+r
  let P := fun z : ℕ => ∏ j ∈ range w, (z+j+1)
  let A := (t+i+1)^w
  let S : Set ℕ := {s : ℕ | P t*(s+r+1)^w ≤ P s*A}
  let k := sInf S
  change P t*(k+r+1)^w < P k*A
  change P t < A at hleft
  by_cases easy : w ≤ 12
  · exact strict_crossing_through_twelve i r t hi hir wide easy hleft
  have bounded : (∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
    let P := fun z : ℕ => ∏ k ∈ range w, (z+k+1)
    let A := (t+i+1)^w
    P t < A → (r-i)*t+w < (i+1)^2 →
    (A-P t)*(s+r+1) ≤ (w*r)*A →
    P t*(s+r+1)^w ≠ P s*A) := by
    by_cases mid : w ≤ 100
    · exact hsmall w (by omega) mid
    · exact hlarge w (by omega)
  let u := (w*r)*A+1
  have hu : u ∈ S := by
    by_contra h
    change ¬ P t*(u+r+1)^w ≤ P u*A at h
    have back := le_of_lt (lt_of_not_ge h)
    have bound := right_bound w i r t u hleft back
    change (A-P t)*(u+r+1) ≤ (w*r)*A at bound
    have lower : u+r+1 ≤ (A-P t)*(u+r+1) := calc
      _ = 1*(u+r+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    dsimp [u] at lower bound
    omega
  have hk : P t*(k+r+1)^w ≤ P k*A := Nat.sInf_mem ⟨u,hu⟩
  apply lt_of_le_of_ne hk
  intro eq
  exact bounded i r t k rfl hi hir hleft (candidate_bound i r t hir hleft)
    (right_bound w i r t k hleft eq.symm.le) eq

end OMA.R_mo_80550_R1_H1_R1

namespace Wrap1
open Finset

namespace Dec02Mo80550

private def nf (r s j : ℕ) : ℚ := ((s:ℚ) + j + 1) / ((s:ℚ) + r + 1)

private theorem nf_pos (r s j : ℕ) : 0 < nf r s j := by
  unfold nf
  positivity

private theorem nf_le {r s u j : ℕ} (hj : j ≤ r) (hs : s ≤ u) : nf r s j ≤ nf r u j := by
  have j' : (j:ℚ) ≤ r := by exact_mod_cast hj
  have s' : (s:ℚ) ≤ u := by exact_mod_cast hs
  unfold nf
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr j') (sub_nonneg.mpr s')]

private theorem pair_le {r s u a b : ℕ} (hab : a+b = 2*r) (hs : s ≤ u) :
    nf r s a * nf r s b ≤ nf r u a * nf r u b := by
  have eq : (a:ℚ) + b = 2*r := by exact_mod_cast hab
  have rew (v : ℕ) : nf r v a * nf r v b = 1 - (((a:ℚ)-r)/((v:ℚ)+r+1))^2 := by
    unfold nf
    field_simp
    rw [show (b:ℚ) = 2*r-a by linarith]
    ring
  rw [rew,rew]
  apply sub_le_sub_left
  have h0 : (0:ℚ) < ((s:ℚ)+r+1)^2 := by positivity
  have h1 : (0:ℚ) < ((u:ℚ)+r+1)^2 := by positivity
  rw [div_pow,div_pow]
  apply (div_le_div_iff₀ h1 h0).2
  have z : (s:ℚ) ≤ u := by exact_mod_cast hs
  have z2 : (s:ℚ)+r+1 ≤ (u:ℚ)+r+1 := by linarith only [z]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z2 2) (sq_nonneg _)

private theorem factored (d i s : ℕ) :
    (∏ j ∈ range (d+i+1+i), nf (d+i) s j) =
      (∏ j ∈ range d, nf (d+i) s j) *
      (∏ j ∈ range i, nf (d+i) s (d+j) * nf (d+i) s (d+i+1+(i-1-j))) := by
  rw [prod_range_add _ (d+i+1) i, prod_range_succ, prod_range_add _ d i]
  have he : nf (d+i) s (d+i) = 1 := by unfold nf; exact div_self (by positivity)
  rw [he,mul_one,prod_mul_distrib]
  rw [prod_range_reflect (fun j => nf (d+i) s (d+i+1+j))]
  ac_rfl

private theorem prodMono {i r s u : ℕ} (hir : i ≤ r) (hs : s ≤ u) :
    (∏ j ∈ range (i+1+r), nf r s j) ≤ (∏ j ∈ range (i+1+r), nf r u j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hir
  rw [show i+1+(i+d) = d+i+1+i by omega, show i+d = d+i by omega]
  rw [factored,factored]
  apply mul_le_mul
  · apply prod_le_prod (fun j hj => (nf_pos _ _ _).le)
    intro j hj
    exact nf_le (by have := mem_range.mp hj; omega) hs
  · apply prod_le_prod (fun j hj => (mul_pos (nf_pos _ _ _) (nf_pos _ _ _)).le)
    intro j hj
    exact pair_le (by have := mem_range.mp hj; omega) hs
  · exact prod_nonneg (fun _ _ => (mul_pos (nf_pos _ _ _) (nf_pos _ _ _)).le)
  · exact prod_nonneg (fun _ _ => (nf_pos _ _ _).le)

private def rising : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, z => rising n z * (z+n+1)

private theorem rising_eq (w z : ℕ) : rising w z = ∏ j ∈ range w, (z+j+1) := by
  induction w with
  | zero => simp [rising]
  | succ n ih => simp [rising, ih, Finset.prod_range_succ]

private theorem ratio_eq (w r s : ℕ) :
    (rising w s : ℚ) / ((s+r+1:ℕ):ℚ)^w = ∏ j ∈ range w, nf r s j := by
  simp [nf, rising_eq, prod_div_distrib]

private theorem ratioMono {i r s u : ℕ} (h : i ≤ r) (hs : s ≤ u) :
    (rising (i+1+r) s : ℚ) / ((s+r+1:ℕ):ℚ)^(i+1+r) ≤
      (rising (i+1+r) u : ℚ) / ((u+r+1:ℕ):ℚ)^(i+1+r) := by
  rw [ratio_eq,ratio_eq]
  exact prodMono h hs

end Dec02Mo80550

open Finset

namespace Dec02Mo80550

private abbrev crossing (w _i r _t p a k : ℕ) : Prop :=
  rising w k * a < p * (k+r+1)^w ∧
  p * (k+1+r+1)^w < rising w (k+1) * a

private def row (w i r t code : ℕ) : Bool :=
  let p := rising w t
  let a := (t+i+1)^w
  if a ≤ p then true else
    code > 0 && decide (crossing w i r t p a (code-1))

private def checkRows (w i r base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, t, code => row w i r t (code%base) && checkRows w i r base n (t+1) (code/base)

private def tLimit (w i r : ℕ) : ℕ := ((i+1)^2 - w)/(r-i) + 1

private theorem tLimit_sound {w i r t : ℕ} (hir : i < r) (h : (r-i)*t+w < (i+1)^2) :
    t < tLimit w i r := by
  unfold tLimit
  have hle : t*(r-i) ≤ (i+1)^2-w := by rw [Nat.mul_comm]; omega
  have := (Nat.le_div_iff_mul_le (by omega : 0 < r-i)).mpr hle
  omega

private theorem row_sound {w i r t code : ℕ} (h : row w i r t code = true)
    (hp : rising w t < (t+i+1)^w) :
    ∃ k, crossing w i r t (rising w t) ((t+i+1)^w) k := by
  simp only [row, if_neg (not_le_of_gt hp), Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨code-1,h.2⟩

private theorem rows_sound (w i r base n t code : ℕ)
    (h : checkRows w i r base n t code = true) {u : ℕ} (hl : t ≤ u) (hu : u < t+n)
    (hp : rising w u < (u+i+1)^w) :
    ∃ k, crossing w i r u (rising w u) ((u+i+1)^w) k := by
  induction n generalizing t code with
  | zero => omega
  | succ n ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    by_cases eq : u = t
    · subst u
      exact row_sound h.1 hp
    · exact ih (t+1) (code/base) h.2 (by omega) (by omega)

private theorem rejectEquality {w i r t s k : ℕ} (hw : i+1+r=w) (hi : i ≤ r)
    (hk : crossing w i r t (rising w t) ((t+i+1)^w) k) :
    rising w t * (s+r+1)^w ≠ rising w s * (t+i+1)^w := by
  subst w
  unfold crossing at hk
  let Q (n : ℕ) : ℚ := (rising (i+1+r) n : ℚ) / ((n+r+1:ℕ):ℚ)^(i+1+r)
  have mono : Monotone Q := fun _ _ h => ratioMono hi h
  let A : ℚ := (rising (i+1+r) t : ℚ) / ((t+i+1:ℕ):ℚ)^(i+1+r)
  have hk₁ : Q k < A := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast hk.1
  have hk₂ : A < Q (k+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast hk.2
  intro eq
  have hEq : A = Q s := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast eq
  by_cases hsk : s ≤ k
  · exact (hk₁.not_ge ((hEq.le).trans (mono hsk)))
  · exact (hk₂.not_ge ((mono (by omega : k+1 ≤ s)).trans hEq.ge))

end Dec02Mo80550

open Finset

namespace Dec02Mo80550

private structure Code where
  bits : ℕ
  digits : ℕ

private def checkCodes (w i : ℕ) : List Code → Bool
  | [] => decide ((w-2)/2 < i)
  | c::cs =>
    let r := w-i-1
    checkRows w i r (2^c.bits) (tLimit w i r) 0 c.digits && checkCodes w (i+1) cs

private theorem codes_sound (w i : ℕ) (cs : List Code) (h : checkCodes w i cs = true)
    {j r t : ℕ} (hj : i ≤ j) (hw : j+1+r = w) (hir : j < r)
    (hb : (r-j)*t+w < (j+1)^2) (hp : rising w t < (t+j+1)^w) :
    ∃ k, crossing w j r t (rising w t) ((t+j+1)^w) k := by
  induction cs generalizing i with
  | nil =>
    simp only [checkCodes, decide_eq_true_eq] at h
    omega
  | cons c cs ih =>
    simp only [checkCodes, Bool.and_eq_true] at h
    by_cases eq : j = i
    · subst j
      have er : w-i-1 = r := by omega
      rw [er] at h
      exact rows_sound w i r (2^c.bits) (tLimit w i r) 0 c.digits h.1 (by omega)
        (by simpa using tLimit_sound hir hb) hp
    · exact ih (i+1) h.2 (by omega)

private def ProvedWidth (w : ℕ) : Prop :=
    ∀ i r t s : ℕ, i+1+r = w → 0 < i → i < r →
      rising w t < (t+i+1)^w → (r-i)*t+w < (i+1)^2 →
      rising w t*(s+r+1)^w ≠ rising w s*(t+i+1)^w

private theorem width_sound {w : ℕ} (cs : List Code) (h : checkCodes w 1 cs = true) :
    ProvedWidth w := by
  intro i r t s hw hi hir ht hb
  obtain ⟨k,hk⟩ := codes_sound w 1 cs h hi hw hir hb ht
  exact rejectEquality hw (Nat.le_of_lt hir) hk

private def Covered (a b : ℕ) : Prop := ∀ w, a ≤ w → w ≤ b → ProvedWidth w

private theorem coveredOne {w : ℕ} (h : ProvedWidth w) : Covered w w := by
  intro v hv₁ hv₂
  have : v = w := by omega
  subst v
  exact h

private theorem joinCovered {a b d : ℕ} (h : Covered a b) (g : Covered (b+1) d) : Covered a d := by
  intro w ha hd
  by_cases hw : w ≤ b
  · exact h w ha hw
  · exact g w (by omega) hd

end Dec02Mo80550

namespace Dec02Mo80550
private def w13 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x3d90⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok13 : checkCodes 13 1 w13 = true := by decide +kernel
private theorem cover13 : Covered 13 13 := coveredOne (width_sound w13 ok13)
private def w14 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x9bc9f14c33088170400b01803⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok14 : checkCodes 14 1 w14 = true := by decide +kernel
private theorem cover14 : Covered 14 14 := coveredOne (width_sound w14 ok14)
private def w15 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x19ce8a⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok15 : checkCodes 15 1 w15 = true := by decide +kernel
private theorem cover15 : Covered 15 15 := coveredOne (width_sound w15 ok15)
private def w16 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨6, 0x32⟩,
  ⟨11, 0x21d11e1341902303404e0780b81101802402803⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok16 : checkCodes 16 1 w16 = true := by decide +kernel
private theorem cover16 : Covered 16 16 := coveredOne (width_sound w16 ok16)
private def w17 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x19e2788c2208⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok17 : checkCodes 17 1 w17 = true := by decide +kernel
private theorem cover17 : Covered 17 17 := coveredOne (width_sound w17 ok17)
private def w18 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x3f98⟩,
  ⟨14, 0x2b3f09e0134030c08a01a0051010003400a80220070016004800e00280070014002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok18 : checkCodes 18 1 w18 = true := by decide +kernel
private theorem cover18 : Covered 18 18 := coveredOne (width_sound w18 ok18)
private def w19 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xdd⟩,
  ⟨10, 0x29d21c410941603406⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok19 : checkCodes 19 1 w19 = true := by decide +kernel
private theorem cover19 : Covered 19 19 := coveredOne (width_sound w19 ok19)
private def w20 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xa72b10⟩,
  ⟨12, 0xa852df19a1150cc09e07e06705604803d03402c02502001b01601300f00c009007004002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok20 : checkCodes 20 1 w20 = true := by decide +kernel
private theorem cover20 : Covered 20 20 := coveredOne (width_sound w20 ok20)
private def w21 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨6, 0x34⟩,
  ⟨9, 0x1d65216872260d0441606⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok21 : checkCodes 21 1 w21 = true := by decide +kernel
private theorem cover21 : Covered 21 21 := coveredOne (width_sound w21 ok21)
private def w22 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0x99391c0d⟩,
  ⟨12, 0xf7d4442671a31380f40c60a408b07606605804d04303b03402e02802301f01a01701301000e00b009006004002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok22 : checkCodes 22 1 w22 = true := by decide +kernel
private theorem cover22 : Covered 22 22 := coveredOne (width_sound w22 ok22)
private def w23 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x3d9f⟩,
  ⟨11, 0xbb4500530690900d01301c02803804805⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok23 : checkCodes 23 1 w23 = true := by decide +kernel
private theorem cover23 : Covered 23 23 := coveredOne (width_sound w23 ok23)
private def w24 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x7a⟩,
  ⟨9, 0x3e682200902a0b⟩,
  ⟨16, 0x87dc0818040f02a901f20184013a010500dd00be00a50091008000710065005a005100490041003b0035002f002a00260022001e001b001700140012000f000c000a0008000600040002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok24 : checkCodes 24 1 w24 = true := by decide +kernel
private theorem cover24 : Covered 24 24 := coveredOne (width_sound w24 ok24)
private def w25 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xc03816⟩,
  ⟨12, 0x8461cb0f209d06f05303f03102601e01701100c008005⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok25 : checkCodes 25 1 w25 = true := by decide +kernel
private theorem cover25 : Covered 25 25 := coveredOne (width_sound w25 ok25)
private def w26 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x288038⟩,
  ⟨11, 0xbb63a03784205406c08809⟩,
  ⟨13, 0xf3921f09aa35514187fc34816209784201d00cd05b829012808603c81b80ca05c02a013408c04001d80d806202d014009404201e00d806002a013008003801800a0040018008002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok26 : checkCodes 26 1 w26 = true := by decide +kernel
private theorem cover26 : Covered 26 26 := coveredOne (width_sound w26 ok26)
private def w27 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1af⟩,
  ⟨8, 0xd74d2512⟩,
  ⟨11, 0x2a69f324831c498710b211c1d02f04c07c0c81401e02c04004⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok27 : checkCodes 27 1 w27 = true := by decide +kernel
private theorem cover27 : Covered 27 27 := coveredOne (width_sound w27 ok27)
private def w28 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x3d25⟩,
  ⟨12, 0x8111450a106304202e02001600f008⟩,
  ⟨14, 0xa438b7c1a4448b0dc02bf09101eb069c172051812304140eb03540c202c80a3025808a01fc07601b40650174056014004a011404000ec03700c802f00ac0270090021007801b00640160050011003c00d002c009001c0050010002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok28 : checkCodes 28 1 w28 = true := by decide +kernel
private theorem cover28 : Covered 28 28 := coveredOne (width_sound w28 ok28)
private def w29 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x67⟩,
  ⟨12, 0x8430cb05b03201d00f⟩,
  ⟨12, 0xf4035f1d21350e20ad08a07005c04d04103602e02602001b01601200e00a007004⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok29 : checkCodes 29 1 w29 = true := by decide +kernel
private theorem cover29 : Covered 29 29 := coveredOne (width_sound w29 ok29)
private def w30 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xc5421d⟩,
  ⟨11, 0xa4c5bc630800b41041802403604c06808⟩,
  ⟨17, 0x14ae10a0a028c00d80050101f900cf40574025901060073c033a017300a8004c8022e0100007600368019400bb005700288012e008d0042001ec00e6006c00328017c00b2005300270012400880040001e000e0006800310016800a8004e002400108007800380019000b80054002600100007000300016000900038001400060002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok30 : checkCodes 30 1 w30 = true := by decide +kernel
private theorem cover30 : Covered 30 30 := coveredOne (width_sound w30 ok30)
private def w31 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x2d83c⟩,
  ⟨10, 0x2182d4610ec260600d⟩,
  ⟨13, 0x281447613686802640ed05f827410606f02f014408c03c01a00b404e02100e0060028010006802800e004⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok31 : checkCodes 31 1 w31 = true := by decide +kernel
private theorem cover31 : Covered 31 31 := coveredOne (width_sound w31 ok31)
private def w32 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xd1⟩,
  ⟨8, 0xfa5e2f17⟩,
  ⟨10, 0xced6936c961b8531003209c1e05c1103007⟩,
  ⟨15, 0x232693c616ba1fa030204d408060dac17b029b04a208500f081b5032005bc0a981390246043c07e00ec01ba033c06100b70158028804c00900110020003c807200d80198030805b00ac014402680490088010401e8039006c00c8017802c0052009c0120021003e007000d0018002c00500090010001c00300050008000e00140018002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok32 : checkCodes 32 1 w32 = true := by decide +kernel
private theorem cover32 : Covered 32 32 := coveredOne (width_sound w32 ok32)
private def w33 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x1d783d02c⟩,
  ⟨11, 0x6342802843184205a07c0a00c⟩,
  ⟨12, 0xc2248e2bc1ea1721250f00c80a909107e06d06005404a04103903302d02702201d01901601200f00c009006004⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok33 : checkCodes 33 1 w33 = true := by decide +kernel
private theorem cover33 : Covered 33 33 := coveredOne (width_sound w33 ok33)
private def w34 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨7, 0x62⟩,
  ⟨13, 0x3e7c10903980fc04a014⟩,
  ⟨11, 0x6e649253c710a50fc1882783f0660a41081a02a03c05807⟩,
  ⟨15, 0xb36e65207478a250f7a18e4297046c07ae0d8c18202b704ea08f810701e5038006800c1816902a404f40950118021003e407580de01a6032005e80b40156028804d00920116021003f007800e401b4033806200bc016402a8051009801240228041007c00ec01b8034006200bc0160029004e0090011001f003a006c00c8017002a004c008800f001a00300050008000c00140018002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok34 : checkCodes 34 1 w34 = true := by decide +kernel
private theorem cover34 : Covered 34 34 := coveredOne (width_sound w34 ok34)
private def w35 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x258⟩,
  ⟨8, 0xc54b23⟩,
  ⟨13, 0x4f083d00ec048818c08c033012806802400b⟩,
  ⟨14, 0x20dd1d8840e0afc20b066c14f045c0ed03300b2027008901e806c0184056013404500f803800c802c009c023007c01b005c014004400e002c0090018003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok35 : checkCodes 35 1 w35 = true := by decide +kernel
private theorem cover35 : Covered 35 35 := coveredOne (width_sound w35 ok35)
private def w36 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x20041⟩,
  ⟨11, 0x10987f08009a0c00f812⟩,
  ⟨12, 0xb1932c1c61310e00ac08906f05b04b03e03402b02401d01801300e00a006⟩,
  ⟨18, 0x2ad420a7ec156c039180aa4021c806f8017a8051f01200040100e64034200be402ba00a0c0253008a402030078401c3006a0018f005e0016300540013e004b8011e004400103003dc00eb0038000d60033000c3002e800b2002a800a30027000950023c00880020c007d001e00073001b80069001900060001700058001500050001340049001180042000fc003c000e40036000d00031000b8002c000a4002700090002200080001e00070001a00060001600050001200040000f00034000b0002800080001800050000c0002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok36 : checkCodes 36 1 w36 = true := by decide +kernel
private theorem cover36 : Covered 36 36 := coveredOne (width_sound w36 ok36)
private def w37 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xa4⟩,
  ⟨9, 0x849ac701d⟩,
  ⟨13, 0x195b13884c817e085030812406e02a010005c02000a⟩,
  ⟨14, 0xa4c0949147837a0a6420d06b816804d010a03a40ce02dc0a3024808401dc06c01840580140049010803c00d803100b0028009002000700190058013004000d002c0080018003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok37 : checkCodes 37 1 w37 = true := by decide +kernel
private theorem cover37 : Covered 37 37 := coveredOne (width_sound w37 ok37)
private def w38 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x2801f032⟩,
  ⟨10, 0x8ece9218560e82806810⟩,
  ⟨12, 0xafa3af2241771170da0af09007806505504903e03502d02602001a01601100d009006⟩,
  ⟨16, 0x8c4727a616e510000c3d09df083e070e0626057004dd046303fd03a7035c031b02e202b00283025a0236021501f701db01c201ab01960182016f015e014e013f013101230117010b010000f500eb00e200d900d000c800c000b800b100aa00a4009e00980092008c00870082007d00780073006f006b00670062005f005b005700540050004d004a004700440041003e003b0038003600330031002e002c00290027002500230021001f001d001b001900170015001300120010000e000c000b000900080006000500030002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok38 : checkCodes 38 1 w38 = true := by decide +kernel
private theorem cover38 : Covered 38 38 := coveredOne (width_sound w38 ok38)
private def w39 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0xddc61⟩,
  ⟨13, 0x2bc8132043812c05a019⟩,
  ⟨12, 0xcd92a61650e70a507b05f04a03b02e02401c01500f009⟩,
  ⟨13, 0x180048e16187d430013407fc3621750a3047c1fe0e406682e815009904602000ea06b03101680a604c023010007603601880b4050025010807803401700a004801e00d005002000c003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok39 : checkCodes 39 1 w39 = true := by decide +kernel
private theorem cover39 : Covered 39 39 := coveredOne (width_sound w39 ok39)
private def w40 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x12d⟩,
  ⟨11, 0xc6a3102a028⟩,
  ⟨11, 0x2d198d1a821c2e8420600880b80f⟩,
  ⟨12, 0x8483b82551aa1441020d30af09407e06d05e05104703d03502e02802201d01801401000c009006⟩,
  ⟨16, 0xac5d30c61c3213b90f1b0c320a3208bd07a006c0060b057604f9048e043303e3039d035f032702f602c902a1027c025a023b021f020401ec01d501c001ac0199018801780168015a014c013f01330127011c0111010700fe00f400ec00e300db00d400cc00c500be00b800b100ab00a500a0009a00950090008b00860082007d007900750070006d006900650061005e005a005700540051004e004b004800450042003f003d003a0038003500330030002e002c002a0028002500230021001f001e001c001a00180016001400130011000f000e000c000b000900080006000500030002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok40 : checkCodes 40 1 w40 = true := by decide +kernel
private theorem cover40 : Covered 40 40 := coveredOne (width_sound w40 ok40)
private def w41 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xda46⟩,
  ⟨11, 0x19109d89b0ba0ec13016⟩,
  ⟨11, 0x7205205fc820bf1261d02e84b07a0c81402003204c07009⟩,
  ⟨14, 0x3e7138987d8156c4070ccc2a308e81ea06ac179054012d043c0f603800cc02ec0ac0278092021c07d01cc06b018c05c015404f012404300f803a00d403100b40290094022007c01c0064016004c011003800c00280080014003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok41 : checkCodes 41 1 w41 = true := by decide +kernel
private theorem cover41 : Covered 41 41 := coveredOne (width_sound w41 ok41)
private def w42 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0x93⟩,
  ⟨12, 0xba610e077040022⟩,
  ⟨13, 0x99109c026a0c20430188092037014807802a00d⟩,
  ⟨13, 0x2a086151bb097838a16409083c41980ae04b820c0e606502c813808a03d01b00bc05202400f806c02e0130078030012005⟩,
  ⟨19, 0x13d2682713828020357e0500807f680d310167802708044e007b000dde0193802e300551009d6012480222003fe0078000e1c01aa80326005f800b54015900291004e400958011d8022300418007d800f1001cf0037a006b000ce0018d002fc005c000b1801570029600500009a8012a002400045c008700105001fa003d40076800e5001bc0035c0068000ca00188002f8005c000b20015a0029c00510009d001300024c00478008a0010c00208003f0007a000ec001c800378006b000ce0019000308005e000b40015c002a000510009c001300024800460008800104001f8003c00074000dc001a8003300062000b800160002a00050000980012000220004000078000e8001b000320005c000b00014000240004400078000d00018000280004800070000c00010000180002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok42 : checkCodes 42 1 w42 = true := by decide +kernel
private theorem cover42 : Covered 42 42 := coveredOne (width_sound w42 ok42)
private def w43 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x2d0⟩,
  ⟨9, 0x6e4fe37⟩,
  ⟨10, 0xde1302a06a1203108414⟩,
  ⟨14, 0xc4544af096418404580d3029808601b805b013003f00d002c009001d005c0120034008⟩,
  ⟨15, 0x4bb52260263034484ed07d80cf415f025d042207500d1017802a804d408d810301dc037006580bc015e028c04b808d010601ec039006b00c8017402b80510098011c021003d007200d4018802d005400980118020003a006800c001500260040007000c0012001c0028003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok43 : checkCodes 43 1 w43 = true := by decide +kernel
private theorem cover43 : Covered 43 43 := coveredOne (width_sound w43 ok43)
private def w44 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x38863⟩,
  ⟨12, 0xab714909805703401e⟩,
  ⟨16, 0xa24b036c019e010200b300840064004d003c002f0024001b0013000d⟩,
  ⟨14, 0xd6408ce12b031e09381ce05dc13804200e303140ad026008701e006b017c055013004400f403600c002b009802100740190054012003800b0020005⟩,
  ⟨16, 0xfcaf47a1297a1d11164c12090f1a0cf70b560a0e0905082a077306d7065005db0575051a04c90480043f040303cd039c036e0345031e02fa02d902ba029d028202680250023a0224021001fd01eb01da01ca01ba01ab019d019001830177016b01600155014a01400137012e0125011c0114010c010400fc00f500ee00e700e100db00d400ce00c900c300be00b800b300ae00a900a400a0009b00970093008f008a00870083007f007b007800740071006d006a006700640061005e005b005800550052004f004d004a0048004500430040003e003c00390037003500330031002f002d002b00290027002500230021001f001e001c001a001800170015001300120010000f000d000c000a000900070006000400030002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok44 : checkCodes 44 1 w44 = true := by decide +kernel
private theorem cover44 : Covered 44 44 := coveredOne (width_sound w44 ok44)
private def w45 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xe6⟩,
  ⟨10, 0xd08c416c2e⟩,
  ⟨14, 0xd26c26104740ad01d005200ec02a0074012⟩,
  ⟨12, 0x83d37421d17c11e0e10b609607d06905904c04003702e02702101b01601100c008⟩,
  ⟨14, 0x2ae64184a001c8858011cc3b70cb02c209b422907c01c0065c174055413a048810d03e80e803640ca02f40b1029809c0248089020407901c806b019405f0164054013804a011404100f403900d403100b802a009c024008401e0070019005c0140048010003400b00240070014003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok45 : checkCodes 45 1 w45 = true := by decide +kernel
private theorem cover45 : Covered 45 45 := coveredOne (width_sound w45 ok45)
private def w46 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨16, 0xda54⟩,
  ⟨12, 0xc000c804b⟩,
  ⟨11, 0x1bb0b40b30d61141681b⟩,
  ⟨16, 0xd671042801fb013f00e000a7008100650051004100340029002100190012000c⟩,
  ⟨15, 0x20248a960b440f181660232039405fc0a3011901ec036006000ab0132022403e007000ca016c029004b008600f401b80310058009c011801f0036005c00a0011001c002c0040005⟩,
  ⟨17, 0x25c0655ac18d288b40357215a1091003e481b400c18056d8275411f4084003cf81c500d32062c02e6015d40a4e04e0024f81190085c03fc01e680e8c06f60356019980c4c05e802d8015e80a8c05160274012f80928046e022401098080803e401e200ea00718037001ab00cf8064c030e017c00b90059c02ba015400a580508027201310094804840232011200858041001fa00f60078003a801c800de006c0034c019c00c80061802f8017200b50058002b0014e00a3004f8026c012c009300478022c010e00840040001f400f200760039801c000da006a00338019000c2005e002d8016000ac00530028801380098004900238011000840040001f000ec00720037001a800cc0062002f0016800ac0052002700130009000440020000f8007400360019000c00058002a0013000900040001c000d0006000280012000700030001000060001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok46 : checkCodes 46 1 w46 = true := by decide +kernel
private theorem cover46 : Covered 46 46 := coveredOne (width_sound w46 ok46)
private def w47 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x3a488b⟩,
  ⟨11, 0x55a22020424028⟩,
  ⟨11, 0x14e0e910815c1ec2d8440640940d011⟩,
  ⟨12, 0xcad4a02be1e816e1200e90c10a208a07606605804c04203903102a02401e01901401000c008⟩,
  ⟨15, 0x363798b11b8425d039305b7097810181be030f057009c011a020103aa06b80c6816f02aa04f40940114020603c807200d6019202f805980a9013e025c047008700fe01e0039006c00cc018002d805600a201300240044008000f001c0035006200b80158028004a0088010001d0036006000b00130022003c006800b0012001c0028003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok47 : checkCodes 47 1 w47 = true := by decide +kernel
private theorem cover47 : Covered 47 47 := coveredOne (width_sound w47 ok47)
private def w48 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x187⟩,
  ⟨9, 0x5ad063d⟩,
  ⟨11, 0x9285b86307d0a80e813819⟩,
  ⟨14, 0x8ba846508f017104200c8027407e0198053011403800b80250078017004400b⟩,
  ⟨14, 0x9164a9918544340cb428608501c0060014e0494104039c0cf02ec0a9026408b01fc07401a40600160050012404300f403700c802d00a4025008401d0068016004c010003400a0020005⟩,
  ⟨20, 0x8732e085bb0449a02df40227201b7a016cf01376010f200efb00d6900c1f00b0c00a230095b008ae008160079000719006ae0064e005f7005a8005600051e004e1004a9004750044400417003ed003c6003a10037e0035e0033f0032200307002ec002d4002bc002a6002910027c00269002570024500234002240021400205001f7001e9001dc001cf001c3001b7001ab001a0001950018b00181001770016e001650015c001530014b001430013b001340012c001250011e00117001110010a00104000fe000f8000f2000ed000e7000e2000dc000d7000d2000cd000c9000c4000bf000bb000b6000b2000ae000aa000a6000a20009e0009a00097000930008f0008c0008800085000820007f0007b0007800075000720006f0006c000690006700064000610005f0005c00059000570005400052000500004d0004b00049000460004400042000400003e0003b0003900037000350003300031000300002e0002c0002a00028000260002500023000210001f0001e0001c0001b000190001700016000140001300011000100000e0000d0000b0000a000080000700006000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok48 : checkCodes 48 1 w48 = true := by decide +kernel
private theorem cover48 : Covered 48 48 := coveredOne (width_sound w48 ok48)
private def w49 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x2a865⟩,
  ⟨11, 0x35a15414c1841e023⟩,
  ⟨12, 0xe712da17c0f50ac08006104b03a02d022018010⟩,
  ⟨12, 0xf1658534a24b1bb15e11d0ee0c90ac09508107106305704c04303a03302c02602101c01701300f00b007⟩,
  ⟨16, 0x80491d3f10520b3a088006ce05a504ce042b03ab034302ee02a7026a0236020901e101be019f0183016a0153013e012b011a010900fb00ed00e000d400c900be00b500ab00a3009b0093008c0085007e00780072006c00670062005d00580053004f004b00470043003f003c003800350032002f002c0029002600230021001e001c001a0017001500130011000f000d000b0009000700050003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok49 : checkCodes 49 1 w49 = true := by decide +kernel
private theorem cover49 : Covered 49 49 := coveredOne (width_sound w49 ok49)
private def w50 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨8, 0xc8⟩,
  ⟨10, 0x99cc518834⟩,
  ⟨10, 0x34b58cd122c611183208c17⟩,
  ⟨12, 0xef043525a19512a0e60b709507b06605504803c03202a02201b01501000b⟩,
  ⟨13, 0x299897930511886ce2c312707d836617d0a884b421c0f306e032016e0a704c823410207703701940ba056027812008603d01c00cc05e02a013008c03e01c00c005402400f006802800e005⟩,
  ⟨17, 0xd2f71df508b0630cc12c00798832fc15ed099a844441eac0de9065b82ecc15a60a0f04b202334108a07cc03af81bf00d44064f0301816f40afa0541028481358094a0478022681094080003dc01dd80e6c06fa036001a280cac062402fb017280b3c057602a7014a00a0804e2026001280090004620223010a8082003f601ee00f10075c039601c000db006b00344019800c78061402fa017400b60059002b8015400a600514027c01370098004a80246011d008b80444021601050080003e801ea00ef00750039401c000dc006b80348019c00c9006280304017a00b9005a002c4015a00a9005280288013c009a004b802500120008d00450021c01060080003e801e800f000750039001bc00d8006a00338019000c4005f002e8016800b00056002980144009e004c002500120008c0044002100100007c003c001d000e0006c00340019000c0005c002c0015800a4004e00250012000880040001f000e8007000340018000b800540028001200088003c001c000d0005800280010000700030001000060001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok50 : checkCodes 50 1 w50 = true := by decide +kernel
private theorem cover50 : Covered 50 50 := coveredOne (width_sound w50 ok50)
private def w51 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x32a⟩,
  ⟨10, 0x3a22fc50⟩,
  ⟨11, 0x1950c28c60f213c19820⟩,
  ⟨15, 0x1b6f4219820402880390054808200cc014402000330050007c00b800f⟩,
  ⟨12, 0xdeb5e43a72991fd19614e1190ef0ce0b309d08a07a06c06005604c04403c03502f02902401f01a01601200e00b007⟩,
  ⟨15, 0x8e506d1885c0bf9128c1e24329056c097810c01df036006220b381498261046808300f481c9035806480bd816502a204f8096811e021e040407a00e801ba034c06480bf016c02b8053009e012e0240045008300fa01e0039006d00d0018c02f005a00ac0148027004a008c010801f803c007000d4019002f005a00a801380250044008000e801b0032005800a001200200038006000a0010001c0028003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok51 : checkCodes 51 1 w51 = true := by decide +kernel
private theorem cover51 : Covered 51 51 := coveredOne (width_sound w51 ok51)
private def w52 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0xaf489⟩,
  ⟨10, 0x3b24408a13c2d⟩,
  ⟨12, 0xc9228b1510d609506c05003c02c020015⟩,
  ⟨12, 0x8dc3d225c1aa1420fe0ce0aa08e07806605704a03f03602d02602001a01400f00a⟩,
  ⟨14, 0x27dc369481b16cc45b0dfc2e609d822007701a505e015104c411503f00e703500c302d00a6026408e020c07a01c4069018405a015004e012004200f403900d003000b00280090021007401a005c014004800f003000a001c005⟩,
  ⟨17, 0xf6e323130a2d8392f15fb88e903bd619be0b47850382410105d077b8371819800bdb05898298813860936045b021080fb00778038f81b340d04063c02fd816f80b0a0550028f813c00988049a0239811380854040901f480f2c075c039301bc00d7c068e0330018d00c1405e202dd016500ae0054e02960143009d804ce02580125008f4045e0223010b0082803fe01f300f40077803a601c900df806d8035a01a400cd806480314018200bd005c802d4016300ae00554029c014700a0804e80268012e00940048802380117008880430020e0101007e003dc01e400ee00748039001c000db006b8034c019e00cb00630030c017e00bb005b802cc016000ac0054802940144009e004d80260012a009100470022c0110008500410020000fa007a003b801d400e4006f0036801a800d0006500318018000bc005c002c8015c00aa00520028001380098004a002400118008800420020000f80078003a001c000d8006800320018800bc005a002b0015000a0004c00250011800840040001e000e8006c00340018000b800540028001200088003c001c000c0005800280010000700030001000060001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok52 : checkCodes 52 1 w52 = true := by decide +kernel
private theorem cover52 : Covered 52 52 := coveredOne (width_sound w52 ok52)
private def w53 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x12a⟩,
  ⟨13, 0xd21850c10e043⟩,
  ⟨11, 0xa546747008e0c010c1681d⟩,
  ⟨11, 0xb36a38cb91d1aa2944186a0ac1181c82e04a0700a80e⟩,
  ⟨15, 0x1dfd05a785c7079e0b3011781c502f2050008980ef01a202e40520092010601d4034805e00aa0130022003d006e00c401580260042007400c8015002200380050007⟩,
  ⟨16, 0xb0012835167b0f7f0bc3097007d906b205d205220495042003bf036c032402e602b002800255022e020c01ec01d001b6019e018801730160014f013e012f01210113010700fb00f000e500db00d100c800c000b800b000a900a1009b0094008e00880082007d00780073006e006900650060005c005800540050004c004900450042003f003c0039003600330030002d002b0028002600230021001f001c001a00180016001400120010000e000c000a0008000600050003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok53 : checkCodes 53 1 w53 = true := by decide +kernel
private theorem cover53 : Covered 53 53 := coveredOne (width_sound w53 ok53)
private def w54 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x1042⟩,
  ⟨9, 0x24869⟩,
  ⟨11, 0x2751591621ac21829⟩,
  ⟨11, 0x9fc8489e0d71381d42d04506a0a00e814⟩,
  ⟨13, 0x18c03150da04981b30a984441c20bc05002200ea06502c013008403901880a804601d00c004c01c00a⟩,
  ⟨14, 0xeb0d13627bc6e915004340dec2f50a3823d07ec1c506601710540133046810303bc0dd03340be02c40a5026408f021407c01d006d019405f01600520134047010803e00e403500c402d00a4026008801f00700190058014004400e0030009001c004⟩,
  ⟨20, 0xd87e80d6a606e43049f50378302c58024dd01f7f01b7601851015cb013bb012020108c00f4c00e3600d4300c6c00bad00b0200a68009dd0095e008ea008800081f007c50077100724006db00698006590061e005e6005b2005810055200526004fc004d5004af0048b00469004490042a0040c003f0003d5003bb003a20038a003730035c00347003330031f0030c002f9002e8002d6002c6002b6002a600297002890027a0026d0025f00253002460023a0022e00223002170020c00202001f8001ee001e4001da001d1001c8001bf001b6001ae001a60019e001960018e001870017f00178001710016a001630015d00156001500014a001440013e00138001320012d00127001220011d00117001120010d0010800104000ff000fa000f6000f1000ed000e8000e4000e0000dc000d8000d4000d0000cc000c8000c5000c1000bd000ba000b6000b3000af000ac000a9000a5000a20009f0009c000990009600093000900008d0008a0008700085000820007f0007c0007a000770007500072000700006d0006b000680006600064000610005f0005d0005b00058000560005400052000500004e0004c0004a00048000460004400042000400003e0003c0003a0003800037000350003300031000300002e0002c0002a0002900027000260002400022000210001f0001e0001c0001b000190001800016000150001300012000100000f0000e0000c0000b0000a000080000700006000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok54 : checkCodes 54 1 w54 = true := by decide +kernel
private theorem cover54 : Covered 54 54 := coveredOne (width_sound w54 ok54)
private def w55 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨12, 0xcef0ba⟩,
  ⟨10, 0x800c71a43a⟩,
  ⟨11, 0x4153423c8500700a00e81481b⟩,
  ⟨11, 0x34bb053c6554808c914220c3605a0960f81982a0440680a00e⟩,
  ⟨13, 0x30b88f92b20f2c5c82500f406702c213208683b81a60bd055026411407d03881980ba054026011407c03801980b4050024010006c0300140088034014007⟩,
  ⟨16, 0xcc502eb61a2412090db40b01092907d306cf0603055e04d70466040503b3036b032b02f402c20295026d02490227020901ed01d401bc01a60192017f016d015c014d013e013001230117010b010000f600ec00e200d900d100c900c100b900b200ab00a5009e00980092008d00870082007d00780073006f006a00660062005e005a00560053004f004c004800450042003f003c0039003600330031002e002c00290027002400220020001e001b00190017001500130011000f000e000c000a0008000600050003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok55 : checkCodes 55 1 w55 = true := by decide +kernel
private theorem cover55 : Covered 55 55 := coveredOne (width_sound w55 ok55)
private def w56 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1dd⟩,
  ⟨10, 0x2682ec55⟩,
  ⟨11, 0x15d4cb0d710a1601d025⟩,
  ⟨12, 0xb8d32f1c01280d50a007c06104d03d03002501b012⟩,
  ⟨18, 0xb5b6009ac012d40309008cc01b200570011e003c000cc002bc0098002100073001940059001380044000f00034000b4002700084001c0005c0012000380009⟩,
  ⟨14, 0x35e54a00b061f185f613343ff0da02f40a6024e08441dd06c418c05ac14d04d011d04200f603940d5031c0bb02bc0a40264090021c07f01dc07001a40630170057014404c011c04300f803a00d803200b802b009c024008401e006c0180058013004000e0030009001c004⟩,
  ⟨18, 0xa622cbcf91b7044d230ed6430260a1c822d407a301b2d061d016360515012ba04564102603c600e29035500c9602fa40b4d02afc0a3d027180958023c80894020f407eb01e7c075801c5406d601a680662018b805fc01730059f015d0054c0149405000137004bb01268047b01178044101098040b00fc803da00f0803ac00e58038100db4035900d18033400c88031100c0002f000b8002d100b0802b400a98029800a2c027e009c8026600968024e0090c0238008b4022300864020f0081401fc007cc01ea0078401d80074001c7006fc01b7006c001a800684019900648018b00614017e005dc0171005ac01640057801580054c014d0051c0142004f00137004c8012c0049c012200474011900450010f0042c01060040800fd003e400f5003c400ed003a000e50038400dd0036400d50034800ce0032800c70030c00c0002f000b9002d800b3002bc00ac002a400a60028c00a000274009a0025c009400248008f0023000890021c008400208007f001f0007a001dc0075001cc0070001b8006c001a4006700194006200180005e00170005a0016000560015000520013c004d00130004a00120004600110004200100003e000f0003b000e40037000d40034000c80030000bc002d000ac002a000a000260009400230008800200007c001d00070001a0006400170005800140004c001200040000f00038000c0002c00090002000070001400040000c0001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok56 : checkCodes 56 1 w56 = true := by decide +kernel
private theorem cover56 : Covered 56 56 := coveredOne (width_sound w56 ok56)
private def w57 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x3c888⟩,
  ⟨10, 0x2f44409215c33⟩,
  ⟨14, 0x27eb0d2019603f00ae01f805d01180340094019⟩,
  ⟨16, 0xce8906d6035402210187012a00eb00bf009d0083006e005d004f00420038002f0027001f00190013000d⟩,
  ⟨14, 0xfcb4d3e1cfc4ea0eb02e7098420006d817c0534127041c0ec03500c002b809e024008301e006e019005c015004c011804000e803400bc02b0098022007801a005c013004000d0028006⟩,
  ⟨15, 0xdee2ab4cd2912e61d5c2fd850788a80f281ae8304057509f4124021a83e607400d8819502f905980a8c13f025c047a088010281ed03ac07000d6019a031005dc0b40159029604f809881260234043c08280fb01e403a407080d801a2032406100bb016802b805400a201380258048808c010e020803e807800e801c0036006800c8018002e005900aa0148027004b00900114021003f007800e401b8034006400bc016802a005000940118021003e007400d8019002e00540098011001e0034005800a001000180020003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok57 : checkCodes 57 1 w57 = true := by decide +kernel
private theorem cover57 : Covered 57 57 := coveredOne (width_sound w57 ok57)
private def w58 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x101⟩,
  ⟨11, 0xbbe4b445848⟩,
  ⟨11, 0xa706f87b09e0d812c1a022⟩,
  ⟨14, 0xb4584c2098418604580d1028808101a0054011003700b00220064011⟩,
  ⟨12, 0xe0e61d3d12b92161ab15f1270fb0d90bc0a509108007106505904f04603e03703002a02401f01a01601100d009⟩,
  ⟨14, 0x98791762cd082f199c53a11943c70d302e90a64257087c1ef07141a10600164052c134047c10c03ec0eb03740cf030c0b802b40a30268091022408101e807301b0066018005b01540500130047010c03f00ec03700cc02f00b00290098023008001d00680170054012004000e002c009001c004⟩,
  ⟨18, 0xbf384d9941f9a058df1119437810ba94282d08d001f5f070f419a705df415a50503c12ad045dc106403dbc0e93037340d1a031d80be102d5c0ad90299009f70264c093502374088b020f807f501ec4077101cd006fa01b1006900197c06300180c05d9016c005890159005400147804fd0137804bf012880486011ac0451010e004200102403f200f7003c700ecc039f00e2c037900d9c035500d10033400c90031400c1402f600ba002da00b3002bf00ac802a600a64028d00a080276009ac026000958024b009040237008b402240086c0211008240200007dc01ef0079c01df0075c01cf0072001c0006e401b2006ac01a400674019700640018a00610017d005dc0171005b0016600580015b0055401500052c014500500013b004d80131004b401280048c011f00468011600444010d0042401050040400fd003e000f5003c400ed003a400e50038800de0036800d70034c00d00033400c90031800c3002fc00bc002e400b6002cc00b0002b400aa0029c00a400284009e00270009900258009300244008e0023000890021c008400208007f001f4007a001e00076001cc0071001bc006c001a8006800198006400188005f00174005b00164005700154005300144004f00134004c001280048001180044001080040000fc003d000ec0039000e00036000d00033000c4002f000b8002c000ac00290009c002600090002300084002000078001d0006c001a0006000170005800140004c001100040000f00034000c0002c00090002000070001400040000c0001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok58 : checkCodes 58 1 w58 = true := by decide +kernel
private theorem cover58 : Covered 58 58 := coveredOne (width_sound w58 ok58)
private def w59 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x375⟩,
  ⟨11, 0x1e4c8506c⟩,
  ⟨10, 0xfd95b2f0741282e⟩,
  ⟨12, 0x8992b61851010b808906805003e02f022017⟩,
  ⟨14, 0x20fb19e437609341af053410b036c0b6026408201bc05f014804600f003300ac0240074018004800c⟩,
  ⟨16, 0xbc2811a3091106040473038002dc0266020d01c801910163013d011d010100e900d400c200b100a200950089007e0074006b0063005b0053004d00460041003b00360031002d002800240020001d001900160012000f000c00090006⟩,
  ⟨17, 0x10f001f0588b14300e1248075a0310814f80924040a81cec0d1005f202b901410094a0451020380f1407140355019200be005a002ab0144809a8049a0232010c8080403d601d700e1806c40340018f00c0005c402c6015600a5004f802640127008e8044c02140100007c003bc01ce00df006c00344019400c3005e802d8016000aa00528027c0134009500480022c010c0082003e801e400ea00710036801a400ca0062002f0016c00ae005400288013800960048002280108007e003d001d000dc006a00320018000b40056002900138009000440020000f0007000340018000b00050002400110007800340016000a00040001800080003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok59 : checkCodes 59 1 w59 = true := by decide +kernel
private theorem cover59 : Covered 59 59 := coveredOne (width_sound w59 ok59)
private def w60 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0xf54b2⟩,
  ⟨13, 0x1b0f0e383280de03f⟩,
  ⟨11, 0x4973a443c5987e0b61081781f⟩,
  ⟨11, 0x6b962c7b8ae10519828c4286d0b41281e8320500800c011⟩,
  ⟨13, 0x11ae3ab92246742780fd06842be12c082038c18e0b004e82300fa07003201680a004802000e406602d013808803a01900a804401a009⟩,
  ⟨15, 0xb44669f07ac0ab7105a1a4c2bc04aa08180e4019602da0528096411301fa03a606c40c9017702bc051c0998120021e03fc07800e301ac032805f80b50158028804d00920114020c03e007600de01a8032005f00b20154028004b008e010c01f803b007000d0018802d0054009c0120021003e007000c801700280048007800d001600240030004⟩,
  ⟨21, 0x52797c28f460a8760388d0153e4087e4038880182c80a8c804acc0218e00f34006f200331c017a500aff00522c02686012200088d8040c401eb800e9b006f58035240196800c2a005d5802cd40158e00a6000500002698012a2009010045b0021bc01058007ec003d8001ddc00e800070c0036d801aac00cfc006530031480180800bb8005b7002ca0015c800aa4005320028a0013dc009b6004c000253001230008e80045c002228010bc0083400405001f8000f7400794003b7001d2800e500070400372001b1000d48006860033400192800c5c00612002fc00177000b88005aa002c90015e800ac40054c0029a00148000a14004f40027000133000970004a600249001200008dc0045c002250010e8008500041800204000fe0007d0003da001e5000ef00075c003a0001c9000e10006ec0036a001ae000d40006840033600195000c7800624003060017e000bc0005cc002da00168000b1800574002b000153000a70005240028a001400009d8004dc002640012e00094800494002400011c0008c000450002200010c0008400041000200000fc0007c8003d4001e2000ee00075000398001c6000e00006e000364001aa000d20006780033000192000c5000610002fc00178000b90005b0002cc00162000ae000558002a00014a000a30005000027400136000980004a80024c001200008e000458002240010e00084000410001fc000fa0007b0003c8001d8000e800072000380001b4000d60006900033800194000c6000610002f800174000b6000590002b800154000a60005100027800134000980004a000240001180008800043000208000fc0007a0003c0001d0000e00006e00035000198000c8000600002f000168000ac00054000280001380009400048000220001080007c0003c0001c0000d80006800030000170000a80005000026000110000800003c0001a0000c000058000240001000007000028000100000600001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok60 : checkCodes 60 1 w60 = true := by decide +kernel
private theorem cover60 : Covered 60 60 := coveredOne (width_sound w60 ok60)
private def w61 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x170⟩,
  ⟨9, 0x7b5725a⟩,
  ⟨11, 0x12dccf8e41221842082a⟩,
  ⟨19, 0x2139e804e50049c005c00080800be00124001c8002d0004700070000ac001000016⟩,
  ⟨13, 0x10532ea8dcc4c81cc0b504981e80cd0578258102070030815409404001b80bc05002200e005802200c⟩,
  ⟨16, 0xd839143c0a6b06ed0522040b034f02c80263021401d401a00174014f0130011400fc00e700d400c300b400a6009a008e0084007a007100690061005a0053004d00470042003c00370033002e002a00260022001f001b001800150012000f000c00090006⟩,
  ⟨17, 0x26bc246fc13e706e1829e810dd07090302c1502094c042981e140db4064802e50157409fc04a9022f0106807ba03a601ba00d18063602f5016880ac005220274012c809000450021200fe807a403ae01c500da00694032a018700bc805b002c0015400a4804f802660129009000458021c0105007e803d401da00e6006f8036001a200cb0062002f8017000b30056802a00146009e004c80250011e008b00430020800fc007a003b001c800dc006b00338019000c0005d002d0015c00a6005000268012c00900045002100100007a003a001c000d4006600310017000b00054002800130008c0042001f000e8006c00320018000b00050002400100007800340016000900040001800080003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok61 : checkCodes 61 1 w61 = true := by decide +kernel
private theorem cover61 : Covered 61 61 := coveredOne (width_sound w61 ok61)
private def w62 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨12, 0xa70⟩,
  ⟨9, 0x31689⟩,
  ⟨10, 0x28a4449917838⟩,
  ⟨17, 0x5ce0c07d801d4008f80314011c00690027800ec0056001d⟩,
  ⟨12, 0x8b03c72551a413c0f70c70a308707105f05004303802e02501e017010⟩,
  ⟨13, 0x949a070a2c3a7168090c3c01950ae04bc2140eb06882e814e09604381e80dc06402d014809404201e00d406002a012808403801800a0040018008⟩,
  ⟨16, 0xd8eb23f813620d2909e607e40688058c04ce043903c1035f030d02c7028b0257022a020101dd01bd01a00186016e01580144013201210111010300f500e800dc00d100c700bd00b300aa00a2009a0093008c0085007e00780072006d00670062005d00580054004f004b004700430040003c003800350032002f002c0029002600230020001e001b0018001600140011000f000d000b000900060004⟩,
  ⟨18, 0xf9c9d1c622953874481662848b40f48434ae0b8fc292e0945821b707b881c7a0699c189a05c10159d05174133e048f01151041f00fb803c140e600371c0d39032d80c3b02f240b5d02be40a9a0290409ed0267409520242c08c70221c084a0203c07d801e88077001cfc071001b9006b901a40066801908061e017e805d8016e00598015e8055c014fc05240142404ef0135804be01298048f011e404640113c043a0109804130100003ee00f7003cb00ee803aa00e68038a00dec036c00d74034f00d04033400c98031a00c34030000bd002e800b7402d100b1802bb00ac402a600a70029200a20027e009d4026c0098c025a009440248009000237008bc02270087c02170084002080080401fa007cc01ec0079401de0075c01d10072801c4006f801b7006c401ab0069801a00066801940063c018900610017f005e40174005bc016a00594016000570015700548014e00524014400500013c004dc0133004bc012b0049c012300478011b0045c01130043c010b0041c01040040000fd003e400f6003c800ef003ac00e80039400e10037800db0036000d50034400ce0032c00c80031400c30030000bd002e800b7002d000b2002bc00ac002a400a70029000a20027c009d00268009800254009300240008e0022c00890021c0084002080080001f8007b001e40077001d40073001c4006f001b4006a001a0006600190006200180005e00174005b00164005700154005300144004f00138004c0012800480011c00450010c004100100003e000f0003b000e40037000d80034000cc0031000bc002e000b0002b000a400280009800250008c002200080001f00078001c0006c001900060001700054001400048001100040000e00034000c0002800090002000070001400040000c0001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok62 : checkCodes 62 1 w62 = true := by decide +kernel
private theorem cover62 : Covered 62 62 := coveredOne (width_sound w62 ok62)
private def w63 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x25680eb⟩,
  ⟨10, 0xead1f23c4e⟩,
  ⟨11, 0x9f6750848ac0ec14c1d026⟩,
  ⟨12, 0x9ed37720115c0fe0c209907a06204f04003302801e015⟩,
  ⟨17, 0xb3a082a000a5003560136007780300013c008500388018400a800498020400e20063002b801340086003b0019800b0004c0020000d000540020000c⟩,
  ⟨15, 0x2fad140416021e002d2047c07640c80158825a042807680d5018102bc0500092810d01f0039406a00c4016c02a404f0093011201fc03b806f00ce018002c8053009a0120021803e007200d0018002c00500094010801e0034005c00a0011001c00300048006⟩,
  ⟨16, 0xa6c1403227871c6f162112110f3a0d210b850a3e0935085907a00703067a0604059b053f04ec04a2045f042203ea03b70389035e0336031102ef02cf02b10295027a0262024a0234021f020c01f901e701d601c601b701a9019b018d018001740168015d01520148013e0134012b0122011a01110109010100fa00f300ec00e500de00d800d200cc00c600c000ba00b500b000ab00a600a1009c00980093008f008b00870083007f007b007700730070006c006900660062005f005c0059005600530050004d004a0048004500420040003d003b0039003600340032002f002d002b00290027002500230021001f001d001b001900170015001400120010000e000d000b00090008000600040003⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok63 : checkCodes 63 1 w63 = true := by decide +kernel
private theorem cover63 : Covered 63 63 := coveredOne (width_sound w63 ok63)
private def w64 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x22e⟩,
  ⟨10, 0x3d03ec70⟩,
  ⟨10, 0xd8d5c3147c14433⟩,
  ⟨12, 0xe1a3591c91290d209c07705b04603602801b⟩,
  ⟨12, 0x9fb4592b21e71701220eb0c20a208907406305404803d03302b02301c01600f⟩,
  ⟨19, 0xce534043b0042700569007ec00c5c014100218003900062800ac0012f0021a003c4006c000c30016000280004880084000f0001b400320005b000a60012c00220003e00070000c8001680028000460007c000d800170002600040000600008⟩,
  ⟨16, 0xf6b328ed16130f000b4b090307770659058104d8045003e00383033302ef02b402800252022a020501e401c601ab0192017c016701530142013101210113010500f900ed00e100d700cd00c300ba00b200aa00a2009b0094008d00870080007b00750070006a00650061005c00580053004f004b004700440040003d0039003600330030002d002a002700240022001f001d001a0018001500130011000f000d000a000800060004⟩,
  ⟨19, 0x2375494308177a02109032e3852a808b080efb01a4e82edd0546e0998811960207003c2a070240d1e018a502e74057d00a67013c4025a2047cc08940106c01f7e03c78074480dfd01af603404064780c240177c02d7c058280aaf014bc0284404e400983012820240404628088b010a80207c03f6807bc00f1a01d80039a8070c00dc801af4034c0067400ca2018c00307805f000ba4016d002cc0057c00ac20151c029700516009fc0139c0268004ba0094a01240023e00468008aa0110c02180041f0081a00ff001f6003dc0079800ef401d68039f0072000e0801ba80367006b400d3401a0003340065000c70018800305005f400bbc0172002d90059e00b14015d802b10054e00a78014a8028c00506009e8013880269004c00096001280024800480008e0011880229004440086c010a0020d0040c007fc00fc001f2003d60079400ef801d8003a40073000e3001c000376006d400d7801aa003480067c00cd001940031e0062800c280180002f6005d800b90016d002d00059000af8015b002ac0054800a6801490028a00504009e8013900268004c40096801290024a00484008e8011a0022c0044800878010b00210004100080800fd001f4003dc0079800f0001da003a80073000e3001c000374006d000d7001a8003440067000cb00192003180061800c00017a002ec005c000b500166002c00057000ab00150002980051800a10013e00270004d000970012a0024c00480008e00118002240043800850010600204003f0007c000f4001e0003b00074000e4001c000370006c000d4001a0003300064000c400180002f0005c000b400164002b80055000a60014400280004e00098001280024800470008a001100021000400007e000f4001d8003a00070000dc001a8003300064000c000178002d00058000a80014800270004c00090001180021000400007c000e8001c0003400064000c000160002a00050000900011000200003800068000c00014000240004000070000a00010000180001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok64 : checkCodes 64 1 w64 = true := by decide +kernel
private theorem cover64 : Covered 64 64 := coveredOne (width_sound w64 ok64)
private def w65 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0xa04ae⟩,
  ⟨11, 0x7b83483303b045⟩,
  ⟨11, 0x4cc3ee49c6288b0ca1281a824⟩,
  ⟨13, 0x1b3b2930adc38e14807d031013c080034815c08e03a0178094038014⟩,
  ⟨13, 0x2ac07a82468cb84ce1e80c785382380f406a02e814609004001c40ca059027811807c03701800a404801e00c805002000b⟩,
  ⟨14, 0xc1891ef2b747b717c04cb0ff83680bd0298093821107741b1062c16a0530132046c10703d00e3034c0c502e00ac0284097023408401f007401b4066017c059014c04e012004300fc03a00d803200b802a009c023008001d00640160050011003800b0024006⟩,
  ⟨17, 0x18fff2ddb8cdf047461b290af08491c1f520dad060f02b7013a808f6041d01e600e1606900311017040ad4051b026a0124c08b0042201f800f04072c036e01a480c9c060c02e8016580ac0052e027f013400948047c022a010c0081803ea01e500eb0071c037201ac00cf80648030e017b00b80059402b6015100a4004f8026c012d009280474022a010d0083003fc01f000f100758039001bc00d8006900334018e00c2005e802e0016600ae0054802900140009b004b8024c011e008b00438020c00fe007c003c001d400e2006e00358019c00c80061002f0016c00b00055002980140009a004a00240011400860040001f000f000720037001a800c80060002e0016000a8005000260012000880040001e000e0006800300017000a8004c002200100007000300016000900038001800080002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok65 : checkCodes 65 1 w65 = true := by decide +kernel
private theorem cover65 : Covered 65 65 := coveredOne (width_sound w65 ok65)
private def w66 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x13c⟩,
  ⟨13, 0xa6d06b4172060⟩,
  ⟨11, 0x1098d20f01361a42402f⟩,
  ⟨11, 0x7355c86e0968dc14e208330510800c41281a⟩,
  ⟨12, 0xa324b72fc2221a114b10e0e10bd0a108a07706605804c04203803002802101b01500f⟩,
  ⟨14, 0x3969396c80c160c4250d282b4091c1f406cc17e054c12f04400f503780ca02e00a8026408d020407601b0063016c0530130046010003a00d002f00ac026008801e0068016004c00f0030008⟩,
  ⟨16, 0x8497270a16ae0fe10c2709cc082e06ff0618056204ce045503ef0399034e030d02d402a10274024c0228020701e801cd01b4019c018701730160014f013f013001220114010800fc00f100e600dc00d300c900c100b900b100a900a2009b0095008e00880083007d00780072006d006900640060005b00570053004f004b004800440041003d003a003700340031002e002b0029002600230021001e001c00190017001500130011000e000c000a000800060004⟩,
  ⟨21, 0x78bb303c0680f713052ff81f3300c7b8053240239400f89406e3c0317d0167080a42004b8a022fa010468079b80391c01ae400cb300603802dae015bc00a5d004f34025e601229008b78043080204000f8a0077e8039e401bfa00d880068d0032c8018a000bf3005cd002d18015ec00aaa00530802870013b40099b004af002490011d8008b60044180214801044007f4003e4001e7400ee80074d00393001c0400dba006bb0034c8019e000cb20063a0030e80180000bc8005c9002d700165400af800563002a60014d400a3c005080027980137800994004b600251801240008fc0046c0022d00112400870004280020c001020007f2003ea001ed800f340077c003b1001d1800e58007120037c001b8000d8c006ae0034b001a0000cd4006520031e0018a000c24005fe002f500175000b84005ae002cd00162000aec00564002a900150000a600051e002870013f8009d8004dc002670012f80095c004a000248001208008e8004660022c00112800878004300021100105800810003fc001f8000f90007b0003cc001e0000ed0007500039e001c9000e20006f800372001b4000d70006a4003480019f000cd000654003200018b000c3800608002fa00179000ba0005c0002d600167000b1800578002b400156000a90005380029400146000a10004f80027400136000998004bc0025600127000920004800023a001190008b0004480021e0010b0008400041400204000fe0007d8003e0001ea000f2000778003b0001d2000e600071800380001ba000da0006b800350001a2000cf000660003240018c000c4000608002f800178000b90005b8002d000164000af000568002a800150000a5000518002840013c0009c0004d00025c0012a0009300048800238001180008a0004400021800106000810003f8001f4000f6000790003b8001d4000e600071000378001b4000d60006900033800194000c80006200030000178000b80005a0002c80015c000aa00053000290001400009c0004c000258001240008e0004600022000108000820003f0001f0000f000074000390001b8000d80006800033000188000c00005c0002d000158000a80005000027000128000900004400021000100000780003a0001c0000d0000640002e000160000a80004c0002400011000078000380001a0000c000050000240001000007000028000100000600001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok66 : checkCodes 66 1 w66 = true := by decide +kernel
private theorem cover66 : Covered 66 66 := coveredOne (width_sound w66 ok66)
private def w67 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x3b6⟩,
  ⟨13, 0x419c2ba08b⟩,
  ⟨13, 0x29c624808902800c803e⟩,
  ⟨11, 0x230a0627c3684f0750b010818821⟩,
  ⟨11, 0x3bbb8d48266c9b8f518a2844306f0ba1382083605808c0d813⟩,
  ⟨14, 0x39152c8c6041030300096c1ea066415b04ac10403900c902c809f023807f01c4066016c052012404100e803300b4027008801d0060014003c00b⟩,
  ⟨17, 0x4fcac3b7c0f5e052081e880c1404f7021900e78065402cd014000904041601dd00da0064402e40157009f004a00226010100780038401a600c6005d002b80148009a004880224010000790039001ac00ca005e002c8014c009c0049002200100007800370019800c000580028001280088003e001c000c800580026001000070002c00100006⟩,
  ⟨17, 0x70f24cf443a34142687aec318a14b308df83e041b7c0c530594028b812b208a2040181de00dfa068f0316017500b06053a027b812e80902044d020e00fbc078a039e01bc80d5c066e0318017d80b80058e02ae014b80a0404d802580122808cc044402110101007c803c801d600e4006ec035e01a300cb806300302017700b68058c02b4015000a4004fc026e012f00938047c0230011100850040c01fa00f60078003a801c800de006c8034c019c00c90062002fc017400b50058802b0015000a3004f8026c012e009300478022c011000840040001f400f200760039801c000d8006900330018c00c0005d002d8016000aa00520028001340096004800230010c0082003e001e000e8007000350019800c4005e002d0015800a4004e0025001180084003e001d000e0006800300016000a8004c002200100007000300016000900038001800080002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok67 : checkCodes 67 1 w67 = true := by decide +kernel
private theorem cover67 : Covered 67 67 := coveredOne (width_sound w67 ok67)
private def w68 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x2788de⟩,
  ⟨10, 0xb5d1625054⟩,
  ⟨11, 0x9487888c8b91021702082b⟩,
  ⟨13, 0x726c9c02880d204b01c40b004601c00b404901d00b8046019⟩,
  ⟨15, 0x304b098c09b60cb812881cb02e004bc07f00d801720280045807900d201700280046007a00d00168026003e006800a000e⟩,
  ⟨13, 0x3682bf23c495c086e36916c09b04321d70d005cc29a12d08883e01c60d005f02bc14209404481f80ea06c031816c0a804e023810407803701900b40520240100074032015009003c016008⟩,
  ⟨15, 0x915e85bcac70fd118de28d445007730d12173c29b84b9089c0fcc1d2035f06440bb015d829004d20914112020603d607480dd01a4032005f40b6015b029604f40978122022c042807f80f401d4038406c00cf018e02fc05b80b00152028804e009601200228042807f00f401d4038006c00ce018c02f805b00ae014c027804c00900114020803e007600e001a8032005e00b40150027004a0088010001d0036006400b801400240040007000c001400200030004⟩,
  ⟨19, 0xb4d0266ff077d08a8aa103ea1a6582c6a84c9b086940efd41b048312605a1c0a6481349023f50435407e8c0eea01c350357c065ac0c1a8171b02c2e054a00a258137e0257e0483808b4010cd0207603ec8079880eb701c880375c06b800d0e0196203160060200bb3016ce02c74056b80a93014a60285404ec809a0012d2024d00480808d001140021c804230081b00fe401f2803d20077e00eb401cdc038a006f300da601ad0034b0067800cb60190003120060a00be00175c02df805a700b20015e402b18054d00a70014900288004fc009d2013580262004b2009400123c023f0046e008bc01138021f0042f00840010480202003f6007d000f6801e6803c00076600e9c01cd8038f0070600ddc01b600361006ac00d2c01a0003360065600c84018b8030d0060800be80178802e8005bc00b580166802c40057800acc0155802a30053600a4c014580283004f8009d0013680266004be0096001288024a00486008f0011b0022f0045200888010e0021600420008280102001fe003f0007c800f6801e7003c40077000eb801d2003980071c00e1001bd00370006cc00d7001a9003480068000cd80196003240063400c48018400300005f000bb80173002de005ac00b380163002bc0056c00ab801530029e0052c00a38014300280004f0009c0013500262004b80095001270024600480008e801190022c0044c00878010c0021200418008180100001fa003e8007b800f4001e2003b80075800e8001ca00388006f800dd001b40035c006a000d20019e003300065000c70018a003080060000bd00176002e0005b000b300162002b80056000aa0014e002940051800a00013c00270004d000970012a0024c00488008f0011a0022c004400086001080020800400007e000f8001e8003c00076000e8001c800380006f000da001ac003480067000ca0018c003100060000bc00170002d00059000ae00154002a00052000a00013800268004b0009200120002300045000860010400200003e0007a000ec001d000380006e000d4001a0003200062000bc00170002c00056000a40014000260004a000900011000210003e00078000e8001b0003400064000b800160002a0004c0009000110001e0003800068000c00014000240004000060000a00010000180001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok68 : checkCodes 68 1 w68 = true := by decide +kernel
private theorem cover68 : Covered 68 68 := coveredOne (width_sound w68 ok68)
private def w69 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1b5⟩,
  ⟨10, 0x2c23c875⟩,
  ⟨16, 0xcd980303015c00cd008400580038⟩,
  ⟨13, 0xa448f9c40c14d07582b810806602780f005a01f⟩,
  ⟨12, 0xa4a4762c11f11771270ef0c50a408a07506305404703c03202902101a012⟩,
  ⟨18, 0x92c5c0f6d01e7804f700e8402d40092801e8006780164004d80111003c400d70030000ac0026c008b001f800720019c005d00150004b00110003d000d80030000ac002500080001c0005c00130003c000a⟩,
  ⟨14, 0x304752dcd0c25c875b17f4506113c3c20d442f60aa826a08cc20407681b60658179057c14704c811f04340fc03b40df03480c602ec0b1029c09d025408d021407d01d807001a80640178059014c04e0128045010403d00e403500c402e00a80270090021007801b0060015004c010003400b0020006⟩,
  ⟨16, 0xf06b5cad3923292920141a391622131d10cb0ef40d760c3a0b300a4d098808dd084707c1074a06df067f062705d7058e054b050d04d3049e046d043f041303eb03c503a10380036003420326030b02f102d902c202ac02970283026f025d024b023b022a021b020c01fd01f001e201d501c901bd01b101a6019b01910187017d0173016a016101590150014801400138013101290122011b0115010e0108010100fb00f500ef00ea00e400df00da00d400cf00ca00c600c100bc00b800b300af00ab00a700a3009f009b00970093008f008c008800850081007e007b007800740071006e006b0068006500620060005d005a0058005500520050004d004b0048004600440041003f003d003b00380036003400320030002e002c002a00280026002400220021001f001d001b001900180016001400130011000f000e000c000a00090007000600040002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok69 : checkCodes 69 1 w69 = true := by decide +kernel
private theorem cover69 : Covered 69 69 := coveredOne (width_sound w69 ok69)
private def w70 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨12, 0x890⟩,
  ⟨9, 0x3f8ad⟩,
  ⟨11, 0x4e63183403e04a⟩,
  ⟨11, 0x4c94224f06a8970de1441d828⟩,
  ⟨12, 0x8f93b62401901290e60b709407906305104203602b021017⟩,
  ⟨13, 0xf75221899e34813907b032014c08c83c41a00b504f022c0f406c02f815009404101c80c405402400f006002600e⟩,
  ⟨14, 0xf4f517028046ee15044320de02f00a2023607d01be0640169052012b04440fb039c0d403100b502a009c024008601f007301ac0630170055013c049010c03e00e403400bc02b009c023007c01c0060015004400e002c008⟩,
  ⟨16, 0x851a2def1b8c13900f190c400a4508d107b506d4061d05870508049c043f03ee03a60367032f02fc02cf02a50280025d023d0220020501ec01d501bf01ab019801860175016501560148013b012e01220117010c010100f800ee00e500dc00d400cc00c500bd00b600af00a900a3009d00970091008c00860081007c00780073006f006a00660062005e005a00560053004f004c004800450042003f003c0039003600330031002e002b0029002600240021001f001d001b00180016001400120010000e000c000a000800060004⟩,
  ⟨19, 0x32c489cec921a722f6184907076b00c7be1589025d704371079940dd38195a82ecb056d80a1f812f5023a30433607f240f1201ca703698068380c75017de02dcc057fc0a95014620275004be8092b011bc0225604288081080fa701e6603b14072e80df901b3403500067480c970189002ff005d980b6e0165602bac055680a71014700280404e600998012ce024dc0484008db0116002218042e808350101e01fa803e3007a300f0201d80039f8072000e0401b900363806ab00d1e019d4032d8064100c500184002fc005e100b96016d402cf8058a00aec0158402a70053a00a4e014540281804f1009c00133c025f004ae0093c01238023f8046f008c2011480222004360085001068020680400007e600f9c01ed003ce0078400ed801d58039f0072800e2401bf00374006d200d7c01aa8034b0068200cdc0196803240063600c48018480300005ee00bb80173002dd005aa00b340162802bd0056a00ab401530029e0052e00a40014400281004f4009cc013600266004be0096001290024b0048a008fc011c80233004580089c01108021b0042a0083c010500204003fe007e400fa001ee003d20079000ef801da003aa0074000e5801c600382006f000dc001b30035c006a800d2801a1003380066000ca0018f003160061c00c18017f002f6005dc00b90016f002d60059c00b18015f002b60056000aa001500029a0052400a2801420027c004ec009b8013400262004b40095001270024600480008e8011a0022e0044c00880010d002140041c008200101001fc003ec007c800f6001e6003c00076800ea001d0003940071000e0001ba00368006c000d5001a4003400066800cb00190003180061800c10017c002f0005d000b70016a002cc0058000ae00158002a40053800a50014600284004f0009c0013400260004b00094001240023c00468008b001120021c00428008300102001fc003e8007b000f4001e0003b00074000e4001c000370006c000d6001a4003380065000c60018800300005e000b80016c002c80057000ac001500029000510009e0013400260004a000900011c0022800440008400100001f8003d00078000e8001c800370006c000d000198003100060000bc00168002c00054000a40013800260004a0008c0011000200003e00078000e0001b0003400060000b80016000280004c0009000110001e0003800068000b00014000240004000060000a00010000180001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok70 : checkCodes 70 1 w70 = true := by decide +kernel
private theorem cover70 : Covered 70 70 := coveredOne (width_sound w70 ok70)
private def w71 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x2c7211f⟩,
  ⟨11, 0xd8061c5d865⟩,
  ⟨10, 0x3bb698fa2947113834⟩,
  ⟨12, 0x9f83741fc1560f80bc09207305b04703802a01e⟩,
  ⟨12, 0xd0555333f2481b815b11a0e90c30a608d07906805904d04103802f02701f018012⟩,
  ⟨13, 0x271c91f2ec90f86962aa11b878833e16a09f846c1fa0e306602e014e09704481f40e406702f015409c04601f80e406602e014809003e01b00b004801c00a⟩,
  ⟨15, 0x8abc67187d48b29113a1be82eb04ff08b20f5c1b6031505960a3012a822603f8075c0db019802fc05940a7813b0250045c08380f801d6037806900c7017802c805480a001300240044808200f601d0037006900c6017802c8054009e01280230042007c00e801b0033005e00b001480260046008000e801a002e00540090010001a002c0040005⟩,
  ⟨18, 0x8e90082e71264832fc09ba01f6206900168504ec4117803eb80e35033e40bed02c180a3e0263808f20219c07eb01dec071601ae406650185c05d00163805510146004e3012c8048301160042f0102403e500f0803a200e0c036600d28033000c5c02ff00ba002d200af402a900a580283009c80261009400241008c40223008540207007e801ed0078401d50072801bf006d001a90067c0195006300182005e40171005a00160005600150005200141004e80133004b0012500478011800448010c004180100003e800f5003bc00ea0039400e00036c00d60034400cc0032000c3002fc00ba002d800b2002b800aa0029800a200278009b0025c009300240008d0022400860020c007f001f00079001d80073001c0006d001a800670019400620017c005d00168005700154005200140004d0012c0049001180044001080040000f4003b000e40037000d40033000c4002f000b4002b000a4002700094002400088002000078001c0006c00190005c001600050001200044000f00038000c0002800090001c0006000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok71 : checkCodes 71 1 w71 = true := by decide +kernel
private theorem cover71 : Covered 71 71 := coveredOne (width_sound w71 ok71)
private def w72 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x27b⟩,
  ⟨11, 0x16cca088e⟩,
  ⟨12, 0x8c821c1130a706b043⟩,
  ⟨16, 0xd3a704a3022e015900ed00ac00810061004a00360026⟩,
  ⟨13, 0x280e570182881c2f812407402f0136080035816409403d01900a003e016⟩,
  ⟨13, 0x23347792518d3850e2050d50598262107072832416209d04581f00dc06202b813408a03d01a80b805002200e805c02400d⟩,
  ⟨16, 0xc72e18490cb8088306570503041d037802fc029a024c020c01d701a90182016001430129011100fc00ea00d900c900bb00ae00a20097008d0083007a0072006a0063005c00560050004a0045003f003b00360032002d002900250022001e001b001700140011000e000b0007⟩,
  ⟨16, 0xbc733792205916b111670e100bc30a1508cd07cb06fa064d05bd054204d8047c042b03e303a3036a0336030702dd02b60292027102520236021c020301ec01d701c301b0019e018d017d016e0160015201450139012d01220118010e010400fa00f200e900e100d900d100ca00c300bc00b500af00a900a3009d00980093008d00880083007f007a00760071006d006900650061005d005a00560053004f004c0049004600430040003d003a003700340032002f002d002a0028002500230021001e001c001a00180016001400120010000e000c000a000800060004⟩,
  ⟨22, 0x2abe150aa29c15e6503ae200b12a023754076270194b0058670139d00467a00ffc403a7e00d780031ea00b9ec02b7900a34802675009160022710082e401f280076e801c6a006cd401a180064400181b005cd801661005664014de0050bc01389004bb40125a00473c0114a00433401056003f9400f79003c4800eb000394800df800368800d5000340400cb50031b000c26002f8c00ba2002d8c00b27002bb400ab40029f800a4a00285c009e60026d80098800256c00930002418008dd0022d40088f0021a400845002088007ff001f78007bd001e740077e001d8000743001c980070a001bbc006d4001ae8006a0001a200066f001960006400018a8006130017f8005e800174c005bf0016ac005980016100057200157c0054d0014ec0052a001464005080013e0004e8001360004c80012e4004aa00126c0048d0011fc0047100118c004560011200043b0010bc0042200105800409000ff4003f2000f98003da000f3c003c4000ee4003ae000e9000399000e3c00385000dec00371000d9c0035e000d500034b000d0800339000cc000327000c7800316000c3400305000bf4002f5000bb4002e5000b74002d5000b38002c6000afc002b8000ac0002a9000a880029b000a500028d000a1c002800009e8002730009b4002660009800025a0009500024e000920002420008f0002360008c40022b00089400220000868002150008400020a000814002000007ec001f60007c4001ec00079c001e2000774001d800074c001cf000728001c6000704001bd0006e0001b40006bc001ab00069c001a20006780019a000658001920006380018a000618001820005f80017a0005d8001730005bc0016b00059c001640005800015c000564001550005480014e00052c00148000510001410004f40013a0004dc001340004c00012d0004a800127000490001210004780011b000460001150004480010f0004300010900041800103000400000fd0003ec000f80003d4000f20003c0000ed0003a8000e8000394000e3000380000dd00036c000d8000358000d3000344000ce000330000ca00031c000c5000308000c00002f8000bb0002e4000b70002d4000b20002c0000ae0002b0000a900029c000a500028c000a100027c0009d0002680009800025800094000248000900002380008c0002280008800021800084000208000810001fc0007d0001ec000790001dc000750001cc000720001c00006e0001b00006a0001a40006700019400063000188000600001780005d00016c0005900016000056000150000530001440004f0001380004c00012c0004900011c0004600011000043000104000400000f80003d0000ec0003a0000e0000370000d4000340000c8000310000bc0002e0000b40002b0000a80002800009c00026000090000230000880002000007c0001d0000700001b0000640001800005c00016000050000130000480001000003c0000e0000340000b00002800009000020000060000140000400000c00001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok72 : checkCodes 72 1 w72 = true := by decide +kernel
private theorem cover72 : Covered 72 72 := coveredOne (width_sound w72 ok72)
private def w73 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0xc90d7⟩,
  ⟨14, 0x354b09a41110264059⟩,
  ⟨11, 0x89e7a8930c511618c23830⟩,
  ⟨11, 0x3493123d8564810c713c1f8330520840d01401c⟩,
  ⟨12, 0xeb36043ae2981f718e14410d0e30c20a609007d06c05e05204703d03402c02501e017011⟩,
  ⟨13, 0x15f65211a589943b91820a104481da0cf05b828c12308303b41ae0c3059028812808803e01c80d005f02b814009204201e00d806202c013808803c01a00b004801c00a⟩,
  ⟨15, 0x4dac39c0463c64309ad0fb01a482d084e808aa0f7c1be032a05c60a981388242043207d00e981b5033406040b50155028404c00900111020403d407400dd01a4031c05e80b40156028c04d80940118021803f807900e601b4034006200ba016402a004f0096011c021803f007600e001a0031005c00ac01380240044007c00e0019002e0050009000f001a00280040005⟩,
  ⟨18, 0x27d8724990524e0e43c2b8d08c941d68064f4161304e60119703fc80e91035940c6302e0c0abe028400975023a8086d01ff0079401cd806df01a3c06460180405c20161c054f0147004eb012f40493011a804440107c03fd00f7403be00e80038400da4035000cdc032000c2402f400b7c02cc00ae402a600a540284009cc0264009500246008e0022a0087402100080c01f7007ac01e00075401ca0070001b6006b001a300664019000620017f005dc016f0059c015f005600150005240142004ec0135004b8012800488011b004580110004280104003fc00fa003d000ef003a800e50038000dc0035c00d30033800ca0031400c1002f400b9002d400b1002b400a90029800a200278009b0025c009400244008d002280087002100081001f8007b001e00075001c8006f001b000690019c006400184005f00170005a0015c005500148005000138004b00124004700114004300100003e000f0003a000e00036000d00032000c0002e000b0002a000a0002700094002300084001f00078001c0006800190005c001500050001200044000f00034000c0002800090001c0006000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok73 : checkCodes 73 1 w73 = true := by decide +kernel
private theorem cover73 : Covered 73 73 := coveredOne (width_sound w73 ok73)
private def w74 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x178⟩,
  ⟨10, 0x2453b479⟩,
  ⟨13, 0x41d058015c06a02300bc03e⟩,
  ⟨13, 0xc53114847416e08102fc12407102b810c064024⟩,
  ⟨15, 0xb97e1fa41fb829003b205a408f00e801800280043807200c001440220039005e009800f0015⟩,
  ⟨14, 0x3db6306068a11983440a4021606f817b051811c03e40dc030c0ae026c08b01f4070019005a0144048010003900c802c00980210070017004800d⟩,
  ⟨20, 0xfa51901edb00f3c009ff00760005cd004c0003ff0036f002ff002a50025c0021e001eb001be0019800176001580013e0012600111000fd000ec000dc000cd000c0000b3000a80009d000930008a0008100079000710006a000630005d00057000510004b00046000410003c00038000340002f0002b0002800024000200001d0001a0001700013000100000d0000a00007⟩,
  ⟨16, 0xa695398b228c189012fb0f6a0cf10b2009bc08a307bf0702066405dd0568050304aa045b041403d5039c03680339030e02e602c202a0028102630248022f0217020101ec01d801c501b401a30193018401760168015b014f01430138012d01230119010f010600fd00f500ed00e500dd00d600cf00c800c200bb00b500af00a900a4009e00990094008f008a00850081007d007800740070006c006800640061005d005a005600530050004c0049004600430040003e003b0038003500330030002e002b00290027002400220020001e001c00190017001500130011000f000d000b000a000800060004⟩,
  ⟨19, 0xfdae69093ca8438ecfa16d5c251f83e7e86bd60bd8a151ec26160455207f260eac01b3d032d105f320b304151b827f104bc60901c112a820c803eb8078340e6b01bb703558066cc0c65017f002e48059900ad781504028c604f28099c812b00245a046c4089d010c9020ba03fd807c980f3501db403a0c071800de001b2403520068000cbb018f2030e405fd80bbf0170a02d34058b00ae20155e029f8052700a1f013e40271804ce00972012940248c047e808d8011680224404370084d010580203403f7007cf00f6401e5403bc8075d00e8401ca00387006f500db801b1003568069600cfe019a403298063e00c52018540300805ed00bb40171c02da005a200b20015fc02b70055d00a98014f002960051c00a18013f40277004e0009a20130c025a804a70093401230023f80472008cc011640226804410086a010a4020e804120080e00fec01f8803e6007b600f4401e3003bc0076400ea001cf003950071600e0801bc80370006ce00d7801aa8034c0068800cec01998032b0064400c6801890030b0060600bec017a002ec005ca00b78016b002cf0059000b04015d002b40055a00a980150002990052600a30014300280004f4009d0013700268004c400970012b00250004960091401200023a0046a008bc011500225004400086c010a8021000416008180101001fd003f0007cc00f7001ea003ca0078000ee001d7003a60073c00e5001c600384006f400dc801b500362006b400d4801a5003400067400cc80195003220063400c48018500304005f800bd00177002e6005bc00b600168002ca0058400af0015b002ae0055000a88014d002940051c00a1801400027a004e8009b8013400262004b80095801280024a00488008f8011c00232004580089801100021a0042c0084001050020400400007e800fa001f0003d40079000f0001da003ac0074000e6001c600384006f000dc001b20035c006a000d2001a0003340065800c90018c003100061000bf0017a002ec005c800b700168002c80058000ae00158002a80053800a50014600284004f8009d0013600264004b80095001260024400478008d0011600224004380086001080020800400007e000f8001e8003c80077000ea001cc003880070000dc001b0003500069000ce00194003180062000c000178002e8005b000b400160002b00055000a60014400280004e0009a0012c0025000480008c0011400218004200080000fc001e8003c00074000e4001c000360006a000cc0019000300005e000b800160002b00052000a0001380025000480008c0010800200003e00074000e0001b0003200060000b80015000280004c0009000100001e0003800068000b00014000240004000060000a00010000180001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok74 : checkCodes 74 1 w74 = true := by decide +kernel
private theorem cover74 : Covered 74 74 := coveredOne (width_sound w74 ok74)
private def w75 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x3f3⟩,
  ⟨14, 0x281606d80ad⟩,
  ⟨10, 0x3c75f0d320850⟩,
  ⟨11, 0x4a6446538718a30f01642082d⟩,
  ⟨13, 0x87593a85801d80ac84201a00a804401c00b804b01e80c004a01b⟩,
  ⟨12, 0xece6724042dc22f1bd16d1311030de0c00a709208007006205604b04203903102a02301d017010⟩,
  ⟨18, 0x39007057780ad601c68053801058035500b2802620084401d100670016f00528012a0043800f60038000cd002f000ad0027c009200218007c001c8006900184005900144004b00110003e000e40033000b8002a00094002100074001900054001100038000a⟩,
  ⟨15, 0x21e71d2824d2357453788850e5618ac2b284c7088e0f741c1833605e80ae8143825a046208340f601ce036606680c1816e02b6052009b81280232042c07f00f201ce037006880c8017c02d805680a5013c025c0480089010601f403b807200d8019c031005d00b20150028004c00900110020003d007200d8019002f005800a401300230042007800d8019002c0050008800f001a00280040005⟩,
  ⟨17, 0x2a03481b028048e6dc5a0e24d90f9086ba82f58151b09828452c1fae0e9906c383260178c0b0c053282740129208ce042f81fe00f340744037a01aa80cc8062402f4016bc0af40549028d013b40986049c023b011480860041001f880f500770039d01c180dac06a6033c019380c4805fc02ea016c00b18056802a4014980a1004ea0266012c00928047a023001118085c0416020000fa807a803c001d500e580708037001af00d300674032a018d00c2805f402ea016d00b30057c02b0015100a500510027a01370098804ac024a011f008c80450021c01090082003f801f200f40078003ac01cc00e2006e8036401a800d0006600320018800c0005e002e0016800b00056802a4014c00a2004f8026c013000950048802380116008800428020800fe007c003c801d800e800710037001ac00d2006600320018400be005c002d0015c00aa00530028001380098004a00238011400860041001f800f400760039001b800d4006600310017800b40056002a0014000980048002200108007c003a001c000d00060002e00150009800480020000f0006800300014000900038001800080002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok75 : checkCodes 75 1 w75 = true := by decide +kernel
private theorem cover75 : Covered 75 75 := coveredOne (width_sound w75 ok75)
private def w76 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x2fd90d⟩,
  ⟨11, 0x8c05bc5e86a⟩,
  ⟨13, 0xf608da834e10305701e40aa039⟩,
  ⟨12, 0xca23f323917c1130d00a107f06504f03e02f022⟩,
  ⟨12, 0xb4650c32823e1b41591180e80c20a408c07806605804b04003502c02401c015⟩,
  ⟨13, 0x53552525c32120cc45222200e606302b012e08583b41a80be055826811607d038819c0ba054025811007803601800a804a01f00d805802200d⟩,
  ⟨21, 0x24ce2c0226f00881802cb4010820067f002aa0011f4007ba003600017e000aa8004ca0022c000fd00073c0035400189000b58005440027200124000880003f8001dc000df0006880031000170000ad0005180026400120000870003f8001e0000e00006a00031800174000ae0005200026800120000860003e0001d0000d8000640002e00015000098000460001f0000e0000640002c00013000080000340001400007⟩,
  ⟨15, 0xe3e8d21d0f818f6275840c06db8be014e4253c430879c0dea19982f5057e0a3e132823f843b07fa0f141c9036406720c4417602ca05560a341388257047e08a010981fe03d607640e381b7034e06600c5017d02e0058c0ab814c028204dc096812302340444084010001f003c007480e101b4035006680c7018202ec05a80af0154029004f809a012a02440460087010601fc03d807700e601bc035806700c8018002e805a00ac014c028004d0094011c0220041007e00f001c8037006800c8017802d005400a001300240042007c00e801b0032005c00a80130022003c006800b001200200030004⟩,
  ⟨20, 0x8d226283921768e107ca0cb600a55608b2f0781a0699005e1d054df04d3f046da0416a03cbb038a803514031e902f1602c8e02a45028330265102497023020218d0203401ef401dcb01cb601bb301ac0019dd019070183e01780016cc0162201581014e801457013cd01349012cb01253011e00117201109010a40104400fe700f8d00f3700ee500e9500e4800dfe00db700d7200d2f00cef00cb000c7400c3900c0100bca00b9400b6100b2f00afe00ace00aa000a7400a4800a1e009f5009cc009a50097f0095a0093600912008f0008ce008ad0088d0086e0084f0083100814007f7007db007c0007a50078b00771007580073f0072700710006f8006e2006cb006b6006a00068b00677006620064e0063b006280061500602005f0005de005cd005bc005ab0059a0058a0057a0056a0055a0054b0053c0052d0051e0051000502004f4004e6004d9004cc004be004b2004a5004980048c0048000474004680045c00451004450043a0042f004240041a0040f00405003fa003f0003e6003dc003d3003c9003bf003b6003ad003a40039a003920038900380003770036f003660035e003560034e003460033e003360032e003270031f00318003100030900302002fb002f4002ed002e6002df002d8002d1002cb002c4002be002b7002b1002ab002a40029e00298002920028c00286002800027b002750026f0026a002640025e00259002540024e00249002440023f00239002340022f0022a00225002200021b00217002120020d0020800204001ff001fb001f6001f2001ed001e9001e4001e0001dc001d7001d3001cf001cb001c7001c3001bf001ba001b7001b3001af001ab001a7001a30019f0019b0019800194001900018d0018900186001820017e0017b0017700174001710016d0016a0016600163001600015d001590015600153001500014d001490014600143001400013d0013a0013700134001310012e0012b001280012600123001200011d0011a0011800115001120010f0010d0010a001070010500102000ff000fd000fa000f8000f5000f3000f0000ee000eb000e9000e6000e4000e1000df000dd000da000d8000d6000d3000d1000cf000cc000ca000c8000c6000c3000c1000bf000bd000bb000b9000b6000b4000b2000b0000ae000ac000aa000a8000a6000a4000a2000a00009e0009c0009a00098000960009400092000900008e0008c0008a00089000870008500083000810007f0007e0007c0007a0007800076000750007300071000700006e0006c0006a0006900067000650006400062000600005f0005d0005b0005a0005800057000550005400052000500004f0004d0004c0004a000490004700046000440004300041000400003e0003d0003b0003a000380003700036000340003300031000300002f0002d0002c0002a00029000280002600025000240002200021000200001e0001d0001c0001a00019000180001700015000140001300011000100000f0000e0000c0000b0000a00009000080000600005000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok76 : checkCodes 76 1 w76 = true := by decide +kernel
private theorem cover76 : Covered 76 76 := coveredOne (width_sound w76 ok76)
private def w77 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1fa⟩,
  ⟨10, 0x3c14c091⟩,
  ⟨11, 0x2f61fd22a2b438849⟩,
  ⟨14, 0x3c3a12e824c05c00ff02e808c01a805100f002a⟩,
  ⟨12, 0x8653f127c1c415510c0d70b009107906405404503902e02301a⟩,
  ⟨12, 0xdb469643d31225f1e81931531210f90d90be0a709308207306605a05004603e03602e02802101b016010⟩,
  ⟨15, 0xcdc84fd856e075d0b08117c1cc03070534091410001c7033005bc0a6812f022803f407400d6018a02d8054009b0120021403d807200d4018802d0053009a011c020803b006c00c401600280048008000e0018002800440068009⟩,
  ⟨18, 0x8d85c347806ce0123e0368c0ad7023d4079b01a5c05cb014a004a2010cc03d400e0c033d00bfc02c800a60026d0091802220080801e50072801b1006680185005c4015f00538013e004bc01200044c0107003ec00f00039400db0034400c80030000b7002bc00a800284009a0024c008d0021c0081001ec0076001c0006b001980062001740059001540051001340049001140041000f8003a000dc0034000c4002e000ac002800094002200080001d0006c001800058001300044000f00030000a000200005⟩,
  ⟨18, 0xc56f0b5701984846cd0d84c2ba9092381f6506de81867057b013e2048b410ba03de80e64035c40c9902f640b2d02a480a0602618091102298084301f9c079301d1006fb01adc0676018e8060201734059a015ac053e0145004eb0131404a0011f8045c010f4041e0100803e600f2c03b200e64038200dac035500d00032c00c60030600bcc02e200b4402c000ac002a100a480284009d802680096c024e009040235008a8021e0084c0208007f801f3007a401df0075801cd0070c01bb006c801aa00684019900644018a00608017b005cc016c00598015f0056001520052c0145004fc0139004cc012d004a0012200474011700448010d004200103003f800f9003d400f0003b000e70038c00de0036800d60034800ce0032800c60030800be002ec00b7002cc00b0002b000a90029800a20027c009c00260009500248008f00230008900218008300200007e001ec0078001d40073001c0006d001ac006800198006300184005f00170005a0015c00550014c005100138004c001280048001180044001080040000f8003c000e80038000d80034000c80030000b8002d000ac00290009c002500090002200080001f00074001b0006800180005800150004c001200040000f00034000c0002800090001c0005000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok77 : checkCodes 77 1 w77 = true := by decide +kernel
private theorem cover77 : Covered 77 77 := coveredOne (width_sound w77 ok77)
private def w78 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x7b8⟩,
  ⟨10, 0x9c4d3⟩,
  ⟨12, 0xa6f22710e09e05e⟩,
  ⟨14, 0x2ed510101ef04c40d0025006b0134035⟩,
  ⟨12, 0x86339622f1841200de0af08c07105b04903a02c020⟩,
  ⟨12, 0xf536313c52a62011951491110e60c40a809107d06c05e05104603b03202a02201b014⟩,
  ⟨14, 0x9dc0ca01d785200f883170a2c2250758198059813d04680fd038c0cd02e40a8026408b01f807301a005f015804e011c04000e403300b4028008c01e0068015004400c⟩,
  ⟨17, 0x22c6221c308dd02f9c11c8070e02e8013b0087e03b801a600bd00554026b011a8081803ba01b900cc805f002c4014a009a80484021e00ff00778038401a800c8005e002c80150009e004a80234010a007e003b801c000d40063002f0016000a6004e0024801100080003c001b800cc0060002c0014000940044001f000d80060002a001300080003400140007⟩,
  ⟨17, 0x82229335859961f780c1584e4020c60e12062682ba4139208db040a01da80db0065902f4816180a5c04df024c0115c083803e601da80e1c06ba0336018900bc005a002b3014b809f404c8024d011b80888041c01fc00f500764039201ba00d5806740320018300bb005ac02be015400a500500026c012d00920046c0224010a0081003ec01e600ec00728037c01b000d2006600318018000ba005a802bc015400a500500026c012e0092004700224010a0081003e801e400ea00720037001a800ce006300300017400b40056002980140009a004a0024001140084003f001e800e8007000350019800c0005c002c00148009c004a002300108007c003a001a000c0005c002a001300088003c001a000b00048001c000c0004⟩,
  ⟨22, 0x3addc50ea8581e31c05137c0f475030f240a329022f1407a2e01b1e00617b0161e8050f8012a70045270101b003c4700e27c0355f00c9d402fd600b5dc02b4f00a55c0278800977c02456008ba80219800817401f3800789401d230070c401b4d0069d8019ab0063ac01835005e24016e5005924015b40054980149f005078013a2004cb0012ba004934011e50046000112000430c0106900404c00fc0003dc000f22003b6000e8f00392400e0500371000d8400351c00d0b00334400c9900318800c2d002fe800bc8002e5c00b67002ce400b0c002b8000ab6002a3000a640028f000a160027c0009cb00269c009840025880094000248000900002380008c2002290008860021a80084e0020c800817001ff4007e3001f24007b1001e6000780001da400752001cec00725001c3c006fa001b94006d0001af0006a8001a50006810019b80065c001924006380018980061400180c005f3001788005d2001708005b2001688005930016100057500159c005580015280053c0014b80052100144c005060013e4004ec001380004d300131c004bb0012bc004a30012600048c001204004760011ac004600011540044a001100004350010ac0042100105c0040d001010003fa000fc4003e7000f78003d5000f30003c3000ee8003b1000ea4003a0000e600038f000e1c0037f000ddc0036f000d9c0035f000d6000350000d2400341000ce800332000cac00324000c7400316000c3c00308000c04002fb000bd0002ee000b9c002e1000b68002d4000b38002c7000b04002bb000ad4002af000aa4002a3000a7800298000a480028d000a1c002820009f0002770009c40026c00099c00261000970002570009480024d000920002430008f8002390008d0002300008ac002260008880021d0008600021400083c0020b000818002020007f8001f90007d4001f10007b0001e8000790001e0000770001d8000750001d0000730001c8000710001c00006f0001b90006d4001b10006b4001aa000698001a200067c0019b000660001940006400018d0006280018600060c0017f0005f0001790005d4001720005bc0016c0005a0001650005880015f000570001590005540015200053c0014c0005240014600050c001400004f80013b0004e0001350004c80012f0004b00012a00049c001240004840011f0004700011900045c001140004440010f0004300010a00041c00105000408000ff0003f4000fa0003e0000f60003cc000f10003b8000ec0003a8000e7000394000e2000380000de000370000d900035c000d500034c000d0000338000cc000328000c8000314000c3000304000bf0002f4000bb0002e4000b70002d4000b20002c0000ae0002b0000aa0002a0000a6000290000a20002800009f0002740009b00026400097000254000930002440008f0002380008c000228000880002180008400020c000810001fc0007d0001f00007a0001e0000760001d4000730001c4000700001b80006c0001ac0006900019c00066000190000620001840005f0001740005c0001680005900015c00056000150000520001440004f0001380004c00012c000490001200004600011400043000108000410000fc0003e0000f00003b0000e4000380000d8000350000d0000320000c4000300000b80002d0000ac0002a0000a4000270000980002500008c000220000840001f0000780001d0000700001a0000640001800005800015000050000130000440001000003c0000e0000300000b00002800009000020000060000140000400000c00001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok78 : checkCodes 78 1 w78 = true := by decide +kernel
private theorem cover78 : Covered 78 78 := coveredOne (width_sound w78 ok78)
private def w79 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x2e2a154⟩,
  ⟨12, 0xcf41ff0ea07e⟩,
  ⟨12, 0x93529115d0db094065043⟩,
  ⟨13, 0xc2e92644c818b08b834013e07b0300128070028⟩,
  ⟨13, 0x4188b5434e12286bc2a010d06e02dc132081036817009a04001a80ac044019⟩,
  ⟨15, 0x108e860e067d08b20ce0142820c036805c809f011401e2035005e00a70128021003b006a00bc01500258042007400cc01600260040006800a800f⟩,
  ⟨14, 0x305a45a4a771d985ac12403cb0ce42ca09c822a07bc1bd064c16e053c132046810303bc0dd03340be02c40a4026408e021007b01c806a018c05b015404f012404300f803900d002f00ac027008c01f006c01700500100034009⟩,
  ⟨15, 0x6b104fba612c8ae8d7215da24ac3f006e20c3015d4277047c08360f1c1bf033e060a0b48152027b04ac08d010a81f803bc07140d78199030c05cc0b10152028604d4093811a021c040c07c00ed01c8036806880c9018202e405880aa0146027004b00900114021003f807a00e801c0035806600c4017402c805500a201340250046008600fc01e0039006a00c8017802c0054009c0120022003e007000d0018002a004c008800e001800280040005⟩,
  ⟨18, 0xdad40c9261c4c04e880effc30740a25022dc07a101b1c06174161a050d8129a044e0100403bd80e08034cc0c7402f200b2d02a7c0a1d0269809390235008760207c07cd01e08073b01be006b9019f806470184805e1016c405850156805320142c04e60130c04a20120804630111404290103803f400f6c03c300eac039500dfc036a00d58034300cc0031e00c3002fb00ba802da00b2c02bc00ab4029f00a440284009dc026a00974025100918023a008bc022400868020f0081401fc007c801e90077c01d70073801c5006f401b5006b401a5006740196006380187006000179005cc016c00594015f00564015300534014700504013b004d80130004ac012600480011b0045801110043001080040c00fe003e800f5003c400ed003a000e40038000dc0036000d40034000cc0032400c50030400be002e800b7002cc00b0002b000a90029800a30027c009c0026400960024c009000234008a00220008500208007f001f4007a001dc0075001c8006f001b4006a001a000660018c00610017c005c00168005800154005300144004f00134004b00124004700110004200100003e000f4003b000e40037000d40033000c4002f000b8002c000a800280009c00250008c002100080001e00074001b0006400180005800150004c001100040000e00034000b0002800080001c0005000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok79 : checkCodes 79 1 w79 = true := by decide +kernel
private theorem cover79 : Covered 79 79 := coveredOne (width_sound w79 ok79)
private def w80 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x2c5⟩,
  ⟨12, 0x80e18d0ae⟩,
  ⟨15, 0x2a2a032f02e2035c0440055⟩,
  ⟨14, 0xb47c47608b815d03c00ae0204060011c032⟩,
  ⟨14, 0x95606410d0421f061c12903a40bb026007c0198053011003600a801f⟩,
  ⟨13, 0x13253a0916c61824d0e905f027810b072031415409404101c40c605602581040700300140084034013⟩,
  ⟨15, 0x565b21a42484316049c07480bec140822503b806880b9014a0250042c07880db018e02d40530097011401fc03a006a00c20164028804a008600f001b00310058009c011001d00320054008000c⟩,
  ⟨15, 0x35069e3f22de30944a107700c5e15142498406072a0cdc17482a604da08ec10781e8038a06980c5017102b20510098811f021c03fc07880e301ae032c06000b60158028c04d80930116020c03e007600de01a4032005e00b20150027804a008c010401e8039006a00c8017002b004e0090010801e0036006000a8012001e00340050007⟩,
  ⟨18, 0x97ee465070daf4255f0711416ab04b801023038400c7102c8c0a11024b0086901f08073101ac80641017740584014cc04ea0129c046a010cc03ff00f4003a400dec035500cc8031000bc402d400ae0029e00a18026e009600243008c0021d0082c01f9007a401d90072801bc006b801a1006500188005f0017100598015c005480148004f80135004b40124004700114004300105003f400f6003c000e90038800dc0035800d00032800c5002fc00ba002d400b0002ac00a600284009d00260009400240008b0021c0083001fc007c001e00074001c4006d001a800660018c006000174005a0015c005400144004e0012c004800118004300100003e000ec0039000d80034000c8002f000b4002b000a4002600090002200080001e00070001a00060001600050001200040000f00034000b000240007000140004⟩,
  ⟨20, 0xad4f23167d1cc2b144290f9fa0cb440ab28093b9081df073d10687705f1a057410509304ad3045d20416d03d8903a12036f6034280319d02f4d02d2f02b3d02973027cb02642024d502381022430211a0200201efc01e0501d1b01c3f01b6e01aa8019ec0193a01890017ee01754016c101634015ad0152c014b001439013c701359012f00128a01228011ca0116f01117010c3010710102200fd500f8b00f4300efd00eba00e7900e3900dfb00dc000d8500d4d00d1600ce100cad00c7a00c4900c1900bea00bbc00b9000b6400b3a00b1000ae800ac100a9a00a7500a5000a2c00a09009e6009c5009a40098400964009450092700909008ec008d0008b4008980087e00863008490083000817007ff007e7007cf007b8007a20078b00775007600074b00736007210070d006fa006e6006d3006c0006ae0069c0068a0067800667006560064500634006240061400604005f4005e5005d6005c7005b8005aa0059b0058d0057f005710056400557005490053c0053000523005170050a004fe004f2004e6004db004cf004c4004b8004ad004a2004970048d00482004780046d00463004590044f004450043c00432004280041f004160040d00404003fb003f2003e9003e0003d8003cf003c7003be003b6003ae003a60039e003960038e003870037f003770037000369003610035a003530034c003450033e003370033000329003220031c003150030f0030800302002fc002f5002ef002e9002e3002dd002d7002d1002cb002c5002bf002ba002b4002ae002a9002a30029e00298002930028e00289002830027e00279002740026f0026a00265002600025b00256002510024c00248002430023e0023a00235002310022c00228002230021f0021a00216002120020e002090020500201001fd001f9001f5001f1001ec001e9001e5001e1001dd001d9001d5001d1001cd001ca001c6001c2001bf001bb001b7001b4001b0001ad001a9001a6001a20019f0019b0019800194001910018e0018a0018700184001810017d0017a0017700174001710016e0016a0016700164001610015e0015b0015800155001520014f0014d0014a0014700144001410013e0013c001390013600133001310012e0012b001280012600123001210011e0011b001190011600114001110010f0010c0010a00107001050010200100000fd000fb000f9000f6000f4000f2000ef000ed000eb000e8000e6000e4000e1000df000dd000db000d9000d6000d4000d2000d0000ce000cc000c9000c7000c5000c3000c1000bf000bd000bb000b9000b7000b5000b3000b1000af000ad000ab000a9000a7000a5000a3000a10009f0009e0009c0009a00098000960009400092000910008f0008d0008b0008900088000860008400082000810007f0007d0007b0007a0007800076000750007300071000700006e0006c0006b0006900067000660006400063000610005f0005e0005c0005b000590005800056000550005300052000500004f0004d0004c0004a000490004700046000440004300041000400003e0003d0003c0003a000390003700036000350003300032000300002f0002e0002c0002b0002a000280002700026000240002300022000210001f0001e0001d0001b0001a00019000180001600015000140001300011000100000f0000e0000c0000b0000a00009000070000600005000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok80 : checkCodes 80 1 w80 = true := by decide +kernel
private theorem cover80 : Covered 80 80 := coveredOne (width_sound w80 ok80)
private def w81 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨14, 0x24fc⟩,
  ⟨10, 0xf1902⟩,
  ⟨10, 0xda55f3006f⟩,
  ⟨12, 0xdcc32d1a810b0b708105b03e⟩,
  ⟨12, 0xe7845926e19e12c0e30b008b06e057045034026⟩,
  ⟨14, 0x2dc220b44530b70216067014904340e002f009f0220074018c054012003c00c80290080018⟩,
  ⟨13, 0x1df454118f08b834e15088a43a218d0ac04b02100ea06802e814c09504301e40da06202c013808c03e01b80c005402400f806802800f⟩,
  ⟨19, 0x153ae40f0c80ef5013ac01d0802da804ac007dc00d80017880298004a00084c00f0001b40031c005b400a7801350023c00424007b000e4001a800318005c800ac0014200258004600083000f4001c8003580063000ba0015800280004b0008a00100001d8003600064000b40014800250004200078000d000170002600040000680009⟩,
  ⟨17, 0x427206fd21ef80aa40408819e00ac3049781ff40e1a064c02d6814a0096e0456020080edc06ec033b018380b60055a02860131809080448020900f78075c038201ac00cc8061802ea016500ab0051c0274012d009080454021400ff007a803b001c600da006880324018400ba0059802b0014a009f004c8024c011a00880041001f400f000730037801a800cc0062002e8016400ac0052002700128008e00440020000f400740037001a000c4005c002b00148009800460021000f0007000320017000a8004c0020000e000600028000e0005⟩,
  ⟨17, 0x3939ab0c8369793b307b0c3262154d0937040e61cf40d0e85f0c2b92141909520457820800f4207300365019b80c3605cf02c4c15260a1d04d80252c11da0895042181fd80f5c076a039501bb80d6a067f03260186c0bda05c102cb815bc0a920524028081380097e04a102418119808960431020b80ffc07ce03d001dd00e940722037d01b480d5c068a0333019100c44060202f2017180b50058c02b8015500a7405200284013b809b004c002550125008fc0468022a011000858041a020300fd007c403d001e000eb8073c038e01bf00dc006c0035201a100cd0064c0318018600bf805e002e4016c00b30058002b4015400a7005240286013e009c004cc025c012900920047c0234011500888043002100103007f803e801ec00f20077003a801cc00e2006f0036801ac00d200678032c018e00c40060002f4017400b60059802c0015a00a900530028c0140009d004d0025c012800910047802300112008600420020400fc007c003c801d800e800710037801b400d4006800328018c00c2005f002e0016800b00056002a00144009e004d002580124008e0045002180104007e003d001d800e800700036001a000c80060002f0016800ac0052002800130009000460021000f800780038001b000c8005c002c00140009800440020000e00068002c0014000800038001400080002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok81 : checkCodes 81 1 w81 = true := by decide +kernel
private theorem cover81 : Covered 81 81 := coveredOne (width_sound w81 ok81)
private def w82 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1b5⟩,
  ⟨10, 0x2f349495⟩,
  ⟨11, 0x2539e72302d03c04e⟩,
  ⟨13, 0x7f389682610c1843c18e097039816008402f⟩,
  ⟨12, 0xd194fc2f720c18612f0f20c50a208607005d04d03f03302801d⟩,
  ⟨13, 0x555502c4dd1b48a544181ad0b304c020a0e206282b013008503b01a00b605002300f406a02d0130080032013⟩,
  ⟨16, 0xe36915230adc073405540430036c02df0275022201df01a9017b01550133011700fe00e700d400c200b200a30096008a007f0075006c0063005b0053004c0046003f003a0034002f002a00250021001c001800140010000c⟩,
  ⟨14, 0xeb519ed41e0bfb25747a519b858713544470f4c3730c882dc0a8026c08f821507c01cf06c419605f8167054813f04b411d04340ff03c80e503640ce03100ba02c40a802800980240089020807b01d406f01a4064017c05a0154050012c047010c03f00ec03700d003000b40290098023008001d00680170050012003c00c0028007⟩,
  ⟨18, 0xa7d4c6f9e0f1fc295107d1419160539411de03e540dca031640b2b028b809570227807fe01dc806f501a1c06240172c057a014c004ed012c004770110c041200f9403bb00e50036f00d34032c00c3802f100b5802bc00a90028d009dc026200938023b008a402180081c01f7007a001d90072c01be006c401a400660018d006080177005b4016300564014f00518013e004d4012d00494011d00454010e0041c0100003e400f3003b000e60038000da0035400cf0032800c4002fc00ba002d400b0002b000a700288009e00268009500244008d00224008600208007e001e80077001cc0070001b4006900198006300180005d00168005700150005100138004c001240046001100041000fc003c000e80037000d40033000c4002e000b0002a000a0002600090002200080001e00070001a00060001600050001200040000e00034000b000240007000140003⟩,
  ⟨20, 0xbf513368b91fc17165f5114110e0810bd0f0a33108f7c07ff8073700691b0607105911052b804d32048580440d0403a03ccb039b3036e4034560320002fdb02de102c0d02a5b028c802751025f2024a90237502253021420204101f4e01e6701d8d01cbe01bf801b3d01a8a019e00193d018a20180d0177e016f501672015f40157b01507014970142b013c30135e012fe012a001246011ee0119a01148010f8010ac010610101900fd300f8f00f4d00f0d00ece00e9200e5700e1d00de500daf00d7a00d4600d1400ce300cb300c8400c5600c2a00bfe00bd400baa00b8200b5a00b3300b0d00ae800ac400aa000a7d00a5b00a3a00a19009f9009da009bb0099d0097f0096200945009290090e008f3008d9008bf008a50088c008740085b008440082c00815007ff007e9007d3007bd007a8007930077f0076b0075700744007300071e0070b006f9006e7006d5006c3006b2006a100690006800067000660006500064000631006220061300604005f6005e7005d9005cb005bd005b0005a200595005880057b0056e0056200555005490053d00531005250051a0050e00503004f7004ec004e1004d6004cc004c1004b7004ac004a2004980048e004840047a00470004670045d004540044b004420043900430004270041e004150040d00404003fc003f3003eb003e3003db003d3003cb003c3003bb003b4003ac003a40039d003950038e003870038000379003720036b003640035d003560034f00349003420033b003350032f00328003220031c003150030f0030900303002fd002f7002f1002eb002e6002e0002da002d5002cf002ca002c4002bf002b9002b4002af002a9002a40029f0029a00295002900028a00286002810027c00277002720026d00268002640025f0025a00256002510024d00248002440023f0023b00237002320022e0022a00225002210021d0021900215002110020d002090020400201001fd001f9001f5001f1001ed001e9001e5001e2001de001da001d7001d3001cf001cc001c8001c5001c1001be001ba001b7001b3001b0001ac001a9001a6001a20019f0019c0019800195001920018f0018c0018800185001820017f0017c001790017600173001700016d0016a0016700164001610015e0015b001580015600153001500014d0014a0014800145001420013f0013d0013a0013700135001320012f0012d0012a001280012500123001200011d0011b001180011600114001110010f0010c0010a00107001050010300100000fe000fc000f9000f7000f5000f2000f0000ee000ec000e9000e7000e5000e3000e1000de000dc000da000d8000d6000d4000d2000d0000ce000cb000c9000c7000c5000c3000c1000bf000bd000bb000b9000b7000b5000b3000b1000af000ae000ac000aa000a8000a6000a4000a2000a00009f0009d0009b0009900097000950009400092000900008e0008d0008b0008900087000860008400082000800007f0007d0007b0007a0007800076000750007300071000700006e0006d0006b000690006800066000650006300061000600005e0005d0005b0005a0005800057000550005400052000510004f0004e0004c0004b000490004800046000450004400042000410003f0003e0003c0003b0003a000380003700036000340003300031000300002f0002d0002c0002b00029000280002700025000240002300022000200001f0001e0001c0001b0001a00019000170001600015000140001200011000100000f0000e0000c0000b0000a00009000070000600005000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok82 : checkCodes 82 1 w82 = true := by decide +kernel
private theorem cover82 : Covered 82 82 := coveredOne (width_sound w82 ok82)
private def w83 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x42e⟩,
  ⟨16, 0x8ebd021400d1⟩,
  ⟨11, 0x6463fa43451864⟩,
  ⟨13, 0x12c91e207c82760da04e81cc0a603a⟩,
  ⟨12, 0xa0c40b26c1ab13c0f30c009907c064050040031024⟩,
  ⟨12, 0xbc558c3882881f018b14210c0e20c10a508e07b06a05b04e04303903002701f017⟩,
  ⟨13, 0x4b952385e52260d5c5682400f486942de14208e83f81c60cc05c029812c08803d81bc0ca05b029012808403b01a80b805202300f006402800f⟩,
  ⟨14, 0xed45561337c91f1c085a712d44040dec3100ae027008cc1ff07481ab062416b053c137048410d03ec0ea036c0cd03000b402a009e025008b020807a01c806b019005e01600520130047010803d00e403400c002c00a0024008001d0064016004c0100030009⟩,
  ⟨18, 0x301c511cb024fb0634c129903b3c0c43029bc090e01fec071e019a405d20154804e401214043100f9c03a600dac033600c1802db00acc028f009b4024e008c40217007f801e70074401bd006a801980061c01770059c01590052c013f004c801260046c01110041800fd003cc00ea0038800d90034800ca0030c00bb002d400ae002a000a200270009600240008b002180081001f00077001cc006e001a8006600188005e00168005600148004f0012c0048001140041000f8003b000e00035000c80030000b4002a000a000250008c002000078001b00064001700050001200040000e0003000090001c0005⟩,
  ⟨19, 0x10ac787aaa88a1c0bfbe125181d9a8319b055440955c109801dd70362c0631c0b69015220275604988089f8103b01ea603a0806e200d17018f202fa005b100ae7014ea0282c04d40094b011ea0228c042b8080f00f9601e2c03a78071500dbe01aac033d0064b00c3c017cc02e5005a300afc01568029b80516009ec01360025d0049e00904011a00227804360083c0101c01f8803dc0078e00ecc01cf8038c006f400da001ab803460066a00c94018b00307005f000ba8016e002ce0058200ad001540029c0052000a10013c0026d004c40096001268024300472008bc01130021d004260082c0101001f9003e2007a400f0001d9003a20072400e1001ba00366006b000d28019e003300064400c580184002fc005e000b90016c002cc0058000ad80155002a00052c00a28014000276004d800988012c0024e0048c008f001190022a0044000860010800206003fc007d800f7001e6003bc0075800e7001c600380006e000d8001aa003440067000ca0018e0030c0060000bd00172002d80059800b00015a002a80053800a40014200278004d800980012a0024c00480008d001140022000428008200100001f4003d80078000ec001cc00388006f000d8001a8003400065000c600184002f8005d000b400160002b00054000a40014000270004c00094001200023000440008400100001f0003c00076000e4001b8003500066000c800180002e00058000ac0014800270004c000900011000210003e00074000e0001a000320005c000b00014000260004400080000e0001a0002c0005000080000e00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok83 : checkCodes 83 1 w83 = true := by decide +kernel
private theorem cover83 : Covered 83 83 := coveredOne (width_sound w83 ok83)
private def w84 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x37313e⟩,
  ⟨11, 0xd2074c74882⟩,
  ⟨11, 0x1abd3695e1c426c35848⟩,
  ⟨13, 0xab392f850a1a3095037c156085034014407a02c⟩,
  ⟨14, 0x387e202c4280ae01f8060813203e40cd02ac09001e4066015804800ec030009801c⟩,
  ⟨13, 0x153144995007702d5121076c31e15409283fc1be0c5057026811207a03601800aa04b02100e806402b0128078030012⟩,
  ⟨17, 0x74fa030ea0c50040f017f8096803d8019d00b0c04cc021c00f0006b40304015d009e80484021200f3006f80334017a00af00508025401140080003b001b400ca005d002b0013c00900042001e800dc0064002d0014000900040001b000b8004c001e000b⟩,
  ⟨16, 0x9b0a26d115f30f300b8a094307b3069005b305050479040603a50353030c02cf02990269023f021801f601d701ba01a101890173015f014c013a012a011b010d00ff00f300e700dc00d100c700be00b500ac00a4009c0095008e00870081007a0075006f00690064005f005a00560051004d004800440040003d003900350032002f002b002800250022001f001c0019001700140011000f000c00090007⟩,
  ⟨17, 0xaf6a19ea878fe2a8d105c06a0c2c7a131e085e03b701ab00c1805860289c12c408b7041081e6c0e4a06ba032d0180c0b68056b0294013ac0964047e02268107c07ea03cd01d380e1006c60344019300c2805e002d7015f80aa00524027e01350095c048a023401118084c040801f500f380764039801c000d9806a00338019100c3805f002e6016900b00055c029c0145009e804d4025a0126008f0045c022001090081803f001ec00f000750039001bc00d9006980338019200c4005f802e8016a00b10056002a00148009f004d8025c0126008f00458022001080080003e801e400ec00730037801b000d2006600318018000ba005a002b8015000a4004f002600128008e0045002100100007a003b001c800d8006800320018000b40056002900138009400460021000f8007400360019000b80054002800120008000380018000b00048001c000a0003⟩,
  ⟨23, 0x13cb04027732028a55036ae8052518083e680dbe90178e20293180492a00838c00eee001b55803264005d7100ae260146040264a80483500889401031001ec9803aac00700a00d65c019ad80314a005ec200b668015f9802a680051ec009e6c0132b002523004804008bc4010f78020fa004024007cd400f31801d9b0039b800709800dbc801ad200346600666800c8400187b002fe8005dc800b7a80167d002c1200566400a968014c50028c0004ffc009d08013460025da004a60009228011f500234e00456c008890010ca00210a00410800800000fc0001f04003d1800785800ed1001d3200398c00717000dfa001b8e003658006b2800d36001a1000336c00657800c840018b40030c400604000be1001774002e50005b7800b4b00164e002c1400571800ac1001540002a0000530000a41001446002814004f40009cb00135e00264c004bc00095d0012860024a4004878008f60011bc002318004570008970011000021a40042980083d00104e002048003fe8007e9000fa8001f00003d6800799000f0c001dd0003b080074f000e7a001cac0038d000708000dee001b9c0036b0006c6000d6c001a980034b000687000cf00019a00032d00064b000c7a0018b800310000612000c0a0017dc002f50005dc000b9e001708002db0005a9000b3a001640002c2000578000ad8001584002aa800549000a7c0014cc0029400051d000a2400141c0027e8004f20009d00013780026a0004c90009800012d8002560004a20009320012400024300047d0008e80011ac002310004590008a00011200021f80043700085c0010980020f00041500081a001014001fe8003f50007dc000f98001ef0003d700079e000f20001e00003b9000764000eac001d200039d00072c000e3c001c40003810006f4000dd0001b68003670006c0000d68001a980034d00068e000d000019d00033400065c000ca00019100031c00062c000c40001858003050005fe000be80017a0002ee0005d2000b900016f0002d90005a6000b38001648002c400057c000ae40015a0002af000554000a940015000029b00052e000a48001468002880005060009fc0013d0002760004e20009b0001340002630004be00096c0012b00025200049a000924001228002410004780008e00011a0002300004580008a0001120002200004380008600010a000210000418000820001028002010003fa0007e4000fa8001f20003dc0007a8000f38001e30003c0000770000ec8001d50003a4000738000e58001c7000388000700000de8001ba00036c0006cc000d80001ad000352000698000d18001a000033a000664000cb000193000320000634000c5000187000308000604000bf00017b0002f00005d4000b900016f0002d80005a8000b38001640002c2000578000ae0001590002ac00054c000a880014e000296000524000a30001430002820004f80009d80013900026c0004d00009880012f0002580004a8000938001250002440004800008e80011b0002300004580008a00011100021e0004340008500010800020c00040c000808000ff0001fa0003e80007c0000f60001e80003c4000778000ed0001d60003a4000738000e40001c40003800006f0000dc0001b40003600006b0000d40001a4000340000668000cb00019200031c000628000c30001840003000005f0000bc0001740002e00005b0000b40001640002c0000570000ac0001560002a4000538000a50001460002840005000009e0001380002680004c00009700012a00024c0004880009000011c0002300004500008900010e000214000420000820001000001fc0003e80007b0000f40001e00003b0000750000e60001c80003800006e0000da0001ac000350000680000ce000194000318000620000c000017c0002e80005c0000b40001640002b8000560000a800014c0002880005000009c0001340002600004a00009200011c000230000440000860001080002000003f00007a0000f00001d8000390000700000dc0001a8000340000640000c40001800002e00005a0000b00001500002900005000009c000128000240000460000840001000001f00003c0000700000d80001a00003200005c0000b0000150000280000480000880001000001e0000340000600000b0000140000240000380000600000a00001000001800001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok84 : checkCodes 84 1 w84 = true := by decide +kernel
private theorem cover84 : Covered 84 84 := coveredOne (width_sound w84 ok84)
private def w85 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x23d⟩,
  ⟨11, 0x1384b90b0⟩,
  ⟨12, 0xdf92d316a0db08e05b⟩,
  ⟨13, 0x2b7044411b05a41fa0b904501a009a036⟩,
  ⟨15, 0xff401e741de02620366052008080cd014e0220038005c009600f00178022⟩,
  ⟨13, 0x8541bb0882301124073c2f413b08503901880aa04982000e006202a812407e036016809403c016⟩,
  ⟨14, 0xad40daa1fd058710bc3550af825007ec1b9060c15604c411103d80de03240b60294097022407d01c80670178055013404600fc03800c802c009c0220074018004c00e⟩,
  ⟨16, 0x9b921e11106a0b2d086906b2058804b0040d038d032602d1028a024e021a01ed01c601a301840168014f01380124011100ff00ef00e100d300c600ba00af00a5009b0092008a0082007a0073006c0065005f00590053004e00490044003f003b00360032002e002a002700230020001c001900160012000f000c0009⟩,
  ⟨18, 0x350701399028bf06d781483041600d8a02e180a020234c07e001c64067301798056d0141004a80115c040f00f38039400d7c032f00c1002db00adc0294009d40257008f002230082c01f40077c01cc006e401a70065c0187005e0016a00570014f0050c0137004b001210045c010d0040c00fa003c800e90038400d90034800cb0031000bd002d800b0002a800a40027800990024c008e00224008400200007b001d80072001b8006a00198006200178005a0015c005300140004c0012400460010c003f000f0003a000dc0034000c4002e000b000290009c002400088001f00074001b00060001600050001200040000e0002c00090001c0005⟩,
  ⟨19, 0x92c18437dc4c010698a0a15e104d01b5202ef90524e09254107301dde036aa064b40ba9015b50289604c2c08f7010ee0200e03cdc073c00dcb01a5603260060880b930163c02ac40525809ec01326024fc0478008a5010be0207003ee807a100ed001cc8037f006cd00d3c019c403228061c00bea0173c02d50058700acc01514029300508009d60133c025a0049a00902011a002288043a008480103801fc803e5007a200ef801d60039a0071000ddc01b3803560068e00cdc01940031a0061800bf80178002e3005ac00b28015f002b20054c00a68014780284004f4009bc01328025b004a20091c011f00235004560088c010d00211004120080400fc801f1003d20078400ed001d2003960071000de801b600360006a400d10019c0032c0064000c500184002fc005e000b90016d002ce0058800ae00157002a40053400a4001430027c004e4009a0012f002560049800910011d002320045400880010c00210004100080000fc001f0003d00078000ed001d2003940071000de001b40035c006a000d00019a003240063000c300180002f4005c800b600166002c00056800aa0014e0029000510009f0013800264004b0009400122002380046000890010e0021000410007f000fa001e8003c00075000e6001c400370006c000d4001a0003280063000c20017c002e8005b000b20015c002a00052000a00013800260004a000920011c00228004300082000fc001e8003b00074000e0001b0003400066000c400178002d00058000a80014000270004a0008c0011000200003e00074000e0001a000320005c000a80014000240004400080000e0001a0002c0005000080000e00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok85 : checkCodes 85 1 w85 = true := by decide +kernel
private theorem cover85 : Covered 85 85 := coveredOne (width_sound w85 ok85)
private def w86 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x74b⟩,
  ⟨10, 0xba4fb⟩,
  ⟨13, 0x1f171720550186074⟩,
  ⟨12, 0x94a2ff1a81130bf088062043⟩,
  ⟨12, 0xf194a129a1bd1420f40be09607805f04b03a02a⟩,
  ⟨12, 0xe475dc3922811e317c1340fe0d40b309808206e05e05004303802e02401b⟩,
  ⟨13, 0x4d651685801fa8c304e62060da85d828811b07c83741880af04e02300fa07003201680a004701f80dc06002a0118074030012⟩,
  ⟨17, 0x2327219cb06a3823500d180529021d00e3c061a02a9012c0085403bc01af00c380590028a012a0089003f401d400d80064002e4015800a0004a002280100007700370019800be005800288012c008a003f001d000d40060002b00138008c003e001b000b8004c001e000b⟩,
  ⟨22, 0x9bfc9c0391f007140012ac00376400af3002410007a2001a64005ca0014940049e0010b8003ce000df400336000be0002c1000a44002650008f80021b0007e8001dd000708001a90006480017d0005a8001570005180013600049c00119000430000ff0003cc000e8000378000d4000328000c10002e0000b00002a0000a100026800093000230000860002000007a0001d00006f0001a8000640001800005b000158000520001380004a000118000420000f80003b0000dc000340000c00002d0000a800027000090000210000780001c00006400016000050000110000380000c00002400007⟩,
  ⟨16, 0xbb9c56a23814295420a31ae816d913d211790f9a0e140ccf0bbd0ad20a07095508b9082e07b2074206dd0681062d05e1059a0559051d04e504b1048004530428040003da03b7039503760358033b0320030702ee02d702c002ab029702830271025f024e023d022d021e020f020101f301e601d901cd01c101b601ab01a00195018b01810178016f0166015d0155014c0144013d0135012e0126011f01190112010c010500ff00f900f300ed00e800e200dd00d800d300cd00c900c400bf00ba00b600b200ad00a900a500a1009d009900950091008d008a00860083007f007c007900750072006f006c0069006600630060005d005a0058005500520050004d004a0048004500430041003e003c003a0037003500330031002f002d002a00280026002400220020001f001d001b001900170015001300120010000e000c000b0009000700050003⟩,
  ⟨20, 0xe7811420412670e1b16414e4e10feb0e5070c5bb0ade209b1c08bf307f72074f606c0a0645b05dac057ce0529c04dfb049d404615042b003f9803cc403a2c037c703591033850319d02fd702e2e02ca102b2c029cd028830274b026250250e024060230b0221d0213a0206201f9301ece01e1201d5e01cb201c0c01b6d01ad501a43019b60192e018ab0182d017b40173f016ce01660015f6015900152d014cd0147001416013bf0136a01318012c80127a0122f011e50119e0115801115010d301093010540101700fdc00fa200f6900f3200efc00ec700e9400e6200e3100e0100dd200da400d7700d4b00d2000cf600ccc00ca400c7c00c5600c3000c0a00be600bc200b9f00b7c00b5a00b3900b1900af900ad900aba00a9c00a7e00a6100a4400a2800a0c009f1009d6009bc009a2009880096f009560093e009260090f008f7008e1008ca008b40089e00889008730085f0084a00836008220080e007fb007e8007d5007c2007b00079e0078c0077a00769007580074700736007260071600706006f6006e6006d7006c8006b9006aa0069b0068d0067e00670006620065400647006390062c0061f0061200605005f8005ec005df005d3005c7005bb005af005a4005980058c00581005760056b00560005550054a00540005350052b00520005160050c00502004f8004ee004e5004db004d2004c8004bf004b6004ad004a30049b004920048900480004780046f004670045e004560044e004460043e004360042e004260041e004160040f0040700400003f8003f1003e9003e2003db003d4003cd003c6003bf003b8003b1003aa003a40039d00397003900038a003830037d00376003700036a003640035e00357003510034b00346003400033a003340032e00329003230031d00318003120030d0030700302002fc002f7002f2002ed002e7002e2002dd002d8002d3002ce002c9002c4002bf002ba002b5002b1002ac002a7002a20029e0029900294002900028b00287002820027e0027900275002710026c00268002640025f0025b00257002530024f0024b00247002430023f0023a00237002330022f0022b00227002230021f0021b0021800214002100020c002090020500201001fe001fa001f7001f3001f0001ec001e9001e5001e2001de001db001d7001d4001d1001cd001ca001c7001c4001c0001bd001ba001b7001b4001b0001ad001aa001a7001a4001a10019e0019b0019800195001920018f0018c001890018600183001800017d0017b0017800175001720016f0016d0016a0016700164001620015f0015c0015a0015700154001520014f0014c0014a001470014500142001400013d0013b001380013600133001310012e0012c00129001270012500122001200011d0011b001190011600114001120010f0010d0010b0010900106001040010200100000fe000fb000f9000f7000f5000f3000f1000ee000ec000ea000e8000e6000e4000e2000e0000de000dc000da000d8000d6000d4000d2000d0000ce000cc000ca000c8000c6000c4000c2000c0000be000bc000ba000b8000b7000b5000b3000b1000af000ad000ab000aa000a8000a6000a4000a2000a10009f0009d0009b0009a00098000960009400093000910008f0008e0008c0008a0008900087000850008400082000800007f0007d0007b0007a0007800077000750007300072000700006f0006d0006c0006a0006800067000650006400062000610005f0005e0005c0005b000590005800056000550005400052000510004f0004e0004c0004b00049000480004700045000440004200041000400003e0003d0003c0003a000390003700036000350003300032000310002f0002e0002d0002c0002a00029000280002600025000240002200021000200001f0001d0001c0001b0001a00018000170001600015000130001200011000100000f0000d0000c0000b0000a00009000070000600005000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok86 : checkCodes 86 1 w86 = true := by decide +kernel
private theorem cover86 : Covered 86 86 := coveredOne (width_sound w86 ok86)
private def w87 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x2cda18b⟩,
  ⟨13, 0xdfd8a1023c099⟩,
  ⟨15, 0x119741f901d7023402e803f0053⟩,
  ⟨13, 0x541493a2700ca04781a80a103e017c090033⟩,
  ⟨13, 0x149030d0dc44a61b50a884301b20b304a01ec0ce05502300e405a021⟩,
  ⟨13, 0x2d1085827e8df05442160da05b0268108072031c15c09804301d80ce05b0278114078033015809003a016⟩,
  ⟨17, 0x1838f0a9b82aac0e0a052a020600d300584025a0105007240328016800a100488020e00ee006c80314016800a5004b8022800fc007400350018400b00051002480108007800360018000ac004c0021000e0005c0026000e⟩,
  ⟨19, 0x3d12e0286d028440351804e9807bf00cba0157c02508040c0072c00cd001720029f004c8008c40102801dd003740066c00bf801650029c004e400930011400206003d00073000d90019800304005b000ac001440026400488008900102001e800398006c000cc00180002d00055000a00012c0023000410007a000e4001a800310005a000a40012800220003e0006c000c00015000240003c000600009⟩,
  ⟨17, 0x16322255d0a5c8390e15a808b2839fc18c80acc04c6022280f6c07040337017b00af605190260811cc085c03ef01db00e0806a60327017f80b6805700298013d8097c048a022d010b0080003d801d900e3806d4034a019600c3805e402d6015e00a900518027601310093004700226010a0080803e001e000e800708036401a400cb0062802f8017000b20056002980142009b004b00244011800880041801f800f400760039001b400d4006600310017800b60057002a00140009a004a0023801100082003e001d800e0006a00330018000b40056002800130008c0042001f000e8006800300016000a000480020000d000580024000e0005⟩,
  ⟨18, 0x261d93ae88919f1a4a0522810d4c38f60c5442b7109b24230107f801d3e06bf8190d05d7015df05234135f04940115c041f80fb303be80e50036cc0d210326c0c1e02ea40b3c02b540a750286c09c6025d4092a02388089d02174081f01f9407ad01ddc074501c5006e501ae4068e01994063d0186005f30174005ae01638056e0154005320145804fb0138004c6012b80495011f8046701144043c0109c04130100003ed00f6803c800ed803a500e54038400dd4036500d58034700ce4032b00c74031000c0c02f600ba802dd00b4802c600ae802af00a90029a00a3c0285009ec02710099c025e00950024b009080239008c402280088002180084002080080001f9007c401ea0078801db0075001ce0071c01c0006e801b3006b401a700680019a00650018f006240183005f80178005cc016d005a0016300578015900550014f00528014500500013c004dc0133004b8012a004980121004740119004540111004340109004140101003f400f9003d800f2003b800eb0039c00e40038000dd0036400d60034c00cf0033000c90031800c30030000bd002e800b7002d000b1002b800ab002a000a50028c00a000274009a00260009500248009000234008b0022000860020c0081001fc007c001e80077001d40073001c4006e001b0006a001a000660018c00610017c005d0016c00590015c00550014c00510013c004d0012c00490011c004600110004200100003e000f0003b000e40037000d40034000c80030000bc002d000ac002a000a0002600094002300088002000078001d0006c001a0006000170005400140004800110003c000e00030000b0002800080001c0005000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok87 : checkCodes 87 1 w87 = true := by decide +kernel
private theorem cover87 : Covered 87 87 := coveredOne (width_sound w87 ok87)
private def w88 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x30c⟩,
  ⟨12, 0xac81dc0d0⟩,
  ⟨11, 0x4b73be43454069⟩,
  ⟨12, 0xc2b3901f31440e30a607a05a03f⟩,
  ⟨12, 0xb4646b2a21cf1561070d00a608706d058046037028⟩,
  ⟨13, 0x3ef08562530c944a61d00ba84cc2020da05d027c112076033016009604001a80b004601a⟩,
  ⟨16, 0xe65010e00889059c041e0337029b022c01d8019601620137011300f400da00c300b0009e008e008000740068005e0054004b0043003c0035002e00280022001c00170011⟩,
  ⟨16, 0x819519110da8094706f60588048e03da035102e602900249020e01db01b0018a0169014c0132011b010600f300e200d200c300b600aa009e0094008a00800078007000680061005a0053004d00470042003d00380033002e002a00260022001e001a00160012000f000b⟩,
  ⟨15, 0x9cf88a88b059012192a2930457877b0d1c174429b84b708960fb81cf035906360b9015a028804c008f010d81fd03c407200d8819b030c05cc0b08151028204c80928117021603fc07a00ea01c0035806680c4017802d005600a5013c025c048808a010801fc03c807400de01a8032806000b8015c029804f0096011c0218040007800e401b0032005e00b001480260046008000f001b003000580098011001c00300048006⟩,
  ⟨17, 0x14edf39f8117286382268e0fb3869c42d98140208e6840101d140d4c061e82d50151009d5049b822a4105607b803a801bc40d36064b0301016f80afe054502870136c0958047f022a810b4081003e401e180e8c070a036801a680ccc06340302017600b58058202ad014d00a2004ec0265012a80914046c0227010c8083003fe01f200f280764039c01c300dc006b40346019900c80061802fa017400b60058c02b6015300a5805100278013500970049c0242011a008a0043802100102007e003d801e200eb00730038401b800d7006900334019000c4005f802ec016e00b20057002a8014c00a2004f00268012e0093004780230011000850041001f800f60078003a801c800de006c00348019800c60060002e8016c00b00055002980140009c004b00248011800880042001f800f400760039001b000d0006400300017000b00054002800130009000440020000f0007000340019000b80054002600110008000380018000a00048001c000a0003⟩,
  ⟨20, 0xfdd1d4862d2a2751db4a16ea712a410fb3b0d8ea0bec50aa310999108bdc0805d0769506e29066d50606605ab4055a00511304cf80493f045db042c103fe803d4903add0389e0368703495032c30310f02f7602df602c8c02b36029f3028c2027a00268d025880248f023a2022c0021e80211a0205401f9701ee201e3401d8d01cec01c5201bbd01b2e01aa401a1e0199e01922018aa01836017c601759016f00168a01627015c80156b01510014b90146401411013c00137201326012dc012930124d01209011c6011850114501107010ca0108f010560101d00fe600fb000f7c00f4800f1600ee500eb400e8500e5700e2a00dfd00dd200da700d7e00d5500d2d00d0600cdf00cb900c9400c7000c4c00c2900c0600be500bc300ba300b8300b6300b4400b2600b0800aea00acd00ab100a9500a7900a5e00a4400a2900a10009f6009dd009c4009ac009940097d009660094f00938009220090c008f6008e1008cc008b8008a30088f0087b0086800855008420082f0081c0080a007f8007e6007d5007c3007b2007a100791007800077000760007500074000731007210071200703006f5006e6006d8006c9006bb006ad006a00069200685006770066a0065d0065000644006370062b0061e0061200606005fa005ee005e3005d7005cc005c0005b5005aa0059f005940058a0057f005740056a00560005560054b00541005380052e005240051a0051100507004fe004f5004ec004e3004da004d1004c8004bf004b6004ae004a50049d004940048c004840047c004740046c004640045c004540044c004450043d004350042e004270041f00418004110040900402003fb003f4003ed003e7003e0003d9003d2003cc003c5003be003b8003b1003ab003a50039e00398003920038c00386003800037a003740036e00368003620035c00356003510034b00345003400033a003350032f0032a003240031f0031a003150030f0030a0030500300002fb002f6002f1002ec002e7002e2002dd002d8002d3002ce002ca002c5002c0002bc002b7002b2002ae002a9002a5002a00029c00297002930028f0028a00286002820027e0027900275002710026d0026900265002610025d0025800255002510024d0024900245002410023d0023900235002320022e0022a00226002230021f0021b0021800214002110020d0020a0020600203001ff001fc001f8001f5001f1001ee001eb001e7001e4001e1001dd001da001d7001d4001d0001cd001ca001c7001c4001c1001be001ba001b7001b4001b1001ae001ab001a8001a5001a20019f0019c0019a0019700194001910018e0018b001880018600183001800017d0017a001780017500172001700016d0016a001680016500162001600015d0015b001580015500153001500014e0014b001490014600144001410013f0013c0013a001380013500133001300012e0012c00129001270012500122001200011e0011b00119001170011500112001100010e0010c0010a00107001050010300101000ff000fd000fa000f8000f6000f4000f2000f0000ee000ec000ea000e8000e6000e4000e2000e0000de000dc000da000d8000d6000d4000d2000d0000ce000cc000ca000c8000c6000c4000c2000c1000bf000bd000bb000b9000b7000b6000b4000b2000b0000ae000ac000ab000a9000a7000a5000a4000a2000a00009e0009d0009b0009900098000960009400092000910008f0008d0008c0008a0008900087000850008400082000800007f0007d0007c0007a0007800077000750007400072000710006f0006e0006c0006a000690006700066000640006300061000600005e0005d0005b0005a000590005700056000540005300051000500004e0004d0004c0004a000490004700046000450004300042000410003f0003e0003c0003b0003a000380003700036000340003300032000300002f0002e0002d0002b0002a00029000270002600025000240002200021000200001f0001d0001c0001b0001a00018000170001600015000130001200011000100000f0000d0000c0000b0000a00009000070000600005000040000300001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok88 : checkCodes 88 1 w88 = true := by decide +kernel
private theorem cover88 : Covered 88 88 := coveredOne (width_sound w88 ok88)
private def w89 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x13b6⟩,
  ⟨11, 0x23192f⟩,
  ⟨11, 0x9546d474887⟩,
  ⟨11, 0x15a52995f1d22883904d⟩,
  ⟨13, 0x904132853c1b909e03b416e08f0380160086031⟩,
  ⟨12, 0xb4751632d2401b41571150e30bd09f08607105f04f04203602b020⟩,
  ⟨13, 0xdfea68cb5a3f317d89703da19c0af04b420a0e406402c413808a03d81b40c00550258104072031015008c038015⟩,
  ⟨14, 0x225438808c0190c4d40f9433d0b0026008501d60688177054813204580fd03a00d4030c0b30290097022c08001d806c019005b015004c011803f00e403400b80290090020006c017004800e⟩,
  ⟨14, 0x31e35dc4f2c2c888bd1ca060814c448a10103980cf42f10abc276091421907c81cf06c019405e81630534139049c116041c0f803a80de03480c702f00b202a40a0025c08f022008101e807301b4067018405c01580510130048010c03f00ec03700cc02f00ac0280090021007801b0060015004800f0030008⟩,
  ⟨16, 0xad8340b927891c5515ff11ec0f150cfd0b620a1c0914083a078206e5065d05e70580052404d104880445040903d2039f03710346031f02fa02d802b8029b027f0265024c0235021f020b01f701e401d301c201b201a3019501870179016d01610155014a013f0135012b01210118010f010700ff00f700ef00e700e000d900d300cc00c600bf00ba00b400ae00a900a3009e00990094008f008b00860082007d007900750071006d006900660062005f005b005800540051004e004b004800450042003f003c0039003700340031002f002c002a0028002500230021001e001c001a0018001600130011000f000d000b000900070005⟩,
  ⟨19, 0x160f20a25e8b6ea0fe16184a02746841d9071420c6841611027b5048200840c0f3581c3003480062340b86015b50290404db009388118d0217803ff007a580ea801c2203614068100c870182a02ea405a280ae501518028dc04f38099b012a60243804668088f010a80206c03f2807b100f0001d400391006f700d9a01a90033e8065800c660184402f7805ce00b5e0164402b98055700a76014840283804ee009aa012f8025380491008f60119802288043d008540105c0202803f3007c200f4001e0003af0074000e4001c080372006c800d5801a40033b0065a00c80018a00308005f600bc00172002d90059c00b0c015c002ad0054600a64014780286004f8009cc013480260004b00093c01230023e0046c008b801130021e0042c0083c010380200003f2007c800f5801e4003ba0075800e8001c900386006f400db801b1003560069400cf80199003280063800c480183002fc005e400b98016e002d20059000af8015b002ac0054400a60014800286004fc009d0013600264004b40094801250024200474008c80115002220043400848010600204003f8007d800f7001e6003c00076800e9001cc00388006f800dc001b0003540069000cf00198003240063000c300180002f4005d000b700168002c40057000ac00152002980051800a10013c00270004c80096001280024400478008c001140022000428008300100001f8003e00079000ee001d4003980071000dc001b0003500068000cc00190003100060000ba0016c002c80057000ac001500029000500009c001300025000480008c001100021800410007e000f4001e0003a00070000d8001a8003300062000c000170002c00056000a4001380026000480008c0010800200003c00074000d8001a000300005c000a80014000240004400078000e000180002c0005000080000e00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok89 : checkCodes 89 1 w89 = true := by decide +kernel
private theorem cover89 : Covered 89 89 := coveredOne (width_sound w89 ok89)
private def w90 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨9, 0x1f2⟩,
  ⟨10, 0x3b1580b2⟩,
  ⟨12, 0x8332951650e0094060⟩,
  ⟨12, 0xe8f41423a1751080c309306f05303b⟩,
  ⟨12, 0x8d642929f1db1661170df0b509407a064052042034026⟩,
  ⟨16, 0xb6570bf305f803e102d1022c01bd016e0132010300de00bf00a60090007d006d005f00520047003c0033002a00220019⟩,
  ⟨14, 0xd92ce7920b059b10d83560af024c07dc1b305f415004ac10b03c00d8030c0b0027c091020c07701b00620160050012004000e403300b0027008401c0058011⟩,
  ⟨15, 0x8fca5c0c6c189780e741738269041a071a0c741618279047608140ec01b0031a05b40a901390244043807e00eb01b6033405f80b3015002740498089010201e0038806900c4017002a80500094011001f803a006c00c40168029004a008400e8019002c0048007000b⟩,
  ⟨15, 0x5dd64ee863248fb8e0616e8269842787470ce8172829e04c408bc10181dc837506720c0c16902a704fe096c11d021b03fe07940e681b7034406380be016b02b4052c09e812f0244045808500ff01ea03ac07080d8019e031c05f80b7016002a4051009b012a023c044808300fc01e403a006f00d40194030805c00b00150028004c00920114020803e007600dc01a0031005c00ac01400250044008000e801a003000540098010001c00300048006⟩,
  ⟨17, 0x39e3c88f027fe0e13c56ac23260ec1865942c8213c708e3840841d7e0d91064702eb015ca0a3604cc82430111c081b03d901d480df406aa032f818640bb2059d02b2814c009fe04d00252811ec08a8042f020600fac079803ae01c880dd806b80343019580c5005fc02e9016a80b08055e029d0146009ec04d6025c0126808f804600223010a8082403f801f000f280768039e01c400dd006c0034c019d00ca0062c0304017900b8805a402c2015900a90052c0288013d009b004bc02520122008e004580220010a0082003fc01f200f40077803a801ca00e0006d8035801a200cd006400310018000bb005b802cc015e00ab0053802900140009c004c002540122008e00458021c01080081003f001e800ee00740038801b800d8006900330018c00c0005e002d8016000ac00530028801380098004a00238011400860040001f000f000740037001a800cc0062002f0016800ac0052002700128008c00420020000f0007000340018000b00054002600110007800380018000a00048001c000a0003⟩,
  ⟨23, 0x1a14f4c3401f0359900481fe06c9a80ae0f01224601f19803666c060a580add0013bb4024224042a1807b9600e66401af68032af005f9a00b4e001572c028cb004dc300948a011c440220f004165007dc000f22401d2d803852006cd600d2880197a803161005fc800b9f001693802be500556600a6400143d802774004cf2009624012518023c80045ec0088b4010b60020b3004002007d5800f58801e12003af200739800e2c001bce003694006b2400d268019d50032c20063c000c41801819002f64005d3c00b77001690002c6800576c00ac28015310029be00523c00a210013f6002758004d900098f0012da00252e0049580090b0011d8002336004580008930010ed00216c0041fc00825001016001fc6003ec8007c0800f51001e44003bd000763800e9b001ce00039140070e000df3001b9600368c006be800d57001a6400343400674800cc600194600320400630000c3f00183c002ff8005ef800bc0001744002e10005b3800b4a00165c002c480057b000adb001580002a9800546000a730014b200290400514000a100013f2002784004e50009b300133a00261c004b880095c00128c0024c80048e8009090011ea002384004668008ba00114e0022500044080086f0010ba00212c0041c80082800102e002018003fa8007e4000fa8001f10003da0007a4000f28001e14003ba800766000eae001d240039d00072c000e3a001c3c003808006f3000dcc001b60003658006be000d62001a900034b80068a000cfc0019c400332800659000c9a0019040031a80062a000c3c00184c003038005fc000be2001798002ed8005d0000b8c0016ec002d88005a6000b38001648002c400057e000ae80015a8002b0000557000a9a0015100029d000531000a5000147c0028b00050d000a080013ec002798004ea0009c2001364002680004c80009800012e0002578004a700093e00125c002480004880009000011e0002388004690008c40011680022980044c0008880010f40021b00042f0008500010840020d000413000818001018001ff8003f80007e4000fac001f28003de0007b0000f44001e58003c500077e000ee0001d90003ac00074c000e80001cd00039400071c000e24001c180037d0006ee000dc8001b60003670006c2000d70001ab000351000696000d18001a080033b00066c000cc400196000327000642000c700018b80031200061a000c20001818002ff0005f4000bd4001780002eb0005ce000b880016e8002d90005a8000b40001658002c6000584000af80015c8002b5000560000ab0001540002a300053e000a6c0014b80029200051c000a28001430002820004fc0009e80013b0002720004dc0009a8001330002620004bc0009680012b80025300049e00092c001238002440004800008f00011c8002350004620008b8001150002270004460008800010e00021900042a0008480010700020b00040e000810001008001fd0003f40007dc000fa0001f00003da0007a8000f38001e30003c0000774000ed0001d70003a8000744000e68001ca00038e000710000e08001be0003760006e0000da8001b20003600006b4000d50001a7000348000684000cf00019c000332000658000c980019000031c00062c000c4000185000306000600000be80017b0002f00005d4000b98001700002dc0005ac000b40001660002c6000584000af00015c0002b200055c000aa00015200029e000534000a500014800028c00050c000a080013e0002780004e80009b8001350002660004c00009700012c00025400049c000928001230002420004780008e00011a0002300004540008980011100021e0004340008580010900020c000410000810001000001fc0003f00007d0000f80001ec0003d0000790000f00001dc0003b0000750000e80001cc000390000710000e00001bc0003700006d0000d80001ac000350000690000d000019c000330000658000c900018e000314000618000c100017e0002f80005e0000ba0001700002d80005a8000b30001620002bc000570000ac0001540002a0000538000a50001460002840005000009e00013800026c0004c80009700012c0002500004900009100011e0002340004600008a00011200021c000428000840001040002040003f80007d0000f80001e80003c8000770000ec0001d0000390000710000de0001b80003600006b0000d20001a0000330000650000c60001880003000005f0000bc0001700002d8000590000b00001580002a8000530000a40001440002780004e00009800012c0002500004800008e000118000220000430000820001000001f80003d0000780000ec0001c80003800006e0000d40001a0000330000620000c00001780002e0000580000ac0001500002800004e000098000128000230000440000840001000001e00003a0000700000d80001900003000005c0000b0000150000260000480000880001000001c0000340000600000b0000140000240000380000600000a00001000001800001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok90 : checkCodes 90 1 w90 = true := by decide +kernel
private theorem cover90 : Covered 90 90 := coveredOne (width_sound w90 ok90)
private def w91 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x466⟩,
  ⟨10, 0x9d4f6⟩,
  ⟨12, 0xab029314d0c6079⟩,
  ⟨11, 0xe70b68d491a18e24034048⟩,
  ⟨12, 0xeb64cf2bd1d71571050cc0a208106705103f02e⟩,
  ⟨13, 0xe9f9f508ba2f111606bc2b411c076031815008f03d01a00b004a01f00cc05201f⟩,
  ⟨13, 0x3dc0a9f322117469a29e112873031015209304081c80ca059828011e07f03901940b405002380f806c02f0140084036014⟩,
  ⟨14, 0xe78523d2a9876e16984840ef432a0ae8262086c1e006b81840580140049010c03d80e203400c002c40a4025c08c020407801b806601780570140049010c03d00dc03200b4028008c01f0068016004800d⟩,
  ⟨14, 0x36a866c90a430e099a1f786a316dc50011bc3f70e503410be42bb0a1425508a820407881c3069c18d05d8160053013a04a011904280fc03bc0e2035c0cc03080b802bc0a602780960238087020007a01cc06d01a00620174058014c04e0128045010403d00e403500c402e00a80270090020007401a005c014004400e002c008⟩,
  ⟨19, 0x2304e0675706b8e090ac0d92015a7023ec03d4006a880bc201504025f00450807e800e9201afc0323005db00af80149c026d00495008ac0107001f3803b70071400d80019d00316005e800b54015b8029c00504009a401290023c0044e0084c0100801ef003bc0073800df001af003420065000c38017a002dc0058c00ac0014d00286004e40097801260023a00454008680105001fa003d40077000e7001c0003640069800cd0018e00304005d800b600160002ac0053000a1001380025c00490008e001120021400408007d000f2001d400388006d000d40019800310005f000b800160002a800520009e001300024800460008600100001e8003b00070000d40019800300005c000ac001480027000480008800100001e0003800064000b80015000260004400078000d0001600024000380005⟩,
  ⟨19, 0x607572c61c32018457986a470abe0120381efc83653060a20ade813bf82429042a607b8c0e6281ae90328805f340b3e8154e0287804d08092f0118c021960406407b980eda01c960371406a400cd2018c802ff005cd00b3e015cc02a4c0522009f901364025b80496808ef01168021ec04228081100fbe01ec003c10075500e5601c08036d006b400d1e019b003250062800c10017a402e5805ae00b24015d802ae0054200a5201440027c804e200996012d402500048c008ee0119002288043e00858010680204803f8007d000f5c01e4003b80075200e6801c60037e006e000d8c01ab003490067800cc00191803170061800c00017a802ea005be00b540165002c00056c00ab00151002990052000a18013e80275004d80098c012d80253004960090c011d802330045600890010e002150041c0081c0100001f9003e4007b000f2801df003b20074800e6001c600380006e800da001af003520068c00cf00198003260063800c480183002fc005e400ba0016f002d60059800b08015d002b00054c00a78014b0028c00508009f001390026a004c40096801290024a00484008e801190022c0044800870010a0020e0040c0080000fc001f2003d40079000ee001d6003a00072800e1001bc0036c006c000d5001a40033c0066000c90018c0030c0060000bd00174002dc005a800b20015e002b00055000a70014a00288004f8009d0013400260004a8009300120002380046000890010e00214004100080000fc001ec003c80077000ea001cc00380006e000d8001a8003400066000c80018800300005e000b800168002c00056000a80014800280004e0009a0012c0024800470008a001100021000400007c000f4001d800390006e000d8001a0003200062000bc00168002c00054000a4001380026000480008800108001f0003c00070000d800190003000058000a80013000240004400078000e000180002c0004800080000e00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok91 : checkCodes 91 1 w91 = true := by decide +kernel
private theorem cover91 : Covered 91 91 := coveredOne (width_sound w91 ok91)
private def w92 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x3d796f⟩,
  ⟨12, 0x99a24011909d⟩,
  ⟨13, 0x41b06fe1cb08f0300108059⟩,
  ⟨12, 0xf9f47e27a1a212b0df0ab08406604d038⟩,
  ⟨13, 0x1fe73998f9052a1e20b904941da0c305082180e005d02680f8062025⟩,
  ⟨13, 0x112e3c312cc6b228f10506b02cc13008283841880ab04b02100e806502c813408603901880a0042019⟩,
  ⟨13, 0x3b8cc6a3da960c87c36a16a89984221cd0cb05a028412108203ac1aa0c2058028412608603d01bc0ca05c02a013008803d01b80c4056025010006c02c010⟩,
  ⟨14, 0x2e5351e8cfe25b875917f050511343bf0d382f10a9426408b41fd074c1ae0638170055813e04a4115040c0f3038c0d503200bc02c00a60270092022408101e407201ac0640178057014804c011c04200f403800d003000ac027009002000700190054012003800a⟩,
  ⟨15, 0x2f07298a34ee4d407920c6714f224243f6870a0ca416e429b84c908d210581e6038b06a20c7017682c2053409d812a8237043408000f401d1037806a00ca818302e6058c0aa0146027204b00900115021403fc07b00ec01c6036806900ca018402ec05980ad014c027c04c8093011c0220041807d00f001cc037806a00cc018402e805900aa0144026804a008c010c01f803c007200d80198030005a00a801380240044007c00e001a002e00540098010001c002c0048006⟩,
  ⟨17, 0x641d1156a53891dcb0b8cc4b4e1fb80dae8601c2ac8134208bf040081d7c0da7065a02f7816420a7804f00255c11b6086a040101e8c0e9606fa0357819a40c5005eb02d9015f40a94051b027701310093804760229010c0081e03f001e900ed80736038101b400d4006720324018700be805ce02d4016100ac0053e028f013f809c004c202530122808e00456021e01090081803f601ef00f28076803a001c600de006c8035201a000cb8063c030c017e00bb005b802ce015f00ac0054402940143009e804d80260012a0092004780230011200868041c020400fc007b803c801da00e800720037c01b400d6006880334019200c40060002f0017000b40058002b0015200a500508027801340097004980240011a008900430020c0100007d003d001dc00e800710037001b000d2006600318018400bc005c002c8015800a80052002780134009400480023001100082003f001e800ec00720037001a000c80060002e0016000a80050002700128008c0042001f000e8006c00340018000b00050002600110007800380018000a00048001c000a0003⟩,
  ⟨21, 0x979fe959fc864c1c2381c0db2985926c258da1036e07219032e7016f7e0a75f04cd18237d0107c807b23039b981b2940cd280612402e1e015f280a77a050090265101260008d36043ec020b680fc68079dc03ae501c7e00dcc406b02033e80193380c3e805f3e02e570168f80afd8055b4029cc01465009f5004dd002606012968091740472c022d60110e8085b0041820201c00fbe807b8c03c9e01dc000e9a8072bc0385a01bb000d9b006b000349a019de00cb9806428031480184100bf0805e1002e52016d000b3d00589802ba80158400a9b0053a8029400145800a08804f30027120134700983804b20025140124e00909804768023420116a0089a0043fc0219601098008338040d80200c00fd7007d4803df001e9e00f240077c803b3c01d4c00e7e0072b0038bc01c1200de3006df00366801aec00d5300698003438019da00ccc00655803230018d800c4d00617803044017e800bd7005dd002e780170400b67005a6002cc40162e00afe00572002b2c0156400a9a005410029a8014a600a3c0051280283c013f2009e3004e68026e0013460098e004bd002598012a40093e004958024600120a008f20046f80233401176008a90044c002218010ea008640042980210801064008220040900200800fe4007e3003e9801f1000f6a007a6003cb801e2400ef60076c003af001d4000e860073500393801c6800e1a0070000379801b9800db2006cd00360001ad000d500069c00348001a1000cf00066d0033080195800c940063f0031a0018a400c3c00614003048017f800be8005e9002ef80175400b96005c1002db8016b400b460059a002c800161c00afa00574002b580158800ab200550002a38014f800a6a0052c0029200146c00a260050a002810013e4009e2004e900270801364009a2004c9002608012e800964004aa0025180126c009280048c002428011f4008ec0046f00234001184008b400453002260011140087c00437002188010a8008460041d0020b0010400081200403001fe800fd8007e0003ea001f2000f78007b0003d1001e5800f1800780003ba001da000eb800750003a3001ce800e5c007240038c001c3800e04006f800376001b8800db0006cc00361001ae000d5c006a20034c001a3800d080067a0033800199800cb800652003240018f800c6c0062c0031100186000c2000606002fe0017d000bd4005e0002ec00173800b8c005bc002da0016b000b440059a002c900162000b0000578002b700159800abc00556002a700151800a7c005360029700149000a3c0051600287001418009fc004f600277001398009bc004d80026800132000980004ba002590012a8009480049c0024a0012380090c004800023c0011c8008d4004640022e0011580089c00448002200010e8008680042c0021300108000830004120020600101800800003f8001f9000fb0007cc003e0001ed000f4800798003c6001e0000ee800768003ae001d4000e880073800396001c8000e28007080037e001bd000dd0006dc00368001b1000d70006b000352001a6000d18006800033c0019b000cc0006580032600190000c700062c0031000186000c1800600002fc0017b000bc8005d8002e800171000b78005b0002d400167000b2800588002c00015d000ad800560002ac00153000a880053c002980014a000a400051400286001410009f0004f000274001370009a8004cc002620012e000960004a80025000126000918004840023e0011d0008d8004640022c00114000890004400021c0010c000850004200020c00104000808003fc001fa000fb0007c8003dc001ea000f3000788003bc001da000eb000748003a0001cc000e400071000380001bc000dc0006d000360001ac000d4000698003440019e000cd0006580032400190000c60006200030800180000be0005e8002ec00172000b70005b0002d000164000b0000578002b400156000aa0005400029800148000a30005080027c0013c0009c0004d0002640012e000950004a000248001220008f000468002300011400089000438002140010800082000408001fc000fc0007c0003d8001e4000ee000760003a0001cc000e200070000370001b4000d60006a0003400019c000ca0006400031800184000c00005e0002e80016c000b4000580002b800158000a800053000288001400009e0004d0002600012c0009200048000230001140008800042000208001000007c0003d0001e0000e800072000380001b0000d40006800032000188000c00005e0002d000160000ac0005200028000138000980004800023000110000840003e0001e0000e80007000036000190000c00005c0002c0001400009800048000220001000007000034000180000b000050000200000e00006000028000100000400001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok92 : checkCodes 92 1 w92 = true := by decide +kernel
private theorem cover92 : Covered 92 92 := coveredOne (width_sound w92 ok92)
private def w93 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x280⟩,
  ⟨11, 0x1868dc0d1⟩,
  ⟨15, 0x28d483e803960438056806f⟩,
  ⟨12, 0x93d3651f414c0ec0ae081060044⟩,
  ⟨12, 0xbec4b52cf1ef16e11a0df0b309107605f04c03c02c⟩,
  ⟨12, 0xcf56093d42bd2171a915b1200f30ce0b109808307006105304603b03102701e⟩,
  ⟨13, 0xf1c2cb0d6a4b71cb0b704b41fa0d885d828e12007f838c1960b50518248106076035017c0aa04c02180ec06802d0138080034014⟩,
  ⟨15, 0x62522d36324044c06780a4a10f81cb03160564098410f01e7036e063c0b5814c0262046008100ef01ba033005e80b00146025c046808300f201c0034006000b201480260046008000e801a80300056009c011001e00340054008800d⟩,
  ⟨20, 0xaa8870352c01a850118500cff00a4600875007280062e0056c004d000451003e70038d00340002fd002c30028f002610023800214001f2001d4001b80019f00187001720015e0014b0013a001290011a0010c000ff000f2000e7000db000d1000c7000bd000b4000ac000a40009c000940008d00086000800007a000740006e00068000630005e0005900054000500004b00047000430003f0003b0003700033000300002c000290002600023000200001d0001a0001700014000110000e0000b00008⟩,
  ⟨16, 0xa22645fb2c62205f196514d611a00f3e0d670bf00abf09c208ec08360798070e0695062905c90572052404dd049c0461042b03f803ca039f03760351032e030d02ee02d102b6029c0284026c02570242022e021b020901f801e801d801c901bb01ad01a001930187017b01700165015a01500146013d0134012b0122011a0112010a010300fb00f400ed00e700e000da00d400ce00c800c200bd00b700b200ad00a800a3009e009a00950091008c008800840080007c007800740071006d006a00660063005f005c0059005600530050004d004a004700440041003f003c0039003700340032002f002d002b0028002600240022001f001d001b00190017001500130011000f000d000b000900070005⟩,
  ⟨18, 0x31ce64d034be78226706b91160c04aa7102a838fd0cba02df80a788267108e0420f807b081cd006c5c198d060ac16eb0572414c104f3c12f00488c1165042d4101203de40eeb039940de8035c80d02032680c3602f600b7f02cac0ada02a380a45027fc09bd025f409400241808ce022640865020d0080401f5807aa01dfc075601cb8070801b8c06bf01a74067b0196c063b0187405ff0178805c6016ac0591015dc055e01518052f014600501013b004d60130804ae012680487011d0046201140043e010b4041d0103003fc00fb403de00f3c03c000ec803a400e58038900dec036e00d88035500d24033d00cc8032600c6c031000c1402fa00bc002e500b6c02d100b2002be00ad402ab00a88029900a400288009fc0277009b802660097802560093c0247008fc0238008c4022a00888021b00854020e0081c0201007e801f4007b401e70078401db0075401cf0072401c3006f801b8006cc01ad006a001a20067401980064c018e006240184005fc017a005d80171005b001680058c015f00568015600548014d00524014500504013d004e40135004c4012d004a4012500484011e0046801160044c010f0042c0108004140101003f800fa003dc00f4003c000ed003a800e70039000e10037400da0035c00d40034400cf0033000c90031800c30030000be002ec00b8002d400b3002c000ad002ac00a80029800a300284009e0027000990025c009400248009000234008b00224008600210008200200007d001ec0079001dc0075001cc0071001b8006c001a8006800198006400188006000178005c0016800590015c00550014c00510013c004d00130004a00120004600110004300104003f000f4003c000e80038000dc0035000cc0032000c0002f000b4002b000a800280009c002500090002200084001f00078001c0006c00190006000160005400130004800100003c000e00030000b0002400080001c0005000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok93 : checkCodes 93 1 w93 = true := by decide +kernel
private theorem cover93 : Covered 93 93 := coveredOne (width_sound w93 ok93)
private def w94 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x714⟩,
  ⟨10, 0xd8525⟩,
  ⟨10, 0xf11a13ac8c⟩,
  ⟨14, 0xc62c4a608f816103bc0a901e0053⟩,
  ⟨12, 0xf2d4c52b01cb14c0fb0c209907805e049035⟩,
  ⟨12, 0xf7b60c3a12861e417a1300f90cf0ad09207b06805704803b02f023⟩,
  ⟨13, 0x618d2805911f40bd84b41ed0ce057825a105072032016009c04501e80d805f0298124080037017809c03e018⟩,
  ⟨16, 0x82d1143a0abd0734055b0439037402e6027b022701e401ac017e01570135011800fe00e700d300c100b100a200940088007d00720068005f0057004f00480041003b0035002f00290024001f001a00150010⟩,
  ⟨16, 0xab2620f811ff0c420939075906130526047303e70376031902cc028a0251022001f501cf01ad018e0173015a0143012e011b010a00fa00eb00dd00d000c400b900ae00a4009b009200890081007a0073006c0065005f00590054004e00490044003f003b00360032002e002a00260023001f001b001800150011000e000a⟩,
  ⟨23, 0x85b58401484801460001aee002806003f700068b800b1d0013420021e4003c60006cb000c54001684002960004c70008dc001080001ed00039c0006c8000cc4001818002d9000564000a3c0013700024f000466000864001008001ea0003a8000700000d680019b0003140005e8000b580015d00029e0005080009b00012a00023e000450000848001000001ec0003b4000720000dc0001a8000330000628000be00016e0002c0000550000a300013a00025c0004900008c00010e0002080003e8000780000e60001bc000350000660000c40001780002d0000560000a400013c000258000480000880001040001f00003b00006e0000d00001880002f0000580000a4000130000240000420000780000e00001900002e0000540000900001000001c00002c00004800006⟩,
  ⟨17, 0x86341f040a0ca3b4f177209ad041cc1c920c9c05a3028bc128e088303ed81d280d96065b02fc0167c0a9f05070262c122608a6042081f900f1c073e037981ab80cda063002fb817040b1c055f02988141809bc04b70249011bc089c042e020800fcc07ae03bc01d180e2806e4035c01a300cc4063a0309017b00b9005a402c1015880a8405240283013a0099804b2024c011f808c8044c021b01078081003f201ef00f20076803a201c700df006d4035801a300cd8064c0316018300bd805d002d8016500af0055c02a2014a00a2004f4026e0131009580494023e011a008a0043c02140104007f803e801ea00f100760039c01c600de006d0035401a200cd006480314018200bd005c802d4016200ae0055002980146009f004e00264012a0092004780230011200850041001fc00f8007a003b801d000e2006e0036001a400cc006400308017800b80059002b8015400a4005000270012c009200470022001080080003e001e000e800700036001a000c80060002e0016000a8005000260012000880040001f000e8006c00320018000b00050002600110007800340018000a00048001c000a0003⟩,
  ⟨21, 0x29504e5e4771b75189ad3c3bbb6184cc0a3c8846b8c1f1b00de0c0643382da3814f2c09ad9047f102195c0fbee0768c037f801a80c0c95405fd102db3815d780a7520503f0268b8128a808ee4044e90214581015007c7e03c4b01d3980e2d806e240358401a0580ca94062a00300d0176c00b6c80593002b8c0154580a65005150027c60137600986c04aa402490011eb008c88044ea021cd0109600824003ff201f6700f6c80794003b9801d4b00e67007154037c001b6e00d7f806a4c03454019c400cb0806400031440184700bf6805e5802e84016ef00b4f00593c02c04015b700ab7005498029c00149b00a2c00505c027ae01398009ad004c78025c6012aa009388048e802406011ce008cd00459c0226a0110400869804290020ea010480080d803fbc01f8600f99007b7803d1801e3c00ef600767803aa401d0600e5e0071d00385801be600dd0006d700363001ad600d4a0069500342c019d600ccd00657803244018e600c570061d0030780180400be7005e6002ec80172e00b7e005b2002d2c0166400b1a00581002ba8015a600abb00552002a38014f000a62005260028d80144200a0c004fc00278c0139e009bb004d3802650013020096e004ad8025240126c0092400489002400011de008de004668022f0011560089a004450021e8010d40085a004250020ec010560081c00406801ff800fe0007e1003e9801f1000f6c007a8003cd001e3400efe00772003b2001d5c00e940073d00398801c9000e2e0070b0037f801bcc00dcc006db00367801b0c00d6e006ac00350001a5400d140067f0033a0019a400cbc00653003248018f800c68006290030f80185400c1600601002fb8017b400bc8005da002e800171c00b7a005b4002d580168800b320058f002c38015f800aea0056c002b180156c00aa40054a002a08014e400a62005290029000146000a2000508002800013e4009e2004e900270801368009a4004cb002618012f00096a004ad0025300127c00930004910024500120c008f800475002370011a0008c20045a002298011340088c004400021c8010cc0085a0042600210001068008280040e00203801004007f6003f5001f7800fa8007c8003de001ec000f480079a003c7001e0800ef00076c003b1001d5800e98007400039b001ca800e400071600386001c0000dec006ec00371001b6000d9c006c40035d001ac000d4c0069c00349001a2000cfc006740033600198800cb00064e003230018f000c680062a0031000186000c1c00606002fe0017d000bd8005e2002ed00174800b90005c0002dc0016c000b4c0059e002cb00163800b0c0057e002bb0015b800acc0055c002ab00153800a8c0053e0029b0014b800a4c0051e0028b00144000a10005000027c0013c8009d4004e20026e00135000998004c60025f0012e000960004aa00251001270009280048e00243001200008f00047200236001190008bc0045800228001128008880043c0021b0010c000854004240020e001058008200040a00202000ff8007f0003f2001f6000f98007bc003d8001e9000f3000790003c2001de000ed800760003aa001d2000e780073000392001c7000e20007040037c001bb000dc8006d800366001b0000d70006ac00350001a5000d18006800033a0019b000cc0006580032600190000c700062c0031200186000c2000604002fe0017c000bd0005dc002ea00172000b80005b4002d600168000b3000590002c20015f000ae000568002b000155000a98005440029c0014c000a500051c0028a00143000a08004f8002780013a0009c0004d80026600131000978004b400256001280009300049000244001200008f00047000234001170008a80044c002220010f0008680042c00212001070008280040c00202000ff0007e8003ec001f2000f70007a8003cc001e2000ef000768003ac001d4000e800073000390001c4000e00006f000370001b4000d90006b800354001a6000d10006780033800198000ca000640003180018a000c3000608002fc0017c000bc0005d0002e00016e000b5000598002c800160000ae000560002ac00152000a70005300029000144000a10004f800278001380009a0004c80025c0012a00094000490002440011e0008d0004600022800112000870004300021000104000810003f8001f8000f80007b0003c8001e0000ec00075000398001c8000e00006f000368001b0000d40006900034000198000ca0006300031000180000be0005d0002e00016c000b2000580002b000154000a8000520002880013c0009c0004d000258001280009200047000230001140008600042000208000fc0007c0003d0001d8000e800072000370001b0000d40006600032000188000c00005c0002d000160000ac0005200028000138000980004800023000110000840003e0001e0000e80007000034000190000c00005c0002c0001400009800048000220001000007000034000180000b000050000200000e00006000028000100000400001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok94 : checkCodes 94 1 w94 = true := by decide +kernel
private theorem cover94 : Covered 94 94 := coveredOne (width_sound w94 ok94)
private def w95 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨13, 0x2a881c2⟩,
  ⟨15, 0xb0820c4c0aa00b5⟩,
  ⟨11, 0x309a6a2c43904c866⟩,
  ⟨12, 0xb223e923d17e1120cc09b076059040⟩,
  ⟨12, 0x9ca4862d620018112d0f10c40a008406d05904803902a⟩,
  ⟨13, 0x63290e24f11b50a3c4061a20ad84901f00d505c0280116078034816c09c04301c00bc04c01d⟩,
  ⟨13, 0x363eb4737d93ec7a631214508943ae1990b384f42340fc071032c16e0a504a821c0f406e03201680a204802000e406402b012807c032013⟩,
  ⟨16, 0x94581a710e4809ab073e05bf04bb03ff0370030102a7025e022001ec01bf019801750157013c0124010e00fb00e900d800c900bb00af00a30098008d0084007b0072006a0063005c0055004f00490043003d00380033002e002a00250021001d001900150011000d⟩,
  ⟨16, 0xf6bd2f841a0311c70d6c0abb08e60793069305c9052704a2043303d40383033d02ff02c80297026c02440220020001e201c701ae01970182016e015b014a0139012a011c010e010200f600ea00e000d500cc00c200ba00b100a900a2009a0093008c00860080007a0074006e00690064005f005a00560051004d004900450041003d003900360032002f002b002800250022001f001c0019001600130011000e000b0008⟩,
  ⟨16, 0xe1dd5451338f24fc1cbf177313c211090ef30d4b0bf40ad809e8091c086c07d3074c06d40669060a05b30564051d04db049f04680434040503d803af0388036403420322030402e802cd02b4029c0285026f025a0247023402220211020001f001e101d301c501b701ab019e01920187017c01710166015c0153014901400138012f0127011f0117010f0108010100fa00f300ed00e600e000da00d400cf00c900c400be00b900b400af00aa00a500a1009c00980094008f008b00870083007f007c007800740071006d006a006600630060005d005a005700540051004e004b0048004500430040003d003b0038003600330031002f002c002a0028002500230021001f001d001b00190017001500130011000f000d000b000900070005⟩,
  ⟨19, 0x394e61a5fe1db9a294f43f36866420ab8812728205983990067a00bc54158f027c1049b60895c101081e2d038e006b840cbc8183302e14057ec0a810141c0269004a1008e6811230210a03fc007b200ee101ccc037c406c180d1b019720316c060100bad016ba02c40056300a800147a027f004df009830129402450046f808ad010f8021340410007f400f9401e8403bc8075300e5c01c2c0374006c600d4c01a1803340064a00c5a0184402fa805db00b82016a002c78057700ac00152402998051d00a10013d00270004cc0097201298024a00482008e20118002278043e0085c0107c020780400007e400f8c01ea803c70077200eb001cf803920070c00de401b680361006ac00d28019f803340065200c78018a00309005fe00bd40175802e2005b000b3c0163002bc0056800aac01510029a0052200a24014080279004e2009a401310025a004a60092c01220023d0046c008bc011400222004360085001070020800402007ec00fa801ef003d20078c00ee801d8003a40073000e3801c100378006dc00d8801ac0034e0068800ce80198003260063800c50018500300005f000bb80172002dc005a800b280161002ba0056000aa00150002980052000a20014000278004e0009a001310025a004a40092801220023c0046c008b80114002200043400848010600206003fc007e000f9001ec003c80077800ec001d2003980071800e0001ba00368006b800d4001a20033c0066000c90018c0030c0060800be00176002e4005b000b400162002b80056000a90014e0029000510009f0013a0026c004c00096001280024400478008d001140022000430008400104001fc003e8007b000f2001dc003a80073000e2001bc00368006b000d20019c003280063000c20017c002e8005b000b20015c002a80054000a40014000270004c0009600124002380045000880010800200003e0007a000ec001c800380006c000d400198003100060000b800168002b00052000a0001300025000460008800100001f0003a00070000d000190002e00058000a80013000240004000078000e000180002c0004800080000e00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok95 : checkCodes 95 1 w95 = true := by decide +kernel
private theorem cover95 : Covered 95 95 := coveredOne (width_sound w95 ok95)
private def w96 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x351⟩,
  ⟨12, 0xdae22f0f4⟩,
  ⟨11, 0x6e24ba5206507f⟩,
  ⟨11, 0xc14af4d512119c25c3704d⟩,
  ⟨12, 0xdc34e72d91ef16a1140d90ac08a06f058044033⟩,
  ⟨15, 0xc770290c29a036304e807880c001390206036805c009c010a01c80308052008800e00168022⟩,
  ⟨14, 0x21272c0067011dc35e0aac22f075018e055c12a04140e6032c0b4028008f01fc0710194059013c04500f403400b40250078017⟩,
  ⟨14, 0x25993ce49651ad852b10a83760bc428b08e41f7070019205a814804a811003e00e403440c002c40a3025808a01fc07501ac063016c053013004500fc03800cc02d00a002300780190054010⟩,
  ⟨14, 0xeae191d3f38b7123a0740185853812344050e5c33b0bb42ab09c824008501ed07281aa0638174057414704cc121044010003c80e403600cc03000b602b00a30268091022408201e807401b4067018405b0158050012c046010803d00e403500c402d00a4025008801e006c0180050011003800a⟩,
  ⟨17, 0x10b532177097d834b214170816835fc171a0a11047381fdc0e62068b02ff016140a3804bf02368109007c603a801b900d08062a02ec016380a90050802660125008c0042e020000f58075c038601b100d0006400302017200b20055c0294013e0099804a0023a011300848040001ee00ee00730037801ac00cf006380304017400b300568029c0142009b004b00244011600860040801f400f000730037801ac00ce0063002f8016c00ae0053002800130009200460021000fc00780039001b000cc0060002e0015800a0004c002300100007800360019000b800500024001000068002c00120006⟩,
  ⟨18, 0x96170b19d19f4449230e1542db9099ac21150740c19cf05cdc151404d2411c3041c80f4d039300d69032780be802d0c0aaf0289c09ab024e408d0021bc081501f08077401cac06e701a9c066b018c805fd01728059b015b405420146404f30133404aa01220046801124042c0103c03f400f6803c100ea4039100dec036500d40033c00ca4031600c1002f200b8802d100b0402b200a8c029400a180278009ac025e009440245008e4022e008880217008340202007e001ee0079001db0074801c90070001b7006bc01a60067801960063c0187006000179005c8016b00590015d0055c0150005280144004f80138004c8012c0049c012100470011700444010c0041c0102003f400f9003d000ef003ac00e60038800de0036400d50034400cd0032400c50030400be002e800b6002cc00af002ac00a80029400a100278009b0025c009400244008e0022c0088002140082001fc007c001e40076001d00071001b8006c001a400660019000610017c005c00168005800154005300144004e00130004a0012000450010c0041000fc003d000ec0039000dc0035000cc0031000bc002d000ac00290009c002600090002200080001e00074001b0006400170005800140004800110003c000d00030000a000200007000140003⟩,
  ⟨24, 0x870c91086b1d0456bb02eb7c0232e301c329017844014292011a2f00fab600e17d00ccd300bb9600acfc00a076009599008c170083b2007c3a00758c006f87006a1500652200609c005c760058a500551f0051dc004ed4004c020049600046e900449900426d004062003e75003ca3003aea0039490037bc0036440034de00338800324300310d002fe4002ec8002db8002cb4002bba002aca0029e400290600283100276300269d0025de0025260024740023c90023220022820021e60021500020be002030001fa7001f22001ea1001e24001daa001d34001cc1001c51001be4001b7a001b13001aae001a4c0019ed0019900019350018dc0018860018310017df00178f0017400016f30016a800165f0016170015d000158c0015480015060014c600148700144900140c0013d100139600135d0013250012ee0012b800128300125000121d0011eb0011ba00118900115a00112c0010fe0010d10010a500107900104f001025000ffc000fd3000fab000f84000f5d000f37000f12000eed000ec9000ea5000e82000e60000e3e000e1c000dfb000ddb000dba000d9b000d7c000d5d000d3f000d21000d04000ce7000cca000cae000c92000c77000c5b000c41000c26000c0c000bf3000bd9000bc0000ba8000b8f000b77000b60000b48000b31000b1a000b04000aed000ad7000ac2000aac000a97000a82000a6d000a59000a44000a30000a1d000a090009f60009e30009d00009bd0009aa00099800098600097400096300095100094000092f00091e00090d0008fc0008ec0008dc0008cc0008bc0008ac00089d00088d00087e00086f0008600008510008420008340008250008170008090007fb0007ed0007e00007d20007c50007b70007aa00079d00079000078400077700076a00075e00075200074500073900072d00072100071600070a0006fe0006f30006e70006dc0006d10006c60006bb0006b00006a500069a00069000068500067b00067000066600065c00065200064800063e00063400062a00062100061700060e0006040005fb0005f10005e80005df0005d60005cd0005c40005bb0005b20005a90005a100059800059000058700057f00057600056e00056600055e00055600054d00054500053e00053600052e00052600051e00051700050f0005080005000004f90004f10004ea0004e30004db0004d40004cd0004c60004bf0004b80004b10004aa0004a300049d00049600048f00048900048200047b00047500046e00046800046200045b00045500044f00044800044200043c00043600043000042a00042400041e00041800041200040c0004060004010003fb0003f50003f00003ea0003e40003df0003d90003d40003ce0003c90003c30003be0003b90003b30003ae0003a90003a400039f00039900039400038f00038a00038500038000037b00037600037100036d00036800036300035e00035900035500035000034b00034600034200033d00033900033400033000032b00032700032200031e00031900031500031100030c0003080003040002ff0002fb0002f70002f30002ee0002ea0002e60002e20002de0002da0002d60002d20002ce0002ca0002c60002c20002be0002ba0002b60002b20002af0002ab0002a70002a300029f00029c00029800029400029000028d00028900028600028200027e00027b00027700027400027000026d00026900026600026200025f00025b00025800025400025100024e00024a00024700024400024000023d00023a00023700023300023000022d00022a00022700022300022000021d00021a00021700021400021100020e00020b0002080002050002020001ff0001fc0001f90001f60001f30001f00001ed0001ea0001e70001e40001e10001de0001dc0001d90001d60001d30001d00001ce0001cb0001c80001c50001c30001c00001bd0001ba0001b80001b50001b20001b00001ad0001ab0001a80001a50001a30001a000019e00019b00019800019600019300019100018e00018c00018900018700018400018200017f00017d00017b00017800017600017300017100016f00016c00016a00016800016500016300016100015e00015c00015a00015700015500015300015100014e00014c00014a00014800014500014300014100013f00013d00013a00013800013600013400013200013000012e00012b00012900012700012500012300012100011f00011d00011b00011900011700011500011300011100010f00010d00010b0001090001070001050001030001010000ff0000fd0000fb0000f90000f70000f50000f30000f10000ef0000ee0000ec0000ea0000e80000e60000e40000e20000e00000df0000dd0000db0000d90000d70000d60000d40000d20000d00000ce0000cd0000cb0000c90000c70000c60000c40000c20000c00000bf0000bd0000bb0000ba0000b80000b60000b40000b30000b10000af0000ae0000ac0000aa0000a90000a70000a50000a40000a20000a100009f00009d00009c00009a00009900009700009500009400009200009100008f00008e00008c00008a00008900008700008600008400008300008100008000007e00007d00007b00007a00007800007700007500007400007200007100006f00006e00006c00006b00006a00006800006700006500006400006200006100006000005e00005d00005b00005a00005900005700005600005400005300005200005000004f00004e00004c00004b00004900004800004700004500004400004300004100004000003f00003e00003c00003b00003a00003800003700003600003400003300003200003100002f00002e00002d00002c00002a00002900002800002700002500002400002300002200002000001f00001e00001d00001c00001a00001900001800001700001500001400001300001200001100001000000e00000d00000c00000b00000a000008000007000006000005000004000002000001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok96 : checkCodes 96 1 w96 = true := by decide +kernel
private theorem cover96 : Covered 96 96 := coveredOne (width_sound w96 ok96)
private def w97 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨12, 0xed3⟩,
  ⟨11, 0x27c15d⟩,
  ⟨11, 0xc628488b0a1⟩,
  ⟨12, 0x9e53311c21210c608a05e⟩,
  ⟨12, 0xc7945c2811ae1370ea0b408c06d05303d⟩,
  ⟨14, 0x2ed820c044c0b4c20b064413d04040d302bc09101e4065014c04400d8029⟩,
  ⟨15, 0x47b117ee195021a031704ce07c00cd0159024c03f406d80bf014e0248040007000c40154025003f006c00b4012001c⟩,
  ⟨13, 0xba22c10e305292010cfc56824c0fd86e830c15a09a04541f20e106602e415009804501f80e406802f015409a04501f00dc06002a0120078032013⟩,
  ⟨16, 0xa2401cd90f970a9107ec064a052f046203c7034e02ec029c0259022001ef01c4019f017e01610146012f0119010600f400e300d400c600b900ad00a20098008e0085007c0074006c0065005e00580051004b00460040003b00360032002d002900240020001c001800150011000c⟩,
  ⟨15, 0x384aa8a5312a46046c30af812621f8837086160ae413a423b841507820ddc19b82fe05940a74139824e045608300f781d5037806940c8017c02d405640a4813902560474088010401f203b807200da01a0031c05f80b6015c029c050009901240230043008000f401d0037806a00ca018002d805700a601380250046008400fc01d8038006800c4016802a004e0090010801e0036006400b0013002000380058008⟩,
  ⟨16, 0xf5b05bbc381c28441f4f198c15881292104d0e810d0b0bd60ad209f40935088e07fb07790705069c063e05e9059b0554051204d6049e046a043a040d03e303bc0397037403540335031802fc02e202c902b1029b02850271025d024b023902280217020701f801ea01dc01ce01c101b501a9019d01920187017c01720168015f0155014c0144013b0133012b0123011c0114010d0106010000f900f300ec00e600e000db00d500d000ca00c500c000bb00b600b100ac00a800a3009f009b00960092008e008a00860083007f007b007800740071006d006a006700640060005d005a005700540051004f004c0049004600440041003f003c003a0037003500320030002e002b00290027002500230021001e001c001a00180016001400120010000e000d000b000900070005⟩,
  ⟨19, 0x7c9803959840a5059d9889820de7a1753c28250466807d4e0e19c19a102ef3056940a09012b402301041c407bf80ea601bc4034c40647c0bfc016ea02be0054280a1a8136e0256a0482408b3810cf0208203eec079e00ec501ca6037a006c100d210198a031b8060d00bca016fc02cd4057780aac014d6028b404f9009b90130402534048d008e9011720222c042f808340101601f8803de0079600ee201d3803960070a00dd401b2803560068e00ce201954031d0061f00c0a017b002e9805bb00b460163402bb0056000a96014d802910050e009f6013a0026a804c3009620128002470047e008da0117402270043e0085e01080020900404007ec00fa001ed803cd0078000ed001d38039b0071e00e0c01bc0036c006c200d5801a5803400066c00cac0190803170061a00c10017d002f1005d000b78016b002cd0058800aec0159802ab0054600a6801490028b00506009ec013a0026c004ca00978012b802500049200908011d802350045c008a001108021b0042a00838010400202003f8007dc00f8801eb003ca0078000ed001d5003a00072800e2801c000376006d800d8801ac0034e0068800ce80198003280063c00c50018600302005f400bc00174002e0005b000b380163002be0056c00ab801530029e0052c00a38014300280004f0009c0013400262004b4009500126002440047c008e001180022a0044400870010b00210004100080800fe001f6003e0007a800f1001dc003ac0074000e6001c600380006e800da001ae003500069000cf00198003240063800c400182002fc005e000ba0016e002d00059000af0015a002a80054000a60014600284004f8009c0013400260004a80093001220023800460008a0011000218004200081000fe001f4003d80079000ee001d4003980071000de001b4003580069000ce00194003180061000be00174002e0005a000b000158002a00052000a20013c00268004b00094001200023000440008600104001f8003e00078000e8001c800370006c000d00019000310005e000b800160002b00052000a0001300024000460008400100001f0003a00070000d000190002e00058000a00013000240004000078000d000180002c0004800080000c00014000200002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok97 : checkCodes 97 1 w97 = true := by decide +kernel
private theorem cover97 : Covered 97 97 := coveredOne (width_sound w97 ok97)
private def w98 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨10, 0x22e⟩,
  ⟨11, 0x11eccf8d2⟩,
  ⟨13, 0x201036a0dd8440164074⟩,
  ⟨11, 0x7986827d0aa0f516c22433049⟩,
  ⟨12, 0xc094e72f520c18412c0ee0bf09b07e067053041030⟩,
  ⟨13, 0x154b3db12446542600ee860827e10c071830814c08f03d81a80b604d02080d8056021⟩,
  ⟨14, 0x2941324073d13fc3c30be8270082c1bd060014f0498104039c0ce02e00a5025008401dc06a017c055012c04200e803200ac0240078017⟩,
  ⟨15, 0x31231604185e214431f84f6082a0dc817b8295048e081c0e881a302f6056409d8120021203cc07000cf017e02c405180970118020403b806e00cc017802b004f0090010801e0036006200b00138022003a006400a000f⟩,
  ⟨15, 0x3ff3a30f282a37d054f88870e2e182829f049d08360ec01ab030a05900a3c12e0230041007940e281a8031a05d40af814a026e049808b010601f003ac06f00d3019002f405980aa014202640488089010401ec03a006e00d0018802e805700a401340248044008000ec01b8033005e00b001400240042007800d001700280044006800a⟩,
  ⟨15, 0x3ccbb5bf449264389d590231b4a2f2852d893710921e0c36e864e0ba6159c28404b408d010941f383b006fa0d3c19202fd05b00ad814b827904bc09101160215040007b00ec81c6036a06940ca818702f205ac0af0152028c04ec098012602380448084810001ee03bc07380e001b0034406500c3017a02dc05800ab014a027c04d0095011e0228043008100f801e003a006f00d6019c031805f00b8016002a0051009c01280238044008200f801d8038006a00c8017802d0054009c01280220040007400d8019002c0050009000f001a002c0048006⟩,
  ⟨19, 0xabf78393c43e2c8551c0811c0cf9c15aa82524040ec073300ced0176f02ad204ec8091c810f101fa403b5006f900d27018e202f30059a80aac0145c026e804a7808eb0111e020e403f48079e00eb001c54036b8069c00cca018c002ff005cf00b44015e002a78052800a0601380025f0049d008fc011800222004280081c00fd001ee003c40075a00e5c01c10036d006b400d18019a003220062000bfc0177802df005a000b040159002a40052c00a24013e0026f004c60095c01258024000468008a8010f80215004160080400fb801ee003c80076c00e9801ca00384006e400d8801a9003440066800c98018b00308005f400bb80170002d20058c00ae00156002a00052800a20013f00272004cc0097001280024600478008c801140021e00428008280101001f8003dc0079800ee001d4003980071000dd001b2003540068800ce00194003180061000be00176002dc005a000b00015a002a40053000a30014000270004c80096001260024000468008a0010e0021000408007f000f8001e4003b00074000e2001b8003600069000ce0019000310005f000ba0016c002c00056000a80014400278004d00096001240023000440008400100001f0003c00074000e0001b0003400064000c000170002c00056000a4001380025000460008400100001e000380006c000c800170002a000500009000110001e0003400060000a000100001c000280003⟩,
  ⟨21, 0xc34001bda0081cc42dbfe11a6f872e983069e14e8609326841a901da220d7fb0632582dd001549609f0504a8f8231701091a07d8c03b9d81c6040d8940678503192017c6c0b6c2057ec02a5a8146dc09dd604c4c024eb811e2008ab60434d020ae80fe1807b9203c2201d4800e44406f480364901a7e80cefc0651e0316c0182a80bd2805c9202d510163200adfc05546029ce0148100a0f004efa026c5013090095980497e0241d011c0008ba0044aa021c60109d8082d00406201fb200f9b007af403c9001dd600eb38073ec0392201c2b00de3006d940360a01aa800d268067d00333c0194900c7b006294030ac0180800bde805dc802e54016e300b4e80596402c2c015d500aca80555802a30014dc00a500051980285a013f5009df004e20026a60131f00976004ae80251201258009140047e8023980119e008b900451802236010f000863804278020ea0104e0081380400001fb400fb5007c8003db001e9000f2500781003b8001d7c00e9d0073e80397001c7800e1d006ff00378001b8400da4006c38035a801a9a00d310068b0033e8019be00cc500655003240018ee00c5d006220030ac0182600bfb005f1802f300176800b9d005c3802dc0016b400b4400597002c640160800aef0056d002b180156400a9e005450029d8014c600a500051e8028a80143000a05004f98027840139e009be004d680266c0131400979004b480256001290009380049400246001210008f90047480236801196008bc00456802278011200088200439802194010ae008490041e0020b8010420081300403001fe400fd8007df003e9001f1400f72007ad003d0001e5000f100077c003b8001d9000eb00074d003a0801cd800e560071f0038a001c2400dfc006f400374801b7800da8006c90035f801ad000d54006a00034b001a3000d04006780033700199400cb600651003240018f800c6a0062c0031180186800c2200608002ff8017d800bda005e4002ee00174c00b94005c2002dd0016c400b52005a1002cc80164000b1000580002bc0015c400ad200561002ac80154800a94005420029d8014cc00a58005250028e80145800a1e00508002808013e8009e6004ec00272801378009ae004d00026480130c00978004b5002578012a0009440049b0024a80123800910004820023e0011d4008de0046900231801174008ae00451002258011140087e00439002198010b800850004220020e80105c008220040c00203001004007f6003f6001f8000fac007cc003e0001ed800f58007a2003cb001e3000f0400778003b7001d9000eb400750003a3001cf000e64007280038f001c5000e18007020037c001bb800dcc006dc00369001b2800d80006b600357001a9000d380069200345001a0800cf0006700033300197800cac0064c003220018f000c680062a0031100186800c240060a003010017e800be4005ea002f100176000ba4005ca002e10016e800b64005aa002d100166800b240058c002c20015f000ae80056c002b300157800aac00550002a400150000a74005320029600149000a3c005160028800142000a04004fa0027a0013b0009cc004de0026c00134800994004c40025f0012d800960004aa002510012700092c0049000245001208008f800476002380011a8008c80045e0022b00114000894004440021f0010e0008640042c0021300108000834004140020700102000808003fe001fc000fc8007d8003e6001f0000f70007ac003d0001e5000f1000780003ba001da000eb800754003a4001cf000e60007280038e001c4000e10006fc0037a001ba000db8006d400364001b0000d68006ac00350001a5000d18006800033c0019b000cc8006580032800192000c78006340031400188000c280060c003020017e000be0005e8002ee00175000b98005c0002dc0016c000b480059c002ca00162000b0000578002b800159000ab800554002a600151000a70005300029400148000a3000510002820013f0009e8004ec00272001370009a8004cc002600012e000960004a8002500012600092000488002400011e0008e00046800230001160008a000448002200010e0008600042800210001060008200040c00202000ff0007e8003ec001f2000f70007a8003cc001e2000f0000770003b0001d4000e800073000394001c6000e10006f800374001b8000da0006c000358001aa000d30006880033c0019a000cc000650003200018e000c50006180030400180000be0005e0002ec00172000b70005b0002d000164000b1000578002b400158000aa0005480029c0014a000a4000510002840013e0009d0004e00026800132000970004a800250001240009100047800238001180008b000448002200010c0008500041800208001000007f0003e8001f0000f4000790003b8001d8000e800073000388001c0000dc0006d000360001a8000d20006700033000190000c6000620003000017c000ba0005c0002d800164000b0000570002a800150000a400051000280001380009a0004c000250001240009000046000228001100008400041000200000fc0007a0003c0001d8000e400070000370001a8000d00006600032000180000bc0005c0002d000158000a80005200028000130000940004800023000108000800003e0001e0000e80006c00034000190000c00005c0002a0001400009800048000220000f00007000034000180000b000050000200000e00006000028000100000400001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok98 : checkCodes 98 1 w98 = true := by decide +kernel
private theorem cover98 : Covered 98 98 := coveredOne (width_sound w98 ok98)
private def w99 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨11, 0x49e⟩,
  ⟨10, 0xb5d1e⟩,
  ⟨13, 0x136a19f06481d8091⟩,
  ⟨13, 0x8c4909845c16407a82bc0fc058⟩,
  ⟨12, 0xcf74b52bd1db15a1070cd0a208006504e03a⟩,
  ⟨13, 0x28f86fa2078b2042219c0a504381c00bc04f02140e005e0278104068027⟩,
  ⟨13, 0x225e80328d8eb45a82450ef06482ac12708003801880ad04c821c0ee06902e014408c03d01a00ac04601b⟩,
  ⟨15, 0x1d55c9d58a830e201504212036305b009b810d81d9034405d40a7012c021e03d807000cc017402a804d808e010201d8036006200b201440248042007600d401700290046007400c0012⟩,
  ⟨16, 0x803f1d5e10590b37087706c1059604bc04170396032d02d802900252021e01f001c801a501850169014f01380123011000fe00ee00df00d100c400b800ac00a20098008e0086007d0076006e00670060005a0054004e00490043003e003900350030002c002800230020001c001800140010000c⟩,
  ⟨20, 0xe8126044b00224d016b2010dd00d5b00b0300957008150071a00652005ae00525004b10044e003f8003ad0036a0032f002fb002cb002a000279002550023400216001fa001e1001c9001b20019e0018a00178001670015700147001390012b0011f0011200107000fc000f1000e7000de000d4000cc000c3000bb000b4000ac000a50009e00098000910008b00085000800007a00075000700006b00066000610005d0005800054000500004c0004800044000410003d000390003600033000300002c000290002600023000200001e0001b000180001500013000100000d0000b00008⟩,
  ⟨16, 0xd0ba5a27393b29c720cf1af216d113c011630f810df80cb30ba00ab509ea0939089d08120797072706c30668061405c805820541050604ce049a046a043d041303eb03c603a30382036203440328030d02f402dc02c502af029a028502720260024e023d022d021d020e01ff01f101e401d701ca01be01b201a7019c01910187017d0173016a01610158014f0147013f0137012f0128012001190112010c010500ff00f800f200ec00e600e100db00d600d100cb00c600c100bc00b800b300af00aa00a600a1009d009900950091008d008900860082007e007b007700740071006d006a006700640061005e005b0058005500520050004d004a0048004500420040003d003b0038003600340031002f002d002b00290026002400220020001e001c001a00180016001400120010000e000c000b000900070004⟩,
  ⟨18, 0xfffd58bf93d3b4b106229b8718a1809c5352125d841a70ed3c360e0c68c2ddd0aa6c27c409510230d0844c1f4c076c81c3d06ba819b306254178e05a6815b805398142204da812bf048781186043dc107103fc40f7903c180e99038c80dd0035c80d190330c0c72030900bd902e440b4c02c280aca02a340a520286409e3026b8097b02528091a023b008c002250086b02108081b01fd407d001eb0078901da0074701c9c070801ba406cc01abc0693019e0065e01910062a0184805fa0178805cb016d4059f01624057401580054c014e00525014480500013b804dc0132c04ba012a8049901224047a011a8045b01134043e010c0042201050040700fe803ed00f8003d300f1c03bb00ebc03a300e60038c00e04037600dac036100d58034c00d08033800cb8032400c6c031200c2002ff00bd802ed00b9402dc00b5002cb00b0c02bb00acc02ab00a8c029b00a50028c00a14027e009dc026f009a002620096c025400934024700900023a008d0022d0089c02210086c02150083c02090081001fe007e001f3007b401e80078801dd0076001d30073801c90071001bf006e801b5006c001ab0069c01a20067401990065001900062c01870060c017e005e80176005c8016e005a8016600588015e00568015600548014e0052801470050c013f004f00138004d40131004b8012a0049c012300480011d0046401160044c01100043001090041801030040000fd003e800f7003d000f1003b800eb003a000e50038800e00037400da0035c00d40034800cf0033000ca0031c00c50030800bf002f400ba002e000b5002cc00b1002b800ac002a400a70029400a200280009e0026c00990025c009500248009000238008c00228008800214008300204007f001f4007b001e40077001d40073001c4006f001b4006b001a4006700194006400188006000178005c0016800590015c00550014c005100140004e00130004a001240047001140044001080040000fc003d000ec003a000e00037000d40033000c80030000bc002d000b0002a000a400270009800240008c002100080001e00074001b0006800190005c00160005000130004800100003c000d00030000b000240008000180005000100002⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok99 : checkCodes 99 1 w99 = true := by decide +kernel
private theorem cover99 : Covered 99 99 := coveredOne (width_sound w99 ok99)
private def w100 : List Code := [
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨1, 0x0⟩,
  ⟨16, 0xfdb0⟩,
  ⟨12, 0x8581a2⟩,
  ⟨12, 0xdb92b414c0b8⟩,
  ⟨16, 0xcddb04f9024a016000e9009f006b⟩,
  ⟨12, 0x9253c323f18711c0d50a307d05f045⟩,
  ⟨12, 0xa654cf30422219b1411010d10ac08e07506004e03e02e⟩,
  ⟨15, 0x19f7460b863408240be012581d70306051008980eb019402bc04c008400e6018c02a8049007c00d00150020⟩,
  ⟨14, 0x2d2636e47ea15e44200d182af09041ec06a81740520123040c0e803400bb02a0098022407b01bc0640168050012003f00e003100a80230074016⟩,
  ⟨14, 0x81f8fa128a077217504c00ff03690bdc29c0944213077c1b2062c169052c130046010203bc0dd03340be02c00a4026008d020c07a01c40690184059014804c011804000e803500bc02a00980210074018005000f⟩,
  ⟨18, 0x8829c3033063a010a6031b009da0208006e2017cc05390128c042800f08036b00c8402e000aa00276009240222007f801dd0070001a500630017600584014d004ec012a0046c010c003f800f10039400d90033c00c4002ec00b1002a000a0002600091002240082001f00075001bc006900190005e0016400540013c004b001180042000f8003a000d80032000b8002a0009c002400080001d0006800170004c001000034000a⟩,
  ⟨17, 0x83b492ce457281e860bb304ba41fa60d9205ed02a0012d2088203e081c700d1e061402d38152009e404a602300108807d203b501c280d640660030a017380b180550028b01380095c047e02280109807fc03d801da00e4806e40352019a00c6005f802e2016500ac80538028601380097004900236011200848040001f000f000748038401b400d3006680318018000ba005a002b8015000a3004f002600126008e0045002140102007c003c001d000e0006c00340019000c0005d002c8015800a4004f002600120008a0042001f800f000720037001a000c4005c002c00148009c00480022000f8007400360018000b000500022000f00068002c00100006⟩,
  ⟨19, 0x2ea120f85510dce1716823080385805e180a15811a101f4a03830065e00ba38156b027a2049b8089b0102301e5c0394806c680cd90186c02e84058c80a9b0144e026ec04ab808fa01146021440402807bd00ef401ce8037f006c500d1e019700315805fd00ba00169802bf0055800a66014400277004ce0095e01244023a004580087c010900205803f4007ba00f1801d88039c0071000dd001b08034f0067a00cb0018d8030b005f600bb0016e802ce0058000acc01528029800516009fc013980267004b80094001228023b0046000898010e00212004120080000fb001ed003ca0077000ea001cc00388006f000da001ac0034a0067800cb80190003120060800bd80175002dc005a000b10015c002ac0054000a5801450027e004e8009a8012f002540049400900011b0022c0044400868010800208003fc007d800f6001e4003b80075000e5001c200374006c800d6001a4003380065000c700186002fc005e000b80016a002c80057000ab001500029400508009e0013600260004a800920011e002300044800870010800204003f0007c000f2001d8003a00071000de001b0003500067000ca0018800300005e000b600164002b80054000a40014000270004c000920011c00228004300082000fc001e8003b00072000dc001a8003300062000c000170002c00054000a00013000250004600084000f8001e0003800068000c800170002a000500009000100001e0003400060000a000100001c000280003⟩,
  ⟨21, 0xd3b179e32f08cbec319c61324a87ca003482416ad609f9d84739c2025a0ea5006b91831b4c1718e0ac8e050e982614c11fb808844040b501ecd40eb1a07062035d1019d0c0c67005f7902dfe8162f80ab6a052df0281a0136cc096ae0491e02381811414086440415801fd200f814078f203b0001ccc00e10006dee035bb01a4680cda8064a8031480182300bd3805cbe02d790164d80af14055ec02a2e014b600a2c404ff80274d013518097f804abc024c301216808e6c0461802282010fe0085e8041f60207f01003007e4403e3e01eaf00f2180776403ae201d0c00e55007124037d601b8f00d9b006b780351001a3400cf100664403286018f600c5500618003030017d100bc5805d1c02e08016c300b4180590c02c0c015c900ac680554c02a32014e100a548051cc0287c01409009ea804e8c026e20134000987804b8002562012830092b0048a8023fc011d3008d40045f8022aa0112d008828043780216e01091008358041180204400ffe007ed003edc01f2a00f73007a8803cc001e2000ef000768003ac401d2400e730072a8038dc01c3400dfd006f080371401b5200d8d006b900355c01a7a00d23006848033bc019ac00cbd00652803230018e800c5c006228030b80182e00c00005f5002f500177c00ba8005c9002df4016d000b540059f802cac0162e00b0300577802b700159000ab500551802a40014fa00a6b0052c80291c0146c00a2400509802804013e0009e0004e78026f80135c0099e004c70025f8012dc0095e004a7802500012620092100489802410011ea008e70046c00232801178008ae0045000224c0110a0087800435002174010a0008430041b0020a4010380081000401801fdc00fd6007df003e9001f1c00f76007af003d1801e6000f1800781003bb001da800ebe00754003a4801cf800e68007290038f001c5000e12006ff0037a801bac00dc0006d600366001b0c00d72006af00352801a7000d24006890033f8019d800cda006640032d80194800c92006400031b8018b800c4a0061d0030a00182c00c06005fa002f90017a800bc4005d9002e880172400b82005b9002d88016a400b420059a002c900162800b060057b002ba0015b000aca0055d002ab00153c00a90005400029c8014c800a56005240028e80145800a1e00509002810013ec009e8004ee00273801384009b4004d30026680131c00980004ba0025a0012b40094e004a10024d8012540091e00489002418011f4008ee0047100235801194008be004590022a00113800890004430021e8010e0008640042d002138010880083800417002088010300080e00402001fe000fdc007e4003ed001f4000f8c007ba003d8001e9800f3800792003c4001e0000eec0076c003b1001d6000e9c007460039e001cc800e54007200038b001c3800e08006fa00379001ba000dc0006d600367001b1800d78006b400355001a8800d340069000344001a0000cf0006700033300197800cac0064e003230018f800c6c0062e0031300187000c2c0060e003030017f800bec005ee002f300177800bac005ce002e400170000b70005b0002d500168800b3400592002c600161000af800576002b70015a000ac00055a002a900153000a880053e0029b0014c000a50005220028d00145000a1c00506002800013e0009e4004ec00273001378009b0004d2002650013100097c004b8002590012a8009480049e0024c0012480091800486002400011e8008e80046e00234001180008b40045600228001128008880043e0021c0010c8008580042600210001068008280041000205001010007fc003f8001fa000fb8007d0003e2001ee000f60007a4003cc001e4000f0800778003b8001d9000eb000750003a2001ce000e60007240038e001c4000e08006fc00378001ba000db8006d400364001b0000d68006ac00350001a6000d18006840033e0019c000cd00065c0032a00193000c80006380031600189000c38006100030400180000be8005ec002f200177000ba0005c8002e00016d000b58005a4002ce00165000b1000580002bc0015c000ad00055c002aa00153000a880053c0029a0014a000a40005180028800142000a00004f8002780013a0009c0004d80026800131000978004b400256001290009380049400246001210008f800474002360011a0008c000458002280011200088000438002180010a000840004180020800102000808003fc001fa000fb0007c8003dc001ea000f4000790003c0001dc000ec000758003a4001ce000e500071800388001c0000de0006e00036c001b2000d70006a800350001a4000d00006700033400196000c90006400031800188000c3000608002fc0017c000bc0005d0002e40016e000b50005a0002c800160000af000568002b000154000a80005380029400148000a20005000027c0013a0009c0004d0002640012e000960004a00024c001220008f000470002300011600089000440002180010a0008300041000200000fe0007e0003e0001ec000f2000780003b0001d4000e600072000380001bc000dc0006c000358001a4000d00006700032800190000c40006100030000178000ba0005b0002d000164000ae000560002a80014c000a400051000278001380009a0004b000250001240008e000460002280010c00084000410001f8000f80007a0003c0001d0000e400070000360001a8000d00006600031000180000bc0005c0002c000158000a80005200027000130000940004800023000108000800003e0001e0000e80006c00034000190000c00005c0002a0001400009800048000220000f00007000034000180000b000050000200000e00006000028000100000400001⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem ok100 : checkCodes 100 1 w100 = true := by decide +kernel
private theorem cover100 : Covered 100 100 := coveredOne (width_sound w100 ok100)
private theorem allWidths : Covered 13 100 := (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered cover13 cover14) cover15) (joinCovered (joinCovered cover16 cover17) cover18)) (joinCovered (joinCovered (joinCovered cover19 cover20) cover21) (joinCovered cover22 cover23))) (joinCovered (joinCovered (joinCovered (joinCovered cover24 cover25) cover26) (joinCovered (joinCovered cover27 cover28) cover29)) (joinCovered (joinCovered (joinCovered cover30 cover31) cover32) (joinCovered cover33 cover34)))) (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered cover35 cover36) cover37) (joinCovered (joinCovered cover38 cover39) cover40)) (joinCovered (joinCovered (joinCovered cover41 cover42) cover43) (joinCovered cover44 cover45))) (joinCovered (joinCovered (joinCovered (joinCovered cover46 cover47) cover48) (joinCovered (joinCovered cover49 cover50) cover51)) (joinCovered (joinCovered (joinCovered cover52 cover53) cover54) (joinCovered cover55 cover56))))) (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered cover57 cover58) cover59) (joinCovered (joinCovered cover60 cover61) cover62)) (joinCovered (joinCovered (joinCovered cover63 cover64) cover65) (joinCovered cover66 cover67))) (joinCovered (joinCovered (joinCovered (joinCovered cover68 cover69) cover70) (joinCovered (joinCovered cover71 cover72) cover73)) (joinCovered (joinCovered (joinCovered cover74 cover75) cover76) (joinCovered cover77 cover78)))) (joinCovered (joinCovered (joinCovered (joinCovered (joinCovered cover79 cover80) cover81) (joinCovered (joinCovered cover82 cover83) cover84)) (joinCovered (joinCovered (joinCovered cover85 cover86) cover87) (joinCovered cover88 cover89))) (joinCovered (joinCovered (joinCovered (joinCovered cover90 cover91) cover92) (joinCovered (joinCovered cover93 cover94) cover95)) (joinCovered (joinCovered (joinCovered cover96 cover97) cover98) (joinCovered cover99 cover100))))))
theorem solution : OMA.R_mo_80550_R1_H1_R1.H1 := by
  intro w hl hu i r t s hw hi hir
  dsimp only
  intro good bound _
  simp only [← rising_eq] at good ⊢
  exact allWidths w hl hu i r t s hw hi hir good bound
end Dec02Mo80550
theorem h1_proof : OMA.R_mo_80550_R1_H1_R1.H1 := Dec02Mo80550.solution
end Wrap1

namespace Wrap2

open Finset

namespace OMA.Mo80550

private def rising (w z : ℕ) : ℕ := ∏ j ∈ range w, (z + j + 1)

private theorem rising_eq_factorial_mul_choose (w z : ℕ) :
    rising w z = w.factorial * (z + w).choose w := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  simp only [rising, Nat.add_right_comm z]

private theorem rising_pos (w z : ℕ) : 0 < rising w z := by
  exact Finset.prod_pos (fun _ _ => by omega)

private theorem square_le_two_pow_half {w : ℕ} (hw : 100 < w) : w ^ 2 ≤ 2 ^ (w / 2) := by
  have hgrow (n : ℕ) (hn : 50 ≤ n) : (2 * n + 1) ^ 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      nlinarith [Nat.mul_le_mul_left n (show 2 ≤ n by omega)]
  exact (Nat.pow_le_pow_left (show w ≤ 2 * (w / 2) + 1 by omega) 2).trans
    (hgrow (w / 2) (by omega))

private theorem factorization_mul_pow (a b w p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b ^ w).factorization p = a.factorization p + w * b.factorization p := by
  rw [Nat.factorization_mul ha (pow_ne_zero _ hb), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- A prime at least as large as the width divides at most one factor. -/
private theorem factorization_rising_of_large_prime {w s r p : ℕ} (hp : w ≤ p) (hr : r < w)
    (hd : p ∣ s + r + 1) : (rising w s).factorization p = (s + r + 1).factorization p := by
  unfold rising
  rw [Nat.factorization_prod (fun j _ => show s + j + 1 ≠ 0 by omega),
    Finsupp.finsetSum_apply]
  apply Finset.sum_eq_single r
  · intro j hj hjr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdj).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm
    have hmod' : j ≡ r [MOD p] :=
      (hmod.add_right_cancel' 1).add_left_cancel' s
    have hjp := (mem_range.mp hj).trans_le hp
    exact hjr (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hjp, Nat.mod_eq_of_lt (hr.trans_le hp)]
      using hmod')
  · exact fun h => (h (mem_range.mpr hr)).elim

/-- Sending a prime to half its predecessor is injective, including at the prime two. -/
private theorem card_primeFactors_le_half {w k : ℕ}
    (h : ∀ p ∈ k.primeFactors, p < w) : k.primeFactors.card ≤ w / 2 := by
  rw [← card_range (w / 2)]
  apply Finset.card_le_card_of_injOn (fun p : ℕ => (p - 1) / 2)
  · intro p hp
    have hpw := h p hp
    have hp₂ := (Nat.prime_of_mem_primeFactors hp).two_le
    change (p - 1) / 2 ∈ range (w / 2)
    exact mem_range.mpr (by omega)
  · have shape (p : ℕ) (hp : p ∈ k.primeFactors) : p = 2 ∨ p % 2 = 1 := by
      by_cases htwo : p = 2
      · exact Or.inl htwo
      · obtain ⟨a, ha⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two htwo
        exact Or.inr (by omega)
    intro p hp q hq he
    have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
    have hq' := (Nat.prime_of_mem_primeFactors hq).two_le
    have hs := shape p hp
    have hs' := shape q hq
    dsimp only at he
    omega

/-- The bound on the left endpoint suffices to rule out equality. -/
private theorem no_equality (w i r t s : ℕ) (hw : 100 < w) (hwidth : i + 1 + r = w)
    (hir : i < r) (ht : (r - i) * t + w < (i + 1) ^ 2) :
    rising w t * (s + r + 1) ^ w ≠ rising w s * (t + i + 1) ^ w := by
  intro heq
  let x := t + i + 1
  let y := s + r + 1
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have hsmall : t + w < 2 ^ (w / 2) := by
    have hmul := Nat.mul_le_mul_right t (show 1 ≤ r - i by omega)
    rw [one_mul] at hmul
    exact (show t + w < (i + 1) ^ 2 by omega).trans_le
      ((Nat.pow_le_pow_left (show i + 1 ≤ w by omega) 2).trans (square_le_two_pow_half hw))
  have hsmall_prime (p : ℕ) (hp : p.Prime) : t + w < p ^ (w / 2) :=
    hsmall.trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hchoose (z : ℕ) : 0 < (z + w).choose w := Nat.choose_pos (by omega)
  change rising w t * y ^ w = rising w s * x ^ w at heq
  have hbinom : (t + w).choose w * y ^ w = (s + w).choose w * x ^ w := by
    apply Nat.mul_left_cancel (Nat.factorial_pos w)
    simpa only [rising_eq_factorial_mul_choose, Nat.mul_assoc] using heq
  -- The left binomial coefficient cannot supply a full width of any prime.
  have hdiv : x ∣ y := by
    apply (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mp
    intro p
    by_cases hp : p.Prime
    · have hval := congrArg (fun n : ℕ => n.factorization p) hbinom
      simp only [factorization_mul_pow _ _ _ _ (hchoose t).ne' hy.ne',
        factorization_mul_pow _ _ _ _ (hchoose s).ne' hx.ne'] at hval
      by_contra! h
      have hmul := Nat.mul_le_mul_left w (show y.factorization p + 1 ≤ x.factorization p by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hv : w ≤ ((t + w).choose w).factorization p := by omega
      have hv' : w / 2 ≤ ((t + w).choose w).factorization p := by omega
      have hpow : p ^ (w / 2) ≤ t + w :=
        (Nat.pow_le_pow_right hp.pos hv').trans
          (Nat.pow_factorization_choose_le (by omega))
      exact (not_le_of_gt (hsmall_prime p hp)) hpow
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨k, hyk⟩ := hdiv
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hyk
  have hprod : rising w s = rising w t * k ^ w := by
    apply Nat.mul_right_cancel (Nat.pow_pos hx : 0 < x ^ w)
    simpa only [hyk, mul_pow, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using heq.symm
  have hbinom_quotient : (s + w).choose w = (t + w).choose w * k ^ w := by
    apply Nat.mul_left_cancel (Nat.factorial_pos w)
    simpa only [rising_eq_factorial_mul_choose, Nat.mul_assoc] using hprod
  -- A large prime of k would contribute more through k^w than through the single factor y.
  have hprimes (p : ℕ) (hp : p ∈ k.primeFactors) : p < w := by
    by_contra! hpw
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have hpy : p ∣ y := hyk ▸ Nat.dvd_mul_left_of_dvd hpk x
    have hval := congrArg (fun n : ℕ => n.factorization p) hprod
    simp only [factorization_rising_of_large_prime hpw (show r < w by omega) hpy,
      factorization_mul_pow _ _ _ _ (rising_pos w t).ne' hk.ne'] at hval
    change y.factorization p = _ at hval
    rw [hyk, Nat.factorization_mul hx.ne' hk.ne', Finsupp.add_apply] at hval
    have hkp := hprime.factorization_pos_of_dvd hk.ne' hpk
    have hm := Nat.mul_le_mul_right (k.factorization p) (show w / 2 + 1 ≤ w by omega)
    rw [Nat.add_mul, one_mul] at hm
    have hm' := Nat.mul_le_mul_left (w / 2) (show 1 ≤ k.factorization p from hkp)
    rw [Nat.mul_one] at hm'
    have hv : w / 2 ≤ x.factorization p := by omega
    have hpow := (Nat.pow_le_pow_right hprime.pos hv).trans
      (Nat.le_of_dvd hx (Nat.ordProj_dvd x p))
    have hxt : x ≤ t + w := by dsimp [x]; omega
    exact (not_le_of_gt (hsmall_prime p hprime)) (hpow.trans hxt)
  have hkone : k ≠ 1 := by
    intro h
    have hst : s < t := by
      simp only [h, mul_one, x, y] at hyk
      omega
    have hlt : rising w s < rising w t :=
      Finset.prod_lt_prod_of_nonempty (fun _ _ => by omega) (fun _ _ => by omega)
        ⟨0, mem_range.mpr (by omega)⟩
    exact hlt.ne (by simpa [h] using hprod)
  -- Take the largest prime-power factor of the quotient.
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image k.primeFactors
    (fun p => p ^ k.factorization p) (Nat.nonempty_primeFactors.mpr (by omega))
  let q := p ^ k.factorization p
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hq : 2 ≤ q := calc
    2 ≤ p := hprime.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ q := Nat.pow_le_pow_right hprime.pos
      (hprime.factorization_pos_of_dvd hk.ne' (Nat.dvd_of_mem_primeFactors hp))
  have hk_le : k ≤ q ^ (w / 2) := calc
    k = ∏ a ∈ k.primeFactors, a ^ k.factorization a :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ ≤ ∏ _a ∈ k.primeFactors, q := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hpmax
    _ = q ^ k.primeFactors.card := by simp
    _ ≤ q ^ (w / 2) := Nat.pow_le_pow_right (by omega) (card_primeFactors_le_half hprimes)
  have hqpow : q ^ w ≤ s + w := by
    have hval := congrArg (fun n : ℕ => n.factorization p) hbinom_quotient
    rw [factorization_mul_pow _ _ _ _ (hchoose t).ne' hk.ne'] at hval
    change (p ^ k.factorization p) ^ w ≤ s + w
    rw [← pow_mul, Nat.mul_comm (k.factorization p) w]
    have hv : w * k.factorization p ≤ ((s + w).choose w).factorization p := by omega
    exact (Nat.pow_le_pow_right hprime.pos hv).trans
      (Nat.pow_factorization_choose_le (by omega))
  have hsw : s + w = x * k + i := by
    change s + r + 1 = x * k at hyk
    omega
  have hxt : x + i ≤ t + w := by dsimp [x]; omega
  have hqhalf : x + i < q ^ (w / 2) :=
    (hxt.trans_lt hsmall).trans_le (Nat.pow_le_pow_left hq _)
  have hbad : s + w < q ^ w := calc
    s + w = x * k + i := hsw
    _ ≤ (x + i) * k := by
      rw [Nat.add_mul x i k]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left i hk) _
    _ < q ^ (w / 2) * k := Nat.mul_lt_mul_of_pos_right hqhalf hk
    _ ≤ q ^ (w / 2) * q ^ (w / 2) := Nat.mul_le_mul_left _ hk_le
    _ ≤ q ^ w := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt_of_ge hqpow) hbad

end OMA.Mo80550

theorem h2_proof : OMA.R_mo_80550_R1_H1_R1.H2 := by
  unfold OMA.R_mo_80550_R1_H1_R1.H2
  intro w hw i r t s hwidth _ hir
  dsimp only
  intro _ ht _
  exact OMA.Mo80550.no_equality w i r t s hw hwidth hir ht
end Wrap2

theorem OMA.solution : OMA.R_mo_80550_R1.H1 :=
  OMA.R_mo_80550_R1_H1_R1.main Wrap1.h1_proof Wrap2.h2_proof
