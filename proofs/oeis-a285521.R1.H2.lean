import OMAReductions.R_oeis_a285521_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a285521.lean (author @Smart-turtle)
-- The declarations below are copied verbatim from that merged proof (only those this step uses), followed by this step's proof.

/-!
# Convex polygons in consecutive integer columns

Problem by Peter Kagey, OEIS A285521.
The integer chord test used to validate the small polygons is adapted
from the merged reduction oeis-a285521.R1 by Air-crypto.
-/



-- PolygonArmBound
section
namespace PolygonArm

def F : ℕ → ℤ
  | 0 => 1
  | t + 1 => F t + 1 + (t : ℤ) / 3

structure State where
  active : ℚ
  idle : ℚ
  age : ℕ
  s : ℤ
  p : ℤ
  deriving Repr, DecidableEq

def Valid (v : State) : Prop :=
  0 ≤ v.active ∧ v.active < 1 ∧ 0 ≤ v.idle ∧ v.idle < 1 ∧ 1 ≤ v.age

def width (v : State) : ℤ := (v.age : ℤ) + 1
def rise (v : State) : ℤ := ⌊(width v : ℚ) * v.idle⌋ + 1
def carry (v : State) : ℤ := if rise v = width v then 1 else 0
def nextFrac (v : State) : ℚ :=
  (rise v : ℚ) / (width v : ℚ) - (carry v : ℚ)

def advance (v : State) (keep : Bool) : State :=
  if keep then ⟨0, v.idle, v.age + 1, v.s + 1, v.p + v.s + 1⟩
  else ⟨nextFrac v, v.active, 1, v.s + carry v, v.p + v.s + rise v⟩

def endpoint (v : State) : ℤ := v.p + v.s + 1 + rise v
def cost (v : State) : List Bool → ℤ
  | [] => endpoint v
  | i :: tail => cost (advance v i) tail

def bit (f : ℚ) : ℤ := if 1/2 ≤ f then 1 else 0
def lag (v : State) : ℤ := if 2 ≤ v.age then 1 else 0
def phi (v : State) : ℤ := 3 * v.s + bit v.active + bit v.idle

private theorem bit_bounds (f : ℚ) : 0 ≤ bit f ∧ bit f ≤ 1 := by
  unfold bit
  split <;> omega

private theorem lag_bounds (v : State) : 0 ≤ lag v ∧ lag v ≤ 1 := by
  unfold lag
  split <;> omega

private theorem width_pos {v : State} (_h : Valid v) : 0 < width v := by
  unfold width
  omega

private theorem rise_bounds {v : State} (h : Valid v) : 1 ≤ rise v ∧ rise v ≤ width v := by
  have hd : (0 : ℚ) < width v := by exact_mod_cast width_pos h
  have lo : (0 : ℚ) ≤ (width v : ℚ) * v.idle := mul_nonneg hd.le h.2.2.1
  have hi : (width v : ℚ) * v.idle < width v := by
    simpa using mul_lt_mul_of_pos_left h.2.2.2.1 hd
  have h₀ := Int.floor_nonneg.mpr lo
  have h₁ := (Int.floor_lt (a := (width v : ℚ) * v.idle) (z := width v)).mpr hi
  unfold rise
  omega

private theorem raw_gt {v : State} (h : Valid v) :
    v.idle < (rise v : ℚ) / (width v : ℚ) := by
  have hd : (0 : ℚ) < width v := by exact_mod_cast width_pos h
  apply (lt_div_iff₀ hd).2
  simpa only [rise,Int.cast_add,Int.cast_one,mul_comm v.idle] using Int.lt_floor_add_one ((width v : ℚ) * v.idle)

private theorem valid_next {v : State} (h : Valid v) {i : Bool} : Valid (advance v i) := by
  obtain ⟨ha,ha',hb,hb',age⟩ := h
  have hv : Valid v := ⟨ha,ha',hb,hb',age⟩
  have hd : (0 : ℚ) < width v := by exact_mod_cast width_pos hv
  have hraw := raw_gt hv
  cases i
  · simp only [advance, Bool.false_eq_true, ↓reduceIte, Valid, nextFrac, carry]
    split_ifs with eq
    · simp [eq, ne_of_gt hd, ha,ha']
    · have le := (rise_bounds hv).2
      have lt : (rise v : ℚ) < width v := by exact_mod_cast (lt_of_le_of_ne le eq)
      have : (rise v : ℚ) / (width v : ℚ) < 1 := (div_lt_one hd).2 lt
      simp [le_trans hb hraw.le,this,ha,ha']
  · simp [advance,Valid,hb,hb']

private theorem high_rise {v : State} (h : Valid v) (hf : 1/2 ≤ v.idle) :
    2 ≤ rise v := by
  have ha : (2 : ℚ) ≤ width v := by
    have := h.2.2.2.2
    unfold width
    exact_mod_cast (show (2 : ℤ) ≤ (v.age : ℤ)+1 by omega)
  have hb := h.2.2.1
  have : (1 : ℚ) ≤ (width v : ℚ) * v.idle := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]
  have hh := (Int.le_floor (a := (width v : ℚ) * v.idle) (z := 1)).mpr (by simpa using this)
  unfold rise
  omega

private theorem phi_step {v : State} (h : Valid v) (i : Bool) :
    phi v + 1 + lag (advance v i) - lag v ≤ phi (advance v i) := by
  have hB := bit_bounds v.idle
  have hA := bit_bounds v.active
  have hl := lag_bounds v
  cases i
  · simp only [advance, Bool.false_eq_true, ↓reduceIte, phi, lag]
    have hg := rise_bounds h
    have hf := raw_gt h
    by_cases eq : rise v = width v
    · have hn := bit_bounds (nextFrac v)
      simp only [carry,eq,↓reduceIte]
      split_ifs <;> omega
    · have hnf : nextFrac v = (rise v : ℚ) / (width v : ℚ) := by simp [nextFrac,carry,eq]
      have hm : bit v.idle ≤ bit (nextFrac v) := by
        unfold bit
        rw [hnf]
        split_ifs <;> linarith
      simp only [carry,eq,↓reduceIte]
      by_cases ag : 2 ≤ v.age
      · simp [ag]; omega
      · have age : v.age = 1 := by have := h.2.2.2.2; omega
        have w : width v = 2 := by simp [width,age]
        have g : rise v = 1 := by omega
        have nf : nextFrac v = 1/2 := by rw [hnf,w,g]; norm_num
        have ofr : v.idle < 1/2 := by rw [w,g] at hf; norm_num at hf ⊢; exact hf
        have bz : bit v.idle = 0 := if_neg (not_le.mpr ofr)
        have bn : bit (nextFrac v) = 1 := if_pos (by rw [nf])
        simp [ag,bz,bn] <;> omega
  · simp only [advance, ↓reduceIte, phi]
    have hl' := lag_bounds (advance v true)
    have hb0 : bit 0 = 0 := by norm_num [bit]
    simp only [advance,↓reduceIte] at hl'
    rw [hb0]
    omega

def Inv (t : ℕ) (v : State) : Prop :=
  Valid v ∧ (t : ℤ) + lag v - 1 ≤ phi v ∧ -2 ≤ v.p - F t ∧
  (v.p - F t = -2 → v.active = 0 ∧ 1/2 ≤ v.idle ∧ 2 ≤ v.age)

private theorem inv_k {t : ℕ} {v : State} (h : Inv t v) :
    -1 ≤ v.s - (t : ℤ)/3 ∧
    (v.s - (t : ℤ)/3 = -1 → lag v = 0 ∧ bit v.active = 1 ∧ bit v.idle = 1) := by
  obtain ⟨_,hp,_,_⟩ := h
  unfold phi at hp
  have x := bit_bounds v.active
  have y := bit_bounds v.idle
  have z := lag_bounds v
  omega

private theorem high_of_bit {f : ℚ} (h : bit f = 1) : 1/2 ≤ f := by
  unfold bit at h
  split at h <;> first | assumption | omega

theorem inv_step {t : ℕ} {v : State} (h : Inv t v) (i : Bool) :
    Inv (t+1) (advance v i) := by
  obtain ⟨K,Ke⟩ := inv_k h
  obtain ⟨hv,hp,Q,Qe⟩ := h
  have hs := phi_step hv i
  refine ⟨valid_next hv, by push_cast; omega, ?_⟩
  have g := (rise_bounds hv).1
  cases i
  · change -2 ≤ v.p + v.s + rise v - F (t+1) ∧ _
    have hgt : v.s - (t : ℤ)/3 = -1 → 2 ≤ rise v := fun e =>
      high_rise hv (high_of_bit (Ke e).2.2)
    have hbad : v.p - F t = -2 → 0 ≤ v.s - (t : ℤ)/3 ∧ 2 ≤ rise v := by
      intro e
      obtain ⟨_,hi,ha⟩ := Qe e
      have lg : lag v = 1 := by simp [lag,ha]
      have notK : v.s - (t : ℤ)/3 ≠ -1 := fun eq => by have := (Ke eq).1; omega
      exact ⟨by omega,high_rise hv hi⟩
    have strict : -2 < v.p + v.s + rise v - F (t+1) := by
      rw [F]
      by_cases e : v.p - F t = -2
      · have := hbad e; omega
      · by_cases k : v.s - (t : ℤ)/3 = -1
        · have := hgt k; omega
        · omega
    exact ⟨strict.le, fun he => by change v.p + v.s + rise v - F (t+1) = -2 at he; omega⟩
  · change -2 ≤ v.p + v.s + 1 - F (t+1) ∧ _
    by_cases e : v.p - F t = -2
    · obtain ⟨_,hi,ha⟩ := Qe e
      have lg : lag v = 1 := by simp [lag,ha]
      have notK : v.s - (t : ℤ)/3 ≠ -1 := fun eq => by have := (Ke eq).1; omega
      exact ⟨by rw [F]; omega, fun _ => ⟨rfl,hi,by change 2 ≤ v.age+1; omega⟩⟩
    · refine ⟨by rw [F]; omega, fun he => ?_⟩
      change v.p + v.s + 1 - F (t+1) = -2 at he
      rw [F] at he
      have k : v.s - (t : ℤ)/3 = -1 := by omega
      exact ⟨rfl, high_of_bit (Ke k).2.2, by change 2 ≤ v.age+1; have := hv.2.2.2.2; omega⟩

theorem inv_endpoint {t : ℕ} {v : State} (h : Inv t v) : F (t+1) ≤ endpoint v := by
  obtain ⟨K,Ke⟩ := inv_k h
  obtain ⟨hv,_,Q,Qe⟩ := h
  have g := (rise_bounds hv).1
  simp only [endpoint,F]
  by_cases e : v.p - F t = -2
  · obtain ⟨_,hi,ha⟩ := Qe e
    have lg : lag v = 1 := by simp [lag,ha]
    have notK : v.s - (t : ℤ)/3 ≠ -1 := fun eq => by have := (Ke eq).1; omega
    have := high_rise hv hi
    omega
  · by_cases k : v.s - (t : ℤ)/3 = -1
    · have := high_rise hv (high_of_bit (Ke k).2.2); omega
    · omega

theorem inv_cost {t : ℕ} {v : State} (h : Inv t v) (steps : List Bool) :
    F (t+steps.length+1) ≤ cost v steps := by
  induction steps generalizing t v with
  | nil => exact inv_endpoint h
  | cons i tail ih =>
    simpa only [List.length_cons,cost, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (inv_step h i)

def shift (v : State) (a b : ℤ) : State := {v with p := v.p+a, s := v.s+b}

private theorem shift_step (v : State) (a b : ℤ) (i : Bool) :
    advance (shift v a b) i = shift (advance v i) (a+b) b := by
  cases i <;> simp [advance,shift,width,rise,carry,nextFrac] <;> constructor <;> ring

theorem shift_cost (v : State) (steps : List Bool) (a b : ℤ) :
    cost (shift v a b) steps = cost v steps + a + (steps.length+1 : ℕ)*b := by
  induction steps generalizing v a with
  | nil => simp [cost,endpoint,shift,rise,width]; ring
  | cons i tail ih =>
    simp only [cost,shift_step,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem lower (v : State) (hv : Valid v) (age : v.age = 1) (steps : List Bool) :
    v.p + (steps.length+1 : ℕ)*v.s + F (steps.length+2)-1 ≤ cost v steps := by
  let u := shift v (1-v.p) (-v.s)
  have h : Inv 1 u := by
    have ba := bit_bounds v.active
    have bb := bit_bounds v.idle
    refine ⟨hv, ?_, ?_, ?_⟩
    · simp [u,shift,phi,lag,age]; omega
    · change -2 ≤ v.p+(1-v.p)-F 1
      norm_num [F]
    · change v.p+(1-v.p)-F 1 = -2 → _
      norm_num [F]
  have out := inv_cost h steps
  simp only [u,shift_cost] at out
  rw [show 1 + steps.length + 1 = steps.length+2 by omega] at out
  push_cast at out ⊢
  linarith

theorem lower_high (v : State) (hv : Valid v) (age : v.age = 1)
    (hi : 1/2 ≤ v.active) (steps : List Bool) :
    v.p + (steps.length+1 : ℕ)*v.s + F (steps.length+3)-2 ≤ cost v steps := by
  let u := shift v (2-v.p) (-v.s)
  have h : Inv 2 u := by
    have bb := bit_bounds v.idle
    have hb : bit v.active = 1 := if_pos hi
    refine ⟨hv, ?_, ?_, ?_⟩
    · simp [u,shift,phi,lag,age,hb]; omega
    · change -2 ≤ v.p+(2-v.p)-F 2
      norm_num [F]
    · change v.p+(2-v.p)-F 2 = -2 → _
      norm_num [F]
  have out := inv_cost h steps
  simp only [u,shift_cost] at out
  rw [show 2 + steps.length + 1 = steps.length+3 by omega] at out
  push_cast at out ⊢
  linarith

def center : State := ⟨0, 0, 2, 0, 0⟩

theorem inv_center : Inv 0 center := by
  norm_num [Inv,Valid,center,phi,bit,lag,F]

theorem optimal_q {t : ℕ} {v : State} {steps : List Bool} (h : Inv t v)
    (optimal : cost v steps = F (t+steps.length+1)) : v.p - F t ≤ -1 := by
  let delta := F t - 1 - v.p
  have h' : Inv t (shift v delta 0) := by
    obtain ⟨hv,hphi,_,_⟩ := h
    refine ⟨hv,?_,?_,?_⟩
    · simpa [shift,phi,lag] using hphi
    · change -2 ≤ v.p + delta - F t
      dsimp [delta]; omega
    · change v.p + delta - F t = -2 → _
      dsimp [delta]; omega
  have bound := inv_cost h' steps
  rw [shift_cost,optimal] at bound
  simp only [mul_zero,add_zero] at bound
  dsimp [delta] at bound
  omega

theorem optimal_budget {t : ℕ} {v : State} {steps : List Bool} (h : Inv t v)
    (optimal : cost v steps = F (t+steps.length+1)) :
    (v.p - F t = -2 ∨ v.p - F t = -1) ∧
      -1 ≤ v.s - (t : ℤ)/3 ∧ v.s - (t : ℤ)/3 ≤ 1 := by
  have lowerQ := h.2.2.1
  have upperQ := optimal_q h optimal
  have g := (rise_bounds h.1).1
  refine ⟨by omega, (inv_k h).1, ?_⟩
  cases steps with
  | nil =>
    change endpoint v = F (t+1) at optimal
    rw [endpoint,F] at optimal
    omega
  | cons i tail =>
    have nextOpt : cost (advance v i) tail = F (t+1+tail.length+1) := by
      simpa only [cost,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using optimal
    have upper := optimal_q (inv_step h i) nextOpt
    rw [F] at upper
    cases i <;> simp only [advance,Bool.false_eq_true,↓reduceIte] at upper <;> omega

end PolygonArm
end

-- PolygonRunBounds
section
namespace PolygonArm

/-- The contribution of the unit edges in a central run. -/
def B (k w : ℕ) : ℤ := ((w:ℤ)-2)*k - ((w:ℤ)-2)*((w:ℤ)-1)/2

def C (d : ℕ) : ℤ := F (d+1)-1

/-- Excess over the common basic bound in either outward direction. -/
def D (k w : ℕ) : ℤ := B k w + F (k-w+1) - F (k-1)

private theorem triangle_step (w : ℤ) :
    (w-1)*w/2 = (w-2)*(w-1)/2 + (w-1) := by
  generalize hk : w/2 = k
  have hr : w = 2*k ∨ w = 2*k+1 := by omega
  rcases hr with e|e <;> rw [e] <;> ring_nf <;> omega

theorem B_step (k w : ℕ) : B k (w+1) = B k w + k-w+1 := by
  unfold B
  push_cast
  rw [show (w:ℤ)+1-2 = (w:ℤ)-1 by ring, show (w:ℤ)+1-1 = w by ring,
      triangle_step]
  ring

theorem D_two (k : ℕ) (hk : 2 ≤ k) : D k 2 = 0 := by
  simp [D,B,show k-2+1=k-1 by omega]

theorem D_step {k w : ℕ} (hw : w < k) :
    D k (w+1) = D k w + (k-w:ℕ) - ((k-w:ℕ):ℤ)/3 := by
  unfold D
  rw [B_step, show k-(w+1)+1 = k-w by omega,
      show F (k-w+1) = F (k-w)+1+((k-w:ℕ):ℤ)/3 by rfl]
  have h := Nat.cast_sub (R:=ℤ) (show w ≤ k by omega)
  omega

theorem D_mono {k u w : ℕ} (huw : u ≤ w) (hwk : w ≤ k) : D k u ≤ D k w := by
  induction w, huw using Nat.le_induction with
  | base => exact le_rfl
  | succ w huw ih =>
    have hw : w < k := by omega
    have lower := ih (Nat.le_of_lt hw)
    rw [D_step hw]
    have hz : (0:ℤ) ≤ ((k-w:ℕ):ℤ) := by positivity
    omega

theorem D_nonneg {k w : ℕ} (hw : 2 ≤ w) (hwk : w ≤ k) : 0 ≤ D k w := by
  have h := D_mono (k:=k) hw hwk
  rwa [D_two k (by omega)] at h

theorem D_three {k : ℕ} (hk : 3 ≤ k) : D k 3 = (k:ℤ)-1-((k:ℤ)+1)/3 := by
  have h := D_step (k:=k) (w:=2) (by omega)
  rw [D_two k (by omega)] at h
  change D k 3 = 0 + ((k-2:ℕ):ℤ) - ((k-2:ℕ):ℤ)/3 at h
  have hcast : ((k-2:ℕ):ℤ) = (k:ℤ)-2 := by omega
  rw [hcast] at h
  omega

theorem D_four {k : ℕ} (hk : 4 ≤ k) : (k:ℤ)-1 ≤ D k 4 := by
  have h := D_step (k:=k) (w:=3) (by omega)
  rw [D_three (by omega)] at h
  change D k 4 = (k:ℤ)-1-((k:ℤ)+1)/3 + ((k-3:ℕ):ℤ) - ((k-3:ℕ):ℤ)/3 at h
  have hcast : ((k-3:ℕ):ℤ) = (k:ℤ)-3 := by omega
  rw [hcast] at h
  omega

theorem D_large {k w : ℕ} (hw : 4 ≤ w) (hwk : w ≤ k) : (k:ℤ)-1 ≤ D k w :=
  (D_four (by omega)).trans (D_mono hw hwk)

theorem B_plus_C (k w : ℕ) : B k w + C (k-w) = D k w + F (k-1)-1 := by
  simp only [D,C]
  ring

theorem B_three (k : ℕ) : B k 3 = (k:ℤ)-1 := by norm_num [B]

/-- The integer triangular term agrees exactly with the half-product. -/
theorem B_twice (k w : ℕ) : 2*B k w = ((w:ℤ)-2)*(2*k-w+1) := by
  unfold B
  generalize he : (w:ℤ)/2 = m
  have hw : (w:ℤ) = 2*m ∨ (w:ℤ) = 2*m+1 := by omega
  rcases hw with e|e <;> rw [e] <;> ring_nf <;> omega

theorem F_growth (k : ℕ) (_hk : 0 < k) : F (k-1) ≤ C (k-1) := by
  unfold C
  rw [F]
  omega

end PolygonArm
end

-- PolygonArmGeometry
section

namespace PolygonArmGeometry

open PolygonArm

def frac (v : ℚ) : ℚ := v - (⌊v⌋ : ℤ)

theorem frac_bounds (v : ℚ) : 0 ≤ frac v ∧ frac v < 1 := by
  unfold frac
  constructor
  · exact sub_nonneg.mpr (Int.floor_le v)
  · linarith [Int.lt_floor_add_one v]

/-- The last vertex's height and slope on each chain, and their horizontal separation. -/
structure Frame where
  activeSlope : ℚ
  idleSlope : ℚ
  activeY : ℤ
  idleY : ℤ
  age : ℕ

def Frame.state (v : Frame) : State :=
  ⟨frac v.activeSlope, frac v.idleSlope, v.age,
   ⌊v.activeSlope⌋ + ⌊v.idleSlope⌋, v.activeY + v.idleY + (v.age : ℤ) * ⌊v.idleSlope⌋⟩

theorem Frame.valid (v : Frame) (ha : 1 ≤ v.age) : PolygonArm.Valid v.state :=
  ⟨(frac_bounds _).1, (frac_bounds _).2, (frac_bounds _).1, (frac_bounds _).2, ha⟩

def minRise (d : ℕ) (s : ℚ) : ℤ := ⌊(d : ℚ) * s⌋ + 1

theorem minRise_le {s : ℚ} {r : ℤ} {d : ℕ} (hd : 0 < d)
    (h : s < (r : ℚ) / (d : ℚ)) : minRise d s ≤ r := by
  have hp : (0 : ℚ) < d := by exact_mod_cast hd
  have hr := (lt_div_iff₀ hp).mp h
  have hf : ⌊(d : ℚ)*s⌋ < r := Int.floor_lt.mpr (by simpa [mul_comm] using hr)
  unfold minRise
  omega

theorem minRise_mono (d : ℕ) {s t : ℚ} (h : s ≤ t) :
    minRise d s ≤ minRise d t := by
  have hd : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  exact add_le_add_left (Int.floor_mono (mul_le_mul_of_nonneg_left h hd)) _

def stepWidth (v : Frame) (keep : Bool) : ℕ := if keep then 1 else v.age+1
def stepSlope (v : Frame) (keep : Bool) : ℚ := if keep then v.activeSlope else v.idleSlope

def Frame.advance (v : Frame) (keep : Bool) (r : ℤ) : Frame :=
  let s := (r : ℚ) / (stepWidth v keep : ℚ)
  if keep then ⟨s, v.idleSlope, v.activeY+r, v.idleY, v.age+1⟩
  else ⟨s, v.activeSlope, v.idleY+r, v.activeY, 1⟩

def Frame.greedy (v : Frame) (keep : Bool) : Frame :=
  v.advance keep (minRise (stepWidth v keep) (stepSlope v keep))

def Frame.finish (v : Frame) : ℤ :=
  v.activeY + v.idleY + minRise 1 v.activeSlope + minRise (v.age+1) v.idleSlope

private theorem minRise_one (s : ℚ) : minRise 1 s = ⌊s⌋+1 := by simp [minRise]

private theorem width_cast (v : Frame) : (width v.state : ℚ) = ((v.age+1 : ℕ) : ℚ) := by
  simp [width, Frame.state]

private theorem minRise_idle (v : Frame) :
    minRise (v.age+1) v.idleSlope = ((v.age : ℤ)+1)*⌊v.idleSlope⌋ + rise v.state := by
  rw [minRise, rise, width_cast]
  change ⌊((v.age+1 : ℕ) : ℚ)*v.idleSlope⌋ + 1 =
    ((v.age : ℤ)+1)*⌊v.idleSlope⌋ + (⌊((v.age+1 : ℕ) : ℚ)*frac v.idleSlope⌋+1)
  have hr : ((v.age+1 : ℕ) : ℚ)*v.idleSlope =
      ((((v.age : ℤ)+1)*⌊v.idleSlope⌋ : ℤ) : ℚ) +
      ((v.age+1 : ℕ) : ℚ)*frac v.idleSlope := by
    unfold frac
    push_cast
    ring
  rw [hr, Int.floor_intCast_add]
  ring

private theorem carry_of_frame (v : Frame) :
    ⌊(rise v.state : ℚ) / (width v.state : ℚ)⌋ = carry v.state := by
  set d := width v.state
  set r := rise v.state
  have hd : (0 : ℚ) < d := by
    change (0 : ℚ) < (width v.state : ℚ)
    rw [width_cast]
    positivity
  have hs : 0 ≤ (d : ℚ)*frac v.idleSlope ∧ (d : ℚ)*frac v.idleSlope < (d : ℚ) := by
    exact ⟨mul_nonneg hd.le (frac_bounds v.idleSlope).1,
      by simpa using mul_lt_mul_of_pos_left (frac_bounds v.idleSlope).2 hd⟩
  have hlo : 1 ≤ r := by
    have := Int.floor_nonneg.mpr hs.1
    change 1 ≤ ⌊(d : ℚ)*frac v.idleSlope⌋+1
    omega
  have hhi : r ≤ d := by
    have hh := Int.floor_lt.mpr hs.2
    change ⌊(d : ℚ)*frac v.idleSlope⌋+1 ≤ d
    omega
  change ⌊(r : ℚ) / (d : ℚ)⌋ = if r = d then 1 else 0
  split_ifs with he
  · simp [he, hd.ne']
  · apply Int.floor_eq_iff.mpr
    constructor
    · simpa using (div_nonneg (show (0 : ℚ) ≤ r by exact_mod_cast (by omega : 0 ≤ r)) hd.le)
    · have hrd : (r : ℚ) < (d : ℚ) := by exact_mod_cast (lt_of_le_of_ne hhi he)
      simpa using (div_lt_one hd).mpr hrd

theorem state_greedy (v : Frame) (keep : Bool) :
    (v.greedy keep).state = PolygonArm.advance v.state keep := by
  cases keep with
  | true =>
    simp only [Frame.greedy, stepWidth, stepSlope, ↓reduceIte, minRise_one, Frame.advance,
      Nat.cast_one, div_one, Frame.state, PolygonArm.advance, Int.floor_intCast, frac,
      sub_self]
    congr 1 <;> push_cast <;> ring
  | false =>
    have hw : ((v.age+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hraw :
        (minRise (v.age+1) v.idleSlope : ℚ) / ((v.age+1 : ℕ) : ℚ) =
        (⌊v.idleSlope⌋ : ℤ) + (rise v.state : ℚ) / (width v.state : ℚ) := by
      rw [minRise_idle, width_cast]
      push_cast
      field_simp
    have hf :
        ⌊(minRise (v.age+1) v.idleSlope : ℚ) / ((v.age+1 : ℕ) : ℚ)⌋ =
          ⌊v.idleSlope⌋ + carry v.state := by
      rw [hraw, Int.floor_intCast_add, carry_of_frame]
    have hfrac :
        frac ((minRise (v.age+1) v.idleSlope : ℚ) / ((v.age+1 : ℕ) : ℚ)) =
          nextFrac v.state := by
      rw [frac, hf, hraw]
      unfold nextFrac
      push_cast
      ring
    simp only [Frame.greedy, stepWidth, stepSlope, Bool.false_eq_true, ↓reduceIte, Frame.advance,
      Frame.state, PolygonArm.advance, hfrac, hf, Nat.cast_one, one_mul]
    rw [minRise_idle]
    simp only [Frame.state]
    congr 1 <;> ring

theorem state_finish (v : Frame) : endpoint v.state = v.finish := by
  rw [Frame.finish, minRise_one, minRise_idle]
  unfold endpoint
  change v.activeY + v.idleY + (v.age : ℤ)*⌊v.idleSlope⌋ +
    (⌊v.activeSlope⌋+⌊v.idleSlope⌋) + 1 + rise v.state =
      v.activeY + v.idleY + (⌊v.activeSlope⌋+1) +
        (((v.age : ℤ)+1)*⌊v.idleSlope⌋+rise v.state)
  ring

def Frame.Below (u v : Frame) : Prop :=
  u.age = v.age ∧ u.activeSlope ≤ v.activeSlope ∧ u.idleSlope ≤ v.idleSlope ∧
    u.activeY ≤ v.activeY ∧ u.idleY ≤ v.idleY

theorem Frame.le_self (v : Frame) : v.Below v :=
  ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Legal integer rises along a given chain assignment and at its shared endpoint. -/
inductive Realizes : Frame → List Bool → ℤ → Prop where
  | finish {v : Frame} {ra ri : ℤ} (ha : minRise 1 v.activeSlope ≤ ra)
      (hi : minRise (v.age+1) v.idleSlope ≤ ri) :
      Realizes v [] (v.activeY + v.idleY + ra + ri)
  | advance {v : Frame} {b : Bool} {tail : List Bool} {r s : ℤ}
      (hr : minRise (stepWidth v b) (stepSlope v b) ≤ r)
      (ht : Realizes (v.advance b r) tail s) : Realizes v (b :: tail) s

private theorem minRise_step_le {u v : Frame} {b : Bool} {r : ℤ} (h : u.Below v)
    (hr : minRise (stepWidth v b) (stepSlope v b) ≤ r) :
    minRise (stepWidth u b) (stepSlope u b) ≤ r := by
  rcases h with ⟨hage, has, his, _, _⟩
  have hw : stepWidth u b = stepWidth v b := by cases b <;> simp [stepWidth,hage]
  have hsl : stepSlope u b ≤ stepSlope v b := by cases b <;> simpa [stepSlope]
  rw [hw]
  exact (minRise_mono (stepWidth v b) hsl).trans hr

private theorem greedy_below {u v : Frame} {b : Bool} {r : ℤ} (h : u.Below v)
    (hr : minRise (stepWidth v b) (stepSlope v b) ≤ r) :
    (u.greedy b).Below (v.advance b r) := by
  have hmin := minRise_step_le h hr
  rcases h with ⟨hage, has, his, hay, hiy⟩
  have hw : stepWidth u b = stepWidth v b := by cases b <;> simp [stepWidth,hage]
  have hc : (minRise (stepWidth u b) (stepSlope u b) : ℚ) ≤ (r : ℚ) := by exact_mod_cast hmin
  have hdiv :
      (minRise (stepWidth u b) (stepSlope u b) : ℚ) / (stepWidth u b : ℚ) ≤
        (r : ℚ) / (stepWidth v b : ℚ) := by
    calc
      _ ≤ (r : ℚ) / (stepWidth u b : ℚ) :=
        div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = _ := by rw [hw]
  cases b with
  | false => exact ⟨rfl,hdiv,has,add_le_add hiy hmin,hay⟩
  | true => exact ⟨congrArg (·+1) hage,hdiv,his,add_le_add hay hmin,hiy⟩

theorem endpoint_le_realizes {v u : Frame} {moves : List Bool} {s : ℤ}
    (h : Realizes v moves s) (hu : u.Below v) : cost u.state moves ≤ s := by
  induction h generalizing u with
  | finish ha hi =>
    rcases hu with ⟨hage, has, his, hay, hiy⟩
    have ha' := (minRise_mono 1 has).trans ha
    have hi' := minRise_mono (u.age+1) his
    rw [hage] at hi'
    change endpoint u.state ≤ _
    rw [state_finish, Frame.finish, hage]
    omega
  | @advance v b tail r s hr ht ih =>
    change cost (PolygonArm.advance u.state b) tail ≤ s
    rw [← state_greedy]
    exact ih (greedy_below hu hr)

theorem cost_le_realizes {v : Frame} {moves : List Bool} {s : ℤ}
    (h : Realizes v moves s) : cost v.state moves ≤ s :=
  endpoint_le_realizes h v.le_self

/-- The endpoints belong to both chains and each internal column to its labeled chain. -/
def On (W : ℕ) (label : ℕ → Bool) (b : Bool) (i : ℕ) : Prop :=
  i ≤ W ∧ (i = 0 ∨ i = W ∨ label i = b)

def polygonEdgeSlope (f : ℕ → ℤ) (a b : ℕ) : ℚ := ((f b : ℚ) - (f a : ℚ)) / ((b : ℚ) - (a : ℚ))

def ConvexColumns (f : Bool → ℕ → ℤ) (label : ℕ → Bool) (W : ℕ) : Prop :=
  ∀ b i j k, i < j → j < k → On W label b i → On W label b j → On W label b k →
    polygonEdgeSlope (f b) i j < polygonEdgeSlope (f b) j k

structure Snapshot where
  color : Bool
  current : ℕ
  idle : ℕ
  prevActive : ℕ
  prevIdle : ℕ

def Snapshot.Compatible (u : Snapshot) (label : ℕ → Bool) (W : ℕ) : Prop :=
  u.prevActive < u.current ∧ u.prevIdle < u.idle ∧ u.idle < u.current ∧ u.current < W ∧
  On W label u.color u.prevActive ∧ On W label u.color u.current ∧
  On W label (!u.color) u.prevIdle ∧ On W label (!u.color) u.idle

def Snapshot.frame (u : Snapshot) (f : Bool → ℕ → ℤ) : Frame :=
  ⟨polygonEdgeSlope (f u.color) u.prevActive u.current, polygonEdgeSlope (f (!u.color)) u.prevIdle u.idle,
   f u.color u.current, f (!u.color) u.idle, u.current-u.idle⟩

def Snapshot.next (u : Snapshot) (keep : Bool) : Snapshot :=
  if keep then ⟨u.color, u.current+1, u.idle, u.current, u.prevIdle⟩
  else ⟨!u.color, u.current+1, u.current, u.idle, u.prevActive⟩

def Snapshot.rise (u : Snapshot) (f : Bool → ℕ → ℤ) (keep : Bool) : ℤ :=
  if keep then f u.color (u.current+1) - f u.color u.current
  else f (!u.color) (u.current+1) - f (!u.color) u.idle

theorem rise_of_bend {f : ℕ → ℤ} {a b c : ℕ} (hbc : b < c)
    (h : polygonEdgeSlope f a b < polygonEdgeSlope f b c) :
    minRise (c-b) (polygonEdgeSlope f a b) ≤ f c-f b := by
  apply minRise_le (Nat.sub_pos_of_lt hbc)
  rw [Nat.cast_sub hbc.le, Int.cast_sub]
  exact h

private theorem reflect_color (b : Bool) : Bool.not (Bool.not b) = b := by cases b <;> rfl

theorem Snapshot.frame_next (u : Snapshot) (f : Bool → ℕ → ℤ) (keep : Bool)
    (hi : u.idle < u.current) :
    (u.next keep).frame f = (u.frame f).advance keep (u.rise f keep) := by
  have hd : ((u.current+1 : ℕ) : ℚ) - (u.idle : ℚ) =
      ((u.current-u.idle+1 : ℕ) : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_sub hi.le, Nat.cast_one]
    ring
  have h1 : ((u.current+1 : ℕ) : ℚ) - (u.current : ℚ) = 1 := by
    push_cast
    ring
  cases keep
  · simp only [Snapshot.next, Snapshot.frame, Snapshot.rise, Frame.advance, stepWidth,
      Bool.false_eq_true, ↓reduceIte, reflect_color, Int.cast_sub, polygonEdgeSlope, hd,
      Nat.add_sub_cancel_left]
    congr 1
    omega
  · simp only [Snapshot.next, Snapshot.frame, Snapshot.rise, Frame.advance, stepWidth,
      ↓reduceIte, Nat.cast_one, div_one, Int.cast_sub, polygonEdgeSlope, h1]
    congr 1 <;> omega

theorem Snapshot.next_compatible {u : Snapshot} {label : ℕ → Bool} {W : ℕ}
    (h : u.Compatible label W) (hr : u.current+1 < W) (keep : Bool)
    (hm : label (u.current+1) = (if keep then u.color else !u.color)) :
    (u.next keep).Compatible label W := by
  rcases h with ⟨hpa,hpi,hio,hw,ha,hc,hi,ho⟩
  have hn := show On W label (if keep then u.color else !u.color) (u.current+1)
    from ⟨hr.le, Or.inr (Or.inr hm)⟩
  cases keep <;> simp only [Snapshot.next, Snapshot.Compatible, Bool.false_eq_true,
    ↓reduceIte, reflect_color] at hn ⊢
  · exact ⟨by omega,hpa,by omega,hr,ho,hn,ha,hc⟩
  · exact ⟨by omega,hpi,by omega,hr,hc,hn,hi,ho⟩

theorem Snapshot.rise_legal {u : Snapshot} {label : ℕ → Bool} {W : ℕ}
    {f : Bool → ℕ → ℤ} (hc : ConvexColumns f label W) (h : u.Compatible label W)
    (hr : u.current+1 < W) (keep : Bool)
    (hm : label (u.current+1) = (if keep then u.color else !u.color)) :
    minRise (stepWidth (u.frame f) keep) (stepSlope (u.frame f) keep) ≤ u.rise f keep := by
  rcases h with ⟨hpa,hpi,hio,hw,ha,hy,hi,ho⟩
  have hn := show On W label (if keep then u.color else !u.color) (u.current+1)
    from ⟨hr.le, Or.inr (Or.inr hm)⟩
  cases keep with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hn
    have hj : u.idle < u.current+1 := by omega
    have he : u.current+1-u.idle = u.current-u.idle+1 := by omega
    have hb := rise_of_bend hj (hc (!u.color) _ _ _ hpi hj hi ho hn)
    simpa [Snapshot.frame,stepWidth,stepSlope,Snapshot.rise,he] using hb
  | true =>
    simp only [↓reduceIte] at hn
    have hj : u.current < u.current+1 := by omega
    have hb := rise_of_bend hj (hc u.color _ _ _ hpa hj ha hy hn)
    simpa [Snapshot.frame,stepWidth,stepSlope,Snapshot.rise] using hb

theorem Snapshot.realizes_finish {u : Snapshot} {label : ℕ → Bool} {W : ℕ}
    {f : Bool → ℕ → ℤ} (hc : ConvexColumns f label W) (h : u.Compatible label W)
    (he : W = u.current+1) :
    Realizes (u.frame f) [] (f true W + f false W) := by
  rcases h with ⟨hpa,hpi,hio,hw,ha,hy,hi,ho⟩
  have hj : u.idle < W := by omega
  have hOn (b : Bool) : On W label b W := ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hA := rise_of_bend hw (hc u.color _ _ _ hpa hw ha hy (hOn _))
  have hI := rise_of_bend hj (hc (!u.color) _ _ _ hpi hj hi ho (hOn _))
  have hWa : W - u.current = 1 := by omega
  have hWi : W - u.idle = u.current-u.idle+1 := by omega
  rw [hWa] at hA
  rw [hWi] at hI
  have hh : Realizes (u.frame f) []
      ((u.frame f).activeY + (u.frame f).idleY +
        (f u.color W - f u.color u.current) +
        (f (!u.color) W - f (!u.color) u.idle)) :=
    Realizes.finish hA hI
  have hsum : f u.color W + f (!u.color) W = f true W + f false W := by
    cases u.color <;> simp [add_comm]
  convert hh using 1
  simp only [Snapshot.frame] at *
  omega

private theorem of_columns_aux {f : Bool → ℕ → ℤ} {label : ℕ → Bool} {W : ℕ}
    (hc : ConvexColumns f label W) (d : ℕ) (u : Snapshot)
    (h : u.Compatible label W) (hW : W = u.current+1+d) :
    ∃ moves : List Bool, moves.length = d ∧ Realizes (u.frame f) moves (f true W + f false W) := by
  induction d generalizing u with
  | zero =>
    exact ⟨[],rfl,Snapshot.realizes_finish hc h (by omega)⟩
  | succ d ih =>
    let keep : Bool := decide (label (u.current+1) = u.color)
    have hm : label (u.current+1) = (if keep then u.color else !u.color) := by
      dsimp [keep]
      split_ifs with hb
      · exact of_decide_eq_true hb
      · cases hlabel : label (u.current+1) <;> cases hcolor : u.color <;> simp_all
    have hstep : u.current+1 < W := by omega
    have hnext := Snapshot.next_compatible h hstep keep hm
    have hn : W = (u.next keep).current+1+d := by
      cases keep <;> simp [Snapshot.next] <;> omega
    obtain ⟨moves,hmoves,hr⟩ := ih (u.next keep) hnext hn
    rw [u.frame_next f keep h.2.2.1] at hr
    exact ⟨keep :: moves, by simp [hmoves], Realizes.advance (Snapshot.rise_legal hc h hstep keep hm) hr⟩

theorem of_columns {f : Bool → ℕ → ℤ} {label : ℕ → Bool} {W : ℕ}
    (hc : ConvexColumns f label W) (u : Snapshot) (h : u.Compatible label W) :
    ∃ moves : List Bool, moves.length = W-u.current-1 ∧
      Realizes (u.frame f) moves (f true W + f false W) :=
  of_columns_aux hc _ u h (by have := h.2.2.2.1; omega)

theorem cost_le_column_sum {f : Bool → ℕ → ℤ} {label : ℕ → Bool} {W : ℕ}
    (hc : ConvexColumns f label W) (u : Snapshot) (h : u.Compatible label W) :
    ∃ moves : List Bool, moves.length = W-u.current-1 ∧
      cost (u.frame f).state moves ≤ f true W + f false W := by
  obtain ⟨moves,hm,hr⟩ := of_columns hc u h
  exact ⟨moves,hm,cost_le_realizes hr⟩

theorem lower_of_columns {f : Bool → ℕ → ℤ} {label : ℕ → Bool} {W : ℕ}
    (hc : ConvexColumns f label W) (u : Snapshot) (h : u.Compatible label W)
    (ha : u.current-u.idle = 1) :
    (u.frame f).state.p + (W-u.current : ℕ)*(u.frame f).state.s +
        F (W-u.current+1) - 1 ≤ f true W + f false W := by
  obtain ⟨moves,hmoves,hcost⟩ := cost_le_column_sum hc u h
  have hD : moves.length+1 = W-u.current := by
    have := h.2.2.2.1
    omega
  have hF : moves.length+2 = W-u.current+1 := by omega
  have hA : (u.frame f).state.age = 1 := ha
  have hV := (u.frame f).valid (by change 1 ≤ u.current-u.idle; omega)
  simpa only [hD,hF] using (PolygonArm.lower (u.frame f).state hV hA moves).trans hcost

theorem lower_high_of_columns {f : Bool → ℕ → ℤ} {label : ℕ → Bool} {W : ℕ}
    (hc : ConvexColumns f label W) (u : Snapshot) (h : u.Compatible label W)
    (ha : u.current-u.idle = 1) (hf : 1/2 ≤ (u.frame f).state.active) :
    (u.frame f).state.p + (W-u.current : ℕ)*(u.frame f).state.s +
        F (W-u.current+2) - 2 ≤ f true W + f false W := by
  obtain ⟨moves,hmoves,hcost⟩ := cost_le_column_sum hc u h
  have hD : moves.length+1 = W-u.current := by
    have := h.2.2.2.1
    omega
  have hF : moves.length+3 = W-u.current+2 := by omega
  have hA : (u.frame f).state.age = 1 := ha
  have hV := (u.frame f).valid (by change 1 ≤ u.current-u.idle; omega)
  simpa only [hD,hF] using (PolygonArm.lower_high (u.frame f).state hV hA hf moves).trans hcost

end PolygonArmGeometry
end

-- PolygonRunGeometry
section
namespace PolygonRunGeometry

open PolygonArm PolygonArmGeometry

def riseAt (y : ℕ → ℤ) (a : ℕ) : ℤ := y (a+1)-y a

theorem slope_unit (y : ℕ → ℤ) (a : ℕ) :
    polygonEdgeSlope y a (a+1) = (riseAt y a : ℚ) := by
  simp [polygonEdgeSlope,riseAt,Nat.cast_add]

theorem consecutive_rises {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) {a : ℕ}
    (ha : On W word b a) (hb : On W word b (a+1)) (hc : On W word b (a+2)) :
    riseAt (f b) a + 1 ≤ riseAt (f b) (a+1) := by
  have hs := h b a (a+1) (a+2) (by omega) (by omega) ha hb hc
  rw [show a+2=a+1+1 by omega, slope_unit, slope_unit] at hs
  have : riseAt (f b) a < riseAt (f b) (a+1) := by exact_mod_cast hs
  omega

theorem rise_at_least {y : ℕ → ℤ} {a N : ℕ} {base : ℤ}
    (first : base ≤ riseAt y a)
    (hs : ∀ j, j+2 ≤ N → riseAt y (a+j)+1 ≤ riseAt y (a+j+1)) :
    ∀ j, j < N → base + j ≤ riseAt y (a+j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using first
  | succ j ih =>
    intro hj
    have h := hs j (by omega)
    have h' := ih (by omega)
    push_cast
    simp only [Nat.add_assoc] at h
    omega

theorem integrated_unit_run {y : ℕ → ℤ} {a N : ℕ} {base : ℤ}
    (rise : ∀ j, j < N → base+j ≤ riseAt y (a+j)) :
    ∀ j ≤ N, 2*(y (a+j)-y a) ≥ 2*(j : ℤ)*base+(j : ℤ)*((j : ℤ)-1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hs := rise j (by omega)
    have he := ih (by omega)
    unfold riseAt at hs
    simp only [Nat.add_assoc] at hs
    push_cast
    nlinarith only [hs,he]

theorem run_extrapolate {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (hc : ConvexColumns f word W) (b : Bool) {a K w : ℕ} {base : ℤ}
    (hw : 2 ≤ w) (hwK : w ≤ K)
    (hall : ∀ j ≤ w-1, On W word b (a+j))
    (hbase : base ≤ riseAt (f b) a) :
    f b a+(K : ℤ)*base+B K w ≤
      f b (a+(w-1)) + (↑(K-(w-1) : ℕ) : ℤ)*⌊polygonEdgeSlope (f b) (a+(w-2)) (a+(w-1))⌋ := by
  have hs : ∀ j, j+2 ≤ w-1 → riseAt (f b) (a+j)+1 ≤ riseAt (f b) (a+j+1) := by
    intro j hj
    apply consecutive_rises hc b
    · exact hall j (by omega)
    · simpa only [Nat.add_assoc] using hall (j+1) (by omega)
    · simpa only [Nat.add_assoc] using hall (j+2) hj
  have hr := rise_at_least hbase hs
  have hY := integrated_unit_run hr (w-1) le_rfl
  have oldSlope := hr (w-2) (by omega)
  have hi : a+(w-1) = a+(w-2)+1 := by omega
  have hfloor : ⌊polygonEdgeSlope (f b) (a+(w-2)) (a+(w-1))⌋ =
      riseAt (f b) (a+(w-2)) := by rw [hi,slope_unit,Int.floor_intCast]
  rw [hfloor]
  have hW1 : (↑(w-1 : ℕ) : ℤ) = (w : ℤ)-1 := by omega
  have hW2 : (↑(w-2 : ℕ) : ℤ) = (w : ℤ)-2 := by omega
  have hK : (↑(K-(w-1) : ℕ) : ℤ) = (K : ℤ)-(w : ℤ)+1 := by omega
  have hd : (0 : ℤ) ≤ (K : ℤ)-(w : ℤ)+1 := by omega
  have hmul := mul_le_mul_of_nonneg_left oldSlope hd
  rw [hW1] at hY
  rw [hW2] at hmul
  rw [hK]
  have hB := B_twice K w
  nlinarith only [hY,hmul,hB]

theorem B_two (K : ℕ) : B K 2 = 0 := by norm_num [B]

theorem B_offset {K w : ℕ} (hw : 3 ≤ w) (hK : w ≤ K) :
    B (K-1) (w-1)+((K : ℤ)-1)=B K w := by
  have a := B_twice (K-1) (w-1)
  have b := B_twice K w
  have hx : (↑(K-1 : ℕ) : ℤ) = (K : ℤ)-1 := by omega
  have hw' : (↑(w-1 : ℕ) : ℤ) = (w : ℤ)-1 := by omega
  rw [hx,hw'] at a
  nlinarith only [a,b]

/-- After crossing to column a, the next run can continue with unit edges. -/
theorem run_after_crossing {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (hc : ConvexColumns f word W) (b : Bool) {prev a K w : ℕ}
    (hprev : prev < a) (hp : On W word b prev) (hw : 2 ≤ w) (hwK : w ≤ K)
    (hall : ∀ j ≤ w-2, On W word b (a+j)) :
    let prevLast := if w = 2 then prev else a+(w-3)
    let last := a+(w-2)
    f b a+(↑(K-1 : ℕ) : ℤ)*⌊polygonEdgeSlope (f b) prev a⌋+B K w ≤
      f b last + (↑(K-(w-1) : ℕ) : ℤ)*⌊polygonEdgeSlope (f b) prevLast last⌋ := by
  dsimp
  by_cases h2 : w=2
  · subst w
    simp [B_two]
  · have hw3 : 3 ≤ w := by omega
    have hua := hall 0 (by omega)
    have hub := hall 1 (by omega)
    have hconv := hc b prev a (a+1) hprev (by omega) hp (by simpa using hua) hub
    rw [slope_unit] at hconv
    have hint : ⌊polygonEdgeSlope (f b) prev a⌋+1 ≤ riseAt (f b) a := by
      have hh := Int.floor_lt.mpr hconv
      omega
    have hh : ∀ j ≤ (w-1)-1, On W word b (a+j) := by
      intro j hj
      exact hall j (by omega)
    have hB := B_offset hw3 hwK
    have e1 : w-1-1=w-2 := by omega
    have e2 : w-1-2=w-3 := by omega
    have e3 : K-1-(w-1-1)=K-(w-1) := by omega
    have hh' := run_extrapolate hc b (K:=K-1) (w:=w-1) (by omega) (by omega) hh hint
    rw [e3,e1,e2] at hh'
    simp only [h2, if_false]
    have hm : (↑(K-1 : ℕ) : ℤ) = (K : ℤ)-1 := by omega
    rw [hm] at hh' ⊢
    nlinarith only [hh',hB]

end PolygonRunGeometry
end

-- PolygonChains
section
namespace PolygonChains

open Set
noncomputable section

def point (y : ℕ → ℤ) (i : ℕ) : ℝ × ℝ := ((i : ℝ), (y i : ℝ))

def other (W : ℕ) (y : ℕ → ℤ) (i : ℕ) : Set (ℝ × ℝ) :=
  point y '' {j | j ≤ W ∧ j ≠ i}

def StrictVertices (W : ℕ) (y : ℕ → ℤ) : Prop :=
  ∀ i ≤ W, point y i ∉ convexHull ℝ (other W y i)

def fraction (a i b : ℕ) : ℝ := ((i : ℝ) - a) / ((b : ℝ) - a)

def chord (y : ℕ → ℤ) (a i b : ℕ) : ℝ :=
  (1 - fraction a i b) * (y a : ℝ) + fraction a i b * (y b : ℝ)

def polygonEdgeSlope (y : ℕ → ℤ) (a b : ℕ) : ℝ :=
  ((y b : ℝ) - y a) / ((b : ℝ) - a)

def lower (W : ℕ) (y : ℕ → ℤ) (i : ℕ) : Prop :=
  i ≤ W ∧ (y i : ℝ) ≤ chord y 0 i W

def upper (W : ℕ) (y : ℕ → ℤ) (i : ℕ) : Prop :=
  i ≤ W ∧ chord y 0 i W ≤ (y i : ℝ)

structure TwoChains (W : ℕ) (y : ℕ → ℤ) : Prop where
  separate : ∀ i, 0 < i → i < W → (y i : ℝ) ≠ chord y 0 i W
  lower_bends : ∀ a i b, a < i → i < b →
    lower W y a → lower W y i → lower W y b → (y i : ℝ) < chord y a i b
  upper_bends : ∀ a i b, a < i → i < b →
    upper W y a → upper W y i → upper W y b → chord y a i b < (y i : ℝ)

theorem fraction_mem {a i b : ℕ} (hai : a ≤ i) (hib : i ≤ b) (hab : a < b) :
    fraction a i b ∈ Icc (0 : ℝ) 1 := by
  have hai' : (a : ℝ) ≤ i := by exact_mod_cast hai
  have hib' : (i : ℝ) ≤ b := by exact_mod_cast hib
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  change 0 ≤ fraction a i b ∧ fraction a i b ≤ 1
  unfold fraction
  exact ⟨div_nonneg (sub_nonneg.mpr hai') (sub_nonneg.mpr hab'.le),
    (div_le_one (sub_pos.mpr hab')).2 (sub_le_sub_right hib' _)⟩

theorem fraction_interpolate_x {a i b : ℕ} (hab : a < b) :
    (1 - fraction a i b) * (a : ℝ) + fraction a i b * (b : ℝ) = (i : ℝ) := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  unfold fraction
  field_simp [ne_of_gt (sub_pos.mpr hab')]
  ring

theorem chord_mem_hull {W a i b : ℕ} {y : ℕ → ℤ} (hai : a < i) (hib : i < b)
    (hbW : b ≤ W) :
    ((i : ℝ), chord y a i b) ∈ convexHull ℝ (other W y i) := by
  have hA : point y a ∈ other W y i :=
    ⟨a, ⟨le_trans (le_trans hai.le hib.le) hbW, ne_of_lt hai⟩, rfl⟩
  have hB : point y b ∈ other W y i := ⟨b, ⟨hbW, ne_of_gt hib⟩, rfl⟩
  apply segment_subset_convexHull hA hB
  have h := lineMap_mem_segment ℝ (point y a) (point y b)
    (fraction_mem hai.le hib.le (lt_trans hai hib))
  have eq : AffineMap.lineMap (point y a) (point y b) (fraction a i b) =
      ((i : ℝ), chord y a i b) := by
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · exact fraction_interpolate_x (i := i) (lt_trans hai hib)
    · rfl
  exact eq ▸ h

theorem vertical_mem_of_between {v : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    {a b : ℝ} (ha : (v.1, a) ∈ U) (hb : (v.1, b) ∈ U)
    (ha' : a ≤ v.2) (hb' : v.2 ≤ b) : v ∈ U := by
  by_cases he : a = b
  · have hv : v.2 = a := le_antisymm (he ▸ hb') ha'
    exact (show (v.1, a) = v from Prod.ext rfl hv.symm) ▸ ha
  · have hd : 0 < b - a := sub_pos.mpr ((le_trans ha' hb').lt_of_ne he)
    let q := (v.2 - a) / (b - a)
    have hq : q ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ha') hd.le,
        (div_le_one hd).2 (sub_le_sub_right hb' _)⟩
    apply hU.segment_subset ha hb
    have hh := lineMap_mem_segment ℝ (v.1, a) (v.1, b) hq
    have eq : AffineMap.lineMap (v.1, a) (v.1, b) q = v := by
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1 - q) * v.1 + q * v.1 = v.1
        ring
      · change (1 - q) * a + q * b = v.2
        dsimp [q]
        field_simp [hd.ne']
        ring
    rwa [eq] at hh

theorem extract {W : ℕ} {y : ℕ → ℤ} (h : StrictVertices W y) : TwoChains W y where
  separate i hi hWi he := by
    apply h i hWi.le
    have hh := chord_mem_hull (y := y) hi hWi le_rfl
    simpa only [point, he] using hh
  lower_bends a i b hai hib ha hi hb := by
    by_contra! bad
    have hi0 : 0 < i := by omega
    have hiW : i < W := lt_of_lt_of_le hib hb.1
    exact h i hi.1 <| vertical_mem_of_between (v := point y i) (convex_convexHull ℝ _)
      (chord_mem_hull hai hib hb.1)
      (chord_mem_hull hi0 hiW (show W ≤ W from le_rfl))
      bad hi.2
  upper_bends a i b hai hib ha hi hb := by
    by_contra! bad
    have hi0 : 0 < i := by omega
    have hiW : i < W := lt_of_lt_of_le hib hb.1
    exact h i hi.1 <| vertical_mem_of_between (v := point y i) (convex_convexHull ℝ _)
      (chord_mem_hull hi0 hiW (show W ≤ W from le_rfl))
      (chord_mem_hull hai hib hb.1)
      hi.2 bad

theorem slope_iff_bend {y : ℕ → ℤ} {a i b : ℕ} (hai : a < i) (hib : i < b) :
    polygonEdgeSlope y a i < polygonEdgeSlope y i b ↔ (y i : ℝ) < chord y a i b := by
  have hA : (a : ℝ) < i := by exact_mod_cast hai
  have hB : (i : ℝ) < b := by exact_mod_cast hib
  have hAB := lt_trans hA hB
  have hup : chord y a i b =
      (((b : ℝ) - i) * (y a : ℝ) + ((i : ℝ) - a) * (y b : ℝ)) / ((b : ℝ) - a) := by
    unfold chord fraction
    field_simp [ne_of_gt (sub_pos.mpr hAB)]
    ring
  rw [hup, lt_div_iff₀ (sub_pos.mpr hAB)]
  unfold polygonEdgeSlope
  rw [div_lt_div_iff₀ (sub_pos.mpr hA) (sub_pos.mpr hB)]
  constructor <;> intro h <;> nlinarith only [h]

theorem slope_anti_iff_bend {y : ℕ → ℤ} {a i b : ℕ} (hai : a < i) (hib : i < b) :
    polygonEdgeSlope y i b < polygonEdgeSlope y a i ↔ chord y a i b < (y i : ℝ) := by
  have hA : (a : ℝ) < i := by exact_mod_cast hai
  have hB : (i : ℝ) < b := by exact_mod_cast hib
  have hAB := lt_trans hA hB
  have hup : chord y a i b =
      (((b : ℝ) - i) * (y a : ℝ) + ((i : ℝ) - a) * (y b : ℝ)) / ((b : ℝ) - a) := by
    unfold chord fraction
    field_simp [ne_of_gt (sub_pos.mpr hAB)]
    ring
  rw [hup, div_lt_iff₀ (sub_pos.mpr hAB)]
  unfold polygonEdgeSlope
  rw [div_lt_div_iff₀ (sub_pos.mpr hB) (sub_pos.mpr hA)]
  constructor <;> intro h <;> nlinarith only [h]

theorem lower_slopes {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) {a i b : ℕ}
    (hai : a < i) (hib : i < b) (ha : lower W y a) (hi : lower W y i)
    (hb : lower W y b) :
    polygonEdgeSlope y a i < polygonEdgeSlope y i b :=
  (slope_iff_bend hai hib).2 (h.lower_bends a i b hai hib ha hi hb)

theorem upper_slopes {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) {a i b : ℕ}
    (hai : a < i) (hib : i < b) (ha : upper W y a) (hi : upper W y i)
    (hb : upper W y b) :
    polygonEdgeSlope y i b < polygonEdgeSlope y a i :=
  (slope_anti_iff_bend hai hib).2 (h.upper_bends a i b hai hib ha hi hb)

theorem partition {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) {i : ℕ}
    (hi : 0 < i) (hiW : i < W) :
    (lower W y i ∨ upper W y i) ∧ ¬(lower W y i ∧ upper W y i) := by
  refine ⟨(le_total ((y i : ℤ) : ℝ) (chord y 0 i W)).imp
    (fun hli => ⟨hiW.le, hli⟩) (fun hui => ⟨hiW.le, hui⟩), ?_⟩
  exact fun ⟨hl, hu⟩ => h.separate i hi hiW (le_antisymm hl.2 hu.2)

@[simp] theorem chord_left (y : ℕ → ℤ) (W : ℕ) :
    chord y 0 0 W = (y 0 : ℝ) := by simp [chord, fraction]

@[simp] theorem chord_right (y : ℕ → ℤ) {W : ℕ} (hW : 0 < W) :
    chord y 0 W W = (y W : ℝ) := by
  have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW)
  simp [chord, fraction, hW']

theorem support_lower {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) {i : ℕ}
    (hi : 0 < i) (hiW : i < W) (hli : lower W y i) :
    ∃ s : ℝ, ∀ j ≤ W, j ≠ i →
      (y i : ℝ) - s * i < (y j : ℝ) - s * j := by
  classical
  have hW : 0 < W := lt_trans hi hiW
  have hL0 : lower W y 0 := ⟨Nat.zero_le _, by simp⟩
  have hLW : lower W y W := ⟨le_rfl, by simp [hW]⟩
  let left := ((Finset.range i).filter (lower W y)).image (fun j => polygonEdgeSlope y j i)
  let right := ((Finset.range (W+1)).filter (fun j => i < j ∧ lower W y j)).image
    (polygonEdgeSlope y i)
  have hleft : left.Nonempty :=
    ⟨polygonEdgeSlope y 0 i, Finset.mem_image.mpr ⟨0,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hL0⟩, rfl⟩⟩
  have hright : right.Nonempty :=
    ⟨polygonEdgeSlope y i W, Finset.mem_image.mpr ⟨W,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hiW, hLW⟩, rfl⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (left.max'_mem hleft)
  obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (right.min'_mem hright)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hbetween : left.max' hleft < right.min' hright := by
    rw [← haeq, ← hbeq]
    apply lower_slopes h (Finset.mem_range.mp ha'.1) hb'.2.1 ha'.2 hli hb'.2.2
  let s := (left.max' hleft + right.min' hright) / 2
  have hsL : left.max' hleft < s := by dsimp [s]; linarith
  have hsR : s < right.min' hright := by dsimp [s]; linarith
  have strict_here : ∀ j, lower W y j → j ≠ i →
      (y i : ℝ) - s * i < (y j : ℝ) - s * j := by
    intro j hj hji
    rcases lt_or_gt_of_ne hji with hleftj | hrightj
    · have hmem : polygonEdgeSlope y j i ∈ left := Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hleftj, hj⟩, rfl⟩
      have hs := lt_of_le_of_lt (Finset.le_max' _ _ hmem) hsL
      have hcast : (j : ℝ) < i := by exact_mod_cast hleftj
      have hh := (div_lt_iff₀ (sub_pos.mpr hcast)).mp hs
      nlinarith only [hh]
    · have hmem : polygonEdgeSlope y i j ∈ right := Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1), hrightj, hj⟩, rfl⟩
      have hs := lt_of_lt_of_le hsR (Finset.min'_le _ _ hmem)
      have hcast : (i : ℝ) < j := by exact_mod_cast hrightj
      have hh := (lt_div_iff₀ (sub_pos.mpr hcast)).mp hs
      nlinarith only [hh]
  refine ⟨s, ?_⟩
  intro j hjW hji
  by_cases hjL : lower W y j
  · exact strict_here j hjL hji
  · have hjH : chord y 0 j W < (y j : ℝ) :=
      lt_of_not_ge (fun hh => hjL ⟨hjW, hh⟩)
    let p := fraction 0 j W
    let C := (y i : ℝ) - s * i
    let A := (y 0 : ℝ) - s * (0 : ℕ)
    let B := (y W : ℝ) - s * W
    have hA : C < A := strict_here 0 hL0 (Nat.ne_of_lt hi)
    have hB : C < B := strict_here W hLW (ne_of_gt hiW)
    have hp := fraction_mem (Nat.zero_le j) hjW hW
    have hp' : 0 ≤ p ∧ p ≤ 1 := hp
    have hmin : C < min A B := lt_min hA hB
    have h1 := mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr hp'.2)
    have h2 := mul_le_mul_of_nonneg_left (min_le_right A B) hp'.1
    have hcomb : min A B ≤ (1-p)*A + p*B := by nlinarith only [h1,h2]
    have hcoord := fraction_interpolate_x (i := j) hW
    have hline : (1-p)*A + p*B = chord y 0 j W - s*j := by
      unfold A B p chord
      linear_combination -s * hcoord
    calc
      (y i : ℝ) - s * i < min A B := hmin
      _ ≤ (1-p)*A + p*B := hcomb
      _ = chord y 0 j W - s*j := hline
      _ < (y j : ℝ) - s*j := sub_lt_sub_right hjH _

theorem chord_neg (y : ℕ → ℤ) (a i b : ℕ) :
    chord (fun j => -y j) a i b = -chord y a i b := by
  unfold chord
  push_cast
  ring

theorem neg_chains {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) :
    TwoChains W (fun j => -y j) where
  separate i hi hWi := by
    rw [Int.cast_neg, chord_neg]
    exact fun he => h.separate i hi hWi (neg_injective he)
  lower_bends a i b hai hib ha hi hb := by
    have lower_as_upper : ∀ j, lower W (fun j => -y j) j → upper W y j := by
      intro j hj
      refine ⟨hj.1, ?_⟩
      have hh := hj.2
      rw [Int.cast_neg, chord_neg] at hh
      linarith only [hh]
    rw [Int.cast_neg, chord_neg]
    exact neg_lt_neg (h.upper_bends a i b hai hib
      (lower_as_upper a ha) (lower_as_upper i hi) (lower_as_upper b hb))
  upper_bends a i b hai hib ha hi hb := by
    have upper_as_lower : ∀ j, upper W (fun j => -y j) j → lower W y j := by
      intro j hj
      refine ⟨hj.1, ?_⟩
      have hh := hj.2
      rw [Int.cast_neg, chord_neg] at hh
      linarith only [hh]
    rw [Int.cast_neg, chord_neg]
    exact neg_lt_neg (h.lower_bends a i b hai hib
      (upper_as_lower a ha) (upper_as_lower i hi) (upper_as_lower b hb))

theorem separate_with {W : ℕ} {y : ℕ → ℤ} {i : ℕ}
    (l : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ j ≤ W, j ≠ i → l (point y i) < l (point y j)) :
    point y i ∉ convexHull ℝ (other W y i) := by
  let U : Set (ℝ × ℝ) := {v | l (point y i) < l v}
  have hc : Convex ℝ U := convex_halfSpace_gt l.isLinear (l (point y i))
  have hs : other W y i ⊆ U := by
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj.1 hj.2
  intro hi
  have hh := convexHull_min hs hc hi
  change l (point y i) < l (point y i) at hh
  exact lt_irrefl _ hh

theorem construct {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) :
    StrictVertices W y := by
  intro i hiW
  by_cases hi : i = 0
  · subst i
    apply separate_with (LinearMap.fst ℝ ℝ ℝ)
    intro j hW hj
    simpa [point] using (show (0 : ℝ) < j by exact_mod_cast Nat.pos_of_ne_zero hj)
  by_cases hlast : i = W
  · subst i
    apply separate_with (-LinearMap.fst ℝ ℝ ℝ)
    intro j hW hj
    simpa [point] using (show -(W : ℝ) < -(j : ℝ) from
      neg_lt_neg (by exact_mod_cast hW.lt_of_ne hj))
  have hi' := Nat.pos_of_ne_zero hi
  have hiW' := hiW.lt_of_ne hlast
  rcases (partition h hi' hiW').1 with hli | hui
  · obtain ⟨s, hs⟩ := support_lower h hi' hiW' hli
    apply separate_with (LinearMap.snd ℝ ℝ ℝ - s • LinearMap.fst ℝ ℝ ℝ)
    intro j hj hji
    simpa [point, smul_eq_mul] using hs j hj hji
  · have hf : lower W (fun j => -y j) i := by
      refine ⟨hiW, ?_⟩
      rw [Int.cast_neg, chord_neg]
      exact neg_le_neg hui.2
    obtain ⟨s, hs⟩ := support_lower (neg_chains h) hi' hiW' hf
    apply separate_with (-LinearMap.snd ℝ ℝ ℝ - s • LinearMap.fst ℝ ℝ ℝ)
    intro j hj hji
    simpa [point, smul_eq_mul] using hs j hj hji

open scoped Pointwise in
/-- The geometric part of the registered predicate, after shifting the first
column to zero and subtracting a constant from all ordinates. -/
theorem source_iff {W : ℕ} (f : ℕ → ℕ) (d : ℤ) :
    StrictVertices W (fun i => (f (i+1) : ℤ)-d) ↔
      ∀ i ∈ Finset.Icc 1 (W+1), ((i : ℝ), (f i : ℝ)) ∉ convexHull ℝ
        ((fun j : ℕ => ((j : ℝ), (f j : ℝ))) '' {j | j ∈ Finset.Icc 1 (W+1) ∧ j ≠ i}) := by
  let y : ℕ → ℤ := fun i => (f (i+1) : ℤ)-d
  let z : ℝ × ℝ := (1, (d : ℝ))
  let p : ℕ → ℝ × ℝ := fun i => ((i : ℝ), (f i : ℝ))
  let others : ℕ → Set (ℝ × ℝ) :=
    fun i => p '' {j | j ∈ Finset.Icc 1 (W+1) ∧ j ≠ i}
  have hpt (i : ℕ) : z +ᵥ point y i = p (i+1) := by
    apply Prod.ext
    · simp [z, p, point, vadd_eq_add, Nat.cast_add, add_comm]
    · simp [z, p, point, y, vadd_eq_add]
  have hset (i : ℕ) : z +ᵥ other W y i = others (i+1) := by
    change (fun p : ℝ × ℝ => z +ᵥ p) '' other W y i = others (i+1)
    ext v
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rcases (show j ≤ W ∧ j ≠ i from hj) with ⟨hjW,hji⟩
      refine ⟨j+1, ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_succ hjW⟩,
        fun he => hji (Nat.succ.inj he)⟩, ?_⟩
      exact (hpt j).symm
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨h1,hW⟩ := Finset.mem_Icc.mp hj.1
      have hne : j ≠ i+1 := hj.2
      obtain ⟨i',rfl⟩ : ∃ i', j = i'+1 := ⟨j-1, by omega⟩
      exact ⟨point y i', ⟨i', ⟨Nat.le_of_succ_le_succ hW,
        fun he => hne (congrArg (fun j : ℕ => j+1) he)⟩, rfl⟩, hpt i'⟩
  have hmem (i : ℕ) :
      point y i ∈ convexHull ℝ (other W y i) ↔ p (i+1) ∈ convexHull ℝ (others (i+1)) := by
    rw [← hpt, ← hset, convexHull_vadd]
    change point y i ∈ convexHull ℝ (other W y i) ↔
      z +ᵥ point y i ∈ (fun v : ℝ × ℝ => z +ᵥ v) '' convexHull ℝ (other W y i)
    constructor
    · exact fun hi => ⟨point y i, hi, rfl⟩
    · rintro ⟨v,hv,heq⟩
      change z + v = z + point y i at heq
      rwa [add_left_cancel heq] at hv
  change StrictVertices W y ↔ ∀ i ∈ Finset.Icc 1 (W+1), p i ∉ convexHull ℝ (others i)
  constructor
  · intro h i hi hb
    obtain ⟨hi1,hiW⟩ := Finset.mem_Icc.mp hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    exact h j (by omega) ((hmem j).mpr hb)
  · intro h i hi hb
    apply h (i+1) (Finset.mem_Icc.mpr (by constructor <;> omega))
    exact (hmem i).mp hb

theorem strict_shrink {W w : ℕ} {y : ℕ → ℤ} (hw : w ≤ W)
    (h : StrictVertices W y) : StrictVertices w y := by
  intro i hi
  apply (convexHull_mono ?_).mt (h i (hi.trans hw))
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,⟨hj.1.trans hw,hj.2⟩,rfl⟩

end
end PolygonChains
end

-- PolygonChainColumns
section
namespace PolygonChainColumns

open PolygonChains PolygonArmGeometry

noncomputable section

def values (H : ℤ) (y : ℕ → ℤ) (b : Bool) (i : ℕ) : ℤ :=
  if b then y i else H-y i

noncomputable def label (W : ℕ) (y : ℕ → ℤ) (i : ℕ) : Bool :=
  @decide (lower W y i) (Classical.propDecidable _)

theorem on_true {W : ℕ} {y : ℕ → ℤ} {i : ℕ} :
    On W (label W y) true i ↔ lower W y i := by
  classical
  constructor
  · rintro ⟨hi, h0 | hei | hlabel⟩
    · exact ⟨hi, by simp [h0]⟩
    · by_cases hW : 0 < W
      · exact ⟨hi, by simp [hei,hW]⟩
      · have eW : W = 0 := by omega
        exact ⟨hi, by simp [hei,eW]⟩
    · simpa [label] using hlabel
  · intro h
    exact ⟨h.1, Or.inr (Or.inr (by simpa [label] using h))⟩

theorem on_false {W : ℕ} {y : ℕ → ℤ} {i : ℕ} (h : TwoChains W y) :
    On W (label W y) false i ↔ upper W y i := by
  classical
  constructor
  · rintro ⟨hi, h0 | hei | hlabel⟩
    · exact ⟨hi, by simp [h0]⟩
    · by_cases hW : 0 < W
      · exact ⟨hi, by simp [hei,hW]⟩
      · have eW : W = 0 := by omega
        exact ⟨hi, by simp [hei,eW]⟩
    · have hnot : ¬ lower W y i := by simpa [label] using hlabel
      exact ⟨hi, le_of_not_gt (fun hh => hnot ⟨hi, hh.le⟩)⟩
  · intro hu
    refine ⟨hu.1, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    by_cases hW : i = W
    · exact Or.inr (Or.inl hW)
    apply Or.inr ∘ Or.inr
    simp only [label, decide_eq_false_iff_not]
    exact fun hl => h.separate i (Nat.pos_of_ne_zero h0) (hu.1.lt_of_ne hW)
      (le_antisymm hl.2 hu.2)

theorem slope_cast (y : ℕ → ℤ) (a b : ℕ) :
    ((PolygonArmGeometry.polygonEdgeSlope y a b : ℚ) : ℝ) = PolygonChains.polygonEdgeSlope y a b := by
  simp [PolygonArmGeometry.polygonEdgeSlope, PolygonChains.polygonEdgeSlope]

theorem slope_reflect (H : ℤ) (y : ℕ → ℤ) (a b : ℕ) :
    PolygonArmGeometry.polygonEdgeSlope (values H y false) a b = -PolygonArmGeometry.polygonEdgeSlope y a b := by
  unfold PolygonArmGeometry.polygonEdgeSlope values
  simp only [Bool.false_eq_true, if_false, Int.cast_sub]
  ring

theorem of_chains {W : ℕ} {y : ℕ → ℤ} (h : TwoChains W y) (H : ℤ) :
    ConvexColumns (values H y) (label W y) W := by
  intro clr a i b hai hib ha hi hb
  cases clr
  · rw [slope_reflect, slope_reflect, neg_lt_neg_iff]
    have hr := upper_slopes h hai hib ((on_false h).mp ha) ((on_false h).mp hi)
      ((on_false h).mp hb)
    have hreal : ((PolygonArmGeometry.polygonEdgeSlope y i b : ℚ) : ℝ) <
        ((PolygonArmGeometry.polygonEdgeSlope y a i : ℚ) : ℝ) := by simpa only [slope_cast] using hr
    exact_mod_cast hreal
  · have hr := lower_slopes h hai hib (on_true.mp ha) (on_true.mp hi) (on_true.mp hb)
    have hreal : ((PolygonArmGeometry.polygonEdgeSlope y a i : ℚ) : ℝ) <
        ((PolygonArmGeometry.polygonEdgeSlope y i b : ℚ) : ℝ) := by simpa only [slope_cast] using hr
    exact_mod_cast hreal

theorem convex_iff {W : ℕ} {y : ℕ → ℤ} {H : ℤ} {word : ℕ → Bool}
    (h : ConvexColumns (values H y) word W) : TwoChains W y := by
  have side (i : ℕ) (hi : 0 < i) (hiW : i < W) :
      (word i = true → (y i : ℝ) < chord y 0 i W) ∧
      (word i = false → chord y 0 i W < (y i : ℝ)) := by
    have onL (b : Bool) : On W word b 0 := ⟨Nat.zero_le _, Or.inl rfl⟩
    have onR (b : Bool) : On W word b W := ⟨le_rfl, Or.inr (Or.inl rfl)⟩
    constructor
    · intro hw
      have hs := h true 0 i W hi hiW (onL true)
        ⟨hiW.le, Or.inr (Or.inr hw)⟩ (onR true)
      have hr : ((PolygonArmGeometry.polygonEdgeSlope y 0 i : ℚ) : ℝ) <
          ((PolygonArmGeometry.polygonEdgeSlope y i W : ℚ) : ℝ) := by exact_mod_cast hs
      apply (slope_iff_bend hi hiW).mp
      simpa only [slope_cast] using hr
    · intro hw
      have hs := h false 0 i W hi hiW (onL false)
        ⟨hiW.le, Or.inr (Or.inr hw)⟩ (onR false)
      rw [slope_reflect, slope_reflect, neg_lt_neg_iff] at hs
      have hr : ((PolygonArmGeometry.polygonEdgeSlope y i W : ℚ) : ℝ) <
          ((PolygonArmGeometry.polygonEdgeSlope y 0 i : ℚ) : ℝ) := by exact_mod_cast hs
      apply (slope_anti_iff_bend hi hiW).mp
      simpa only [slope_cast] using hr
  have onL (i : ℕ) (hi : lower W y i) : On W word true i := by
    refine ⟨hi.1, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    by_cases hW : i = W
    · exact Or.inr (Or.inl hW)
    refine Or.inr (Or.inr ?_)
    cases hw : word i
    · exact (not_lt_of_ge hi.2 ((side i (Nat.pos_of_ne_zero h0) (hi.1.lt_of_ne hW)).2 hw)).elim
    · rfl
  have onR (i : ℕ) (hi : upper W y i) : On W word false i := by
    refine ⟨hi.1, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    by_cases hW : i = W
    · exact Or.inr (Or.inl hW)
    refine Or.inr (Or.inr ?_)
    cases hw : word i
    · rfl
    · exact (not_lt_of_ge hi.2 ((side i (Nat.pos_of_ne_zero h0) (hi.1.lt_of_ne hW)).1 hw)).elim
  constructor
  · intro i hi hiW
    cases hw : word i
    · exact ne_of_gt ((side i hi hiW).2 hw)
    · exact ne_of_lt ((side i hi hiW).1 hw)
  · intro a i b hai hib ha hi hb
    have hs := h true a i b hai hib (onL a ha) (onL i hi) (onL b hb)
    have hr : ((PolygonArmGeometry.polygonEdgeSlope y a i : ℚ) : ℝ) <
        ((PolygonArmGeometry.polygonEdgeSlope y i b : ℚ) : ℝ) := by exact_mod_cast hs
    apply (slope_iff_bend hai hib).mp
    simpa only [slope_cast] using hr
  · intro a i b hai hib ha hi hb
    have hs := h false a i b hai hib (onR a ha) (onR i hi) (onR b hb)
    rw [slope_reflect, slope_reflect, neg_lt_neg_iff] at hs
    have hr : ((PolygonArmGeometry.polygonEdgeSlope y i b : ℚ) : ℝ) <
        ((PolygonArmGeometry.polygonEdgeSlope y a i : ℚ) : ℝ) := by exact_mod_cast hs
    apply (slope_anti_iff_bend hai hib).mp
    simpa only [slope_cast] using hr

theorem construct_of_columns {W : ℕ} {y : ℕ → ℤ} {H : ℤ} {word : ℕ → Bool}
    (h : ConvexColumns (values H y) word W) : StrictVertices W y :=
  construct (convex_iff h)

theorem on_reverse_iff {W : ℕ} {word : ℕ → Bool} {b : Bool} {i : ℕ} (hi : i ≤ W) :
    On W (fun j => word (W-j)) b i ↔ On W word b (W-i) := by
  constructor
  · rintro ⟨_, h0 | hW | hc⟩
    · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (Or.inr hc)⟩
  · rintro ⟨_,h0 | hW | hc⟩
    · exact ⟨hi, Or.inr (Or.inl (by omega))⟩
    · exact ⟨hi, Or.inl (by omega)⟩
    · exact ⟨hi, Or.inr (Or.inr hc)⟩

theorem slope_reverse {W : ℕ} (y : ℕ → ℤ) {a b : ℕ} (ha : a ≤ W) (hb : b ≤ W) :
    PolygonArmGeometry.polygonEdgeSlope (fun j => y (W-j)) a b =
      -PolygonArmGeometry.polygonEdgeSlope y (W-b) (W-a) := by
  unfold PolygonArmGeometry.polygonEdgeSlope
  have hd : ((W-a : ℕ) : ℚ) - ((W-b : ℕ) : ℚ) = (b : ℚ)-a := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    ring
  rw [hd]
  ring

theorem reverse_columns {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) :
    ConvexColumns (fun b j => f b (W-j)) (fun j => word (W-j)) W := by
  intro b i j k hij hjk hi hj hk
  have hiW := hi.1
  have hjW := hj.1
  have hkW := hk.1
  rw [slope_reverse _ hi.1 hj.1, slope_reverse _ hj.1 hk.1, neg_lt_neg_iff]
  exact h b (W-k) (W-j) (W-i) (by omega) (by omega)
    ((on_reverse_iff hk.1).mp hk) ((on_reverse_iff hj.1).mp hj)
    ((on_reverse_iff hi.1).mp hi)

end
end PolygonChainColumns
end

-- PolygonCenterGeometry
section
namespace PolygonCenterGeometry

open PolygonArm PolygonArmGeometry PolygonRunGeometry PolygonChainColumns

theorem on_zero (W : ℕ) (word : ℕ → Bool) (b : Bool) :
    On W word b 0 := ⟨Nat.zero_le _, Or.inl rfl⟩

theorem on_last (W : ℕ) (word : ℕ → Bool) (b : Bool) :
    On W word b W := ⟨le_rfl, Or.inr (Or.inl rfl)⟩

theorem not_on_implies_other {W i : ℕ} {word : ℕ → Bool} {b : Bool}
    (hW : i ≤ W) (hb : ¬On W word b i) : On W word (!b) i := by
  refine ⟨hW, Or.inr (Or.inr ?_)⟩
  have hn : word i ≠ b := fun h => hb ⟨hW, Or.inr (Or.inr h)⟩
  cases hw : word i <;> cases b <;> simp_all

theorem on_interior {W i : ℕ} {word : ℕ → Bool} {b : Bool}
    (h0 : 0 < i) (hW : i < W) : On W word b i ↔ word i = b := by
  simp only [On, h0.ne', hW.ne, false_or]
  exact ⟨fun h => h.2, fun h => ⟨hW.le,h⟩⟩

theorem previous_on {W i : ℕ} {word : ℕ → Bool} (b : Bool) (hi : 0 < i) :
    ∃ a, a < i ∧ On W word b a ∧ ∀ c, a < c → c < i → ¬On W word b c := by
  classical
  let xs := (Finset.range i).filter (On W word b)
  have hxs : xs.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hi,on_zero W word b⟩⟩
  let a := xs.max' hxs
  have ha := Finset.mem_filter.mp (xs.max'_mem hxs)
  refine ⟨a,Finset.mem_range.mp ha.1,ha.2,?_⟩
  intro c hca hci hc
  have hc' : c ∈ xs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hci,hc⟩
  exact (Nat.not_le_of_lt hca) (xs.le_max' c hc')

theorem following_on {W i : ℕ} {word : ℕ → Bool} (b : Bool) (hi : i < W) :
    ∃ a, i < a ∧ On W word b a ∧ ∀ c, i < c → c < a → ¬On W word b c := by
  classical
  let xs := (Finset.range (W+1)).filter (fun a => i < a ∧ On W word b a)
  have hxs : xs.Nonempty := ⟨W,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hi,on_last W word b⟩⟩
  let a := xs.min' hxs
  have ha := Finset.mem_filter.mp (xs.min'_mem hxs)
  refine ⟨a,ha.2.1,ha.2.2,?_⟩
  intro c hci hca hc
  have hc' : c ∈ xs := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc.1),hci,hc⟩
  exact (Nat.not_le_of_lt hca) (xs.min'_le c hc')

def extrap (W : ℕ) (y : ℕ → ℤ) (before current : ℕ) : ℤ :=
  y current+(↑(W-current : ℕ) : ℤ)*⌊polygonEdgeSlope y before current⌋

theorem frame_eq_extrap {W : ℕ} (f : Bool → ℕ → ℤ) (u : Snapshot)
    (hc : u.current ≤ W) (hi : u.idle ≤ u.current) :
    (u.frame f).state.p+(↑(W-u.current : ℕ) : ℤ)*(u.frame f).state.s =
      extrap W (f u.color) u.prevActive u.current+
        extrap W (f (!u.color)) u.prevIdle u.idle := by
  simp only [Snapshot.frame,Frame.state,extrap,Nat.cast_sub hc,Nat.cast_sub hi,
    Nat.cast_sub (hi.trans hc)]
  ring

theorem extrap_at_end {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (u : Snapshot)
    (hu : u.current=W) (hgap : u.idle+1=u.current)
    (hi : u.prevIdle < u.idle)
    (hi₀ : On W word (!u.color) u.prevIdle) (hi₁ : On W word (!u.color) u.idle) :
    extrap W (f u.color) u.prevActive u.current+
      extrap W (f (!u.color)) u.prevIdle u.idle+1 ≤
      f true W+f false W := by
  have hWW : u.idle+1=W := hgap.trans hu
  have hs := h (!u.color) u.prevIdle u.idle W hi (by omega) hi₀ hi₁ (on_last _ _ _)
  have hss : polygonEdgeSlope (f (!u.color)) u.idle W =
      ((f (!u.color) W-f (!u.color) u.idle : ℤ) : ℚ) := by
    rw [← hWW, slope_unit, riseAt]
  rw [hss] at hs
  have hf := Int.floor_lt.mpr hs
  have hsum : f u.color W+f (!u.color) W = f true W+f false W := by
    cases u.color <;> simp [add_comm]
  rw [← hsum]
  unfold extrap
  rw [hu, Nat.sub_self, show W-u.idle=1 by omega]
  push_cast
  omega

theorem endpoint_bound {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (u : Snapshot)
    (huW : u.current ≤ W) (hgap : u.idle+1=u.current)
    (ha : u.prevActive < u.current) (hi : u.prevIdle < u.idle)
    (ha₀ : On W word u.color u.prevActive) (ha₁ : On W word u.color u.current)
    (hi₀ : On W word (!u.color) u.prevIdle) (hi₁ : On W word (!u.color) u.idle) :
    extrap W (f u.color) u.prevActive u.current+
      extrap W (f (!u.color)) u.prevIdle u.idle+C (W-u.current) ≤
      f true W+f false W := by
  have he := frame_eq_extrap f u huW (by omega)
  by_cases ht : u.current < W
  · have hs : u.Compatible word W := ⟨ha,hi,by omega,ht,ha₀,ha₁,hi₀,hi₁⟩
    have hh := lower_of_columns h u hs (by omega)
    unfold C
    linear_combination hh - he
  · have hW : u.current=W := by omega
    have hz : W-u.current=0 := by omega
    rw [hz]
    simpa [C,F] using extrap_at_end h u hW hgap hi hi₀ hi₁

theorem endpoint_bound_high {W : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (u : Snapshot)
    (huW : u.current ≤ W) (hgap : u.idle+1=u.current)
    (ha : u.prevActive < u.current) (hi : u.prevIdle < u.idle)
    (ha₀ : On W word u.color u.prevActive) (ha₁ : On W word u.color u.current)
    (hi₀ : On W word (!u.color) u.prevIdle) (hi₁ : On W word (!u.color) u.idle)
    (hf : 1/2 ≤ frac (polygonEdgeSlope (f u.color) u.prevActive u.current)) :
    extrap W (f u.color) u.prevActive u.current+
      extrap W (f (!u.color)) u.prevIdle u.idle+F (W-u.current+2)-2 ≤
      f true W+f false W := by
  have he := frame_eq_extrap f u huW (by omega)
  by_cases ht : u.current < W
  · have hs : u.Compatible word W := ⟨ha,hi,by omega,ht,ha₀,ha₁,hi₀,hi₁⟩
    have hh := lower_high_of_columns h u hs (by omega) hf
    linear_combination hh - he
  · have hW : u.current=W := by omega
    have hz : W-u.current=0 := by omega
    rw [hz]
    have hh := extrap_at_end h u hW hgap hi hi₀ hi₁
    norm_num [F]
    omega

/-- At column c the first chain has a vertex, the other chain occupies
q-1 consecutive columns, and the first chain returns at c+q. -/
theorem right_split {c q W prev : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hq : 2 ≤ q) (hW : c+q ≤ W)
    (hbefore : prev < c+1) (hprev : On W word (!b) prev)
    (hc : On W word b c) (hend : On W word b (c+q))
    (hblock : ∀ j ≤ q-2, On W word (!b) (c+1+j)) :
    let K := W-c
    let endB := f (!b) (c+1) + (↑(K-1 : ℕ) : ℤ)*⌊polygonEdgeSlope (f (!b)) prev (c+1)⌋ +
      B K q
    (extrap W (f b) c (c+q)+endB+C (K-q) ≤ f true W+f false W) ∧
    (1/2 ≤ frac (polygonEdgeSlope (f b) c (c+q)) →
      extrap W (f b) c (c+q)+endB+F (K-q+2)-2 ≤ f true W+f false W) := by
  dsimp
  let previousIdle := if q=2 then prev else c+1+(q-3)
  let u : Snapshot := ⟨b,c+q,c+1+(q-2),c,previousIdle⟩
  have hau : u.current ≤ W := hW
  have hgap : u.idle+1=u.current := by dsimp [u]; omega
  have hap : u.prevActive < u.current := by dsimp [u]; omega
  have hip : u.prevIdle < u.idle := by
    dsimp [u,previousIdle]
    split_ifs <;> omega
  have hprev' : On W word (!u.color) u.prevIdle := by
    change On W word (!b) previousIdle
    unfold previousIdle
    split_ifs with hh
    · exact hprev
    · exact hblock (q-3) (by omega)
  have hiu : On W word (!u.color) u.idle := hblock (q-2) le_rfl
  have hK : q ≤ W-c := by omega
  have hrun := run_after_crossing h (!b) (K:=W-c) hbefore hprev hq hK hblock
  dsimp at hrun
  change f (!b) (c+1)+(↑(W-c-1 : ℕ) : ℤ)*⌊polygonEdgeSlope (f (!b)) prev (c+1)⌋+
    B (W-c) q ≤
      f (!b) u.idle + (↑(W-c-(q-1) : ℕ) : ℤ)*⌊polygonEdgeSlope (f (!b)) u.prevIdle u.idle⌋ at hrun
  have hs : W-c-(q-1)=W-u.idle := by dsimp [u]; omega
  rw [hs] at hrun
  change _ ≤ extrap W (f (!u.color)) u.prevIdle u.idle at hrun
  have hd : W-c-q=W-u.current := by dsimp [u]; omega
  constructor
  · rw [hd]
    have hh := endpoint_bound h u hau hgap hap hip hc hend hprev' hiu
    change extrap W (f b) c (c+q)+extrap W (f (!u.color)) u.prevIdle u.idle+
      C (W-u.current) ≤ f true W+f false W at hh
    linarith only [hh,hrun]
  · intro hf
    rw [hd]
    have hh := endpoint_bound_high h u hau hgap hap hip hc hend hprev' hiu hf
    change extrap W (f b) c (c+q)+extrap W (f (!u.color)) u.prevIdle u.idle+
      F (W-u.current+2)-2 ≤ f true W+f false W at hh
    linarith only [hh,hrun]

theorem right_run {c v W prev : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hv : 2 ≤ v) (hW : c+v ≤ W)
    (hp : prev < c+v) (hprev : On W word (!b) prev) (hend : On W word (!b) (c+v))
    (hblock : ∀ j ≤ v-1, On W word b (c+j)) {ell : ℤ}
    (hbase : ell ≤ riseAt (f b) c) :
    f b c+(↑(W-c : ℕ) : ℤ)*ell+B (W-c) v+
      extrap W (f (!b)) prev (c+v)+C (W-c-v) ≤ f true W+f false W := by
  let u : Snapshot := ⟨!b,c+v,c+(v-1),prev,c+(v-2)⟩
  have hau : u.current ≤ W := hW
  have hgap : u.idle+1=u.current := by dsimp [u]; omega
  have hap : u.prevActive < u.current := hp
  have hip : u.prevIdle < u.idle := by dsimp [u]; omega
  have hs : u.color = !b := rfl
  have hc : (!u.color) = b := by dsimp [u]; simp
  have hi₀ : On W word (!u.color) u.prevIdle := by rw [hc]; exact hblock (v-2) (by omega)
  have hi₁ : On W word (!u.color) u.idle := by rw [hc]; exact hblock (v-1) le_rfl
  have hh := endpoint_bound h u hau hgap hap hip hprev hend hi₀ hi₁
  have hr := run_extrapolate h b (K:=W-c) (w:=v) hv (by omega) hblock hbase
  have hd : W-c-(v-1)=W-u.idle := by dsimp [u]; omega
  have hd' : W-c-v=W-u.current := by dsimp [u]; omega
  rw [hd] at hr
  rw [hc,hs,← hd'] at hh
  change _ ≤ extrap W (f b) (c+(v-2)) (c+(v-1)) at hr
  dsimp [u] at hh
  linarith only [hh,hr]

theorem right_run_one {c W prevB prevA : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hW : c+1 ≤ W)
    (hpB : prevB < c+1) (hprevB : On W word (!b) prevB)
    (hend : On W word (!b) (c+1)) (hpA : prevA < c)
    (hprevA : On W word b prevA) (hc : On W word b c) :
    extrap W (f b) prevA c+extrap W (f (!b)) prevB (c+1)+C (W-c-1) ≤ f true W+f false W := by
  let u : Snapshot := ⟨!b,c+1,c,prevB,prevA⟩
  have hs : (!u.color) = b := by dsimp [u]; simp
  have hi₀ : On W word (!u.color) u.prevIdle := by rw [hs]; exact hprevA
  have hi₁ : On W word (!u.color) u.idle := by rw [hs]; exact hc
  have hh := endpoint_bound h u hW rfl hpB hpA hprevB hend hi₀ hi₁
  rw [hs] at hh
  have hd : W-u.current=W-c-1 := by dsimp [u]; omega
  rw [hd] at hh
  dsimp [u] at hh
  linarith only [hh]

def num (y : ℕ → ℤ) (a b : ℕ) : ℤ :=
  y b-y a - (↑(b-a : ℕ) : ℤ)*⌊polygonEdgeSlope y a b⌋

theorem slope_times_width (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    (↑(b-a : ℕ) : ℚ)*polygonEdgeSlope y a b = ((y b-y a : ℤ) : ℚ) := by
  unfold polygonEdgeSlope
  rw [Nat.cast_sub hab.le]
  push_cast
  have hd : (a : ℚ) < b := by exact_mod_cast hab
  field_simp [ne_of_gt (sub_pos.mpr hd)]

theorem num_as_frac (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    (num y a b : ℚ) = ((b-a : ℕ) : ℚ)*frac (polygonEdgeSlope y a b) := by
  unfold num frac
  push_cast
  rw [mul_sub,slope_times_width y hab]
  push_cast
  ring

theorem num_bounds (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    0 ≤ num y a b ∧ num y a b < (b-a : ℕ) := by
  have hd : (0 : ℚ) < (b-a : ℕ) := by exact_mod_cast (show 0 < b-a by omega)
  have hf := frac_bounds (polygonEdgeSlope y a b)
  constructor
  · exact_mod_cast (show (0 : ℚ) ≤ num y a b by
      rw [num_as_frac y hab]
      exact mul_nonneg hd.le hf.1)
  · exact_mod_cast (show (num y a b : ℚ) < (b-a : ℕ) by
      rw [num_as_frac y hab]
      simpa using mul_lt_mul_of_pos_left hf.2 hd)

theorem num_high {y : ℕ → ℤ} {a b : ℕ} (hab : a < b)
    (hw : b-a=3) (hn : num y a b=2) : 1/2 ≤ frac (polygonEdgeSlope y a b) := by
  have hh := num_as_frac y hab
  rw [hw,hn] at hh
  norm_num at hh
  linarith only [hh]

theorem classify {c W : ℕ} {word : ℕ → Bool} (b : Bool)
    (hc : 0 < c) (hcW : c < W) (hlabel : word c=b) :
    ∃ l r,
      l < c ∧ c < r ∧
      On W word (!b) l ∧ On W word (!b) r ∧
      (∀ j, l < j → j < r → On W word b j) := by
  obtain ⟨l,hl,hlon,hlgap⟩ := previous_on (W:=W) (word:=word) (!b) hc
  obtain ⟨r,hr,hron,hrgap⟩ := following_on (W:=W) (word:=word) (!b) hcW
  refine ⟨l,r,hl,hr,hlon,hron,?_⟩
  intro j hjl hjr
  rcases lt_trichotomy j c with hlt|heq|hgt
  · simpa using not_on_implies_other (by omega : j ≤ W) (hlgap j hjl hlt)
  · subst j
    exact (on_interior hc hcW).mpr hlabel
  · have hrW := hron.1
    simpa using not_on_implies_other (by omega : j ≤ W) (hrgap j hgt hjr)

theorem left_split {c p W next : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hp : 2 ≤ p) (hpc : p ≤ c) (hcW : c ≤ W)
    (hafter : c-1 < next) (hnext : On W word (!b) next)
    (hc : On W word b c) (hend : On W word b (c-p))
    (hblock : ∀ j ≤ p-2, On W word (!b) (c-1-j)) :
    let endA := f b (c-p)+(↑(c-p : ℕ) : ℤ)*⌊-polygonEdgeSlope (f b) (c-p) c⌋
    let endB := f (!b) (c-1)+(↑(c-1 : ℕ) : ℤ)*⌊-polygonEdgeSlope (f (!b)) (c-1) next⌋+
      B c p
    (endA+endB+C (c-p) ≤ f true 0+f false 0) ∧
    (1/2 ≤ frac (-polygonEdgeSlope (f b) (c-p) c) →
      endA+endB+F (c-p+2)-2 ≤ f true 0+f false 0) := by
  let g : Bool → ℕ → ℤ := fun b i => f b (W-i)
  let rev : ℕ → Bool := fun j => word (W-j)
  have hg : ConvexColumns g rev W := reverse_columns h
  have hnW := hnext.1
  have hi : W-c+p ≤ W := by omega
  have hj : W-next < W-c+1 := by omega
  have next_on : On W rev (!b) (W-next) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-next)=next by omega]
  have cur_on : On W rev b (W-c) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-c)=c by omega]
  have end_on : On W rev b (W-c+p) := by
    apply (on_reverse_iff hi).mpr
    rwa [show W-(W-c+p)=c-p by omega]
  have block_on : ∀ j ≤ p-2, On W rev (!b) (W-c+1+j) := by
    intro j hj
    apply (on_reverse_iff (by omega : W-c+1+j ≤ W)).mpr
    simpa only [show W-(W-c+1+j)=c-1-j by omega] using hblock j hj
  have hr := right_split hg b hp hi hj next_on cur_on end_on block_on
  dsimp at hr ⊢
  have he : W-(W-c)=c := by omega
  rw [he] at hr
  have ha : polygonEdgeSlope (g b) (W-c) (W-c+p) = -polygonEdgeSlope (f b) (c-p) c := by
    change polygonEdgeSlope (fun j => f b (W-j)) (W-c) (W-c+p) = _
    rw [slope_reverse _ (Nat.sub_le W c) hi, show W-(W-c+p)=c-p by omega,he]
  have hb : polygonEdgeSlope (g (!b)) (W-next) (W-c+1) = -polygonEdgeSlope (f (!b)) (c-1) next := by
    change polygonEdgeSlope (fun j => f (!b) (W-j)) (W-next) (W-c+1) = _
    rw [slope_reverse _ (Nat.sub_le W next) (by omega),
      show W-(W-c+1)=c-1 by omega, show W-(W-next)=next by omega]
  unfold extrap at hr
  rw [ha,hb] at hr
  simp only [g, Nat.sub_self, he, show W-(W-c+p)=c-p by omega,
    show W-(W-c+1)=c-1 by omega] at hr
  exact hr

theorem left_run {c v W next : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hv : 2 ≤ v) (hvc : v ≤ c) (hcW : c ≤ W)
    (hnextOrder : c-v < next) (hnext : On W word (!b) next) (hend : On W word (!b) (c-v))
    (hblock : ∀ j ≤ v-1, On W word b (c-j)) {ell : ℤ}
    (hbase : ell ≤ f b (c-1)-f b c) :
    f b c+(c : ℤ)*ell+B c v+
      (f (!b) (c-v)+(↑(c-v : ℕ) : ℤ)*⌊-polygonEdgeSlope (f (!b)) (c-v) next⌋)+C (c-v)
      ≤ f true 0+f false 0 := by
  let g : Bool → ℕ → ℤ := fun b i => f b (W-i)
  let rev : ℕ → Bool := fun j => word (W-j)
  have hg : ConvexColumns g rev W := reverse_columns h
  have hnW := hnext.1
  have hvW : W-c+v ≤ W := by omega
  have jorder : W-next < W-c+v := by omega
  have hab : On W rev (!b) (W-next) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-next)=next by omega]
  have hcd : On W rev (!b) (W-c+v) := by
    apply (on_reverse_iff hvW).mpr
    rwa [show W-(W-c+v)=c-v by omega]
  have hr : ∀ j ≤ v-1, On W rev b (W-c+j) := by
    intro j hj
    apply (on_reverse_iff (by omega : W-c+j ≤ W)).mpr
    simpa only [show W-(W-c+j)=c-j by omega] using hblock j hj
  have hs : ell ≤ riseAt (g b) (W-c) := by
    unfold riseAt
    dsimp [g]
    rwa [show W-(W-c+1)=c-1 by omega,show W-(W-c)=c by omega]
  have hbound := right_run hg b hv hvW jorder hab hcd hr hs
  have hsc : polygonEdgeSlope (g (!b)) (W-next) (W-c+v) = -polygonEdgeSlope (f (!b)) (c-v) next := by
    change polygonEdgeSlope (fun j => f (!b) (W-j)) (W-next) (W-c+v) = _
    rw [slope_reverse _ (Nat.sub_le W next) hvW,
      show W-(W-c+v)=c-v by omega,show W-(W-next)=next by omega]
  unfold extrap at hbound
  rw [hsc] at hbound
  simp only [g, Nat.sub_self, show W-(W-c)=c by omega,
    show W-(W-c+v)=c-v by omega] at hbound
  exact hbound

theorem left_run_one {c W nextB nextA : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool}
    (h : ConvexColumns f word W) (b : Bool) (hc0 : 0 < c) (hcW : c ≤ W)
    (hpB : c-1 < nextB) (hnextB : On W word (!b) nextB)
    (hend : On W word (!b) (c-1)) (hpA : c < nextA)
    (hnextA : On W word b nextA) (hc : On W word b c) :
    f b c+(c : ℤ)*⌊-polygonEdgeSlope (f b) c nextA⌋+
      (f (!b) (c-1)+(↑(c-1 : ℕ) : ℤ)*⌊-polygonEdgeSlope (f (!b)) (c-1) nextB⌋)+C (c-1)
      ≤ f true 0+f false 0 := by
  let g : Bool → ℕ → ℤ := fun b i => f b (W-i)
  let rev : ℕ → Bool := fun j => word (W-j)
  have hg : ConvexColumns g rev W := reverse_columns h
  have hnA := hnextA.1
  have hnB := hnextB.1
  have hw1 : W-c+1 ≤ W := by omega
  have onA : On W rev b (W-nextA) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-nextA)=nextA by omega]
  have onB : On W rev (!b) (W-nextB) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-nextB)=nextB by omega]
  have onC : On W rev b (W-c) := by
    apply (on_reverse_iff (Nat.sub_le ..)).mpr
    rwa [show W-(W-c)=c by omega]
  have onD : On W rev (!b) (W-c+1) := by
    apply (on_reverse_iff hw1).mpr
    rwa [show W-(W-c+1)=c-1 by omega]
  have hb := right_run_one hg b hw1 (show W-nextB < W-c+1 by omega) onB onD
    (show W-nextA < W-c by omega) onA onC
  have ha' : polygonEdgeSlope (g b) (W-nextA) (W-c) = -polygonEdgeSlope (f b) c nextA := by
    change polygonEdgeSlope (fun j => f b (W-j)) (W-nextA) (W-c) = _
    rw [slope_reverse _ (Nat.sub_le W nextA) (Nat.sub_le W c),
      show W-(W-c)=c by omega,show W-(W-nextA)=nextA by omega]
  have hb' : polygonEdgeSlope (g (!b)) (W-nextB) (W-c+1) = -polygonEdgeSlope (f (!b)) (c-1) nextB := by
    change polygonEdgeSlope (fun j => f (!b) (W-j)) (W-nextB) (W-c+1) = _
    rw [slope_reverse _ (Nat.sub_le W nextB) hw1,
      show W-(W-c+1)=c-1 by omega,show W-(W-nextB)=nextB by omega]
  unfold extrap at hb
  rw [ha',hb',show W-(W-c)-1=c-1 by omega] at hb
  simpa only [g,Nat.sub_self,show W-(W-c)=c by omega,
    show W-(W-c+1)=c-1 by omega] using hb

end PolygonCenterGeometry
end

-- PolygonLongGeometry
section
namespace PolygonLongGeometry
open PolygonArm

end PolygonLongGeometry
end

-- PolygonEvenLabels
section
namespace PolygonEvenLabels
open PolygonArm PolygonArmGeometry PolygonRunGeometry PolygonCenterGeometry PolygonChainColumns

end PolygonEvenLabels
end

-- PolygonPairedMirror
section
namespace PolygonPairedMirror
open PolygonArm

end PolygonPairedMirror
end

-- PolygonEvenPaired
section
namespace PolygonEvenPaired
open PolygonArm PolygonArmGeometry PolygonRunGeometry PolygonCenterGeometry PolygonChainColumns

/-- A central run starting just to the right of the center line.
The color c is the color of the long crossing edge, not the run itself. -/
structure Wing (W k : ℕ) (word : ℕ → Bool) (c : Bool) (w : ℕ) : Prop where
  far : On W word c (k+1+w)
  central : On W word c k
  run : ∀ j, j < w → On W word (!c) (k+1+j)

end PolygonEvenPaired
end

-- PolygonCenter
section
namespace PolygonCenter

end PolygonCenter
end

-- PolygonOddCenter
section
namespace PolygonArm

/-- Signed integer endpoint slopes, with their positive denominator residues. -/
private theorem slope_gap {p q a b j : ℤ} (hp : 0 < p) (hq : 0 < q)
    (ha : a < p) (hb : b < q) (ord : p*q*j < a*q+b*p) :
    j ≤ 1 ∧ ((a=0 ∨ b=0) → j ≤ 0) := by
  have hpq : 0 < p*q := mul_pos hp hq
  have ea := mul_lt_mul_of_pos_right ha hq
  have eb := mul_lt_mul_of_pos_right hb hp
  constructor
  · by_contra! bad
    have e := mul_nonneg hpq.le (show 0 ≤ j-2 by omega)
    nlinarith
  · intro h
    by_contra! bad
    have e := mul_nonneg hpq.le (show 0 ≤ j-1 by omega)
    rcases h with rfl|rfl <;> nlinarith

/-- At odd size the opposing endpoint inequalities cannot both lie below the
target when the central run consists of one vertex. All inequalities use
doubled ordinates to allow a half-integral central intersection. -/
theorem odd_singleton_impossible {k p q : ℕ} {a b A J t δ h : ℤ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpk : p ≤ k) (hqk : q ≤ k)
    (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbq : b < q)
    (hδ : δ=0 ∨ δ=1) (hh : δ ≤ h)
    (ord : (p:ℤ)*q*(A-J) < a*q+b*p)
    (left : h-2*k*(A+t+δ)+2*a+δ+2*D k p ≤ 0)
    (right : h+2*k*(J+t)+2*b+δ+2*D k q ≤ 0)
    (left3 : p=3 → a=2 → h-2*k*(A+t+δ)+2*a+δ+2*((k:ℤ)-2) ≤ 0)
    (right3 : q=3 → b=2 → h+2*k*(J+t)+2*b+δ+2*((k:ℤ)-2) ≤ 0) : False := by
  have hk : (0:ℤ) < k := by omega
  have hδ' : 0 ≤ δ := by omega
  have hh' : 0 ≤ h := by omega
  obtain ⟨gap,gap0⟩ := slope_gap (show (0:ℤ) < p by omega)
    (show (0:ℤ) < q by omega) hap hbq ord
  have dp := D_nonneg hp hpk
  have dq := D_nonneg hq hqk
  have lzero (hx : A+t+δ ≤ 0) : A+t+δ=0 ∧ a=0 ∧ δ=0 := by
    have hxk := mul_nonneg hk.le (neg_nonneg.mpr hx)
    have hxa : a=0 := by nlinarith
    have hxd : δ=0 := by nlinarith
    have hxx : A+t+δ=0 := by
      by_contra hne
      have : 0 < (k:ℤ)*(-(A+t+δ)) := mul_pos hk (by omega)
      nlinarith
    exact ⟨hxx,hxa,hxd⟩
  have rzero (ht : 0 ≤ J+t) : J+t=0 ∧ b=0 ∧ δ=0 := by
    have htk := mul_nonneg hk.le ht
    have htb : b=0 := by nlinarith
    have htd : δ=0 := by nlinarith
    have htt : J+t=0 := by
      by_contra hne
      have : 0 < (k:ℤ)*(J+t) := mul_pos hk (by omega)
      nlinarith
    exact ⟨htt,htb,htd⟩
  have nozero (hx : A+t+δ ≤ 0) (ht : 0 ≤ J+t) : False := by
    obtain ⟨lx,la,ld⟩ := lzero hx
    obtain ⟨rt,rb,_⟩ := rzero ht
    have eq : A-J=0 := by omega
    simp [eq,la,rb] at ord
  have hx : 1 ≤ A+t+δ := by
    by_contra! he
    obtain ⟨lx,la,ld⟩ := lzero (by omega)
    have e := gap0 (Or.inl la)
    exact nozero (by omega) (by omega)
  have ht : J+t≤ -1 := by
    by_contra! he
    obtain ⟨rt,rb,rd⟩ := rzero (by omega)
    have e := gap0 (Or.inr rb)
    exact nozero (by omega) (by omega)
  have ex : A+t+δ=1 := by omega
  have et : J+t= -1 := by omega
  have ed : δ=1 := by omega
  have eg : A-J=1 := by omega
  have ax : 1 ≤ a := by
    by_contra! bad
    have := gap0 (Or.inl (show a=0 by omega))
    omega
  have bx : 1 ≤ b := by
    by_contra! bad
    have := gap0 (Or.inr (show b=0 by omega))
    omega
  rw [ex] at left left3
  rw [et] at right right3
  have psmall : p=2 ∨ p=3 := by
    by_contra! bad
    have big := D_large (show 4 ≤ p by omega) hpk
    nlinarith
  have qsmall : q=2 ∨ q=3 := by
    by_contra! bad
    have big := D_large (show 4 ≤ q by omega) hqk
    nlinarith
  have two : (p=3 ∧ a=2) ∨ (q=3 ∧ b=2) := by
    rw [eg] at ord
    rcases psmall with rfl|rfl <;> rcases qsmall with rfl|rfl <;>
      norm_num at * <;> omega
  rcases two with ⟨p3,a2⟩|⟨q3,b2⟩
  · have e := left3 p3 a2
    nlinarith
  · have e := right3 q3 b2
    nlinarith

private theorem ray_base {k w : ℕ} (hw : 2 ≤ w) (hwk : w ≤ k) :
    (F (k-1):ℚ)-1 ≤ (B k w:ℚ) + C (k-w) := by
  have g := D_nonneg hw hwk
  have e := B_plus_C k w
  exact_mod_cast (show F (k-1)-1 ≤ B k w+C (k-w) by omega)

/-- A central run extends on both sides of the central vertex. -/
theorem odd_long_two {k u v : ℕ} {H z : ℤ} {h f : ℚ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (huk : u ≤ k) (hvk : v ≤ k)
    (hh : 0 ≤ h) (hf : 0 ≤ f) (hf' : f < 1)
    (left : h-k*z + B k u -u*f-((k:ℚ)-u)*(if f=0 then 0 else 1) + C (k-u) ≤ H)
    (right : h+k*((z:ℚ)+1) + B k v + v*f+C (k-v) ≤ H) :
    F (k-1) ≤ H := by
  by_contra! fail
  have fail' : (H:ℚ) ≤ (F (k-1):ℚ)-1 :=
    by exact_mod_cast (show H ≤ F (k-1)-1 by omega)
  have hk : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu' : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have hv' : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have bl := ray_base hu huk
  have br := ray_base hv hvk
  by_cases hz : z≤ -1
  · have hz' : (z:ℚ)≤ -1 := by exact_mod_cast hz
    have zk := mul_nonneg hk.le (show 0≤ -(z:ℚ)-1 by linarith)
    by_cases fe : f=0
    · simp only [fe,if_true,mul_zero] at left
      nlinarith
    · simp only [fe,if_false,mul_one] at left
      have eu := mul_pos hu' (show 0 < 1-f by linarith)
      nlinarith
  · have hz' : (0:ℚ) ≤ z := by exact_mod_cast (show 0 ≤ z by omega)
    have zk := mul_nonneg hk.le hz'
    have vf := mul_nonneg hv'.le hf
    nlinarith

/-- At one end of the central run, reflection makes the left distance one. -/
theorem odd_long_one {k v : ℕ} {H z : ℤ} {h f : ℚ}
    (hv : 2 ≤ v) (hvk : v ≤ k) (hh : 0 ≤ h) (hf : 0 ≤ f) (hf' : f < 1)
    (left : h-k*z-f-((k:ℚ)-1)*(if f=0 then 0 else 1) + C (k-1) ≤ H)
    (right : h+k*z + B k v + v*f+C (k-v) ≤ H) :
    F (k-1) ≤ H := by
  by_contra! fail
  have fail' : (H:ℚ) ≤ (F (k-1):ℚ)-1 :=
    by exact_mod_cast (show H ≤ F (k-1)-1 by omega)
  have hk : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hv' : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have bl : (F (k-1):ℚ) ≤ C (k-1) := by exact_mod_cast F_growth k (by omega)
  have br := ray_base hv hvk
  by_cases fe : f=0
  · simp only [fe,if_true,mul_zero] at left right
    by_cases hz : z ≤ 0
    · have hz' : (z:ℚ) ≤ 0 := by exact_mod_cast hz
      have zk := mul_nonpos_of_nonneg_of_nonpos hk.le hz'
      nlinarith
    · have hz' : (0:ℚ) < z := by exact_mod_cast (show 0 < z by omega)
      have zk := mul_pos hk hz'
      nlinarith
  · simp only [fe,if_false,mul_one] at left
    by_cases hz : z≤ -1
    · have hz' : (z:ℚ) ≤ -1 := by exact_mod_cast hz
      have zk := mul_nonneg hk.le (show 0≤ -(z:ℚ)-1 by linarith)
      nlinarith
    · have hz' : (0:ℚ) ≤ z := by exact_mod_cast (show 0 ≤ z by omega)
      have zk := mul_nonneg hk.le hz'
      have vf := mul_pos hv' (lt_of_le_of_ne hf (Ne.symm fe))
      nlinarith

end PolygonArm
end

-- PolygonSingletonGeometry
section
namespace PolygonSingletonGeometry
open PolygonArm

/-- Projection and endpoint bounds for a central isolated vertex, with
the left ray directed towards decreasing original column indices. -/
structure Bounds (k w : ℕ) (y z j base residue H : ℤ) : Prop where
  ordinary : ∃ l u : ℤ, l = y+k*j+residue ∧
    z+((k:ℤ)-1)*base+B k w ≤ u ∧ l+u+C (k-w) ≤ H
  sharp : w=3 → residue=2 → ∃ l u : ℤ, l = y+k*j+residue ∧
    z+((k:ℤ)-1)*base+B k w ≤ u ∧ l+u+F (k-1)-2 ≤ H

theorem Bounds.basic {k w : ℕ} {y z j base a H : ℤ}
    (s : Bounds k w y z j base a H) :
    y+z+k*(j+base)-base+a+D k w+F (k-1)-1 ≤ H := by
  obtain ⟨l,u,hl,hu,he⟩ := s.ordinary
  linarith only [hl,hu,he,B_plus_C k w]

theorem Bounds.improved {k w : ℕ} {y z j base a H : ℤ}
    (s : Bounds k w y z j base a H) (h3 : w=3) (eq : a=2) (hk : 3 ≤ k) :
    y+z+k*(j+base)-base+a+(k:ℤ)-1+F (k-1)-2 ≤ H := by
  obtain ⟨l,u,hl,hu,he⟩ := s.sharp h3 eq
  rw [h3,B_three] at hu
  linarith only [hl,hu,he]

theorem odd {k p q : ℕ} {H y zl zr A J t e a b : ℤ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpk : p ≤ k) (hqk : q ≤ k)
    (hy : 0 ≤ y) (hzl : 0 ≤ zl) (hzr : 0 ≤ zr)
    (he : e=0 ∨ e=1) (hedge : zr-zl=2*t+e)
    (ha : 0 ≤ a) (hap : a < p) (hb : 0 ≤ b) (hbq : b < q)
    (ord : (p:ℤ)*q*(A-J) < a*q+b*p)
    (left : Bounds k p y zl (-A) (-t-e) a H)
    (right : Bounds k q y zr J t b H) : F (k-1) ≤ H := by
  by_contra! fail
  apply odd_singleton_impossible (t:=t) hp hq hpk hqk ha hap hb hbq he
    (h:=2*y+zl+zr) (by omega) ord
  · linarith only [left.basic,hedge,show H ≤ F (k-1)-1 by omega]
  · linarith only [right.basic,hedge,show H ≤ F (k-1)-1 by omega]
  · intro h3 ha2
    linarith only [left.improved h3 ha2 (by omega),hedge,show H ≤ F (k-1)-1 by omega]
  · intro h3 hb2
    linarith only [right.improved h3 hb2 (by omega),hedge,show H ≤ F (k-1)-1 by omega]

end PolygonSingletonGeometry
end

-- PolygonSingletonWiring
section
namespace PolygonSingletonWiring

open PolygonArm PolygonArmGeometry PolygonCenterGeometry PolygonSingletonGeometry

def negNum (y : ℕ → ℤ) (a b : ℕ) : ℤ :=
  y a-y b - (↑(b-a : ℕ) : ℤ)*⌊-polygonEdgeSlope y a b⌋

theorem negNum_as_frac (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    (negNum y a b : ℚ) = (↑(b-a : ℕ) : ℚ)*frac (-polygonEdgeSlope y a b) := by
  have h := slope_times_width y hab
  unfold negNum frac
  push_cast
  rw [mul_sub]
  push_cast at h
  linear_combination h

theorem negNum_bounds (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    0 ≤ negNum y a b ∧ negNum y a b < (b-a : ℕ) := by
  have hd : (0 : ℚ) < (↑(b-a : ℕ) : ℚ) := by exact_mod_cast (show 0 < b-a by omega)
  have hf := frac_bounds (-polygonEdgeSlope y a b)
  constructor
  · exact_mod_cast (show (0 : ℚ) ≤ negNum y a b by
      rw [negNum_as_frac y hab]
      exact mul_nonneg hd.le hf.1)
  · exact_mod_cast (show (negNum y a b : ℚ) < (b-a : ℕ) by
      rw [negNum_as_frac y hab]
      simpa using mul_lt_mul_of_pos_left hf.2 hd)

theorem negNum_high (y : ℕ → ℤ) {a b : ℕ} (hab : a < b) (hw : b-a=3)
    (hn : negNum y a b=2) : 1/2 ≤ frac (-polygonEdgeSlope y a b) := by
  have hh := negNum_as_frac y hab
  rw [hw,hn] at hh
  norm_num at hh
  linarith only [hh]

theorem right_bounds {W c q prev : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ}
    (h : ConvexColumns f word W) (b : Bool) (hq : 2 ≤ q) (hW : c+q ≤ W)
    (hprevorder : prev < c+1) (hprev : On W word (!b) prev)
    (hc : On W word b c) (hend : On W word b (c+q))
    (block : ∀ j ≤ q-2, On W word (!b) (c+1+j)) {H : ℤ}
    (he : f true W+f false W=H) :
    Bounds (W-c) q (f b c) (f (!b) (c+1)) ⌊polygonEdgeSlope (f b) c (c+q)⌋
      ⌊polygonEdgeSlope (f (!b)) prev (c+1)⌋ (num (f b) c (c+q)) H := by
  have hh := right_split h b hq hW hprevorder hprev hc hend block
  dsimp at hh
  rw [he] at hh
  let u := f (!b) (c+1)+(↑(W-c-1 : ℕ) : ℤ)*⌊polygonEdgeSlope (f (!b)) prev (c+1)⌋+
    B (W-c) q
  have hu : f (!b) (c+1)+(((W-c:ℕ):ℤ)-1)*⌊polygonEdgeSlope (f (!b)) prev (c+1)⌋+
      B (W-c) q ≤ u := by
    have ek : (↑(W-c-1 : ℕ) : ℤ) = (↑(W-c : ℕ) : ℤ)-1 := by omega
    dsimp [u]
    rw [ek]
  have hl : extrap W (f b) c (c+q) =
      f b c+(↑(W-c : ℕ) : ℤ)*⌊polygonEdgeSlope (f b) c (c+q)⌋+num (f b) c (c+q) := by
    unfold extrap num
    rw [Nat.add_sub_cancel_left]
    have hk : (↑(W-(c+q) : ℕ) : ℤ) = (↑(W-c : ℕ) : ℤ)-q := by omega
    rw [hk]
    ring
  constructor
  · exact ⟨_,u,hl,hu,hh.1⟩
  · intro hw hnum
    have hm := hh.2 (num_high (by omega) (by omega) hnum)
    have hu' : W-c-q+2=W-c-1 := by omega
    rw [hu'] at hm
    exact ⟨_,u,hl,hu,hm⟩

theorem left_bounds {W c p next : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ}
    (h : ConvexColumns f word W) (b : Bool) (hp : 2 ≤ p) (hpc : p ≤ c)
    (hcW : c ≤ W) (hafter : c-1 < next) (hnext : On W word (!b) next)
    (hc : On W word b c) (hend : On W word b (c-p))
    (block : ∀ j ≤ p-2, On W word (!b) (c-1-j)) {H : ℤ}
    (he : f true 0+f false 0=H) :
    Bounds c p (f b c) (f (!b) (c-1)) ⌊-polygonEdgeSlope (f b) (c-p) c⌋
      ⌊-polygonEdgeSlope (f (!b)) (c-1) next⌋ (negNum (f b) (c-p) c) H := by
  have hh := left_split h b hp hpc hcW hafter hnext hc hend block
  dsimp at hh
  rw [he] at hh
  let l := f b (c-p)+(↑(c-p : ℕ) : ℤ)*⌊-polygonEdgeSlope (f b) (c-p) c⌋
  let u := f (!b) (c-1)+(↑(c-1 : ℕ) : ℤ)*⌊-polygonEdgeSlope (f (!b)) (c-1) next⌋+B c p
  have hu : f (!b) (c-1)+((c:ℤ)-1)*⌊-polygonEdgeSlope (f (!b)) (c-1) next⌋+B c p ≤ u := by
    have ek : (↑(c-1 : ℕ) : ℤ) = (c:ℤ)-1 := by omega
    dsimp [u]
    rw [ek]
  have hl : l=f b c+(c:ℤ)*⌊-polygonEdgeSlope (f b) (c-p) c⌋+negNum (f b) (c-p) c := by
    dsimp [l,negNum]
    rw [show c-(c-p)=p by omega, show (↑(c-p : ℕ) : ℤ)=(c:ℤ)-p by omega]
    ring
  constructor
  · exact ⟨l,u,hl,hu,hh.1⟩
  · intro hw hnum
    have hm := hh.2 (negNum_high _ (by omega) (by omega) hnum)
    have hw' : c-p+2=c-1 := by omega
    rw [hw'] at hm
    exact ⟨l,u,hl,hu,hm⟩

structure CenterData (W c : ℕ) (H : ℤ) (f : Bool → ℕ → ℤ) (color : Bool) where
  p : ℕ
  q : ℕ
  hp : 2 ≤ p
  hq : 2 ≤ q
  hpK : p ≤ c
  hqK : q ≤ W-c
  A : ℤ
  J : ℤ
  t : ℤ
  a : ℤ
  b : ℤ
  e : ℤ
  left_floor : A = -⌊-polygonEdgeSlope (f color) (c-p) c⌋
  right_floor : J = ⌊polygonEdgeSlope (f color) c (c+q)⌋
  cross_floor : t = ⌊polygonEdgeSlope (f (!color)) (c-1) (c+1)⌋
  left_edge : f color (c-p) = f color c-p*A+a
  right_edge : f color (c+q) = f color c+q*J+b
  cross_edge : f (!color) (c+1)-f (!color) (c-1) = 2*t+e
  e_bounds : e=0 ∨ e=1
  a_bounds : 0 ≤ a ∧ a < p
  b_bounds : 0 ≤ b ∧ b < q
  order : (p:ℤ)*q*(A-J) < a*q+b*p
  left : Bounds c p (f color c) (f (!color) (c-1)) (-A) (-t-e) a H
  right : Bounds (W-c) q (f color c) (f (!color) (c+1)) J t b H

theorem extract_center {W c : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool} {H : ℤ}
    (h : ConvexColumns f word W) (color : Bool)
    (hK : 2 ≤ c) (hR : c+2 ≤ W)
    (hc : On W word color c)
    (hL : On W word (!color) (c-1)) (hU : On W word (!color) (c+1))
    (HL : f true 0+f false 0=H) (HR : f true W+f false W=H) :
    ∃ d : CenterData W c H f color,
      On W word color (c-d.p) ∧ On W word color (c+d.q) := by
  obtain ⟨l,hl,hLon,hLgap⟩ := previous_on (W:=W) (word:=word) color (by omega : 0 < c)
  obtain ⟨r,hr,hRon,hRgap⟩ := following_on (W:=W) (word:=word) color (by omega : c < W)
  have hrW := hRon.1
  let p := c-l
  let q := r-c
  have hl' : c-p=l := by dsimp [p]; omega
  have hr' : c+q=r := by dsimp [q]; omega
  have hp : 2 ≤ p := by
    by_contra! hbad
    have he : l=c-1 := by dsimp [p] at hbad; omega
    have hw1 := (on_interior (by omega : 0 < l) (by omega : l < W)).mp hLon
    have hw2 := (on_interior (by omega : 0 < c-1) (by omega : c-1 < W)).mp hL
    rw [he,hw2] at hw1
    cases color <;> simp_all
  have hq : 2 ≤ q := by
    by_contra! hbad
    have he : r=c+1 := by dsimp [q] at hbad; omega
    have hw1 := (on_interior (by omega : 0 < r) (by omega : r < W)).mp hRon
    have hw2 := (on_interior (by omega : 0 < c+1) (by omega : c+1 < W)).mp hU
    rw [he,hw2] at hw1
    cases color <;> simp_all
  have hlblock : ∀ j ≤ p-2, On W word (!color) (c-1-j) := by
    intro j hj
    exact not_on_implies_other (by omega) (hLgap _ (by dsimp [p] at hj; omega) (by omega))
  have hrblock : ∀ j ≤ q-2, On W word (!color) (c+1+j) := by
    intro j hj
    exact not_on_implies_other (by omega) (hRgap _ (by omega) (by dsimp [q] at hj; omega))
  let A := -⌊-polygonEdgeSlope (f color) l c⌋
  let J := ⌊polygonEdgeSlope (f color) c r⌋
  let t := ⌊polygonEdgeSlope (f (!color)) (c-1) (c+1)⌋
  let a := negNum (f color) l c
  let b := num (f color) c r
  let e := num (f (!color)) (c-1) (c+1)
  have hwidth : c+1-(c-1)=2 := by omega
  have hcross : f (!color) (c+1)-f (!color) (c-1)=2*t+e := by
    unfold e t num
    rw [hwidth]
    push_cast
    ring
  have heB := num_bounds (f (!color)) (show c-1 < c+1 by omega)
  rw [hwidth] at heB
  have hecases : e=0∨e=1 := by change 0 ≤ e ∧ e < 2 at heB; omega
  have hleftEdge : f color l=f color c-p*A+a := by unfold a A negNum p; ring
  have hrightEdge : f color r=f color c+q*J+b := by unfold b J num q; ring
  have hleft := left_bounds h color hp (show p ≤ c from Nat.sub_le ..) (by omega)
    (show c-1 < c+1 by omega) hU hc (show On W word color (c-p) by rwa [hl']) hlblock HL
  rw [hl'] at hleft
  have hright := right_bounds h color hq (show c+q ≤ W by rwa [hr'])
    (show c-1 < c+1 by omega) hL hc (show On W word color (c+q) by rwa [hr'])
    hrblock HR
  rw [hr'] at hright
  have eqfloor : ⌊-polygonEdgeSlope (f (!color)) (c-1) (c+1)⌋ = -t-e := by
    apply Int.floor_eq_iff.mpr
    have hs := slope_times_width (f (!color)) (show c-1 < c+1 by omega)
    rw [hwidth] at hs
    norm_num at hs
    have hz : (((f (!color) (c+1)-f (!color) (c-1)) : ℤ) : ℚ)=
        ((2*t+e : ℤ) : ℚ) := by exact_mod_cast hcross
    push_cast at hz
    norm_num at hz
    rw [hz] at hs
    push_cast at hs ⊢
    rcases hecases with he0|he1
    · rw [he0] at hs ⊢
      constructor <;> norm_num at * <;> linarith only [hs]
    · rw [he1] at hs ⊢
      constructor <;> norm_num at * <;> linarith only [hs]
  have hleft' : Bounds c p (f color c) (f (!color) (c-1)) (-A) (-t-e) a H := by
    simpa only [A,neg_neg,eqfloor,a] using hleft
  have hright' : Bounds (W-c) q (f color c) (f (!color) (c+1)) J t b H := hright
  have hlt := h color l c r hl hr hLon hc hRon
  have hlS : (↑p : ℚ)*polygonEdgeSlope (f color) l c = ((p*A-a : ℤ) : ℚ) := by
    have hp' := slope_times_width (f color) hl
    change (↑p : ℚ)*polygonEdgeSlope (f color) l c = _ at hp'
    rw [hp']
    exact_mod_cast (show f color c-f color l=p*A-a by omega)
  have hrS : (↑q : ℚ)*polygonEdgeSlope (f color) c r = ((q*J+b : ℤ) : ℚ) := by
    have hq' := slope_times_width (f color) hr
    change (↑q : ℚ)*polygonEdgeSlope (f color) c r = _ at hq'
    rw [hq']
    exact_mod_cast (show f color r-f color c=q*J+b by omega)
  have hpQ : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hqQ : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hi := mul_lt_mul_of_pos_left hlt (mul_pos hpQ hqQ)
  have ord : (p:ℤ)*q*(A-J) < a*q+b*p := by
    exact_mod_cast (show (p:ℚ)*q*((A:ℚ)-J) < (a:ℚ)*q+b*p by
      push_cast at hlS hrS
      nlinarith only [hi,congrArg (fun v : ℚ => (q:ℚ)*v) hlS,
        congrArg (fun v : ℚ => (p:ℚ)*v) hrS])
  refine ⟨⟨p,q,hp,hq,Nat.sub_le ..,by dsimp[q]; omega,A,J,t,a,b,e,
    (by rw [hl']),(by rw [hr']),rfl,?_,?_,
    hcross,hecases,negNum_bounds _ hl,num_bounds _ hr,ord,hleft',hright'⟩,?_,?_⟩
  · rw [hl']
    exact hleftEdge
  · rw [hr']
    exact hrightEdge
  · change On W word color (c-p)
    rwa [hl']
  · change On W word color (c+q)
    rwa [hr']

theorem odd_singleton_wired {k : ℕ} {f : Bool → ℕ → ℤ} {word : ℕ → Bool} {H : ℤ}
    (h : ConvexColumns f word (2*k)) (color : Bool) (hk : 2 ≤ k)
    (hc : On (2*k) word color k)
    (hL : On (2*k) word (!color) (k-1)) (hU : On (2*k) word (!color) (k+1))
    (HL : f true 0+f false 0=H) (HR : f true (2*k)+f false (2*k)=H)
    (hbnd : ∀ b i, i ≤ 2*k → 0 ≤ f b i) : PolygonArm.F (k-1) ≤ H := by
  obtain ⟨d,_,_⟩ := extract_center h color hk (by omega) hc hL hU HL HR
  have hdist : 2*k-k=k := by omega
  have hq : d.q ≤ k := by simpa only [hdist] using d.hqK
  have right := d.right
  rw [hdist] at right
  exact PolygonSingletonGeometry.odd d.hp d.hq d.hpK hq
    (hbnd color k (by omega)) (hbnd (!color) (k-1) (by omega))
    (hbnd (!color) (k+1) (by omega))
    d.e_bounds d.cross_edge d.a_bounds.1 d.a_bounds.2 d.b_bounds.1 d.b_bounds.2
    d.order d.left right

end PolygonSingletonWiring
end

-- PolygonArms
section
namespace PolygonArms

/-- A nonnegative rational slope residue in reduced form. The reachable
states below start with denominators one and use only positive new widths. -/
structure Residue where
  num : Nat
  den : Nat
  deriving Inhabited, DecidableEq, Repr

def Residue.reduce (n d : Nat) : Residue :=
  ⟨n / n.gcd d, d / n.gcd d⟩

def Residue.rise (f : Residue) (width : Nat) : Nat :=
  width * f.num / f.den + 1

/-- The most recently occupied chain and the second chain are distinguished
by age. The integer potentials are relative to the phase of the length. -/
structure State where
  phase : Nat
  age : Nat
  active : Residue
  other : Residue
  k : Int
  q : Int
  deriving Inhabited, DecidableEq, Repr

def advance (s : State) (switch : Bool) : State :=
  let d := if switch then s.age+1 else 1
  let f := if switch then s.other else s.active
  let g := f.rise d
  ⟨(s.phase+1)%3, if switch then 1 else s.age+1,
    Residue.reduce (g%d) d, if switch then s.active else s.other,
    s.k+(g/d : Nat)-(if s.phase==2 then 1 else 0),
    s.q+s.k+(g : Int)-1⟩

def within (s : State) : Bool :=
  decide (s.q = -2 ∨ s.q = -1) && decide (-1 ≤ s.k ∧ s.k ≤ 1)

def terminal (s : State) : Bool :=
  s.q+s.k+(s.active.rise 1 : Int)+(s.other.rise (s.age+1) : Int)-1 == 0

def accepts (s : State) : List Bool → Bool
  | [] => terminal s
  | b::w => within (advance s b) && accepts (advance s b) w

def table : List State := [
  ⟨0,2,⟨0,1⟩,⟨0,1⟩,0,-1⟩, ⟨1,1,⟨1,3⟩,⟨0,1⟩,0,-1⟩,
  ⟨2,1,⟨1,2⟩,⟨1,3⟩,0,-1⟩, ⟨0,1,⟨1,2⟩,⟨1,2⟩,-1,-1⟩,
  ⟨1,2,⟨0,1⟩,⟨1,2⟩,0,-2⟩, ⟨2,1,⟨2,3⟩,⟨0,1⟩,0,-1⟩,
  ⟨0,1,⟨1,2⟩,⟨2,3⟩,-1,-1⟩,
  ⟨0,2,⟨0,1⟩,⟨1,3⟩,0,-1⟩, ⟨0,4,⟨0,1⟩,⟨1,2⟩,1,-1⟩,
  ⟨0,4,⟨0,1⟩,⟨2,3⟩,1,-1⟩, ⟨1,2,⟨0,1⟩,⟨2,3⟩,0,-2⟩,
  ⟨1,1,⟨0,1⟩,⟨1,2⟩,0,-1⟩, ⟨1,3,⟨0,1⟩,⟨0,1⟩,1,-1⟩,
  ⟨1,3,⟨0,1⟩,⟨1,3⟩,1,-1⟩, ⟨2,3,⟨0,1⟩,⟨1,2⟩,1,-2⟩,
  ⟨2,3,⟨0,1⟩,⟨2,3⟩,1,-2⟩, ⟨2,2,⟨0,1⟩,⟨0,1⟩,1,-1⟩,
  ⟨2,2,⟨0,1⟩,⟨1,2⟩,1,-1⟩]

def node (i : Fin 18) : State := table[i.val]!
def code (i : Fin 18) : Nat := min i.val 7

def transition : Nat → Bool → Nat
  | 0,true => 1
  | 1,true => 2
  | 2,true => 3
  | 3,false => 4
  | 4,true => 5
  | 5,false => 0
  | 5,true => 6
  | _,_ => 7

def language (a : Nat) : List Bool → Bool
  | [] => a < 7
  | b::w => language (transition a b) w

theorem dead (w : List Bool) : language 7 w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

private theorem outputs :
    ∀ i : Fin 18, terminal (node i) = decide (code i < 7) := by decide

set_option maxRecDepth 2048 in
theorem successors : ∀ (i : Fin 18) (b : Bool),
    if within (advance (node i) b) then
      ∃ j : Fin 18, node j = advance (node i) b ∧ code j = transition (code i) b
    else transition (code i) b = 7 := by decide

/-- Exact language equivalence for every finite arm length, established by
kernel computation of the finite transition table and induction on the word. -/
theorem simulation (w : List Bool) : ∀ i : Fin 18,
    accepts (node i) w = language (code i) w := by
  induction w with
  | nil => exact outputs
  | cons b w ih =>
    intro i
    have hs := successors i b
    cases hb : within (advance (node i) b) with
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
      simp [accepts,language,hb,hs,dead]
    | true =>
      simp only [hb, ↓reduceIte] at hs
      obtain ⟨j, hj, hc⟩ := hs
      simp only [accepts, hb, Bool.true_and, language]
      rw [← hj, ← hc, ih]

structure Chain where
  x : Nat
  y : Nat
  integral : Nat
  fraction : Residue
  deriving Repr

def extendChain (c : Chain) (x : Nat) : Chain :=
  let d := x - c.x
  let g := c.fraction.rise d
  ⟨x, c.y + c.integral*d + g, c.integral + g/d,
    Residue.reduce (g%d) d⟩

/-- Ordinary ordinates for the right arm. The upper chain is recorded by
its vertical distance from the top of the bounding box. -/
def rightArm (height x : Nat) (lower upper : Chain) (activeUpper : Bool) :
    List Bool → List Nat
  | [] => [(extendChain lower x).y]
  | b::w =>
    let isUpper := if b then !activeUpper else activeUpper
    if isUpper then
      let z := extendChain upper x
      (height - z.y)::rightArm height (x+1) lower z true w
    else
      let y := extendChain lower x
      y.y::rightArm height (x+1) y upper false w

end PolygonArms
end

-- PolygonArmLanguage
section
namespace PolygonArmLanguage

open PolygonArm
open PolygonArms (node accepts terminal within language)

def bare (x : PolygonArms.State) : State :=
  ⟨(x.active.num : ℚ) / x.active.den, (x.other.num : ℚ) / x.other.den,
    x.age, x.k, x.q⟩

def realize (x : PolygonArms.State) (t : ℕ) : State :=
  shift (bare x) (F t) ((t : ℤ) / 3)

set_option maxRecDepth 4096 in
private theorem table_step : ∀ (i : Fin 18) (b : Bool),
    advance (bare (node i)) (!b) =
      shift (bare (PolygonArms.advance (node i) b)) 1
        (if (node i).phase = 2 then 1 else 0) := by decide +kernel

private theorem table_end : ∀ i : Fin 18,
    terminal (node i) = decide (endpoint (bare (node i)) = 1) := by decide +kernel

private theorem shift_step (v : State) (a b : ℤ) (i : Bool) :
    advance (shift v a b) i = shift (advance v i) (a+b) b := by
  cases i <;> simp [advance,shift,width,rise,carry,nextFrac] <;> constructor <;> ring

private theorem double_shift (v : State) (a b c d : ℤ) :
    shift (shift v a b) c d = shift v (a+c) (b+d) := by
  simp [shift,add_assoc]

theorem realize_step (i : Fin 18) (b : Bool) (t : ℕ) (phase : (node i).phase = t%3) :
    advance (realize (node i) t) (!b) = realize (PolygonArms.advance (node i) b) (t+1) := by
  simp only [realize,shift_step,table_step,double_shift,F,Nat.cast_add,Nat.cast_one,phase]
  congr 1
  · omega
  · split <;> omega

private theorem phase_step (i : Fin 18) (b : Bool) (t : ℕ) (phase : (node i).phase = t%3) :
    (PolygonArms.advance (node i) b).phase = (t+1)%3 := by
  change ((node i).phase+1)%3 = _
  omega

private theorem realize_end (i : Fin 18) (t : ℕ) :
    endpoint (realize (node i) t) = F (t+1) ↔ terminal (node i) = true := by
  rw [table_end]
  simp only [decide_eq_true_eq]
  change (bare (node i)).p + F t + ((bare (node i)).s + (t : ℤ)/3) + 1 +
    rise (bare (node i)) = F t + 1 + (t : ℤ)/3 ↔ _ 
  unfold endpoint
  omega

private theorem within_of_optimal (x : PolygonArms.State) (t : ℕ) (w : List Bool)
    (inv : Inv t (realize x t))
    (opt : cost (realize x t) w = F (t+w.length+1)) : within x = true := by
  have hb := optimal_budget inv opt
  simp [realize,shift,bare] at hb
  simpa [within] using hb

theorem cost_iff (w : List Bool) (i : Fin 18) (t : ℕ) (phase : (node i).phase = t%3)
    (inv : Inv t (realize (node i) t)) :
    cost (realize (node i) t) (w.map Bool.not) = F (t+w.length+1) ↔
      accepts (node i) w = true := by
  induction w generalizing i t with
  | nil => exact realize_end i t
  | cons b w ih =>
    have step := realize_step i b t phase
    have nextInv := inv_step inv (!b)
    rw [step] at nextInv
    have phase' := phase_step i b t phase
    simp only [List.map_cons,cost,step,List.length_cons,accepts,Bool.and_eq_true]
    rw [show t + (w.length + 1) + 1 = t+1+w.length+1 by omega]
    constructor
    · intro opt
      have ok := within_of_optimal _ (t+1) (w.map Bool.not) nextInv (by simpa using opt)
      have link := PolygonArms.successors i b
      rw [if_pos ok] at link
      obtain ⟨j,hj,_⟩ := link
      rw [← hj] at phase' nextInv opt ⊢
      exact ⟨by simpa [hj] using ok,(ih j (t+1) phase' nextInv).mp opt⟩
    · rintro ⟨ok, acc⟩
      have link := PolygonArms.successors i b
      rw [if_pos ok] at link
      obtain ⟨j,hj,_⟩ := link
      rw [← hj] at phase' nextInv acc ⊢
      exact (ih j (t+1) phase' nextInv).mpr acc

theorem center_language (w : List Bool) :
    cost center (w.map Bool.not) = F (w.length+1) ↔ language 0 w = true := by
  have he : realize (node 0) 0 = center := by decide +kernel
  have h := cost_iff w 0 0 (by decide) (he.symm ▸ inv_center)
  rw [PolygonArms.simulation] at h
  simpa only [he,Nat.zero_add,show PolygonArms.code 0 = 0 by decide] using h

def cycleBit (k : Fin 6) : Bool := k.val != 3 && k.val != 5
def nextIndex (k : Fin 6) : Fin 6 := ⟨(k.val+1)%6, Nat.mod_lt _ (by decide)⟩
def cycleWord (k : Fin 6) : ℕ → List Bool
  | 0 => []
  | n+1 => cycleBit k :: cycleWord (nextIndex k) n

theorem cycle_ok (k : Fin 6) (n : ℕ) : language k.val (cycleWord k n) = true := by
  have step : ∀ j : Fin 6, PolygonArms.transition j (cycleBit j) = (nextIndex j).val := by decide
  induction n generalizing k with
  | zero => simpa [cycleWord,language] using (show k.val < 7 by omega)
  | succ n ih => simpa only [cycleWord,language,step] using ih (nextIndex k)

@[simp] theorem cycle_length (k : Fin 6) (n : ℕ) : (cycleWord k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [cycleWord,ih]

theorem cycle_cost (n : ℕ) : cost center ((cycleWord 0 n).map Bool.not) = F (n+1) := by
  simpa only [cycle_length] using (center_language _).mpr (cycle_ok 0 n)

end PolygonArmLanguage
end

-- PolygonIsolatedEndpoint
section
namespace PolygonIsolatedEndpoint
open PolygonArm PolygonArmGeometry PolygonArmLanguage

end PolygonIsolatedEndpoint
end

-- PolygonEvenCenter
section
namespace PolygonEvenCenter
open PolygonArm PolygonArmGeometry PolygonCenterGeometry PolygonChainColumns PolygonEvenPaired

end PolygonEvenCenter
end

-- PolygonOddWiring
section
namespace PolygonOddWiring

open PolygonArm PolygonArmGeometry PolygonRunGeometry PolygonCenterGeometry PolygonChainColumns

def shade (y : ℕ → ℤ) (a i b : ℕ) : ℚ :=
  (y a : ℚ) + ((i-a : ℕ) : ℚ) * polygonEdgeSlope y a b

theorem shade_far (y : ℕ → ℤ) {a i b : ℕ} (hai : a ≤ i) (hib : i ≤ b)
    (hab : a < b) :
    (y b : ℚ) = shade y a i b + ((b-i : ℕ) : ℚ)*polygonEdgeSlope y a b := by
  have hd : (↑(i-a : ℕ) : ℚ)+(↑(b-i : ℕ) : ℚ) = (↑(b-a : ℕ) : ℚ) := by
    rw [Nat.cast_sub hai,Nat.cast_sub hib,Nat.cast_sub hab.le]
    ring
  have he := slope_times_width y hab
  push_cast at he
  unfold shade
  nlinarith only [he,congrArg (fun v : ℚ => v*polygonEdgeSlope y a b) hd]

theorem shade_nonneg (y : ℕ → ℤ) {a i b : ℕ} (hai : a ≤ i) (hib : i ≤ b)
    (hab : a < b) (ha : 0 ≤ y a) (hb : 0 ≤ y b) : 0 ≤ shade y a i b := by
  have h1 : (0 : ℚ) ≤ (↑(i-a : ℕ) : ℚ) := by positivity
  have he := shade_far y hai hib hab
  have hcast : (0 : ℚ) ≤ (y a : ℚ) := by exact_mod_cast ha
  have hcast' : (0 : ℚ) ≤ (y b : ℚ) := by exact_mod_cast hb
  by_cases hs : 0 ≤ polygonEdgeSlope y a b
  · exact add_nonneg hcast (mul_nonneg h1 hs)
  · have hneg : polygonEdgeSlope y a b ≤ 0 := le_of_not_ge hs
    have hdiff : shade y a i b ≥ (y b : ℚ) := by
      have hh := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℚ) ≤ (↑(b-i : ℕ) : ℚ) by positivity) hneg
      linarith only [he,hh]
    exact hcast'.trans hdiff

theorem upper_extrap_value {W : ℕ} (y : ℕ → ℤ) {a i b : ℕ}
    (hai : a ≤ i) (hib : i ≤ b) (hab : a < b) (hbW : b ≤ W) :
    (extrap W y a b : ℚ) = shade y a i b +
      (↑(W-i : ℕ) : ℚ)*⌊polygonEdgeSlope y a b⌋ +
      (↑(b-i : ℕ) : ℚ)*frac (polygonEdgeSlope y a b) := by
  have he := shade_far y hai hib hab
  have hd : (↑(W-b : ℕ) : ℚ)+(↑(b-i : ℕ) : ℚ) = (↑(W-i : ℕ) : ℚ) := by
    rw [Nat.cast_sub hbW,Nat.cast_sub hib,Nat.cast_sub (hib.trans hbW)]
    ring
  unfold extrap frac
  push_cast
  nlinarith only [he,congrArg (fun v : ℚ => v*(⌊polygonEdgeSlope y a b⌋ : ℚ)) hd]

theorem ray_long {W c l r : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ}
    (h : ConvexColumns f word W) (b : Bool) {H ell : ℤ}
    (Hend : f true W+f false W=H)
    (hl : l < c) (hr : c+1 < r) (hrW : r ≤ W)
    (hL : On W word (!b) l) (hR : On W word (!b) r)
    (hblock : ∀ j, c ≤ j → j < r → On W word b j)
    (hbase : ell ≤ riseAt (f b) c) :
    let K := W-c
    let v := r-c
    let s := polygonEdgeSlope (f (!b)) l r
    (f b c : ℚ)+shade (f (!b)) l c r+(K : ℚ)*(ell+⌊s⌋ : ℤ)+
      B K v+(v : ℚ)*frac s+C (K-v) ≤ H := by
  dsimp
  let v := r-c
  have hv : 2 ≤ v := by dsimp [v]; omega
  have hv' : c+v=r := by dsimp [v]; omega
  have hrw : c+v ≤ W := by rwa [hv']
  have hrun : ∀ j ≤ v-1, On W word b (c+j) := fun j hj => hblock _ (by omega) (by omega)
  have hright : On W word (!b) (c+v) := by rwa [hv']
  have hh := right_run h b hv hrw (show l < c+v by omega) hL hright hrun hbase
  rw [hv',Hend] at hh
  have h' : ((f b c+(↑(W-c : ℕ) : ℤ)*ell+B (W-c) (r-c)+
      extrap W (f (!b)) l r+C (W-c-(r-c))) : ℚ) ≤ (H : ℚ) := by
    exact_mod_cast hh
  push_cast at h'
  rw [upper_extrap_value (f (!b)) hl.le (by omega) (by omega) hrW] at h'
  push_cast
  linarith only [h']

theorem reverse_floor_frac (s : ℚ) :
    ⌊-s⌋ = -⌊s⌋ - (if frac s=0 then 0 else 1) ∧
    frac (-s) = (if frac s=0 then 0 else 1) - frac s := by
  have hf := frac_bounds s
  have h : (-s : ℚ) = (-(⌊s⌋ : ℤ) : ℚ)-frac s := by unfold frac; ring
  have hfl : ⌊-s⌋ = -⌊s⌋ - (if frac s=0 then 0 else 1) := by
    by_cases hz : frac s=0
    · rw [h,hz,sub_zero,← Int.cast_neg,Int.floor_intCast]
      simp
    · have hfpos : 0 < frac s := lt_of_le_of_ne hf.1 (Ne.symm hz)
      simp only [hz, if_false]
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith only [h,hf.2,hfpos]
  refine ⟨hfl,?_⟩
  unfold frac at ⊢
  change -s - (⌊-s⌋ : ℚ) = (if frac s=0 then 0 else 1) - frac s
  rw [hfl]
  push_cast
  split_ifs <;> linarith only [h]

theorem signed_shade (y : ℕ → ℤ) {l k r : ℕ} (hl : l ≤ k) :
    let s := polygonEdgeSlope y l r
    let f := frac s
    let u := k-l
    (y l : ℚ)+(l : ℚ)*⌊-s⌋ =
      shade y l k r - (k : ℚ)*⌊s⌋ - (u : ℚ)*f -
        ((k : ℚ)-u)*(if f=0 then 0 else 1) := by
  dsimp
  have hd := Nat.cast_sub (R:=ℚ) hl
  have he := (reverse_floor_frac (polygonEdgeSlope y l r)).1
  have hf : polygonEdgeSlope y l r = (⌊polygonEdgeSlope y l r⌋ : ℚ)+frac (polygonEdgeSlope y l r) := by unfold frac; ring
  rw [he,hd]
  unfold shade
  rw [hd]
  push_cast
  split_ifs <;> nlinarith only [hf,congrArg (fun v : ℚ => ((k : ℚ)-l)*v) hf]

theorem odd_long_two_wired {k l r : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ}
    (h : ConvexColumns f word (2*k)) (b : Bool) {H : ℤ}
    (HL : f true 0+f false 0=H) (HR : f true (2*k)+f false (2*k)=H)
    (hbnd : ∀ b i, i ≤ 2*k → 0 ≤ f b i)
    (hl : l+1 < k) (hr : k+1 < r) (hrW : r ≤ 2*k)
    (hL : On (2*k) word (!b) l) (hR : On (2*k) word (!b) r)
    (gap : ∀ j, l < j → j < r → On (2*k) word b j) :
    F (k-1) ≤ H := by
  let ell := riseAt (f b) (k-1)
  let s := polygonEdgeSlope (f (!b)) l r
  let u := k-l
  let v := r-k
  let fbar := frac s
  let hc := (f b k : ℚ)+shade (f (!b)) l k r
  let z : ℤ := ell+⌊s⌋
  have hk : 0 < k := by omega
  have hu : 2 ≤ u := by dsimp[u]; omega
  have hv : 2 ≤ v := by dsimp[v]; omega
  have huk : u ≤ k := Nat.sub_le ..
  have hvk : v ≤ k := by dsimp[v]; omega
  have hll : k-u=l := by dsimp[u]; omega
  have hlblock : ∀ j ≤ u-1, On (2*k) word b (k-j) := by
    intro j hj
    apply gap _ (by dsimp[u] at hj; omega) (by omega)
  have hlbase : -ell ≤ f b (k-1)-f b k := by
    unfold ell riseAt
    rw [show k-1+1=k by omega]
    omega
  have hlraw := left_run h b hu huk (by omega) (show k-u < r by omega) hR
    (show On (2*k) word (!b) (k-u) by rwa [hll]) hlblock hlbase
  rw [hll,HL] at hlraw
  have hlraw' : ((f b k+(k:ℤ)*(-ell)+B k u+
      (f (!b) l+(l:ℤ)*⌊-s⌋)+C l : ℤ) : ℚ) ≤ H := by exact_mod_cast hlraw
  have he := signed_shade (f (!b)) (r:=r) (show l ≤ k by omega)
  change (f (!b) l : ℚ)+(l:ℚ)*⌊-s⌋ =
    shade (f (!b)) l k r - (k:ℚ)*⌊s⌋ - (u:ℚ)*fbar -
      ((k:ℚ)-u)*(if fbar=0 then 0 else 1) at he
  have hLeft : hc-(k:ℚ)*z+B k u-u*fbar-((k:ℚ)-u)*(if fbar=0 then 0 else 1)+
      C (k-u) ≤ H := by
    rw [hll]
    unfold hc z
    push_cast at hlraw' ⊢
    nlinarith only [hlraw',he]
  have hle : ell+1 ≤ riseAt (f b) k := by
    have e1 : k-1+1=k := by omega
    have e2 : k-1+2=k+1 := by omega
    have hi0 := gap (k-1) (by omega) (by omega)
    have hi1 : On (2*k) word b (k-1+1) := by rw [e1]; exact gap k (by omega) (by omega)
    have hi2 : On (2*k) word b (k-1+2) := by rw [e2]; exact gap (k+1) (by omega) (by omega)
    have h := consecutive_rises h b hi0 hi1 hi2
    rwa [e1] at h
  have hRraw := ray_long h b HR (show l < k by omega) hr hrW hL hR
    (fun j hj hjr => gap j (by omega) hjr) hle
  have hRight : hc+(k:ℚ)*((z:ℚ)+1)+B k v+v*fbar+C (k-v) ≤ H := by
    dsimp at hRraw
    rw [show 2*k-k=k by omega] at hRraw
    unfold hc z
    push_cast at hRraw ⊢
    nlinarith only [hRraw]
  have h0 : 0 ≤ hc := add_nonneg (by exact_mod_cast hbnd b k (by omega))
    (shade_nonneg _ (show l ≤ k by omega) (by omega) (by omega)
      (hbnd (!b) l (by omega)) (hbnd (!b) r hrW))
  exact odd_long_two hu hv huk hvk h0 (frac_bounds s).1 (frac_bounds s).2 hLeft hRight

theorem odd_long_boundary_wired {k r : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ}
    (h : ConvexColumns f word (2*k)) (b : Bool) {H : ℤ}
    (HL : f true 0+f false 0=H) (HR : f true (2*k)+f false (2*k)=H)
    (hbnd : ∀ b i, i ≤ 2*k → 0 ≤ f b i)
    (hk : 2 ≤ k) (hr : k+1 < r) (hrW : r ≤ 2*k)
    (hL : On (2*k) word (!b) (k-1)) (hR : On (2*k) word (!b) r)
    (gap : ∀ j, k-1 < j → j < r → On (2*k) word b j) :
    F (k-1) ≤ H := by
  let ell := riseAt (f b) k
  let s := polygonEdgeSlope (f (!b)) (k-1) r
  let v := r-k
  let fbar := frac s
  let hc := (f b k : ℚ)+shade (f (!b)) (k-1) k r
  let z : ℤ := ell+⌊s⌋
  have hv : 2 ≤ v := by dsimp[v]; omega
  have hvk : v ≤ k := by dsimp[v]; omega
  have hleft := left_run_one h b (show 0 < k by omega) (show k ≤ 2*k by omega)
    (show k-1 < r by omega) hR hL (show k < k+1 by omega)
    (gap (k+1) (by omega) hr) (gap k (by omega) (by omega))
  rw [HL,slope_unit] at hleft
  change f b k+(k:ℤ)*⌊-(ell:ℚ)⌋+
    (f (!b) (k-1)+(↑(k-1 : ℕ) : ℤ)*⌊-s⌋)+C (k-1) ≤ H at hleft
  rw [← Int.cast_neg,Int.floor_intCast] at hleft
  have hleft' : ((f b k+(k:ℤ)*(-ell)+
      (f (!b) (k-1)+(↑(k-1 : ℕ) : ℤ)*⌊-s⌋)+C (k-1) : ℤ) : ℚ) ≤ H :=
    by exact_mod_cast hleft
  have he := signed_shade (f (!b)) (r:=r) (show k-1 ≤ k by omega)
  dsimp at he
  rw [show k-(k-1)=1 by omega,Nat.cast_one,one_mul] at he
  change (f (!b) (k-1) : ℚ)+(↑(k-1 : ℕ):ℚ)*⌊-s⌋ =
    shade (f (!b)) (k-1) k r - (k:ℚ)*⌊s⌋ - fbar -
      ((k:ℚ)-1)*(if fbar=0 then 0 else 1) at he
  have hLeft : hc-(k:ℚ)*z-fbar-((k:ℚ)-1)*(if fbar=0 then 0 else 1)+
      C (k-1) ≤ H := by
    unfold hc z
    push_cast at hleft' ⊢
    nlinarith only [hleft',he]
  have hRraw := ray_long h b HR (show k-1 < k by omega) hr hrW hL hR
    (fun j hj hjr => gap j (by omega) hjr) (le_refl ell)
  have hRight : hc+(k:ℚ)*z+B k v+v*fbar+C (k-v) ≤ H := by
    dsimp at hRraw
    rw [show 2*k-k=k by omega] at hRraw
    unfold hc z
    push_cast at hRraw ⊢
    nlinarith only [hRraw]
  have h0 : 0 ≤ hc := add_nonneg (by exact_mod_cast hbnd b k (by omega))
    (shade_nonneg _ (by omega) (by omega) (by omega)
      (hbnd (!b) (k-1) (by omega)) (hbnd (!b) r hrW))
  exact odd_long_one hv hvk h0 (frac_bounds s).1 (frac_bounds s).2 hLeft hRight

end PolygonOddWiring
end

-- PolygonOddLower
section
namespace PolygonOddWiring

open PolygonArm PolygonArmGeometry PolygonCenterGeometry PolygonChainColumns PolygonSingletonWiring

theorem odd_lower {k : ℕ} {word : ℕ → Bool} {f : Bool → ℕ → ℤ} {H : ℤ}
    (hk : 2 ≤ k) (hc : ConvexColumns f word (2*k))
    (nn : ∀ b i, i ≤ 2*k → 0 ≤ f b i)
    (HL : f true 0+f false 0=H) (HR : f true (2*k)+f false (2*k)=H) :
    F (k-1) ≤ H := by
  let b := word k
  obtain ⟨l,r,hl,hr,hL,hR,gap⟩ := classify (W:=2*k) b (by omega) (by omega) (rfl : word k=b)
  have hrW := hR.1
  by_cases hleft : l=k-1
  · subst l
    by_cases hright : r=k+1
    · subst r
      exact odd_singleton_wired hc b hk (gap k (by omega) hr) hL hR HL HR nn
    · exact odd_long_boundary_wired hc b HL HR nn hk (by omega) hrW hL hR gap
  · by_cases hright : r=k+1
    · subst r
      let g : Bool → ℕ → ℤ := fun b i => f b (2*k-i)
      let rev : ℕ → Bool := fun i => word (2*k-i)
      have hg : ConvexColumns g rev (2*k) := reverse_columns hc
      have gzero : g true 0+g false 0=H := by simpa [g] using HR
      have gend : g true (2*k)+g false (2*k)=H := by simpa [g] using HL
      have gnn : ∀ b i, i ≤ 2*k → 0 ≤ g b i := by
        intro c i hi
        exact nn c _ (by omega)
      have gL : On (2*k) rev (!b) (k-1) := by
        apply (on_reverse_iff (show k-1 ≤ 2*k by omega)).mpr
        rwa [show 2*k-(k-1)=k+1 by omega]
      have gR : On (2*k) rev (!b) (2*k-l) := by
        apply (on_reverse_iff (Nat.sub_le ..)).mpr
        rwa [show 2*k-(2*k-l)=l by omega]
      have ggap : ∀ j, k-1 < j → j < 2*k-l → On (2*k) rev b j := by
        intro j hj hj'
        apply (on_reverse_iff (show j ≤ 2*k by omega)).mpr
        exact gap _ (by omega) (by omega)
      exact odd_long_boundary_wired hg b gzero gend gnn hk (by omega)
        (Nat.sub_le ..) gL gR ggap
    · exact odd_long_two_wired hc b HL HR nn (by omega) (by omega) hrW hL hR gap

end PolygonOddWiring
end

-- PolygonRows
section

open scoped Pointwise

namespace OMA.S_oeis_a285521
namespace PolygonRows

theorem valid_truncate {m n : ℕ} {f : ℕ → ℕ}
    (h : Valid n f) (hmn : m ≤ n) : Valid m f := by
  have incl : Finset.Icc 1 m ⊆ Finset.Icc 1 n := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, hi.2.trans hmn⟩
  refine ⟨fun i hi => h.1 i (incl hi), ?_⟩
  intro i hi hpt
  apply h.2 i (incl hi)
  apply convexHull_mono _ hpt
  rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩
  exact ⟨j, ⟨incl hj, hji⟩, rfl⟩

private theorem pt_sub {f : ℕ → ℕ} {d i : ℕ} (hi : d ≤ f i) :
    pt (fun j => f j - d) i = ((0 : ℝ), -(d : ℝ)) +ᵥ pt f i := by
  change ((i : ℝ), ((f i - d : ℕ) : ℝ)) = (0 + (i : ℝ), -(d : ℝ) + (f i : ℝ))
  rw [Nat.cast_sub hi]
  simp [sub_eq_add_neg, add_comm]

theorem valid_sub {n d : ℕ} {f : ℕ → ℕ}
    (h : Valid n f) (hd : ∀ i ∈ Finset.Icc 1 n, d + 1 ≤ f i) :
    Valid n (fun i => f i - d) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · change 1 ≤ f i - d
    have := hd i hi
    omega
  intro i hi hpt
  let v : ℝ × ℝ := (0, -(d : ℝ))
  let S := {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}
  have hS : pt (fun j => f j - d) '' S = v +ᵥ (pt f '' S) := by
    rw [← Set.image_vadd]
    ext p
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨pt f j, ⟨j, hj, rfl⟩, (pt_sub (by have := hd j hj.1; omega)).symm⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, pt_sub (by have := hd j hj.1; omega)⟩
  change pt (fun j => f j - d) i ∈ convexHull ℝ (pt (fun j => f j - d) '' S) at hpt
  have hdi : d ≤ f i := by have := hd i hi; omega
  rw [hS, convexHull_vadd, pt_sub hdi] at hpt
  exact h.2 i hi (Set.vadd_mem_vadd_set_iff.mp hpt)

theorem height_sub {n d : ℕ} {f : ℕ → ℕ}
    (hd : ∀ i ∈ Finset.Icc 1 n, d ≤ f i) :
    height n (fun i => f i - d) = height n f := by
  unfold height
  apply Finset.sup_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have := hd i hi
  have := hd j hj
  change (f i - d) - (f j - d) = f i - f j
  omega

theorem row_has_one {n : ℕ} {f : ℕ → ℕ} (hn : 1 ≤ n)
    (h : IsRow n f) : ∃ i ∈ Finset.Icc 1 n, f i = 1 := by
  by_contra! hnone
  have ht : ∀ i ∈ Finset.Icc 1 n, 1 + 1 ≤ f i :=
    fun i hi => by have := hnone i hi; have := h.1.1 i hi; omega
  have h₁ : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  apply h.2.2
  refine ⟨fun i => f i - 1, valid_sub h.1 ht, height_sub
    (fun i hi => by have := ht i hi; omega), 1, h₁, ?_, ?_⟩
  · omega
  · have := ht 1 h₁
    change f 1 - 1 < f 1
    omega

theorem diff_le_height {n i j : ℕ} {f : ℕ → ℕ}
    (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) :
    f i - f j ≤ height n f := by
  unfold height
  exact Finset.le_sup (f := fun q : ℕ × ℕ => f q.1 - f q.2)
    (b := (i,j)) (Finset.mem_product.mpr ⟨hi,hj⟩)

theorem height_succ_eq_sup {n : ℕ} {f : ℕ → ℕ} (h : Valid n f)
    (h₁ : ∃ i ∈ Finset.Icc 1 n, f i = 1) :
    height n f + 1 = (Finset.Icc 1 n).sup f := by
  obtain ⟨j, hj, hx⟩ := h₁
  have hp : 1 ≤ (Finset.Icc 1 n).sup f := by
    simpa [hx] using (Finset.le_sup (f := f) hj)
  apply le_antisymm
  · have hbound : height n f ≤ (Finset.Icc 1 n).sup f - 1 := by
      unfold height
      apply Finset.sup_le
      rintro ⟨i,k⟩ hik
      obtain ⟨hi,hk⟩ := Finset.mem_product.mp hik
      have hfk : 1 ≤ f k := h.1 k hk
      have hfi : f i ≤ (Finset.Icc 1 n).sup f :=
        Finset.le_sup (f := f) hi
      change f i - f k ≤ (Finset.Icc 1 n).sup f - 1
      omega
    omega
  · apply Finset.sup_le
    intro i hi
    have hdiff : f i - f j ≤ height n f := diff_le_height hi hj
    omega

theorem row_sup_eq_of_height_eq {m n : ℕ} {f g : ℕ → ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hf : IsRow m f) (hg : IsRow n g)
    (he : height m f = height n g) :
    (Finset.Icc 1 m).sup f = (Finset.Icc 1 n).sup g := by
  rw [← height_succ_eq_sup hf.1 (row_has_one hm hf),
    ← height_succ_eq_sup hg.1 (row_has_one hn hg), he]

theorem row_height_eq_minimum {n H : ℕ} {f : ℕ → ℕ} (hf : IsRow n f)
    (lower : ∀ g, Valid n g → H ≤ height n g)
    (upper : ∃ g, Valid n g ∧ height n g ≤ H) : height n f = H := by
  obtain ⟨g, hg, hH⟩ := upper
  exact le_antisymm ((hf.2.1 g hg).trans hH) (lower f hf.1)

theorem const_valid_of_le_two {n : ℕ} (hn : n ≤ 2) :
    Valid n (fun _ => 1) := by
  refine ⟨fun _ _ => le_rfl, ?_⟩
  intro i hi hpt
  have hsub : pt (fun _ => 1) '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}
      ⊆ {pt (fun _ => 1) (3-i)} := by
    rintro _ ⟨j, ⟨hj, hji⟩, rfl⟩
    have h₁ := Finset.mem_Icc.mp hi
    have h₂ := Finset.mem_Icc.mp hj
    have he : j = 3-i := by omega
    simp [he]
  have hm := convexHull_mono (𝕜 := ℝ) hsub hpt
  rw [convexHull_singleton, Set.mem_singleton_iff] at hm
  have hx : (i : ℝ) = ((3-i : ℕ) : ℝ) := congrArg Prod.fst hm
  have he : i = 3-i := by exact_mod_cast hx
  omega

theorem row_height_eq_zero_of_le_two {n : ℕ} {f : ℕ → ℕ}
    (hn : n ≤ 2) (hf : IsRow n f) : height n f = 0 := by
  apply row_height_eq_minimum hf (fun _ _ => Nat.zero_le _)
  refine ⟨fun _ => 1, const_valid_of_le_two hn, ?_⟩
  unfold height
  exact Finset.sup_le (fun _ _ => le_rfl)

theorem small_adjacent_sup {n : ℕ} {f g : ℕ → ℕ}
    (hn : n = 2) (hf : IsRow n f) (hg : IsRow (n-1) g) :
    (Finset.Icc 1 n).sup f = (Finset.Icc 1 (n-1)).sup g := by
  apply row_sup_eq_of_height_eq (by omega) (by omega) hf hg
  rw [row_height_eq_zero_of_le_two (by omega) hf,
      row_height_eq_zero_of_le_two (by omega) hg]

end PolygonRows
end OMA.S_oeis_a285521
end

-- PolygonSiteGeometry
section
namespace PolygonSiteGeometry
open OMA.S_oeis_a285521 PolygonChains PolygonChainColumns PolygonArmGeometry

def rowY (f : ℕ → ℕ) (i : ℕ) : ℕ := f (i+1)-1

theorem row_box {W : ℕ} {f : ℕ → ℕ} (h : IsRow (W+1) f) :
    ∀ i ≤ W, rowY f i ≤ height (W+1) f := by
  obtain ⟨j,jIn,one⟩ := PolygonRows.row_has_one (by omega) h
  intro i hi
  have diff := PolygonRows.diff_le_height (f:=f) (i:=i+1)
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) jIn
  simpa [rowY,one] using diff

theorem strict_congr {W : ℕ} {y z : ℕ → ℤ} (eq : ∀ i ≤ W, y i=z i) :
    StrictVertices W y ↔ StrictVertices W z := by
  have pts (i : ℕ) (hi : i ≤ W) : point y i = point z i := by simp [point,eq i hi]
  have sets (i : ℕ) : other W y i = other W z i := by
    unfold other
    ext v
    constructor <;> rintro ⟨j,hj,rfl⟩
    · exact ⟨j,hj,(pts j hj.1).symm⟩
    · exact ⟨j,hj,pts j hj.1⟩
  constructor
  · intro h i hi
    rw [← pts i hi,← sets i]; exact h i hi
  · intro h i hi
    rw [pts i hi,sets i]; exact h i hi

theorem valid_strict {W : ℕ} {f : ℕ → ℕ} (h : OMA.S_oeis_a285521.Valid (W+1) f) :
    StrictVertices W (fun i => (rowY f i : ℤ)) := by
  have src := (source_iff (W:=W) f 1).mpr h.2
  apply (strict_congr (y:=fun i => (f (i+1):ℤ)-1) (z:=fun i => (rowY f i:ℤ)) ?_).mp src
  intro i hi
  have pos := h.1 (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  simp [rowY,Nat.cast_sub pos]

theorem normalized_nonneg {W : ℕ} {f : ℕ → ℕ} (h : IsRow (W+1) f) (b : Bool)
    (i : ℕ) (hi : i ≤ W) :
    0 ≤ values (height (W+1) f) (fun x => (rowY f x:ℤ)) b i := by
  have upper : (rowY f i:ℤ) ≤ height (W+1) f := by exact_mod_cast row_box h i hi
  cases b <;> simp [values] <;> omega

theorem endpoint_sum (H : ℤ) (y : ℕ → ℤ) (i : ℕ) :
    values H y true i + values H y false i = H := by simp [values]

end PolygonSiteGeometry
end

-- PolygonArmConstruct
section

namespace PolygonArmConstruct

open PolygonArmGeometry

private theorem cast_diff_pos {a b : ℕ} (h : a < b) : (0 : ℚ) < (b : ℚ)-a := by
  exact sub_pos.mpr (by exact_mod_cast h)

private theorem slope_mul (y : ℕ → ℤ) {a b : ℕ} (h : a < b) :
    polygonEdgeSlope y a b*((b : ℚ)-a) = (y b : ℚ)-(y a : ℚ) := by
  exact div_mul_cancel₀ _ (cast_diff_pos h).ne'

theorem slope_between {y : ℕ → ℤ} {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (h : polygonEdgeSlope y a b < polygonEdgeSlope y b c) :
    polygonEdgeSlope y a b < polygonEdgeSlope y a c ∧ polygonEdgeSlope y a c < polygonEdgeSlope y b c := by
  have hac := hab.trans hbc
  have h₀ := slope_mul y hab
  have h₁ := slope_mul y hbc
  have h₂ := slope_mul y hac
  have h₃ := mul_pos (sub_pos.mpr h) (cast_diff_pos hab)
  have h₄ := mul_pos (sub_pos.mpr h) (cast_diff_pos hbc)
  constructor
  · apply lt_of_mul_lt_mul_right _ (le_of_lt (cast_diff_pos hac))
    nlinarith
  · apply lt_of_mul_lt_mul_right _ (le_of_lt (cast_diff_pos hac))
    nlinarith

def Bends (xs : Finset ℕ) (y : ℕ → ℤ) : Prop :=
  ∀ a b c, a ∈ xs → b ∈ xs → c ∈ xs → a < b → b < c →
    polygonEdgeSlope y a b < polygonEdgeSlope y b c

structure Chain where
  columns : Finset ℕ
  y : ℕ → ℤ
  previous : ℕ
  last : ℕ

structure Chain.Valid (c : Chain) : Prop where
  previous_lt : c.previous < c.last
  previous_mem : c.previous ∈ c.columns
  last_mem : c.last ∈ c.columns
  last_bound : ∀ i ∈ c.columns, i ≤ c.last
  previous_bound : ∀ i ∈ c.columns, i < c.last → i ≤ c.previous
  bends : Bends c.columns c.y
  nonnegative : ∀ i ∈ c.columns, 0 ≤ c.y i
  upper : ∀ i ∈ c.columns, c.y i ≤ c.y c.last

def Chain.seed (i : ℕ) : Chain := ⟨{i,i+1}, fun _ => 0, i,i+1⟩

theorem Chain.valid_seed (i : ℕ) : (Chain.seed i).Valid := by
  refine ⟨Nat.lt_succ_self _, by simp [Chain.seed], by simp [Chain.seed], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [Chain.seed] at hj ⊢
    omega
  · intro j hj hj'
    simp [Chain.seed] at hj hj' ⊢
    omega
  · intro a b c ha hb hc hab hbc
    simp [Chain.seed] at ha hb hc
    omega
  · intros
    rfl
  · intros
    rfl

def Chain.lastSlope (c : Chain) : ℚ := polygonEdgeSlope c.y c.previous c.last

theorem Chain.lastSlope_nonneg {c : Chain} (hc : c.Valid) : 0 ≤ c.lastSlope := by
  have h := hc.upper _ hc.previous_mem
  have hd := (cast_diff_pos hc.previous_lt).le
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) hd

def Chain.rise (c : Chain) (x : ℕ) : ℤ := minRise (x-c.last) c.lastSlope

def Chain.extend (c : Chain) (x : ℕ) : Chain :=
  ⟨insert x c.columns, Function.update c.y x (c.y c.last + c.rise x), c.last, x⟩

theorem Chain.extend_old {c : Chain} (hc : c.Valid) {x i : ℕ}
    (h : c.last < x) (hi : i ∈ c.columns) : (c.extend x).y i = c.y i := by
  have hne : i ≠ x := ne_of_lt ((hc.last_bound i hi).trans_lt h)
  simp [Chain.extend, Function.update_of_ne hne]

theorem Chain.extend_new (c : Chain) (x : ℕ) :
    (c.extend x).y x = c.y c.last + c.rise x := by simp [Chain.extend]

theorem Chain.rise_pos {c : Chain} (hc : c.Valid) (x : ℕ) : 0 < c.rise x := by
  have h : (0 : ℚ) ≤ ((x-c.last : ℕ) : ℚ)*c.lastSlope :=
    mul_nonneg (Nat.cast_nonneg _) (c.lastSlope_nonneg hc)
  have hh := Int.floor_nonneg.mpr h
  unfold Chain.rise minRise
  omega

theorem Chain.lastSlope_extend {c : Chain} (hc : c.Valid) {x : ℕ} (h : c.last < x) :
    (c.extend x).lastSlope = (c.rise x : ℚ) / ((x-c.last : ℕ) : ℚ) := by
  change polygonEdgeSlope (c.extend x).y c.last x = _
  rw [polygonEdgeSlope, c.extend_new, c.extend_old hc h hc.last_mem, Nat.cast_sub h.le]
  push_cast
  ring

theorem Chain.lastSlope_lt {c : Chain} (hc : c.Valid) {x : ℕ} (h : c.last < x) :
    c.lastSlope < (c.extend x).lastSlope := by
  have hd : (0 : ℚ) < ((x-c.last : ℕ) : ℚ) := by
    exact_mod_cast (Nat.sub_pos_of_lt h)
  rw [c.lastSlope_extend hc h, lt_div_iff₀ hd]
  simpa [Chain.rise,minRise,mul_comm] using
    Int.lt_floor_add_one (((x-c.last : ℕ) : ℚ)*c.lastSlope)

theorem Chain.slope_to_last_le {c : Chain} (hc : c.Valid) {i : ℕ}
    (hi : i ∈ c.columns) (hit : i < c.last) : polygonEdgeSlope c.y i c.last ≤ c.lastSlope := by
  have hle := hc.previous_bound i hi hit
  obtain hl|rfl := lt_or_eq_of_le hle
  · exact (slope_between hl hc.previous_lt
      (hc.bends _ _ _ hi hc.previous_mem hc.last_mem hl hc.previous_lt)).2.le
  · exact le_rfl

theorem Chain.valid_extend {c : Chain} (hc : c.Valid) {x : ℕ} (h : c.last < x) :
    (c.extend x).Valid := by
  have hnew := c.extend_new x
  have hgreedy := c.lastSlope_lt hc h
  have hval : ∀ j ∈ c.columns, (c.extend x).y j = c.y j :=
    fun j hj => c.extend_old hc h hj
  refine ⟨h, Finset.mem_insert_of_mem hc.last_mem, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with he|hi
    · exact he.le
    · exact (hc.last_bound i hi).trans h.le
  · intro i hi hib
    change i < x at hib
    change i ≤ c.last
    rcases Finset.mem_insert.mp hi with he|hi
    · omega
    · exact hc.last_bound i hi
  · intro a b d ha hb hd hab hbd
    change a ∈ insert x c.columns at ha
    change b ∈ insert x c.columns at hb
    change d ∈ insert x c.columns at hd
    have hdx : d ≤ x := by
      rcases Finset.mem_insert.mp hd with hdx|hd
      · exact hdx.le
      · exact (hc.last_bound d hd).trans h.le
    have ha' : a ∈ c.columns := (Finset.mem_insert.mp ha).resolve_left (by omega)
    have hb' : b ∈ c.columns := (Finset.mem_insert.mp hb).resolve_left (by omega)
    rcases Finset.mem_insert.mp hd with he|hd'
    · subst d
      obtain hbl|rfl := lt_or_eq_of_le (hc.last_bound b hb')
      · have hh := hc.bends _ _ _ ha' hb' hc.last_mem hab hbl
        have h₀ : polygonEdgeSlope (c.extend x).y b c.last = polygonEdgeSlope c.y b c.last := by
          simp only [polygonEdgeSlope,hval b hb',hval c.last hc.last_mem]
        have h₁ : polygonEdgeSlope (c.extend x).y a b = polygonEdgeSlope c.y a b := by
          simp only [polygonEdgeSlope,hval a ha',hval b hb']
        have hs : polygonEdgeSlope (c.extend x).y b c.last < polygonEdgeSlope (c.extend x).y c.last x := by
          rw [h₀]
          exact (c.slope_to_last_le hc hb' hbl).trans_lt hgreedy
        exact (h₁.symm ▸ h₀.symm ▸ hh).trans (slope_between hbl h hs).1
      · have h₀ : polygonEdgeSlope (c.extend x).y a c.last = polygonEdgeSlope c.y a c.last := by
          simp only [polygonEdgeSlope,hval a ha',hval c.last hc.last_mem]
        rw [h₀]
        exact (c.slope_to_last_le hc ha' hab).trans_lt hgreedy
    · simp only [polygonEdgeSlope,hval a ha',hval b hb',hval d hd']
      exact hc.bends _ _ _ ha' hb' hd' hab hbd
  · intro i hi
    rcases Finset.mem_insert.mp hi with hei|hi
    · subst i
      rw [hnew]
      exact add_nonneg (hc.nonnegative _ hc.last_mem) (c.rise_pos hc x).le
    · rw [hval i hi]
      exact hc.nonnegative i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact le_rfl
    · change (c.extend x).y i ≤ (c.extend x).y x
      rw [hval i hi, hnew]
      have := hc.upper i hi
      have := c.rise_pos hc x
      omega

structure Chain.Seeded (c : Chain) (i : ℕ) : Prop where
  first : i ∈ c.columns
  second : i+1 ∈ c.columns
  lower_bound : ∀ j ∈ c.columns, i ≤ j
  first_zero : c.y i = 0
  second_zero : c.y (i+1) = 0
  positive : ∀ j ∈ c.columns, i+1 < j → 0 < c.y j

theorem Chain.seeded_seed (i : ℕ) : (Chain.seed i).Seeded i := by
  refine ⟨by simp [Chain.seed], by simp [Chain.seed], ?_, rfl, rfl, ?_⟩
  · intro j hj
    simp [Chain.seed] at hj
    omega
  · intro j hj hj'
    simp [Chain.seed] at hj
    omega

theorem Chain.seeded_extend {c : Chain} {i x : ℕ} (h : c.Valid) (hi : c.Seeded i)
    (hx : c.last < x) : (c.extend x).Seeded i := by
  have hb := h.last_bound _ hi.second
  refine ⟨Finset.mem_insert_of_mem hi.first, Finset.mem_insert_of_mem hi.second, ?_,
    (Chain.extend_old h hx hi.first).trans hi.first_zero,
    (Chain.extend_old h hx hi.second).trans hi.second_zero, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with he|hh
    · omega
    · exact hi.lower_bound _ hh
  · intro j hj hj'
    rcases Finset.mem_insert.mp hj with he|hh
    · subst j
      rw [c.extend_new]
      exact add_pos_of_nonneg_of_pos (h.nonnegative _ h.last_mem) (Chain.rise_pos h x)
    · rw [Chain.extend_old h hx hh]
      exact hi.positive _ hh hj'

structure Arm where
  lower : Chain
  upper : Chain
  active : Bool
  column : ℕ

def Arm.chain (a : Arm) (b : Bool) : Chain := if b then a.upper else a.lower

def Arm.seed (i : ℕ) : Arm := ⟨Chain.seed i, Chain.seed (i+2), true, i+3⟩

structure Arm.Valid (a : Arm) : Prop where
  good : ∀ b, (a.chain b).Valid
  activeLast : (a.chain a.active).last = a.column
  idleLast : (a.chain (!a.active)).last < a.column

structure Arm.Cover (a : Arm) (i : ℕ) : Prop where
  lower_seeded : a.lower.Seeded i
  upper_seeded : a.upper.Seeded (i+2)
  disjoint : Disjoint a.lower.columns a.upper.columns
  covers : ∀ x, x ∈ a.lower.columns ∨ x ∈ a.upper.columns ↔ i ≤ x ∧ x ≤ a.column

theorem Arm.valid_seed (i : ℕ) : (Arm.seed i).Valid := by
  refine ⟨fun b => ?_, ?_, ?_⟩
  · cases b <;> simp [Arm.seed, Arm.chain, Chain.valid_seed]
  · rfl
  · change i+1 < i+3
    omega

theorem Arm.cover_seed (i : ℕ) : (Arm.seed i).Cover i := by
  refine ⟨Chain.seeded_seed i, Chain.seeded_seed (i+2), ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hj hj'
    simp [Arm.seed,Chain.seed] at hj hj'
    omega
  · intro j
    simp [Arm.seed,Chain.seed]
    omega

def Arm.target (a : Arm) (keep : Bool) : Bool := if keep then a.active else !a.active

def Arm.advance (a : Arm) (keep : Bool) : Arm :=
  let b := a.target keep
  ⟨if b then a.lower else a.lower.extend (a.column+1),
   if b then a.upper.extend (a.column+1) else a.upper, b, a.column+1⟩

private theorem Arm.last_lt_next {a : Arm} (h : a.Valid) (b : Bool) :
    (a.chain b).last < a.column+1 := by
  have h₀ := h.activeLast
  have h₁ := h.idleLast
  cases ha : a.active <;> cases b <;> simp [ha,Arm.chain] at * <;> omega

theorem Arm.valid_advance {a : Arm} (h : a.Valid) (keep : Bool) : (a.advance keep).Valid := by
  have hl : a.lower.Valid := h.good false
  have hu : a.upper.Valid := h.good true
  have hlb : a.lower.last < a.column+1 := Arm.last_lt_next h false
  have hub : a.upper.last < a.column+1 := Arm.last_lt_next h true
  have hl' := Chain.valid_extend hl hlb
  have hu' := Chain.valid_extend hu hub
  refine ⟨fun b => ?_, ?_, ?_⟩
  · cases ht : a.target keep <;> cases b <;> simp [Arm.advance,Arm.chain,ht,hl,hu,hl',hu']
  · cases ht : a.target keep <;> simp [Arm.advance,Arm.chain,ht,Chain.extend]
  · cases ht : a.target keep
    · simpa [Arm.advance,Arm.chain,ht] using hub
    · simpa [Arm.advance,Arm.chain,ht] using hlb

theorem Arm.cover_advance {a : Arm} {i : ℕ} (h : a.Valid) (hc : a.Cover i) (keep : Bool) :
    (a.advance keep).Cover i := by
  have hlb : a.lower.last < a.column+1 := Arm.last_lt_next h false
  have hub : a.upper.last < a.column+1 := Arm.last_lt_next h true
  have hl' : (a.lower.extend (a.column+1)).Seeded i :=
    Chain.seeded_extend (h.good false) hc.lower_seeded hlb
  have hu' : (a.upper.extend (a.column+1)).Seeded (i+2) :=
    Chain.seeded_extend (h.good true) hc.upper_seeded hub
  have hdn := Finset.disjoint_left.mp hc.disjoint
  have hi : i ≤ a.column := ((hc.covers i).1 (.inl hc.lower_seeded.first)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases ht : a.target keep <;> simp [Arm.advance,ht,hc.lower_seeded,hl']
  · cases ht : a.target keep <;> simp [Arm.advance,ht,hc.upper_seeded,hu']
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    cases ht : a.target keep <;> simp [Arm.advance,ht,Chain.extend] at hx hy
    · rcases hx with hnew|hx
      · have := ((hc.covers x).1 (.inr hy)).2
        omega
      · exact hdn hx hy
    · rcases hy with hnew|hy
      · have := ((hc.covers x).1 (.inl hx)).2
        omega
      · exact hdn hx hy
  · intro x
    have hx := hc.covers x
    by_cases he : x = a.column+1
    · cases ht : a.target keep <;> simp [Arm.advance,ht,Chain.extend,he] <;> omega
    · cases ht : a.target keep <;> simp [Arm.advance,ht,Chain.extend,he,hx] <;> omega

def Arm.frame (a : Arm) : Frame :=
  let u := a.chain a.active
  let v := a.chain (!a.active)
  ⟨u.lastSlope, v.lastSlope, u.y u.last, v.y v.last, a.column-v.last⟩

theorem Arm.frame_seed (i : ℕ) : (Arm.seed i).frame.state = PolygonArm.center := by
  have hd : i+3-(i+1)=2 := by omega
  simp [Arm.seed,Arm.frame,Arm.chain,Chain.lastSlope,Chain.seed,polygonEdgeSlope,Frame.state,frac,
    hd,PolygonArm.center]

theorem Arm.frame_advance {a : Arm} (h : a.Valid) (keep : Bool) :
    (a.advance keep).frame = a.frame.greedy keep := by
  have h₀ := h.activeLast
  have h₁ := h.idleLast
  have hl : a.lower.Valid := h.good false
  have hu : a.upper.Valid := h.good true
  rcases a with ⟨l,u,b,x⟩
  cases b <;> cases keep
  all_goals
    simp only [Arm.chain, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
    have hlx : l.last < x+1 := by omega
    have hux : u.last < x+1 := by omega
    have hld : x+1-l.last = x-l.last+1 := by omega
    have hud : x+1-u.last = x-u.last+1 := by omega
    simp only [Arm.advance, Arm.target, Arm.frame, Arm.chain, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Frame.greedy, Frame.advance, stepSlope, stepWidth,
      Chain.lastSlope_extend hl hlx, Chain.lastSlope_extend hu hux]
    simp only [Chain.rise, Chain.extend, Function.update_self, h₀, Nat.add_sub_cancel_left, hld,hud]

def Arm.run (a : Arm) (moves : List Bool) : Arm :=
  match moves with
  | [] => a
  | b::tail => (a.advance b).run tail

theorem Arm.valid_run {a : Arm} (h : a.Valid) (moves : List Bool) : (a.run moves).Valid := by
  induction moves generalizing a with
  | nil => exact h
  | cons b t ih => exact ih (Arm.valid_advance h b)

theorem Arm.cover_run {a : Arm} {i : ℕ} (h : a.Valid) (hc : a.Cover i) (moves : List Bool) :
    (a.run moves).Cover i := by
  induction moves generalizing a with
  | nil => exact hc
  | cons b t ih => exact ih (Arm.valid_advance h b) (Arm.cover_advance h hc b)

theorem Arm.run_column (a : Arm) (moves : List Bool) :
    (a.run moves).column = a.column + moves.length := by
  induction moves generalizing a with
  | nil => simp [Arm.run]
  | cons b t ih =>
    simp [Arm.run,ih,Arm.advance]
    omega

theorem Arm.run_cost {a : Arm} (h : a.Valid) (moves : List Bool) :
    (a.run moves).frame.finish = PolygonArm.cost a.frame.state moves := by
  induction moves generalizing a with
  | nil => exact (state_finish _).symm
  | cons b t ih =>
    change ((a.advance b).run t).frame.finish =
      PolygonArm.cost (PolygonArm.advance a.frame.state b) t
    rw [ih (Arm.valid_advance h b), Arm.frame_advance h b, state_greedy]

structure ClosedRight (i W : ℕ) (H : ℤ) where
  lower : Chain
  upper : Chain
  lower_valid : lower.Valid
  upper_valid : upper.Valid
  lower_seed : lower.Seeded i
  upper_seed : upper.Seeded (i+2)
  lower_last : lower.last = W
  upper_last : upper.last = W
  covers : ∀ j, j ∈ lower.columns ∨ j ∈ upper.columns ↔ i ≤ j ∧ j ≤ W
  only_shared : ∀ j, j ∈ lower.columns → j ∈ upper.columns → j = W
  height : lower.y W + upper.y W = H

theorem Arm.close_sum {a : Arm} (h : a.Valid) :
    (a.lower.extend (a.column+1)).y (a.column+1) +
      (a.upper.extend (a.column+1)).y (a.column+1) = a.frame.finish := by
  have h₀ := h.activeLast
  have h₁ := h.idleLast
  rw [a.lower.extend_new, a.upper.extend_new]
  cases ha : a.active
  · simp only [ha,Arm.chain,Bool.not_false,Bool.false_eq_true,↓reduceIte] at h₀ h₁
    have hd : a.column+1-a.upper.last = a.column-a.upper.last+1 := by omega
    simp only [Arm.frame,ha,Arm.chain,Bool.not_false,Bool.false_eq_true,↓reduceIte,Frame.finish,
      Chain.rise, h₀, Nat.add_sub_cancel_left, hd]
    ring
  · simp only [ha,Arm.chain,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h₀ h₁
    have hd : a.column+1-a.lower.last = a.column-a.lower.last+1 := by omega
    simp only [Arm.frame,ha,Arm.chain,Bool.not_true,Bool.false_eq_true,↓reduceIte,Frame.finish,
      Chain.rise, h₀, Nat.add_sub_cancel_left, hd]
    ring

def Arm.close {a : Arm} {i : ℕ} (h : a.Valid) (hc : a.Cover i) :
    ClosedRight i (a.column+1) a.frame.finish := by
  have hlb : a.lower.last < a.column+1 := Arm.last_lt_next h false
  have hub : a.upper.last < a.column+1 := Arm.last_lt_next h true
  have hi : i ≤ a.column := ((hc.covers i).1 (.inl hc.lower_seeded.first)).2
  refine ⟨a.lower.extend (a.column+1), a.upper.extend (a.column+1),
    Chain.valid_extend (h.good false) hlb, Chain.valid_extend (h.good true) hub,
    Chain.seeded_extend (h.good false) hc.lower_seeded hlb,
    Chain.seeded_extend (h.good true) hc.upper_seeded hub,rfl,rfl,?_,?_,Arm.close_sum h⟩
  · intro j
    have hh := hc.covers j
    by_cases he : j = a.column+1
    · simp [Chain.extend,he]
      omega
    · simp [Chain.extend,he,hh]
      omega
  · intro j hL hU
    simp only [Chain.extend,Finset.mem_insert] at hL hU
    rcases hL with he|hL
    · exact he
    rcases hU with he|hU
    · exact he
    exact False.elim ((Finset.disjoint_left.mp hc.disjoint) hL hU)

def closedOfWord (i : ℕ) (moves : List Bool) :
    ClosedRight i (i+4+moves.length) (PolygonArm.cost PolygonArm.center moves) := by
  let a := (Arm.seed i).run moves
  have h : a.Valid := Arm.valid_run (Arm.valid_seed _) moves
  have hc : a.Cover i := Arm.cover_run (Arm.valid_seed _) (Arm.cover_seed _) moves
  have hw : a.column+1 = i+4+moves.length := by
    change ((Arm.seed i).run moves).column+1 = _
    rw [(Arm.seed i).run_column]
    simp only [Arm.seed]
    omega
  have hH : a.frame.finish = PolygonArm.cost PolygonArm.center moves := by
    rw [Arm.run_cost (Arm.valid_seed i), Arm.frame_seed]
  exact hw ▸ hH ▸ Arm.close h hc

end PolygonArmConstruct
end

-- PolygonArmUpper
section

namespace PolygonArmConstruct

open PolygonArmGeometry

private theorem slope_reflect (f : ℕ → ℤ) {W a b : ℕ} (hab : a < b) (hb : b ≤ W) :
    polygonEdgeSlope (fun i => f (W-i)) a b = -polygonEdgeSlope f (W-b) (W-a) :=
  PolygonChainColumns.slope_reverse _ (hab.le.trans hb) hb

private theorem slope_congr {f g : ℕ → ℤ} {a b : ℕ} (ha : f a = g a) (hb : f b = g b) :
    polygonEdgeSlope f a b = polygonEdgeSlope g a b := by simp only [polygonEdgeSlope,ha,hb]

private theorem join_bends {P : ℕ → Prop} {f : ℕ → ℤ} {u : ℕ}
    (hLeft : ∀ a b c, P a → P b → P c → a < b → b < c → c ≤ u →
      polygonEdgeSlope f a b < polygonEdgeSlope f b c)
    (hRight : ∀ a b c, P a → P b → P c → u ≤ a → a < b → b < c →
      polygonEdgeSlope f a b < polygonEdgeSlope f b c)
    (hCross : ∀ a b, P a → P b → a < u → u < b → polygonEdgeSlope f a u < polygonEdgeSlope f u b)
    (hu : P u) :
    ∀ a b c, P a → P b → P c → a < b → b < c → polygonEdgeSlope f a b < polygonEdgeSlope f b c := by
  intro a b c ha hb hc hab hbc
  by_cases h₁ : c ≤ u
  · exact hLeft a b c ha hb hc hab hbc h₁
  by_cases h₂ : u ≤ a
  · exact hRight a b c ha hb hc h₂ hab hbc
  obtain hlt|he|hgt := lt_trichotomy b u
  · have h₃ := hLeft a b u ha hb hu hab hlt le_rfl
    have h₄ := hCross b c hb hc hlt (by omega)
    exact h₃.trans (slope_between hlt (by omega) h₄).1
  · subst b
    exact hCross a c ha hc hab hbc
  · have h₃ := hRight u b c hu hb hc le_rfl hgt hbc
    have h₄ := hCross a b ha hb (by omega) hgt
    exact (slope_between (by omega) hgt h₄).2.trans h₃

namespace ClosedRight

variable {i W : ℕ} {H : ℤ} (r : PolygonArmConstruct.ClosedRight i W H)

def Lower (x : ℕ) : Prop := if x ≤ i then W-x ∈ r.upper.columns else x ∈ r.lower.columns

instance (x : ℕ) : Decidable (r.Lower x) := by
  by_cases h : x ≤ i
  · rw [Lower,if_pos h]
    infer_instance
  · rw [Lower,if_neg h]
    infer_instance

def lowerOrd (x : ℕ) : ℤ := if x ≤ i then r.upper.y (W-x) else r.lower.y x

def label (x : ℕ) : Bool := decide (r.Lower x)

def ordinate (x : ℕ) : ℤ := if r.Lower x then r.lowerOrd x else H-r.lowerOrd (W-x)

private theorem endpoints_lower (hw : W=2*i+3) : r.Lower 0 ∧ r.Lower W := by
  have hW : ¬ W ≤ i := by omega
  have hU := r.upper_valid.last_mem
  have hL := r.lower_valid.last_mem
  rw [r.upper_last] at hU
  rw [r.lower_last] at hL
  simpa [Lower,hW] using And.intro hU hL

private theorem lower_reflection (hw : W=2*i+3) {x : ℕ} (hx : 0 < x) (hW : x < W) :
    r.Lower (W-x) ↔ ¬ r.Lower x := by
  have hrev : W-(W-x)=x := by omega
  by_cases hxi : x ≤ i
  · have hri : ¬ W-x ≤ i := by omega
    rcases (r.covers (W-x)).2 ⟨by omega,by omega⟩ with hL|hU
    · have hnU : W-x ∉ r.upper.columns := fun h => by
        have := r.only_shared _ hL h
        omega
      simp [Lower,hxi,hri,hL,hnU]
    · have hnL : W-x ∉ r.lower.columns := fun h => by
        have := r.only_shared _ h hU
        omega
      simp [Lower,hxi,hri,hnL,hU]
  by_cases hxl : x = i+1
  · have hri : W-x = i+2 := by omega
    have hrni : ¬ W-x ≤ i := by omega
    have hnL : i+2 ∉ r.lower.columns := fun h => by
      have := r.only_shared _ h r.upper_seed.first
      omega
    simp only [Lower,if_neg hxi,if_neg hrni]
    rw [hri,hxl]
    simp [r.lower_seed.second,hnL]
  by_cases hxu : x = i+2
  · have hri : W-x = i+1 := by omega
    have hrni : ¬ W-x ≤ i := by omega
    have hnL : i+2 ∉ r.lower.columns := fun h => by
      have := r.only_shared _ h r.upper_seed.first
      omega
    simp only [Lower,if_neg hxi,if_neg hrni]
    rw [hri,hxu]
    simp [r.lower_seed.second,hnL]
  · have hri : W-x ≤ i := by omega
    rcases (r.covers x).2 ⟨by omega,hW.le⟩ with hL|hU
    · have hnU : x ∉ r.upper.columns := fun h => by
        have := r.only_shared _ hL h
        omega
      simp [Lower,hxi,hri,hrev,hL,hnU]
    · have hnL : x ∉ r.lower.columns := fun h => by
        have := r.only_shared _ h hU
        omega
      simp [Lower,hxi,hri,hrev,hnL,hU]

private theorem lower_ord_endpoints (hw : W=2*i+3) :
    r.lowerOrd 0 + r.lowerOrd W = H := by
  have hW : ¬ W ≤ i := by omega
  simpa [lowerOrd,hW,add_comm] using r.height

theorem ordinate_rotate (hw : W=2*i+3) {x : ℕ} (hx : x ≤ W) :
    r.ordinate x + r.ordinate (W-x) = H := by
  by_cases h0 : x=0
  · subst x
    simpa [ordinate,(r.endpoints_lower hw).1,(r.endpoints_lower hw).2] using r.lower_ord_endpoints hw
  by_cases hW : x=W
  · subst x
    simpa [ordinate,(r.endpoints_lower hw).1,(r.endpoints_lower hw).2,add_comm] using
      r.lower_ord_endpoints hw
  have hr := r.lower_reflection hw (by omega : 0 < x) (by omega : x < W)
  have hrev : W-(W-x)=x := by omega
  by_cases h : r.Lower x
  · simp [ordinate,h,hr,hrev]
  · simp [ordinate,h,hr]

private theorem lower_ord_at_join (hw : W=2*i+3) : r.lowerOrd i = 0 := by
  have hv : W-i=i+2+1 := by omega
  simpa [lowerOrd,hv] using r.upper_seed.second_zero

private theorem lower_right_value (hw : W=2*i+3) {x : ℕ} (hx : i ≤ x) :
    r.lowerOrd x = r.lower.y x := by
  obtain h|rfl := lt_or_eq_of_le hx
  · simp [lowerOrd,not_le_of_gt h]
  · rw [r.lower_ord_at_join hw,r.lower_seed.first_zero]

private theorem lower_right_mem {x : ℕ} (hx : i ≤ x) (h : r.Lower x) :
    x ∈ r.lower.columns := by
  obtain hlt|rfl := lt_or_eq_of_le hx
  · simpa [Lower,not_le_of_gt hlt] using h
  · exact r.lower_seed.first

theorem lower_bends (hw : W=2*i+3) :
    ∀ a b c, r.Lower a → r.Lower b → r.Lower c → a < b → b < c →
      polygonEdgeSlope r.lowerOrd a b < polygonEdgeSlope r.lowerOrd b c := by
  have hJoin : r.Lower i := by
    have hv : W-i = i+2+1 := by omega
    simpa [Lower,hv] using r.upper_seed.second
  apply join_bends (u := i) _ _ _ hJoin
  · intro a b c ha hb hc hab hbc hci
    have hai : a ≤ i := by omega
    have hbi : b ≤ i := by omega
    have hcW : c ≤ W := by omega
    have hl : W-c < W-b := by omega
    have hr : W-b < W-a := by omega
    have ha' : W-a ∈ r.upper.columns := by simpa [Lower,hai] using ha
    have hb' : W-b ∈ r.upper.columns := by simpa [Lower,hbi] using hb
    have hc' : W-c ∈ r.upper.columns := by simpa [Lower,hci] using hc
    have hL := slope_congr (f := r.lowerOrd) (g := fun z => r.upper.y (W-z))
      (a := a) (b := b) (by simp [lowerOrd,hai]) (by simp [lowerOrd,hbi])
    have hR := slope_congr (f := r.lowerOrd) (g := fun z => r.upper.y (W-z))
      (a := b) (b := c) (by simp [lowerOrd,hbi]) (by simp [lowerOrd,hci])
    rw [hL,hR,slope_reflect _ hab (hbc.le.trans hcW),slope_reflect _ hbc hcW]
    exact neg_lt_neg (r.upper_valid.bends _ _ _ hc' hb' ha' hl hr)
  · intro a b c ha hb hc hai hab hbc
    have hbi : i ≤ b := by omega
    have hci : i ≤ c := by omega
    rw [slope_congr (r.lower_right_value hw hai) (r.lower_right_value hw hbi),
        slope_congr (r.lower_right_value hw hbi) (r.lower_right_value hw hci)]
    exact r.lower_valid.bends _ _ _ (r.lower_right_mem hai ha)
      (r.lower_right_mem hbi hb) (r.lower_right_mem hci hc) hab hbc
  · intro a b ha hb hai hbi
    have hamem : W-a ∈ r.upper.columns := by simpa [Lower,hai.le] using ha
    have had : i+2+1 < W-a := by omega
    have haP : (0 : ℚ) < r.upper.y (W-a) := by
      exact_mod_cast r.upper_seed.positive _ hamem had
    have hbP : (0 : ℚ) ≤ r.lower.y b := by
      exact_mod_cast r.lower_valid.nonnegative _ (r.lower_right_mem hbi.le hb)
    unfold polygonEdgeSlope
    rw [r.lower_right_value hw hbi.le, r.lower_ord_at_join hw]
    simp only [lowerOrd,if_pos hai.le,Int.cast_zero,zero_sub,sub_zero]
    exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr haP)
      (sub_pos.mpr (by exact_mod_cast hai))).trans_le
      (div_nonneg hbP (sub_nonneg.mpr (by exact_mod_cast hbi.le)))

private theorem Lower_of_on {x : ℕ} (hw : W=2*i+3) (h : On W r.label true x) :
    r.Lower x := by
  rcases h.2 with e|e|e
  · exact e.symm ▸ (r.endpoints_lower hw).1
  · exact e.symm ▸ (r.endpoints_lower hw).2
  · exact of_decide_eq_true e

private theorem Lower_reverse_of_on {x : ℕ} (hw : W=2*i+3) (h : On W r.label false x) :
    r.Lower (W-x) := by
  rcases h.2 with e|e|e
  · simpa [e] using (r.endpoints_lower hw).2
  · simpa [e] using (r.endpoints_lower hw).1
  · by_cases h0 : x=0
    · simpa [h0] using (r.endpoints_lower hw).2
    by_cases hW : x=W
    · simpa [hW] using (r.endpoints_lower hw).1
    have hn : ¬r.Lower x := of_decide_eq_false e
    exact (r.lower_reflection hw (by omega) (by have := h.1; omega)).2 hn

private theorem values_upper {x : ℕ} (hw : W=2*i+3) (h : On W r.label false x) :
    PolygonChainColumns.values H r.ordinate false x = r.lowerOrd (W-x) := by
  have hv (hn : ¬r.Lower x) :
      PolygonChainColumns.values H r.ordinate false x = r.lowerOrd (W-x) := by
    simp [PolygonChainColumns.values,ordinate,hn]
  rcases h.2 with he|he|he
  · subst x
    have hr := r.lower_ord_endpoints hw
    simp [PolygonChainColumns.values,ordinate,(r.endpoints_lower hw).1]
    omega
  · subst x
    have hr := r.lower_ord_endpoints hw
    simp [PolygonChainColumns.values,ordinate,(r.endpoints_lower hw).2]
    omega
  · exact hv (of_decide_eq_false he)

theorem convex_columns (hw : W=2*i+3) :
    ConvexColumns (PolygonChainColumns.values H r.ordinate) r.label W := by
  intro color a b c hab hbc ha hb hc
  cases color
  · have va := r.values_upper hw ha
    have vb := r.values_upper hw hb
    have vc := r.values_upper hw hc
    rw [slope_congr (g := fun j => r.lowerOrd (W-j)) va vb,
      slope_congr (g := fun j => r.lowerOrd (W-j)) vb vc,
      slope_reflect _ hab hb.1,slope_reflect _ hbc hc.1]
    exact neg_lt_neg (r.lower_bends hw _ _ _ (r.Lower_reverse_of_on hw hc)
      (r.Lower_reverse_of_on hw hb) (r.Lower_reverse_of_on hw ha)
      (by have := hc.1; omega) (by have := hb.1; omega))
  · have hL j (hl : On W r.label true j) :
        PolygonChainColumns.values H r.ordinate true j = r.lowerOrd j := by
      simp [PolygonChainColumns.values,ordinate,r.Lower_of_on hw hl]
    rw [slope_congr (hL _ ha) (hL _ hb),slope_congr (hL _ hb) (hL _ hc)]
    exact r.lower_bends hw _ _ _ (r.Lower_of_on hw ha) (r.Lower_of_on hw hb)
      (r.Lower_of_on hw hc) hab hbc

theorem strict_vertices (hw : W=2*i+3) : PolygonChains.StrictVertices W r.ordinate :=
  PolygonChainColumns.construct_of_columns (r.convex_columns hw)

theorem ordinate_bounds (hw : W=2*i+3) {x : ℕ} (hx : x ≤ W) :
    0 ≤ r.ordinate x ∧ r.ordinate x ≤ H := by
  have hL := r.lower_valid.nonnegative _ r.lower_valid.last_mem
  have hU := r.upper_valid.nonnegative _ r.upper_valid.last_mem
  rw [r.lower_last] at hL
  rw [r.upper_last] at hU
  have hbound (j : ℕ) (hj : r.Lower j) : 0 ≤ r.lowerOrd j ∧ r.lowerOrd j ≤ H := by
    by_cases hji : j ≤ i
    · have hm : W-j ∈ r.upper.columns := by simpa [Lower,hji] using hj
      have hn := r.upper_valid.nonnegative _ hm
      have ht := r.upper_valid.upper _ hm
      rw [r.upper_last] at ht
      rw [lowerOrd,if_pos hji]
      have := r.height
      omega
    · have hm : j ∈ r.lower.columns := by simpa [Lower,hji] using hj
      have hn := r.lower_valid.nonnegative _ hm
      have ht := r.lower_valid.upper _ hm
      rw [r.lower_last] at ht
      rw [lowerOrd,if_neg hji]
      have := r.height
      omega
  by_cases h : r.Lower x
  · simpa [ordinate,h] using hbound x h
  · have hp : 0 < x := by
      by_contra! h0
      have he : x=0 := by omega
      exact h (he.symm ▸ (r.endpoints_lower hw).1)
    have hW : x < W := hx.lt_of_ne (fun he => h (he.symm ▸ (r.endpoints_lower hw).2))
    have hr := hbound (W-x) ((r.lower_reflection hw hp hW).2 h)
    simp [ordinate,h]
    omega

end ClosedRight

end PolygonArmConstruct

namespace PolygonArmUpper

open PolygonArmGeometry PolygonArmConstruct

theorem word_vertices (moves : List Bool) :
    ∃ y : ℕ → ℤ,
      PolygonChains.StrictVertices (2*moves.length+5) y ∧
      (∀ x ≤ 2*moves.length+5, 0 ≤ y x ∧ y x ≤ PolygonArm.cost PolygonArm.center moves) ∧
      (∀ x ≤ 2*moves.length+5,
        y x + y (2*moves.length+5-x) = PolygonArm.cost PolygonArm.center moves) := by
  let i := moves.length+1
  let r := closedOfWord i moves
  have hW : i+4+moves.length = 2*moves.length+5 := by dsimp [i]; omega
  have hr : i+4+moves.length = 2*i+3 := by dsimp [i]; omega
  refine ⟨r.ordinate, ?_, ?_, ?_⟩
  · simpa only [hW] using r.strict_vertices hr
  · intro x hx
    exact r.ordinate_bounds hr (by omega)
  · intro x hx
    simpa only [hW] using r.ordinate_rotate hr (show x ≤ i+4+moves.length by omega)

end PolygonArmUpper
end

-- PolygonArmSource
section

namespace PolygonArmSource

open PolygonArmGeometry
open OMA.S_oeis_a285521

theorem strict_congr {W : ℕ} {y z : ℕ → ℤ}
    (h : PolygonChains.StrictVertices W y) (he : ∀ i ≤ W, y i = z i) :
    PolygonChains.StrictVertices W z := by
  intro i hi hp
  apply h i hi
  have hpt : PolygonChains.point y i = PolygonChains.point z i := by
    simp only [PolygonChains.point,he i hi]
  have hs : PolygonChains.other W y i = PolygonChains.other W z i := by
    unfold PolygonChains.other
    apply Set.Subset.antisymm
    · rintro _ ⟨j,hj,rfl⟩
      exact ⟨j,hj,by simp only [PolygonChains.point,he j hj.1]⟩
    · rintro _ ⟨j,hj,rfl⟩
      exact ⟨j,hj,by simp only [PolygonChains.point,he j hj.1]⟩
  simpa only [hpt,hs] using hp

theorem source_of_bounds {W : ℕ} {y : ℕ → ℤ} {H : ℤ}
    (h : PolygonChains.StrictVertices W y)
    (hbox : ∀ i ≤ W, 0 ≤ y i ∧ y i ≤ H) :
    ∃ f : ℕ → ℕ, Valid (W+1) f ∧ height (W+1) f ≤ H.toNat := by
  let f : ℕ → ℕ := fun i => (y (i-1)).toNat + 1
  have he (i : ℕ) (hi : i ≤ W) : y i = (f (i+1) : ℤ)-1 := by
    change y i = ((y i).toNat : ℤ)+1-1
    rw [Int.toNat_of_nonneg (hbox i hi).1]
    omega
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i hi
    simp [f]
  · exact (PolygonChains.source_iff f 1).1 (strict_congr h he)
  · unfold height
    apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have ha' := Finset.mem_Icc.mp ha
    have hupper := Int.toNat_le_toNat (hbox (a-1) (by omega)).2
    change ((y (a-1)).toNat+1) - ((y (b-1)).toNat+1) ≤ H.toNat
    omega

theorem height_truncate {f : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    height m f ≤ height n f := by
  unfold height
  apply Finset.sup_le
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  have han : a ∈ Finset.Icc 1 n := by
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,(Finset.mem_Icc.mp ha).2.trans hmn⟩
  have hbn : b ∈ Finset.Icc 1 n := by
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1,(Finset.mem_Icc.mp hb).2.trans hmn⟩
  exact PolygonRows.diff_le_height han hbn

private theorem four_vertices :
    ∃ y : ℕ → ℤ, PolygonChains.StrictVertices 3 y ∧ ∀ i ≤ 3, 0 ≤ y i ∧ y i ≤ 1 := by
  let y : ℕ → ℤ := fun i => if i < 2 then 0 else 1
  let label : ℕ → Bool := fun i => decide (i < 2)
  have h : ConvexColumns (PolygonChainColumns.values 1 y) label 3 := by
    intro b i j k hij hjk hi hj hk
    cases b
    · have hijk : i=0 ∧ j=2 ∧ k=3 := by
        simp [On,label] at hi hj hk
        omega
      rcases hijk with ⟨rfl,rfl,rfl⟩
      norm_num [y,PolygonChainColumns.values,PolygonArmGeometry.polygonEdgeSlope]
    · have hijk : i=0 ∧ j=1 ∧ k=3 := by
        simp [On,label] at hi hj hk
        omega
      rcases hijk with ⟨rfl,rfl,rfl⟩
      norm_num [y,PolygonChainColumns.values,PolygonArmGeometry.polygonEdgeSlope]
  exact ⟨y,PolygonChainColumns.construct_of_columns h,fun i hi => by
    unfold y
    split_ifs <;> norm_num⟩

theorem even_upper (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : ℕ → ℕ, Valid (2*m) f ∧ height (2*m) f ≤ (PolygonArm.F (m-2)).toNat := by
  by_cases he : m=2
  · subst m
    obtain ⟨y,hy,hbox⟩ := four_vertices
    simpa [PolygonArm.F] using source_of_bounds hy hbox
  · let moves := (PolygonArmLanguage.cycleWord 0 (m-3)).map Bool.not
    have hlen : moves.length = m-3 := by simp [moves]
    have hcost : PolygonArm.cost PolygonArm.center moves = PolygonArm.F (m-2) := by
      simpa only [moves, show m-3+1 = m-2 by omega] using PolygonArmLanguage.cycle_cost (m-3)
    have hw : 2*moves.length+5+1 = 2*m := by omega
    obtain ⟨y,hy,hbox,_⟩ := PolygonArmUpper.word_vertices moves
    simpa only [hw,hcost] using source_of_bounds hy hbox

theorem odd_upper (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : ℕ → ℕ, Valid (2*m-1) f ∧ height (2*m-1) f ≤ (PolygonArm.F (m-2)).toNat := by
  obtain ⟨f,hv,hh⟩ := even_upper m hm
  have hle : 2*m-1 ≤ 2*m := by omega
  exact ⟨f,PolygonRows.valid_truncate hv hle,(height_truncate hle).trans hh⟩

end PolygonArmSource
end

-- PolygonRowHeight
section
namespace PolygonRowHeight
open OMA.S_oeis_a285521 PolygonSiteGeometry PolygonChainColumns PolygonArm PolygonArmGeometry

def LowerAt (k : ℕ) : Prop := ∀ (f : Bool → ℕ → ℤ) (word : ℕ → Bool) (H : ℤ),
  ConvexColumns f word (2*k) → (∀ b i, i ≤ 2*k → 0 ≤ f b i) →
  f true 0+f false 0=H → f true (2*k)+f false (2*k)=H → F (k-1) ≤ H

private theorem F_pos (n : ℕ) : 0 ≤ F n := by
  induction n with
  | zero => decide
  | succ n ih => rw [F]; omega

theorem lower_of_prefix {k W : ℕ} {f : ℕ → ℕ} (hw : 2*k ≤ W) (hf : IsRow (W+1) f)
    (low : LowerAt k) : F (k-1) ≤ height (W+1) f := by
  let y := fun i => (rowY f i : ℤ)
  let H : ℤ := height (W+1) f
  have small := PolygonChains.strict_shrink hw (valid_strict hf.1)
  exact low (values H y) (label (2*k) y) H (of_chains (PolygonChains.extract small) H)
    (fun b i hi => normalized_nonneg hf b i (hi.trans hw)) (endpoint_sum ..) (endpoint_sum ..)

theorem even_height {k : ℕ} {f : ℕ → ℕ} (hk : 4 ≤ k) (hf : IsRow (2*(k+1)) f)
    (low : LowerAt k) : (height (2*(k+1)) f : ℤ)=F (k-1) := by
  let W := 2*k+1
  have eq : W+1=2*(k+1) := by dsimp [W]; omega
  have lo := lower_of_prefix (show 2*k ≤ W by dsimp [W]; omega) (eq.symm ▸ hf) low
  rw [eq] at lo
  obtain ⟨g,hg,hi⟩ := PolygonArmSource.even_upper (k+1) (by omega)
  have upper := (hf.2.1 g hg).trans hi
  rw [show k+1-2=k-1 by omega] at upper
  have z : (((F (k-1)).toNat : ℕ):ℤ)=F (k-1) := Int.toNat_of_nonneg (F_pos _)
  omega

theorem odd_height {k : ℕ} {f : ℕ → ℕ} (hk : 4 ≤ k) (hf : IsRow (2*k+1) f)
    (low : LowerAt k) : (height (2*k+1) f : ℤ)=F (k-1) := by
  have lo := lower_of_prefix (show 2*k ≤ 2*k by omega) hf low
  obtain ⟨g,hg,hi⟩ := PolygonArmSource.odd_upper (k+1) (by omega)
  rw [show 2*(k+1)-1=2*k+1 by omega] at hg hi
  have upper := (hf.2.1 g hg).trans hi
  rw [show k+1-2=k-1 by omega] at upper
  have z : (((F (k-1)).toNat : ℕ):ℤ)=F (k-1) := Int.toNat_of_nonneg (F_pos _)
  omega

theorem adjacent_sup {k : ℕ} {f g : ℕ → ℕ} (hk : 4 ≤ k) (hf : IsRow (2*(k+1)) f)
    (hg : IsRow (2*(k+1)-1) g) (low : LowerAt k) :
    (Finset.Icc 1 (2*(k+1))).sup f=(Finset.Icc 1 (2*(k+1)-1)).sup g := by
  have eq : 2*(k+1)-1=2*k+1 := by omega
  rw [eq] at hg ⊢
  apply PolygonRows.row_sup_eq_of_height_eq (by omega) (by omega) hf hg
  exact_mod_cast (even_height hk hf low).trans (odd_height hk hg low).symm

end PolygonRowHeight
end

-- PolygonSmall
section
namespace PolygonSmall

def det (row : List Nat) (j i k : Nat) : Int :=
  ((row[k]?.getD 0 : Int) - (row[i]?.getD 0 : Int))*(i-j : Nat) -
    ((row[i]?.getD 0 : Int) - (row[j]?.getD 0 : Int))*(k-i : Nat)

def side (row : List Nat) (i : Nat) (positive : Bool) : Bool :=
  (List.range i).all fun j => (List.range row.length).all fun k =>
    decide (k ≤ i) || (if positive then decide (0 < det row j i k)
                                      else decide (det row j i k < 0))

def convexTest (r : List Nat) : Bool :=
  (List.range r.length).all fun i => side r i true || side r i false

/-- Search valid prefixes. Every subset of the vertices of a convex
polygon is in convex position, so a rejected rowPrefix can be discarded. -/
def candidates (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (candidates b n).flatMap fun r =>
    ((List.range b).map (fun y => r ++ [y])).filter convexTest

def rowPrefix (f : Nat → Nat) (n : Nat) : List Nat := (List.range n).map f

theorem in_candidates (f : Nat → Nat) (b n : Nat) (hb : ∀ i < n, f i < b)
    (hc : ∀ k ≤ n, convexTest (rowPrefix f k) = true) :
    rowPrefix f n ∈ candidates b n := by
  induction n with
  | zero => simp [rowPrefix,candidates]
  | succ n ih =>
    have left := ih (fun i hi => hb i (by omega)) (fun k hk => hc k (by omega))
    have step : rowPrefix f (n+1) = rowPrefix f n ++ [f n] := by
      simp [rowPrefix,List.range_succ]
    apply List.mem_flatMap.mpr
    refine ⟨rowPrefix f n,left,?_⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨f n,List.mem_range.mpr (hb n (by omega)),step.symm⟩
    · exact hc _ (by omega)

/-- Each survivor attains the claimed upper level, and any other survivor
comes after the displayed row at an explicitly checkable first difference. -/
def cert (n b : Nat) (ref : List Nat) : Bool :=
  (candidates b n).all fun r => decide (
    (∃ i : Fin n, b ≤ r.getD i 0 + 1) ∧
    (r = ref ∨ ∃ k : Fin n, ref.getD k 0 < r.getD k 0 ∧
      ∀ j : Fin n, j < k → ref.getD j 0 = r.getD j 0))

theorem cert4 : cert 4 2 [0,0,1,1] = true := by decide +kernel
theorem cert6 : cert 6 3 [0,1,0,2,1,2] = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem cert8 : cert 8 4 [1,2,0,0,3,3,1,2] = true := by decide +kernel

end PolygonSmall
end

-- PolygonCorners
section
namespace PolygonCorners

open OMA.S_oeis_a285521

-- A point lies below every spanning chord or above every spanning chord.
-- Strict inequalities exclude collinear interior points.
def tests (n : ℕ) (f : ℕ → ℕ) (i : ℕ) (s : ℤ) : Prop :=
  ∀ j ∈ Finset.Icc 1 n, j < i → ∀ k ∈ Finset.Icc 1 n, i < k →
    s * ((f i : ℤ) - f j) * ((k : ℤ) - i) <
    s * ((f k : ℤ) - f i) * ((i : ℤ) - j)

def corners (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, 1 ≤ f i) ∧
  ∀ i ∈ Finset.Icc 1 n, tests n f i 1 ∨ tests n f i (-1)

private def form (a b : ℝ) (p : ℝ × ℝ) := a * p.1 + b * p.2

private theorem separating {n i : ℕ} {f : ℕ → ℕ} :
    pt f i ∉ convexHull ℝ (pt f '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}) ↔
      ∃ a b : ℝ, ∀ j ∈ Finset.Icc 1 n, j ≠ i →
        form a b (pt f i) < form a b (pt f j) := by
  let E := pt f '' {j | j ∈ Finset.Icc 1 n ∧ j ≠ i}
  constructor
  · intro h
    have hf : E.Finite := ((Finset.Icc 1 n).finite_toSet.subset (fun j hj => hj.1)).image _
    obtain ⟨L, u, hi, hall⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ E) (hf.isClosed_convexHull ℝ) h
    have val (p : ℝ × ℝ) : L p = form (L (1,0)) (L (0,1)) p := by
      have he : p = p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) := by
        ext <;> simp
      calc
        L p = L (p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ)) := congrArg L he
        _ = _ := by rw [map_add, map_smul, map_smul]; simp [form, mul_comm]
    refine ⟨L (1,0), L (0,1), fun j hj hji => ?_⟩
    have := hi.trans (hall _ (subset_convexHull ℝ E ⟨j, ⟨hj,hji⟩,rfl⟩))
    exact (val _).symm.trans_lt (this.trans_eq (val _))
  · rintro ⟨a,b,h⟩ hi
    let H := {p : ℝ × ℝ | form a b (pt f i) < form a b p}
    have hH : Convex ℝ H := by
      intro x hx y hy r t hr ht hrt
      change form a b (pt f i) < form a b x at hx
      change form a b (pt f i) < form a b y at hy
      change form a b (pt f i) < form a b (r • x + t • y)
      have e : form a b (r • x + t • y) = r * form a b x + t * form a b y := by
        simp [form]; ring
      rw [e]
      have v : 0 < r ∨ 0 < t := by grind
      rcases v with hr' | ht'
      · nlinarith only [mul_lt_mul_of_pos_left hx hr', mul_le_mul_of_nonneg_left hy.le ht,
          congrArg (fun z => z * form a b (pt f i)) hrt]
      · nlinarith only [mul_le_mul_of_nonneg_left hx.le hr, mul_lt_mul_of_pos_left hy ht',
          congrArg (fun z => z * form a b (pt f i)) hrt]
    exact (lt_irrefl (form a b (pt f i))) ((convexHull_min (by rintro _ ⟨j,⟨hj,hn⟩,rfl⟩; exact h j hj hn) hH) hi)

private theorem from_form {n i : ℕ} {f : ℕ → ℕ} {a b : ℝ}
    (h : ∀ j ∈ Finset.Icc 1 n, j ≠ i → form a b (pt f i) < form a b (pt f j)) :
    tests n f i 1 ∨ tests n f i (-1) := by
  have cmp (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (hji : j < i)
      (k : ℕ) (hk : k ∈ Finset.Icc 1 n) (hik : i < k) :
      b * (((f i : ℝ) - f j) * ((k : ℝ) - i) - ((f k : ℝ) - f i) * ((i : ℝ) - j)) < 0 := by
    have hl := h j hj hji.ne
    have hr := h k hk hik.ne'
    simp only [form, pt] at hl hr
    have pl : (0 : ℝ) < (i : ℝ) - j := sub_pos.mpr (by exact_mod_cast hji)
    have pr : (0 : ℝ) < (k : ℝ) - i := sub_pos.mpr (by exact_mod_cast hik)
    nlinarith only [mul_lt_mul_of_pos_right hl pr, mul_lt_mul_of_pos_right hr pl]
  by_cases hb : 0 < b
  · left
    intro j hj hji k hk hik
    have hc := (mul_neg_iff.mp (cmp j hj hji k hk hik)).resolve_right (by grind)
    have hh := sub_neg.mp hc.2
    simpa using (show ((f i : ℤ) - f j) * ((k : ℤ) - i) <
        ((f k : ℤ) - f i) * ((i : ℤ) - j) by exact_mod_cast hh)
  · right
    intro j hj hji k hk hik
    have hc := (mul_neg_iff.mp (cmp j hj hji k hk hik)).resolve_left (by grind)
    have hh := sub_pos.mp hc.2
    have hz : ((f k : ℤ) - f i) * ((i : ℤ) - j) <
        ((f i : ℤ) - f j) * ((k : ℤ) - i) := by exact_mod_cast hh
    nlinarith only [hz]

private theorem to_form {n i : ℕ} {f : ℕ → ℕ} {s : ℤ} (h : tests n f i s) :
    ∃ a b : ℝ, ∀ j ∈ Finset.Icc 1 n, j ≠ i → form a b (pt f i) < form a b (pt f j) := by
  classical
  let L := (Finset.Icc 1 n).filter (· < i)
  let R := (Finset.Icc 1 n).filter (i < ·)
  by_cases hl : L.Nonempty
  · by_cases hr : R.Nonempty
    · let U (j : ℕ) := (s : ℝ) * ((f i : ℝ) - f j) / ((i : ℝ) - j)
      let V (k : ℕ) := (s : ℝ) * ((f k : ℝ) - f i) / ((k : ℝ) - i)
      obtain ⟨j, hj, hmax⟩ := L.exists_max_image U hl
      obtain ⟨k, hk, hmin⟩ := R.exists_min_image V hr
      obtain ⟨hj',hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨hk',hik⟩ := Finset.mem_filter.mp hk
      have gap : U j < V k := by
        apply (div_lt_div_iff₀ (sub_pos.mpr (show (j : ℝ) < i by exact_mod_cast hji))
          (sub_pos.mpr (show (i : ℝ) < k by exact_mod_cast hik))).2
        exact_mod_cast h j hj' hji k hk' hik
      let q := (U j + V k)/2
      refine ⟨-q,s,?_⟩
      intro m hm hmi
      rcases lt_or_gt_of_ne hmi with hm' | hm'
      · have hu : U m < q := lt_of_le_of_lt (hmax _ (Finset.mem_filter.mpr ⟨hm,hm'⟩))
            (by dsimp [q]; linarith only [gap])
        have h' := (div_lt_iff₀ (sub_pos.mpr (show (m : ℝ) < i by exact_mod_cast hm'))).mp hu
        simp only [form, pt]
        nlinarith only [h']
      · have hv : q < V m := lt_of_lt_of_le (show q < V k by dsimp [q]; linarith only [gap])
            (hmin _ (Finset.mem_filter.mpr ⟨hm,hm'⟩))
        have h' := (lt_div_iff₀ (sub_pos.mpr (show (i : ℝ) < m by exact_mod_cast hm'))).mp hv
        simp only [form, pt]
        nlinarith only [h']
    · refine ⟨-1,0,?_⟩
      intro j hj hn
      have hji : j < i := by
        by_contra! hji
        exact hr ⟨j, Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne hji hn.symm⟩⟩
      simp [form, pt, hji]
  · refine ⟨1,0,?_⟩
    intro j hj hn
    have hij : i < j := by
      by_contra! hij
      exact hl ⟨j, Finset.mem_filter.mpr ⟨hj,lt_of_le_of_ne hij hn⟩⟩
    simp [form, pt, hij]

theorem valid_iff (n : ℕ) (f : ℕ → ℕ) : Valid n f ↔ corners n f := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun i hi => ?_⟩
    obtain ⟨a,b,hab⟩ := separating.mp (h i hi)
    exact from_form hab
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun i hi => separating.mpr ?_⟩
    rcases h i hi with h | h <;> exact to_form h

end PolygonCorners
end

-- PolygonSmallSite
section
namespace PolygonSmallSite

open OMA.S_oeis_a285521
open PolygonSmall

def normalized (f : ℕ → ℕ) (i : ℕ) := f (i+1)-1
def coords (r : List ℕ) (i : ℕ) := r.getD (i-1) 0 + 1

private theorem entry (g : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    ((rowPrefix g n)[i]?).getD 0 = g i := by
  simp [rowPrefix,List.getElem?_map,List.getElem?_range hi]

private theorem rank_entry {f : ℕ → ℕ} {n i : ℕ} (h : Valid n f) (hi : i < n) :
    (rowPrefix (normalized f) n).getD i 0 + 1 = f (i+1) := by
  rw [List.getD_eq_getElem?_getD,entry _ hi]
  have hp := h.1 (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  unfold normalized
  omega

private theorem det_formula {f : ℕ → ℕ} {n j i k : ℕ} (h : Valid n f)
    (hj : j < i) (hi : i < k) (hk : k < n) :
    det (rowPrefix (normalized f) n) j i k =
      ((f (k+1):ℤ)-f (i+1)) * ((i:ℤ)-j) -
        ((f (i+1):ℤ)-f (j+1)) * ((k:ℤ)-i) := by
  have pos (z : ℕ) (hz : z < n) : 1 ≤ f (z+1) :=
    h.1 (z+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  simp only [det,entry _ hk,entry _ (lt_trans hi hk),entry _ (by omega : j < n),
    normalized,Nat.cast_sub (pos _ hk),Nat.cast_sub (pos _ (lt_trans hi hk)),
    Nat.cast_sub (pos _ (by omega : j < n)),Nat.cast_sub hj.le,Nat.cast_sub hi.le,Nat.cast_one]
  ring

private theorem normalized_convex {f : ℕ → ℕ} {n : ℕ} (h : Valid n f) :
    convexTest (rowPrefix (normalized f) n) = true := by
  have hc := ((PolygonCorners.valid_iff n f).mp h).2
  let r := rowPrefix (normalized f) n
  have len : r.length = n := by simp [r,rowPrefix]
  change convexTest r = true
  simp only [convexTest,List.all_eq_true,Bool.or_eq_true]
  intro i hi
  have ii : i < n := by simpa [len] using List.mem_range.mp hi
  have side_bound (p : Bool)
      (ht : PolygonCorners.tests n f (i+1) (if p then 1 else -1)) :
      side r i p = true := by
    simp only [side,List.all_eq_true]
    intro j hj k hk
    have hji := List.mem_range.mp hj
    have hkn : k < n := by simpa [len] using List.mem_range.mp hk
    by_cases hki : k ≤ i
    · simp [hki]
    have hik : i < k := by omega
    have hh := ht (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
      (k+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    have de := det_formula h hji hik hkn
    change det r j i k = _ at de
    cases p <;> simp [hki,de] <;> push_cast at hh <;> simp at hh <;> linarith
  rcases hc (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) with hp|hm
  · exact Or.inl (side_bound true hp)
  · exact Or.inr (side_bound false hm)

theorem site_small {f : ℕ → ℕ} {n b : ℕ} (ref : List ℕ)
    (h : IsRow n f) (hn : 1 ≤ n) (check : cert n b ref = true)
    (href : Valid n (coords ref)) (height_ref : height n (coords ref) + 1 = b) :
    height n f + 1 = b ∧ ∀ i ∈ Finset.Icc 1 n, f i = coords ref i := by
  obtain ⟨j, hj, one⟩ := PolygonRows.row_has_one hn h
  have bound := h.2.1 _ href
  let r := rowPrefix (normalized f) n
  have mem : r ∈ candidates b n := by
    apply in_candidates
    · intro i hi
      have := PolygonRows.diff_le_height (f:=f) (i:=i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hj
      unfold normalized
      omega
    · intro k hk
      exact normalized_convex (PolygonRows.valid_truncate h.1 hk)
  have c := (List.all_eq_true.mp check) r mem
  simp only [decide_eq_true_eq] at c
  obtain ⟨⟨k,hk⟩,alt⟩ := c
  have en (q : Fin n) : r.getD q 0 + 1 = f (q+1) := rank_entry h.1 q.isLt
  have big := PolygonRows.diff_le_height (f:=f) (i:=k+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hj
  have bv := en k
  have eq : height n f = height n (coords ref) := by omega
  refine ⟨by omega,?_⟩
  have he : r = ref := by
    rcases alt with a|⟨v,lt,prior⟩
    · exact a
    · exfalso
      apply h.2.2
      refine ⟨coords ref,href,eq.symm,v+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
      · intro i hi hiv
        let a : Fin n := ⟨i-1,by omega⟩
        have vs := prior a (show a < v by change i-1 < v.val; omega)
        have x := en a
        change ref.getD (i-1) 0 + 1 = _
        change ref.getD (i-1) 0 = _ at vs
        change r.getD (i-1) 0 + 1 = f (i-1+1) at x
        rwa [show i-1+1=i by omega,←vs] at x
      · simpa [coords,←en v] using Nat.add_lt_add_right lt 1
  intro i hi
  obtain ⟨lo,high⟩ := Finset.mem_Icc.mp hi
  let a : Fin n := ⟨i-1,by omega⟩
  have x := en a
  change r.getD (i-1) 0 + 1 = f (i-1+1) at x
  rw [he,show i-1+1=i by omega] at x
  exact x.symm

end PolygonSmallSite
end

-- PolygonSmallResults
section
namespace PolygonSmallSite
open OMA.S_oeis_a285521

set_option maxRecDepth 8192 in
theorem site3 {f : ℕ → ℕ} (h : IsRow 3 f) :
    height 3 f + 1 = 2 ∧ ∀ i ∈ Finset.Icc 1 3, f i = coords [0, 0, 1] i := by
  apply site_small _ h (by decide) (by decide +kernel)
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem site4 {f : ℕ → ℕ} (h : IsRow 4 f) :
    height 4 f + 1 = 2 ∧ ∀ i ∈ Finset.Icc 1 4, f i = coords [0, 0, 1, 1] i := by
  apply site_small _ h (by decide) PolygonSmall.cert4
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem site5 {f : ℕ → ℕ} (h : IsRow 5 f) :
    height 5 f + 1 = 3 ∧ ∀ i ∈ Finset.Icc 1 5, f i = coords [0, 0, 2, 1, 2] i := by
  apply site_small _ h (by decide) (by decide +kernel)
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem site6 {f : ℕ → ℕ} (h : IsRow 6 f) :
    height 6 f + 1 = 3 ∧ ∀ i ∈ Finset.Icc 1 6, f i = coords [0, 1, 0, 2, 1, 2] i := by
  apply site_small _ h (by decide) PolygonSmall.cert6
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem site7 {f : ℕ → ℕ} (h : IsRow 7 f) :
    height 7 f + 1 = 4 ∧ ∀ i ∈ Finset.Icc 1 7, f i = coords [0, 2, 0, 3, 3, 1, 2] i := by
  apply site_small _ h (by decide) (by decide +kernel)
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem site8 {f : ℕ → ℕ} (h : IsRow 8 f) :
    height 8 f + 1 = 4 ∧ ∀ i ∈ Finset.Icc 1 8, f i = coords [1, 2, 0, 0, 3, 3, 1, 2] i := by
  apply site_small _ h (by decide) PolygonSmall.cert8
  · apply (PolygonCorners.valid_iff ..).mpr
    unfold PolygonCorners.corners PolygonCorners.tests
    decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
theorem small_sup {n : ℕ} {f g : ℕ → ℕ} (hn : n ≤ 8) (he : Even n) (h2 : 2 ≤ n)
    (hf : IsRow n f) (hg : IsRow (n-1) g) :
    (Finset.Icc 1 n).sup f = (Finset.Icc 1 (n-1)).sup g := by
  obtain ⟨k,hk⟩ := he
  have cases : n=2 ∨ n=4 ∨ n=6 ∨ n=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact PolygonRows.small_adjacent_sup rfl hf hg
  · apply PolygonRows.row_sup_eq_of_height_eq (by decide) (by decide) hf hg
    have a := (site4 hf).1
    have b := (site3 hg).1
    change height 4 f = height 3 g
    omega
  · apply PolygonRows.row_sup_eq_of_height_eq (by decide) (by decide) hf hg
    have a := (site6 hf).1
    have b := (site5 hg).1
    change height 6 f = height 5 g
    omega
  · apply PolygonRows.row_sup_eq_of_height_eq (by decide) (by decide) hf hg
    have a := (site8 hf).1
    have b := (site7 hg).1
    change height 8 f = height 7 g
    omega

end PolygonSmallSite
end

-- PolygonLex
section
namespace PolygonLex

open PolygonArms

/-- Both directed edges are stored in the coordinate system used by
`PolygonArms.rightArm`, with the upper ordinate measured down from height. -/
structure Frame where
  x : ℕ
  lower : Chain
  upper : Chain
  activeUpper : Bool

def Frame.chosen (e : Frame) (b : Bool) := if b then !e.activeUpper else e.activeUpper

def Frame.step (e : Frame) (b : Bool) : Frame :=
  if e.chosen b then ⟨e.x+1,e.lower,extendChain e.upper e.x,true⟩
  else ⟨e.x+1,extendChain e.lower e.x,e.upper,false⟩

def Frame.ordinate (e : Frame) (h : ℕ) (b : Bool) : ℕ :=
  if e.chosen b then h-(extendChain e.upper e.x).y else (extendChain e.lower e.x).y

def Frame.endHeight (e : Frame) : List Bool → ℕ
  | [] => (extendChain e.lower e.x).y+(extendChain e.upper e.x).y
  | b::bs => (e.step b).endHeight bs

/-- Exact ages are measured from the next column, so both distances are
positive at every listed state. -/
structure Template where
  lowerWidth : ℕ
  upperWidth : ℕ
  lowerFrac : Residue
  upperFrac : Residue
  upperActive : Bool
  deriving DecidableEq

def Template.step (t : Template) (b : Bool) : Template :=
  if (if b then !t.upperActive else t.upperActive) then
    ⟨t.lowerWidth+1,1,t.lowerFrac,
      Residue.reduce ((t.upperFrac.rise t.upperWidth)%t.upperWidth) t.upperWidth,true⟩
  else ⟨1,t.upperWidth+1,
      Residue.reduce ((t.lowerFrac.rise t.lowerWidth)%t.lowerWidth) t.lowerWidth,
      t.upperFrac,false⟩

def reflectedArm (h : ℕ) (xs : List ℕ) := xs.reverse.map (h-·)

/-- Comparison persists after arbitrary different tails. It records that
the first mismatch occurs inside the displayed prefix. -/
def Earlier (a b : List ℕ) : Prop :=
  ∀ s t : List ℕ, List.Lex (·<·) (a++s) (b++t)

private theorem Earlier.first {a b : ℕ} (he : a < b) (s t : List ℕ) :
    Earlier (a::s) (b::t) := fun _ _ => .rel he

def Aligned (h : ℕ) (a b : List ℕ) : Prop :=
  a=b ∨ (Earlier a b ∧ Earlier (reflectedArm h a) (reflectedArm h b)) ∨
         (Earlier b a ∧ Earlier (reflectedArm h b) (reflectedArm h a))

private theorem Aligned.symm {h : ℕ} {a b : List ℕ} (he : Aligned h a b) :
    Aligned h b a := by
  rcases he with he|he|he
  · exact Or.inl he.symm
  · exact Or.inr (Or.inr he)
  · exact Or.inr (Or.inl he)

def initial (m : ℕ) : Frame :=
  ⟨m+2,⟨m-1,0,0,⟨0,1⟩⟩,⟨m+1,0,0,⟨0,1⟩⟩,true⟩

end PolygonLex
end

-- PolygonDraw
section
namespace PolygonDraw

open PolygonArms PolygonArmGeometry

@[simp] private theorem extended_x (c : Chain) (x : ℕ) : (extendChain c x).x=x := rfl

def keep (u : Snapshot) (label : ℕ → Bool) := decide (label (u.current+1)=u.color)

def moves (label : ℕ → Bool) (u : Snapshot) : ℕ → List Bool
  | 0 => []
  | n+1 => keep u label :: moves label (u.next (keep u label)) n

@[simp] theorem moves_length (label : ℕ → Bool) (u : Snapshot) (n : ℕ) :
    (moves label u n).length=n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [moves,ih]

end PolygonDraw
end

-- PolygonArmProfile
section

namespace PolygonArmConstruct

open PolygonArmGeometry

end PolygonArmConstruct
end

-- PolygonBilateral
section
namespace PolygonBilateral

open PolygonDraw PolygonArmGeometry PolygonLex PolygonArms

/-- Ordered zero-based samples from an ordinary ordinate function. -/
def block (y : ℕ → ℕ) (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => y start :: block y (start+1) n

@[simp] theorem block_length (y : ℕ → ℕ) (s n : ℕ) : (block y s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [block,ih]

def val (h : ℕ) (y : ℕ → ℕ) (c : Bool) (i : ℕ) : ℤ :=
  if c then (y i:ℤ) else (h:ℤ)-y i

structure ArmWord (m h : ℕ) (w : List Bool) : Prop where
  length : w.length=m-3
  accepted : accepts (node 0) w=true
  closes : (initial m).endHeight w=h

end PolygonBilateral
end

-- PolygonDiagonal
section

namespace PolygonDiagonal

open PolygonArmGeometry PolygonArmConstruct PolygonArmSource
open PolygonBilateral PolygonLex
open OMA.S_oeis_a285521

end PolygonDiagonal
end

-- PolygonLexSite
section
namespace PolygonLexSite

open PolygonLex PolygonBilateral PolygonDraw PolygonArms PolygonArmGeometry OMA.S_oeis_a285521

end PolygonLexSite
end

-- PolygonSolutionMain
section
namespace PolygonSolved
open OMA.S_oeis_a285521 PolygonSiteGeometry PolygonBilateral PolygonArmGeometry PolygonChainColumns

private theorem lowerAt {k : ℕ} (hk : 4 ≤ k) : PolygonRowHeight.LowerAt k :=
  fun _ _ _ hc nn h0 hW => PolygonOddWiring.odd_lower (by omega) hc nn h0 hW

structure Classified (k h : ℕ) (f : ℕ → ℕ) where
  label : ℕ → Bool
  color : Bool
  opt : (h : ℤ) = PolygonArm.F (k-1)
  read : ∀ i < 2*(k+1), rowY f i+1=f (i+1)
  bound : ∀ i ≤ 2*k+1, rowY f i ≤ h
  columns : ConvexColumns (val h (rowY f)) label (2*k+1)
  l1 : label (k-1)=color
  l2 : label k=color
  l3 : label (k+1)=(!color)
  l4 : label (k+2)=(!color)
  z1 : val h (rowY f) color (k-1)=0
  z2 : val h (rowY f) color k=0
  z3 : val h (rowY f) (!color) (k+1)=0
  z4 : val h (rowY f) (!color) (k+2)=0

end PolygonSolved

end


-- Step proof (proverF2u for @YevhenDiachenko0): a minimizing profile of the reduction is a row
-- of the original statement, so the copied root theorem applies to it.
namespace OMA.StepProof_oeis_a285521_R1

open OMA.S_oeis_a285521

/-- The reduction's profile lift, restated (it is private there; this is the same term). -/
def liftP {n : ℕ} (u : Fin n → Fin (n^2 + 2)) (i : ℕ) : ℕ :=
  if h : i - 1 < n then (u ⟨i-1,h⟩).val else 0

/-- The reduction's winner condition, restated with the root's chord tests. -/
def Win {n : ℕ} (u : Fin n → Fin (n^2 + 2)) : Prop :=
  PolygonCorners.corners n (liftP u) ∧
  (∀ v : Fin n → Fin (n^2 + 2), PolygonCorners.corners n (liftP v) →
    height n (liftP u) ≤ height n (liftP v)) ∧
  ¬ ∃ v : Fin n → Fin (n^2 + 2), PolygonCorners.corners n (liftP v) ∧
    height n (liftP v) = height n (liftP u) ∧
    ∃ k ∈ Finset.Icc 1 n, (∀ i ∈ Finset.Ico 1 k, liftP v i = liftP u i) ∧ liftP v k < liftP u k

theorem height_le_of_bounds {n : ℕ} {f : ℕ → ℕ} {lo hi : ℕ}
    (h : ∀ i ∈ Finset.Icc 1 n, lo ≤ f i ∧ f i ≤ hi) : height n f ≤ hi - lo := by
  apply Finset.sup_le
  intro p hp
  have h1 := h p.1 (Finset.mem_product.mp hp).1
  have h2 := h p.2 (Finset.mem_product.mp hp).2
  show f p.1 - f p.2 ≤ hi - lo
  omega

theorem le_height {n : ℕ} {f : ℕ → ℕ} {a b : ℕ} (ha : a ∈ Finset.Icc 1 n)
    (hb : b ∈ Finset.Icc 1 n) : f a - f b ≤ height n f :=
  Finset.le_sup (b := (a, b)) (f := fun p : ℕ × ℕ => f p.1 - f p.2)
    (Finset.mem_product.mpr ⟨ha, hb⟩)

theorem height_shift {n d : ℕ} {f : ℕ → ℕ} (hd : ∀ i ∈ Finset.Icc 1 n, d ≤ f i) :
    height n (fun i => f i - d) = height n f := by
  apply Finset.sup_congr rfl
  intro p hp
  have h1 := hd p.1 (Finset.mem_product.mp hp).1
  have h2 := hd p.2 (Finset.mem_product.mp hp).2
  show f p.1 - d - (f p.2 - d) = f p.1 - f p.2
  omega

theorem corners_shift {n d : ℕ} {f : ℕ → ℕ} (hd : ∀ i ∈ Finset.Icc 1 n, d < f i)
    (hc : PolygonCorners.corners n f) : PolygonCorners.corners n (fun i => f i - d) := by
  refine ⟨fun i hi => by have := hd i hi; show 1 ≤ f i - d; omega, fun i hi => ?_⟩
  have cast (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ((f j - d : ℕ) : ℤ) = (f j : ℤ) - d := by
    have := hd j hj; omega
  have tr (s : ℤ) (h : PolygonCorners.tests n f i s) :
      PolygonCorners.tests n (fun i => f i - d) i s := by
    intro j hj hji k hk hik
    have e := h j hj hji k hk hik
    show s * (((f i - d : ℕ) : ℤ) - ((f j - d : ℕ) : ℤ)) * ((k : ℤ) - i) <
      s * (((f k - d : ℕ) : ℤ) - ((f i - d : ℕ) : ℤ)) * ((i : ℤ) - j)
    rw [cast i hi, cast j hj, cast k hk]
    have e1 : (f i : ℤ) - d - ((f j : ℤ) - d) = (f i : ℤ) - f j := by ring
    have e2 : (f k : ℤ) - d - ((f i : ℤ) - d) = (f k : ℤ) - f i := by ring
    rw [e1, e2]
    exact e
  exact (hc.2 i hi).imp (tr 1) (tr (-1))

/-- A function with values at most n^2 + 1 on 1..n is the lift of a profile there. -/
theorem exists_profile {n : ℕ} {g : ℕ → ℕ} (hg : ∀ i ∈ Finset.Icc 1 n, g i ≤ n^2 + 1) :
    ∃ v : Fin n → Fin (n^2 + 2), ∀ i ∈ Finset.Icc 1 n, liftP v i = g i := by
  refine ⟨fun j => ⟨g (j.val + 1), by
    have := hg (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega⟩, ?_⟩
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
  simp [liftP, show i - 1 < n by omega, Nat.sub_add_cancel h1]

theorem height_congr {n : ℕ} {f g : ℕ → ℕ} (e : ∀ i ∈ Finset.Icc 1 n, f i = g i) :
    height n f = height n g := by
  apply Finset.sup_congr rfl
  intro p hp
  show f p.1 - f p.2 = g p.1 - g p.2
  rw [e _ (Finset.mem_product.mp hp).1, e _ (Finset.mem_product.mp hp).2]

theorem corners_congr {n : ℕ} {f g : ℕ → ℕ} (e : ∀ i ∈ Finset.Icc 1 n, f i = g i)
    (hc : PolygonCorners.corners n f) : PolygonCorners.corners n g := by
  refine ⟨fun i hi => (e i hi) ▸ hc.1 i hi, fun i hi => ?_⟩
  have tr (s : ℤ) (h : PolygonCorners.tests n f i s) : PolygonCorners.tests n g i s := by
    intro j hj hji k hk hik
    have := h j hj hji k hk hik
    rw [e i hi, e j hj, e k hk] at this
    exact this
  exact (hc.2 i hi).imp (tr 1) (tr (-1))

/-- A valid function of height at most n^2, moved down to minimum 1, is a profile lift. -/
theorem normalize {n : ℕ} (hn : 0 < n) {g : ℕ → ℕ} (hg : Valid n g) (hh : height n g ≤ n^2) :
    ∃ d : ℕ, (∀ i ∈ Finset.Icc 1 n, d < g i) ∧ (∃ i ∈ Finset.Icc 1 n, g i = d + 1) ∧
      ∃ v : Fin n → Fin (n^2 + 2), (∀ i ∈ Finset.Icc 1 n, liftP v i = g i - d) ∧
        PolygonCorners.corners n (liftP v) ∧ height n (liftP v) = height n g := by
  have hc := (PolygonCorners.valid_iff n g).mp hg
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨m, hm, hmin⟩ := (Finset.Icc 1 n).exists_min_image g hne
  have hm1 := hc.1 m hm
  have hlt : ∀ i ∈ Finset.Icc 1 n, g m - 1 < g i := fun i hi => by
    have := hmin i hi; omega
  have hb : ∀ i ∈ Finset.Icc 1 n, g i - (g m - 1) ≤ n^2 + 1 := fun i hi => by
    have := le_height (f := g) hi hm; omega
  obtain ⟨v, hv⟩ := exists_profile hb
  refine ⟨g m - 1, hlt, ⟨m, hm, by omega⟩, v, hv, ?_, ?_⟩
  · exact corners_congr (fun i hi => (hv i hi).symm) (corners_shift hlt hc)
  · rw [height_congr hv]
    exact height_shift (fun i hi => (hlt i hi).le)

theorem lift_bounds {n : ℕ} (u : Fin n → Fin (n^2 + 2)) (hc : PolygonCorners.corners n (liftP u)) :
    ∀ i ∈ Finset.Icc 1 n, 1 ≤ liftP u i ∧ liftP u i ≤ n^2 + 1 := by
  intro i hi
  refine ⟨hc.1 i hi, ?_⟩
  unfold liftP
  split
  · exact Nat.lt_succ_iff.mp (u _).isLt
  · omega

theorem isRow_of_win {n : ℕ} {u : Fin n → Fin (n^2 + 2)} (hu : Win u) : IsRow n (liftP u) := by
  obtain ⟨hc, hmin, hlex⟩ := hu
  have hbu : height n (liftP u) ≤ n^2 := by
    have := height_le_of_bounds (lift_bounds u hc); omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(PolygonCorners.valid_iff 0 _).mpr hc, fun g _ => ?_, ?_⟩
    · exact le_trans (by simpa using hbu) (Nat.zero_le _)
    · rintro ⟨g, -, -, k, hk, -⟩
      simp at hk
  refine ⟨(PolygonCorners.valid_iff n _).mpr hc, fun g hg => ?_, ?_⟩
  · by_cases hh : height n g ≤ n^2
    · obtain ⟨d, -, -, v, -, hcv, hv⟩ := normalize hn hg hh
      exact (hmin v hcv).trans hv.le
    · omega
  · rintro ⟨g, hg, hgh, k, hk, heq, hlt⟩
    obtain ⟨d, hd, ⟨m, hm, hgm⟩, v, hv, hcv, hvh⟩ := normalize hn hg (hgh.trans_le hbu)
    apply hlex
    refine ⟨v, hcv, hvh.trans hgh, ?_⟩
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · refine ⟨k, hk, fun i hi => ?_, ?_⟩
      · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        have hiI : i ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hi1, hi2.le.trans (Finset.mem_Icc.mp hk).2⟩
        rw [hv i hiI, Nat.sub_zero]
        exact heq i hi1 hi2
      · rw [hv k hk, Nat.sub_zero]
        exact hlt
    · refine ⟨1, h1, fun i hi => absurd hi (by simp), ?_⟩
      rw [hv 1 h1]
      have hd1 := hd 1 h1
      have hle : g 1 ≤ liftP u 1 := by
        rcases Nat.lt_or_ge 1 k with h | h
        · exact (heq 1 le_rfl h).le
        · have : k = 1 := by have := (Finset.mem_Icc.mp hk).1; omega
          subst this; exact hlt.le
      omega


-- The second conjunct of PolygonSolved.solution in the copied proof (author @Smart-turtle).
theorem rowSup : ∀ n f g, Even n → 2 ≤ n → IsRow n f → IsRow (n - 1) g →
    (Finset.Icc 1 n).sup f = (Finset.Icc 1 (n - 1)).sup g := by
  intro n f g he h2 hf hg
  by_cases small : n ≤ 8
  · exact PolygonSmallSite.small_sup small he h2 hf hg
  obtain ⟨m,hm⟩ := he
  have eq : n=2*((m-1)+1) := by omega
  rw [eq] at hf hg ⊢
  exact PolygonRowHeight.adjacent_sup (by omega) hf hg (PolygonSolved.lowerAt (by omega))

end OMA.StepProof_oeis_a285521_R1

open OMA.StepProof_oeis_a285521_R1 in
theorem OMA.solution : OMA.R_oeis_a285521_R1.H2 := by
  intro n hn h2 u v hu hv
  have hw : Win u := hu
  have hw' : Win v := hv
  exact rowSup n (liftP u) (liftP v) hn h2 (isRow_of_win hw) (isRow_of_win hw')
