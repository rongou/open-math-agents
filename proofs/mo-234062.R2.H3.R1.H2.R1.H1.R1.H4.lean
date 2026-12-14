import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # mo-234062.R2.H3.R1.H2.R1.H1.R1.H4 (Huber lemma, 7 / 20 ≤ 49 / 100, outer regime) ⇐ 2 a-ranges
Each hypothesis is the parent `H4` verbatim except the a-range (cuts 21 / 50); every range is one small-a quadrature leaf
(data wDB run 16/17, kernel layer wDG run 15). wDG run 15, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 7 / 20 ≤ a → a ≤ 21 / 50 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 21 / 50 ≤ a → a ≤ 49 / 100 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 m hm a hlo hhi hout
  rcases le_total a (21 / 50) with ha1 | ha1
  · exact h1 m hm a hlo ha1 hout
  exact h2 m hm a ha1 hhi hout

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1



/-!
# mo-234062.R2.H3.R1.H2.R1.H1.R1.H4.R1.H1 — the Huber lemma for `a ∈ [7 / 20, 21 / 50]` (outer regime)

Small-a route (wDB/wDG, 9 Dec 2026): Huber identity + Pólya part + cap bound + ε-dipole lemma, reduced to one finite check per cell
`[a1, a2] × [T1, T2]` (`WDB234SI.CellOK`), verified by the kernel (`WDG234SK.SH4a_cover`); IVT for the level `t_z` of `z`.
-/

namespace WDG234LC
noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t)

lemma gprof_anti {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 < a) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ gprof m a u ∧ gprof m a u ≤ gprof m a s := by
  unfold gprof
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsq : s ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hU1 : Real.sqrt (a ^ 2 + s ^ 2) ≤ Real.sqrt (a ^ 2 + u ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hU2 : Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hUu : 0 ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) := by linarith
  have hUle : Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + u ^ 2) ≤ Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + s ^ 2) := by
    linarith
  have hs0 : 0 < a ^ 2 + s ^ 2 := by positivity
  have hVle : a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) ≤ a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + s ^ 2)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hVu : 0 ≤ 1 + a ^ 2 / (2 * (m:ℝ) * (a ^ 2 + u ^ 2)) := by positivity
  refine ⟨mul_nonneg hUu hVu, ?_⟩
  apply mul_le_mul hUle (by linarith) hVu (by linarith)

end WDG234LC
namespace WDJ234
def D : ℤ := 18446744073709551616

def fd (p : ℤ) : ℤ := p / D

def cd (p : ℤ) : ℤ := -((-p) / D)

structure Iz where
  lo : ℤ
  hi : ℤ

def Iz.pt (v : ℤ) : Iz := ⟨v, v⟩

def Iz.add (I J : Iz) : Iz := ⟨I.lo + J.lo, I.hi + J.hi⟩

def Iz.neg (I : Iz) : Iz := ⟨-I.hi, -I.lo⟩

def Iz.sub (I J : Iz) : Iz := ⟨I.lo - J.hi, I.hi - J.lo⟩

def Iz.mul (I J : Iz) : Iz :=
  ⟨fd (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))),
   cd (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))⟩

def Iz.inv (I : Iz) : Option Iz :=
  if 0 < I.lo then some ⟨(D * D) / I.hi, -((-(D * D)) / I.lo)⟩ else none

def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then isqrtAux n f ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := isqrtAux n 80 (1 <<< (n.log2 / 2 + 1))

def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0

def sqHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1

def Iz.sqrt (I : Iz) : Option Iz :=
  if 0 ≤ I.lo then some ⟨(sqLo (I.lo.toNat * D.toNat) : ℤ), (sqHi (I.hi.toNat * D.toNat) : ℤ)⟩ else none

def Iz.c (k : ℤ) : Iz := ⟨k * D, k * D⟩

def Iz.half : Iz := ⟨D / 2, D / 2⟩

def Iz.absUp (I : Iz) : ℤ := max I.hi (-I.lo)

def F2iv (T A E B : Iz) : Option Iz := do
  let one := Iz.c 1
  let a2 := A.mul A
  let t2 := T.mul T
  let R ← (a2.add t2).sqrt
  let c ← (one.add a2).sqrt
  let icR ← (c.add R).inv
  let n := (one.sub t2).mul icR
  let iR ← R.inv
  let iR2 := iR.mul iR
  let iR4 := iR2.mul iR2
  let n1 := (T.mul iR).neg
  let n2 := ((a2.mul iR2).mul iR).neg
  let ea := E.mul a2
  let q := one.add ((ea.mul iR2).mul Iz.half)
  let q1 := ((ea.mul T).mul iR4).neg
  let q2 := ((ea.mul iR4).neg).add ((((Iz.c 4).mul ea).mul t2).mul (iR4.mul iR2))
  let g := n.mul q
  let g1 := (n1.mul q).add (n.mul q1)
  let g2 := ((n2.mul q).add ((Iz.c 2).mul (n1.mul q1))).add (n.mul q2)
  let bt := one.sub (B.mul T)
  pure ((bt.mul (((Iz.c 2).mul (g1.mul g1)).add ((Iz.c 2).mul (g.mul g2)))).sub
    ((Iz.c 4).mul (B.mul (g.mul g1))))

def tpiece (N i : ℕ) : Iz := ⟨(i : ℤ) * (D / N), ((i : ℤ) + 1) * (D / N)⟩

def losOK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match F2iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOK N A E B (i + 1) ls

def rot (C S c s : Iz) : Iz × Iz := ((C.mul c).sub (S.mul s), (S.mul c).add (C.mul s))

def rowAux (c s : Iz) : ℕ → Iz → Iz → List (Iz × Iz)
  | 0, _, _ => []
  | k + 1, C, S => match rot C S c s with
    | (C', S') => (C', S') :: rowAux c s k C' S'

def diffs : List ℤ → List ℤ
  | [] => []
  | [l] => [l]
  | l :: l' :: ls => (l - l') :: diffs (l' :: ls)

def smul (k : ℤ) (I : Iz) : Iz := if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

def accT : ℕ → List ℤ → List (Iz × Iz) → Iz × Iz
  | _, [], _ => (Iz.pt 0, Iz.pt 0)
  | _, _ :: _, [] => (Iz.pt 0, Iz.pt 0)
  | j, d :: ds, cs :: rs => match accT (j + 1) ds rs with
    | (T1, T2) => ((smul d cs.2).add T1, (smul ((j : ℤ) * d) cs.1).add T2)

def sumL : List ℤ → ℤ
  | [] => 0
  | l :: ls => l + sumL ls

def absL : List ℤ → ℤ
  | [] => 0
  | l :: ls => |l| + absL ls

def s3L : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, l :: ls => |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + s3L (i + 1) ls

def centreOK (N : ℕ) (los : List ℤ) (k : ℤ) (row : List (Iz × Iz)) : Bool :=
  match accT 1 (diffs los) row with
  | (T1, T2) => decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

structure Cell where
  A : Iz
  los : List ℤ
  G : ℕ

def Ebox : Iz := ⟨0, 614891469123651721⟩

def Bbox : Iz := ⟨17851687813267308015, 18446744073709551616⟩

def cellPre (N : ℕ) (cl : Cell) : Bool :=
  losOK N cl.A Ebox Bbox 0 cl.los && decide (0 < sumL cl.los) &&
  decide (2 * (N : ℤ) * absL (diffs cl.los) ≤ sumL cl.los * (6 + (cl.G : ℤ)))

def centres (N : ℕ) (cells : List Cell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    (cells.all fun cl => decide (cl.G ≤ g) || centreOK N cl.los (13 + 2 * (g : ℤ)) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => centres N cells zc zs k (g + 1) c' s')

def zpow (c s : Iz) : ℕ → Iz × Iz
  | 0 => (Iz.c 1, Iz.pt 0)
  | k + 1 => match zpow c s k with
    | (C, S) => rot C S c s

noncomputable def vz (v : ℤ) : ℝ := (v : ℝ) / (D : ℝ)

def Iz.mem (x : ℝ) (I : Iz) : Prop := vz I.lo ≤ x ∧ x ≤ vz I.hi

lemma D_posZ : (0 : ℤ) < D := by norm_num [D]

lemma D_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_posZ

lemma vz_add (u v : ℤ) : vz (u + v) = vz u + vz v := by unfold vz; push_cast; ring

lemma vz_neg (u : ℤ) : vz (-u) = -vz u := by unfold vz; push_cast; ring

lemma vz_sub (u v : ℤ) : vz (u - v) = vz u - vz v := by unfold vz; push_cast; ring

lemma vz_mul (u v : ℤ) : vz u * vz v = ((u * v : ℤ) : ℝ) / (D : ℝ) ^ 2 := by unfold vz; push_cast; ring

lemma vz_le {u v : ℤ} (h : u ≤ v) : vz u ≤ vz v := by
  unfold vz; exact div_le_div_of_nonneg_right (by exact_mod_cast h) D_pos.le

lemma vz_D : vz D = 1 := by unfold vz; exact div_self (ne_of_gt D_pos)

lemma vz_cD (k : ℤ) : vz (k * D) = k := by unfold vz; push_cast; field_simp [ne_of_gt D_pos]

lemma fd_le (p : ℤ) : vz (fd p) ≤ (p : ℝ) / (D : ℝ) ^ 2 := by
  unfold vz fd
  have h := Int.ediv_mul_le p (ne_of_gt D_posZ)
  have h' : ((p / D : ℤ) : ℝ) * (D : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ D_pos (pow_pos D_pos 2)]
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma le_cd (p : ℤ) : (p : ℝ) / (D : ℝ) ^ 2 ≤ vz (cd p) := by
  unfold vz cd
  have h := Int.ediv_mul_le (-p) (ne_of_gt D_posZ)
  have h' : (((-p) / D : ℤ) : ℝ) * (D : ℝ) ≤ -(p : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (pow_pos D_pos 2) D_pos]
  push_cast
  have := mul_le_mul_of_nonneg_right h' D_pos.le
  nlinarith [this]

lemma mem_pt (v : ℤ) : (Iz.pt v).mem (vz v) := ⟨le_rfl, le_rfl⟩

lemma mem_c (k : ℤ) : (Iz.c k).mem (k : ℝ) := by
  unfold Iz.mem Iz.c; simp only [vz_cD]; exact ⟨le_rfl, le_rfl⟩

lemma mem_add {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  unfold Iz.mem Iz.add at *; simp only [vz_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem_neg {x : ℝ} {I : Iz} (hx : I.mem x) : I.neg.mem (-x) := by
  unfold Iz.mem Iz.neg at *; simp only [vz_neg]; constructor <;> linarith [hx.1, hx.2]

lemma mem_sub {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  unfold Iz.mem Iz.sub at *; simp only [vz_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mul_lo_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hy1 ha
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hy2 ha
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h2.trans h1)
  · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy1 hb
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h2.trans h1)
    · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hy2 hb
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2.trans h1)

lemma le_mul_hi {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hx2 hy
    rcases le_total 0 b with hb | hb
    · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hy2 hb
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hy1 hb
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hx1 hy
    rcases le_total 0 a with ha | ha
    · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hy2 ha
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hy1 ha
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma divD2_le {p q : ℤ} (h : p ≤ q) : (p : ℝ) / (D : ℝ) ^ 2 ≤ (q : ℝ) / (D : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma mem_mul {x y : ℝ} {I J : Iz} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have lo := mul_lo_le h1 h2 h3 h4
  have hi := le_mul_hi h1 h2 h3 h4
  rw [vz_mul, vz_mul, vz_mul, vz_mul] at lo hi
  unfold Iz.mem Iz.mul
  constructor
  · refine le_trans (fd_le _) (le_trans ?_ lo)
    refine le_min (le_min (divD2_le ?_) (divD2_le ?_)) (le_min (divD2_le ?_) (divD2_le ?_))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · refine le_trans hi (le_trans ?_ (le_cd _))
    refine max_le (max_le (divD2_le ?_) (divD2_le ?_)) (max_le (divD2_le ?_) (divD2_le ?_))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

lemma ediv_le (P q : ℤ) (hq : 0 < q) : vz (P / q) ≤ (P : ℝ) / ((q : ℝ) * D) := by
  unfold vz
  have h := Int.ediv_mul_le P (ne_of_gt hq)
  have h' : ((P / q : ℤ) : ℝ) * (q : ℝ) ≤ (P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ D_pos (mul_pos hq' D_pos)]
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

lemma le_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (-((-P) / q)) := by
  unfold vz
  have h := Int.ediv_mul_le (-P) (ne_of_gt hq)
  have h' : (((-P) / q : ℤ) : ℝ) * (q : ℝ) ≤ -(P : ℝ) := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (mul_pos hq' D_pos) D_pos]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h' D_pos.le]

noncomputable def Rr (a t : ℝ) : ℝ := Real.sqrt (a * a + t * t)

noncomputable def cc (a : ℝ) : ℝ := Real.sqrt (1 + a * a)

noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])

lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))

lemma iR_mul {a : ℝ} (ha : 0 < a) (t : ℝ) : Rr a t * iR a t = 1 := mul_inv_cancel₀ (Rr_pos ha t).ne'

noncomputable def nnf (a t : ℝ) : ℝ := cc a - Rr a t

noncomputable def n1f (a t : ℝ) : ℝ := -(t * iR a t)

noncomputable def n2f (a t : ℝ) : ℝ := -((a * a * (iR a t * iR a t)) * iR a t)

noncomputable def qf (a e t : ℝ) : ℝ := 1 + (e * (a * a) * (iR a t * iR a t)) * (1 / 2)

noncomputable def q1f (a e t : ℝ) : ℝ := -((e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)))

noncomputable def q2f (a e t : ℝ) : ℝ := -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
    (4 * (e * (a * a)) * (t * t)) * (((iR a t * iR a t) * (iR a t * iR a t)) * (iR a t * iR a t))

noncomputable def ggf (a e t : ℝ) : ℝ := nnf a t * qf a e t

noncomputable def g1f (a e t : ℝ) : ℝ := n1f a t * qf a e t + nnf a t * q1f a e t

noncomputable def g2f (a e t : ℝ) : ℝ := (n2f a t * qf a e t + 2 * (n1f a t * q1f a e t)) + nnf a t * q2f a e t

section deriv
variable {a : ℝ} (ha : 0 < a) (e b : ℝ)
include ha

lemma hd_Rr (t : ℝ) : HasDerivAt (fun t => Rr a t) (t * iR a t) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * a + t * t) (1 * t + t * 1) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_add (a * a)
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have h2 := h1.sqrt hu.ne'
  have hs : Real.sqrt (a * a + t * t) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  refine h2.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR Rr
  field_simp
  ring

lemma hd_iR (t : ℝ) : HasDerivAt (fun t => iR a t) (-(t * iR a t) * (iR a t * iR a t)) t := by
  have := (hd_Rr ha t).inv (Rr_pos ha t).ne'
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold iR
  ring

lemma hd_nn (t : ℝ) : HasDerivAt (fun t => nnf a t) (n1f a t) t := by
  have := (hd_Rr ha t).const_sub (cc a)
  refine this.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n1f
  ring

lemma hd_n1 (t : ℝ) : HasDerivAt (fun t => n1f a t) (n2f a t) t := by
  have h := ((hasDerivAt_id' t).mul (hd_iR ha t)).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold n2f
  have hm := iR_mul ha t
  have hs := Rr_sq a t
  linear_combination (iR a t * (1 + Rr a t * iR a t)) * hm - (iR a t) ^ 3 * hs

lemma hd_q (t : ℝ) : HasDerivAt (fun t => qf a e t) (q1f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hu.mul hu).const_mul (e * (a * a))).mul_const (1 / 2)).const_add 1
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q1f
  ring

lemma hd_q1 (t : ℝ) : HasDerivAt (fun t => q1f a e t) (q2f a e t) t := by
  have hu := hd_iR ha t
  have h := (((hasDerivAt_id' t).const_mul (e * (a * a))).mul ((hu.mul hu).mul (hu.mul hu))).neg
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold q2f
  ring

lemma hd_g (t : ℝ) : HasDerivAt (fun t => ggf a e t) (g1f a e t) t :=
  (hd_nn ha t).mul (hd_q ha e t)

lemma hd_g1 (t : ℝ) : HasDerivAt (fun t => g1f a e t) (g2f a e t) t := by
  have h := ((hd_n1 ha t).mul (hd_q ha e t)).add ((hd_nn ha t).mul (hd_q1 ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold g2f
  ring

end deriv
lemma hd_tsq' (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

lemma taylor2_lower {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, -M ≤ f'' x) {d : ℝ} (hd : 0 ≤ d) :
    -(M * d ^ 2 / 2) ≤ f d - f 0 - d * f' 0 := by
  have hp1 : ∀ y, HasDerivAt (fun y => f' y - f' 0 + M * y) (f'' y + M) y := by
    intro y
    refine (((hf' y).sub_const (f' 0)).fun_add ((hasDerivAt_id y).const_mul M)).congr_deriv ?_
    simp
  have hp0 : ∀ y, HasDerivAt (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (f' y - f' 0 + M * y) y := by
    intro y
    refine ((((hf y).sub_const (f 0)).fun_sub ((hasDerivAt_id y).mul_const (f' 0))).fun_add
      ((hd_tsq' y).const_mul (M / 2))).congr_deriv ?_
    ring
  have h1 : MonotoneOn (fun y => f' y - f' 0 + M * y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f'' y + M)
    · exact (continuous_iff_continuousAt.2 fun y => (hp1 y).continuousAt).continuousOn
    · intro y _; exact (hp1 y).hasDerivWithinAt
    · intro y _; have := hM y; show 0 ≤ f'' y + M; linarith
  have h2 : MonotoneOn (fun y => f y - f 0 - y * f' 0 + M / 2 * y ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun y => f' y - f' 0 + M * y)
    · exact (continuous_iff_continuousAt.2 fun y => (hp0 y).continuousAt).continuousOn
    · intro y _; exact (hp0 y).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (0:ℝ) < y := hy
      have h := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy'.le) hy'.le
      simp only [sub_self, mul_zero, add_zero] at h
      exact h
  have h := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd) hd
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  linarith

lemma taylor2_abs {f f' f'' : ℝ → ℝ} {M : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x, |f'' x| ≤ M) (d : ℝ) :
    |f d - f 0 - d * f' 0| ≤ M * d ^ 2 / 2 := by
  have hlo : ∀ x, -M ≤ f'' x := fun x => by linarith [neg_abs_le (f'' x), hM x]
  have hup : ∀ x, -M ≤ -f'' x := fun x => by linarith [le_abs_self (f'' x), hM x]
  have hnf : ∀ x, HasDerivAt (fun x => -f x) (-f' x) x := fun x => (hf x).neg
  have hnf' : ∀ x, HasDerivAt (fun x => -f' x) (-f'' x) x := fun x => (hf' x).neg
  -- reflected function g(y) = f(−y)
  have hg : ∀ x, HasDerivAt (fun y => f (-y)) (-f' (-x)) x := by
    intro x
    have := (hf (-x)).comp x (hasDerivAt_neg x)
    refine this.congr_deriv ?_
    ring
  have hg' : ∀ x, HasDerivAt (fun y => -f' (-y)) (f'' (-x)) x := by
    intro x
    have := ((hf' (-x)).comp x (hasDerivAt_neg x)).neg
    refine this.congr_deriv ?_
    ring
  rw [abs_le]
  rcases le_total 0 d with hd | hd
  · have a1 := taylor2_lower hf hf' hlo hd
    have a2 := taylor2_lower hnf hnf' hup hd
    constructor <;> linarith
  · have hd' : 0 ≤ -d := by linarith
    have a1 := taylor2_lower hg hg' (fun x => hlo (-x)) hd'
    have hgn : ∀ x, HasDerivAt (fun y => -f (-y)) (f' (-x)) x := by
      intro x; refine ((hg x).neg).congr_deriv ?_; ring
    have hgn' : ∀ x, HasDerivAt (fun y => f' (-y)) (-f'' (-x)) x := by
      intro x; refine ((hf' (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_; ring
    have a2 := taylor2_lower hgn hgn' (fun x => hup (-x)) hd'
    simp only [neg_neg, neg_zero] at a1 a2
    constructor <;> nlinarith [a1, a2]

lemma cos_step (x d t : ℝ) :
    |Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)| ≤ t ^ 2 * d ^ 2 / 2 := by
  have hf : ∀ y, HasDerivAt (fun y => Real.cos ((x + y) * t)) (-(t * Real.sin ((x + y) * t))) y := by
    intro y
    have := (((hasDerivAt_id y).const_add x).mul_const t).cos
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hf' : ∀ y, HasDerivAt (fun y => -(t * Real.sin ((x + y) * t))) (-(t ^ 2 * Real.cos ((x + y) * t))) y := by
    intro y
    have := ((((hasDerivAt_id y).const_add x).mul_const t).sin.const_mul t).neg
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hM : ∀ y, |-(t ^ 2 * Real.cos ((x + y) * t))| ≤ t ^ 2 := by
    intro y
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_cos_le_one _)
  have h := taylor2_abs hf hf' hM d
  simp only [add_zero] at h
  have e : Real.cos ((x + d) * t) - Real.cos (x * t) - d * -(t * Real.sin (x * t))
      = Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t) := by ring
  rw [e] at h
  exact h

lemma mem_one : (Iz.c 1).mem 1 := by simpa using mem_c 1

lemma D64 : (D / 64 : ℤ) * 64 = D := by norm_num [D]

lemma vz_piece (i : ℕ) : vz ((i : ℤ) * (D / 64)) = (i : ℝ) / 64 := by
  unfold vz
  have h : ((D / 64 : ℤ) : ℝ) = (D : ℝ) / 64 := by
    have := D64
    have h' : ((D / 64 : ℤ) : ℝ) * 64 = (D : ℝ) := by exact_mod_cast this
    linarith
  push_cast
  rw [h]
  have := ne_of_gt D_pos
  field_simp

lemma mem_zero : (Iz.pt 0).mem 0 := by simpa [vz] using mem_pt 0

lemma rot_sound {C S c s : Iz} {α β : ℝ} (hC : C.mem (Real.cos α)) (hS : S.mem (Real.sin α))
    (hc : c.mem (Real.cos β)) (hs : s.mem (Real.sin β)) :
    (rot C S c s).1.mem (Real.cos (α + β)) ∧ (rot C S c s).2.mem (Real.sin (α + β)) := by
  rw [Real.cos_add, Real.sin_add]
  exact ⟨mem_sub (mem_mul hC hc) (mem_mul hS hs), mem_add (mem_mul hS hc) (mem_mul hC hs)⟩

lemma zpow_sound {c s : Iz} {θ : ℝ} (hc : c.mem (Real.cos θ)) (hs : s.mem (Real.sin θ)) :
    ∀ k : ℕ, (zpow c s k).1.mem (Real.cos (k * θ)) ∧ (zpow c s k).2.mem (Real.sin (k * θ))
  | 0 => by
    simp only [zpow, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    exact ⟨mem_one, mem_zero⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := zpow_sound hc hs k
    rcases hz : zpow c s k with ⟨C, S⟩
    rw [hz] at h1 h2
    have h := rot_sound h1 h2 hc hs
    have e : (k : ℝ) * θ + θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [e] at h
    simp only [zpow, hz]
    exact h

def rowGood (x : ℝ) (N : ℕ) : ℕ → List (Iz × Iz) → Prop
  | _, [] => True
  | j, r :: rs => r.1.mem (Real.cos (x * ((j : ℝ) / N))) ∧ r.2.mem (Real.sin (x * ((j : ℝ) / N))) ∧
      rowGood x N (j + 1) rs

lemma rowAux_sound {c s : Iz} {x : ℝ} {N : ℕ} (hc : c.mem (Real.cos (x / N))) (hs : s.mem (Real.sin (x / N))) :
    ∀ (k j : ℕ) (C S : Iz), C.mem (Real.cos (x * ((j : ℝ) / N))) → S.mem (Real.sin (x * ((j : ℝ) / N))) →
      rowGood x N (j + 1) (rowAux c s k C S) ∧ (rowAux c s k C S).length = k
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | k + 1, j, C, S, hC, hS => by
    have h := rot_sound hC hS hc hs
    have e : x * ((j : ℝ) / N) + x / N = x * (((j + 1 : ℕ) : ℝ) / N) := by push_cast; ring
    rw [e] at h
    rcases hr : rot C S c s with ⟨C', S'⟩
    rw [hr] at h
    obtain ⟨ih1, ih2⟩ := rowAux_sound hc hs k (j + 1) C' S' h.1 h.2
    simp only [rowAux, hr]
    exact ⟨⟨h.1, h.2, ih1⟩, by simp [ih2]⟩

noncomputable def sumZ (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | j, d :: ds => (d : ℝ) * s j + sumZ s (j + 1) ds

lemma mem_smul {k : ℤ} {I : Iz} {y : ℝ} (h : I.mem y) : (smul k I).mem ((k : ℝ) * y) := by
  obtain ⟨h1, h2⟩ := h
  unfold smul Iz.mem vz at *
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hk'
  · have hk' : (k : ℝ) ≤ 0 := by push_neg at hk; exact_mod_cast hk.le
    push_cast
    constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h2 hk'
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left h1 hk'

noncomputable def sumW (s : ℕ → ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (s (i + 1) - s i) + sumW s (i + 1) ls

lemma abel (s : ℕ → ℝ) : ∀ (rest : List ℤ) (l : ℤ) (i : ℕ),
    sumW s i (l :: rest) = sumZ s (i + 1) (diffs (l :: rest)) / D - vz l * s i
  | [], l, i => by simp only [sumW, diffs, sumZ, vz]; ring
  | l' :: rest, l, i => by
    have ih := abel s rest l' (i + 1)
    simp only [sumW] at ih ⊢
    rw [ih]
    simp only [diffs, sumZ, vz]
    push_cast
    ring

lemma abel0 (s : ℕ → ℝ) (hs : s 0 = 0) (ls : List ℤ) : sumW s 0 ls = sumZ s 1 (diffs ls) / D := by
  cases ls with
  | nil => simp [sumW, diffs, sumZ]
  | cons l rest => rw [abel s rest l 0, hs]; ring

lemma sumZ_abs (s : ℕ → ℝ) (hs : ∀ k, |s k| ≤ 1) : ∀ (ds : List ℤ) (j : ℕ), |sumZ s j ds| ≤ (absL ds : ℝ)
  | [], j => by simp [sumZ, absL]
  | d :: ds, j => by
    simp only [sumZ, absL]
    push_cast
    have ih := sumZ_abs s hs ds (j + 1)
    have h1 : |(d : ℝ) * s j| ≤ |(d : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs j)
    calc |(d : ℝ) * s j + sumZ s (j + 1) ds| ≤ |(d : ℝ) * s j| + |sumZ s (j + 1) ds| := abs_add_le _ _
      _ ≤ |(d : ℝ)| + (absL ds : ℝ) := add_le_add h1 ih

noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))) + wsum ξ N (i + 1) ls

lemma w_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, (1 - Real.cos (x * t)) = (t1 - t0) - (Real.sin (x * t1) - Real.sin (x * t0)) / x := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => t - Real.sin (x * t) / x) (1 - Real.cos (x * t)) t := by
    intro t _
    have h := ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).const_mul x).sin).div_const x))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma u_closed (x t0 t1 : ℝ) (hx : x ≠ 0) :
    ∫ t in t0..t1, t * Real.sin (x * t) =
      -(t1 * Real.cos (x * t1) - t0 * Real.cos (x * t0)) / x + (Real.sin (x * t1) - Real.sin (x * t0)) / x ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt (fun t => -(t * Real.cos (x * t)) / x + Real.sin (x * t) / x ^ 2)
      (t * Real.sin (x * t)) t := by
    intro t _
    have hc := ((hasDerivAt_id' t).const_mul x).cos
    have hs := ((hasDerivAt_id' t).const_mul x).sin
    have h := (((hasDerivAt_id' t).fun_mul hc).neg.div_const x).fun_add (hs.div_const (x ^ 2))
    refine h.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    field_simp
    try ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma piece_step (x d t0 t1 : ℝ) (h01 : t0 ≤ t1) :
    |(∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t))| ≤ d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
  have c1 : Continuous (fun t : ℝ => 1 - Real.cos ((x + d) * t)) := by fun_prop
  have c2 : Continuous (fun t : ℝ => 1 - Real.cos (x * t)) := by fun_prop
  have c3 : Continuous (fun t : ℝ => t * Real.sin (x * t)) := by fun_prop
  have i1 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos ((x + d) * t)) MeasureTheory.volume t0 t1 :=
    c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => 1 - Real.cos (x * t)) MeasureTheory.volume t0 t1 := c2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t : ℝ => d * (t * Real.sin (x * t))) MeasureTheory.volume t0 t1 :=
    (c3.const_mul d).intervalIntegrable _ _
  have i23 : IntervalIntegrable (fun t : ℝ => (1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))
      MeasureTheory.volume t0 t1 := ((c2.add (c3.const_mul d))).intervalIntegrable _ _
  have hf : (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) =
      (fun t : ℝ => (1 - Real.cos ((x + d) * t)) - ((1 - Real.cos (x * t)) + d * (t * Real.sin (x * t)))) := by
    funext t; ring
  have hsub := intervalIntegral.integral_sub i1 i23
  have hadd := intervalIntegral.integral_add i2 i3
  have hcm : ∫ t in t0..t1, d * (t * Real.sin (x * t)) = d * ∫ t in t0..t1, t * Real.sin (x * t) :=
    intervalIntegral.integral_const_mul _ _
  have e : (∫ t in t0..t1, (1 - Real.cos ((x + d) * t))) - ((∫ t in t0..t1, (1 - Real.cos (x * t))) +
        d * ∫ t in t0..t1, t * Real.sin (x * t)) =
      ∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t)) := by
    rw [hf, hsub, hadd, hcm]
  rw [e]
  have hcs : Continuous (fun t : ℝ => -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))) := by
    fun_prop
  calc |∫ t in t0..t1, -(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))|
      ≤ ∫ t in t0..t1, |-(Real.cos ((x + d) * t) - Real.cos (x * t) + d * t * Real.sin (x * t))| :=
        intervalIntegral.abs_integral_le_integral_abs h01
    _ ≤ ∫ t in t0..t1, d ^ 2 / 2 * t ^ 2 := by
        apply intervalIntegral.integral_mono_on h01 (hcs.abs.intervalIntegrable t0 t1) (by
          apply Continuous.intervalIntegrable; fun_prop)
        intro t _
        rw [abs_neg]
        exact le_of_le_of_eq (cos_step x d t) (by ring)
    _ = d ^ 2 / 2 * ((t1 ^ 3 - t0 ^ 3) / 3) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        ring

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

lemma sin_enc (y lo hi : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (hlo : lo ≤ y - y ^ 3 / 6 - y ^ 5 / 100)
    (hhi : y - y ^ 3 / 6 + y ^ 5 / 100 ≤ hi) : lo ≤ Real.sin y ∧ Real.sin y ≤ hi := by
  have h := Real.sin_bound (x := y) (by rw [abs_of_pos hy0]; exact hy1)
  rw [abs_le, abs_of_pos hy0] at h
  constructor <;> linarith [h.1, h.2]

lemma cos_enc (y lo hi slo shi : ℝ) (hs : slo ≤ Real.sin (y / 2) ∧ Real.sin (y / 2) ≤ shi) (hslo : 0 ≤ slo)
    (hlo : lo ≤ 1 - 2 * shi ^ 2) (hhi : 1 - 2 * slo ^ 2 ≤ hi) : lo ≤ Real.cos y ∧ Real.cos y ≤ hi := by
  have hc : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (y / 2)
    have h2 := Real.sin_sq_add_cos_sq (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h1
    linarith
  rw [hc]
  have hs0 : 0 ≤ Real.sin (y / 2) := le_trans hslo hs.1
  constructor
  · nlinarith [hs.2, hs0]
  · nlinarith [hs.1, hs0, hslo]

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

end WDJ234
namespace WDG234HQ
open WDJ234
def wuRow (N : ℕ) (ix ix2 : Iz) : ℕ → Iz × Iz → List (Iz × Iz) → List (Iz × Iz)
  | _, _, [] => []
  | i, (C0, S0), (C1, S1) :: rs =>
    ((Iz.pt (D / N)).sub ((S1.sub S0).mul ix),
     ((((Iz.pt (((i : ℤ) + 1) * (D / N))).mul C1).sub ((Iz.pt ((i : ℤ) * (D / N))).mul C0)).neg.mul ix).add
       ((S1.sub S0).mul ix2)) :: wuRow N ix ix2 (i + 1) (C1, S1) rs

def tvL : List ℤ → ℤ
  | l :: l' :: ls => |l' - l| + tvL (l' :: ls)
  | _ => 0

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - Real.cos (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [Real.cos_le_one (ξ * t)])

noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))

noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * Real.sin (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (Real.sin (ξ * (((i : ℝ) + 1) / 64)) - Real.sin (ξ * ((i : ℝ) / 64))) / ξ := by
  unfold wP; rw [w_closed ξ _ _ hξ]; ring

end WDG234HQ
namespace WDG234S1
lemma ibp_gen (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) (hc2 : Continuous f2) (a b : ℝ) :
    ξ ^ 2 * ∫ t in a..b, f t * Real.cos (ξ * t) =
      (ξ * f b * Real.sin (ξ * b) + f1 b * (Real.cos (ξ * b) - 1)) - (ξ * f a * Real.sin (ξ * a) + f1 a * (Real.cos (ξ * a) - 1))
        + ∫ t in a..b, f2 t * (1 - Real.cos (ξ * t)) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  -- antiderivative of  ξ² f cos − f2 (1 − cos)  is  ξ f sin + f1 (cos − 1)
  have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => ξ * f t * Real.sin (ξ * t) + f1 t * (Real.cos (ξ * t) - 1))
      (ξ ^ 2 * (f t * Real.cos (ξ * t)) - f2 t * (1 - Real.cos (ξ * t))) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).const_mul ξ).fun_mul hs).fun_add ((hf1 t).fun_mul (hc.sub_const 1))
    refine h.congr_deriv ?_
    try simp only [id_eq]
    ring
  have hint : IntervalIntegrable (fun t => ξ ^ 2 * (f t * Real.cos (ξ * t)) - f2 t * (1 - Real.cos (ξ * t)))
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have i1 : IntervalIntegrable (fun t => ξ ^ 2 * (f t * Real.cos (ξ * t))) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun t => f2 t * (1 - Real.cos (ξ * t))) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul] at hF
  linarith

noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

theorem huber_I (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (b z T ξ : ℝ) (hξ : ξ ≠ 0) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hgT : g T = z)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t) (hge : ∀ t ∈ Set.Icc T 1, g t ≤ z) (hg1z : g 1 = 0) :
    ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * Real.cos (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) * (1 - Real.cos (ξ * t)) := by
  have hcg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hcg1 : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  -- the two smooth pieces
  set F1 : ℝ → ℝ := fun t => (1 - b * t) * (z * g t - z ^ 2 / 2) with hF1
  set F2 : ℝ → ℝ := fun t => (1 - b * t) * (g t ^ 2 / 2) with hF2
  have hbt : ∀ t, HasDerivAt (fun t : ℝ => 1 - b * t) (-b) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul b).const_sub 1
  have dF1 : ∀ t, HasDerivAt F1 (-b * (z * g t - z ^ 2 / 2) + (1 - b * t) * (z * g1 t)) t := fun t => by
    exact (hbt t).fun_mul (((hg t).const_mul z).sub_const (z ^ 2 / 2))
  have dF1' : ∀ t, HasDerivAt (fun t => -b * (z * g t - z ^ 2 / 2) + (1 - b * t) * (z * g1 t))
      (z * ((1 - b * t) * g2 t - 2 * (b * g1 t))) t := fun t => by
    have h := ((((hg t).const_mul z).sub_const (z ^ 2 / 2)).const_mul (-b)).fun_add ((hbt t).fun_mul ((hg1 t).const_mul z))
    refine h.congr_deriv ?_; ring
  have hsq : ∀ t, HasDerivAt (fun t => g t ^ 2 / 2) (g t * g1 t) t := fun t => by
    have := ((hg t).pow 2).div_const 2
    refine this.congr_deriv ?_
    norm_num
    try ring
  have dF2 : ∀ t, HasDerivAt F2 (-b * (g t ^ 2 / 2) + (1 - b * t) * (g t * g1 t)) t := fun t => by
    exact (hbt t).fun_mul (hsq t)
  have dF2' : ∀ t, HasDerivAt (fun t => -b * (g t ^ 2 / 2) + (1 - b * t) * (g t * g1 t))
      ((1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) t := fun t => by
    have h := ((hsq t).const_mul (-b)).fun_add ((hbt t).fun_mul ((hg t).fun_mul (hg1 t)))
    refine h.congr_deriv ?_; ring
  have c1 : Continuous (fun t => z * ((1 - b * t) * g2 t - 2 * (b * g1 t))) := by fun_prop
  have c2 : Continuous (fun t => (1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))) := by fun_prop
  have I1 := ibp_gen F1 _ _ hξ dF1 dF1' c1 0 T
  have I2 := ibp_gen F2 _ _ hξ dF2 dF2' c2 T 1
  -- the integrand agrees with F1 on [0,T] and with F2 on [T,1]
  have hhub : ∀ y, hub z y = y ^ 2 / 2 - (max (y - z) 0) ^ 2 / 2 := by
    intro y; unfold hub
    split_ifs with h
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  have hcF : Continuous (fun t => (1 - b * t) * hub z (g t) * Real.cos (ξ * t)) := by
    simp only [hhub]
    fun_prop
  have split : (∫ t in (0 : ℝ)..1, (1 - b * t) * hub z (g t) * Real.cos (ξ * t)) =
      (∫ t in (0 : ℝ)..T, F1 t * Real.cos (ξ * t)) + ∫ t in T..1, F2 t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcF.intervalIntegrable 0 T) (hcF.intervalIntegrable T 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT0] at ht
      have hz := hle t ht
      simp only [hF1, hub]
      split_ifs with h
      · have : g t = z := le_antisymm h hz
        rw [this]; ring
      · ring
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT1] at ht
      have hz := hge t ht
      simp only [hF2, hub, if_pos hz]
  -- boundary terms
  have m0 : F1 T = F2 T := by simp only [hF1, hF2, hgT]; ring
  have m1 : (-b * (z * g T - z ^ 2 / 2) + (1 - b * T) * (z * g1 T)) = (-b * (g T ^ 2 / 2) + (1 - b * T) * (g T * g1 T)) := by
    rw [hgT]; ring
  have e1 : F2 1 = 0 := by simp only [hF2, hg1z]; ring
  have e1' : (-b * (g 1 ^ 2 / 2) + (1 - b * 1) * (g 1 * g1 1)) = 0 := by rw [hg1z]; ring
  rw [split, mul_add, I1, I2]
  have hz_int : (∫ t in (0 : ℝ)..T, z * ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t))) =
      z * ∫ t in (0 : ℝ)..T, ((1 - b * t) * g2 t - 2 * (b * g1 t)) * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
  rw [hz_int]
  have s0 : Real.sin (ξ * 0) = 0 := by simp
  have c0 : Real.cos (ξ * 0) - 1 = 0 := by simp
  rw [s0, c0, m0, m1, e1, e1']
  ring

end WDG234S1
namespace WDG234HQ
open WDJ234
def sumWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ
  | l :: ls, (W, U) :: ws, i =>
    match sumWU ls ws (i + 1) with
    | (P, Q, L) => ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _ => (Iz.pt 0, Iz.pt 0, 0)

def vecOK (N : ℕ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (0 < 96 * (N : ℤ) ^ 3 * P.lo - 24 * (N : ℤ) ^ 3 * Q.absUp - D * L)

def vecTail (N G : ℕ) (c : List ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * c.sum - 2 * (N : ℤ) * (tvL c + |c.getLastD 0|))

structure BCell2 where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ
  blocks : List (ℕ × ℕ × ℕ)
  Gs : List ℕ
  vecs : List (List ℤ × ℕ)

def cell2CentreOK (g N : ℕ) (cl : BCell2) (wu : List (Iz × Iz)) : Bool :=
  cl.vecs.all (fun (c, G) => decide (G ≤ g) || vecOK N c wu)

def wuCells2 (N g : ℕ) (cells : List BCell2) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cell2CentreOK g N cl wu

def ixIv (g : ℕ) : Iz := ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩

def ix2Iv (g : ℕ) : Iz :=
  ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩

def bandCentres2 (N KS : ℕ) (cells : List BCell2) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells2 N g cells (wuRow N (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres2 N KS cells zc zs k (g + 1) c' s')

def wuGood (x : ℝ) : ℕ → List (Iz × Iz) → Prop
  | _, [] => True
  | i, (W, U) :: ws => W.mem (wP x i) ∧ U.mem (uP x i) ∧ wuGood x (i + 1) ws

lemma mem_of_eq {I : Iz} {y y' : ℝ} (h : I.mem y) (e : y = y') : I.mem y' := e ▸ h

lemma vz_pc (i : ℕ) : vz ((i : ℤ) * (D / ((64 : ℕ) : ℤ))) = (i : ℝ) / 64 := by
  simpa using vz_piece i

lemma vz_pc1 (i : ℕ) : vz (((i : ℤ) + 1) * (D / ((64 : ℕ) : ℤ))) = ((i : ℝ) + 1) / 64 := by
  have h := vz_piece (i + 1)
  push_cast at h
  simpa using h

lemma vz_pc0 : vz (D / ((64 : ℕ) : ℤ)) = 1 / 64 := by
  have h := vz_pc 1
  simpa using h

lemma wuRow_sound {x : ℝ} (hx : 0 < x) {ix ix2 : Iz} (hix : ix.mem x⁻¹) (hix2 : ix2.mem (x⁻¹ ^ 2)) :
    ∀ (row : List (Iz × Iz)) (i : ℕ) (C0 S0 : Iz),
      C0.mem (Real.cos (x * ((i : ℝ) / 64))) → S0.mem (Real.sin (x * ((i : ℝ) / 64))) →
      rowGood x 64 (i + 1) row → wuGood x i (wuRow 64 ix ix2 i (C0, S0) row)
  | [], _, _, _, _, _, _ => trivial
  | (C1, S1) :: rs, i, C0, S0, hC0, hS0, hg => by
    obtain ⟨hC1, hS1, hrest⟩ := hg
    have e1 : (((i + 1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)) = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e1] at hC1 hS1
    have hdS := mem_sub hS1 hS0
    have hW := mem_sub (mem_pt (D / ((64 : ℕ) : ℤ))) (mem_mul hdS hix)
    have hU := mem_add (mem_mul (mem_neg (mem_sub (mem_mul (mem_pt (((i : ℤ) + 1) * (D / ((64 : ℕ) : ℤ)))) hC1)
      (mem_mul (mem_pt ((i : ℤ) * (D / ((64 : ℕ) : ℤ)))) hC0))) hix) (mem_mul hdS hix2)
    rw [vz_pc0] at hW
    rw [vz_pc, vz_pc1] at hU
    simp only [wuRow, wuGood]
    refine ⟨mem_of_eq hW ?_, mem_of_eq hU ?_, ?_⟩
    · rw [wP_closed x hx.ne' i]; ring
    · unfold uP; rw [u_closed x _ _ hx.ne']; ring
    · have hC1' : C1.mem (Real.cos (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hC1
      have hS1' : S1.mem (Real.sin (x * (((i + 1 : ℕ) : ℝ) / 64))) := by push_cast; exact hS1
      exact wuRow_sound hx hix hix2 rs (i + 1) C1 S1 hC1' hS1' hrest

lemma wuRow_length (ix ix2 : Iz) : ∀ (row : List (Iz × Iz)) (i : ℕ) (C0 S0 : Iz),
    (wuRow 64 ix ix2 i (C0, S0) row).length = row.length
  | [], _, _, _ => rfl
  | (C1, S1) :: rs, i, C0, S0 => by
    simp only [wuRow, List.length_cons, wuRow_length ix ix2 rs (i + 1) C1 S1]

lemma sumZ_wP (ξ : ℝ) : ∀ (c : List ℤ) (i : ℕ), wsum ξ 64 i c = sumZ (wP ξ) i c / D
  | [], i => by simp [wsum, sumZ]
  | l :: ls, i => by
    simp only [wsum, sumZ]
    rw [sumZ_wP ξ ls (i + 1)]
    unfold wP vz
    push_cast
    ring

lemma sumL_eq : ∀ c : List ℤ, sumL c = c.sum
  | [] => rfl
  | l :: ls => by rw [List.sum_cons, ← sumL_eq ls]; rfl

lemma absL_nonneg : ∀ l : List ℤ, 0 ≤ absL l
  | [] => le_refl 0
  | x :: xs => by
    show 0 ≤ |x| + absL xs
    exact add_nonneg (abs_nonneg x) (absL_nonneg xs)

lemma absL_diffs : ∀ c : List ℤ, absL (diffs c) = tvL c + |c.getLastD 0|
  | [] => by simp [absL, diffs, tvL]
  | [l] => by simp [absL, diffs, tvL]
  | l :: l' :: ls => by
    have ih := absL_diffs (l' :: ls)
    have e : (l :: l' :: ls).getLastD 0 = (l' :: ls).getLastD 0 := by simp [List.getLastD_cons]
    show |l - l'| + absL (diffs (l' :: ls)) = (|l' - l| + tvL (l' :: ls)) + |(l :: l' :: ls).getLastD 0|
    rw [ih, e, abs_sub_comm l l']
    ring

lemma sumWU_sound {x : ℝ} : ∀ (c : List ℤ) (wu : List (Iz × Iz)) (i : ℕ), wuGood x i wu → c.length ≤ wu.length →
    ∀ P Q L, sumWU c wu i = (P, Q, L) → P.mem (sumZ (wP x) i c) ∧ Q.mem (sumZ (uP x) i c) ∧ L = s3L i c
  | [], wu, i, _, _, P, Q, L, h => by
    have h' : (Iz.pt 0, Iz.pt 0, (0 : ℤ)) = (P, Q, L) := by
      rw [← h]; cases wu <;> rfl
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    exact ⟨mem_zero, mem_zero, rfl⟩
  | l :: ls, [], i, _, hlen, _, _, _, _ => by simp at hlen
  | l :: ls, (W, U) :: ws, i, hg, hlen, P, Q, L, h => by
    obtain ⟨hW, hU, hg'⟩ := hg
    rcases hs : sumWU ls ws (i + 1) with ⟨P', Q', L'⟩
    obtain ⟨ih1, ih2, ih3⟩ := sumWU_sound ls ws (i + 1) hg' (by simp at hlen; omega) P' Q' L' hs
    have h' : ((smul l W).add P', (smul l U).add Q', |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L') = (P, Q, L) := by
      rw [← h]; simp only [sumWU, hs]
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    refine ⟨mem_add (mem_smul hW) ih1, mem_add (mem_smul hU) ih2, ?_⟩
    rw [ih3]; rfl

lemma sumZ_step (x d : ℝ) : ∀ (c : List ℤ) (i : ℕ),
    sumZ (wP x) i c + d * sumZ (uP x) i c - d ^ 2 / 2 * ((s3L i c : ℝ) / (3 * 64 ^ 3)) ≤ sumZ (wP (x + d)) i c
  | [], i => by simp [sumZ, s3L]
  | l :: ls, i => by
    have ih := sumZ_step x d ls (i + 1)
    have hp := piece_step x d ((i : ℝ) / 64) (((i : ℝ) + 1) / 64) (by linarith)
    have e3 : ((s3L i (l :: ls) : ℤ) : ℝ) / (3 * 64 ^ 3) =
        |(l : ℝ)| * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3) + (s3L (i + 1) ls : ℝ) / (3 * 64 ^ 3) := by
      simp only [s3L]; push_cast; ring
    rw [e3]
    simp only [sumZ]
    have key : (l : ℝ) * (wP x i + d * uP x i) - |(l : ℝ)| * (d ^ 2 / 2 * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3))
        ≤ (l : ℝ) * wP (x + d) i := by
      have h1 : |(l : ℝ) * (wP (x + d) i - (wP x i + d * uP x i))| ≤
          |(l : ℝ)| * (d ^ 2 / 2 * (((((i : ℝ) + 1) / 64) ^ 3 - ((i : ℝ) / 64) ^ 3) / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le ((l : ℝ) * (wP (x + d) i - (wP x i + d * uP x i)))
      linarith
    linarith

theorem vec_pos (c : List ℤ) (G : ℕ) (htail : vecTail 64 G c = true)
    (hcen : ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      c.length ≤ wu.length ∧ vecOK 64 c wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → 0 ≤ sumZ (wP ξ) 0 c := by
  intro ξ hξ
  have hξ0 : 0 < ξ := by linarith
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · -- TAIL: Abel summation, total variation
    have hw := sumZ_wP ξ c 0
    rw [eq_div_iff hD0] at hw
    rw [← hw]
    refine mul_nonneg ?_ hD.le
    unfold vecTail at htail
    simp only [decide_eq_true_eq] at htail
    rw [← absL_diffs, ← sumL_eq] at htail
    push_cast at htail
    have hA0 := absL_nonneg (diffs c)
    have hS : 0 < sumL c := by
      by_contra hneg
      push_neg at hneg
      have h6 : (0 : ℤ) ≤ 6 + (G : ℤ) := by positivity
      have := mul_le_mul_of_nonneg_left hneg h6
      linarith
    have htail' : (2 * 64 * absL (diffs c) : ℝ) ≤ (sumL c : ℝ) * (6 + (G : ℝ)) := by
      have : 2 * 64 * absL (diffs c) ≤ sumL c * (6 + (G : ℤ)) := by linarith
      exact_mod_cast this
    have hsumpos : (0 : ℝ) < sumL c := by exact_mod_cast hS
    rw [wsum_closed ξ hξ0.ne' c 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) c]
    have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _) (diffs c) 1
    have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs c) / D / ξ ≤
        (absL (diffs c) : ℝ) / D / ξ := by
      apply div_le_div_of_nonneg_right _ hξ0.le
      exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
    have key : (absL (diffs c) : ℝ) * 64 ≤ (sumL c : ℝ) * ξ := by
      nlinarith [mul_le_mul_of_nonneg_left (show (6 + (G : ℝ)) ≤ 2 * ξ by linarith) hsumpos.le]
    have h2 : (absL (diffs c) : ℝ) / D / ξ ≤ vz (sumL c) / 64 := by
      unfold vz
      rw [div_div, div_div, div_le_div_iff₀ (mul_pos hD hξ0) (mul_pos hD (by norm_num))]
      nlinarith [mul_le_mul_of_nonneg_right key hD.le]
    linarith
  · -- CENTRE cell [x − 1/4, x + 1/4], second-order step
    set g := ⌊2 * ξ - 6⌋₊ with hg
    have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
    have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgG : g < G := by
      have : 2 * ξ - 6 < (G : ℝ) := by linarith
      exact (Nat.floor_lt h2ξ).2 this
    obtain ⟨wu, hwu, hlen, hok⟩ := hcen g hgG
    have hxg : (((13 + 2 * g : ℕ) : ℝ) / 4) = (13 + 2 * (g : ℝ)) / 4 := by push_cast; ring
    set x : ℝ := ((13 + 2 * g : ℕ) : ℝ) / 4 with hxdef
    have hd : |ξ - x| ≤ 1 / 4 := by rw [abs_le, hxg]; constructor <;> linarith
    unfold vecOK at hok
    rcases hs : sumWU c wu 0 with ⟨P, Q, L⟩
    obtain ⟨hP, hQ, hL⟩ := sumWU_sound c wu 0 hwu hlen P Q L hs
    rw [hs] at hok
    simp only [decide_eq_true_eq] at hok
    push_cast at hok
    have hint : (0 : ℝ) < 96 * 64 ^ 3 * (P.lo : ℝ) - 24 * 64 ^ 3 * (Q.absUp : ℝ) - (D : ℝ) * (L : ℝ) := by
      exact_mod_cast hok
    have e1 : vz P.lo * D = P.lo := div_mul_cancel₀ _ hD0
    have e2 : vz Q.absUp * D = Q.absUp := div_mul_cancel₀ _ hD0
    have hX : 0 < (D : ℝ) * (96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ)) := by
      have e : (D : ℝ) * (96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ)) =
          96 * 64 ^ 3 * (vz P.lo * D) - 24 * 64 ^ 3 * (vz Q.absUp * D) - (D : ℝ) * (L : ℝ) := by ring
      rw [e, e1, e2]; exact hint
    have hint' : 0 < 96 * 64 ^ 3 * vz P.lo - 24 * 64 ^ 3 * vz Q.absUp - (L : ℝ) := by
      by_contra hneg
      push_neg at hneg
      have := mul_le_mul_of_nonneg_left hneg hD.le
      linarith
    have hSW : vz P.lo ≤ sumZ (wP x) 0 c := hP.1
    have hSU := abs_le_absUp hQ
    rw [hL] at hint'
    have hs3 : (0 : ℝ) ≤ (s3L 0 c : ℝ) := by exact_mod_cast s3L_nonneg 0 c
    have hstep := sumZ_step x (ξ - x) c 0
    rw [show x + (ξ - x) = ξ by ring] at hstep
    have hdu : -(vz Q.absUp / 4) ≤ (ξ - x) * sumZ (uP x) 0 c := by
      have h3 : |(ξ - x) * sumZ (uP x) 0 c| ≤ 1 / 4 * vz Q.absUp := by
        rw [abs_mul]; exact mul_le_mul hd hSU (abs_nonneg _) (by norm_num)
      linarith [neg_abs_le ((ξ - x) * sumZ (uP x) 0 c)]
    have hdd : (ξ - x) ^ 2 ≤ 1 / 16 := by
      have := sq_abs (ξ - x); nlinarith [abs_nonneg (ξ - x)]
    have h16 : (ξ - x) ^ 2 * (s3L 0 c : ℝ) ≤ 1 / 16 * (s3L 0 c : ℝ) := mul_le_mul_of_nonneg_right hdd hs3
    have hstep' : sumZ (wP x) 0 c + (ξ - x) * sumZ (uP x) 0 c - (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3)
        ≤ sumZ (wP ξ) 0 c := by
      have e : (ξ - x) ^ 2 / 2 * ((s3L 0 c : ℝ) / (3 * 64 ^ 3)) = (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3) := by ring
      rw [← e]; exact hstep
    linarith

lemma gprof_eq (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    WDG234LC.gprof m a t = ggf a (1 / (m : ℝ)) t := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : 0 < a * a + t * t := by nlinarith [mul_pos ha ha, mul_self_nonneg t]
  have hii : (Real.sqrt (a * a + t * t))⁻¹ * (Real.sqrt (a * a + t * t))⁻¹ = (a * a + t * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hu.le]
  unfold WDG234LC.gprof ggf nnf qf iR Rr cc
  rw [hii]
  simp only [sq]
  field_simp
  try ring

lemma nnf_nonneg (a : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ nnf a t := by
  unfold nnf cc Rr
  exact sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith))

lemma qf_nonneg {a e : ℝ} (he : 0 ≤ e) (t : ℝ) : 0 ≤ qf a e t := by
  unfold qf
  have : 0 ≤ e * (a * a) * (iR a t * iR a t) * (1 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg he (mul_self_nonneg a)) (mul_self_nonneg _)) (by norm_num)
  linarith

lemma g1f_nonpos {a : ℝ} (ha : 0 < a) {e : ℝ} (he : 0 ≤ e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : g1f a e t ≤ 0 := by
  have hiR : 0 < iR a t := inv_pos.2 (Rr_pos ha t)
  have hn := nnf_nonneg a ht0 ht1
  have hq := qf_nonneg (a := a) he t
  have hn1 : n1f a t ≤ 0 := by
    unfold n1f; have := mul_nonneg ht0 hiR.le; linarith
  have hq1 : q1f a e t ≤ 0 := by
    unfold q1f
    have : 0 ≤ (e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)) :=
      mul_nonneg (mul_nonneg (mul_nonneg he (mul_self_nonneg a)) ht0)
        (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    linarith
  unfold g1f
  nlinarith [mul_nonneg (neg_nonneg.2 hn1) hq, mul_nonneg hn (neg_nonneg.2 hq1)]

def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
      Real.cos (ξ * t)

theorem lemmaC_of_hub (m : ℕ) (hm : 0 < m) (a ξ : ℝ) (ha : 0 < a) (h : HubCos m a (WDG234LC.gprof m a 0) ξ) :
    WDG234LC.LemmaCcos m a ξ := by
  unfold HubCos at h
  unfold WDG234LC.LemmaCcos
  have e : ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ WDG234LC.gprof m a 0 then WDG234LC.gprof m a t ^ 2 / 2
        else WDG234LC.gprof m a 0 * WDG234LC.gprof m a t - WDG234LC.gprof m a 0 ^ 2 / 2) * Real.cos (ξ * t) =
      ∫ t in (0 : ℝ)..1, (1 / 2) * (WDG234LC.Fprof m a t * Real.cos (ξ * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hle := (WDG234LC.gprof_anti hm ha le_rfl ht.1 ht.2).2
    simp only [if_pos hle, WDG234LC.Fprof]
    ring
  rw [e, intervalIntegral.integral_const_mul] at h
  linarith

lemma ixIv_mem (g : ℕ) : (ixIv g).mem ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹) := by
  have hq : (0 : ℤ) < 13 + 2 * (g : ℤ) := by positivity
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  have hq0 : (13 + 2 * (g : ℝ)) ≠ 0 := by positivity
  have e : (((4 * D : ℤ)) : ℝ) / (((13 + 2 * (g : ℤ) : ℤ) : ℝ) * D) = ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹) := by
    push_cast; field_simp
    try ring
  unfold ixIv Iz.mem
  exact ⟨by rw [← e]; exact ediv_le _ _ hq, by rw [← e]; exact le_cdiv _ _ hq⟩

lemma ix2Iv_mem (g : ℕ) : (ix2Iv g).mem ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹ ^ 2) := by
  have hq : (0 : ℤ) < (13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ)) := by positivity
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  have hq0 : (13 + 2 * (g : ℝ)) ≠ 0 := by positivity
  have e : (((16 * D : ℤ)) : ℝ) / ((((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ)) : ℤ) : ℝ) * D) =
      ((((13 + 2 * g : ℕ) : ℝ) / 4)⁻¹ ^ 2) := by
    push_cast; field_simp
    try ring
  unfold ix2Iv Iz.mem
  exact ⟨by rw [← e]; exact ediv_le _ _ hq, by rw [← e]; exact le_cdiv _ _ hq⟩

lemma bandCentres2_sound (cells : List BCell2) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → bandCentres2 64 2 cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * (g + j) : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        wuCells2 64 (g + j) cells wu = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [bandCentres2, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · simp only [Nat.add_zero]
      have hx : (0 : ℝ) < ((13 + 2 * g : ℕ) : ℝ) / 4 := by positivity
      have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
      have hc' := hc
      have hs' := hs
      rw [ex] at hc' hs'
      have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_one
      have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_zero
      obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
      have h0c' : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_one
      have h0s' : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_zero
      refine ⟨wuRow 64 (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s 64 (Iz.c 1) (Iz.pt 0)), ?_, ?_, h1⟩
      · exact wuRow_sound hx (ixIv_mem g) (ix2Iv_mem g) _ 0 _ _ h0c' h0s' hrow
      · rw [wuRow_length, hlen]
    · have hr := rot_sound hc hs hz1 hz2
      have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
      rw [e] at hr
      rcases hrr : rot c s zc zs with ⟨c', s'⟩
      rw [hrr] at hr h2
      simp only at h2
      have ih := bandCentres2_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma range_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List BCell2) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => bandCentres2 64 2 cells zc zs k g0 c s) = true) :
    ∀ g, g0 ≤ g → g < g0 + k → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g cells wu = true := by
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 (13 + 2 * g0)
  rw [show (((13 + 2 * g0 : ℕ) : ℝ)) * (1 / 256) = ((13 + 2 * g0 : ℕ) : ℝ) / 256 by ring] at h13
  rcases hrz : rot z0c z0s z0c z0s with ⟨zc, zs⟩
  rcases hzp : zpow z0c z0s (13 + 2 * g0) with ⟨c0, s0⟩
  rw [hrz] at hz
  rw [hzp] at h13
  rw [hrz, hzp] at h
  simp only at h
  intro g hg1 hg2
  obtain ⟨wu, hw1, hw2, hw3⟩ := bandCentres2_sound cells zc zs hz.1 hz.2 k g0 c0 s0 h13.1 h13.2 h (g - g0) (by omega)
  rw [show g0 + (g - g0) = g by omega] at hw1 hw3
  exact ⟨wu, hw1, hw2, hw3⟩

end WDG234HQ

namespace WDB234SI

open Real

noncomputable def nn (a t : ℝ) : ℝ := Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)
noncomputable def kplus (x : ℝ) : ℝ := x + 2 - Real.sqrt (x ^ 2 + 4)
noncomputable def wpc (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))

structure CellR where
  a1 : ℝ
  a2 : ℝ
  T1 : ℝ
  T2 : ℝ
  eb : ℝ          -- ε̄
  er : ℝ          -- ≥ sup ε/a on the cell
  c : ℕ → ℝ       -- step coefficients c_i, i < 64
  Aq : ℝ          -- ≥ q̄ (1 + ε̄/2)
  Mb : ℝ          -- ≥ cap mass bound
  Kc : ℝ          -- ≥ dipole constant

noncomputable def qbar (C : CellR) : ℝ := 1 + C.eb / 2 * (C.a2 ^ 2 / (C.a2 ^ 2 + C.T1 ^ 2))

noncomputable def gainR (C : CellR) (i : ℕ) : ℝ :=
  max 0 (1 - (1 + C.eb / 2) * nn C.a1 ((i : ℝ) / 64) / nn C.a2 C.T2) * (1 - ((i : ℝ) + 1) / 64) *
    (C.a1 ^ 2 / Real.sqrt (C.a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3)

noncomputable def pc (C : CellR) (i : ℕ) : ℝ :=
  let tl : ℝ := (i : ℝ) / 64
  let tr : ℝ := ((i : ℝ) + 1) / 64
  2 * (30 / 31) * (tl / Real.sqrt (C.a2 ^ 2 + tl ^ 2)) * min 1 (nn C.a2 tr / nn C.a1 C.T1) +
    (if C.T2 ≤ tl then (1 - tr) * (tl ^ 2 / (C.a2 ^ 2 + tl ^ 2)) / nn C.a1 C.T1 + (if C.T2 < 1 then gainR C i else 0) else 0)

noncomputable def dxPiece (C : CellR) : ℝ :=
  2 / 64 * ∑ i ∈ Finset.range 64,
    (qbar C * nn C.a1 0 - min 1 (nn C.a2 (((i : ℝ) + 1) / 64) / nn C.a1 C.T1) * (1 - ((i : ℝ) + 1) / 64) * nn C.a2 (((i : ℝ) + 1) / 64)) *
    (2 * C.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - C.a1 ^ 2) / (C.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)

noncomputable def dxScal (C : CellR) : ℝ := 9 / 4 * (qbar C * (1 + Real.sqrt (1 + C.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * C.er)

def CellOK (C : CellR) : Prop :=
  0 ≤ C.a1 ∧ C.a1 ≤ C.a2 ∧ C.a2 ≤ 1 / 2 ∧ 0 ≤ C.T1 ∧ C.T1 < 1 ∧ C.T1 ≤ C.T2 ∧ C.T2 ≤ 1 ∧
  -- ε̄ and sup ε/a (the outer regime 208 ≤ 2025 a⁴ m³ and m ≥ 30 then give 1/m ≤ ε̄ and (1/m)/a ≤ er; wDB's eps_le)
  0 ≤ C.eb ∧ (1 / 30 ≤ C.eb ∨ 2025 * C.a2 ^ 4 ≤ 208 * C.eb ^ 3) ∧
  0 ≤ C.er ∧ (2025 * C.a2 ≤ 208 * C.er ^ 3 ∨ (0 < C.a1 ∧ 1 ≤ 30 * C.a1 * C.er)) ∧
  -- step coefficients
  (∀ i, i < 64 → 0 ≤ C.c i ∧ C.c i ≤ pc C i) ∧
  -- constants
  qbar C * (1 + C.eb / 2) ≤ C.Aq ∧
  1 / Real.sqrt (1 + C.a1 ^ 2) - 30 / 31 * (C.a1 - C.a1 ^ 2) + C.a2 ^ 2 / 1860 ≤ C.Mb ∧
  C.eb / 2 * (qbar C * nn C.a1 0 * (5 / 1000 + 4 * C.a2 ^ 2) + (if 0 < C.a1 then min (dxScal C) (dxPiece C) else dxScal C)) ≤ C.Kc ∧
  -- *** the CHECK (O6 with the second-order ξ-step + O7 rows/dot products): for every ξ ≥ 3
  ∀ ξ : ℝ, 3 ≤ ξ → C.Aq * min C.Mb (kplus (C.a2 * ξ)) + C.Kc ≤ ∑ i ∈ Finset.range 64, C.c i * wpc ξ i

def CellsCover (lo hi : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → lo ≤ a → a ≤ hi → ∀ T : ℝ, 0 ≤ T → T < 1 →
    ∃ C : CellR, C.a1 ≤ a ∧ a ≤ C.a2 ∧ C.T1 ≤ T ∧ T ≤ C.T2 ∧ CellOK C

def CellsCover0 (lo hi : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → lo ≤ a → a ≤ hi → ∃ C : CellR, C.a1 ≤ a ∧ a ≤ C.a2 ∧ C.T1 = 0 ∧ C.T2 = 0 ∧ CellOK C

end WDB234SI

namespace WDG234SK
open WDJ234 WDG234HQ

def offOK (K : ℤ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (384 * 64 ^ 3 * K ≤ 384 * 64 ^ 3 * P.lo - 96 * 64 ^ 3 * Q.absUp - 4 * D * L)

def offTail (G : ℕ) (Kinf : ℤ) (c : List ℤ) : Bool :=
  decide (2 * 64 * (tvL c + |c.getLastD 0|) ≤ (c.sum - 64 * Kinf) * (6 + (G : ℤ)))

lemma off_centre (c : List ℤ) (K : ℤ) (x : ℝ) (wu : List (Iz × Iz)) (hwu : wuGood x 0 wu) (hlen : c.length ≤ wu.length)
    (hok : offOK K c wu = true) (ξ : ℝ) (hd : |ξ - x| ≤ 1 / 4) :
    (K : ℝ) / ((D : ℝ) * D) ≤ sumZ (wP ξ) 0 c / D := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  unfold offOK at hok
  rcases hs : sumWU c wu 0 with ⟨P, Q, L⟩
  obtain ⟨hP, hQ, hL⟩ := sumWU_sound c wu 0 hwu hlen P Q L hs
  rw [hs] at hok
  simp only [decide_eq_true_eq] at hok
  have hint : (384 * 64 ^ 3 * K : ℝ) ≤ 384 * 64 ^ 3 * (P.lo : ℝ) - 96 * 64 ^ 3 * (Q.absUp : ℝ) - (4 : ℝ) * D * (L : ℝ) := by
    exact_mod_cast hok
  have e1 : vz P.lo * D = P.lo := div_mul_cancel₀ _ hD0
  have e2 : vz Q.absUp * D = Q.absUp := div_mul_cancel₀ _ hD0
  have hSW : vz P.lo ≤ sumZ (wP x) 0 c := hP.1
  have hSU := abs_le_absUp hQ
  rw [hL] at hint
  have hs3 : (0 : ℝ) ≤ (s3L 0 c : ℝ) := by exact_mod_cast s3L_nonneg 0 c
  have hstep := sumZ_step x (ξ - x) c 0
  rw [show x + (ξ - x) = ξ by ring] at hstep
  have hdu : -(vz Q.absUp / 4) ≤ (ξ - x) * sumZ (uP x) 0 c := by
    have h3 : |(ξ - x) * sumZ (uP x) 0 c| ≤ 1 / 4 * vz Q.absUp := by
      rw [abs_mul]; exact mul_le_mul hd hSU (abs_nonneg _) (by norm_num)
    linarith [neg_abs_le ((ξ - x) * sumZ (uP x) 0 c)]
  have hdd : (ξ - x) ^ 2 ≤ 1 / 16 := by
    have := sq_abs (ξ - x); nlinarith [abs_nonneg (ξ - x)]
  have h16 : (ξ - x) ^ 2 * (s3L 0 c : ℝ) ≤ 1 / 16 * (s3L 0 c : ℝ) := mul_le_mul_of_nonneg_right hdd hs3
  have hstep' : sumZ (wP x) 0 c + (ξ - x) * sumZ (uP x) 0 c - (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3)
      ≤ sumZ (wP ξ) 0 c := by
    have e : (ξ - x) ^ 2 / 2 * ((s3L 0 c : ℝ) / (3 * 64 ^ 3)) = (ξ - x) ^ 2 * (s3L 0 c : ℝ) / (6 * 64 ^ 3) := by ring
    rw [← e]; exact hstep
  -- K/D ≤ vz P.lo − vz|Q|/4 − L/(96·64³)  (divide the integer check by 384·64³·D)
  have hK : (K : ℝ) / D ≤ vz P.lo - vz Q.absUp / 4 - (s3L 0 c : ℝ) / (96 * 64 ^ 3) := by
    rw [div_le_iff₀ hD]
    have e : (vz P.lo - vz Q.absUp / 4 - (s3L 0 c : ℝ) / (96 * 64 ^ 3)) * D =
        ((384 * 64 ^ 3 * (vz P.lo * D) - 96 * 64 ^ 3 * (vz Q.absUp * D) - 4 * D * (s3L 0 c : ℝ)) / (384 * 64 ^ 3)) := by ring
    rw [e, e1, e2, le_div_iff₀ (by norm_num)]
    linarith
  have hmain : (K : ℝ) / D ≤ sumZ (wP ξ) 0 c := by nlinarith
  rw [show (K : ℝ) / ((D : ℝ) * D) = (K : ℝ) / D / D by rw [div_div]]
  exact div_le_div_of_nonneg_right hmain hD.le

lemma off_tail (c : List ℤ) (G : ℕ) (Kinf : ℤ) (htail : offTail G Kinf c = true) (ξ : ℝ) (hξ : (6 + (G : ℝ)) / 2 ≤ ξ) :
    vz Kinf ≤ sumZ (wP ξ) 0 c / D := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hD
  have hξ0 : 0 < ξ := by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith
  have hw := sumZ_wP ξ c 0
  rw [← hw, wsum_closed ξ hξ0.ne' c 0, abel0 (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (by simp) c]
  unfold offTail at htail
  simp only [decide_eq_true_eq] at htail
  rw [← absL_diffs, ← sumL_eq] at htail
  have hA0 := absL_nonneg (diffs c)
  have htail' : (2 * 64 * absL (diffs c) : ℝ) ≤ ((sumL c : ℝ) - 64 * Kinf) * (6 + (G : ℝ)) := by exact_mod_cast htail
  have hab := sumZ_abs (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) (fun j => Real.abs_sin_le_one _) (diffs c) 1
  have hA0' : (0 : ℝ) ≤ absL (diffs c) := by exact_mod_cast hA0
  have h1 : sumZ (fun j : ℕ => Real.sin (ξ * ((j : ℝ) / 64))) 1 (diffs c) / D / ξ ≤ (absL (diffs c) : ℝ) / D / ξ := by
    apply div_le_div_of_nonneg_right _ hξ0.le
    exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hD.le
  have hG6 : (0 : ℝ) < 6 + (G : ℝ) := by positivity
  have key : (absL (diffs c) : ℝ) * 64 ≤ ((sumL c : ℝ) - 64 * Kinf) * ξ := by
    have hpos : 0 ≤ (sumL c : ℝ) - 64 * Kinf := by
      by_contra hneg; push_neg at hneg
      have := mul_neg_of_neg_of_pos hneg hG6
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (show (6 + (G : ℝ)) ≤ 2 * ξ by linarith) hpos]
  have h2 : (absL (diffs c) : ℝ) / D / ξ ≤ vz (sumL c) / 64 - vz Kinf := by
    unfold vz
    rw [div_div, div_le_iff₀ (mul_pos hD hξ0)]
    have e : ((sumL c : ℝ) / D / 64 - (Kinf : ℝ) / D) * (D * ξ) = ((sumL c : ℝ) - 64 * Kinf) * ξ / 64 := by
      field_simp
    rw [e]; linarith
  linarith

theorem off_check (c : List ℤ) (G : ℕ) (Kg : ℕ → ℤ) (Kinf : ℤ) (K : ℝ → ℝ)
    (hKc : ∀ g : ℕ, g < G → ∀ ξ : ℝ, |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 → K ξ ≤ (Kg g : ℝ) / ((D : ℝ) * D))
    (hKt : ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ vz Kinf)
    (htail : offTail G Kinf c = true)
    (hcen : ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      c.length ≤ wu.length ∧ offOK (Kg g) c wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ sumZ (wP ξ) 0 c / D := by
  intro ξ hξ
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · exact le_trans (hKt ξ hξ) (off_tail c G Kinf htail ξ hT)
  · set g := ⌊2 * ξ - 6⌋₊ with hg
    have h2ξ : 0 ≤ 2 * ξ - 6 := by linarith
    have hgl : (g : ℝ) ≤ 2 * ξ - 6 := Nat.floor_le h2ξ
    have hgu : 2 * ξ - 6 < (g : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgG : g < G := by
      have : 2 * ξ - 6 < (G : ℝ) := by linarith
      exact (Nat.floor_lt h2ξ).2 this
    obtain ⟨wu, hwu, hlen, hok⟩ := hcen g hgG
    have hxg : (((13 + 2 * g : ℕ) : ℝ) / 4) = (13 + 2 * (g : ℝ)) / 4 := by push_cast; ring
    have hd : |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have hd' : |ξ - ((13 + 2 * g : ℕ) : ℝ) / 4| ≤ 1 / 4 := by rw [hxg]; exact hd
    exact le_trans (hKc g hgG ξ hd) (off_centre c (Kg g) _ wu hwu hlen hok ξ hd')

lemma sumZ_getD (f : ℕ → ℝ) : ∀ (l : List ℤ) (j : ℕ), sumZ f j l = ∑ k ∈ Finset.range l.length, ((l.getD k 0 : ℤ) : ℝ) * f (j + k)
  | [], j => by simp [sumZ]
  | x :: xs, j => by
    rw [List.length_cons, Finset.sum_range_succ', sumZ, sumZ_getD f xs (j + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show j + (k + 1) = j + 1 + k by ring]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def cdiv (p q : ℤ) : ℤ := -((-p) / q)
def tD (i : ℕ) : ℤ := (i : ℤ) * (D / 64)

structure ACell where
  a1 : ℤ
  a2 : ℤ
  A : List ℤ
  B : List ℤ
  C : List ℤ
  S2 : List ℤ
  Bhi : List ℤ
  Vlo : List ℤ
  E : ℤ
  R : ℤ
  c2hi : ℤ
  c1lo : ℤ
  c1hi : ℤ
  Mb : ℤ

def listOK (f : ℕ → ℤ → Bool) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, x :: xs => f i x && listOK f (i + 1) xs

def encA (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * x * (a2 * a2 + tD i * tD i) ≤ tD i * tD i * D * D)
def encB (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) &&
    (let u := D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x
     decide (0 ≤ u) && decide (4 * x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ≤ u * u))
def encC (a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * (a2 * a2 + tD i * tD i) ≤ (D - tD (i + 1)) * tD i * tD i)
def encS (a1 a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && (decide (a1 = 0) ||
    decide (2 * a2 * a2 * max 0 (3 * tD (i + 1) * tD (i + 1) - a1 * a1) * D * D * D ≤ x * (a1 * a1 + tD i * tD i) ^ 3))
def encBhi (a1 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 < x) &&
    (let Y := a1 * a1 + tD i * tD i
     let u := D * D + a1 * a1 - x * x - Y
     decide (u ≤ 0) || decide (u * u ≤ 4 * x * x * Y))
def encV (a1 a2 : ℤ) (i : ℕ) (x : ℤ) : Bool :=
  decide (0 ≤ x) && decide (x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ^ 3 ≤ a1 ^ 4 * D ^ 4)

def aEnc (c : ACell) : Bool :=
  decide (0 ≤ c.a1) && decide (0 < c.a2) && decide (c.a1 ≤ c.a2) && decide (2 * c.a2 ≤ D) &&
  decide (c.A.length = 64) && decide (c.B.length = 64) && decide (c.C.length = 64) && decide (c.S2.length = 64) &&
  decide (c.Bhi.length = 64) && decide (c.Vlo.length = 64) &&
  listOK (encA c.a2) 0 c.A && listOK (encB c.a2) 0 c.B && listOK (encC c.a2) 0 c.C && listOK (encS c.a1 c.a2) 0 c.S2 &&
  listOK (encBhi c.a1) 0 c.Bhi && listOK (encV c.a1 c.a2) 0 c.Vlo &&
  decide (0 ≤ c.E) && (decide (D ≤ 30 * c.E) || decide (2025 * c.a2 ^ 4 ≤ 208 * c.E ^ 3 * D)) &&
  decide (0 ≤ c.R) && decide (2025 * c.a2 * D * D ≤ 208 * c.R ^ 3) &&
  decide (0 ≤ c.c2hi) && decide (D * D + c.a2 * c.a2 ≤ c.c2hi * c.c2hi) && decide (0 < c.c1lo) &&
  decide (c.c1lo * c.c1lo ≤ D * D + c.a1 * c.a1) && decide (0 ≤ c.c1hi) && decide (D * D + c.a1 * c.a1 ≤ c.c1hi * c.c1hi) &&
  decide (cdiv (D * D) c.c1lo - (30 * (c.a1 - c.a1 * c.a1 / D)) / 31 + cdiv (c.a2 * c.a2) (1860 * D) + 1 ≤ c.Mb)

structure TCell where
  T1 : ℤ
  T2 : ℤ
  T2i : ℕ
  N1 : ℤ
  N2 : ℤ
  G : ℕ

def nEnc (c : ACell) (t : TCell) : Bool :=
  decide (0 ≤ t.T1) && decide (t.T1 < D) && decide (0 < t.N1) &&
  (let Y := c.a1 * c.a1 + t.T1 * t.T1
   let u := D * D + c.a1 * c.a1 - t.N1 * t.N1 - Y
   decide (u ≤ 0) || decide (u * u ≤ 4 * t.N1 * t.N1 * Y)) &&
  decide (t.T1 ≤ t.T2) && decide (t.T2 ≤ D) && decide (64 * t.T2 ≤ (t.T2i : ℤ) * D) && decide (0 ≤ t.N2) &&
  (decide (t.N2 = 0) ||
    (let Y2 := c.a2 * c.a2 + t.T2 * t.T2
     let u := D * D + c.a2 * c.a2 - Y2 - t.N2 * t.N2
     decide (0 ≤ u) && decide (4 * t.N2 * t.N2 * Y2 ≤ u * u)))

def qbar (c : ACell) (t : TCell) : ℤ := D + cdiv (c.E * c.a2 * c.a2) (2 * (c.a2 * c.a2 + t.T1 * t.T1)) + 1
def aqv (c : ACell) (t : TCell) : ℤ := cdiv (qbar c t * (2 * D + c.E)) (2 * D) + 1

def gain (E N2 bh v : ℤ) (i : ℕ) : ℤ :=
  let f := D - cdiv ((2 * D + E) * bh) (2 * N2)
  if 0 < N2 ∧ 0 < f then ((f * (D - tD (i + 1)) / D) * v) / D else 0
def cterm (E : ℤ) (t : TCell) (i : ℕ) (a b c bh v : ℤ) : ℤ :=
  (60 * a * min D ((b * D) / t.N1)) / (31 * D) + (if t.T2i ≤ i then (c * D) / t.N1 + gain E t.N2 bh v i else 0)
def cvec (E : ℤ) (t : TCell) : ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | i, a :: as, b :: bs, c :: cs, bh :: bhs, v :: vs => cterm E t i a b c bh v :: cvec E t (i + 1) as bs cs bhs vs
  | _, _, _, _, _, _ => []

def xterm (qn N1 : ℤ) (i : ℕ) (b s : ℤ) : ℤ := max 0 (qn - ((min D ((b * D) / N1) * (D - tD (i + 1)) / D) * b) / D + 1) * s
def xups (qn N1 : ℤ) : ℕ → List ℤ → List ℤ → ℤ
  | i, b :: bs, s :: ss => xterm qn N1 i b s + xups qn N1 (i + 1) bs ss
  | _, _, _ => 0

def erat (c : ACell) : ℤ := if c.a1 = 0 then c.R else min c.R (cdiv (D * D) (30 * c.a1))

def kcv (c : ACell) (t : TCell) : ℤ :=
  let qb := qbar c t
  let n0 := c.c1hi - c.a1
  let x1 := cdiv (qb * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1
  let DX := if c.a1 = 0 then cdiv (9 * x1) 4 else min (cdiv (9 * x1) 4) (cdiv (2 * xups (cdiv (qb * n0) D) t.N1 0 c.B c.S2) (64 * D) + 1)
  cdiv (c.E * (cdiv (cdiv (qb * n0) D * (cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D)) D + DX)) (2 * D) + 1

def kinf (c : ACell) (t : TCell) : ℤ := cdiv (aqv c t * c.Mb) D + kcv c t

def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0
def kap (a2 : ℤ) (g : ℕ) : ℤ :=
  let x := cdiv (a2 * (14 + 2 * (g : ℤ))) 4
  x + 2 * D - (sqLo (x * x + 4 * D * D).toNat : ℤ) + 1

def cvOf (c : ACell) (t : TCell) : List ℤ := cvec c.E t 0 c.A c.B c.C c.Bhi c.Vlo

def prep (c : ACell) (t : TCell) : ℕ × ℤ × ℤ × List ℤ := (t.G, aqv c t, kcv c t, cvOf c t)
def prepAll (cells : List (ACell × List TCell)) : List (ACell × List (ℕ × ℤ × ℤ × List ℤ)) :=
  cells.map fun p => (p.1, p.2.map fun t => prep p.1 t)

def cellsAt (g : ℕ) (wu : List (Iz × Iz)) : List (ACell × List (ℕ × ℤ × ℤ × List ℤ)) → Bool
  | [] => true
  | (c, ts) :: rest =>
    (ts.all fun p => decide (p.1 ≤ g) || offOK (p.2.1 * min c.Mb (kap c.a2 g) + p.2.2.1 * D) p.2.2.2 wu) && cellsAt g wu rest

def sCentres (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    cellsAt g (wuRow 64 (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s 64 (Iz.c 1) (Iz.pt 0))) cells &&
    (match rot c s zc zs with
     | (c', s') => sCentres cells zc zs k (g + 1) c' s')

def cellPre (c : ACell) (ts : List TCell) : Bool :=
  aEnc c && ts.all fun t => nEnc c t && decide ((cvOf c t).length = 64) && offTail t.G (kinf c t) (cvOf c t)

def tCover : ℤ → List TCell → Bool
  | _, [] => false
  | p, t :: ts => decide (t.T1 ≤ p) && (decide (D ≤ t.T2) || tCover t.T2 ts)
def aCover : ℤ → ℤ → List (ACell × List TCell) → Bool
  | p, q, [] => decide (q < p)
  | p, q, (c, ts) :: rest => decide (c.a1 ≤ p) && tCover 0 ts && (decide (q ≤ c.a2) || aCover c.a2 q rest)

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma vz_nonneg {x : ℤ} (h : 0 ≤ x) : 0 ≤ vz x := div_nonneg (by exact_mod_cast h) D_pos.le
lemma vz_pos {x : ℤ} (h : 0 < x) : 0 < vz x := div_pos (by exact_mod_cast h) D_pos
lemma vz_tD (i : ℕ) : vz (tD i) = (i : ℝ) / 64 := vz_piece i

lemma le_div_sqrt {y S t : ℝ} (hy : 0 ≤ y) (hS : 0 < S) (ht : 0 ≤ t) (h : y ^ 2 * S ≤ t ^ 2) : y ≤ t / Real.sqrt S := by
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  rw [le_div_iff₀ hs]
  have h1 : (y * Real.sqrt S) ^ 2 ≤ t ^ 2 := by rw [mul_pow, Real.sq_sqrt hS.le]; exact h
  have h2 : 0 ≤ y * Real.sqrt S := mul_nonneg hy hs.le
  nlinarith

lemma le_sqrt_sub {y X Y : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) (hu : 0 ≤ X - Y - y ^ 2) (h : 4 * y ^ 2 * Y ≤ (X - Y - y ^ 2) ^ 2) :
    y ≤ Real.sqrt X - Real.sqrt Y := by
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hs2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have h2 : 2 * y * Real.sqrt Y ≤ X - Y - y ^ 2 := by
    have h3 : (2 * y * Real.sqrt Y) ^ 2 ≤ (X - Y - y ^ 2) ^ 2 := by
      have : (2 * y * Real.sqrt Y) ^ 2 = 4 * y ^ 2 * Real.sqrt Y ^ 2 := by ring
      rw [this, hs2]; exact h
    have h4 : 0 ≤ 2 * y * Real.sqrt Y := by positivity
    nlinarith
  have h5 : (y + Real.sqrt Y) ^ 2 ≤ X := by nlinarith
  have h6 : y + Real.sqrt Y ≤ Real.sqrt X := by
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (by positivity)] at this
  linarith

lemma sqrt_sub_le {y X Y : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) (h : X - y ^ 2 - Y ≤ 0 ∨ (X - y ^ 2 - Y) ^ 2 ≤ 4 * y ^ 2 * Y) :
    Real.sqrt X - Real.sqrt Y ≤ y := by
  have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hs2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have h4 : 0 ≤ 2 * y * Real.sqrt Y := by positivity
  have h2 : X - y ^ 2 - Y ≤ 2 * y * Real.sqrt Y := by
    rcases h with h | h
    · linarith
    · have h3 : (X - y ^ 2 - Y) ^ 2 ≤ (2 * y * Real.sqrt Y) ^ 2 := by
        have : (2 * y * Real.sqrt Y) ^ 2 = 4 * y ^ 2 * Real.sqrt Y ^ 2 := by ring
        rw [this, hs2]; exact h
      nlinarith
  have h5 : X ≤ (y + Real.sqrt Y) ^ 2 := by nlinarith
  have h6 : Real.sqrt X ≤ y + Real.sqrt Y := by
    have := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (by positivity)] at this
  linarith

lemma sqrt_scale (p q : ℝ) : Real.sqrt ((p / D) ^ 2 + (q / D) ^ 2) = Real.sqrt (p ^ 2 + q ^ 2) / D := by
  have hD := D_pos
  rw [show (p / D) ^ 2 + (q / D) ^ 2 = (p ^ 2 + q ^ 2) / (D : ℝ) ^ 2 by rw [div_pow, div_pow, ← add_div],
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]

lemma nn_scale (p q : ℝ) : WDB234SI.nn (p / D) (q / D) = (Real.sqrt ((D : ℝ) ^ 2 + p ^ 2) - Real.sqrt (p ^ 2 + q ^ 2)) / D := by
  have hD := D_pos
  unfold WDB234SI.nn
  rw [sqrt_scale p q, sub_div]
  congr 1
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  rw [show (1 : ℝ) + (p / D) ^ 2 = ((D : ℝ) ^ 2 + p ^ 2) / (D : ℝ) ^ 2 by
      rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)],
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]

lemma tD_nonneg (i : ℕ) : 0 ≤ tD i := by unfold tD; exact mul_nonneg (by positivity) (by norm_num [D])
lemma tD_cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (tD i : ℝ) := by exact_mod_cast tD_nonneg i
lemma tD_div (i : ℕ) : (tD i : ℝ) / D = (i : ℝ) / 64 := vz_tD i
lemma tD1_div (i : ℕ) : (tD (i + 1) : ℝ) / D = ((i : ℝ) + 1) / 64 := by
  have h := vz_tD (i + 1); push_cast at h; exact h

theorem encA_sound {a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encA a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ ((i : ℝ) / 64) / Real.sqrt (vz a2 ^ 2 + ((i : ℝ) / 64) ^ 2) := by
  unfold encA at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hx0 := vz_nonneg h0
  refine ⟨hx0, ?_⟩
  have hR : ((x * x * (a2 * a2 + tD i * tD i) : ℤ) : ℝ) ≤ ((tD i * tD i * D * D : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  have ha' : (0 : ℝ) < a2 := by exact_mod_cast ha
  have hti := tD_cast_nonneg i
  have hS : (0 : ℝ) < (a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  rw [← tD_div i]
  unfold vz
  rw [sqrt_scale, div_div_div_cancel_right₀ hD0]
  apply le_div_sqrt (div_nonneg (by exact_mod_cast h0) hD.le) hS hti
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hD 2)]
  nlinarith [hR]

theorem encB_sound {a2 x : ℤ} {i : ℕ} (h : encB a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ WDB234SI.nn (vz a2) (((i : ℝ) + 1) / 64) := by
  unfold encB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have h1r : ((0 : ℤ) : ℝ) ≤ ((D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h2r : ((4 * x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) : ℤ) : ℝ) ≤
      (((D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x) *
        (D * D + a2 * a2 - (a2 * a2 + tD (i + 1) * tD (i + 1)) - x * x) : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1r h2r
  rw [← tD1_div i]
  unfold vz
  rw [nn_scale]
  apply (le_div_iff₀ hD).2
  rw [div_mul_cancel₀ _ hD0]
  apply le_sqrt_sub (by exact_mod_cast h0) (by positivity)
  · nlinarith [h1r]
  · nlinarith [h2r]

theorem encC_sound {a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encC a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) := by
  unfold encC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have hR : ((x * (a2 * a2 + tD i * tD i) : ℤ) : ℝ) ≤ (((D - tD (i + 1)) * tD i * tD i : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  have ha' : (0 : ℝ) < a2 := by exact_mod_cast ha
  have hS : (0 : ℝ) < (a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  rw [← tD1_div i, ← tD_div i]
  unfold vz
  have e3 : (1 - (tD (i + 1) : ℝ) / D) * (((tD i : ℝ) / D) ^ 2 / (((a2 : ℝ) / D) ^ 2 + ((tD i : ℝ) / D) ^ 2)) =
      ((D : ℝ) - tD (i + 1)) * (tD i : ℝ) ^ 2 / ((a2 : ℝ) ^ 2 + (tD i : ℝ) ^ 2) / D := by
    field_simp
  rw [e3, div_le_div_iff_of_pos_right hD, le_div_iff₀ hS]
  nlinarith [hR]

theorem encBhi_sound {a1 x : ℤ} {i : ℕ} (h : encBhi a1 i x = true) :
    0 < vz x ∧ WDB234SI.nn (vz a1) ((i : ℝ) / 64) ≤ vz x := by
  unfold encBhi at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  refine ⟨vz_pos h0, ?_⟩
  rw [← tD_div i]
  unfold vz
  rw [nn_scale]
  apply div_le_div_of_nonneg_right _ hD.le
  apply sqrt_sub_le (by exact_mod_cast h0.le) (by positivity)
  rcases h1 with h1 | h1
  · left
    have h1r : ((D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; nlinarith [h1r]
  · right
    have h1r : (((D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i)) * (D * D + a1 * a1 - x * x - (a1 * a1 + tD i * tD i)) : ℤ) : ℝ) ≤
        ((4 * x * x * (a1 * a1 + tD i * tD i) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; nlinarith [h1r]

theorem encV_sound {a1 a2 x : ℤ} {i : ℕ} (ha : 0 < a2) (h : encV a1 a2 i x = true) :
    0 ≤ vz x ∧ vz x ≤ vz a1 ^ 2 / Real.sqrt (vz a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3 := by
  unfold encV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  have hR : ((x * x * (a2 * a2 + tD (i + 1) * tD (i + 1)) ^ 3 : ℤ) : ℝ) ≤ ((a1 ^ 4 * D ^ 4 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  rw [← tD1_div i]
  have hS : 0 < vz a2 ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos (vz_pos ha) 2) (sq_nonneg _)
  set S : ℝ := vz a2 ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2 with hSdef
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have hss : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  rw [le_div_iff₀ (pow_pos hs 3)]
  have hx := vz_nonneg h0
  have key : (vz x * Real.sqrt S ^ 3) ^ 2 ≤ (vz a1 ^ 2) ^ 2 := by
    have e2 : (vz x * Real.sqrt S ^ 3) ^ 2 = vz x ^ 2 * (Real.sqrt S ^ 2) ^ 3 := by ring
    rw [e2, hss, hSdef]
    unfold vz
    have e4 : ((x : ℝ) / D) ^ 2 * (((a2 : ℝ) / D) ^ 2 + ((tD (i + 1) : ℝ) / D) ^ 2) ^ 3 =
        (x : ℝ) ^ 2 * ((a2 : ℝ) ^ 2 + (tD (i + 1) : ℝ) ^ 2) ^ 3 / (D : ℝ) ^ 8 := by field_simp
    have e5 : (((a1 : ℝ) / D) ^ 2) ^ 2 = (a1 : ℝ) ^ 4 * (D : ℝ) ^ 4 / (D : ℝ) ^ 8 := by field_simp; try ring
    rw [e4, e5]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hR]
  have h3 : 0 ≤ vz x * Real.sqrt S ^ 3 := by positivity
  nlinarith [key, sq_nonneg (vz a1)]

theorem encS_sound {a1 a2 x : ℤ} {i : ℕ} (ha1 : 0 < a1) (h : encS a1 a2 i x = true) :
    0 ≤ vz x ∧ 2 * vz a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz a1 ^ 2) / (vz a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3 ≤ vz x := by
  unfold encS at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg h0, ?_⟩
  rcases h1 with h1 | h1
  · exact absurd h1 (ne_of_gt ha1)
  have hR : ((2 * a2 * a2 * max 0 (3 * tD (i + 1) * tD (i + 1) - a1 * a1) * D * D * D : ℤ) : ℝ) ≤
      ((x * (a1 * a1 + tD i * tD i) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  rw [← tD1_div i, ← tD_div i]
  unfold vz
  have ha' : (0 : ℝ) < a1 := by exact_mod_cast ha1
  have hS : (0 : ℝ) < (a1 : ℝ) ^ 2 + (tD i : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ha' 2) (sq_nonneg _)
  set M : ℝ := max 0 (3 * (tD (i + 1) : ℝ) * tD (i + 1) - (a1 : ℝ) * a1) with hM
  have em : max 0 (3 * ((tD (i + 1) : ℝ) / D) ^ 2 - ((a1 : ℝ) / D) ^ 2) = M / (D : ℝ) ^ 2 := by
    rw [show 3 * ((tD (i + 1) : ℝ) / D) ^ 2 - ((a1 : ℝ) / D) ^ 2 = (3 * (tD (i + 1) : ℝ) * tD (i + 1) - (a1 : ℝ) * a1) / (D : ℝ) ^ 2 by
      field_simp; try ring]
    rw [hM, ← max_div_div_right (by positivity), zero_div]
  rw [em]
  have e3 : 2 * ((a2 : ℝ) / D) ^ 2 * (M / (D : ℝ) ^ 2) / (((a1 : ℝ) / D) ^ 2 + ((tD i : ℝ) / D) ^ 2) ^ 3 =
      2 * (a2 : ℝ) ^ 2 * M * (D : ℝ) ^ 2 / ((a1 : ℝ) ^ 2 + (tD i : ℝ) ^ 2) ^ 3 := by
    field_simp
  rw [e3, div_le_div_iff₀ (pow_pos hS 3) hD]
  nlinarith [hR]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma listOK_spec (f : ℕ → ℤ → Bool) : ∀ (xs : List ℤ) (i : ℕ), listOK f i xs = true →
    ∀ j, j < xs.length → f (i + j) (xs.getD j 0) = true
  | [], _, _, j, hj => by simp at hj
  | x :: xs, i, h, j, hj => by
    simp only [listOK, Bool.and_eq_true] at h
    rcases j with _ | j
    · rw [Nat.add_zero, List.getD_cons_zero]; exact h.1
    · have := listOK_spec f xs (i + 1) h.2 j (by simp only [List.length_cons] at hj; omega)
      rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact this

lemma cvec_getD (E : ℤ) (t : TCell) : ∀ (n : ℕ) (j : ℕ) (as bs cs bhs vs : List ℤ),
    as.length = n → bs.length = n → cs.length = n → bhs.length = n → vs.length = n →
    (cvec E t j as bs cs bhs vs).length = n ∧
    ∀ k, k < n → (cvec E t j as bs cs bhs vs).getD k 0 =
      cterm E t (j + k) (as.getD k 0) (bs.getD k 0) (cs.getD k 0) (bhs.getD k 0) (vs.getD k 0)
  | 0, j, as, bs, cs, bhs, vs, ha, _, _, _, _ => by
    rw [List.length_eq_zero_iff] at ha; subst ha
    exact ⟨by simp [cvec], fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, j, a :: as, b :: bs, c :: cs, bh :: bhs, v :: vs, ha, hb, hc, hbh, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb hc hbh hv
    obtain ⟨ih1, ih2⟩ := cvec_getD E t n (j + 1) as bs cs bhs vs ha hb hc hbh hv
    refine ⟨by simp [cvec, ih1], fun k hk => ?_⟩
    rcases k with _ | k
    · simp [cvec]
    · simp only [cvec, List.getD_cons_succ]
      rw [ih2 k (by omega), show j + 1 + k = j + (k + 1) by ring]
  | n + 1, _, [], _, _, _, _, ha, _, _, _, _ => by simp at ha
  | n + 1, _, _ :: _, [], _, _, _, _, hb, _, _, _ => by simp at hb
  | n + 1, _, _ :: _, _ :: _, [], _, _, _, _, hc, _, _ => by simp at hc
  | n + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hbh, _ => by simp at hbh
  | n + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hv => by simp at hv

lemma vz_ediv_le (P q : ℤ) (hq : 0 < q) : vz (P / q) ≤ (P : ℝ) / ((q : ℝ) * D) := ediv_le P q hq
lemma le_vz_cdiv (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (cdiv P q) := le_cdiv P q hq

lemma vz_min (u v : ℤ) : vz (min u v) = min (vz u) (vz v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (vz_le h)]
  · rw [min_eq_right h, min_eq_right (vz_le h)]

lemma nn_pos {a T : ℝ} (ha : 0 ≤ a) (hT0 : 0 ≤ T) (hT : T < 1) : 0 < WDB234SI.nn a T := by
  unfold WDB234SI.nn
  have : Real.sqrt (a ^ 2 + T ^ 2) < Real.sqrt (1 + a ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

lemma nn_nonneg {a T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1) : 0 ≤ WDB234SI.nn a T := by
  unfold WDB234SI.nn
  have : Real.sqrt (a ^ 2 + T ^ 2) ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma nn_one (a : ℝ) : WDB234SI.nn a 1 = 0 := by unfold WDB234SI.nn; ring_nf

structure TFacts (c : ACell) (t : TCell) : Prop where
  T1nn : 0 ≤ vz t.T1
  T1lt : vz t.T1 < 1
  T12 : vz t.T1 ≤ vz t.T2
  T2le : vz t.T2 ≤ 1
  T2i : vz t.T2 ≤ (t.T2i : ℝ) / 64
  N1pos : 0 < vz t.N1
  N1up : WDB234SI.nn (vz c.a1) (vz t.T1) ≤ vz t.N1
  N2nn : 0 ≤ vz t.N2
  N2lo : 0 < t.N2 → vz t.N2 ≤ WDB234SI.nn (vz c.a2) (vz t.T2)

theorem nEnc_sound (c : ACell) (t : TCell) (h : nEnc c t = true) : TFacts c t := by
  unfold nEnc at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hT0, hT1⟩, hN1⟩, hN1e⟩, h12⟩, hT2⟩, hT2i⟩, hN2⟩, hN2e⟩ := h
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  refine ⟨vz_nonneg hT0, ?_, vz_le h12, ?_, ?_, vz_pos hN1, ?_, vz_nonneg hN2, ?_⟩
  · unfold vz; rw [div_lt_one hD]; exact_mod_cast hT1
  · have := vz_le hT2; rwa [vz_D] at this
  · have hR : ((64 * t.T2 : ℤ) : ℝ) ≤ (((t.T2i : ℤ) * D : ℤ) : ℝ) := by exact_mod_cast hT2i
    push_cast at hR
    unfold vz
    rw [div_le_div_iff₀ hD (by norm_num)]
    linarith
  · unfold vz
    rw [nn_scale]
    apply div_le_div_of_nonneg_right _ hD.le
    apply sqrt_sub_le (by exact_mod_cast hN1.le) (by positivity)
    rcases hN1e with h1 | h1
    · left
      have h1r : ((D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1) : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1r; nlinarith [h1r]
    · right
      have h1r : (((D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1)) *
          (D * D + c.a1 * c.a1 - t.N1 * t.N1 - (c.a1 * c.a1 + t.T1 * t.T1)) : ℤ) : ℝ) ≤
          ((4 * t.N1 * t.N1 * (c.a1 * c.a1 + t.T1 * t.T1) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r; nlinarith [h1r]
  · intro hpos
    rcases hN2e with h0 | ⟨hu, h2⟩
    · exact absurd h0 (ne_of_gt hpos)
    have hur : ((0 : ℤ) : ℝ) ≤ ((D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2 : ℤ) : ℝ) := by
      exact_mod_cast hu
    have h2r : ((4 * t.N2 * t.N2 * (c.a2 * c.a2 + t.T2 * t.T2) : ℤ) : ℝ) ≤
        (((D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2) *
          (D * D + c.a2 * c.a2 - (c.a2 * c.a2 + t.T2 * t.T2) - t.N2 * t.N2) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at hur h2r
    unfold vz
    rw [nn_scale]
    apply (le_div_iff₀ hD).2
    rw [div_mul_cancel₀ _ hD0]
    apply le_sqrt_sub (by exact_mod_cast hN2) (by positivity)
    · nlinarith [hur]
    · nlinarith [h2r]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

noncomputable def cellR (c : ACell) (t : TCell) : WDB234SI.CellR where
  a1 := vz c.a1
  a2 := vz c.a2
  T1 := vz t.T1
  T2 := vz t.T2
  eb := vz c.E
  er := vz (erat c)
  c := fun i => vz ((cvOf c t).getD i 0)
  Aq := vz (aqv c t)
  Mb := vz c.Mb
  Kc := vz (kcv c t)

lemma vz_ediv_nonneg {P q : ℤ} (hP : 0 ≤ P) (hq : 0 < q) : 0 ≤ vz (P / q) := vz_nonneg (Int.ediv_nonneg hP hq.le)

lemma D_posZ' : (0 : ℤ) < D := D_posZ

lemma vz_mulD_le (P Q : ℤ) : vz ((P * Q) / D) ≤ vz P * vz Q := by
  have h := vz_ediv_le (P * Q) D D_posZ
  have e : ((P * Q : ℤ) : ℝ) / ((D : ℝ) * D) = vz P * vz Q := by unfold vz; push_cast; ring
  rw [e] at h; exact h

lemma vz_tD1_le (i : ℕ) (hi : i < 64) : vz (D - tD (i + 1)) = 1 - ((i : ℝ) + 1) / 64 := by
  rw [vz_sub, vz_D, vz_tD]; push_cast; ring

theorem cterm_sound (c : ACell) (t : TCell) (i : ℕ) (hi : i < 64) (ha2 : 0 < c.a2) (ha1 : 0 ≤ c.a1) (hE : 0 ≤ c.E)
    (tf : TFacts c t) {a b cc bh v : ℤ}
    (hA : encA c.a2 i a = true) (hB : encB c.a2 i b = true) (hC : encC c.a2 i cc = true)
    (hBh : encBhi c.a1 i bh = true) (hV : encV c.a1 c.a2 i v = true) :
    0 ≤ vz (cterm c.E t i a b cc bh v) ∧ vz (cterm c.E t i a b cc bh v) ≤ WDB234SI.pc (cellR c t) i := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hA0, hA1⟩ := encA_sound ha2 hA
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  obtain ⟨hC0, hC1⟩ := encC_sound ha2 hC
  obtain ⟨hBh0, hBh1⟩ := encBhi_sound hBh
  obtain ⟨hV0, hV1⟩ := encV_sound ha2 hV
  have hα1 : 0 ≤ vz c.a1 := vz_nonneg ha1
  have hnn1 : 0 < WDB234SI.nn (vz c.a1) (vz t.T1) := nn_pos hα1 tf.T1nn tf.T1lt
  have hN1 : WDB234SI.nn (vz c.a1) (vz t.T1) ≤ vz t.N1 := tf.N1up
  have hN1p : 0 < t.N1 := by
    have := tf.N1pos; unfold vz at this; exact_mod_cast (div_pos_iff_of_pos_right hD).1 this
  have hi1 : ((i : ℝ) + 1) / 64 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    linarith
  have htr0 : 0 ≤ 1 - ((i : ℝ) + 1) / 64 := by linarith
  have htl0 : (0 : ℝ) ≤ (i : ℝ) / 64 := by positivity
  have htl1 : (i : ℝ) / 64 ≤ 1 := by
    have : (i : ℝ) ≤ 64 := by exact_mod_cast hi.le
    linarith
  -- term 1
  set m : ℤ := min D ((b * D) / t.N1) with hm
  have hbD0 : 0 ≤ (b * D) / t.N1 := Int.ediv_nonneg (mul_nonneg (by
      unfold encB at hB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1) D_posZ.le) hN1p.le
  have hm0 : 0 ≤ m := le_min D_posZ.le hbD0
  have hmR : vz m ≤ min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
    rw [hm, vz_min, vz_D]
    apply min_le_min_left
    have h1 := vz_ediv_le (b * D) t.N1 hN1p
    have e : ((b * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz b / vz t.N1 := by unfold vz; push_cast; field_simp
    rw [e] at h1
    refine le_trans h1 (le_trans (div_le_div_of_nonneg_left hB0 hnn1 hN1) ?_)
    exact div_le_div_of_nonneg_right hB1 hnn1.le
  have ha0 : 0 ≤ a := by unfold encA at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; exact hA.1
  have hT1k0 : 0 ≤ (60 * a * m) / (31 * D) := Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hm0) (by linarith [D_posZ])
  have hT1k : vz ((60 * a * m) / (31 * D)) ≤
      2 * (30 / 31) * ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
    have h1 := vz_ediv_le (60 * a * m) (31 * D) (by linarith [D_posZ])
    have e : ((60 * a * m : ℤ) : ℝ) / (((31 * D : ℤ) : ℝ) * D) = 2 * (30 / 31) * vz a * vz m := by
      unfold vz; push_cast; field_simp; try ring
    rw [e] at h1
    refine le_trans h1 ?_
    have hvm0 : 0 ≤ vz m := vz_nonneg hm0
    have : vz a * vz m ≤ ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) :=
      mul_le_mul hA1 hmR hvm0 (le_trans hA0 hA1)
    nlinarith
  -- term 2 pieces
  have hc0 : 0 ≤ cc := by unfold encC at hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; exact hC.1
  have hC2k0 : 0 ≤ (cc * D) / t.N1 := Int.ediv_nonneg (mul_nonneg hc0 D_posZ.le) hN1p.le
  have hC2k : vz ((cc * D) / t.N1) ≤ (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) /
      WDB234SI.nn (vz c.a1) (vz t.T1) := by
    have h1 := vz_ediv_le (cc * D) t.N1 hN1p
    have e : ((cc * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz cc / vz t.N1 := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans h1 (le_trans (div_le_div_of_nonneg_left hC0 hnn1 hN1) (div_le_div_of_nonneg_right hC1 hnn1.le))
  have hgainR0 : 0 ≤ WDB234SI.gainR (cellR c t) i := by
    unfold WDB234SI.gainR
    apply mul_nonneg (mul_nonneg (le_max_left _ _) htr0)
    exact div_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hv0 : 0 ≤ v := by unfold encV at hV; simp only [Bool.and_eq_true, decide_eq_true_eq] at hV; exact hV.1
  have hgain : 0 ≤ gain c.E t.N2 bh v i ∧
      vz (gain c.E t.N2 bh v i) ≤ (if vz t.T2 < 1 then WDB234SI.gainR (cellR c t) i else 0) := by
    unfold gain
    simp only
    split_ifs with hg hT2
    · obtain ⟨hN2p, hf⟩ := hg
      set f : ℤ := D - cdiv ((2 * D + c.E) * bh) (2 * t.N2) with hfdef
      have htD : 0 ≤ D - tD (i + 1) := by
        have h := vz_tD1_le i hi
        have : 0 ≤ vz (D - tD (i + 1)) := by rw [h]; exact htr0
        unfold vz at this; exact_mod_cast (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by
          exfalso; have := h.2; linarith [D_pos])
      have hF10 : 0 ≤ f * (D - tD (i + 1)) / D := Int.ediv_nonneg (mul_nonneg hf.le htD) D_posZ.le
      refine ⟨Int.ediv_nonneg (mul_nonneg hF10 hv0) D_posZ.le, ?_⟩
      have hF1 : vz (f * (D - tD (i + 1)) / D) ≤ vz f * (1 - ((i : ℝ) + 1) / 64) := by
        have := vz_mulD_le f (D - tD (i + 1)); rwa [vz_tD1_le i hi] at this
      have hG := vz_mulD_le (f * (D - tD (i + 1)) / D) v
      have hN2v : 0 < vz t.N2 := vz_pos hN2p
      have hnn2 : vz t.N2 ≤ WDB234SI.nn (vz c.a2) (vz t.T2) := tf.N2lo hN2p
      have hfR : vz f ≤ 1 - (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2) := by
        have h1 := le_vz_cdiv ((2 * D + c.E) * bh) (2 * t.N2) (by linarith)
        have e : (((2 * D + c.E) * bh : ℤ) : ℝ) / (((2 * t.N2 : ℤ) : ℝ) * D) = (1 + vz c.E / 2) * vz bh / vz t.N2 := by
          unfold vz; push_cast; field_simp; try ring
        rw [e] at h1
        have hnn1t : 0 ≤ WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) := nn_nonneg htl0 htl1
        have hE2 : 0 ≤ 1 + vz c.E / 2 := by have := vz_nonneg hE; linarith
        have h2 : (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2) ≤
            (1 + vz c.E / 2) * vz bh / vz t.N2 := by
          rw [mul_div_assoc, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ hE2
          exact le_trans (div_le_div_of_nonneg_left hnn1t hN2v hnn2) (div_le_div_of_nonneg_right hBh1 hN2v.le)
        have e2 : vz f = 1 - vz (cdiv ((2 * D + c.E) * bh) (2 * t.N2)) := by rw [hfdef, vz_sub, vz_D]
        rw [e2]; linarith
      have hfpos : 0 < vz f := vz_pos hf
      unfold WDB234SI.gainR
      simp only [cellR]
      calc vz ((f * (D - tD (i + 1)) / D * v) / D) ≤ vz (f * (D - tD (i + 1)) / D) * vz v := hG
        _ ≤ (vz f * (1 - ((i : ℝ) + 1) / 64)) * vz v := mul_le_mul_of_nonneg_right hF1 (vz_nonneg hv0)
        _ ≤ (max 0 (1 - (1 + vz c.E / 2) * WDB234SI.nn (vz c.a1) ((i : ℝ) / 64) / WDB234SI.nn (vz c.a2) (vz t.T2)) *
              (1 - ((i : ℝ) + 1) / 64)) * (vz c.a1 ^ 2 / Real.sqrt (vz c.a2 ^ 2 + (((i : ℝ) + 1) / 64) ^ 2) ^ 3) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (le_trans hfR (le_max_right _ _)) htr0) hV1 (vz_nonneg hv0)
          exact mul_nonneg (le_max_left _ _) htr0
    · -- gain branch taken but T2 = 1: impossible
      exfalso
      obtain ⟨hN2p, _⟩ := hg
      have hT2 : vz t.T2 = 1 := le_antisymm tf.T2le (not_lt.1 hT2)
      have := lt_of_lt_of_le (vz_pos hN2p) (tf.N2lo hN2p)
      rw [hT2, nn_one] at this; exact lt_irrefl _ this
    · exact ⟨le_rfl, by simp only [vz, Int.cast_zero, zero_div]; exact hgainR0⟩
    · exact ⟨le_rfl, by simp [vz]⟩
  -- assemble
  set GR : ℝ := (if vz t.T2 < 1 then WDB234SI.gainR (cellR c t) i else 0) with hGR
  set T1r : ℝ := 2 * (30 / 31) * ((i : ℝ) / 64 / Real.sqrt (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) *
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) with hT1r
  set C2r : ℝ := (1 - ((i : ℝ) + 1) / 64) * (((i : ℝ) / 64) ^ 2 / (vz c.a2 ^ 2 + ((i : ℝ) / 64) ^ 2)) /
      WDB234SI.nn (vz c.a1) (vz t.T1) with hC2r
  have hpc : WDB234SI.pc (cellR c t) i = T1r + (if vz t.T2 ≤ (i : ℝ) / 64 then C2r + GR else 0) := rfl
  have hck : cterm c.E t i a b cc bh v = (60 * a * m) / (31 * D) +
      (if t.T2i ≤ i then (cc * D) / t.N1 + gain c.E t.N2 bh v i else 0) := rfl
  have hGR0 : 0 ≤ GR := by rw [hGR]; split_ifs; exacts [hgainR0, le_rfl]
  have hC2r0 : 0 ≤ C2r := div_nonneg (mul_nonneg htr0 (div_nonneg (sq_nonneg _) (by positivity))) hnn1.le
  have hz : vz (0 : ℤ) = 0 := by simp [vz]
  rw [hpc, hck, vz_add]
  have hT1v := vz_nonneg hT1k0
  by_cases hk : t.T2i ≤ i
  · have hr : vz t.T2 ≤ (i : ℝ) / 64 := by
      refine le_trans tf.T2i ?_
      have : (t.T2i : ℝ) ≤ i := by exact_mod_cast hk
      linarith
    rw [if_pos hk, if_pos hr, vz_add]
    have hC2v := vz_nonneg hC2k0
    have hg0 := vz_nonneg hgain.1
    have hg1 := hgain.2
    constructor <;> linarith
  · rw [if_neg hk, hz]
    have hr0 : 0 ≤ (if vz t.T2 ≤ (i : ℝ) / 64 then C2r + GR else 0) := by
      split_ifs; exacts [add_nonneg hC2r0 hGR0, le_rfl]
    constructor <;> linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

structure AFacts (c : ACell) : Prop where
  a1nn : 0 ≤ c.a1
  a2pos : 0 < c.a2
  a12 : c.a1 ≤ c.a2
  a2half : 2 * c.a2 ≤ D
  E0 : 0 ≤ c.E
  Ecase : D ≤ 30 * c.E ∨ 2025 * c.a2 ^ 4 ≤ 208 * c.E ^ 3 * D
  R0 : 0 ≤ c.R
  Rcase : 2025 * c.a2 * D * D ≤ 208 * c.R ^ 3
  c2hi0 : 0 ≤ c.c2hi
  c2hi : D * D + c.a2 * c.a2 ≤ c.c2hi * c.c2hi
  c1lo0 : 0 < c.c1lo
  c1lo : c.c1lo * c.c1lo ≤ D * D + c.a1 * c.a1
  c1hi0 : 0 ≤ c.c1hi
  c1hi : D * D + c.a1 * c.a1 ≤ c.c1hi * c.c1hi
  Mb : cdiv (D * D) c.c1lo - (30 * (c.a1 - c.a1 * c.a1 / D)) / 31 + cdiv (c.a2 * c.a2) (1860 * D) + 1 ≤ c.Mb
  lens : c.A.length = 64 ∧ c.B.length = 64 ∧ c.C.length = 64 ∧ c.S2.length = 64 ∧ c.Bhi.length = 64 ∧ c.Vlo.length = 64
  encs : listOK (encA c.a2) 0 c.A = true ∧ listOK (encB c.a2) 0 c.B = true ∧ listOK (encC c.a2) 0 c.C = true ∧
    listOK (encS c.a1 c.a2) 0 c.S2 = true ∧ listOK (encBhi c.a1) 0 c.Bhi = true ∧ listOK (encV c.a1 c.a2) 0 c.Vlo = true

theorem aEnc_facts (c : ACell) (h : aEnc c = true) : AFacts c := by
  unfold aEnc at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, hE⟩, hEc⟩,
    hR⟩, hRc⟩, hc20⟩, hc2⟩, hc10⟩, hc1⟩, hc1h0⟩, hc1h⟩, hMb⟩ := h
  exact ⟨h1, h2, h3, h4, hE, hEc, hR, hRc, hc20, hc2, hc10, hc1, hc1h0, hc1h, hMb, ⟨l1, l2, l3, l4, l5, l6⟩,
    ⟨e1, e2, e3, e4, e5, e6⟩⟩

lemma vz_one_D : vz 1 = 1 / D := by unfold vz; push_cast; rfl

lemma sqrt1_le {p h : ℤ} (h0 : 0 ≤ h) (hh : D * D + p * p ≤ h * h) : Real.sqrt (1 + vz p ^ 2) ≤ vz h := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hr : ((D * D + p * p : ℤ) : ℝ) ≤ ((h * h : ℤ) : ℝ) := by exact_mod_cast hh
  push_cast at hr
  have e : 1 + vz p ^ 2 = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
    unfold vz; rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)]
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]
  unfold vz
  apply div_le_div_of_nonneg_right _ hD.le
  have h0' : (0 : ℝ) ≤ h := by exact_mod_cast h0
  calc Real.sqrt ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) ≤ Real.sqrt ((h : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr])
    _ = h := Real.sqrt_sq h0'

lemma le_sqrt1 {p l : ℤ} (h0 : 0 < l) (hl : l * l ≤ D * D + p * p) : vz l ≤ Real.sqrt (1 + vz p ^ 2) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hr : ((l * l : ℤ) : ℝ) ≤ ((D * D + p * p : ℤ) : ℝ) := by exact_mod_cast hl
  push_cast at hr
  have e : 1 + vz p ^ 2 = ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) / (D : ℝ) ^ 2 := by
    unfold vz; rw [div_pow, add_div, div_self (pow_ne_zero 2 hD0)]
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hD.le]
  unfold vz
  apply div_le_div_of_nonneg_right _ hD.le
  have h0' : (0 : ℝ) ≤ l := by exact_mod_cast h0.le
  calc (l : ℝ) = Real.sqrt ((l : ℝ) ^ 2) := (Real.sqrt_sq h0').symm
    _ ≤ Real.sqrt ((D : ℝ) ^ 2 + (p : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr])

theorem qbar_le (c : ACell) (t : TCell) (af : AFacts c) (_hT : 0 ≤ vz t.T1) : WDB234SI.qbar (cellR c t) ≤ vz (qbar c t) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  unfold WDB234SI.qbar qbar
  simp only [cellR]
  rw [vz_add, vz_add, vz_D]
  have hq : 0 < 2 * (c.a2 * c.a2 + t.T1 * t.T1) := by
    have := mul_pos af.a2pos af.a2pos; nlinarith [mul_self_nonneg t.T1]
  have h1 := le_vz_cdiv (c.E * c.a2 * c.a2) (2 * (c.a2 * c.a2 + t.T1 * t.T1)) hq
  have e : ((c.E * c.a2 * c.a2 : ℤ) : ℝ) / (((2 * (c.a2 * c.a2 + t.T1 * t.T1) : ℤ) : ℝ) * D) =
      vz c.E / 2 * (vz c.a2 ^ 2 / (vz c.a2 ^ 2 + vz t.T1 ^ 2)) := by
    have ha : (0 : ℝ) < c.a2 := by exact_mod_cast af.a2pos
    have hs : (0 : ℝ) < (c.a2 : ℝ) * c.a2 + (t.T1 : ℝ) * t.T1 := by nlinarith [sq_nonneg (t.T1 : ℝ)]
    unfold vz; push_cast; field_simp; try ring
  rw [e] at h1
  have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  linarith

lemma qbar_nonneg (c : ACell) (t : TCell) (af : AFacts c) : 0 ≤ WDB234SI.qbar (cellR c t) := by
  unfold WDB234SI.qbar; simp only [cellR]
  have h1 := vz_nonneg af.E0
  have h2 : 0 ≤ vz c.a2 ^ 2 / (vz c.a2 ^ 2 + vz t.T1 ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  exact add_nonneg zero_le_one (mul_nonneg (by linarith) h2)

theorem aq_sound (c : ACell) (t : TCell) (af : AFacts c) (hT : 0 ≤ vz t.T1) :
    WDB234SI.qbar (cellR c t) * (1 + (cellR c t).eb / 2) ≤ (cellR c t).Aq := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  change WDB234SI.qbar (cellR c t) * (1 + vz c.E / 2) ≤ vz (aqv c t)
  unfold aqv
  rw [vz_add]
  have h1 := le_vz_cdiv (qbar c t * (2 * D + c.E)) (2 * D) (by linarith [D_posZ])
  have e : ((qbar c t * (2 * D + c.E) : ℤ) : ℝ) / (((2 * D : ℤ) : ℝ) * D) = vz (qbar c t) * (1 + vz c.E / 2) := by
    unfold vz; push_cast; field_simp; try ring
  rw [e] at h1
  have hq := qbar_le c t af hT
  have hq0 := qbar_nonneg c t af
  have hE2 : 0 ≤ 1 + vz c.E / 2 := by have := vz_nonneg af.E0; linarith
  have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  have h3 : WDB234SI.qbar (cellR c t) * (1 + vz c.E / 2) ≤ vz (qbar c t) * (1 + vz c.E / 2) :=
    mul_le_mul_of_nonneg_right hq hE2
  linarith

theorem mb_sound (c : ACell) (t : TCell) (af : AFacts c) :
    1 / Real.sqrt (1 + (cellR c t).a1 ^ 2) - 30 / 31 * ((cellR c t).a1 - (cellR c t).a1 ^ 2) + (cellR c t).a2 ^ 2 / 1860
      ≤ (cellR c t).Mb := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  simp only [cellR]
  have hM := vz_le af.Mb
  rw [vz_add, vz_add, vz_sub] at hM
  -- term 1
  have hs := le_sqrt1 af.c1lo0 af.c1lo
  have hl0 : 0 < vz c.c1lo := vz_pos af.c1lo0
  have t1 : 1 / Real.sqrt (1 + vz c.a1 ^ 2) ≤ vz (cdiv (D * D) c.c1lo) := by
    have h1 := le_vz_cdiv (D * D) c.c1lo af.c1lo0
    have e : ((D * D : ℤ) : ℝ) / ((c.c1lo : ℝ) * D) = 1 / vz c.c1lo := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (one_div_le_one_div_of_le hl0 hs) h1
  -- term 2: ⌊30 (a1 − ⌊a1²/D⌋)/31⌋ ≤ (30/31)(a1 − a1²/D) + 30/31   (scale D)
  have t2 : vz ((30 * (c.a1 - c.a1 * c.a1 / D)) / 31) ≤ 30 / 31 * (vz c.a1 - vz c.a1 ^ 2) + vz 1 := by
    have hf1 : (((30 * (c.a1 - c.a1 * c.a1 / D)) / 31 : ℤ) : ℝ) * 31 ≤ ((30 * (c.a1 - c.a1 * c.a1 / D) : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le _ (by norm_num)
    have hf2 : ((c.a1 * c.a1 : ℤ) : ℝ) < (((c.a1 * c.a1 / D) : ℤ) + 1 : ℝ) * D := by
      exact_mod_cast Int.lt_ediv_add_one_mul_self (c.a1 * c.a1) D_posZ
    push_cast at hf1 hf2
    unfold vz
    rw [div_pow]
    have e : 30 / 31 * ((c.a1 : ℝ) / D - (c.a1 : ℝ) ^ 2 / (D : ℝ) ^ 2) + ((1 : ℤ) : ℝ) / D =
        (30 * ((c.a1 : ℝ) * D - (c.a1 : ℝ) ^ 2) + 31 * D) / (31 * (D : ℝ) ^ 2) := by field_simp; try ring
    rw [e, div_le_div_iff₀ hD (mul_pos (by norm_num) (pow_pos hD 2))]
    nlinarith [hf1, hf2]
  -- term 3
  have t3 : vz c.a2 ^ 2 / 1860 ≤ vz (cdiv (c.a2 * c.a2) (1860 * D)) := by
    have h1 := le_vz_cdiv (c.a2 * c.a2) (1860 * D) (by linarith [D_posZ])
    have e : ((c.a2 * c.a2 : ℤ) : ℝ) / (((1860 * D : ℤ) : ℝ) * D) = vz c.a2 ^ 2 / 1860 := by
      unfold vz; push_cast; field_simp; try ring
    rwa [e] at h1
  linarith

theorem eps_sound (c : ACell) (t : TCell) (af : AFacts c) :
    0 ≤ (cellR c t).eb ∧ (1 / 30 ≤ (cellR c t).eb ∨ 2025 * (cellR c t).a2 ^ 4 ≤ 208 * (cellR c t).eb ^ 3) ∧
    0 ≤ (cellR c t).er ∧ (2025 * (cellR c t).a2 ≤ 208 * (cellR c t).er ^ 3 ∨ (0 < (cellR c t).a1 ∧ 1 ≤ 30 * (cellR c t).a1 * (cellR c t).er)) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  simp only [cellR]
  refine ⟨vz_nonneg af.E0, ?_, ?_, ?_⟩
  · rcases af.Ecase with h | h
    · left
      have hr : ((D : ℤ) : ℝ) ≤ ((30 * c.E : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hr
      unfold vz; rw [le_div_iff₀ hD]; linarith
    · right
      have hr : ((2025 * c.a2 ^ 4 : ℤ) : ℝ) ≤ ((208 * c.E ^ 3 * D : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at hr
      unfold vz
      rw [div_pow, div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (pow_pos hD 4) (pow_pos hD 3)]
      nlinarith [hr, pow_pos hD 3]
  · unfold erat; split_ifs
    · exact vz_nonneg af.R0
    · rename_i ha
      have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
      have hq : (0 : ℤ) < 30 * c.a1 := by linarith
      rw [vz_min]
      refine le_min (vz_nonneg af.R0) (le_trans ?_ (le_vz_cdiv (D * D) (30 * c.a1) hq))
      exact div_nonneg (by push_cast; exact mul_self_nonneg _) (mul_nonneg (by exact_mod_cast hq.le) D_pos.le)
  · have hRr : 2025 * vz c.a2 ≤ 208 * vz c.R ^ 3 := by
      have hr : ((2025 * c.a2 * D * D : ℤ) : ℝ) ≤ ((208 * c.R ^ 3 : ℤ) : ℝ) := by exact_mod_cast af.Rcase
      push_cast at hr
      unfold vz
      rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hD (pow_pos hD 3)]
      nlinarith [hr]
    unfold erat; split_ifs with ha
    · left; exact hRr
    · rw [vz_min]
      rcases le_total c.R (cdiv (D * D) (30 * c.a1)) with hm | hm
      · left; rw [min_eq_left (vz_le hm)]; exact hRr
      · right
        have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
        refine ⟨vz_pos ha1, ?_⟩
        rw [min_eq_right (vz_le hm)]
        have h1 := le_vz_cdiv (D * D) (30 * c.a1) (by linarith [ha1])
        have e : ((D * D : ℤ) : ℝ) / (((30 * c.a1 : ℤ) : ℝ) * D) = 1 / (30 * vz c.a1) := by
          unfold vz; push_cast; field_simp
        rw [e] at h1
        have h30 : 0 < 30 * vz c.a1 := by have := vz_pos ha1; linarith
        calc (1 : ℝ) = 30 * vz c.a1 * (1 / (30 * vz c.a1)) := (mul_one_div_cancel h30.ne').symm
          _ ≤ 30 * vz c.a1 * vz (cdiv (D * D) (30 * c.a1)) := mul_le_mul_of_nonneg_left h1 h30.le

lemma kplus_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : WDB234SI.kplus x ≤ WDB234SI.kplus y := by
  unfold WDB234SI.kplus
  have hs0 : 0 ≤ Real.sqrt (x ^ 2 + 4) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hxs : x ≤ Real.sqrt (x ^ 2 + 4) := by
    have := Real.abs_le_sqrt (show x ^ 2 ≤ x ^ 2 + 4 by linarith)
    exact le_trans (le_abs_self x) this
  have h : y ^ 2 + 4 ≤ (Real.sqrt (x ^ 2 + 4) + (y - x)) ^ 2 := by nlinarith
  have h2 : Real.sqrt (y ^ 2 + 4) ≤ Real.sqrt (x ^ 2 + 4) + (y - x) := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by linarith)] at this
  linarith

lemma sqLo_sq (n : ℕ) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp

lemma sqLo_le_sqrt (n : ℕ) : (sqLo n : ℝ) ≤ Real.sqrt n := by
  have h : ((sqLo n * sqLo n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast sqLo_sq n
  push_cast at h
  calc (sqLo n : ℝ) = Real.sqrt ((sqLo n : ℝ) * sqLo n) := (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h

theorem kap_spec {a2 : ℤ} (ha : 0 < a2) (g : ℕ) :
    WDB234SI.kplus (vz a2 * ((14 + 2 * (g : ℝ)) / 4)) ≤ vz (kap a2 g) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  set x : ℤ := cdiv (a2 * (14 + 2 * (g : ℤ))) 4 with hxdef
  have hxR : vz a2 * ((14 + 2 * (g : ℝ)) / 4) ≤ vz x := by
    have h1 := le_vz_cdiv (a2 * (14 + 2 * (g : ℤ))) 4 (by norm_num)
    have e : ((a2 * (14 + 2 * (g : ℤ)) : ℤ) : ℝ) / (((4 : ℤ) : ℝ) * D) = vz a2 * ((14 + 2 * (g : ℝ)) / 4) := by
      unfold vz; push_cast; field_simp
    rw [e] at h1; exact h1
  have ha0 : 0 ≤ vz a2 := vz_nonneg ha.le
  have harg0 : 0 ≤ vz a2 * ((14 + 2 * (g : ℝ)) / 4) := mul_nonneg ha0 (by positivity)
  refine le_trans (kplus_mono harg0 hxR) ?_
  have hx0 : (0 : ℝ) ≤ x := by
    have := le_trans harg0 hxR; unfold vz at this; exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
  set n : ℤ := x * x + 4 * D * D with hn
  have hn0 : 0 ≤ n := by nlinarith [mul_self_nonneg x, mul_self_nonneg D]
  have hnR : ((n.toNat : ℕ) : ℝ) = (x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2 := by
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    have h2 : (((n.toNat : ℕ) : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by rw [this]
    rw [Int.cast_natCast] at h2
    rw [h2, hn]; push_cast; ring
  have hsq := sqLo_le_sqrt n.toNat
  rw [hnR] at hsq
  have hs : Real.sqrt ((x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2) = (D : ℝ) * Real.sqrt (vz x ^ 2 + 4) := by
    rw [show (x : ℝ) ^ 2 + 4 * (D : ℝ) ^ 2 = (D : ℝ) ^ 2 * (vz x ^ 2 + 4) by unfold vz; field_simp; try ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  rw [hs] at hsq
  have hk : vz (kap a2 g) = ((x : ℝ) + 2 * D - (sqLo n.toNat : ℝ) + 1) / D := by
    unfold vz kap; push_cast; rfl
  rw [hk]
  unfold WDB234SI.kplus
  rw [le_div_iff₀ hD]
  have e2 : vz x * D = x := by unfold vz; field_simp
  nlinarith [hsq, e2]

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma mfac_sound (c : ACell) (t : TCell) (tf : TFacts c t) (ha1 : 0 ≤ c.a1) {b : ℤ} {i : ℕ} (hB : encB c.a2 i b = true) :
    0 ≤ vz (min D ((b * D) / t.N1)) ∧
    vz (min D ((b * D) / t.N1)) ≤ min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  have hnn1 : 0 < WDB234SI.nn (vz c.a1) (vz t.T1) := nn_pos (vz_nonneg ha1) tf.T1nn tf.T1lt
  have hN1p : 0 < t.N1 := by
    have := tf.N1pos; unfold vz at this; exact_mod_cast (div_pos_iff_of_pos_right hD).1 this
  have hb0 : 0 ≤ b := by unfold encB at hB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hB; exact hB.1
  have hbD0 : 0 ≤ (b * D) / t.N1 := Int.ediv_nonneg (mul_nonneg hb0 D_posZ.le) hN1p.le
  refine ⟨vz_nonneg (le_min D_posZ.le hbD0), ?_⟩
  rw [vz_min, vz_D]
  apply min_le_min_left
  have h1 := vz_ediv_le (b * D) t.N1 hN1p
  have e : ((b * D : ℤ) : ℝ) / ((t.N1 : ℝ) * D) = vz b / vz t.N1 := by unfold vz; push_cast; field_simp
  rw [e] at h1
  exact le_trans h1 (le_trans (div_le_div_of_nonneg_left hB0 hnn1 tf.N1up) (div_le_div_of_nonneg_right hB1 hnn1.le))

lemma xups_sum (qn N1 : ℤ) : ∀ (n j : ℕ) (bs ss : List ℤ), bs.length = n → ss.length = n →
    xups qn N1 j bs ss = ∑ k ∈ Finset.range n, xterm qn N1 (j + k) (bs.getD k 0) (ss.getD k 0)
  | 0, j, bs, ss, hb, _ => by
    rw [List.length_eq_zero_iff] at hb; subst hb; simp [xups]
  | n + 1, j, b :: bs, s :: ss, hb, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hb hs
    rw [Finset.sum_range_succ', xups, xups_sum qn N1 n (j + 1) bs ss hb hs]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have hs : ∑ k ∈ Finset.range n, xterm qn N1 (j + 1 + k) (bs.getD k 0) (ss.getD k 0) =
        ∑ k ∈ Finset.range n, xterm qn N1 (j + (k + 1)) (bs.getD k 0) (ss.getD k 0) :=
      Finset.sum_congr rfl (fun k _ => by rw [show j + 1 + k = j + (k + 1) by ring])
    rw [hs, add_comm]
  | n + 1, _, [], _, hb, _ => by simp at hb
  | n + 1, _, _ :: _, [], _, hs => by simp at hs

lemma sqrt3_le : Real.sqrt 3 / 2 ≤ 866100 / 1000000 := by
  have h := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ (17322 / 10000) ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma vz_cdiv_ge (P q : ℤ) (hq : 0 < q) : (P : ℝ) / ((q : ℝ) * D) ≤ vz (cdiv P q) := le_vz_cdiv P q hq

lemma n0_le (c : ACell) (af : AFacts c) : WDB234SI.nn (vz c.a1) 0 ≤ vz (c.c1hi - c.a1) := by
  have h := sqrt1_le af.c1hi0 af.c1hi
  unfold WDB234SI.nn
  rw [vz_sub, show vz c.a1 ^ 2 + (0 : ℝ) ^ 2 = vz c.a1 ^ 2 by ring, Real.sqrt_sq (vz_nonneg af.a1nn)]
  linarith

lemma xterm_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t) (i : ℕ) (hi : i < 64) (ha1 : 0 < c.a1)
    {qn b s : ℤ} (hqn : WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 ≤ vz qn)
    (hB : encB c.a2 i b = true) (hS : encS c.a1 c.a2 i s = true) :
    (WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64)) *
      (2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)
      ≤ (xterm qn t.N1 i b s : ℝ) / ((D : ℝ) * D) := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  obtain ⟨hm0, hm1⟩ := mfac_sound c t tf af.a1nn hB
  obtain ⟨hB0, hB1⟩ := encB_sound hB
  obtain ⟨hS0, hS1⟩ := encS_sound ha1 hS
  have hi1 : ((i : ℝ) + 1) / 64 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    linarith
  have htr0 : 0 ≤ 1 - ((i : ℝ) + 1) / 64 := by linarith
  set m : ℤ := min D ((b * D) / t.N1) with hm
  set F : ℤ := m * (D - tD (i + 1)) / D with hF
  set X : ℤ := qn - (F * b) / D + 1 with hX
  have hF1 : vz F ≤ vz m * (1 - ((i : ℝ) + 1) / 64) := by
    have := vz_mulD_le m (D - tD (i + 1)); rwa [vz_tD1_le i hi] at this
  have hFb : vz ((F * b) / D) ≤ vz m * (1 - ((i : ℝ) + 1) / 64) * vz b := by
    exact le_trans (vz_mulD_le F b) (mul_le_mul_of_nonneg_right hF1 hB0)
  have hXr : WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
      min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
        WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) ≤ vz X := by
    rw [hX, vz_add, vz_sub]
    have h1 : vz m * (1 - ((i : ℝ) + 1) / 64) * vz b ≤
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm1 htr0) hB1 hB0 (mul_nonneg (le_trans hm0 hm1) htr0)
    have h2 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
    linarith
  have hS2 : (0 : ℝ) ≤ 2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3 := by
    apply div_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)
  have e : (xterm qn t.N1 i b s : ℝ) / ((D : ℝ) * D) = vz (max 0 X) * vz s := by
    unfold xterm vz; rw [Int.cast_mul, div_mul_div_comm]
  rw [e]
  have hmx : vz X ≤ vz (max 0 X) := vz_le (le_max_right _ _)
  have hmx0 : 0 ≤ vz (max 0 X) := vz_nonneg (le_max_left _ _)
  calc _ ≤ max 0 (WDB234SI.qbar (cellR c t) * WDB234SI.nn (vz c.a1) 0 -
        min 1 (WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64) / WDB234SI.nn (vz c.a1) (vz t.T1)) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn (vz c.a2) (((i : ℝ) + 1) / 64)) *
      (2 * vz c.a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - vz c.a1 ^ 2) / (vz c.a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hS2
    _ ≤ vz (max 0 X) * vz s := mul_le_mul (max_le hmx0 (le_trans hXr hmx)) hS1 hS2 hmx0

theorem kc_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t) :
    (cellR c t).eb / 2 * (WDB234SI.qbar (cellR c t) * WDB234SI.nn (cellR c t).a1 0 * (5 / 1000 + 4 * (cellR c t).a2 ^ 2) +
      (if 0 < (cellR c t).a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t)) else WDB234SI.dxScal (cellR c t)))
      ≤ (cellR c t).Kc := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hDz := D_posZ
  have hQ := qbar_le c t af tf.T1nn
  have hQ0 := qbar_nonneg c t af
  set Q := WDB234SI.qbar (cellR c t) with hQdef
  have hnn0 := n0_le c af
  have hnn00 : 0 ≤ WDB234SI.nn (vz c.a1) 0 := nn_nonneg le_rfl zero_le_one
  -- qn
  have hqn : Q * WDB234SI.nn (vz c.a1) 0 ≤ vz (cdiv (qbar c t * (c.c1hi - c.a1)) D) := by
    have h1 := vz_cdiv_ge (qbar c t * (c.c1hi - c.a1)) D hDz
    have e : ((qbar c t * (c.c1hi - c.a1) : ℤ) : ℝ) / ((D : ℝ) * D) = vz (qbar c t) * vz (c.c1hi - c.a1) := by
      unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (mul_le_mul hQ hnn0 hnn00 (le_trans hQ0 hQ)) h1
  -- W
  have hW : 5 / 1000 + 4 * vz c.a2 ^ 2 ≤ vz (cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D) := by
    rw [vz_add]
    have h1 := vz_cdiv_ge (5 * D) 1000 (by norm_num)
    have h2 := vz_cdiv_ge (4 * c.a2 * c.a2) D hDz
    have e1 : ((5 * D : ℤ) : ℝ) / (((1000 : ℤ) : ℝ) * D) = 5 / 1000 := by push_cast; field_simp
    have e2 : ((4 * c.a2 * c.a2 : ℤ) : ℝ) / ((D : ℝ) * D) = 4 * vz c.a2 ^ 2 := by unfold vz; push_cast; field_simp; try ring
    rw [e1] at h1; rw [e2] at h2
    linarith
  have hW0 : 0 ≤ 5 / 1000 + 4 * vz c.a2 ^ 2 := by positivity
  set qn := cdiv (qbar c t * (c.c1hi - c.a1)) D with hqndef
  set W := cdiv (5 * D) 1000 + cdiv (4 * c.a2 * c.a2) D with hWdef
  have hP1 : Q * WDB234SI.nn (vz c.a1) 0 * (5 / 1000 + 4 * vz c.a2 ^ 2) ≤ vz (cdiv (qn * W) D) := by
    have h1 := vz_cdiv_ge (qn * W) D hDz
    have e : ((qn * W : ℤ) : ℝ) / ((D : ℝ) * D) = vz qn * vz W := by unfold vz; push_cast; field_simp
    rw [e] at h1
    exact le_trans (mul_le_mul hqn hW hW0 (le_trans (mul_nonneg hQ0 hnn00) hqn)) h1
  -- x1 and dxScal
  have her0 : 0 ≤ vz (erat c) := (eps_sound c t af).2.2.1
  have hx1 : Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * vz (erat c) ≤
      vz (cdiv (qbar c t * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1) := by
    rw [vz_add, vz_add, vz_add, vz_D]
    have h1 := vz_cdiv_ge (qbar c t * (D + c.c2hi)) D hDz
    have e1 : ((qbar c t * (D + c.c2hi) : ℤ) : ℝ) / ((D : ℝ) * D) = vz (qbar c t) * (1 + vz c.c2hi) := by
      unfold vz; push_cast; field_simp
    rw [e1] at h1
    have hc2 := sqrt1_le af.c2hi0 af.c2hi
    have h1' : Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) ≤ vz (qbar c t) * (1 + vz c.c2hi) :=
      mul_le_mul hQ (by linarith) (by positivity) (le_trans hQ0 hQ)
    have h2 := vz_cdiv_ge (866100 * erat c) 1000000 (by norm_num)
    have e2 : ((866100 * erat c : ℤ) : ℝ) / (((1000000 : ℤ) : ℝ) * D) = 866100 / 1000000 * vz (erat c) := by
      unfold vz; push_cast; field_simp
    rw [e2] at h2
    have h3 : Real.sqrt 3 / 2 * vz (erat c) ≤ 866100 / 1000000 * vz (erat c) := mul_le_mul_of_nonneg_right sqrt3_le her0
    have h4 : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
    linarith
  set x1 := cdiv (qbar c t * (D + c.c2hi)) D + D + cdiv (866100 * erat c) 1000000 + 1 with hx1def
  have hsc : WDB234SI.dxScal (cellR c t) ≤ vz (cdiv (9 * x1) 4) := by
    unfold WDB234SI.dxScal
    have h1 := vz_cdiv_ge (9 * x1) 4 (by norm_num)
    have e : ((9 * x1 : ℤ) : ℝ) / (((4 : ℤ) : ℝ) * D) = 9 / 4 * vz x1 := by unfold vz; push_cast; field_simp; try ring
    rw [e] at h1
    change 9 / 4 * (Q * (1 + Real.sqrt (1 + vz c.a2 ^ 2)) + 1 + Real.sqrt 3 / 2 * vz (erat c)) ≤ _
    linarith
  -- dx
  set DX : ℤ := (if c.a1 = 0 then cdiv (9 * x1) 4 else
        min (cdiv (9 * x1) 4) (cdiv (2 * xups qn t.N1 0 c.B c.S2) (64 * D) + 1)) with hDXdef
  have hdx : (if 0 < vz c.a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t))
      else WDB234SI.dxScal (cellR c t)) ≤ vz DX := by
    by_cases ha : c.a1 = 0
    · have : ¬ (0 < vz c.a1) := by rw [ha]; simp [vz]
      rw [if_neg this, hDXdef, if_pos ha]; exact hsc
    · have ha1 : 0 < c.a1 := lt_of_le_of_ne af.a1nn (Ne.symm ha)
      rw [if_pos (vz_pos ha1), hDXdef, if_neg ha, vz_min]
      apply min_le_min hsc
      obtain ⟨l1, l2, l3, l4, l5, l6⟩ := af.lens
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := af.encs
      have hsum := xups_sum qn t.N1 64 0 c.B c.S2 l2 l4
      have hsumR : ((xups qn t.N1 0 c.B c.S2 : ℤ) : ℝ) =
          ∑ k ∈ Finset.range 64, (xterm qn t.N1 k (c.B.getD k 0) (c.S2.getD k 0) : ℝ) := by
        rw [hsum]; push_cast; simp only [zero_add]
      rw [vz_add]
      have h1 := vz_cdiv_ge (2 * xups qn t.N1 0 c.B c.S2) (64 * D) (by linarith)
      have h1' : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
      have e : (((2 * xups qn t.N1 0 c.B c.S2 : ℤ) : ℝ) / (((64 * D : ℤ) : ℝ) * D)) =
          2 / 64 * ∑ k ∈ Finset.range 64, (xterm qn t.N1 k (c.B.getD k 0) (c.S2.getD k 0) : ℝ) / ((D : ℝ) * D) := by
        rw [Int.cast_mul, hsumR, ← Finset.sum_div]; push_cast; field_simp; try ring
      rw [e] at h1
      refine le_trans ?_ (le_trans h1 (by linarith))
      unfold WDB234SI.dxPiece
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro k hk
      have hk64 : k < 64 := Finset.mem_range.1 hk
      have hB := listOK_spec _ c.B 0 e2 k (by rw [l2]; exact hk64)
      have hS := listOK_spec _ c.S2 0 e4 k (by rw [l4]; exact hk64)
      rw [zero_add] at hB hS
      exact xterm_sound c t af tf k hk64 ha1 hqn hB hS
  -- assemble
  have hk : kcv c t = cdiv (c.E * (cdiv (qn * W) D + DX)) (2 * D) + 1 := rfl
  change vz c.E / 2 * (Q * WDB234SI.nn (vz c.a1) 0 * (5 / 1000 + 4 * vz c.a2 ^ 2) +
      (if 0 < vz c.a1 then min (WDB234SI.dxScal (cellR c t)) (WDB234SI.dxPiece (cellR c t)) else WDB234SI.dxScal (cellR c t)))
      ≤ vz (kcv c t)
  rw [hk, vz_add]
  have hfin := vz_cdiv_ge (c.E * (cdiv (qn * W) D + DX)) (2 * D) (by linarith)
  have e : ((c.E * (cdiv (qn * W) D + DX) : ℤ) : ℝ) / (((2 * D : ℤ) : ℝ) * D) =
      vz c.E / 2 * (vz (cdiv (qn * W) D) + vz DX) := by
    unfold vz; push_cast; field_simp; try ring
  rw [e] at hfin
  have hE0 : 0 ≤ vz c.E / 2 := by have := vz_nonneg af.E0; linarith
  have h1' : (0 : ℝ) ≤ vz 1 := vz_nonneg (by norm_num)
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hP1 hdx) hE0
  linarith

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma wpc_eq (ξ : ℝ) (i : ℕ) : WDB234SI.wpc ξ i = wP ξ i := rfl

lemma sum_vz (ξ : ℝ) (cv : List ℤ) (hl : cv.length = 64) :
    ∑ i ∈ Finset.range 64, vz (cv.getD i 0) * WDB234SI.wpc ξ i = sumZ (wP ξ) 0 cv / D := by
  rw [sumZ_getD (wP ξ) cv 0, hl, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [wpc_eq, zero_add]; unfold vz; ring

theorem check_sound (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t)
    (hlen : (cvOf c t).length = 64) (htail : offTail t.G (kinf c t) (cvOf c t) = true)
    (hcen : ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      (cvOf c t).length ≤ wu.length ∧ offOK (aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (cvOf c t) wu = true) :
    ∀ ξ : ℝ, 3 ≤ ξ → (cellR c t).Aq * min (cellR c t).Mb (WDB234SI.kplus ((cellR c t).a2 * ξ)) + (cellR c t).Kc ≤
      ∑ i ∈ Finset.range 64, (cellR c t).c i * WDB234SI.wpc ξ i := by
  have hD := D_pos
  have hD0 : (D : ℝ) ≠ 0 := hD.ne'
  have hAq0 : 0 ≤ vz (aqv c t) := le_trans (mul_nonneg (qbar_nonneg c t af) (by have := vz_nonneg af.E0; change 0 ≤ 1 + vz c.E / 2; linarith))
    (aq_sound c t af tf.T1nn)
  have ha20 : 0 ≤ vz c.a2 := vz_nonneg af.a2pos.le
  intro ξ hξ
  change vz (aqv c t) * min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ)) + vz (kcv c t) ≤
    ∑ i ∈ Finset.range 64, vz ((cvOf c t).getD i 0) * WDB234SI.wpc ξ i
  rw [sum_vz ξ _ hlen]
  refine off_check (cvOf c t) t.G (fun g => aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (kinf c t)
    (fun ξ => vz (aqv c t) * min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ)) + vz (kcv c t)) ?_ ?_ htail hcen ξ hξ
  · intro g _ ξ' hd
    beta_reduce
    have hξ' : ξ' ≤ (14 + 2 * (g : ℝ)) / 4 := by rw [abs_le] at hd; linarith
    have hξ0 : 0 ≤ ξ' := by rw [abs_le] at hd; have : (0 : ℝ) ≤ g := Nat.cast_nonneg g; linarith
    have hk : WDB234SI.kplus (vz c.a2 * ξ') ≤ vz (kap c.a2 g) :=
      le_trans (kplus_mono (mul_nonneg ha20 hξ0) (mul_le_mul_of_nonneg_left hξ' ha20)) (kap_spec af.a2pos g)
    have hm : min (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ')) ≤ vz (min c.Mb (kap c.a2 g)) := by
      rw [vz_min]; exact min_le_min_left _ hk
    have e : ((aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D : ℤ) : ℝ) / ((D : ℝ) * D) =
        vz (aqv c t) * vz (min c.Mb (kap c.a2 g)) + vz (kcv c t) := by
      unfold vz; push_cast; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hm hAq0
    linarith
  · intro ξ' _
    have h1 := vz_cdiv_ge (aqv c t * c.Mb) D D_posZ
    have e : ((aqv c t * c.Mb : ℤ) : ℝ) / ((D : ℝ) * D) = vz (aqv c t) * vz c.Mb := by unfold vz; push_cast; field_simp
    rw [e] at h1
    unfold kinf
    rw [vz_add]
    have := mul_le_mul_of_nonneg_left (min_le_left (vz c.Mb) (WDB234SI.kplus (vz c.a2 * ξ'))) hAq0
    linarith

theorem cellOK_of (c : ACell) (t : TCell) (af : AFacts c) (tf : TFacts c t)
    (hlen : (cvOf c t).length = 64) (htail : offTail t.G (kinf c t) (cvOf c t) = true)
    (hcen : ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
      (cvOf c t).length ≤ wu.length ∧ offOK (aqv c t * min c.Mb (kap c.a2 g) + kcv c t * D) (cvOf c t) wu = true) :
    WDB234SI.CellOK (cellR c t) := by
  have hD := D_pos
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := af.lens
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := af.encs
  have hcv := cvec_getD c.E t 64 0 c.A c.B c.C c.Bhi c.Vlo l1 l2 l3 l5 l6
  obtain ⟨eps1, eps2, eps3, eps4⟩ := eps_sound c t af
  refine ⟨vz_nonneg af.a1nn, vz_le af.a12, ?_, tf.T1nn, tf.T1lt, tf.T12, tf.T2le, eps1, eps2, eps3, eps4, ?_,
    aq_sound c t af tf.T1nn, mb_sound c t af, kc_sound c t af tf, check_sound c t af tf hlen htail hcen⟩
  · have h := vz_le af.a2half
    have e : vz (2 * c.a2) = 2 * vz c.a2 := by unfold vz; push_cast; ring
    rw [e, vz_D] at h
    change vz c.a2 ≤ 1 / 2
    linarith
  · intro i hi
    change 0 ≤ vz ((cvOf c t).getD i 0) ∧ vz ((cvOf c t).getD i 0) ≤ WDB234SI.pc (cellR c t) i
    unfold cvOf
    rw [hcv.2 i hi, zero_add]
    have hA := listOK_spec _ c.A 0 e1 i (by rw [l1]; exact hi)
    have hB := listOK_spec _ c.B 0 e2 i (by rw [l2]; exact hi)
    have hC := listOK_spec _ c.C 0 e3 i (by rw [l3]; exact hi)
    have hBh := listOK_spec _ c.Bhi 0 e5 i (by rw [l5]; exact hi)
    have hV := listOK_spec _ c.Vlo 0 e6 i (by rw [l6]; exact hi)
    rw [zero_add] at hA hB hC hBh hV
    exact cterm_sound c t i hi af.a2pos af.a1nn af.E0 tf hA hB hC hBh hV

lemma sCentres_sound (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (zc zs : Iz) (hz1 : zc.mem (Real.cos (2 / 256)))
    (hz2 : zs.mem (Real.sin (2 / 256))) :
    ∀ (K g : ℕ) (c s : Iz), c.mem (Real.cos (((13 + 2 * g : ℕ) : ℝ) / 256)) →
      s.mem (Real.sin (((13 + 2 * g : ℕ) : ℝ) / 256)) → sCentres cells zc zs K g c s = true →
      ∀ j : ℕ, j < K → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * (g + j) : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        cellsAt (g + j) wu cells = true
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, g, c, s, hc, hs, h => by
    intro j hj
    simp only [sCentres, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · simp only [Nat.add_zero]
      have hx : (0 : ℝ) < ((13 + 2 * g : ℕ) : ℝ) / 4 := by positivity
      have ex : ((13 + 2 * g : ℕ) : ℝ) / 256 = (((13 + 2 * g : ℕ) : ℝ) / 4) / ((64 : ℕ) : ℝ) := by push_cast; ring
      have hc' := hc
      have hs' := hs
      rw [ex] at hc' hs'
      have h0c : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_one
      have h0s : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / ((64 : ℕ) : ℝ)))) := by
        simpa using mem_zero
      obtain ⟨hrow, hlen⟩ := rowAux_sound hc' hs' 64 0 _ _ h0c h0s
      have h0c' : (Iz.c 1).mem (Real.cos ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_one
      have h0s' : (Iz.pt 0).mem (Real.sin ((((13 + 2 * g : ℕ) : ℝ) / 4) * (((0 : ℕ) : ℝ) / 64))) := by
        simpa using mem_zero
      refine ⟨wuRow 64 (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s 64 (Iz.c 1) (Iz.pt 0)), ?_, ?_, h1⟩
      · exact wuRow_sound hx (ixIv_mem g) (ix2Iv_mem g) _ 0 _ _ h0c' h0s' hrow
      · rw [wuRow_length, hlen]
    · have hr := rot_sound hc hs hz1 hz2
      have e : ((13 + 2 * g : ℕ) : ℝ) / 256 + 2 / 256 = ((13 + 2 * (g + 1) : ℕ) : ℝ) / 256 := by push_cast; ring
      rw [e] at hr
      rcases hrr : rot c s zc zs with ⟨c', s'⟩
      rw [hrr] at hr h2
      simp only at h2
      have ih := sCentres_sound cells zc zs hz1 hz2 K (g + 1) c' s' hr.1 hr.2 h2 j (by omega)
      rw [show g + 1 + j = g + (j + 1) by ring] at ih
      exact ih

lemma sRange_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (cells : List (ACell × List (ℕ × ℤ × ℤ × List ℤ))) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => sCentres cells zc zs k g0 c s) = true) :
    ∀ g, g0 ≤ g → g < g0 + k → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu cells = true := by
  have hz := rot_sound hc0 hs0 hc0 hs0
  rw [show (1 : ℝ) / 256 + 1 / 256 = 2 / 256 by norm_num] at hz
  have h13 := zpow_sound hc0 hs0 (13 + 2 * g0)
  rw [show (((13 + 2 * g0 : ℕ) : ℝ)) * (1 / 256) = ((13 + 2 * g0 : ℕ) : ℝ) / 256 by ring] at h13
  rcases hrz : rot z0c z0s z0c z0s with ⟨zc, zs⟩
  rcases hzp : zpow z0c z0s (13 + 2 * g0) with ⟨c0, s0⟩
  rw [hrz] at hz
  rw [hzp] at h13
  rw [hrz, hzp] at h
  simp only at h
  intro g hg1 hg2
  obtain ⟨wu, hw1, hw2, hw3⟩ := sCentres_sound cells zc zs hz.1 hz.2 k g0 c0 s0 h13.1 h13.2 h (g - g0) (by omega)
  rw [show g0 + (g - g0) = g by omega] at hw1 hw3
  exact ⟨wu, hw1, hw2, hw3⟩

lemma cellsAt_sound (g : ℕ) (wu : List (Iz × Iz)) : ∀ (L : List (ACell × List TCell)), cellsAt g wu (prepAll L) = true →
    ∀ x ∈ L, ∀ t ∈ x.2, g < t.G → offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true
  | [], _, x, hx, _, _, _ => by simp at hx
  | (c, ts) :: rest, h, x, hx, t, ht, hg => by
    simp only [prepAll, List.map_cons] at h
    simp only [cellsAt, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx'
    · have := List.all_eq_true.1 h1 (prep c t) (List.mem_map.2 ⟨t, ht, rfl⟩)
      simp only [prep, Bool.or_eq_true] at this
      rcases this with h3 | h3
      · have h4 : t.G ≤ g := of_decide_eq_true h3
        omega
      · exact h3
    · exact cellsAt_sound g wu rest (by simpa [prepAll] using h2) x hx' t ht hg

lemma tCover_sound : ∀ (ts : List TCell) (p : ℤ), tCover p ts = true →
    ∀ T : ℝ, vz p ≤ T → T < 1 → ∃ t ∈ ts, vz t.T1 ≤ T ∧ T ≤ vz t.T2
  | [], p, h, _, _, _ => by simp [tCover] at h
  | t :: ts, p, h, T, h1, h2 => by
    simp only [tCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hq⟩ := h
    by_cases hT : T ≤ vz t.T2
    · exact ⟨t, List.mem_cons_self .., le_trans (vz_le hp) h1, hT⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; rw [vz_D] at this; linarith
      · obtain ⟨t', ht', h3⟩ := tCover_sound ts t.T2 hq T (not_le.1 hT).le h2
        exact ⟨t', List.mem_cons_of_mem _ ht', h3⟩

lemma aCover_sound : ∀ (L : List (ACell × List TCell)) (p q : ℤ), aCover p q L = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ x ∈ L, vz x.1.a1 ≤ a ∧ a ≤ vz x.1.a2 ∧ tCover 0 x.2 = true
  | [], p, q, h, a, h1, h2 => by
    simp only [aCover, decide_eq_true_eq] at h
    have := vz_le h.le; have h' : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | (c, ts) :: rest, p, q, h, a, h1, h2 => by
    simp only [aCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, ht⟩, hq⟩ := h
    by_cases ha : a ≤ vz c.a2
    · exact ⟨(c, ts), List.mem_cons_self .., le_trans (vz_le hp) h1, ha, ht⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; linarith
      · obtain ⟨x, hx, h3⟩ := aCover_sound rest c.a2 q hq a (not_le.1 ha).le h2
        exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩

theorem cover_of_kernel (L : List (ACell × List TCell)) (GM : ℕ) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hGM : ∀ x ∈ L, ∀ t ∈ x.2, t.G ≤ GM)
    (hcen : ∀ g : ℕ, g < GM → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu (prepAll L) = true)
    (hcov : aCover p q L = true) : WDB234SI.CellsCover lo hi := by
  intro a _ ha1 ha2 T hT0 hT1
  obtain ⟨x, hx, hxa1, hxa2, htc⟩ := aCover_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  obtain ⟨t, ht, hT1', hT2'⟩ := tCover_sound x.2 0 htc T (by simp [vz]; exact hT0) hT1
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, hT1', hT2', ?_⟩
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen g (lt_of_lt_of_le hg (hGM x hx t ht))
  exact ⟨wu, hw1, by rw [hw2, hlen], cellsAt_sound g wu L hw3 x hx t ht hg⟩

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def aCover0 : ℤ → ℤ → List (ACell × List TCell) → Bool
  | p, q, [] => decide (q < p)
  | p, q, (c, ts) :: rest => decide (c.a1 ≤ p) && (ts.any fun t => decide (t.T1 = 0) && decide (t.T2 = 0)) &&
      (decide (q ≤ c.a2) || aCover0 c.a2 q rest)

lemma aCover0_sound : ∀ (L : List (ACell × List TCell)) (p q : ℤ), aCover0 p q L = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ x ∈ L, vz x.1.a1 ≤ a ∧ a ≤ vz x.1.a2 ∧ ∃ t ∈ x.2, t.T1 = 0 ∧ t.T2 = 0
  | [], p, q, h, a, h1, h2 => by
    simp only [aCover0, decide_eq_true_eq] at h
    have h' : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | (c, ts) :: rest, p, q, h, a, h1, h2 => by
    simp only [aCover0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, ht⟩, hq⟩ := h
    by_cases ha : a ≤ vz c.a2
    · obtain ⟨t, ht1, ht2⟩ := List.any_eq_true.1 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht2
      exact ⟨(c, ts), List.mem_cons_self .., le_trans (vz_le hp) h1, ha, t, ht1, ht2⟩
    · rcases hq with hq | hq
      · exfalso; have := vz_le hq; linarith
      · obtain ⟨x, hx, h3⟩ := aCover0_sound rest c.a2 q hq a (not_le.1 ha).le h2
        exact ⟨x, List.mem_cons_of_mem _ hx, h3⟩

theorem cover0_of_kernel (L : List (ACell × List TCell)) (GM : ℕ) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hGM : ∀ x ∈ L, ∀ t ∈ x.2, t.G ≤ GM)
    (hcen : ∀ g : ℕ, g < GM → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      cellsAt g wu (prepAll L) = true)
    (hcov : aCover0 p q L = true) : WDB234SI.CellsCover0 lo hi := by
  intro a _ ha1 ha2
  obtain ⟨x, hx, hxa1, hxa2, t, ht, hT1, hT2⟩ := aCover0_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, ?_, ?_, ?_⟩
  · change vz t.T1 = 0; rw [hT1]; simp [vz]
  · change vz t.T2 = 0; rw [hT2]; simp [vz]
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen g (lt_of_lt_of_le hg (hGM x hx t ht))
  exact ⟨wu, hw1, by rw [hw2, hlen], cellsAt_sound g wu L hw3 x hx t ht hg⟩

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

lemma slice_range_sound (z0c z0s : Iz) (hc0 : z0c.mem (Real.cos (1 / 256))) (hs0 : z0s.mem (Real.sin (1 / 256)))
    (S : List (ACell × List TCell)) (k g0 : ℕ)
    (h : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * g0) with
      | (zc, zs), (c, s) => sCentres (prepAll S) zc zs k g0 c s) = true) :
    ∀ x ∈ S, ∀ t ∈ x.2, ∀ g : ℕ, g0 ≤ g → g < g0 + k → g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g h1 h2 hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := sRange_sound z0c z0s hc0 hs0 (prepAll S) k g0 h g h1 h2
  exact ⟨wu, hw1, hw2, cellsAt_sound g wu S hw3 x hx t ht hg⟩

theorem cover_of_kernel2 (L : List (ACell × List TCell)) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hcen : ∀ x ∈ L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true)
    (hcov : aCover p q L = true) : WDB234SI.CellsCover lo hi := by
  intro a _ ha1 ha2 T hT0 hT1
  obtain ⟨x, hx, hxa1, hxa2, htc⟩ := aCover_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  obtain ⟨t, ht, hT1', hT2'⟩ := tCover_sound x.2 0 htc T (by simp [vz]; exact hT0) hT1
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, hT1', hT2', ?_⟩
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen x hx t ht g hg
  exact ⟨wu, hw1, by rw [hw2, hlen], hw3⟩

theorem cover0_of_kernel2 (L : List (ACell × List TCell)) (p q : ℤ) (lo hi : ℝ) (hlo : vz p ≤ lo) (hhi : hi ≤ vz q)
    (hpre : ∀ x ∈ L, cellPre x.1 x.2 = true)
    (hcen : ∀ x ∈ L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G →
      ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
        offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true)
    (hcov : aCover0 p q L = true) : WDB234SI.CellsCover0 lo hi := by
  intro a _ ha1 ha2
  obtain ⟨x, hx, hxa1, hxa2, t, ht, hT1, hT2⟩ := aCover0_sound L p q hcov a (le_trans hlo ha1) (le_trans ha2 hhi)
  have hp := hpre x hx
  unfold cellPre at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hA, hts⟩ := hp
  have h3 := List.all_eq_true.1 hts t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hN, hlen⟩, htail⟩ := h3
  refine ⟨cellR x.1 t, hxa1, hxa2, ?_, ?_, ?_⟩
  · change vz t.T1 = 0; rw [hT1]; simp [vz]
  · change vz t.T2 = 0; rw [hT2]; simp [vz]
  apply cellOK_of x.1 t (aEnc_facts x.1 hA) (nEnc_sound x.1 t hN) hlen htail
  intro g hg
  obtain ⟨wu, hw1, hw2, hw3⟩ := hcen x hx t ht g hg
  exact ⟨wu, hw1, by rw [hw2, hlen], hw3⟩

end WDG234SK



namespace WDG234SK
open WDJ234 WDG234HQ

def SH4a_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH4a_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH4a_base_sin : (SH4a_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH4a_z0s).lo) (vz (SH4a_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH4a_z0s, vz, D]; norm_num) (by simp only [SH4a_z0s, vz, D]; norm_num)
  exact h
lemma SH4a_base_cos : (SH4a_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH4a_z0c).lo) (vz (SH4a_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH4a_z0c, vz, D]; norm_num) (by simp only [SH4a_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH4a_a0 : ACell := ⟨6456360425798343065, 6640828130418229248, [0, 799886842622127439, 1595280701125148069, 2381813684882939492, 3155360062885174857, 3912138187849790073, 4648791829140790316, 5362447603107937664, 6050747465056117640, 6711857323847791234, 7344454517506402703, 7947698012571342546, 8521185736773756328, 9064903487238502281, 9579169493216026135, 10064578092478395241, 10521945236403351590, 10952257778629393916, 11356627802535517433, 11736252648868657031, 12092380835508857908, 12426283716303838189, 12739232492655411036, 13032480051444120508, 13307247035472655198, 13564711538461406623, 13806001838896396338, 14032191632073112209, 14244297277080156665, 14443276637690284284, 14630029158039262700, 14805396872323556366, 14970166100689458786, 15125069630171400526, 15270789219792903663, 15407958303025025898, 15537164789206852166, 15658953888895138842, 15773830907087716604, 15882263963504306922, 15984686611209054880, 16081500334359065387, 16173076913232278723, 16259760650328487280, 16341870455588486349, 16419701791920778638, 16493528484495618850, 16563604398852397399, 16630164993922128348, 16693428756715603038, 16753598525768091595, 16810862710541349581, 16865396413924510822, 16917362464795182718, 16966912367337890820, 17014187173497528333, 17059318284592411326, 17102428187741292549, 17143631132383387985, 17183033751798962588, 17220735634176587644, 17256829847426133460, 17291403421606703558, 17324537792527716896], [12958606875513169560, 12939885890738581146, 12908800546352300776, 12865521911826936171, 12810282953396843087, 12743372492825571596, 12665128079262626650, 12575928158674848291, 12476183924727941169, 12366331204650864496, 12246822681284134977, 12118120687157461989, 11980690736686316639, 11834995895579057444, 11681492027410768007, 11520623909000153790, 11352822169778989144, 11178500985379663151, 10998056440848522268, 10811865472391932986, 10620285296413727845, 10423653238950963221, 10222286885853621824, 10016484482887225039, 9806525524383925336, 9592671478430913770, 9375166605406768958, 9154238834686241248, 8930100671401147168, 8702950111237075820, 8472971546394864711, 8240336650123921201, 8005205230733654114, 7767726048809346850, 7528037593598640648, 7286268816287180654, 7042539819230744241, 6796962501230017853, 6549641159686535572, 6300673051017791283, 6050148911080936388, 5798153437594652796, 5544765736687813450, 5290059735765689763, 5034104564889167922, 4776964908825109057, 4518701331858753941, 4259370577371377244, 3999025844085527182, 3737717040771703626, 3475491021098417809, 3212391800195341194, 2948460754388941030, 2683736805463204558, 2418256590695850502, 2152054619823501946, 1885163419998039290, 1617613669710934579, 1349434322582795284, 1080652721841505184, 811294706244049235, 541384708134099618, 270945844269438754, 0], [0, 33600759895190676, 131493523005006629, 288314926005402620, 497565390226668141, 751894089430243257, 1043410871475233087, 1364000262513994869, 1705615162252243709, 2060532625370464035, 2421560168898976522, 2782187281960896640, 3136682371284433088, 3480139693987279378, 3808483680475403619, 4118439483473544819, 4407478836803847917, 4673749689436394767, 4915996924925428098, 5133480068910325142, 5325892445205876059, 5493284909118979074, 5635996146182789222, 5754590607311908150, 5849804455383157131, 5922499401083769153, 5973623975420094626, 6004181587926694305, 6015204620721249066, 6007733780802952538, 5982801953274475929, 5941421848515083864, 5884576803389071128, 5813214170837102202, 5728240807228029383, 5630520238537539796, 5520871152369718851, 5400066921857432758, 5268835919193607325, 5127862421110082432, 4977787946500837515, 4819212898216606258, 4652698407540760929, 4478768301698003266, 4297911132618501034, 4110582219694171278, 3917205670967336061, 3718176356562193858, 3513861815616826556, 3304604083846361619, 3090721433459544245, 2872510020705775173, 2650245439050024097, 2424184178025482060, 2194564989334674004, 1961610162870020367, 1725526716094503897, 1486507500734801242, 1244732231051360212, 1000368438109169116, 753572354516608067, 504489734057326528, 253256610534862902, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1560962667531856395, 22923552921844073814, 40907658070704074734, 55638435048308156413, 67337649869610928472, 76288687055550875907, 82807298993582200861, 87218651840301016427, 89840434402138199610, 90971323872411146175, 90883881863073757230, 89820911583632632546, 87994375180382798735, 85586096330052543505, 82749619933522132747, 79612744637238775429, 76280371980708514875, 72837422688569361418, 69351655142616373392, 65876285166807459475, 62452352946460492501, 59110815528032092236, 55874365086327613561, 52758986766696761372, 49775277679524517847, 46929552325324836744, 44224760712062881493, 41661244684672342049, 39237356228081204245, 36949959219029059170, 34794833615567667705, 32766998595502813421, 30860968811967123495, 29070955794309651743, 27391024615811219214, 25815214282084614498, 24337628856118776080, 22952505110084874040, 21654261458507248406, 20437532059256912532, 19297189245603512007, 18228356853322981758, 17226416512672773847, 16287008569181971461, 15406028965115181869, 14579623142675513152, 13804177809910557926, 13076311231942387391, 12392862566080328734, 11750880643368895390, 11147612506014493994, 10580491935665737266], [13087614524777945097, 13081184013407461640, 13061930755512419984, 13029968449547602749, 12985482902582338079, 12928726754837227850, 12860012582464763368, 12779704798896488005, 12688210811477377676, 12585971883856922425, 12473454112514166591, 12351139858212611008, 12219519891674007982, 12079086428080246516, 11930327145733974522, 11773720216107131698, 11609730318579262591, 11438805574080815769, 11261375306596174343, 11077848528019622481, 10888613037724933650, 10694035030913742481, 10494459117101622822, 10290208660116292824, 10081586362271962284, 9868875026897812890, 9652338444429913528, 9432222357392197050, 9208755468568378741, 8982150464425251846, 8752605032409434792, 8520302856185668482, 8285414577329201576, 8048098715555062154, 7808502542391130933, 7566762905400767297, 7323007001743710217, 7077353101127183045, 6829911219125056394, 6580783742501074134, 6330066008620219535, 6077846841317573492, 5824209045754809148, 5569229864861511436, 5312981399956226751, 5055530998089762533, 4796941608565764114, 4537272110982578480, 4276577617014721112, 4014909748018572714, 3752316890410216199, 3488844430627210266, 3224534971353173158, 2959428530556105569, 2693562724769588937, 2426972937931065044, 2159692476983698933, 1891752715347958667, 1623183225275937358, 1354011900015390408, 1084265066631171481, 813967590258875317, 543142970498652619, 271813430595955259], [48297230190947070202, 47891441889840828730, 47227630865839243606, 46323713280354955692, 45203193039752318439, 43893793061272355254, 42425955361541322340, 40831345121054166648, 39141474799751825082, 37386533821582555482, 35594474121593347249, 33790368094253057655, 31996027581605377384, 30229852751187127738, 28506868369963796234, 26838901038029538264, 25234852621617194177, 23701030449438677252, 22241502033203350931, 20858449757417257579, 19552508213822709991, 18323073092340147506, 17168575557620764731, 16086719829400026438, 15074684366417537528, 14129288810681024454, 13247129880292156390, 12424689891901104166, 11658421708785800149, 10944813776954479965, 10280438628362160075, 9661987869213664175, 9086296282205860701, 8550357287054579547, 8051331643579416786, 7586550956677254623, 7153517257161263109, 6749899687081207461, 6373529110710925564, 6022391299472832990, 5694619196645251543, 5388484651622660923, 5102389919799999390, 4834859149192687009, 4584530015456556885, 4350145620237834288, 4130546731378858258, 3924664415428139915, 3731513091491002082, 3550184019342032814, 3379839222787421792, 3219705840610432260, 3069070891329660120, 2927276433865585750, 2793715103583361700, 2667826001692508524, 2549090915348917946, 2437030845795655813, 2331202822320986534, 2231196980569153212, 2136633884707694269, 2047162074055346614, 1962455815947358245, 1882213047816111673], 614891469123651721, 28020408302459191298, 19605687062143283569, 19543974950576288160, 19543974950576288161, 13351139885822460485⟩
set_option maxRecDepth 100000 in
def SH4a_t0 : List TCell := [⟨0, 1844674407370955161, 7, 13087614524777945097, 12713414437894917501, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12829258752774303144, 12008852659933925644, 34⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12107854683619028931, 10961266244029525419, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11040446096582822500, 9678664499204070212, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9739395986889723212, 8240336650123921201, 30⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8285414577329201576, 6698237649137942609, 28⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6730457008990035067, 5085392366476328161, 24⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5107114151251706157, 3422939672186450572, 20⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3436048182142816719, 1724710705587296291, 15⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1730684767295291683, 1152386174190800463, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1156253358400470440, 769345343658894511, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 771874348204258609, 513363704334512875, 8⟩, ⟨17900173545007218688, 18082363721241329664, 63, 515028503408193294, 342445486411055280, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 343546109139450371, 228386237060557767, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 229115930748766424, 152296617021103716, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 152781292102557927, 101549043283883860, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 101871372290898392, 67707351975857653, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 67921889317318075, 45141622708934127, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45284492542014974, 30096262819699313, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30191441665899207, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a1 : ACell := ⟨6640828130418229248, 6825296494745092096, [0, 778307193375345223, 1552474393185378795, 2318470810507838818, 3072477422156925584, 3810976961385790736, 4530826725450507706, 5229311288217969042, 5904174039376361290, 6553628191969449424, 7176349313667907534, 7771452428916033319, 8338457275599655084, 8877245417402374115, 9388012694450098865, 9871220044587916674, 10327545150005529395, 10757836748315661609, 11163072860510327210, 11544323673475831109, 11902719393693833957, 12239423066654957900, 12555608127388271553, 12852440298888994300, 13131063371853747614, 13392588365569324869, 13638085572007793356, 13868579011308149442, 14085042867449219142, 14288399520933083151, 14479518845618384490, 14659218486039505093, 14828264877478869253, 14987374812538823293, 15137217394477076743, 15278416249072346067, 15411551893509992875, 15537164183122636506, 15655754775269800900, 15767789564698193789, 15873701056880903419, 15973890655544962993, 16068730848271327954, 16158567280047883554, 16243720709283203302, 16324488844308018775, 16401148061021840078, 16473955004265500485, 16543148076865793646, 16608948821227436782, 16671563198938734013, 16731182774189623754, 16787985806937431594, 16842138261746724532, 16893794738114666385, 16943099327903114162, 16990186405257371966, 17035181354117508248, 17078201238135521608, 17119355417511004368, 17158746116957153259, 17196468948713715014, 17232613394237761634, 17267263247929803092], [12837556164775038766, 12819338880006215005, 12789083933175759874, 12746949166831341197, 12693149845185289358, 12627953345656820656, 12551672867189467769, 12464660480120388014, 12367299845500284777, 12259998910196977459, 12143182843662082709, 12017287429853966160, 11882753070397859243, 11740019498568937739, 11589521252554557825, 11431683913481341777, 11266921080147230559, 11095632028317257308, 10918199987006486515, 10734990956065502645, 10546352987079971864, 10352615851585342887, 10154091025519615935, 9951071925550953664, 9743834340524855519, 9532637009111571195, 9317722302335166155, 9099316976734183265, 8877632970272029140, 8652868218709706408, 8425207474966989460, 8194823118066337076, 7961875941638091939, 7726515914740103970, 7488882909988246290, 7249107395783174556, 7007311090824807732, 6763607580194083657, 6518102893108502175, 6270896043072936484, 6022079531591882969, 5771739816918683142, 5519957749520242524, 5266808976056135263, 5012364313728015789, 4756690096864506234, 4499848497580613375, 4241897822299095808, 3982892785851785854, 3722884764797692583, 3461922031506411564, 3200049970463475715, 2937311278161450394, 2673746147848758192, 2409392440318820603, 2144285841836103825, 1878460010213702954, 1611946709979588584, 1344775937495776212, 1076976036826522627, 808573807088160277, 539594601954230353, 270062421934995862, 0], [0, 31812227658608642, 124531445633956516, 273183722712369763, 471769342841623148, 713511444965608648, 991128732392812980, 1297111532790766817, 1623982312049152575, 1964525457527618213, 2311975956889987270, 2660161679401574496, 3003598614762508932, 3337542161823223934, 3658000158075290591, 3961714792837667327, 4246121001390568258, 4509288627613574115, 4749854824990372475, 4966952074306211637, 5160136018747717719, 5329316186716993126, 5474691671504893024, 5596693005024973853, 5695930809388262649, 5773151324572695104, 5829198571124984979, 5864982687524653554, 5881453856166159110, 5879581175881248292, 5860335832145006507, 5824677942155362511, 5773546498182723563, 5707851889589743484, 5628470545085008844, 5536241297618171320, 5431963132005407011, 5316394028251691596, 5190250660817865928, 5054208755549679103, 4908903941798604973, 4754932967799233123, 4592855173123244929, 4423194133550966323, 4246439411535278067, 4063048360099310513, 3873447939985947520, 3678036519590376428, 3477185635031065037, 3271241693973150425, 3060527611787597628, 2845344372543312579, 2625972510383697918, 2402673509197214752, 2175691120288564899, 1945252599104490906, 1711569863057174138, 1474840573193268671, 1235249142938255498, 992967677453010604, 748156847311723571, 500966700279264045, 251537414957093226, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14130372634131194841, 31812195075059587454, 46539230936347946861, 58472965299002591795, 67838744819584313241, 74899661304709080734, 79935349815385681024, 83225767908142856089, 85039558723521000256, 85626346758572226041, 85212219444220078606, 83997658516252018068, 82157258982610189168, 79840677313905756597, 77174361846468059983, 74263723552254512899, 71195497107053472208, 68040117857126082838, 64853999898351739225, 61681645615285243703, 58557549923812598409, 55507885502064717956, 52551970701635470936, 49703531524985992050, 46971774609550313206, 44362290814726795298, 41877809709911809542, 39518824709604943365, 37284107298825562551, 35171127090535572673, 33176392594538590715, 31295725709111646320, 29524481167494132160, 27857720534817193328, 26290348882439712817, 24817220972848992799, 23433222664630187904, 22133332282119295726, 20912665873366365624, 19766509586756934485, 18690341814910226392, 17679847268976506526, 16730924743164297011, 15839689995696586658, 15002474897404758276, 14215823773271717492, 13476487677246260661, 12781417189611713914, 12127754203230835255, 11512823065177564000, 10934121359488261818], [12964858931725054322, 12958606875513169564, 12939885890738581150, 12908800546352300780, 12865521911826936175, 12810282953396843091, 12743372492825571600, 12665128079262626654, 12575928158674848295, 12476183924727941173, 12366331204650864500, 12246822681284134981, 12118120687157461993, 11980690736686316643, 11834995895579057448, 11681492027410768011, 11520623909000153794, 11352822169778989148, 11178500985379663155, 10998056440848522272, 10811865472391932990, 10620285296413727849, 10423653238950963225, 10222286885853621828, 10016484482887225043, 9806525524383925340, 9592671478430913774, 9375166605406768962, 9154238834686241252, 8930100671401147172, 8702950111237075824, 8472971546394864715, 8240336650123921205, 8005205230733654118, 7767726048809346854, 7528037593598640652, 7286268816287180658, 7042539819230744245, 6796962501230017857, 6549641159686535576, 6300673051017791287, 6050148911080936392, 5798153437594652800, 5544765736687813454, 5290059735765689767, 5034104564889167926, 4776964908825109061, 4518701331858753945, 4259370577371377248, 3999025844085527186, 3737717040771703630, 3475491021098417813, 3212391800195341198, 2948460754388941034, 2683736805463204562, 2418256590695850506, 2152054619823501950, 1885163419998039294, 1617613669710934583, 1349434322582795288, 1080652721841505188, 811294706244049239, 541384708134099622, 270945844269438758], [47071565916372490784, 46696987318920321723, 46083626319166980673, 45247192745466724225, 44208366700537418241, 42991650900920869626, 41624102108125774752, 40134051589491785072, 38549911133219201791, 36899138226404795517, 35207406637327412012, 33498001561859057582, 31791435278098368079, 30105261956811944368, 28454059488970621469, 26849541385350537844, 25300761773607062668, 23814379808037013135, 22394955017585551708, 21045251093253380353, 19766531518138352567, 18558835743236982697, 17421229040163602730, 16352022639483096066, 15348963336404669417, 14409393529638043898, 13530383798563970130, 12708840764767082329, 11941593259065127733, 11225459836165893742, 10557300534908328341, 9934055540130119357, 9352773111418346781, 8810628838113246477, 8304937981014232171, 7833162382644942858, 7392913176811418356, 6981950307409361620, 6598179676090868441, 6239648576869790245, 5904539940465838628, 5591165799172790948, 5297960291209858110, 5023472448921343329, 4766358955109095689, 4525377003789102617, 4299377363641807158, 4087297712561220908, 3888156288466551091, 3701045883639103929, 3525128196224048677, 3359628542317992595, 3203830924536615227, 3057073447543920247, 2918744067259959695, 2788276657973377242, 2665147380070532120, 2548871330317507119, 2438999456407960676, 2335115717671670847, 2236834474311057227, 2143798088207011650, 2055674719142559822, 1972156301180991340], 614891469123651721, 28277491894137021416, 19668935892979012515, 19605687062143283568, 19605687062143283569, 13244637986616187197⟩
set_option maxRecDepth 100000 in
def SH4a_t1 : List TCell := [⟨0, 1844674407370955161, 7, 12964858931725054322, 12598752309054969483, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12713414437894917505, 11910329902337576446, 34⟩, ⟨3689348814741910323, 5534023222112865484, 20, 12008852659933925648, 10882008940735463636, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10961266244029525423, 9617575241379160824, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9678664499204070216, 8194823118066337076, 30⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8240336650123921205, 6665616150208803764, 28⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6698237649137942613, 5063353671361159867, 24⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5085392366476328165, 3409618961736782201, 20⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3422939672186450576, 1718632568323470738, 15⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1724710705587296295, 1148450271788258532, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1152386174190800467, 766770849816867008, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 769345343658894515, 511668729248274910, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 513363704334512879, 341324814823382667, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 342445486411055284, 227643208355974489, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 228386237060557771, 151803065798774006, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 152296617021103720, 101220803011501534, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 101549043283883864, 67488876538119679, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 67707351975857657, 44996128711453653, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 45141622708934131, 29999335059494368, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 30096262819699317, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a2 : ACell := ⟨6825296494745092096, 7009764859071954944, [0, 757860365834211144, 1511897735282178329, 2258384786277384684, 2993780020011352477, 3714807425398962303, 4418521742910240661, 5102356771976179820, 5764155649404666024, 6402183440935781347, 7015123578997634072, 7602060548282601420, 8162451730465792893, 8696091488435045630, 9203070456016156205, 9683732679148845757, 10138632810418499930, 10568495063891038269, 10974175148855729012, 11356625958904961034, 11716867419407577572, 12055960600632813298, 12374985984259052107, 12675025620080308124, 12957148816430218408, 13222400960197013157, 13471795048829420093, 13706305527332277253, 13926864049574824330, 14134356818743305551, 14329623201584453288, 14513455351751212685, 14686598616769999324, 14849752539480247264, 15003572297487889917, 15148670452924085355, 15285618909620055385, 15414950995906069607, 15537163608937580464, 15652719371117849757, 15762048761211131839, 15865552192498659545, 15963602018169376705, 16056544450371860859, 16144701384258813471, 16228372122169107501, 16307834996017692412, 16383348888171643975, 16455154652723882583, 16523476440252433953, 16588522929969268492, 16650488473697514910, 16709554156432975612, 16765888778396683048, 16819649763510751638, 16870983999162597581, 16920028611988453147, 16966911684226165328, 17011752914975228896, 17054664230470950944, 17095750347238795063, 17135109291751243241, 17172832879968073146, 17209007159905490979], [12718018307487655021, 12700278383817979677, 12670810860316433284, 12629761675522053259, 12577330124907791786, 12513764181997065934, 12439354929837397077, 12354430378084111042, 12259348946451489112, 12154492880268377227, 12040261832677572211, 11917066806044082931, 11785324597913848611, 11645452849306214875, 11497865749066381910, 11342970410019375699, 11181163902104559339, 11012830904852485355, 10838341926058276768, 10658052024389158347, 10472299969779037816, 10281407775597607224, 10085680539597314826, 9885406535549968912, 9680857503478688476, 9472289092848181409, 9259941419544000881, 9044039703640963365, 8824794960639990971, 8602404723937891913, 8377053780747409481, 8148914907511314499, 7918149594089238306, 7684908748690976051, 7449333377744861542, 7211555236686342764, 6971697449090051148, 6729875092704221311, 6486195751829561617, 6240760036159896502, 5993662066707416447, 5744989929803834803, 5494826100427642932, 5243247836279854791, 4990327544135004709, 4736133120046129555, 4480728264994533299, 4224172777557357886, 3966522825126399262, 3707831195156569278, 3448147527856904237, 3187518531664939754, 2925988182769594430, 2663597909870697552, 2400386765286651961, 2136391583446681611, 1871647127731556425, 1606186226557218164, 1340039899529737510, 1073237474437736162, 805806695789904740, 537773825550540175, 269163736675048949, 0], [0, 30162711719660960, 118106818676472563, 259207422112136096, 447911369524708797, 677955060841432073, 942603725833905912, 1234894838836666204, 1547869675858402068, 1874779909474706462, 2209259977917941157, 2545460111195017633, 2878138783330154051, 3202716580746149367, 3515295816329410073, 3812651634883783235, 4092200937776817116, 4351955370469564331, 4590464063776828251, 4806750988163408817, 5000250829955644904, 5170746348732254856, 5318309305566231272, 5443246306358367638, 5546050300284904787, 5627358008645858240, 5687913220926493805, 5728535663669321841, 5750095003055930105, 5753489464017425805, 5739628519607916893, 5709419109562057987, 5663754874670533757, 5603507934855561355, 5529522786995127913, 5442611948957993316, 5343553025829624602, 5233086920951165144, 5111916957029569198, 4980708710680171224, 4840090397216273721, 4690653671452157639, 4532954735044228393, 4367515661852692943, 4194825870389851669, 4015343687057566412, 3829497955971806888, 3637689661099882280, 3440293534531272671, 3237659631261272069, 3030114856144474417, 2817964432892693291, 2601493308336451802, 2380967487798655746, 2156635299475792493, 1928728587296182455, 1697463832917749798, 1463043208414759445, 1225655561845798831, 985477338344506182, 742673439671326673, 497398025342311526, 249795258536653515, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6269205180598832139, 23565512256532867715, 38186181653473843683, 50242130817528168108, 59908525891234882299, 67401702396185671926, 72959838543288148849, 76827656039782137683, 79244986841114516068, 80438778629790433883, 80617982715512489008, 79970737292961972022, 78663291628403997360, 76840184635313228506, 74625273930261087903, 72123295252265658752, 69421709062538006208, 66592657259187826422, 63694907004932914645, 60775701092386599447, 57872466360090570432, 55014355084507981847, 52223610711390623511, 49516760320018382093, 46905643181979052104, 44398288786095079589, 41999659624889163328, 39712274543758938364, 37536728039755987864, 35472119923930941872, 33516408484799941667, 31666698885342614508, 29919477107287990400, 28270798396499770477, 26716437903887660784, 25252010078415441096, 23873062359498568209, 22575147833529433399, 21353880756214247430, 20204978188700557741, 19124290439676181584, 18107822536058149269, 17151748550322863317, 16252420282522332247, 15406371520148845199, 14610318870876427931, 13861159974495369225, 13155969744729040452, 12491995163648237040, 11866649046455229451, 11277503108588233560], [12843639398233920420, 12837556164775038770, 12819338880006215009, 12789083933175759878, 12746949166831341201, 12693149845185289362, 12627953345656820660, 12551672867189467773, 12464660480120388018, 12367299845500284781, 12259998910196977463, 12143182843662082713, 12017287429853966164, 11882753070397859247, 11740019498568937743, 11589521252554557829, 11431683913481341781, 11266921080147230563, 11095632028317257312, 10918199987006486519, 10734990956065502649, 10546352987079971868, 10352615851585342891, 10154091025519615939, 9951071925550953668, 9743834340524855523, 9532637009111571199, 9317722302335166159, 9099316976734183269, 8877632970272029144, 8652868218709706412, 8425207474966989464, 8194823118066337080, 7961875941638091943, 7726515914740103974, 7488882909988246294, 7249107395783174560, 7007311090824807736, 6763607580194083661, 6518102893108502179, 6270896043072936488, 6022079531591882973, 5771739816918683146, 5519957749520242528, 5266808976056135267, 5012364313728015793, 4756690096864506238, 4499848497580613379, 4241897822299095812, 3982892785851785858, 3722884764797692587, 3461922031506411568, 3200049970463475719, 2937311278161450398, 2673746147848758196, 2409392440318820607, 2144285841836103829, 1878460010213702958, 1611946709979588588, 1344775937495776216, 1076976036826522631, 808573807088160281, 539594601954230357, 270062421934995866], [45906233535596874585, 45559750670441782404, 44991878951991741439, 44216438564741823379, 43251679695949646150, 42119316442129859874, 40843450408121023757, 39449473724467199178, 37963031842137386228, 36409109264777129347, 34811280098753312360, 33191143594707594194, 31567945619102544409, 29958372040365471398, 28376490047016614322, 26833808240545418950, 25339425180190026874, 23900237839919772021, 22521185084156566227, 21205505831009283605, 19954996321542817128, 18770255356320074401, 17650910210129759558, 16595819070025969425, 15603248252704532290, 14671024207653375828, 13796661501381234272, 12977468715921268060, 12210634588373757399, 11493296861663965948, 10822596288024964278, 10195718087526886647, 9609922960685738892, 9062569520328035034, 8551129766586095785, 8073198995231153601, 7626501312612205460, 7208891735066315649, 6818355678659373588, 6453006496427593891, 6111081593649322521, 5790937545149586381, 5491044549989451307, 5209980485817483968, 4946424765444409466, 4699152149796771834, 4467026632474962754, 4248995480074699267, 4044083487839624837, 3851387490913892832, 3670071156462235192, 3499360070391181349, 3338537123652010874, 3186938196569283292, 3043948134857339529, 2908997007586473802, 2781556635037839047, 2661137372898145947, 2547285138397025713, 2439578663626392168, 2337626961279315154, 2241066988308912417, 2149561493459673418, 2062797035205375595], 614891469123651721, 28529984069733906771, 19733706451156572524, 19668935892979012514, 19668935892979012515, 13140700400866840155⟩
set_option maxRecDepth 100000 in
def SH4a_t2 : List TCell := [⟨0, 1844674407370955161, 7, 12843639398233920420, 12485284067721026001, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12598752309054969487, 11812336742809561977, 34⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11910329902337576450, 10802736940383146638, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10882008940735463640, 9556183074281910756, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9617575241379160828, 8148914907511314499, 30⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8194823118066337080, 6632620409495067916, 28⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6665616150208803768, 5041015643454264126, 24⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5063353671361159871, 3396095909560207214, 20⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3409618961736782205, 1712454536113594028, 15⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1718632568323470742, 1144448295355037370, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1148450271788258536, 764152569811829168, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 766770849816867012, 509944688149407047, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 511668729248274914, 340184823387554775, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 341324814823382671, 226887325848682479, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 227643208355974493, 151300957139834818, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 151803065798774010, 100886863016853163, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 101220803011501538, 67266603623415036, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 67488876538119683, 44848104114154000, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44996128711453657, 29900720681859109, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29999335059494372, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a3 : ACell := ⟨7009764859071954944, 7194233223398817792, [0, 738459510320812193, 1473381496980352412, 2201312540774695491, 2918962814490803904, 3623276786681736294, 4311491807195618715, 4981182333397690641, 5630288760856431912, 6257130988773767939, 6860407853846619396, 7439184323096098068, 7992868810023518423, 8521183175721041174, 9024127936021067443, 9501944974962116490, 9955079727254850042, 10384144397368305932, 10789883379121776283, 11173141662758878327, 11534836688612884748, 11875933838396463736, 12197425548819044068, 12500313883617295388, 12785596301651567800, 13054254301418921951, 13307244596970379557, 13545492478341693427, 13769887023956263879, 13981277857140279557, 14180473169340662004, 14368238765486154899, 14545297919814982303, 14712331861846707830, 14869980741055510466, 15018844944715183478, 15159486666161107593, 15292431640394577569, 15418170980718693920, 15537163064197903253, 15649835425466153007, 15756586628070272031, 15857788090414252604, 15953785849734517784, 16044902252627672308, 16131437564683978421, 16213671494937026132, 16291864633281314021, 16366259800868937351, 16437083314886839638, 16504546170130715018, 16568845140507913493, 16630163804082955026, 16688673495577132507, 16744534190390005265, 16797895324259043231, 16848896552641252660, 16897668453808766196, 16944333179516087752, 16989005056933271827, 17031791145357162920, 17072791751019926216, 17112100903116567122, 17149806793975551219], [12599979051308480275, 12582692159066320858, 12553972319274237431, 12513954728774960908, 12462824242373304929, 12400811236745380336, 12328186668989315669, 12245256563854860667, 12152356170627417593, 12049844020489521257, 11938096091200108338, 11817500252317025986, 11688451125362941183, 11551345453351086840, 11406578036226962062, 11254538255366210582, 11095607182648348470, 10930155248301231835, 10758540426522455824, 10581106888222127111, 10398184065233099426, 10210086069040702330, 10017111408554897879, 9819542954837590179, 9617648105292137241, 9411679105050619290, 9201873488725447508, 8988454611016922992, 8771632239681668210, 8551603188944324314, 8328551975514159266, 8102651482931435192, 7874063623028142279, 7642939985875988489, 7409422471754344894, 7173643900450220135, 6935728594650191585, 6695792935347650613, 6453945888111366786, 6210289499782570604, 5964919365722190236, 5717925068147640810, 5469390586405383565, 5219394680243088526, 4968011247291835356, 4715309656059447425, 4461355055783166390, 4206208664503547476, 3949928036709873429, 3692567311877125376, 3434177445170857446, 3174806421543349336, 2914499454385411916, 2653299169835722153, 2391245777785504253, 2128377230552220531, 1864729370132777880, 1600336064885384319, 1335229336430159810, 1069439477502286810, 802995161438106420, 535923543924243522, 268250357592613799, 0], [0, 28638177000795905, 112165826735089722, 246271961471010979, 425803708927688346, 644957831028726264, 897491387205070319, 1176936979880167863, 1476809002866685250, 1790789572173660545, 2112885895550886449, 2437554227843160607, 2759788808721750762, 3075176946879734519, 3379923502127959674, 3670849362891857871, 3945369169096398497, 4201453607466759978, 4437581258533416754, 4652684354789468924, 4846092051831659433, 5017474024444756203, 5166786451585701490, 5294221793442916221, 5400163212143844927, 5485144050046064061, 5549812449347729672, 5594900961007469222, 5621200833871288416, 5629540580334104799, 5620768367878539083, 5595737773481880056, 5555296449483491273, 5500277276614358320, 5431491616080485458, 5349724313151704686, 5255730146323097668, 5150231456568221866, 5033916729101899380, 4907439934634434386, 4771420467979403790, 4626443549018551406, 4473060974565567191, 4311792129856434337, 4143125185539458319, 3967518420478886678, 3785401622757392522, 3597177531283801533, 3403223288677559288, 3203891882875579331, 2999513560424737688, 2790397198888918002, 2576831629389586334, 2359086903164153460, 2137415498294704805, 1912053464538721568, 1683221505573351336, 1451125999020736265, 1215959955416171293, 977903917864890322, 737126804549380823, 493786696531981074, 248031573475425971, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16106058368926098597, 30537002173453803171, 42620411714904415787, 52488407072868965025, 60316145836020035607, 66304400045862378199, 70665334936337455614, 73611502524888637475, 75347800799067199706, 76066001990397383839, 75941394002679558580, 75131080340725343172, 73773522542014941199, 71988967079017079735, 69880463191816305734, 67535240906612135586, 65026274919629385662, 62413907936723259362, 59747445982637594166, 57066668651593559858, 54403220296983459070, 51781864979553454310, 49221599834167390821, 46736629487395445243, 44337209214391967761, 42030367445093849192, 39820519635930140582, 37709985890842437753, 35699424402242306804, 33788192050340899737, 31974642534688449856, 30256371343993836150, 28630415785769834519, 27093417251205781725, 25641751915705070836, 24271635188967429857, 22979204437025695919, 21760583802058529682, 20611934339620200235, 19529492170245296711, 18509596895103973903, 17548712145051161141, 16643439810753950437, 15790529230809086986, 14986882387753838956, 14229555972242134811, 13515761017764974214, 12842860677220109282, 12208366604129184865, 11609934311714681571], [12723941592084617581, 12718018307487655025, 12700278383817979681, 12670810860316433288, 12629761675522053263, 12577330124907791790, 12513764181997065938, 12439354929837397081, 12354430378084111046, 12259348946451489116, 12154492880268377231, 12040261832677572215, 11917066806044082935, 11785324597913848615, 11645452849306214879, 11497865749066381914, 11342970410019375703, 11181163902104559343, 11012830904852485359, 10838341926058276772, 10658052024389158351, 10472299969779037820, 10281407775597607228, 10085680539597314830, 9885406535549968916, 9680857503478688480, 9472289092848181413, 9259941419544000885, 9044039703640963369, 8824794960639990975, 8602404723937891917, 8377053780747409485, 8148914907511314503, 7918149594089238310, 7684908748690976055, 7449333377744861546, 7211555236686342768, 6971697449090051152, 6729875092704221315, 6486195751829561621, 6240760036159896506, 5993662066707416451, 5744989929803834807, 5494826100427642936, 5243247836279854795, 4990327544135004713, 4736133120046129559, 4480728264994533303, 4224172777557357890, 3966522825126399266, 3707831195156569282, 3448147527856904241, 3187518531664939758, 2925988182769594434, 2663597909870697556, 2400386765286651965, 2136391583446681615, 1871647127731556429, 1606186226557218168, 1340039899529737514, 1073237474437736166, 805806695789904744, 537773825550540179, 269163736675048953], [44796903543181442789, 44475780640637510784, 43949029663855149506, 43228846290719493900, 42331382623180851225, 41275930846758742943, 40084006984028091205, 38778408216878124967, 37382310776476045746, 35918462485373911095, 34408507474917049273, 32872463210690142977, 31328354071818863068, 29791992907594063666, 28276892968680692650, 26794287398317718060, 25353231586825584809, 23960764383553435731, 22622106593149448574, 21340878592862270694, 20119322674458330701, 18958519390547036922, 17858590487271975110, 16818883786780219820, 15838137598746758705, 14914623913498722584, 14046270822299786668, 13230765403304281933, 12465638787902800434, 11748335359155842027, 11076268098769605365, 10446862046484315322, 9857587708756615484, 9305986084456431393, 8789686787185114073, 8306420552738846658, 7854027236589263002, 7430460236277480074, 7033788120580934220, 6662194112416846674, 6313973955535470811, 5987532595132589739, 5681380018104000819, 5394126528087986030, 5124477671960656949, 4871228986388743053, 4633260693852039566, 4409532445824352962, 4199078185313579420, 4001001180638228870, 3814469266242958324, 3638710313753441709, 3473007946689798510, 3316697504755289772, 3169162257944196985, 3029829866500555889, 2898169079705731467, 2773686664331885859, 2655924552171078727, 2544457195175476670, 2438889116294047139, 2338852643962205992, 2244005818311325622, 2154030457450076815], 614891469123651721, 28778084498141646850, 19799983802861905564, 19733706451156572523, 19733706451156572524, 13039363149928715213⟩
set_option maxRecDepth 100000 in
def SH4a_t3 : List TCell := [⟨0, 1844674407370955161, 7, 12723941592084617581, 12373018383401227288, 32⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12485284067721026005, 11714918166177631699, 35⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11812336742809561981, 10723508457468198943, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10802736940383146642, 9494540077334823809, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9556183074281910760, 8102651482931435192, 30⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8148914907511314503, 6599277618562779552, 29⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6632620409495067920, 5018395543682339602, 25⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5041015643454264130, 3382380247468811567, 20⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3396095909560207218, 1706180751026299281, 15⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1712454536113594032, 1140382867252131072, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1144448295355037374, 761492193744950699, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 764152569811829172, 508192682957262485, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 509944688149407051, 339026235981494435, 8⟩, ⟨18082363721241329664, 18203823472226861056, 64, 340184823387554779, 226119067438475233, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 226887325848682483, 150790607586121088, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 151300957139834822, 100547433421841314, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 100886863016853167, 67040672912554733, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 67266603623415040, 44697641859904102, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44848104114154004, 29800481570637514, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29900720681859113, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a4 : ACell := ⟨7194233223398817792, 7378701587725680640, [0, 720026427248259282, 1436773098981106189, 2147034431554465636, 2847749310060527959, 3536063994928343120, 4209384790827623829, 4865418513529663044, 5502199772955004561, 6118105055093956501, 6711854431387963176, 7282502381305318305, 7829419647622768133, 8352268253394063642, 8850971820284101423, 9325683182109424181, 9776751034136294349, 10204687045738892916, 10610134532373656165, 10993839463758153465, 11356624299637815882, 11699364904220847260, 12022970599363752386, 12328367273554328890, 12616483363856970869, 12888238464631009197, 13144534282800518542, 13386247647792303323, 13614225288765984483, 13829280107218928444, 14032188695280059443, 14223689875809947661, 14404484067457397088, 14575233304454826698, 14736561766101573115, 14889056693953183360, 15033269595390157399, 15169717650389013034, 15298885254019145367, 15421225640591681775, 15537162546695202095, 15647091879795543805, 15751383366884956392, 15850382164063213071, 15944410413127542977, 16033768735427053061, 16118737656566825495, 16199578958171891975, 16276536954966331578, 16349839696993764358, 16419700097991833961, 16486316991809580129, 16549876119384914934, 16610551049230901498, 16668504034656152588, 16723886811100636900, 16776841337031253004, 16827500481834084229, 16875988664080228268, 16922422443443806935, 16966911069425530243, 17009556989891917377, 17050456322285903118, 17089699290204435327], [12483423930049352741, 12466567549887098552, 12438558573750604556, 12399522481233075013, 12349631037555020653, 12289098627010937534, 12218177856865493421, 12137154631320669523, 12046342902885650864, 11946079301934859606, 11836717826881990308, 11718624750495598471, 11592173865972288710, 11457742162800564611, 11315705989982868214, 11166437734900710844, 11010303021307679073, 10847658410218294122, 10678849572861548619, 10504209895012892148, 10324059466281019695, 10138704405559234172, 9948436474089762923, 9753532929718020505, 9554256579308454510, 9350855990439715017, 9143565827991330596, 8932607285776945623, 8718188587759947156, 8500505537468848268, 8279742097932487269, 8056070987742461308, 7829654281716594535, 7600644007097868634, 7369182728306436761, 7135404115003692984, 6899433489665550185, 6661388352035953976, 6421378878778404106, 6179508397397227625, 5935873834092506636, 5690566135670252233, 5443670665976407472, 5195267577579952065, 4945432159614074691, 4694235162809615603, 4441743102833874134, 4188018543090432406, 3933120358150079373, 3677103978975916626, 3420021621082698995, 3161922496735752994, 2902853012251886757, 2642856951416292930, 2381975645977694265, 2120248134130551032, 1857711307839310290, 1594400049806385761, 1330347360833519227, 1065584478275895686, 800140986240213857, 534044918132076125, 267322852114687707, 0], [0, 27226315098266484, 106661212061442640, 234276955861122838, 405280609694069891, 614283046478480692, 855485030013653425, 1122868082576331278, 1410378575930442546, 1712095254318931754, 2022372870714316507, 2335957396408992475, 2648070982451914161, 2954467224418506327, 3251459131716576300, 3535923458859600589, 3805285738089386696, 4057490541358225484, 4290961308618871365, 4504553630139585012, 4697505274858967267, 4869385606273789795, 5020046389756971725, 5149575415054574301, 5258253859684670492, 5346517912408805681, 5414924859494465128, 5464123602070693178, 5494829408938699012, 5507802602988118935, 5503830818475308978, 5483714439654340605, 5448254829074607830, 5398244968489538361, 5334462160650158862, 5257662471659041819, 5168576627656752863, 5067907114036476954, 4956326258554492171, 4834475110643855604, 4702962957404261762, 4562367341902449113, 4413234471557639097, 4256079923626515887, 4091389571346899246, 3919620668397480707, 3741203041248802361, 3556540348983017589, 3366011378499328422, 3169971349931596836, 2968753212795202147, 2762668918038890951, 2552010654968071611, 2337052045070784487, 2118049287238396149, 1895242250833847547, 1668855514609013061, 1439099350683458078, 1206170653731644628, 970253816236144049, 731521551193614216, 490135664043704718, 246247775857936707, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9373905408281260415, 23548371352110727222, 35580031633124802479, 45564361936560045903, 53640525787503436442, 59975816109360021332, 64752594697565639958, 68157867358731462007, 70375383526822889420, 71579995056643915707, 71933931199115941075, 71584625095553155881, 70663742690653634508, 69287102311590528233, 67555220708196149212, 65554271120256561344, 63357285947489414393, 61025478130192178913, 58609590280034490214, 56151208837048493416, 53684002578528233276, 51234861475328243009, 48824924087304960094, 46470490296655159547, 44183821992175444196, 41973838019107684521, 39846711856427641276, 37806381519996204075, 35854981459386925895, 33993205977770026848, 32220613149187669409, 30535877473456660285, 28936998692071096906, 27421473354069388927, 25986434911187679245, 24628767362510938007, 23345196774341972996, 22132364377197842601, 20986884389435354650, 19905389233333536235, 18884564389841942522, 17921174776909071595, 17012084227201912040, 16154269378003430340, 15344829063301063274, 14580990110162232744, 13860110283547784723, 13179678991388557322, 12537316251214268705, 11930770327541337890], [12605750579463087773, 12599979051308480279, 12582692159066320862, 12553972319274237435, 12513954728774960912, 12462824242373304933, 12400811236745380340, 12328186668989315673, 12245256563854860671, 12152356170627417597, 12049844020489521261, 11938096091200108342, 11817500252317025990, 11688451125362941187, 11551345453351086844, 11406578036226962066, 11254538255366210586, 11095607182648348474, 10930155248301231839, 10758540426522455828, 10581106888222127115, 10398184065233099430, 10210086069040702334, 10017111408554897883, 9819542954837590183, 9617648105292137245, 9411679105050619294, 9201873488725447512, 8988454611016922996, 8771632239681668214, 8551603188944324318, 8328551975514159270, 8102651482931435196, 7874063623028142283, 7642939985875988493, 7409422471754344898, 7173643900450220139, 6935728594650191589, 6695792935347650617, 6453945888111366790, 6210289499782570608, 5964919365722190240, 5717925068147640814, 5469390586405383569, 5219394680243088530, 4968011247291835360, 4715309656059447429, 4461355055783166394, 4206208664503547480, 3949928036709873433, 3692567311877125380, 3434177445170857450, 3174806421543349340, 2914499454385411920, 2653299169835722157, 2391245777785504257, 2128377230552220535, 1864729370132777884, 1600336064885384323, 1335229336430159814, 1069439477502286814, 802995161438106424, 535923543924243526, 268250357592613803], [43739656443702561292, 43441482170593169010, 42951993061124843877, 42281983203251864094, 41445787211249616951, 40460587904261493819, 39345633968935557232, 38121427974121566468, 36808940692780972456, 35428897988077194921, 34001173619428810516, 32544307393005924522, 31075154989667053299, 29608664877551918813, 28157769662653341935, 26733374194019113257, 25344420445516828431, 23998009115146048355, 22699559388481888780, 21452990795522558469, 20260914031035634738, 19124820612035446944, 18045264043749767230, 17022027600642699051, 16054275833092445694, 15140688477101279948, 14279576607551883901, 13468981689984697893, 12706758714641838916, 11990644901811412936, 11318315605586706294, 10687429061899817195, 10095661564902623466, 9540734543623403001, 9020434870893005559, 8532629585031170416, 8075276052858258062, 7646428457487263010, 7244241360380490481, 6866970966553909738, 6512974615356260186, 6180708926753297716, 5868726953724476058, 5575674624105648064, 5300286698705868265, 5041382425472662422, 4797861030604221364, 4568697155623447698, 4352936323464871580, 4149690495630313852, 3958133765613519401, 3777498220363801002, 3607069990945737160, 3446185505242504287, 3294227949114017832, 3150623937499301584, 3014840393248727248, 2886381628741683817, 2764786623388675115, 2649626488770524086, 2540502112298683952, 2437041969782403352, 2338900097074356721, 2245754210967174258], 614891469123651721, 29021979307622766223, 19867752868445992018, 19799983802861905563, 19799983802861905564, 12940661827636336963⟩
set_option maxRecDepth 100000 in
def SH4a_t4 : List TCell := [⟨0, 1844674407370955161, 7, 12605750579463087773, 12261961601923167897, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12373018383401227292, 11618114585615464246, 35⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11714918166177631703, 10644377664997422448, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10723508457468198947, 9432695809279730106, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9494540077334823813, 8056070987742461308, 30⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8102651482931435196, 6565614348183795949, 29⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6599277618562779556, 4995510370693162291, 25⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5018395543682339606, 3368481613323658676, 21⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3382380247468811571, 1699815332042317013, 15⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1706180751026299285, 1136256598146085520, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1140382867252131076, 758791405340080110, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 761492193744950703, 506413811911658938, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 508192682957262489, 337849774268333815, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 339026235981494439, 225338909650013816, 8⟩, ⟨18203823472226861056, 18284797006054424576, 64, 226119067438475237, 150272332806497462, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 150790607586121092, 100202723785473775, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 100547433421841318, 66811223719461014, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 67040672912554737, 44544834650671606, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44697641859904106, 29698679450702082, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29800481570637518, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a5 : ACell := ⟨7378701587725680640, 7563169952052543488, [0, 702490517136902394, 1401934620427542119, 2095351508819550155, 2779888340749461995, 3452876337724596697, 4111878206331860254, 4754725156713970361, 5379542599976522447, 5984764406579702422, 6569136321549151192, 7131709701503074591, 7671827131231808063, 8189101688459654296, 8683391670645450357, 9154772507948055779, 9603507399541285573, 10030017964584895920, 10434855928429092025, 10818676596217058131, 11182214619244771994, 11526262346013516376, 11851650875287646990, 12159233793233193366, 12449873478152785269, 12724429789801880367, 12983750920256561621, 13228666164193216276, 13459980363022214606, 13678469785050325626, 13884879218971771900, 14079920077530641339, 14264269329900711919, 14438569103554022051, 14603426818006385138, 14759415733107182127, 14907075813057706918, 15046914823895879025, 15179409596731016462, 15305007401611306608, 15424127387684937386, 15537162054436528078, 15644478726422632492, 15746421010274913326, 15843310217961399408, 15935446744556929086, 16023111392220059769, 16106566634835598611, 16186057819973372862, 16261814306533284115, 16334050537778167822, 16402967050470749700, 16468751421588946155, 16531579154644902832, 16591614508018997375, 16649011267974781767, 16703913469172594905, 16756456065571263454, 16806765554617542719, 16854960557586761736, 16901152358867599645, 16945445406888668862, 16987937779272253851, 17028721614677162910], [12368338285714556756, 12351891533673418356, 12324559242916428855, 12286458081454027499, 12237747922856068035, 12178628587170480443, 12109335920422559063, 12030137383483982363, 11941327329127059142, 11843222142190019186, 11736155403807038884, 11620473219146201216, 11496529821880733292, 11364683540432417942, 11225293183233607690, 11078714874674156613, 10925299351248871662, 10765389709346662656, 10599319582290488527, 10427411714450276524, 10249976894070463524, 10067313203308426585, 9879705543253732021, 9687425392793252435, 9490730762565257159, 9289866308448630725, 9085063572691198712, 8876541324608572928, 8664505976573240073, 8449152054618979797, 8230662706316831020, 8009210231585212362, 7784956624758221044, 7558054118553850132, 7328645722573537235, 7096865750650646906, 6862840332777544248, 6626687908510029805, 6388519699705079306, 6148440161222564481, 5906547408841129689, 5662933624127175392, 5417685436375635816, 5170884282030829958, 4922606742211376064, 4672924859118841148, 4421906432217136913, 4169615295138453219, 3916111574309864698, 3661451930309356110, 3405689782956377025, 3148875521124623192, 2891056698237160605, 2632278214369155819, 2372582485843659369, 2112009603162929638, 1850597478073106237, 1588381980514745379, 1325397066166653433, 1061674895246226396, 797245943186580864, 532139103769470523, 266381785253539008, 0], [0, 25916295623696071, 101551340339259932, 223133784882077363, 386195331250946980, 585720394821764117, 816310990997601269, 1072356445254495373, 1348198051080276551, 1638280194591672051, 1937281458255884434, 2240221498651260616, 2542541769255214573, 2840160191175230449, 3129501505474657469, 3407506197464734010, 3671621566227122442, 3919778775156061475, 4150359646073647924, 4362156646331325631, 4554329057273240176, 4726357782136955991, 4878000712692193733, 5009250069000549288, 5120292681380473684, 5211473810337511751, 5283264801339570080, 5336234642749591587, 5371025328978527479, 5388330817215634997, 5388879294834639299, 5373418436269997948, 5342703314429263446, 5297486635507938881, 5238510981705094401, 5166502769356319359, 5082167657053798170, 4986187166973004026, 4879216311168494540, 4761882041907782724, 4634782370486590330, 4498486022034296826, 4353532514425287162, 4200432567565663932, 4039668765131957810, 3871696404466585795, 3696944481983650447, 3515816771320215484, 3328692959793138019, 3135929815690743976, 2937862364728059501, 2734805058792445919, 2527052924053476639, 2314882678738796910, 2098553813501430799, 1878309629422652894, 1654378230392970094, 1426973467964132272, 1196295837828458781, 962533327909518347, 725862218683396823, 486447836828373719, 244445263652691114, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3311486756667508313, 17176942948571076318, 29091311668915744273, 39119111306624949355, 47368264498970997113, 53976319337570040193, 59098576791749927459, 62898346930091754214, 65539327054240821461, 67179941967924246542, 67969398729232345169, 68045170609186531238, 67531622872036032461, 66539513552599688878, 65166135451705197488, 63495903673424453301, 61601231201106665753, 59543570230296818034, 57374527680977407011, 55136988940961707842, 52866204528942942557, 50590810458105816009, 48333765251720576816, 46113195481293182292, 43943148008505565700, 41834251389096438590, 39794291629695210075, 37828709079736419982, 35941024010852834776, 34133198635109702824, 32405943130679728602, 30758972819878106273, 29191223082051072288, 27701027954882875053, 26286267731785024495, 24944490232785836672, 23673009832043625898, 22468987778252557203, 21329496850148037721, 20251572949250868162, 19232255844423707077, 18268620944608339007, 17357803683214372689, 16497017845580766811, 15683568955205499280, 14914863650659775220, 14188415829174887177, 13501850201064899718, 12852903788057492592, 12239425805259271935], [12489051280720311379, 12483423930049352745, 12466567549887098556, 12438558573750604560, 12399522481233075017, 12349631037555020657, 12289098627010937538, 12218177856865493425, 12137154631320669527, 12046342902885650868, 11946079301934859610, 11836717826881990312, 11718624750495598475, 11592173865972288714, 11457742162800564615, 11315705989982868218, 11166437734900710848, 11010303021307679077, 10847658410218294126, 10678849572861548623, 10504209895012892152, 10324059466281019699, 10138704405559234176, 9948436474089762927, 9753532929718020509, 9554256579308454514, 9350855990439715021, 9143565827991330600, 8932607285776945627, 8718188587759947160, 8500505537468848272, 8279742097932487273, 8056070987742461312, 7829654281716594539, 7600644007097868638, 7369182728306436765, 7135404115003692988, 6899433489665550189, 6661388352035953980, 6421378878778404110, 6179508397397227629, 5935873834092506640, 5690566135670252237, 5443670665976407476, 5195267577579952069, 4945432159614074695, 4694235162809615607, 4441743102833874138, 4188018543090432410, 3933120358150079377, 3677103978975916630, 3420021621082698999, 3161922496735752998, 2902853012251886761, 2642856951416292934, 2381975645977694269, 2120248134130551036, 1857711307839310294, 1594400049806385765, 1330347360833519231, 1065584478275895690, 800140986240213861, 534044918132076129, 267322852114687711], [42730927928866456484, 42453570374992132007, 41997924531262836529, 41373571071334839253, 40593265251206759221, 39672347700822649714, 38628074410439196928, 37478915675058672127, 36243870816598612269, 34941838223664635884, 33591070189321908546, 32208730864841760162, 30810564876795429107, 29410674889794446082, 28021399290478592364, 26653276435045894365, 25315079410965004389, 24013904655423452708, 22755298582032322183, 21543408113723673329, 20381143275436280564, 19270342422649041368, 18211933024588390286, 17206083027216715542, 16252339608578984636, 15349753581387676067, 14496988806562256431, 13692416791353530201, 12934197202353809132, 12220345375692467718, 11548788100249912295, 10917409025700690736, 10324085039963599046, 9766714897805164974, 9243241285275595329, 8751667389282434809, 8290068919354226196, 7856602407354741176, 7449510495656059408, 7067124818084569878, 6707866982350473875, 6370248078157318265, 6052867061574202645, 5754408302919498887, 5473638531486231883, 5209403364956195586, 4960623573296514934, 4726291195333270969, 4505465600141272153, 4297269564049458603, 4100885416700732561, 3915551295577120021, 3740557537146816361, 3575243223829740574, 3418992898905825198, 3271233455962397718, 3131431205206374046, 2999089115714329244, 2873744230260601869, 2754965247586955731, 2642350265722757532, 2535524679122411810, 2434139221867599708, 2337868148913275050], 614891469123651721, 29261842317193940994, 19936998436188154962, 19867752868445992017, 19867752868445992018, 12844631938024096134⟩
set_option maxRecDepth 100000 in
def SH4a_t5 : List TCell := [⟨0, 1844674407370955161, 7, 12489051280720311379, 12152118000828864382, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12261961601923167901, 11521962227087922484, 35⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11618114585615464250, 10565394904960698330, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10644377664997422452, 9370697360079229929, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9432695809279730110, 8009210231585212362, 31⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8056070987742461312, 6531656522787798881, 29⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6565614348183795953, 4972376840073860962, 25⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4995510370693162295, 3354409538400479009, 21⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3368481613323658680, 1693362369614402229, 16⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1699815332042317017, 1132072083575542286, 11⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1136256598146085524, 756051879738136374, 9⟩, ⟨17626887730900238336, 17900173545007218688, 63, 758791405340080114, 504609168138619216, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 506413811911658942, 336656156756015912, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 337849774268333819, 224547327012815144, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 225338909650013820, 149746447186566423, 8⟩, ⟨18284797006054424576, 18338778628931715072, 64, 150272332806497466, 99852942831680909, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 100202723785473779, 66578394810307648, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 66811223719461018, 44389774827214047, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44544834650671610, 29595375807864281, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29698679450702086, 0, 8⟩]
set_option maxRecDepth 100000 in
def SH4a_a6 : ACell := ⟨7563169952052543488, 7747632510958011679, [0, 685788393003353425, 1368742104828343595, 2046084665387921439, 2715153262765466158, 3373448895761901584, 4018679137817031095, 4648792002135243739, 5262000058905124045, 5856794620249403026, 6431950411558240304, 6986521640014642800, 7519830723809754396, 8031451150833164775, 8521186003123315094, 8989043635152947708, 9435211858967586000, 9860031797779784929, 10263972350006040791, 10647605981247329520, 11011586349742003969, 11356628082767398420, 11683488863456494459, 11992953861439695109, 12285822445495180288, 12562897048929194362, 12824974014612942175, 13072836222035025844, 13307247289076915335, 13528947142592667697, 13738648760947815361, 13937035905731015593, 14124761676768331247, 14302447742743175057, 14470684118001962382, 14630029373718050211, 14781011187992494059, 14924127154404299991, 15059845781858452467, 15188607630301577915, 15310826537041455383, 15426890897122733922, 15537164968607778000, 15641990179830058131, 15741686420870302143, 15836553305789389084, 15926871395663703906, 16012903375323605383, 16094895178996429510, 16173077061892145421, 16247664616220531529, 16318859731260628476, 16386851497973355840, 16451817059304798060, 16513922407811265736, 16573323132581605172, 16630165117665390936, 16684585194360727428, 16736711749791402635, 16786665294225602805, 16834558989569929069, 16880499141423260593, 16924585657003289117, 16966912471170864683], [12254710842476059235, 12238654303656475800, 12211966896289510687, 12174757280015302144, 12127174502067284078, 12069405092880523090, 12001669561490132078, 11924218437277343907, 11837328012653972008, 11741295939328629443, 11636436820243577701, 11523077922092849579, 11401555111797016790, 11272209096665528995, 11135382024216908782, 10991414475337970283, 10840642864763630685, 10683397246404407708, 10519999508090391811, 10350761930770652823, 10175986080813589468, 9995962000368841865, 9810967659286001474, 9621268632345770050, 9427117967085787610, 9228756209893415707, 9026411560956123464, 8820300131840432743, 8610626282710638389, 8397583019353225137, 8181352433143745315, 7962106169819362577, 7740005915370798883, 7515203889531942522, 7287843339228842479, 7058059025967171420, 6825977702509496420, 6591718575345013392, 6355393750409994653, 6117108660301905483, 5876962471867489975, 5635048473556770426, 5391454442340367617, 5146262990304122671, 4899551891277789332, 4651394388036609334, 4401859480747029669, 4151012197420113112, 3898913847196271322, 3645622257319438953, 3391191994673199967, 3135674572750197727, 2879118644913110549, 2621570184783564710, 2363072654567018707, 2103667162088835583, 1843392607281015259, 1582285818821608910, 1320381681590636262, 1057713255568109109, 794311886762087215, 530207310717969893, 265427749124756591, 0], [0, 24698595286424706, 96799562114357786, 212764298058880541, 368418146923441733, 559083361809144875, 779725654977958150, 1025105493883742611, 1289925684183711912, 1568967881508977298, 1857212286323918176, 2149936655513480295, 2442792672118003679, 2731859453187632733, 3013675407868273185, 3285250712204735611, 3544063331710561942, 3788041830866904698, 4015538222433927854, 4225293903722659235, 4416401376928352482, 4588264023033616300, 4740555747398970015, 4873181879275727860, 4986242312773579673, 5079997537430698555, 5154837927695317427, 5211256441270370863, 5249824711339462447, 5271172399968971330, 5275969601449336788, 5264912037091395074, 5238708759793072270, 5198072081256874104, 5143709441844655336, 5076316958511086026, 4996574406807581454, 4905141416150758895, 4802654681632008223, 4689726019374646318, 4566941115009100480, 4434858835738986600, 4294010995449735119, 4144902479270858788, 3988011648961384434, 3823790963538033616, 3652667760844953950, 3475045155433311606, 3291303016348718148, 3101798995382806913, 2906869582193019159, 2706831167580882254, 2501981100279195829, 2292598725953676931, 2078946399881645480, 1861270467022644062, 1639802205024367854, 1414758727181481479, 1186343843544249017, 954748879308905934, 720153450355071051, 482726196363201058, 242625472377297747, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11380057748549999624, 23123511290446176053, 33132994998470937738, 41489500553930948525, 48304327827216728759, 53708386736177563153, 57843190596183257251, 60853610415421852147, 62882313412045494019, 64065717080137163197, 64531242197297399503, 64395633039375073327, 63764120326006832526, 62730223351874167278, 61376015663540542606, 59772708751534225704, 57981437420130241547, 56054156942398939662, 54034584916920451159, 51959139666780690562, 49857842213659281586, 47755160696300831774, 45670785060304102690, 43620326422405390689, 41615940177471779422, 39666875088104813654, 37779952630542930164, 35959982058836901210, 34210117226035662151, 32532161349156272289, 30926825763715309027, 29393948388056791752, 27932677184061028446, 26541623413624193152, 25218988987398042105, 23962671708955829616, 22770351749838299278, 21639562258188934551, 20567746610553875207, 19552304464306891710, 18590628456328815778, 17680133119941610974, 16818277353807841721, 16002581570311639583, 15230640473479161506, 14500132264480667282, 13808824943062584228, 13154580263003398758, 12535355806256638800], [12373828484135611475, 12368338285714556760, 12351891533673418360, 12324559242916428859, 12286458081454027503, 12237747922856068039, 12178628587170480447, 12109335920422559067, 12030137383483982367, 11941327329127059146, 11843222142190019190, 11736155403807038888, 11620473219146201220, 11496529821880733296, 11364683540432417946, 11225293183233607694, 11078714874674156617, 10925299351248871666, 10765389709346662660, 10599319582290488531, 10427411714450276528, 10249976894070463528, 10067313203308426589, 9879705543253732025, 9687425392793252439, 9490730762565257163, 9289866308448630729, 9085063572691198716, 8876541324608572932, 8664505976573240077, 8449152054618979801, 8230662706316831024, 8009210231585212366, 7784956624758221048, 7558054118553850136, 7328645722573537239, 7096865750650646910, 6862840332777544252, 6626687908510029809, 6388519699705079310, 6148440161222564485, 5906547408841129693, 5662933624127175396, 5417685436375635820, 5170884282030829962, 4922606742211376068, 4672924859118841152, 4421906432217136917, 4169615295138453223, 3916111574309864702, 3661451930309356114, 3405689782956377029, 3148875521124623196, 2891056698237160609, 2632278214369155823, 2372582485843659373, 2112009603162929642, 1850597478073106241, 1588381980514745383, 1325397066166653437, 1061674895246226400, 797245943186580868, 532139103769470527, 266381785253539012], [41767563564757234031, 41509131372512305857, 41084290221790949539, 40501566878144100211, 39772340086934109277, 38910337419750977562, 37931059771170964243, 36851174661696630023, 35687917601668516224, 34458535312087834968, 33179796747542010950, 31867588918869921785, 30536605661472447068, 29200129667182608009, 27869901879964671183, 26556067995230480908, 25267189263373866592, 24010303846976837741, 22791025276684988002, 21613665720099282599, 20481373472284903913, 19396276003841145011, 18359621842006374203, 17371916361738998345, 16433048138630407826, 15542403824216544884, 14698970542305073565, 13901425590747406448, 13148213797950031900, 12437613264047827626, 11767790450098872436, 11136845699157463224, 10542850310450397441, 9983876266882630461, 9458019656506073676, 8963418745634750521, 8498267566312222962, 8060825781948711363, 7649425497705142413, 7262475590201152187, 6898464046486262036, 6555958725997564715, 6233606891750717249, 5930133798095223376, 5644340571519085378, 5375101577542521727, 5121361429941947897, 4882131767620241377, 4656487898635907416, 4443565389518219772, 4242556660385509194, 4052707631975025238, 3873314458979168795, 3703720374624127942, 3543312663843901210, 3391519776371615497, 3247808586316510939, 3111681801087814295, 2982675519672332714, 2860356938109601674, 2744322198402943241, 2634194375946250285, 2529621599743735644, 2430275299178728120], 614891469123651721, 29497828761201970266, 20007702927767395468, 19936998436188154961, 19936998436188154962, 12751308846656896544⟩
set_option maxRecDepth 100000 in
def SH4a_t6 : List TCell := [⟨0, 1844674407370955161, 7, 12373828484135611475, 12043493413065830961, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12152118000828864386, 11426496474028440963, 35⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11521962227087922488, 10486609369370964780, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10565394904960698334, 9308591365015855528, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9370697360079229933, 7962106169819362577, 31⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8009210231585212366, 6497430479870891562, 29⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6531656522787798885, 4949012104322171678, 25⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4972376840073860966, 3340173886117155654, 21⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3354409538400479013, 1686826127493515005, 16⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1693362369614402233, 1127832034977705302, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1132072083575542290, 753275369342946216, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 756051879738136378, 502779896229182202, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 504609168138619220, 335446136231805806, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 336656156756015916, 223744816892535524, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 224547327012815148, 149213280327679018, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 149746447186566427, 99498309424330519, 8⟩, ⟨18338778628931715072, 18374766744020451328, 64, 99852942831680913, 66342331709425298, 8⟩, ⟨18374766744020451328, 18398759187250151424, 64, 66578394810307652, 44232559234889300, 8⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44389774827214051, 29490635130658264, 8⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29595375807864285, 0, 8⟩]
def SH4a_L : List (ACell × List TCell) := [(SH4a_a0, SH4a_t0), (SH4a_a1, SH4a_t1), (SH4a_a2, SH4a_t2), (SH4a_a3, SH4a_t3), (SH4a_a4, SH4a_t4), (SH4a_a5, SH4a_t5), (SH4a_a6, SH4a_t6)]

set_option maxRecDepth 100000 in
theorem SH4a_pre0 : cellPre SH4a_a0 SH4a_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre1 : cellPre SH4a_a1 SH4a_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre2 : cellPre SH4a_a2 SH4a_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre3 : cellPre SH4a_a3 SH4a_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre4 : cellPre SH4a_a4 SH4a_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre5 : cellPre SH4a_a5 SH4a_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_pre6 : cellPre SH4a_a6 SH4a_t6 = true := by decide +kernel
def SH4a_S0_0 : List (ACell × List TCell) := [(SH4a_a0, SH4a_t0), (SH4a_a1, SH4a_t1)]
def SH4a_S0_1 : List (ACell × List TCell) := [(SH4a_a2, SH4a_t2), (SH4a_a3, SH4a_t3)]
def SH4a_S0_2 : List (ACell × List TCell) := [(SH4a_a4, SH4a_t4), (SH4a_a5, SH4a_t5)]
def SH4a_S0_3 : List (ACell × List TCell) := [(SH4a_a6, SH4a_t6)]
theorem SH4a_split0 : SH4a_L = SH4a_S0_0 ++ SH4a_S0_1 ++ SH4a_S0_2 ++ SH4a_S0_3 := rfl
set_option maxRecDepth 100000 in
theorem SH4a_c0_0 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_c0_1 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_c0_2 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_c0_3 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S0_3) zc zs 10 0 c s) = true := by decide +kernel
def SH4a_S10_0 : List (ACell × List TCell) := [(SH4a_a0, SH4a_t0), (SH4a_a1, SH4a_t1), (SH4a_a2, SH4a_t2), (SH4a_a3, SH4a_t3), (SH4a_a4, SH4a_t4)]
def SH4a_S10_1 : List (ACell × List TCell) := [(SH4a_a5, SH4a_t5), (SH4a_a6, SH4a_t6)]
theorem SH4a_split10 : SH4a_L = SH4a_S10_0 ++ SH4a_S10_1 := rfl
set_option maxRecDepth 100000 in
theorem SH4a_c10_0 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_c10_1 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S10_1) zc zs 10 10 c s) = true := by decide +kernel
def SH4a_S20_0 : List (ACell × List TCell) := [(SH4a_a0, SH4a_t0), (SH4a_a1, SH4a_t1), (SH4a_a2, SH4a_t2), (SH4a_a3, SH4a_t3), (SH4a_a4, SH4a_t4), (SH4a_a5, SH4a_t5)]
def SH4a_S20_1 : List (ACell × List TCell) := [(SH4a_a6, SH4a_t6)]
theorem SH4a_split20 : SH4a_L = SH4a_S20_0 ++ SH4a_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH4a_c20_0 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_c20_1 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH4a_S30_0 : List (ACell × List TCell) := [(SH4a_a0, SH4a_t0), (SH4a_a1, SH4a_t1), (SH4a_a2, SH4a_t2), (SH4a_a3, SH4a_t3), (SH4a_a4, SH4a_t4), (SH4a_a5, SH4a_t5), (SH4a_a6, SH4a_t6)]
theorem SH4a_split30 : SH4a_L = SH4a_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH4a_c30_0 : (match rot SH4a_z0c SH4a_z0s SH4a_z0c SH4a_z0s, zpow SH4a_z0c SH4a_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4a_S30_0) zc zs 6 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_gm : (SH4a_L.all fun x => x.2.all fun t => decide (t.G ≤ 36)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4a_cov : aCover 6456360425798343065 7747632510958011679 SH4a_L = true := by decide +kernel

theorem SH4a_preAll : ∀ x ∈ SH4a_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH4a_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH4a_pre0
  · exact SH4a_pre1
  · exact SH4a_pre2
  · exact SH4a_pre3
  · exact SH4a_pre4
  · exact SH4a_pre5
  · exact SH4a_pre6

theorem SH4a_gmAll : ∀ x ∈ SH4a_L, ∀ t ∈ x.2, t.G ≤ 36 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH4a_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH4a_cenAll : ∀ x ∈ SH4a_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 36 := SH4a_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 36) by omega) with h | h | h | h
  · rw [SH4a_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S0_0 10 0 SH4a_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S0_1 10 0 SH4a_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S0_2 10 0 SH4a_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S0_3 10 0 SH4a_c0_3 x hx t ht g (by omega) (by omega) hg
  · rw [SH4a_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S10_0 10 10 SH4a_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S10_1 10 10 SH4a_c10_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH4a_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S20_0 10 20 SH4a_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S20_1 10 20 SH4a_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH4a_split30] at hx
    exact slice_range_sound SH4a_z0c SH4a_z0s SH4a_base_cos SH4a_base_sin SH4a_S30_0 6 30 SH4a_c30_0 x hx t ht g (by omega) (by omega) hg

theorem SH4a_cover : WDB234SI.CellsCover (7 / 20) (21 / 50) :=
  cover_of_kernel2 SH4a_L 6456360425798343065 7747632510958011679 (7 / 20) (21 / 50) (by norm_num [vz, D]) (by norm_num [vz, D]) SH4a_preAll SH4a_cenAll SH4a_cov

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def SH4b_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH4b_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH4b_base_sin : (SH4b_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH4b_z0s).lo) (vz (SH4b_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH4b_z0s, vz, D]; norm_num) (by simp only [SH4b_z0s, vz, D]; norm_num)
  exact h
lemma SH4b_base_cos : (SH4b_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH4b_z0c).lo) (vz (SH4b_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH4b_z0c, vz, D]; norm_num) (by simp only [SH4b_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH4b_a0 : ACell := ⟨7747632510958011678, 7932100083636502528, [0, 669861095227251734, 1337080086696729487, 1999066658676454671, 2653331723366906362, 3297532354081520070, 3929510408406791733, 4547323515956234458, 5149267650568790868, 5733891060977024853, 6299999844120328253, 6846655870426914093, 7373168085187685687, 7879078405448544708, 8364143512723267605, 8828313823921608857, 9271710828135788765, 9694603829498514164, 10097386959334053652, 10480557134120880872, 10844693454794262836, 11190438378364897759, 11518480851099728478, 11829541476376706851, 12124359699827626829, 12403682927698461685, 12668257448554082635, 12918821000097464058, 13156096808458022995, 13380788923545246933, 13593578678064023023, 13795122107108922512, 13986048177927940920, 14166957693943288661, 14338422752296304487, 14500986649229399910, 14655164141977361726, 14801441989166259580, 14940279703818964545, 15072110463863609017, 15197342134536409785, 15316358365317294732, 15429519731122701655, 15537164893509716135, 15639611762731726025, 15737158645740431561, 15830085368760131497, 15918654365967908339, 16003111728188739707, 16083688207439017977, 16160600174697111152, 16234050529507818279, 16304229560992641232, 16371315760585696357, 16435476587384861821, 16496869187432326880, 16555641068545690387, 16611930732533180055, 16665868266763546056, 16717575897138509678, 16767168504546296507, 16814754106869369224, 16860434308586638286, 16904304719957166037], [12142519945933001582, 12126835572870719107, 12100763463077160582, 12064404981478032691, 12017899297889074574, 11961420792301152983, 11895175914950268219, 11819399627300049216, 11734351557899609891, 11640312006537493578, 11537577922219596001, 11426458966803028118, 11307273758434839162, 11180346369118308862, 11046003130436869940, 10904569782084135260, 10756368980390404513, 10601718169140841107, 10440927802949814778, 10274299904314813573, 10102126929042783968, 9924690910709803601, 9742262852799219452, 9555102336760567224, 9363457315053498793, 9167564059937393278, 8967647241038541502, 8763920107327693332, 8556584751879588865, 8345832440519554118, 8131843988088765342, 7914790168512214748, 7694832147091846789, 7472121925452662893, 7246802791337909398, 7019009766987478877, 6788870051155038981, 6556503450941974333, 6322022800569864040, 6085534364998361554, 5847138226941973485, 5606928656366203201, 5364994461968171222, 5121419324484776022, 4876282111936580799, 4629657177120043435, 4381614637814960324, 4132220640287086271, 3881537606745491045, 3629624467466792400, 3376536878329393046, 3122327424514766454, 2867045811133426292, 2610739041523556572, 2353451583952892796, 2095225527431375137, 1836100727314994867, 1576114941351448338, 1315303956786750137, 1053701709119666152, 791340393058351612, 528250566201412534, 264461245934123101, 0], [0, 23564677657830345, 92372985492161572, 203098214608880368, 351832062442454354, 534203129391340674, 745507550106506086, 980844217907773389, 1235247335280511768, 1503809895478819591, 1781793008682611223, 2064717537244095620, 2348436105745988447, 2629185038662286988, 2903617032523928731, 3168816323176708284, 3422298742499641487, 3661999391691001512, 3886250734615398210, 4093753792774055767, 4283544864100094181, 4454959847168155878, 4607597877492687386, 4741285609202630118, 4856043128289853491, 4952052177823112537, 5029627118102863115, 5089188836967258073, 5131241664659594551, 5156353228782695939, 5165137101706793163, 5158238038908722651, 5136319575951345512, 5100053738650569196, 5050112620704925667, 4987161591790541662, 4911853913752373684, 4824826560655766731, 4726697058308474421, 4618061179127051740, 4499491348005328623, 4371535633557997410, 4234717216404743006, 4089534241847606612, 3936459978317052496, 3775943215345494580, 3608408845650842168, 3434258585290153482, 3253871793905343376, 3067606363965928844, 2875799653753541563, 2678769443758695680, 2476814900292206237, 2270217533561127984, 2059242140320257315, 1844137723572040702, 1625138383726393193, 1402464177213741770, 1176321939826808323, 946906073098354422, 714399292845251383, 478973339659432572, 240789651633661582, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6116521530565750572, 17645854430656847423, 27585142809275696982, 35992319889823495644, 42955671807252267050, 48584271547899718430, 52999731901432683861, 56329400517170342916, 58700984175416057129, 60238497803246246094, 61059379963640017329, 61272592282008972917, 60977517306591900752, 60263480352883554615, 59209740077092934403, 57885815452624376367, 56352040420818609946, 54660259796128779585, 52854599921933924172, 50972264603593222023, 49044320907395586841, 47096450677497385076, 45149652394549905222, 43220884643735403694, 41323647346688033510, 39468500387287168194, 37663521631568352197, 35914707867037461759, 34226323080709184021, 32601198930185841856, 31040992373003999411, 29546405310023746517, 28117370846918953552, 26753210441425161981, 25452765824390541911, 24214509188925495249, 23036634753742080807, 21917134436821579273, 20853860031463175726, 19844573962529881617, 18886990417769605730, 17978808397194217511, 17117738001293298874, 16301521084327880303, 15527947229729703906, 14794865858226638045, 14100195153238614448, 13441928379958026304, 12818138082120012364], [12260070416809383791, 12254710842476059240, 12238654303656475805, 12211966896289510692, 12174757280015302149, 12127174502067284083, 12069405092880523095, 12001669561490132083, 11924218437277343912, 11837328012653972013, 11741295939328629448, 11636436820243577706, 11523077922092849584, 11401555111797016795, 11272209096665529000, 11135382024216908787, 10991414475337970288, 10840642864763630689, 10683397246404407713, 10519999508090391816, 10350761930770652828, 10175986080813589473, 9995962000368841870, 9810967659286001479, 9621268632345770054, 9427117967085787615, 9228756209893415712, 9026411560956123468, 8820300131840432748, 8610626282710638394, 8397583019353225142, 8181352433143745319, 7962106169819362582, 7740005915370798888, 7515203889531942527, 7287843339228842484, 7058059025967171425, 6825977702509496424, 6591718575345013396, 6355393750409994657, 6117108660301905488, 5876962471867489980, 5635048473556770430, 5391454442340367621, 5146262990304122676, 4899551891277789336, 4651394388036609338, 4401859480747029674, 4151012197420113116, 3898913847196271326, 3645622257319438957, 3391191994673199972, 3135674572750197732, 2879118644913110554, 2621570184783564714, 2363072654567018711, 2103667162088835587, 1843392607281015264, 1582285818821608914, 1320381681590636266, 1057713255568109114, 794311886762087220, 530207310717969898, 265427749124756595], [40846356486867611283, 40605170023064104450, 40208430505228881232, 39663746364599392206, 38981293034228881280, 38173381884411443665, 37253964493226343396, 36238106398578030801, 35141463313024675999, 33979788696718024918, 32768495452008410544, 31522287327193388294, 30254868346985600357, 28978731991997193946, 27705026445641518913, 26443488268688130928, 25202434375210966427, 23988801025881883426, 22808218480483786876, 21665110674762458360, 20562810526271360837, 19503682984399401825, 18489249527081240101, 17520309331166575699, 16597053715784696224, 15719171630743175450, 14885944919161964513, 14096332831200440945, 13349045823484490144, 12642609073302852920, 11975416396729591106, 11345775413618879581, 10751944875297291019, 10192165084541352392, 9664682310019605858, 9167768043050194216, 8699733874219771111, 8258942689248864164, 7843816803280816933, 7452843574488735386, 7084578964096855786, 6737649442101986018, 6410752576893152453, 6102656592802211462, 5812199132213335070, 5538285417825264841, 5279885975476115829, 5036034048022935515, 4805822805518668773, 4588402435765137962, 4382977181694898957, 4188802377446250409, 4005181522994083682, 3831463427386320233, 3667039442663158214, 3511340804102841863, 3363836087284491919, 3224028788365256122, 3091455030748977124, 2965681398819506402, 2846302897491950368, 2732941034889583337, 2625242024391562248, 2522875101541341075], 614891469123651721, 29730104857693350103, 20079855045735879860, 20007702927767395467, 20007702927767395468, 12660730556470531991⟩
set_option maxRecDepth 100000 in
def SH4b_t0 : List TCell := [⟨0, 1844674407370955161, 7, 12260070416809383791, 11936082246471671809, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 12043493413065830966, 11331740596686659232, 35⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11426496474028440968, 10408059723268045907, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10486609369370964784, 9246416512925700824, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9308591365015855533, 7914790168512214748, 31⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7962106169819362582, 6462958783064123084, 30⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6497430479870891566, 4925430888807776458, 26⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4949012104322171683, 3325783105869236591, 21⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3340173886117155659, 1680210240936349005, 16⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1686826127493515009, 1123538759590513957, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1127832034977705307, 750463363259486843, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 753275369342946220, 500926967871082998, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 502779896229182206, 334220351351128383, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 335446136231805810, 222931801063158849, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 223744816892535528, 148673111654723639, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 149213280327679023, 99139009072208637, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 99498309424330523, 66103157746807740, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 66342331709425302, 44073269941652991, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44232559234889304, 29384512064249819, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29490635130658269, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a1 : ACell := ⟨7932100083636502528, 8116568447963365376, [0, 654656302239890877, 1306846035361119516, 1954148826425562506, 2594234692704742047, 3224904385940924715, 3844124329791508269, 4450054986156617594, 5041071937399944005, 5615779434745446801, 6173016595387787132, 6711856797945833032, 7231601105593065533, 7731766728998754335, 8212071629082274659, 8672416363398343007, 9112864216298846262, 9533620540920599847, 9935012099403743084, 10317467033311882629, 10681495942521501182, 11027674407740656470, 11356627165644914564, 11669014039665467930, 11965517644599812273, 12246832818570180926, 12513657689442306029, 12766686252048066884, 13006602314632776835, 13234074665140682270, 13449753307770272321, 13654266625516444530, 13848219333377666527, 14032191098110710328, 14206735712759652150, 14372380726851267258, 14529627445555036680, 14678951222863202630, 14820801984713952306, 14955604927830346758, 15083761348832231682, 15205649565908458019, 15321625902060722868, 15432025704720101908, 15537164381477471871, 15637338435849099467, 15732826490507962603, 15823890288335314379, 15910775664065089424, 15993713481278367881, 16072920531121073214, 16148600390422654347, 16220944237936730479, 16290131628249875264, 16356331223549083792, 16419701483933721375, 16480391317330779231, 16538540690345712031, 16594281201573997465, 16647736619026682603, 16699023383399723052, 16748251078952754668, 16795522873767013162, 16840935931131763921], [12031753117521978497, 12016424076617830564, 11990939647513407653, 11955394536751929070, 11909918884834070306, 11854675942641893561, 11789859252071473142, 11715689439724575383, 11632410740016919596, 11540287364520175813, 11439599828532431410, 11330641334975754219, 11213714301205636207, 11089127097697755935, 10957191050260532441, 10818217740596523084, 10672516624608746445, 10520392974426953839, 10362146139040815103, 10198068109761497551, 10028442370396936455, 9853543007799786020, 9673634056036748501, 9488969046508292187, 9299790736594130538, 9106330990510747633, 8908810787777563517, 8707440336775394767, 8502419273165513188, 8293936925281628146, 8082172630908696187, 7867296092050644681, 7649467756318094510, 7428839215410951782, 7205553612818237131, 6979746054308527436, 6751544016046214426, 6521067746253625204, 6288430657261929608, 6053739705571041408, 5817095758187023481, 5578593944040969095, 5338323989731133873, 5096370539184183091, 4852813457114374915, 4607728116382497358, 4361185669529221975, 4113253304888747058, 3863994487785505962, 3613469187385569094, 3361734089820473998, 3108842798229042375, 2854846020376022400, 2599791744508238030, 2343725404101904981, 2086690032140999708, 1828726405547770784, 1569873180364064581, 1310167018257230757, 1049642704897883175, 788333260729437019, 526270044621686623, 263482850873168146, 0], [0, 22507056399165732, 88242740622855957, 194073762788519100, 336334053063877689, 510930681469847541, 713460625506702311, 939331929694609894, 1183882996258211904, 1442494439008022303, 1710688997419940011, 1984216291265347735, 2259120541996087201, 2531790659132638614, 2798993185814492625, 3057889455163948977, 3306038904620642350, 3541390837501856028, 3762267041154630402, 3967337613684567045, 4155592165335861694, 4326308293047229611, 4479018918112197912, 4613479759416409869, 4729637911738567514, 4827602225234255003, 4907615946753160348, 4970031889037832711, 5015290239301672215, 5043899000932327079, 5056416976505747940, 5053439141772628457, 5035584223656271100, 5003484275813653243, 4957776038760168378, 4899093874389160915, 4828064074023496059, 4745300352613711418, 4651400357572890871, 4546943037690045694, 4432486734639165281, 4308567876143022610, 4175700165431434077, 4034374175998753508, 3885057273688600625, 3728193799780194712, 3564205459047975736, 3393491865783219297, 3216431208596571441, 3033381001570190644, 2844678895108308828, 2650643524755073924, 2451575380413078917, 2247757681902318224, 2039457249736272338, 1826925362439304040, 1610398593758563188, 1390099624796635218, 1166238027462780416, 939011016758081619, 708604170313890217, 475192114328556751, 238939175624347801, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1346195195038855328, 12627084006047743811, 22452962301345241952, 30862153673910819112, 37922888557283552708, 43724808734975102625, 48371477305973363276, 51974052764018794395, 54646162023191283855, 56499919105017495162, 57642979930900079386, 58176493421149572787, 58193798550239019838, 57779720210773311940, 57010328656792134012, 55953043970388063475, 54666985523216311890, 53203484812093762926, 51606697109256487234, 49914262421097478236, 48157979032162274319, 46364463425804858215, 44555778780960305964, 42750020791769096293, 40961854521227056899, 39202999658447427356, 37482664157682106310, 35807928021614405165, 34184080143256684144, 32614911798193949631, 31102970709255553924, 29649779689353284263, 28256023782762571155, 26921709629326299231, 25646300513586305983, 24428830263414631894, 23267998852782767333, 22162252256268303850, 21109848808855378401, 20108914049739158762, 19157485776580666652, 18253550808375809306, 17395074750840903590, 16580025877120694820, 15806394077283705287, 15072205690763161475, 14375534914770565030, 13714512376872769965, 13087331369557893174], [12147754962099377333, 12142519945933001586, 12126835572870719111, 12100763463077160586, 12064404981478032695, 12017899297889074578, 11961420792301152987, 11895175914950268223, 11819399627300049220, 11734351557899609895, 11640312006537493582, 11537577922219596005, 11426458966803028122, 11307273758434839166, 11180346369118308866, 11046003130436869944, 10904569782084135264, 10756368980390404517, 10601718169140841111, 10440927802949814782, 10274299904314813577, 10102126929042783972, 9924690910709803605, 9742262852799219456, 9555102336760567228, 9363457315053498797, 9167564059937393282, 8967647241038541506, 8763920107327693336, 8556584751879588869, 8345832440519554122, 8131843988088765346, 7914790168512214752, 7694832147091846793, 7472121925452662897, 7246802791337909402, 7019009766987478881, 6788870051155038985, 6556503450941974337, 6322022800569864044, 6085534364998361558, 5847138226941973489, 5606928656366203205, 5364994461968171226, 5121419324484776026, 4876282111936580803, 4629657177120043439, 4381614637814960328, 4132220640287086275, 3881537606745491049, 3629624467466792404, 3376536878329393050, 3122327424514766458, 2867045811133426296, 2610739041523556576, 2353451583952892800, 2095225527431375141, 1836100727314994871, 1576114941351448342, 1315303956786750141, 1053701709119666156, 791340393058351616, 528250566201412538, 264461245934123105], [39964783245673422667, 39739343623294480914, 39368289611235650357, 38858427080371737502, 38218876687511979722, 37460703411763367189, 36596488359004101055, 35639871254681673772, 34605091395553449262, 33506551781017615542, 32358426352407655688, 31174324509542900878, 29967021105008294729, 28748254571630793714, 27528591166188663308, 26317349759511078647, 25122579233534529985, 23951079280852385461, 22808455070153248843, 21699196624561551854, 20626774635350349825, 19593745597062393607, 18601860433626266356, 17652172061872017288, 16745138522536088267, 15880719348044594925, 15058463707562775647, 14277589569806405169, 13537053663246406367, 12835612409816191499, 12171874283902546694, 11544344225756054399, 10951460838705941331, 10391627141549205499, 9863235647199654785, 9364688509204621782, 8894413429402295356, 8450875960714942663, 8032588774716032414, 7638118398359906825, 7266089860980794217, 6915189633190356891, 6584167184700184623, 6271835438881003349, 5977070358165419197, 5698809856063228554, 5436052198277290857, 5187854026776104463, 4953328116242358868, 4731640951609084167, 4522010197962506425, 4323702119505579685, 4136028992145280144, 3958346544235555384, 3790051451761220742, 3630578907509365581, 3479400278303331719, 3336020859962505353, 3199977736121272833, 3070837744241230174, 2948195549954014524, 2831671829170021897, 2720911556090262048, 2615582394289049902], 614891469123651721, 29958808092073218421, 20153437679249981925, 20079855045735879859, 20079855045735879860, 12572926695496328608⟩
set_option maxRecDepth 100000 in
def SH4b_t1 : List TCell := [⟨0, 1844674407370955161, 7, 12147754962099377333, 11829886331436729051, 33⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11936082246471671813, 11237722450099155552, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11331740596686659236, 10329787828336173241, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10408059723268045911, 9184214275661896189, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9246416512925700828, 7867296092050644681, 31⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7914790168512214752, 6428266078792220044, 30⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6462958783064123088, 4901649483706015448, 26⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4925430888807776462, 3311246663830549552, 22⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3325783105869236595, 1673518832663166101, 16⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1680210240936349009, 1119194884380829019, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1123538759590513961, 747617561351439810, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 750463363259486847, 499051494180483996, 9⟩, ⟨17900173545007218688, 18082363721241329664, 63, 500926967871083002, 332979533239859455, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 334220351351128387, 222108762730841656, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 222931801063158853, 148126261451675564, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 148673111654723643, 98775254481096546, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 99139009072208641, 65861014364932326, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 66103157746807744, 43912001082028514, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 44073269941652995, 29277069294531557, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29384512064249823, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a2 : ACell := ⟨8116568447963365376, 8301036812290228224, [0, 640126032271191795, 1277945829636241080, 1911194470040303175, 2537687943959529955, 3155359454314418784, 3762291068661127976, 4356739699746491360, 4937156765371150707, 5502201266849851058, 6050746392224887487, 6581880067330227651, 7094900125485512321, 7589304935659730300, 8064780419298588868, 8521184405026178382, 8958529230523749477, 9376963417024335792, 9776753129380288800, 10158264007619312173, 10521943826035263062, 10868306312088349889, 11197916345804715874, 11511376664501222955, 11809316118949784768, 12092379465385096722, 12361218631814482388, 12616485365024006424, 12858825144303650870, 13088872237001441346, 13307245767451420842, 13514546672719480811, 13711355424366426798, 13898230403718775476, 14075706827918011946, 14244296134487612881, 14404485742724282861, 14556739120470240279, 14701496094481331883, 14839173351503919549, 14970165085226068799, 15094843751449086519, 15213560900148874212, 15326648058605355955, 15434417644531765063, 15537163892202209282, 15635163778027433660, 15728677934936277295, 15817951547352069711, 15903215220572522573, 15984685820026363521, 16062567277241938311, 16137051360468276760, 16208318408778011797, 16276538029189107808, 16341869756898813972, 16404463679154490890, 16464461023613995025, 16521994712291797171, 16577189882361670356, 16630164375205783084, 16681029195174371459, 16729888939558976786, 16776842201293084816], [11922395610900885993, 11907406182296841423, 11882483625950210570, 11847716558713345359, 11803226851391357974, 11749167543211349859, 11685720304938958631, 11613092544838029819, 11531514258770441873, 11441234726892136218, 11342519155186653631, 11235645351432923958, 11120900513297879169, 10998578192316878256, 10868975482756378094, 10732390469766341950, 10589119957630098628, 10439457486872998108, 10283691638833085043, 10122104618159505582, 9954971097558165444, 9782557304802851395, 9605120329352528456, 9422907624602606710, 9236156681581083242, 9045094850522510661, 8849939287981517587, 8650897008783106718, 8448165023984003725, 8241930548006868671, 8032371260107454983, 7819655607271368090, 7603943137462369011, 7385384853827084012, 7164123581984806870, 6940294343889918440, 6714024732950207517, 6485435286124320917, 6254639849616386162, 6021745935548169475, 5786855067632438797, 5550063114409049326, 5311460609050746174, 5071133055111066258, 4829161217883293868, 4585621401277355116, 4340585710309878118, 4094122299449359773, 3846295607170399222, 3597166577154267424, 3346792866632809544, 3095229042413184853, 2842526765145926353, 2588734962411349993, 2333899991202052088, 2078065790374257101, 1821274023629896050, 1563564213575971125, 1304973867389189338, 1045538594592996707, 785292217431795693, 524266874303906754, 262493116691233794, 0], [0, 21519043892942459, 84383013062575324, 185635620559106650, 321831647189948357, 489131889851218561, 683407817491853087, 900350389400120190, 1135577626840245212, 1384736081030692392, 1643592209879535181, 1908110740366330751, 2174518226515369732, 2439351101417642707, 2699488478011516525, 2952170720791855144, 3195005363914783550, 3425962291732987630, 3643360247012713278, 3845846723674593533, 4032373173944363830, 4202167253149954933, 4354703573848122451, 4489674173072640523, 4606959633839444125, 4706601559435414957, 4788776885367545618, 4853774333320259504, 4901973164687906483, 4933824276427627545, 4949833595850534096, 4950547669532029382, 4936541300564924545, 4908407063845025423, 4866746517282560039, 4812162924570907032, 4745255309731126877, 4666613672905170138, 4576815209071014239, 4476421385179900174, 4365975745688417794, 4246002330872400763, 4117004606181878081, 3979464813914326696, 3833843670464468750, 3680580343265733117, 3520092651252466387, 3352777441271267560, 3179011100413373720, 2999150170805269172, 2813532039068611194, 2622475677533344047, 2426282418448522655, 2225236745968865854, 2019607093680594017, 1809646637940130268, 1595594079399102493, 1377674406837029059, 1156099638870544904, 931069540300088449, 702772310830830614, 471385244698198327, 237075360368810039, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8037130607723379260, 17714040150424702057, 26083816647835767621, 33197318251738488949, 39126997180014575832, 43960145810401572202, 47793067353421402984, 50726240390792131043, 52860463941586447196, 54293913489211056462, 55120004691322690352, 55425945574383763866, 55291855153883715708, 54790332396013673576, 53986370772835538520, 52937527695510458841, 51694272926874945054, 50300454402677327169, 48793832962586889636, 47206648915756366744, 45566193011915571309, 43895362299518374757, 42213187670757102379, 40535324814156527976, 38874504031162918690, 37240937131462483776, 35642681593499780431, 34085963529363507959, 32575461869125824926, 31114556696442708856, 29705544919735716294, 28349826526775153776, 27048064603380461861, 25800322143780902910, 24606178474249616734, 23464827877335308463, 22375162758808828669, 21335843455412409074, 20345356546703004902, 19402063313771133658, 18504239784255462935, 17650109618160300098, 16837870922730690515, 16065717936532131261, 15331858391939128297, 14634527250207560148, 13971997402804161031, 13342587845267368067], [12036869231286616550, 12031753117521978501, 12016424076617830568, 11990939647513407657, 11955394536751929074, 11909918884834070310, 11854675942641893565, 11789859252071473146, 11715689439724575387, 11632410740016919600, 11540287364520175817, 11439599828532431414, 11330641334975754223, 11213714301205636211, 11089127097697755939, 10957191050260532445, 10818217740596523088, 10672516624608746449, 10520392974426953843, 10362146139040815107, 10198068109761497555, 10028442370396936459, 9853543007799786024, 9673634056036748505, 9488969046508292191, 9299790736594130542, 9106330990510747637, 8908810787777563521, 8707440336775394771, 8502419273165513192, 8293936925281628150, 8082172630908696191, 7867296092050644685, 7649467756318094514, 7428839215410951786, 7205553612818237135, 6979746054308527440, 6751544016046214430, 6521067746253625208, 6288430657261929612, 6053739705571041412, 5817095758187023485, 5578593944040969099, 5338323989731133877, 5096370539184183095, 4852813457114374919, 4607728116382497362, 4361185669529221979, 4113253304888747062, 3863994487785505966, 3613469187385569098, 3361734089820474002, 3108842798229042379, 2854846020376022404, 2599791744508238034, 2343725404101904985, 2086690032140999712, 1828726405547770788, 1569873180364064585, 1310167018257230761, 1049642704897883179, 788333260729437023, 526270044621686627, 263482850873168150], [39120321067079989271, 38909288660160902875, 38561757494074714255, 38083830031194271086, 37483699866895337516, 36771332384178417608, 35958093898149501458, 35056353017887326197, 34079077660697633110, 33039448886056427233, 31950508969419389626, 30824856510904331446, 29674396473580641940, 28510148391344708772, 27342111962727747031, 26179186085505320349, 25029135172547294738, 23898595288022167615, 22793112138344008776, 21717203081837623743, 20674435908471289039, 19667518018769829469, 18698390655551290060, 17768323900519440775, 16878009158854171047, 16027646766580052128, 15217027139488731206, 14445604528946696863, 13712562962172301846, 13016874333876236747, 12357348898367497449, 11732678603880788645, 11141473831345497064, 10582294164095305479, 10053673837127298562, 9554142506248668947, 9082241948377551781, 8636539261936339152, 8215637086453366797, 7818181307434600808, 7442866659321312575, 7088440587985551901, 6753705686059513625, 6437520970214956086, 6138802229663855491, 5856521639712721685, 5589706803046843352, 5337439354299094891, 5098853240050283776, 4873132766358770838, 4659510488861761229, 4457265006073348093, 4265718704388929885, 4084235493182045125, 3912218559967348465, 3749108168651969106, 3594379518185973094, 3447540674258150430, 3308130582898680265, 3175717171801528153, 3049895542743645209, 2930286256550475058, 2816533710549276921, 2708304607288594522], 614891469123651721, 30184071836849488300, 20228434914247221048, 20153437679249981924, 20153437679249981925, 12487934109839609614⟩
set_option maxRecDepth 100000 in
def SH4b_t2 : List TCell := [⟨0, 1844674407370955161, 7, 12036869231286616550, 11724904128261502141, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11829886331436729055, 11144465141299104711, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11237722450099155556, 10251831024050819378, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10329787828336173245, 9122022763316225281, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9184214275661896193, 7819655607271368090, 32⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7867296092050644685, 6393375671492408739, 30⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6428266078792220048, 4877683403319250820, 26⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4901649483706015452, 3296573617024221107, 22⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3311246663830549556, 1666755858597172739, 16⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1673518832663166105, 1114802931744488421, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1119194884380829023, 744739596449858539, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 747617561351439814, 497154542705849320, 10⟩, ⟨17900173545007218688, 18082363721241329664, 63, 499051494180484000, 331724384457074323, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 332979533239859459, 221276166264160027, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 222108762730841660, 147573037534499570, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 148126261451675568, 98407250084409246, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 98775254481096550, 65616037508843421, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 65861014364932330, 43748843133324074, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 43912001082028518, 29168367072652807, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29277069294531561, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a3 : ACell := ⟨8301036812290228224, 8485505176617091072, [0, 626226399395538199, 1250293306928242507, 1870078266302732822, 2483531421514536671, 3088708244006587172, 3683798252332437059, 4267148822773270538, 4837283501761476015, 5392914557382886545, 5932949819148447323, 6456494128938564776, 6962845944802435962, 7451489794249730509, 7922085363395052772, 8374454037610000699, 8808563687421252356, 9224512431962265606, 9622512023750256015, 10002871394644935667, 10365980793649099139, 10712296840702586753, 11042328722511284045, 11356625670336737677, 11655765787339400936, 11940346234891667202, 12210974742607215833, 12468262374362197070, 12712817460642649577, 12945240594343059117, 13166120580899421640, 13376031232743210208, 13575528901086410367, 13765150643792178526, 13945412935574318207, 14116810835233577986, 14279817533495944725, 14434884213840455431, 14582440167193104482, 14722893109323291336, 14856629657093460852, 14984015926324309228, 15105398219933679092, 15221103780203816476, 15331441583565800387, 15436703160210696227, 15537163424199777833, 15633081502608727556, 15724701554660147890, 15812253573829539604, 15895954167602921249, 15976007310965899856, 16052605070856021755, 16125928299749760259, 16196147297315192413, 16263422439669761498, 16327904776264167901, 16389736594789576900, 16449051954794100083, 16505977190911308206, 16560631386761408677, 16613126820695656755, 16663569384625780979, 16712058977220387278], [11814432095222659441, 11799767578177323381, 11775382743857975462, 11741360628871751688, 11697815516209763116, 11644891059257537352, 11582757994435189682, 11511611524196957708, 11431668458773889646, 11343164206675950529, 11246349701000355120, 11141488341759163086, 11028853024679108176, 10908723315257618384, 10781382814269737143, 10647116748287838658, 10506209806810441769, 10358944236818447311, 10205598196317047224, 10046444360838244216, 9881748770989705700, 9711769904851041598, 9536757956176645264, 9356954297761477411, 9172591108742746559, 8983891144829147559, 8791067631268687178, 8594324259608283971, 8393855270812751496, 8189845608974932699, 7982471131566688383, 7771898863880051514, 7558287286937551857, 7341786649675894548, 7122539297606845132, 6900680011422863177, 6676336350140128989, 6449628994361149099, 6220672086099961910, 5989573562354363370, 5756435480242132414, 5521354332053086099, 5284421349017022902, 5045722792959877732, 4805340235326692654, 4563350823299459727, 4319827532938784424, 4074839409438017677, 3828451794703505409, 3580726542570576108, 3331722222036739165, 3081494308945519751, 2830095366590014243, 2577575215727672972, 2323981094509586550, 2069357808830835694, 1813747873605072159, 1557191645457933180, 1299727447321395309, 1041391685395765416, 782218958928519320, 522242163240306974, 261492586408690406, 0], [0, 20594665232181609, 80770719426567976, 177734247510889104, 308241871779688471, 468686097760228130, 655189357240692809, 863701969711853220, 1090099336314709433, 1330274121291990946, 1580219887858100214, 1836103540534789408, 2094324881537907019, 2351562520834560068, 2604806213068216358, 2851376378989059417, 3088932078685863329, 3315469035400284362, 3529309475865036743, 3729085581166646216, 3913718262041569119, 4082392816248317385, 4234532822804555758, 4369773403534009011, 4487934756188986495, 4588996649538545112, 4673074378367486612, 4740396510262273279, 4791284618070895791, 4826135081394368230, 4845402955257045480, 4849587841203844785, 4839221652106502423, 4814858133530147503, 4777063988426160838, 4726411445328340715, 4663472110688625732, 4588811951459916677, 4502987262872217798, 4406541487262224858, 4300002761818515694, 4183882085463157640, 4058672007282712717, 3924845750589835231, 3782856697612047737, 3633138169835396371, 3476103448117950648, 3312145984823391722, 3141639767435517795, 2964939799450812075, 2782382669872594957, 2594287187418168897, 2400955059673492174, 2202671600960949081, 1999706455694103512, 1792314326543673873, 1580735698890708651, 1365197554849745297, 1145914071654588161, 923087300454753508, 696907822608965955, 467555381415976207, 235199487920728132, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3846702897242428774, 13345766533560115588, 21641141714699125117, 28768729471584922008, 34785860136072158653, 39765241941309618204, 43789630028786427440, 46947308865972252289, 49328405156018616057, 51021993922090178531, 52113925210450083573, 52685279382791452443, 52811351582687935092, 52561067197198027084, 51996737010034110914, 51174070868255248958, 50142380265699258801, 48944912021230397347, 47619266377010053003, 46197862882605496100, 44708426137232727310, 43174470780628629665, 41615771110306667440, 40048805481401908184, 38487169368462573876, 36941953798663930333, 35422087959725728019, 33934646286257295973, 32485121360546959605, 31077664634278242254, 29715297374331126378, 28400094430054870932, 27133343467889835328, 25915682266242010996, 24747216543030315560, 23627620625901754661, 22556223089616114160, 21532079290152842791, 20554032530232656977, 19620765402620633955, 18730842679908702831, 17882746954875032202, 17074908085162308204, 16305727360212939400, 15573597186860210848, 14876916982026975855, 14214105865719278265, 13583612663887601929], [11927398101956992825, 11922395610900885997, 11907406182296841427, 11882483625950210574, 11847716558713345363, 11803226851391357978, 11749167543211349863, 11685720304938958635, 11613092544838029823, 11531514258770441877, 11441234726892136222, 11342519155186653635, 11235645351432923962, 11120900513297879173, 10998578192316878260, 10868975482756378098, 10732390469766341954, 10589119957630098632, 10439457486872998112, 10283691638833085047, 10122104618159505586, 9954971097558165448, 9782557304802851399, 9605120329352528460, 9422907624602606714, 9236156681581083246, 9045094850522510665, 8849939287981517591, 8650897008783106722, 8448165023984003729, 8241930548006868675, 8032371260107454987, 7819655607271368094, 7603943137462369015, 7385384853827084016, 7164123581984806874, 6940294343889918444, 6714024732950207521, 6485435286124320921, 6254639849616386166, 6021745935548169479, 5786855067632438801, 5550063114409049330, 5311460609050746178, 5071133055111066262, 4829161217883293872, 4585621401277355120, 4340585710309878122, 4094122299449359777, 3846295607170399226, 3597166577154267428, 3346792866632809548, 3095229042413184857, 2842526765145926357, 2588734962411349997, 2333899991202052092, 2078065790374257105, 1821274023629896054, 1563564213575971129, 1304973867389189342, 1045538594592996711, 785292217431795697, 524266874303906758, 262493116691233798], [38310677066783440926, 38112851573981039083, 37786902787216278170, 37338314954949934154, 36774464754275549066, 36104345207637871993, 35338243651536766283, 34487393626919469336, 33563620511861951798, 32578999040268082264, 31545537919726680707, 30474903044433457872, 29378186775514892683, 28265726857989674224, 27146975089673629562, 26030413063295287781, 24923510263679791833, 23832718513571843207, 22763496148991619722, 21720355248654226022, 20706925604265009871, 19726029763253797266, 18779764281437896696, 17869583191116036236, 16996380545711473900, 16160569694362921527, 15362157638251894146, 14600813410671231260, 13875929902620741588, 13186678930954607516, 12532059627624330256, 11910940429621026186, 11322095083723722373, 10764233161454561795, 10236025619808116506, 9736125952816987363, 9263187466567428418, 8815877182944067250, 8392886840701895345, 7992941420659513211, 7614805577999694481, 7257288321074193430, 6919246234251905039, 6599585503187807432, 6297262964977583767, 6011286373251353241, 5740714039388329233, 5484653985596444428, 5242262723398094586, 5012743751841813164, 4795345853240047681, 4589361250128506362, 4394123675172379318, 4209006395643590185, 4033420225615494366, 3866811551943952075, 3708660394226554370, 3558478514077913691, 3415807585073015797, 3280217431457476492, 3151304341086292805, 3028689455930904356, 2912017241802244607, 2800954037601924582], 614891469123651721, 30406022563025920002, 20304831075961550915, 20228434914247221047, 20228434914247221048, 12405787587086075065⟩
set_option maxRecDepth 100000 in
def SH4b_t3 : List TCell := [⟨0, 1844674407370955161, 7, 11927398101956992825, 11621132453162344474, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11724904128261502145, 11051988659750574044, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11144465141299104715, 10174223437459311907, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10251831024050819382, 9059877683005864496, 34⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9122022763316225285, 7771898863880051514, 32⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7819655607271368094, 6358309997429697319, 31⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6393375671492408743, 4853547702284939158, 27⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4877683403319250824, 3281772803964827628, 22⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3296573617024221111, 1659925195041808245, 17⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1666755858597172743, 1110365376027382719, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1114802931744488425, 741831071357021878, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 744739596449858543, 495237161805416740, 10⟩, ⟨17900173545007218688, 18082363721241329664, 63, 497154542705849324, 330455595119602013, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 331724384457074327, 220434467888082031, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 221276166264160031, 147013742355903353, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 147573037534499574, 98035196768876561, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 98407250084409250, 65368360771817195, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 65616037508843425, 43583885010612254, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 43748843133324078, 29058464610743494, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29168367072652811, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a4 : ACell := ⟨8485505176617091072, 8669973540943953920, [0, 612917241889421773, 1223809552988331310, 1830685280943673234, 2431618063404866585, 3024776391844698952, 3608449709695961581, 4181070249949408314, 4741230078566633435, 5287693085165183606, 5819401928118059767, 6335480177710132087, 6835230093896869992, 7318126616268598767, 7783808230822403700, 8232065414028737125, 8662827346219999106, 9076147542617113681, 9472188981345268492, 9851209223304380838, 10213545927385558954, 10559603073301843891, 10889838118489738264, 11204750238662602450, 11504869735649034607, 11790748641870024565, 12062952507999034192, 12322053328164963003, 12568623534265015631, 12803230976133291084, 13026434796008939726, 13238782102583898845, 13440805350639191514, 13633020335823935912, 13815924719594721692, 13989997005990373360, 14155695899202240709, 14313459978385389189, 14463707633530515855, 14606837213264633336, 14743227342030901400, 14873237370133357641, 14997207925583543941, 15115461541547858861, 15228303337483822541, 15336021735801919483, 15438889199137785382, 15537162976112337636, 15631085845841638843, 15720886853479803571, 15806782030780999050, 15888975097091458493, 15967658137366859675, 16043012254788187700, 16115208196350395039, 16184406950449352488, 16250760316016993130, 16314411443172378495, 16375495345685091693, 16434139385801846895, 16490463732180274093, 16544581791816351371, 16596600616953102672, 16646621288025700684], [11707847155212561936, 11693493781992363335, 11669624037771734971, 11636315836344014698, 11593676486325863170, 11541841000085508210, 11480970027301915399, 11411247484249896609, 11332877956097493316, 11246083951439796012, 11151103086285297102, 11048185269333270395, 10937589952387320313, 10819583499975955496, 10694436721523399460, 10562422598482636129, 10423814228331803664, 10278882997717534788, 10127896988622271878, 9971119614410201993, 9808808477018636028, 9641214432362605495, 9468580848095923811, 9291143036064945484, 9109127840923798161, 8922753366270165891, 8732228820135486296, 8537754462565947455, 8339521639225153696, 8137712886322598168, 7932502093633204279, 7724054713851828250, 7512528007970567794, 7298071317739240981, 7080826357546388133, 6860927519225570924, 6638502184343295191, 6413671039460007211, 6186548390677832663, 5957242474504318283, 5725855762678377405, 5492485259131817474, 5257222787706443249, 5020155269621884509, 4781364990001704708, 4540929853023150535, 4298923625466571311, 4055416168610821393, 3810473658556882149, 3564158795168823013, 3316530999903720730, 3067646602864316739, 2817559019453502756, 2566318917041173587, 2313974372074120701, 2060571018070618633, 1806152184944997958, 1550759030105329269, 1294430661760635279, 1037204254863859717, 779115160104024469, 520197006346316557, 260481796902848265, 0], [0, 19728572866693165, 77385183443533549, 170325210126119408, 295490169376558174, 449484630829308038, 628660933635179535, 829207572865704015, 1047237185567582873, 1278870419120308154, 1520312549195862283, 1767920452462546058, 2018258346450284622, 2268141507695738341, 2514667905513898308, 2755238297476709867, 2987565798990075029, 3209676256725976809, 3419900932357004700, 3616863057611050012, 3799459778428066871, 3966840891105888814, 4118385611756943221, 4253678434021705891, 4372484936492265033, 4474728213934512676, 4560466434199454022, 4629871871084060615, 4683211634818334113, 4720830216610100886, 4743133880555084370, 4750576873061445833, 4743649374102585141, 4722867083303057190, 4688762314358944123, 4641876461094323588, 4582753695355673726, 4511935759070467738, 4429957718595462448, 4337344557708990391, 4234608495285285717, 4122246924085353974, 4000740877659902789, 3870553942694823063, 3732131543973287125, 3585900538312507225, 3432269062263002202, 3271626585993651211, 3104344132625615926, 2930774628347969146, 2751253353990682944, 2566098473400109534, 2375611618017166993, 2180078510559669005, 1979769613717198393, 1774940792336526909, 1565833979760996491, 1352677840837339439, 1135688425662393563, 915069809449750793, 691014714987827167, 463705115067253325, 233312813004099469, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27614105727937045, 9325759331118654732, 17517460372207364565, 24625820149693668805, 30694938205560176348, 35784519843505547816, 39965033422698814037, 43313523989532618882, 45910122804204927017, 47835240957138266980, 49167399962209402851, 49981630641177243434, 50348360998911318446, 50332711348875973499, 49994118173251831767, 49386214996173384744, 48556907270393363467, 47548587717868854647, 46398447889059723400, 45138850384241643380, 43797733916000720158, 42399030057246417642, 40963076100700701983, 39507013014020487675, 38045161111028834359, 36589368894478238935, 35149332683719394413, 33732886240342655813, 32346260754016593806, 30994316343536828570, 29680746744505571362, 28408259161442001232, 27178731412411776492, 25993348531506814567, 24852720952472090447, 23756986301508832353, 22705896698521295675, 21698893318494064177, 20735169808965789742, 19813726003266613741, 18933413217484128459, 18092972275385067832, 17291065271773413078, 16526301962057871877, 15797261554482412840, 15102510581408969911, 14440617436776082358, 13810164087733936073], [11819325899344459844, 11814432095222659445, 11799767578177323385, 11775382743857975466, 11741360628871751692, 11697815516209763120, 11644891059257537356, 11582757994435189686, 11511611524196957712, 11431668458773889650, 11343164206675950533, 11246349701000355124, 11141488341759163090, 11028853024679108180, 10908723315257618388, 10781382814269737147, 10647116748287838662, 10506209806810441773, 10358944236818447315, 10205598196317047228, 10046444360838244220, 9881748770989705704, 9711769904851041602, 9536757956176645268, 9356954297761477415, 9172591108742746563, 8983891144829147563, 8791067631268687182, 8594324259608283975, 8393855270812751500, 8189845608974932703, 7982471131566688387, 7771898863880051518, 7558287286937551861, 7341786649675894552, 7122539297606845136, 6900680011422863181, 6676336350140128993, 6449628994361149103, 6220672086099961914, 5989573562354363374, 5756435480242132418, 5521354332053086103, 5284421349017022906, 5045722792959877736, 4805340235326692658, 4563350823299459731, 4319827532938784428, 4074839409438017681, 3828451794703505413, 3580726542570576112, 3331722222036739169, 3081494308945519755, 2830095366590014247, 2577575215727672976, 2323981094509586554, 2069357808830835698, 1813747873605072163, 1557191645457933184, 1299727447321395313, 1041391685395765420, 782218958928519324, 522242163240306978, 261492586408690410], [37533749678304241771, 37348053075682593286, 37041941584798742681, 36620354672486621314, 36089947362482722663, 35458850882401210208, 34736392321511651880, 33932789987711379597, 33058841265105731032, 32125618542874199078, 31144186494228626129, 30125350994589154281, 29079446663424391534, 28016166743840114905, 26944436076459163277, 25872325468172504413, 24807003899057723547, 23754723768612569504, 22720833709976196733, 21709813312074945568, 20725324278489741476, 19770273008573154844, 18846880209552212295, 17956753852178231537, 17100962499776327532, 16280106723016085912, 15494386929122412667, 14743666467480747471, 14027529317492208086, 13345332020733087407, 12696249794686251025, 12079316969147510584, 11493462029712850043, 10937537646440954371, 10410346120100007686, 9910660702479458815, 9437243248904162144, 8988858646822045847, 8564286439374693896, 8162330031295576169, 7781823829427435010, 7421638633906371442, 7080685560260603994, 6757918738427398964, 6452337002707979143, 6162984757357902638, 5888952176026393671, 5629374869630491344, 5383433136388406320, 5150350889481053298, 4929394341960170884, 4719870514854377700, 4521125622714190634, 4332543380861417404, 4153543270156682873, 3983578787975630936, 3822135708111301039, 3668730367337024027, 3522907992228399640, 3384241076428964943, 3252327815742312854, 3126790606148412399, 3007274607991497340, 2893446378100526598], 614891469123651721, 30624779461242495644, 20382610434426859891, 20304831075961550914, 20304831075961550915, 12326521195957301843⟩
set_option maxRecDepth 100000 in
def SH4b_t4 : List TCell := [⟨0, 1844674407370955161, 7, 11819325899344459844, 11518567064165316135, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11621132453162344478, 10960310509381712974, 37⟩, ⟨3689348814741910323, 5534023222112865484, 20, 11051988659750574048, 10096996489525335231, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10174223437459311911, 8997812680052020017, 35⟩, ⟨7378697629483820646, 9223372036854775808, 32, 9059877683005864500, 7724054713851828250, 32⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7771898863880051518, 6323090766521910816, 31⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6358309997429697323, 4829257066360920851, 27⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4853547702284939162, 3266852898458174076, 23⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3281772803964827632, 1653030663203256752, 17⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1659925195041808249, 1105884659435348899, 12⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1110365376027382723, 738893569270469744, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 741831071357021882, 493300387518632831, 10⟩, ⟨17900173545007218688, 18082363721241329664, 63, 495237161805416744, 329173847449234572, 9⟩, ⟨18082363721241329664, 18203823472226861056, 64, 330455595119602017, 219584118700694705, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 220434467888082035, 146448675010004226, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 147013742355903357, 97659293208135279, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 98035196768876565, 65118116283161845, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 65368360771817199, 43417214658036049, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 43583885010612258, 28947420475873948, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 29058464610743498, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a5 : ACell := ⟨8669973540943953920, 8854441905270816768, [0, 600161735595831890, 1198422157048569629, 1792909919408697062, 2381812521547338953, 2963403062964041285, 3536063994928343120, 4098307164205672067, 4648789666711172031, 5186325260901838820, 5709891317445105325, 6218631486195559741, 6711854431387963176, 7189029113688183121, 7649777180673697440, 8093863067055566478, 8521182407405486105, 8931749334344761978, 9325683182109424181, 9703195047170610440, 10064574581497517101, 10410177316266916886, 10740412739125038560, 11055733279861543943, 11356624299637815882, 11643595128710656149, 11917171157044828968, 12177886950837529872, 12426280344909780733, 12662887445058493325, 12888238464631009197, 13102854314621527041, 13307243865419776588, 13501901800012302802, 13687306982130704293, 13863921267885567574, 14032188695280059443, 14192534992244152480, 14345367350154572375, 14491074415979482041, 14630026462054500518, 14762575697958082316, 14889056693953183360, 15009786889974684144, 15125067168167992168, 15235182470539786690, 15340402446393987231, 15440982116928226090, 15537162546695202095, 15629171513627102885, 15717224171016995369, 15801523696284177713, 15882261922554054417, 15959619950087471801, 16033768735427053061, 16104869656813402202, 16173075054983792463, 16238528748919158793, 16301366526468475720, 16361716610067304875, 16419700097991833961, 16475431381761727310, 16529018540433636380, 16580563712619984186], [11602625305931678130, 11588570164596495742, 11565194273050166496, 11532570833915068546, 11490800734463418064, 11440011019131850445, 11380353019111933944, 11312000201014462220, 11235145802335304334, 11150000323569442662, 11056788945550693572, 10955748936387657188, 10847127105827863216, 10731177356697209965, 10608158373923070413, 10478331482196954001, 10341958694111708463, 10199300962045267517, 10050616639457608371, 9896160150798664265, 9736180863965317438, 9570922155182526995, 9400620653240830262, 9225505648081296238, 9045798647637263273, 8861713066469145885, 8673454029916481042, 8481218278103249124, 8285194155046997144, 8085561669235971072, 7882492613266256232, 7676150731405290615, 7466691925217414088, 7254264488613540193, 7039009364844405230, 6821060419028443583, 6600544720781910209, 6377582832396882379, 6152289098792897095, 5924771936153867356, 5695134116759200381, 5463473048033549774, 5229881044280820474, 4994445589942537145, 4757249593535977338, 4518371631690710575, 4277886182920046456, 4035863850942498811, 3792371577513253395, 3547472844841730078, 3301227867763035033, 3053693775902245321, 2804924786124403251, 2554972365602715290, 2303885385865238844, 2051710268198428142, 1798491120796107795, 1544269868046281448, 1289086372346953520, 1032978548836925612, 775982473419227625, 518132484444205113, 259461278406926201, 0], [0, 18915969212605749, 74207841322441532, 163368564846871927, 283509400292701584, 431429410856226507, 603691959470231025, 796704629929940713, 1006799027059282654, 1230307194250848691, 1463631868209287291, 1703308407318165357, 1946056913328870601, 2188823751182079615, 2428812304327035394, 2663503343183977016, 2890665808791029023, 3108359113765486982, 3314928242680875552, 3508993007178726553, 3689432796527705179, 3855368083157394101, 4006139815902713227, 4141287680194203889, 4260528039988365661, 4363732213074764155, 4450905578255768044, 4522167875375389599, 4577734940280256336, 4617902017514359001, 4643028713407647039, 4653525589778266501, 4649842351727408608, 4632457549708752350, 4601869693914988633, 4558589665873835039, 4503134306025252800, 4436021055253205347, 4357763531428176343, 4268867927797410566, 4169830127591503673, 4061133437759987923, 3943246853744281364, 3816623776230962049, 3681701109608908794, 3538898680182673544, 3388618919947599801, 3231246768841730015, 3067149754828866367, 2896678216939326566, 2720165641523470941, 2537929086494808062, 2350269672299219325, 2157473121793380809, 1959810334198740353, 1757537980866503724, 1550899112790873830, 1340123771686117999, 1125429598038260319, 907022430890963981, 685096895260431264, 459836974025265430, 231416561930177042, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5632130674554931825, 13695928167422577220, 20756572166396197026, 26846648421397508900, 32014327929418223592, 36318993988239849630, 39827390226241170197, 42610345121641822830, 44740080951414472233, 46288080789448417476, 47323464639214857903, 47911813010844705010, 48114371052676877598, 47987566652566079200, 47582779931462331892, 46946307792022451967, 46119474530417422119, 45138847153944416297, 44036521418514113901, 42840451367159560324, 41574801131177153117, 40260302881157756278, 38914609094687647786, 37552630797555168884, 36186856219042365722, 34827646473770119344, 33483506538197515287, 32161331019643258801, 30866625101227930479, 29603701658684050346, 28375855945099308413, 27185519477676329725, 26034394877543586489, 24923573442412947351, 23853637198360532509, 22824747101300959681, 21836718956151624798, 20889088503715737920, 19981167000364442271, 19112088489687316339, 18280849842573526640, 17486344525439878725, 16727390947237291924, 16002756135365759730, 15311175399070254949, 14651368556242578268, 14022053225515776349], [11712636893482905972, 11707847155212561940, 11693493781992363339, 11669624037771734975, 11636315836344014702, 11593676486325863174, 11541841000085508214, 11480970027301915403, 11411247484249896613, 11332877956097493320, 11246083951439796016, 11151103086285297106, 11048185269333270399, 10937589952387320317, 10819583499975955500, 10694436721523399464, 10562422598482636133, 10423814228331803668, 10278882997717534792, 10127896988622271882, 9971119614410201997, 9808808477018636032, 9641214432362605499, 9468580848095923815, 9291143036064945488, 9109127840923798165, 8922753366270165895, 8732228820135486300, 8537754462565947459, 8339521639225153700, 8137712886322598172, 7932502093633204283, 7724054713851828254, 7512528007970567798, 7298071317739240985, 7080826357546388137, 6860927519225570928, 6638502184343295195, 6413671039460007215, 6186548390677832667, 5957242474504318287, 5725855762678377409, 5492485259131817478, 5257222787706443253, 5020155269621884513, 4781364990001704712, 4540929853023150539, 4298923625466571315, 4055416168610821397, 3810473658556882153, 3564158795168823017, 3316530999903720734, 3067646602864316743, 2817559019453502760, 2566318917041173591, 2313974372074120705, 2060571018070618637, 1806152184944997962, 1550759030105329273, 1294430661760635283, 1037204254863859721, 779115160104024473, 520197006346316561, 260481796902848269], [36787602432701514549, 36613064344455744088, 36325217386143819087, 35928519727252894963, 35428987364179675247, 34833986048017419204, 34151986635629730404, 33392297920983336006, 32564791220938858763, 31679630095587510984, 30747016791547107858, 29776964590464672748, 28779102529637350695, 27762516222741045487, 26735625981026234719, 25706101285857186156, 24680808986817327404, 23665791424657113937, 22666269981338899607, 21686669280034890657, 20730657315346277447, 19801197100651925197, 18900605891392939902, 18030618606675695230, 17192452667174705289, 16386872050165182398, 15614248901884509084, 14874621524713705785, 14167747963015938689, 13493154745271014188, 12850180604826413929, 12238015203699506903, 11655733031605620460, 11102322754490598844, 10576712351844588230, 10077790417817390949, 9604424014561405443, 9155473463177584752, 8729804442984985802, 8326297747468475270, 7943857018223067953, 7581414748817914933, 7237936820451181979, 6912425801769397396, 6603923217101846168, 6311510961131324605, 6034312013978590438, 5771490588943440921, 5522251825725661356, 5285841124767662753, 5061543203288212400, 4848680940452748167, 4646614067774388951, 4454737751080728134, 4272481102038166846, 4099305650129852634, 3934703799978875211, 3778197293852217356, 3629335694944014325, 3487694903503765764, 3352875714944417367, 3224502426647305760, 3102221498197922398, 2985700268170765944], 614891469123651721, 30840455005885755394, 20461757216201016082, 20382610434426859890, 20382610434426859891, 12250168635773762344⟩
set_option maxRecDepth 100000 in
def SH4b_t5 : List TCell := [⟨0, 1844674407370955161, 7, 11712636893482905972, 11417202770401860168, 35⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11518567064165316139, 10869445913357814972, 37⟩, ⟨3689348814741910323, 5534023222112865484, 20, 10960310509381712978, 10020179055946678674, 38⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10096996489525335235, 8935859413376021143, 35⟩, ⟨7378697629483820646, 9223372036854775808, 32, 8997812680052020021, 7676150731405290615, 33⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7724054713851828254, 6287738959356779231, 32⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6323090766521910820, 4804825804041233012, 27⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4829257066360920855, 3251822402750486676, 23⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3266852898458174080, 1646076025774344549, 17⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1653030663203256756, 1101363189803471733, 13⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1105884659435348903, 735928652321189925, 10⟩, ⟨17626887730900238336, 17900173545007218688, 63, 738893569270469748, 491345242603871725, 10⟩, ⟨17900173545007218688, 18082363721241329664, 63, 493300387518632835, 327879815136896183, 10⟩, ⟨18082363721241329664, 18203823472226861056, 64, 329173847449234576, 218725564251906317, 9⟩, ⟨18203823472226861056, 18284797006054424576, 64, 219584118700694709, 145878130952631475, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 146448675010004230, 97279735676786165, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 97659293208135283, 64865434584488858, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 65118116283161849, 43248918966427344, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 43417214658036053, 28835292535179736, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 28947420475873952, 0, 9⟩]
set_option maxRecDepth 100000 in
def SH4b_a6 : ACell := ⟨8854441905270816768, 9038904596117680292, [0, 587926423102501609, 1174065290712797623, 1756656094233279854, 2333991470344845164, 2904441461728333320, 3466475163913247628, 4018679137817031095, 4559772151872882559, 5088616014592061084, 5604222452258644330, 6105756163429316864, 6592534331390845759, 7064022990927605366, 7519830723809754396, 7959700199003094041, 8383498082207544361, 8791203820353173216, 9182897766532703687, 9558749056148213620, 9919003581999867312, 10263972350006040791, 10594020432505922998, 10909556675811231500, 11211024264920551536, 11498892202227633936, 11773647719024406040, 12035789608430875528, 12285822445495180288, 12524251643775976636, 12751579286808438329, 12968300666503572979, 13174901457819317339, 13371855459134701577, 13559622829923983016, 13738648760947815361, 13909362516746395641, 14072176795331697608, 14227487355320862849, 14375672866097981731, 14517094941769979680, 14652098324580543108, 14781011187992494059, 14904145533804686533, 15021797661419538699, 15134248690724486283, 15241765123009900950, 15344599426940327723, 15442990638853014152, 15537164968607778000, 15627336403886081536, 15713707307264959622, 15796469001601992975, 15875802340287715643, 15951878259776380462, 16024858312517236501, 16094895178996429510, 16162133158082101535, 16226708635257899662, 16288750528646605044, 16348380712977872983, 16405714421852434263, 16460860628808413151, 16513922407811265736], [11498754181007537948, 11484985137391453642, 11462083129438186422, 11430117019957485264, 11389181774632817000, 11339397079587840245, 11280905645296110831, 11213871251029252128, 11138476589320181407, 11054920972126658869, 10963417959675903736, 10864192969704654000, 10757480919468628883, 10643523946043825069, 10522569242658702151, 10394867040626783574, 10260668758368601227, 10120225331401909138, 9973785730318588573, 9821595667833698680, 9663896491073976219, 9500924251381474459, 9332908940996537960, 9160073883965789979, 8982635267383197198, 8800801798491875200, 8614774473126160184, 8424746441338898951, 8230902956730351808, 8033421396878900245, 7832471343291175371, 7628214710376300413, 7420805914055450274, 7210392071705917744, 6997113226180929887, 6781102587623952888, 6562486787697630613, 6341386141666861718, 6117914914511106203, 5892181587894202575, 5664289125394324898, 5434335233897200550, 5202412619488182315, 4968609236549471516, 4733008529084057606, 4495689663553965006, 4256727752743069716, 4016194070339556391, 3774156256085066057, 3530678511461292403, 3285821785984299678, 3039643954255774730, 2792199983981971249, 2543542095218034019, 2293719911130115824, 2042780600592299190, 1790769012951593677, 1537727805303720435, 1283697562626313164, 1028716911115652890, 772822625069034094, 516049727648103095, 258431585849659388, 0], [0, 18152562936087462, 71222077340471519, 156828521188304516, 272239315606525718, 414432258607650822, 580164759359670648, 766046257522204498, 968610732252917313, 1184386433408953480, 1409960365119034833, 1642035568437500718, 1877479829216464352, 2113365025665299581, 2346996881054552555, 2575935365809618237, 2798006377877241401, 3011305611287752320, 3214195701533701358, 3405297822092988343, 3583478913730895579, 3747835674271665998, 3897676338836146636, 4032501155324594289, 4151982321116407107, 4255944005707828159, 4344342948593686810, 4417249997737465096, 4474832844796802271, 4517340120374958895, 4545086936069772611, 4558441899145876319, 4557815578812009826, 4543650368566947382, 4516411664995513100, 4476580267896406972, 4424645897983748947, 4361101725088617335, 4286439800470746728, 4201147290423446933, 4105703413909445796, 4000576993778603924, 3886224538628118908, 3763088780146450017, 3631597598521503776, 3492163275971082603, 3345182025521361875, 3191033748725774677, 3030081982033476002, 2862673996966490079, 2689141024153365583, 2509798575615968195, 2324946843546421383, 2134871157180726380, 1939842482314817714, 1740117950559095018, 1535941407629401802, 1327543971864772763, 1115144595781349951, 898950624851142753, 679158348864245575, 455953542221185406, 229511990332779433, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2243662327133968327, 10159748143104470414, 17148499004655974254, 23232535797553909257, 28449848327050124015, 32849867796840295251, 36489944704200247836, 39432298355204938470, 41741460823456371033, 43482205574031288907, 44717928344019384177, 45509433798075486966, 45914074293078202982, 45985185116164502947, 45771762282363829934, 45318333102449953874, 44664975230113770962, 43847445994595251256, 42897389969024599540, 41842598550437570076, 40707300615456997114, 39512467955878033305, 38276123158151842820, 37013640888902115137, 35738036235640818831, 34460235895214617002, 33189329676233985882, 31932801059526713585, 30696736511651550021, 29486013932904131436, 28304471097277129531, 27155055253618057985, 26039955243168299402, 24960717580171637000, 23918347964567585249, 22913399668929823102, 21946050181358695501, 21016167403943815803, 20123366611690129108, 19267059276108945740, 18446494755821774141, 17660795756875473904, 16908988370283167099, 16190027405012001953, 15502817652040856387, 14846231639560380468, 14219124370914322149], [11607315310930199315, 11602625305931678134, 11588570164596495746, 11565194273050166500, 11532570833915068550, 11490800734463418068, 11440011019131850449, 11380353019111933948, 11312000201014462224, 11235145802335304338, 11150000323569442666, 11056788945550693576, 10955748936387657192, 10847127105827863220, 10731177356697209969, 10608158373923070417, 10478331482196954005, 10341958694111708467, 10199300962045267521, 10050616639457608375, 9896160150798664269, 9736180863965317442, 9570922155182526999, 9400620653240830266, 9225505648081296242, 9045798647637263277, 8861713066469145889, 8673454029916481046, 8481218278103249128, 8285194155046997148, 8085561669235971076, 7882492613266256236, 7676150731405290619, 7466691925217414092, 7254264488613540197, 7039009364844405234, 6821060419028443587, 6600544720781910213, 6377582832396882383, 6152289098792897099, 5924771936153867360, 5695134116759200385, 5463473048033549778, 5229881044280820478, 4994445589942537149, 4757249593535977342, 4518371631690710579, 4277886182920046460, 4035863850942498815, 3792371577513253399, 3547472844841730082, 3301227867763035037, 3053693775902245325, 2804924786124403255, 2554972365602715294, 2303885385865238848, 2051710268198428146, 1798491120796107799, 1544269868046281452, 1289086372346953524, 1032978548836925616, 775982473419227629, 518132484444205117, 259461278406926205], [36070515982367660406, 35906260536669559226, 35635256864009538989, 35261536896699660311, 34790549483848540266, 34228979037420376966, 33584531522747777307, 32865699667463338135, 32081519543239244422, 31241330034239431295, 30354545306629023984, 29430448455738401083, 28478012275280217961, 27505750799695948711, 26521603113654369308, 25532849047958245999, 24546054878017114126, 23567046045559365840, 22600903227938266953, 21651977741420875111, 20723922224591866659, 19819732736218092790, 18941798749670141518, 18091957970841527462, 17271553396099544999, 16481490520353254409, 15722293073460091327, 14994156086788700759, 14296995460217413692, 13630493509212023343, 12994140222734768199, 12387270159631621782, 11809095059759841768, 11258732353267708927, 10735229824096278790, 10237586728583529655, 9764771693037743119, 9315737720562231499, 8889434631694512353, 8484819249213349093, 8100863617681611853, 7736561525204198482, 7390933570212840990, 7063030991113244210, 6751938452246004817, 6456775956430809423, 6176700032767369903, 5910904328569502672, 5658619716397917926, 5419114011129925299, 5191691377795844642, 4975691498417712890, 4770488555177279884, 4575490077776756630, 4390135694693470532, 4213895821027287236, 4046270309662760716, 3886787087390885176, 3735000793342820329, 3590491433475723718, 3452863061825413861, 3321742496719069338, 3196778078050480737, 3077638469996572763], 614891469123651721, 31053148967640408066, 20542253119330795272, 20461757216201016081, 20461757216201016082, 12176763201876312096⟩
set_option maxRecDepth 100000 in
def SH4b_t6 : List TCell := [⟨0, 1844674407370955161, 7, 11607315310930199315, 11317036592499204976, 35⟩, ⟨1844674407370955161, 3689348814741910323, 13, 11417202770401860172, 10779410757879143539, 38⟩, ⟨3689348814741910323, 5534023222112865484, 20, 10869445913357814976, 9943799962355396966, 39⟩, ⟨5534023222112865484, 7378697629483820646, 26, 10020179055946678678, 8874049529871641543, 36⟩, ⟨7378697629483820646, 9223372036854775808, 32, 8935859413376021147, 7628214710376300413, 33⟩, ⟨9223372036854775808, 11068046444225730969, 39, 7676150731405290619, 6252275918885191622, 32⟩, ⟨11068046444225730969, 12912720851596686131, 45, 6287738959356779235, 4780268596784874048, 28⟩, ⟨12912720851596686131, 14757395258967641292, 52, 4804825804041233016, 3236690108347363481, 23⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3251822402750486680, 1639065200260703126, 17⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1646076025774344553, 1096803479343779725, 13⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1101363189803471737, 732937952584654620, 11⟩, ⟨17626887730900238336, 17900173545007218688, 63, 735928652321189929, 489372796566845167, 10⟩, ⟨17900173545007218688, 18082363721241329664, 63, 491345242603871729, 326574203079134728, 10⟩, ⟨18082363721241329664, 18203823472226861056, 64, 327879815136896187, 217859270910249148, 10⟩, ⟨18203823472226861056, 18284797006054424576, 64, 218725564251906321, 145302419524361366, 9⟩, ⟨18284797006054424576, 18338778628931715072, 64, 145878130952631479, 96896729708238231, 9⟩, ⟨18338778628931715072, 18374766744020451328, 64, 97279735676786169, 64610452390900076, 9⟩, ⟨18374766744020451328, 18398759187250151424, 64, 64865434584488862, 43079088942664100, 9⟩, ⟨18398759187250151424, 18414753782899408896, 64, 43248918966427348, 28722141400023262, 9⟩, ⟨18414753782899408896, 18446744073709551616, 64, 28835292535179740, 0, 9⟩]
def SH4b_L : List (ACell × List TCell) := [(SH4b_a0, SH4b_t0), (SH4b_a1, SH4b_t1), (SH4b_a2, SH4b_t2), (SH4b_a3, SH4b_t3), (SH4b_a4, SH4b_t4), (SH4b_a5, SH4b_t5), (SH4b_a6, SH4b_t6)]

set_option maxRecDepth 100000 in
theorem SH4b_pre0 : cellPre SH4b_a0 SH4b_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre1 : cellPre SH4b_a1 SH4b_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre2 : cellPre SH4b_a2 SH4b_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre3 : cellPre SH4b_a3 SH4b_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre4 : cellPre SH4b_a4 SH4b_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre5 : cellPre SH4b_a5 SH4b_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_pre6 : cellPre SH4b_a6 SH4b_t6 = true := by decide +kernel
def SH4b_S0_0 : List (ACell × List TCell) := [(SH4b_a0, SH4b_t0)]
def SH4b_S0_1 : List (ACell × List TCell) := [(SH4b_a1, SH4b_t1)]
def SH4b_S0_2 : List (ACell × List TCell) := [(SH4b_a2, SH4b_t2)]
def SH4b_S0_3 : List (ACell × List TCell) := [(SH4b_a3, SH4b_t3)]
def SH4b_S0_4 : List (ACell × List TCell) := [(SH4b_a4, SH4b_t4)]
def SH4b_S0_5 : List (ACell × List TCell) := [(SH4b_a5, SH4b_t5)]
def SH4b_S0_6 : List (ACell × List TCell) := [(SH4b_a6, SH4b_t6)]
theorem SH4b_split0 : SH4b_L = SH4b_S0_0 ++ SH4b_S0_1 ++ SH4b_S0_2 ++ SH4b_S0_3 ++ SH4b_S0_4 ++ SH4b_S0_5 ++ SH4b_S0_6 := rfl
set_option maxRecDepth 100000 in
theorem SH4b_c0_0 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_1 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_2 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_3 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_4 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_4) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_5 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_5) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c0_6 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S0_6) zc zs 10 0 c s) = true := by decide +kernel
def SH4b_S10_0 : List (ACell × List TCell) := [(SH4b_a0, SH4b_t0), (SH4b_a1, SH4b_t1), (SH4b_a2, SH4b_t2)]
def SH4b_S10_1 : List (ACell × List TCell) := [(SH4b_a3, SH4b_t3), (SH4b_a4, SH4b_t4), (SH4b_a5, SH4b_t5)]
def SH4b_S10_2 : List (ACell × List TCell) := [(SH4b_a6, SH4b_t6)]
theorem SH4b_split10 : SH4b_L = SH4b_S10_0 ++ SH4b_S10_1 ++ SH4b_S10_2 := rfl
set_option maxRecDepth 100000 in
theorem SH4b_c10_0 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c10_1 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S10_1) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c10_2 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S10_2) zc zs 10 10 c s) = true := by decide +kernel
def SH4b_S20_0 : List (ACell × List TCell) := [(SH4b_a0, SH4b_t0), (SH4b_a1, SH4b_t1), (SH4b_a2, SH4b_t2), (SH4b_a3, SH4b_t3)]
def SH4b_S20_1 : List (ACell × List TCell) := [(SH4b_a4, SH4b_t4), (SH4b_a5, SH4b_t5), (SH4b_a6, SH4b_t6)]
theorem SH4b_split20 : SH4b_L = SH4b_S20_0 ++ SH4b_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH4b_c20_0 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c20_1 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH4b_S30_0 : List (ACell × List TCell) := [(SH4b_a0, SH4b_t0), (SH4b_a1, SH4b_t1), (SH4b_a2, SH4b_t2), (SH4b_a3, SH4b_t3), (SH4b_a4, SH4b_t4), (SH4b_a5, SH4b_t5)]
def SH4b_S30_1 : List (ACell × List TCell) := [(SH4b_a6, SH4b_t6)]
theorem SH4b_split30 : SH4b_L = SH4b_S30_0 ++ SH4b_S30_1 := rfl
set_option maxRecDepth 100000 in
theorem SH4b_c30_0 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S30_0) zc zs 9 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_c30_1 : (match rot SH4b_z0c SH4b_z0s SH4b_z0c SH4b_z0s, zpow SH4b_z0c SH4b_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH4b_S30_1) zc zs 9 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_gm : (SH4b_L.all fun x => x.2.all fun t => decide (t.G ≤ 39)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH4b_cov : aCover 7747632510958011678 9038904596117680292 SH4b_L = true := by decide +kernel

theorem SH4b_preAll : ∀ x ∈ SH4b_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH4b_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH4b_pre0
  · exact SH4b_pre1
  · exact SH4b_pre2
  · exact SH4b_pre3
  · exact SH4b_pre4
  · exact SH4b_pre5
  · exact SH4b_pre6

theorem SH4b_gmAll : ∀ x ∈ SH4b_L, ∀ t ∈ x.2, t.G ≤ 39 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH4b_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH4b_cenAll : ∀ x ∈ SH4b_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 39 := SH4b_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 39) by omega) with h | h | h | h
  · rw [SH4b_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_0 10 0 SH4b_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_1 10 0 SH4b_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_2 10 0 SH4b_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_3 10 0 SH4b_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_4 10 0 SH4b_c0_4 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_5 10 0 SH4b_c0_5 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S0_6 10 0 SH4b_c0_6 x hx t ht g (by omega) (by omega) hg
  · rw [SH4b_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S10_0 10 10 SH4b_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S10_1 10 10 SH4b_c10_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S10_2 10 10 SH4b_c10_2 x hx t ht g (by omega) (by omega) hg
  · rw [SH4b_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S20_0 10 20 SH4b_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S20_1 10 20 SH4b_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH4b_split30] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S30_0 9 30 SH4b_c30_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH4b_z0c SH4b_z0s SH4b_base_cos SH4b_base_sin SH4b_S30_1 9 30 SH4b_c30_1 x hx t ht g (by omega) (by omega) hg

theorem SH4b_cover : WDB234SI.CellsCover (21 / 50) (49 / 100) :=
  cover_of_kernel2 SH4b_L 7747632510958011678 9038904596117680292 (21 / 50) (49 / 100) (by norm_num [vz, D]) (by norm_num [vz, D]) SH4b_preAll SH4b_cenAll SH4b_cov

end WDG234SK



open Real MeasureTheory Set

namespace WDB234S5

theorem cauchy_laplace {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.cos (t * s) = a / (a ^ 2 + t ^ 2) := by
  set z : ℂ := (-a : ℂ) + (t : ℂ) * Complex.I with hz
  have hre : z.re < 0 := by simp [hz]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hpt : ∀ s : ℝ, Real.exp (-a * s) * Real.cos (t * s) = RCLike.re (Complex.exp (z * s)) := by
    intro s
    rw [RCLike.re_to_complex, Complex.exp_re]
    simp [hz, Complex.mul_re, Complex.mul_im]
  simp_rw [hpt]
  rw [integral_re hint, h]
  have hz0 : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz] at this; linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_to_complex]
  rw [Complex.div_re]
  simp [hz, Complex.normSq_apply]
  first | (field_simp; ring) | field_simp | ring

theorem tent_cos {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (y * t) := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    apply intervalIntegral.integral_nonneg hL.le
    intro t ht
    simp only [zero_mul, Real.cos_zero, mul_one]
    have : t / L ≤ 1 := (div_le_one hL).2 ht.2
    linarith
  · have hd : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt
        (fun t => (1 - t / L) * (Real.sin (y * t) / y) - Real.cos (y * t) / (L * y ^ 2))
        ((1 - t / L) * Real.cos (y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => y * t) y t := by simpa using (hasDerivAt_id t).const_mul y
      have hs := (h1.sin).div_const y
      have hc := (h1.cos).div_const (L * y ^ 2)
      have hl : HasDerivAt (fun t => 1 - t / L) (-(1 / L)) t := by
        simpa using ((hasDerivAt_id t).div_const L).const_sub 1
      have := (hl.mul hs).sub hc
      have hL0 : L ≠ 0 := hL.ne'
      exact this.congr_deriv (by first | (field_simp; ring) | field_simp | ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1 - x / L) * Real.cos (y * x))).intervalIntegrable 0 L)]
    have e : ((1 - L / L) * (Real.sin (y * L) / y) - Real.cos (y * L) / (L * y ^ 2)) -
        ((1 - 0 / L) * (Real.sin (y * 0) / y) - Real.cos (y * 0) / (L * y ^ 2)) =
        (1 - Real.cos (y * L)) / (L * y ^ 2) := by
      rw [div_self hL.ne']; simp; ring
    rw [e]
    apply div_nonneg (by linarith [Real.cos_le_one (y * L)])
    positivity

theorem tent_cauchy_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t s => (a * (1 - t / L) * Real.cos (ξ * t)) * (Real.exp (-a * s) * Real.cos (t * s)) with hF
  have hrow : ∀ t, (1 - t / L) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) = ∫ s in Ioi (0 : ℝ), F t s := by
    intro t
    simp only [hF]
    rw [integral_const_mul, cauchy_laplace ha t]
    have : 0 < a ^ 2 + t ^ 2 := by positivity
    field_simp
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL.le]
  -- Fubini
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => a * |1 - t / L|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => a * |1 - t / L|) (Icc 0 L) :=
        (by fun_prop : Continuous (fun t : ℝ => a * |1 - t / L|)).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    have hg : Integrable (fun s : ℝ => Real.exp (-a * s)) (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine (hf.mul_prod hg).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := Real.abs_cos_le_one (t * s)
    have h3 : 0 ≤ |a| := abs_nonneg a
    rw [abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    have h4 : 0 ≤ |1 - t / L| := abs_nonneg _
    have h5 : 0 < Real.exp (-a * s) := Real.exp_pos _
    calc a * |1 - t / L| * |Real.cos (ξ * t)| * (Real.exp (-a * s) * |Real.cos (t * s)|)
        ≤ a * |1 - t / L| * 1 * (Real.exp (-a * s) * 1) := by gcongr
      _ = a * |1 - t / L| * Real.exp (-a * s) := by ring
  rw [integral_integral_swap hint]
  apply integral_nonneg
  intro s
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t s
  rw [← intervalIntegral.integral_of_le hL.le]
  have e : ∀ t, F t s = (a * Real.exp (-a * s) / 2) *
      ((1 - t / L) * Real.cos ((s - ξ) * t) + (1 - t / L) * Real.cos ((s + ξ) * t)) := by
    intro t
    simp only [hF]
    rw [show (s - ξ) * t = t * s - ξ * t by ring, show (s + ξ) * t = t * s + ξ * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add]
  · exact mul_nonneg (by positivity) (add_nonneg (tent_cos hL _) (tent_cos hL _))
  · exact ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact ((continuous_const.sub (continuous_id.div_const L)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

end WDB234S5

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral

noncomputable def Sc (a t : ℝ) : ℝ := a ^ 2 / (a ^ 2 + t ^ 2)
noncomputable def S1 (a t : ℝ) : ℝ := -(2 * a ^ 2 * t) / (a ^ 2 + t ^ 2) ^ 2
noncomputable def S2 (a t : ℝ) : ℝ := 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2) / (a ^ 2 + t ^ 2) ^ 3

lemma den_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < a ^ 2 + t ^ 2 := by positivity

lemma hasDerivAt_den (a t : ℝ) : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * t) t := by
  have h := ((hasDerivAt_id t).pow 2).const_add (a ^ 2)
  exact h.congr_deriv (by norm_num)

lemma hasDerivAt_Sc {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (Sc a) (S1 a t) t := by
  have hd := den_pos ha t
  have h := (hasDerivAt_const t (a ^ 2)).div (hasDerivAt_den a t) hd.ne'
  have e : (0 * (a ^ 2 + t ^ 2) - a ^ 2 * (2 * t)) / (a ^ 2 + t ^ 2) ^ 2 = S1 a t := by
    unfold S1; ring
  exact (h.congr_deriv e : _)

lemma hasDerivAt_S1 {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (S1 a) (S2 a t) t := by
  have hd := den_pos ha t
  have hN : HasDerivAt (fun t : ℝ => -(2 * a ^ 2 * t)) (-(2 * a ^ 2)) t := by
    have h := ((hasDerivAt_id t).const_mul (2 * a ^ 2)).neg
    exact h.congr_deriv (by simp)
  have hD : HasDerivAt (fun t : ℝ => (a ^ 2 + t ^ 2) ^ 2) (2 * (a ^ 2 + t ^ 2) * (2 * t)) t := by
    have h := (hasDerivAt_den a t).pow 2
    exact h.congr_deriv (by norm_num)
  have h := hN.div hD (pow_ne_zero 2 hd.ne')
  have e : (-(2 * a ^ 2) * (a ^ 2 + t ^ 2) ^ 2 - -(2 * a ^ 2 * t) * (2 * (a ^ 2 + t ^ 2) * (2 * t))) /
      ((a ^ 2 + t ^ 2) ^ 2) ^ 2 = S2 a t := by
    have hd' : a ^ 2 + t ^ 2 ≠ 0 := hd.ne'
    unfold S2; field_simp; ring
  exact (h.congr_deriv e : _)

lemma Sc_cont {a : ℝ} (ha : 0 < a) : Continuous (Sc a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Sc ha t).continuousAt

lemma S1_cont {a : ℝ} (ha : 0 < a) : Continuous (S1 a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_S1 ha t).continuousAt

lemma S2_cont {a : ℝ} (ha : 0 < a) : Continuous (S2 a) := by
  have h : ∀ t, (a ^ 2 + t ^ 2) ^ 3 ≠ 0 := fun t => pow_ne_zero 3 (den_pos ha t).ne'
  exact (by fun_prop : Continuous fun t : ℝ => 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2)).div
    (by fun_prop : Continuous fun t : ℝ => (a ^ 2 + t ^ 2) ^ 3) h

lemma Sc_nonneg (a t : ℝ) : 0 ≤ Sc a t := by unfold Sc; positivity

lemma Sc_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) : Sc a t ≤ 1 := by
  unfold Sc; rw [div_le_one (den_pos ha t)]; nlinarith [sq_nonneg t]

lemma Sc_zero {a : ℝ} (ha : 0 < a) : Sc a 0 = 1 := by
  unfold Sc; have : a ^ 2 ≠ 0 := by positivity
  simp [this]

lemma S1_nonpos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : S1 a t ≤ 0 := by
  unfold S1
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have : 0 ≤ 2 * a ^ 2 * t := by positivity
  linarith

lemma S1_one {a : ℝ} : S1 a 1 = -(2 * a ^ 2) / (a ^ 2 + 1) ^ 2 := by
  unfold S1; norm_num

lemma S2_nonneg {a t : ℝ} (ha : 0 < a) (ht : a ^ 2 ≤ 3 * t ^ 2) : 0 ≤ S2 a t := by
  unfold S2
  apply div_nonneg _ (by have := den_pos ha t; positivity)
  have : 0 ≤ 3 * t ^ 2 - a ^ 2 := by linarith
  positivity

lemma S2_nonpos {a t : ℝ} (ha : 0 < a) (ht : 3 * t ^ 2 ≤ a ^ 2) : S2 a t ≤ 0 := by
  unfold S2
  apply div_nonpos_of_nonpos_of_nonneg _ (by have := den_pos ha t; positivity)
  have : 3 * t ^ 2 - a ^ 2 ≤ 0 := by linarith
  have h2 : 0 ≤ 2 * a ^ 2 := by positivity
  nlinarith

lemma w_nonneg (ξ t : ℝ) : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]

lemma w_le_two (ξ t : ℝ) : 1 - Real.cos (ξ * t) ≤ 2 := by linarith [Real.neg_one_le_cos (ξ * t)]

lemma sin_int_le {a ξ L : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, Sc a t * Real.sin (ξ * t) ≤ 3 / ξ := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (fun t => -Real.cos (ξ * t) / ξ) (Real.sin (ξ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => ξ * t) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have h := (h1.cos.neg).div_const ξ
    exact h.congr_deriv (by rw [neg_mul, neg_neg, mul_div_assoc, div_self hξ.ne', mul_one])
  have hu : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt (Sc a) (S1 a t) t := fun t _ => hasDerivAt_Sc ha t
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((S1_cont ha).intervalIntegrable 0 L)
    ((by fun_prop : Continuous (fun t => Real.sin (ξ * t))).intervalIntegrable 0 L)
  rw [hibp]
  have hb : ∫ t in (0 : ℝ)..L, S1 a t * (-Real.cos (ξ * t) / ξ) ≥ ∫ t in (0 : ℝ)..L, S1 a t / ξ := by
    apply intervalIntegral.integral_mono_on hL ((S1_cont ha).div_const ξ |>.intervalIntegrable 0 L)
      (((S1_cont ha).mul (by fun_prop : Continuous (fun t => -Real.cos (ξ * t) / ξ))).intervalIntegrable 0 L)
    intro t ht
    have h1 := S1_nonpos ha ht.1
    have h2 := Real.neg_one_le_cos (ξ * t)
    show S1 a t / ξ ≤ S1 a t * (-Real.cos (ξ * t) / ξ)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hξ]
    nlinarith
  have hftc : ∫ t in (0 : ℝ)..L, S1 a t / ξ = (Sc a L - Sc a 0) / ξ := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Sc ha t)
      ((S1_cont ha).intervalIntegrable 0 L)]
  rw [hftc] at hb
  have hS0 := Sc_zero ha
  rw [hS0] at hb
  have hSL := Sc_nonneg a L
  have hSL1 := Sc_le_one ha L
  have hc := Real.neg_one_le_cos (ξ * L)
  have hc1 := Real.cos_le_one (ξ * L)
  have hcos0 : Real.cos (ξ * 0) = 1 := by simp
  rw [hcos0, hS0]
  have k1 : Sc a L * (-Real.cos (ξ * L) / ξ) ≤ 1 / ξ := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hξ]; nlinarith
  have k2 : (Sc a L - 1) / ξ ≥ -1 / ξ := by
    rw [ge_iff_le, div_le_div_iff_of_pos_right hξ]; linarith
  have k3 : (3 : ℝ) / ξ = 1 / ξ + 1 / ξ + 1 / ξ := by ring
  have k4 : (1 : ℝ) * (-1 / ξ) = -1 / ξ := by ring
  rw [k4]
  have k5 : -1 / ξ = -(1 / ξ) := by ring
  linarith

lemma tent_part {a ξ Λ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hΛ : 0 < Λ) :
    -(5 / Λ) ≤ ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (1 - Real.cos (ξ * t)) * S2 a t := by
  have h1 : ∀ t, HasDerivAt (fun t => ξ * t) ξ t := fun t => by simpa using (hasDerivAt_id t).const_mul ξ
  have hT : ∀ t, HasDerivAt (fun t => 1 - t / Λ) (-(1 / Λ)) t := fun t => by
    simpa using ((hasDerivAt_id t).div_const Λ).const_sub 1
  -- first integration by parts: u = T·w, v = S1
  set u' : ℝ → ℝ := fun t => -(1 / Λ) * (1 - Real.cos (ξ * t)) + (1 - t / Λ) * (Real.sin (ξ * t) * ξ) with hu'
  have hu : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (fun t => (1 - t / Λ) * (1 - Real.cos (ξ * t))) (u' t) t := by
    intro t _
    have hw : HasDerivAt (fun t => 1 - Real.cos (ξ * t)) (Real.sin (ξ * t) * ξ) t := by
      have h := ((h1 t).cos).const_sub 1
      exact h.congr_deriv (by ring)
    have h := (hT t).mul hw
    exact h.congr_deriv (by first | (simp only [hu']; done) | (simp only [hu']; ring))
  have hv : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (S1 a) (S2 a t) t := fun t _ => hasDerivAt_S1 ha t
  have hu'c : Continuous u' := by simp only [hu']; fun_prop
  have I1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (hu'c.intervalIntegrable 0 Λ)
    ((S2_cont ha).intervalIntegrable 0 Λ)
  have b0 : (1 - Λ / Λ) * (1 - Real.cos (ξ * Λ)) * S1 a Λ - (1 - 0 / Λ) * (1 - Real.cos (ξ * 0)) * S1 a 0 = 0 := by
    rw [div_self hΛ.ne']; simp
  rw [b0, zero_sub] at I1
  -- split -∫ u' S1 = (1/Λ)∫ w S1 − ξ ∫ T sin S1
  have hA : Continuous (fun t => (1 - Real.cos (ξ * t)) * S1 a t) := by
    have := S1_cont ha; fun_prop
  have hB : Continuous (fun t => (1 - t / Λ) * Real.sin (ξ * t) * S1 a t) := by
    have := S1_cont ha; fun_prop
  have esplit : ∫ t in (0 : ℝ)..Λ, u' t * S1 a t =
      -(1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hA.const_mul _).intervalIntegrable 0 Λ) ((hB.const_mul _).intervalIntegrable 0 Λ)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hu']; ring
  -- bound A: (1/Λ) ∫ w S1 ≥ −2/Λ
  have hAb : ∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t ≥ ∫ t in (0 : ℝ)..Λ, 2 * S1 a t := by
    apply intervalIntegral.integral_mono_on hΛ.le (((S1_cont ha).const_mul 2).intervalIntegrable 0 Λ) (hA.intervalIntegrable 0 Λ)
    intro t ht
    have := S1_nonpos ha ht.1
    have := w_le_two ξ t
    nlinarith
  have hA2 : ∫ t in (0 : ℝ)..Λ, 2 * S1 a t = 2 * (Sc a Λ - Sc a 0) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_Sc ha t) ((S1_cont ha).intervalIntegrable 0 Λ)]
  -- second integration by parts: ∫ T sin S1 = (1/Λ) ∫ sin S − ξ ∫ T cos S
  set u2' : ℝ → ℝ := fun t => -(1 / Λ) * Real.sin (ξ * t) + (1 - t / Λ) * (Real.cos (ξ * t) * ξ) with hu2'
  have hu2 : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (fun t => (1 - t / Λ) * Real.sin (ξ * t)) (u2' t) t := by
    intro t _
    have h := (hT t).mul ((h1 t).sin)
    exact h.congr_deriv (by first | (simp only [hu2']; done) | (simp only [hu2']; ring))
  have hv2 : ∀ t ∈ uIcc (0 : ℝ) Λ, HasDerivAt (Sc a) (S1 a t) t := fun t _ => hasDerivAt_Sc ha t
  have hu2'c : Continuous u2' := by simp only [hu2']; fun_prop
  have I2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 (hu2'c.intervalIntegrable 0 Λ)
    ((S1_cont ha).intervalIntegrable 0 Λ)
  have b2 : (1 - Λ / Λ) * Real.sin (ξ * Λ) * Sc a Λ - (1 - 0 / Λ) * Real.sin (ξ * 0) * Sc a 0 = 0 := by
    rw [div_self hΛ.ne']; simp
  rw [b2, zero_sub] at I2
  have hC : Continuous (fun t => Sc a t * Real.sin (ξ * t)) := by have := Sc_cont ha; fun_prop
  have hD : Continuous (fun t => (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t)) := by
    have : Continuous (fun t => a ^ 2 / (a ^ 2 + t ^ 2)) := Sc_cont ha
    fun_prop
  have esplit2 : ∫ t in (0 : ℝ)..Λ, u2' t * Sc a t =
      -(1 / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hC.const_mul _).intervalIntegrable 0 Λ) ((hD.const_mul _).intervalIntegrable 0 Λ)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hu2', Sc]; ring
  have eB : ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t =
      ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * Real.sin (ξ * t) * S1 a t := rfl
  have hPD := WDB234S5.tent_cauchy_pd ha hΛ ξ
  have hsin := sin_int_le ha hξ hΛ.le
  have hS0 := Sc_zero ha
  have hSΛ := Sc_nonneg a Λ
  -- assemble
  rw [I1, esplit]
  rw [esplit2] at I2
  -- I2 : ∫ T sin S1 = -( -(1/Λ) ∫ S sin + ξ ∫ T S cos )
  rw [I2]
  have hAΛ : (1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) ≥ (1 / Λ) * (2 * (Sc a Λ - Sc a 0)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hsinΛ : (ξ / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) ≤ (ξ / Λ) * (3 / ξ) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  have e3 : (ξ / Λ) * (3 / ξ) = 3 / Λ := by
    rw [div_mul_div_comm, mul_comm ξ 3, mul_div_mul_right _ _ hξ.ne']
  have hPD' : 0 ≤ ξ * ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) :=
    mul_nonneg (mul_nonneg hξ.le hξ.le) hPD
  rw [hS0] at hAΛ
  have e4 : (1 / Λ) * (2 * (Sc a Λ - 1)) ≥ -(2 / Λ) := by
    have : (1 / Λ) * (2 * (Sc a Λ - 1)) = 2 * Sc a Λ / Λ - 2 / Λ := by ring
    rw [this]; have : 0 ≤ 2 * Sc a Λ / Λ := div_nonneg (mul_nonneg (by norm_num) hSΛ) hΛ.le
    linarith
  have e5 : -(-(1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) +
      ξ * -(-(1 / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
        ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t))) =
      (1 / Λ) * (∫ t in (0 : ℝ)..Λ, (1 - Real.cos (ξ * t)) * S1 a t) -
        (ξ / Λ) * (∫ t in (0 : ℝ)..Λ, Sc a t * Real.sin (ξ * t)) +
          ξ * ξ * ∫ t in (0 : ℝ)..Λ, (1 - t / Λ) * (a ^ 2 / (a ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by ring
  have e6 : (5 : ℝ) / Λ = 2 / Λ + 3 / Λ := by ring
  first
    | (rw [e5]; linarith)
    | (linarith)

theorem dipole {a ξ Λ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hξ : 0 < ξ) (hΛ : 1 ≤ Λ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hp0 : 0 ≤ ψ 0) (hup : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ ψ 0 * (1 - t / Λ)) :
    -(ψ 0 * (5 / Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2)) - 2 * ∫ t in (a / √3)..1, (ψ 0 - ψ t) * S2 a t
      ≤ ∫ t in (0 : ℝ)..1, ψ t * S2 a t * (1 - Real.cos (ξ * t)) := by
  have hΛ0 : 0 < Λ := by linarith
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := by positivity
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  have hsq : (a / √3) ^ 2 = a ^ 2 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  set T : ℝ → ℝ := fun t => 1 - t / Λ with hTdef
  set w : ℝ → ℝ := fun t => 1 - Real.cos (ξ * t) with hwdef
  have cS2 := S2_cont ha
  have cT : Continuous T := by simp only [hTdef]; fun_prop
  have cw : Continuous w := by simp only [hwdef]; fun_prop
  -- E1: pointwise split ψ S2 w = ψ0 (T w S2) − (ψ0 T − ψ) S2 w
  have cX : Continuous (fun t => T t * w t * S2 a t) := by fun_prop
  have cY : Continuous (fun t => (ψ 0 * T t - ψ t) * S2 a t * w t) := by fun_prop
  have E1 : ∫ t in (0 : ℝ)..1, ψ t * S2 a t * (1 - Real.cos (ξ * t)) =
      ψ 0 * (∫ t in (0 : ℝ)..1, T t * w t * S2 a t) - ∫ t in (0 : ℝ)..1, (ψ 0 * T t - ψ t) * S2 a t * w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((cX.const_mul _).intervalIntegrable 0 1) (cY.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hTdef, hwdef]; ring
  -- E2: ∫₀¹ = ∫₀^Λ − ∫₁^Λ
  have E2 : ∫ t in (0 : ℝ)..1, T t * w t * S2 a t =
      (∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t) - ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cX.intervalIntegrable 0 1) (cX.intervalIntegrable 1 Λ)]
    ring
  -- B1: tent part
  have B1 : -(5 / Λ) ≤ ∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t := tent_part ha hξ hΛ0
  -- B2: the [1, Λ] piece
  have B2 : ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t ≤ 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 := by
    have hm : ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t ≤ ∫ t in (1 : ℝ)..Λ, 2 * S2 a t := by
      apply intervalIntegral.integral_mono_on hΛ (cX.intervalIntegrable 1 Λ) ((cS2.const_mul 2).intervalIntegrable 1 Λ)
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have hS : 0 ≤ S2 a t := S2_nonneg ha (by nlinarith)
      have hT0 : 0 ≤ T t := by
        simp only [hTdef]; have : t / Λ ≤ 1 := (div_le_one hΛ0).2 ht.2
        linarith
      have hT1 : T t ≤ 1 := by
        simp only [hTdef]; have : 0 ≤ t / Λ := div_nonneg (by linarith) hΛ0.le
        linarith
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have hw2 : w t ≤ 2 := w_le_two ξ t
      have : T t * w t ≤ 2 := by nlinarith
      have : 0 ≤ T t * w t := mul_nonneg hT0 hw0
      nlinarith
    have hf : ∫ t in (1 : ℝ)..Λ, 2 * S2 a t = 2 * (S1 a Λ - S1 a 1) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_S1 ha t) (cS2.intervalIntegrable 1 Λ)]
    have hS1Λ := S1_nonpos ha hΛ0.le
    have hS11 : S1 a 1 = -(2 * a ^ 2) / (a ^ 2 + 1) ^ 2 := S1_one
    have e : 2 * (S1 a Λ - S1 a 1) = 2 * S1 a Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 := by rw [hS11]; ring
    linarith
  -- B3: the χ part
  have B3 : ∫ t in (0 : ℝ)..1, (ψ 0 * T t - ψ t) * S2 a t * w t ≤ 2 * ∫ t in (a / √3)..1, (ψ 0 - ψ t) * S2 a t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cY.intervalIntegrable 0 (a / √3)) (cY.intervalIntegrable (a / √3) 1)]
    have hL : ∫ t in (0 : ℝ)..(a / √3), (ψ 0 * T t - ψ t) * S2 a t * w t ≤ 0 := by
      have h0 : ∀ t ∈ Icc (0 : ℝ) (a / √3), (ψ 0 * T t - ψ t) * S2 a t * w t ≤ (fun _ : ℝ => (0 : ℝ)) t := ?_
      · have := intervalIntegral.integral_mono_on hs0 (cY.intervalIntegrable 0 (a / √3))
          ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).intervalIntegrable (μ := MeasureTheory.volume) 0 (a / √3)) h0
        simpa using this
      intro t ht
      have ht1 : t ≤ 1 := le_trans ht.2 hs1
      have hchi : 0 ≤ ψ 0 * T t - ψ t := by have := hup t ⟨ht.1, ht1⟩; simp only [hTdef]; linarith
      have hsq' : t ^ 2 ≤ (a / √3) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have hS : S2 a t ≤ 0 := S2_nonpos ha (by rw [hsq] at hsq'; linarith)
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have : (ψ 0 * T t - ψ t) * S2 a t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hchi hS
      nlinarith
    have hR : ∫ t in (a / √3)..1, (ψ 0 * T t - ψ t) * S2 a t * w t ≤ ∫ t in (a / √3)..1, 2 * ((ψ 0 - ψ t) * S2 a t) := by
      apply intervalIntegral.integral_mono_on hs1 (cY.intervalIntegrable _ 1)
        ((by fun_prop : Continuous fun t => 2 * ((ψ 0 - ψ t) * S2 a t)).intervalIntegrable _ 1)
      intro t ht
      have ht0 : 0 ≤ t := le_trans hs0 ht.1
      have hchi : 0 ≤ ψ 0 * T t - ψ t := by have := hup t ⟨ht0, ht.2⟩; simp only [hTdef]; linarith
      have hTle : ψ 0 * T t ≤ ψ 0 := by
        simp only [hTdef]; have : 0 ≤ t / Λ := div_nonneg ht0 hΛ0.le
        nlinarith
      have hsq' : (a / √3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 ht.1 2
      have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [hsq] at hsq'; linarith)
      have hw0 : 0 ≤ w t := w_nonneg ξ t
      have hw2 : w t ≤ 2 := w_le_two ξ t
      have k1 : (ψ 0 * T t - ψ t) * S2 a t * w t ≤ (ψ 0 * T t - ψ t) * S2 a t * 2 :=
        mul_le_mul_of_nonneg_left hw2 (mul_nonneg hchi hS)
      have k2 : (ψ 0 * T t - ψ t) * S2 a t ≤ (ψ 0 - ψ t) * S2 a t := mul_le_mul_of_nonneg_right (by linarith) hS
      linarith
    rw [intervalIntegral.integral_const_mul] at hR
    linarith
  -- combine
  rw [E1, E2]
  have k : ψ 0 * ((∫ t in (0 : ℝ)..Λ, T t * w t * S2 a t) - ∫ t in (1 : ℝ)..Λ, T t * w t * S2 a t) ≥
      ψ 0 * (-(5 / Λ) - 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hp0; linarith
  have e : ψ 0 * (-(5 / Λ) - 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) = -(ψ 0 * (5 / Λ + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2)) := by ring
  linarith

theorem tS2_int_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∫ t in (a / √3)..1, t * S2 a t ≤ 9 / 8 := by
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := by positivity
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  -- ∫ t S″ = [t S′] − ∫ S′ = t S′ − S
  have hd : ∀ t ∈ uIcc (a / √3) 1, HasDerivAt (fun t => t * S1 a t - Sc a t) (t * S2 a t) t := by
    intro t _
    have h := ((hasDerivAt_id t).mul (hasDerivAt_S1 ha t)).sub (hasDerivAt_Sc ha t)
    exact h.congr_deriv (by simp only [id_eq, one_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (S2_cont ha)).intervalIntegrable _ _)]
  have hS11 : S1 a 1 ≤ 0 := S1_nonpos ha zero_le_one
  have hSc1 := Sc_nonneg a 1
  set s := a / √3 with hs
  have hsq : s ^ 2 = a ^ 2 / 3 := by rw [hs, div_pow, Real.sq_sqrt (by norm_num)]
  have hden : a ^ 2 + s ^ 2 = 4 * a ^ 2 / 3 := by rw [hsq]; ring
  have ha2 : 0 < a ^ 2 := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  have hval : s * S1 a s - Sc a s = -(9 / 8) := by
    unfold S1 Sc
    rw [hden]
    have e1 : s * (-(2 * a ^ 2 * s) / (4 * a ^ 2 / 3) ^ 2) = -(2 * a ^ 2 * s ^ 2) / (4 * a ^ 2 / 3) ^ 2 := by ring
    rw [e1, hsq]
    field_simp
    ring
  have : 1 * S1 a 1 - Sc a 1 ≤ 0 := by linarith
  linarith

end WDB234SA

namespace WDB234SA

noncomputable def Rr (a t : ℝ) : ℝ := Real.sqrt (a * a + t * t)
noncomputable def cc (a : ℝ) : ℝ := Real.sqrt (1 + a * a)
noncomputable def iR (a t : ℝ) : ℝ := (Rr a t)⁻¹
noncomputable def nnf (a t : ℝ) : ℝ := cc a - Rr a t
noncomputable def n1f (a t : ℝ) : ℝ := -(t * iR a t)
noncomputable def n2f (a t : ℝ) : ℝ := -((a * a * (iR a t * iR a t)) * iR a t)
noncomputable def qf (a e t : ℝ) : ℝ := 1 + (e * (a * a) * (iR a t * iR a t)) * (1 / 2)
noncomputable def q1f (a e t : ℝ) : ℝ := -((e * (a * a) * t) * ((iR a t * iR a t) * (iR a t * iR a t)))
noncomputable def q2f (a e t : ℝ) : ℝ := -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
    (4 * (e * (a * a)) * (t * t)) * (((iR a t * iR a t) * (iR a t * iR a t)) * (iR a t * iR a t))
noncomputable def ggf (a e t : ℝ) : ℝ := nnf a t * qf a e t
noncomputable def g1f (a e t : ℝ) : ℝ := n1f a t * qf a e t + nnf a t * q1f a e t
noncomputable def g2f (a e t : ℝ) : ℝ := (n2f a t * qf a e t + 2 * (n1f a t * q1f a e t)) + nnf a t * q2f a e t

lemma Rr_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < Rr a t :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos ha ha, mul_self_nonneg t])

lemma Rr_sq (a t : ℝ) : Rr a t * Rr a t = a * a + t * t :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t))

lemma iR_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < iR a t := inv_pos.2 (Rr_pos ha t)

lemma a2iR2_le {a : ℝ} (ha : 0 < a) (t : ℝ) : a * a * (iR a t * iR a t) ≤ 1 := by
  have hR := Rr_pos ha t
  have hs := Rr_sq a t
  have e : a * a * (iR a t * iR a t) = a * a / (Rr a t * Rr a t) := by unfold iR; rw [div_eq_mul_inv, mul_inv]
  rw [e, div_le_one (mul_pos hR hR), hs]; nlinarith [mul_self_nonneg t]

lemma tiR_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : t * iR a t ≤ 1 := by
  have hR := Rr_pos ha t
  have e : t * iR a t = t / Rr a t := by unfold iR; ring
  rw [e, div_le_one hR]
  unfold Rr
  calc t = Real.sqrt (t * t) := (Real.sqrt_mul_self ht).symm
    _ ≤ Real.sqrt (a * a + t * t) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg a])

lemma n1f_nonpos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : n1f a t ≤ 0 := by
  unfold n1f; have := iR_pos ha t; nlinarith

lemma q1f_nonpos {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht : 0 ≤ t) : q1f a e t ≤ 0 := by
  unfold q1f; have := iR_pos ha t; have : 0 ≤ e * (a * a) * t := by positivity
  have : 0 ≤ (iR a t * iR a t) * (iR a t * iR a t) := by positivity
  nlinarith

lemma one_le_qf {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) : 1 ≤ qf a e t := by
  unfold qf; have : 0 ≤ e * (a * a) * (iR a t * iR a t) := by have := iR_pos ha t; positivity
  linarith

lemma qf_le {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) : qf a e t ≤ 1 + e / 2 := by
  unfold qf
  have h := a2iR2_le ha t
  have : e * (a * a) * (iR a t * iR a t) = e * (a * a * (iR a t * iR a t)) := by ring
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left h he]

lemma g1f_le {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) : g1f a e t ≤ -(t * iR a t) := by
  unfold g1f
  have h1 := n1f_nonpos ha ht0
  have h2 := q1f_nonpos ha he ht0 (t := t)
  have h3 := one_le_qf ha he (t := t)
  have k1 : n1f a t * qf a e t ≤ n1f a t := by nlinarith
  have k2 : nnf a t * q1f a e t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnn h2
  unfold n1f at k1 ⊢
  linarith

lemma G1_split (a e b z t : ℝ) :
    z * ((1 - b * t) * g2f a e t - 2 * (b * g1f a e t)) =
      z * (-(2 * b) * g1f a e t) + z * (1 - b * t) * (n2f a t * qf a e t) + z * (1 - b * t) * (2 * (n1f a t * q1f a e t)) +
        z * (1 - b * t) * (nnf a t * q2f a e t) := by
  unfold g2f; ring

lemma G2_split (a e b t : ℝ) :
    (1 - b * t) * (g1f a e t * g1f a e t + ggf a e t * g2f a e t) - 2 * (b * (ggf a e t * g1f a e t)) =
      (-(2 * b) * ggf a e t * g1f a e t + (1 - b * t) * (g1f a e t * g1f a e t)) +
        ggf a e t * (1 - b * t) * (n2f a t * qf a e t) + ggf a e t * (1 - b * t) * (2 * (n1f a t * q1f a e t)) +
          ggf a e t * (1 - b * t) * (nnf a t * q2f a e t) := by
  unfold g2f; ring

lemma nq_cross_nonneg {a e t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (ht : 0 ≤ t) : 0 ≤ 2 * (n1f a t * q1f a e t) := by
  have := mul_nonneg_of_nonpos_of_nonpos (n1f_nonpos ha ht) (q1f_nonpos ha he ht); linarith

lemma cap_lower {a e t m z L : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hm0 : 0 ≤ m) (hmz : m ≤ z) (hL : 0 ≤ L) :
    -(z * (1 + e / 2) * L * (a * a * (iR a t * iR a t) * iR a t)) ≤ m * L * (n2f a t * qf a e t) := by
  have hk : 0 ≤ a * a * (iR a t * iR a t) * iR a t := by have := iR_pos ha t; positivity
  have hq1 := one_le_qf ha he (t := t)
  have hq2 := qf_le ha he (t := t)
  unfold n2f
  have e1 : m * L * (-(a * a * (iR a t * iR a t) * iR a t) * qf a e t) =
      -(m * qf a e t * (L * (a * a * (iR a t * iR a t) * iR a t))) := by ring
  rw [e1, neg_le_neg_iff]
  have hLk : 0 ≤ L * (a * a * (iR a t * iR a t) * iR a t) := mul_nonneg hL hk
  have k1 : m * qf a e t ≤ z * (1 + e / 2) := mul_le_mul hmz hq2 (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_right k1 hLk
  linarith

lemma P_right {a e b t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) (hL : 0 ≤ 1 - b * t) :
    2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) ≤
      -(2 * b) * ggf a e t * g1f a e t + (1 - b * t) * (g1f a e t * g1f a e t) := by
  have hg1 := g1f_le ha he ht0 hnn
  have hti : 0 ≤ t * iR a t := mul_nonneg ht0 (iR_pos ha t).le
  have hgn : nnf a t ≤ ggf a e t := by
    unfold ggf; have := one_le_qf ha he (t := t); nlinarith
  have hg0 : 0 ≤ ggf a e t := le_trans hnn hgn
  -- −g′ ≥ tiR ≥ 0
  have k1 : nnf a t * (t * iR a t) ≤ ggf a e t * (-g1f a e t) := mul_le_mul hgn (by linarith) hti hg0
  have hg1' : t * iR a t ≤ -g1f a e t := by linarith
  have k2 : (t * iR a t) * (t * iR a t) ≤ g1f a e t * g1f a e t := by
    nlinarith [mul_le_mul hg1' hg1' hti (le_trans hti hg1')]
  nlinarith [mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * b by linarith), mul_le_mul_of_nonneg_left k2 hL]

lemma P_left {a e b t z : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (hnn : 0 ≤ nnf a t) (hz : 0 ≤ z) :
    2 * b * z * (t * iR a t) ≤ z * (-(2 * b) * g1f a e t) := by
  have hg1 := g1f_le ha he ht0 hnn
  have : 0 ≤ 2 * b * z := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show t * iR a t ≤ -g1f a e t by linarith) this]

end WDB234SA

namespace WDB234SA

open Real

lemma cc_pos (a : ℝ) : 0 < cc a := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg a])

lemma cc_sq (a : ℝ) : cc a * cc a = 1 + a * a := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg a])

lemma one_le_cc (a : ℝ) : 1 ≤ cc a := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + a * a by nlinarith [mul_self_nonneg a])
  simpa [cc] using h

lemma nnf_mul (a t : ℝ) : nnf a t * (cc a + Rr a t) = 1 - t * t := by
  unfold nnf
  have h1 := cc_sq a
  have h2 := Rr_sq a t
  have e : (cc a - Rr a t) * (cc a + Rr a t) = cc a * cc a - Rr a t * Rr a t := by ring
  rw [e, h1, h2]; ring

lemma nnf_nonneg {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ nnf a t := by
  unfold nnf cc Rr
  have := Real.sqrt_le_sqrt (show a * a + t * t ≤ 1 + a * a by nlinarith)
  linarith

lemma nnf_anti_t {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : nnf a t ≤ nnf a s := by
  unfold nnf Rr
  have := Real.sqrt_le_sqrt (show a * a + s * s ≤ a * a + t * t by nlinarith)
  linarith

lemma nnf_anti_a {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : nnf b t ≤ nnf a t := by
  have hb : 0 ≤ b := le_trans ha hab
  have hab2 : a * a ≤ b * b := mul_self_le_mul_self ha hab
  have hDa : 0 < cc a + Rr a t := by
    have := cc_pos a; have : 0 ≤ Rr a t := Real.sqrt_nonneg _; linarith
  have hle : cc a + Rr a t ≤ cc b + Rr b t := by
    unfold cc Rr
    have := Real.sqrt_le_sqrt (show 1 + a * a ≤ 1 + b * b by linarith)
    have := Real.sqrt_le_sqrt (show a * a + t * t ≤ b * b + t * t by linarith)
    linarith
  have ea := nnf_mul a t
  have eb := nnf_mul b t
  have hnb : 0 ≤ nnf b t := nnf_nonneg ht0 ht1
  have k : nnf b t * (cc a + Rr a t) ≤ nnf a t * (cc a + Rr a t) := by
    have := mul_le_mul_of_nonneg_left hle hnb
    linarith
  exact le_of_mul_le_mul_right k hDa

lemma tR_mono {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) : s / Rr a s ≤ t / Rr a t := by
  have ht : 0 ≤ t := le_trans hs hst
  rw [div_le_div_iff₀ (Rr_pos ha s) (Rr_pos ha t)]
  have e1 : s * Rr a t = Real.sqrt (s * s * (a * a + t * t)) := by
    unfold Rr; rw [Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs]
  have e2 : t * Rr a s = Real.sqrt (t * t * (a * a + s * s)) := by
    unfold Rr; rw [Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  have hss : s * s ≤ t * t := mul_self_le_mul_self hs hst
  nlinarith [mul_le_mul_of_nonneg_left hss (mul_self_nonneg a)]

lemma tR_anti_a {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) : t / Rr b t ≤ t / Rr a t := by
  apply div_le_div_of_nonneg_left ht (Rr_pos ha t)
  unfold Rr
  apply Real.sqrt_le_sqrt
  have := mul_self_le_mul_self ha.le hab
  linarith

lemma sqR_mono {a b s t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) :
    s * s / (b * b + s * s) ≤ t * t / (a * a + t * t) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (by nlinarith [mul_pos hb hb, mul_self_nonneg s]) (by nlinarith [mul_pos ha ha, mul_self_nonneg t])]
  have hss : s * s ≤ t * t := mul_self_le_mul_self hs hst
  have haa : a * a ≤ b * b := mul_self_le_mul_self ha.le hab
  nlinarith [mul_le_mul hss haa (mul_self_nonneg a) (mul_self_nonneg t), mul_self_nonneg s]

lemma q_le {a a2 T T1 e e2 : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hT1 : 0 ≤ T1) (hT : T1 ≤ T) (he : 0 ≤ e) (hee : e ≤ e2) :
    1 + e / 2 * (a * a / (a * a + T * T)) ≤ 1 + e2 / 2 * (a2 * a2 / (a2 * a2 + T1 * T1)) := by
  have ha2 : 0 < a2 := lt_of_lt_of_le ha haa
  have hS : a * a / (a * a + T * T) ≤ a2 * a2 / (a2 * a2 + T1 * T1) := by
    rw [div_le_div_iff₀ (by nlinarith [mul_pos ha ha, mul_self_nonneg T]) (by nlinarith [mul_pos ha2 ha2, mul_self_nonneg T1])]
    have h1 : a * a ≤ a2 * a2 := mul_self_le_mul_self ha.le haa
    have h2 : T1 * T1 ≤ T * T := mul_self_le_mul_self hT1 hT
    nlinarith [mul_le_mul h1 h2 (mul_self_nonneg T1) (mul_self_nonneg a2)]
  have hS0 : 0 ≤ a * a / (a * a + T * T) := div_nonneg (mul_self_nonneg a) (by nlinarith [mul_self_nonneg a, mul_self_nonneg T])
  have hS2 : 0 ≤ a2 * a2 / (a2 * a2 + T1 * T1) := le_trans hS0 hS
  have : e / 2 * (a * a / (a * a + T * T)) ≤ e2 / 2 * (a2 * a2 / (a2 * a2 + T1 * T1)) :=
    mul_le_mul (by linarith) hS hS0 (by linarith)
  linarith

lemma mass_le {a a1 β : ℝ} (ha1 : 0 ≤ a1) (haa : a1 ≤ a) (ha : a ≤ 1 / 2) (hβ : 30 / 31 ≤ β) :
    1 / cc a - β * (a - a * a / cc a) ≤ 1 / cc a1 - 30 / 31 * (a1 - a1 * a1) := by
  have ha0 : 0 ≤ a := le_trans ha1 haa
  have hc := one_le_cc a
  have hcp := cc_pos a
  have h1 : 1 / cc a ≤ 1 / cc a1 := by
    apply one_div_le_one_div_of_le (cc_pos a1)
    unfold cc
    exact Real.sqrt_le_sqrt (by nlinarith [mul_self_le_mul_self ha1 haa])
  have h2 : a * a / cc a ≤ a * a := div_le_self (mul_self_nonneg a) hc
  have h3 : a1 - a1 * a1 ≤ a - a * a := by
    nlinarith [mul_nonneg (sub_nonneg.2 haa) (show (0 : ℝ) ≤ 1 - a - a1 by linarith)]
  have h4 : 0 ≤ a - a * a / cc a := by
    nlinarith [h2, mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) ha0]
  have h5 : 30 / 31 * (a1 - a1 * a1) ≤ β * (a - a * a / cc a) := by
    have : 30 / 31 * (a - a * a / cc a) ≤ β * (a - a * a / cc a) := mul_le_mul_of_nonneg_right hβ h4
    have : 30 / 31 * (a1 - a1 * a1) ≤ 30 / 31 * (a - a * a / cc a) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    linarith
  linarith

lemma eps_le {m : ℕ} (hm : 30 ≤ m) {a a2 e : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hL : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3)
    (he0 : 0 ≤ e) (he : 1 / 30 ≤ e ∨ 2025 * a2 ^ 4 ≤ 208 * e ^ 3) : 1 / (m : ℝ) ≤ e := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  rcases he with h | h
  · have : 1 / (m : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hm0
    linarith
  · have ha4 : a ^ 4 ≤ a2 ^ 4 := pow_le_pow_left₀ ha.le haa 4
    have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have k : (1 / (m : ℝ)) ^ 3 ≤ e ^ 3 := by
      rw [div_pow, one_pow, div_le_iff₀ hm3]
      nlinarith [mul_le_mul_of_nonneg_right ha4 hm3.le, mul_le_mul_of_nonneg_right h hm3.le]
    exact (pow_le_pow_iff_left₀ (by positivity) he0 (by norm_num)).1 k

lemma piece_left {a a2 β t tl A B N1 : ℝ} (ha : 0 < a) (haa : a ≤ a2) (hβ : 30 / 31 ≤ β) (htl : 0 ≤ tl) (ht : tl ≤ t)
    (hA0 : 0 ≤ A) (hA : A ≤ tl / Rr a2 tl) (hm : min 1 (B / N1) ≤ 1) :
    2 * (30 / 31) * A * min 1 (B / N1) ≤ 2 * β * (t / Rr a t) := by
  have k1 : A ≤ t / Rr a t := le_trans hA (le_trans (tR_anti_a ha haa htl) (tR_mono ha htl ht))
  have htR : 0 ≤ t / Rr a t := div_nonneg (le_trans htl ht) (Rr_pos ha t).le
  have k2 : A * min 1 (B / N1) ≤ t / Rr a t := le_trans (mul_le_of_le_one_right hA0 hm) k1
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) htR, k2]

lemma piece_right {a a1 a2 β t tl tr T T1 A B C N1 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (ha : 0 < a) (haa : a ≤ a2)
    (hβ : 30 / 31 ≤ β) (hβ1 : β ≤ 1) (htl : 0 ≤ tl) (ht : tl ≤ t) (htr : t ≤ tr) (htr1 : tr ≤ 1)
    (hT1 : 0 ≤ T1) (hT : T1 ≤ T) (hTt : T ≤ t) (hnT : 0 < nnf a T)
    (hA0 : 0 ≤ A) (hA : A ≤ tl / Rr a2 tl) (hB0 : 0 ≤ B) (hB : B ≤ nnf a2 tr) (hN : nnf a1 T1 ≤ N1)
    (hC0 : 0 ≤ C) (hC : C ≤ (1 - tr) * (tl * tl / (a2 * a2 + tl * tl))) (flag : Bool) (hflag : flag = true → T ≤ tl) :
    2 * (30 / 31) * A * min 1 (B / N1) + (if flag then C / N1 else 0) ≤
      (2 * β * nnf a t * (t / Rr a t) + (1 - β * t) * (t * t / (a * a + t * t))) / nnf a T := by
  have ht0 : 0 ≤ t := le_trans htl ht
  have ht1 : t ≤ 1 := le_trans htr htr1
  have hT0 : 0 ≤ T := le_trans hT1 hT
  have hT11 : T ≤ 1 := le_trans hTt ht1
  -- n(T) ≤ N1, B ≤ n(t)
  have hnTN : nnf a T ≤ N1 := le_trans (nnf_anti_t hT1 hT) (le_trans (nnf_anti_a ha1 haa1 hT1 (le_trans hT hT11)) hN)
  have hN1 : 0 < N1 := lt_of_lt_of_le hnT hnTN
  have htr0 : 0 ≤ tr := le_trans ht0 htr
  have hBn : B ≤ nnf a t := le_trans hB (le_trans (nnf_anti_a ha.le haa htr0 htr1) (nnf_anti_t ht0 htr))
  have hnt0 : 0 ≤ nnf a t := le_trans hB0 hBn
  have hAt : A ≤ t / Rr a t := le_trans hA (le_trans (tR_anti_a ha haa htl) (tR_mono ha htl ht))
  have htR : 0 ≤ t / Rr a t := div_nonneg ht0 (Rr_pos ha t).le
  -- first term: 2β0 A min(1, B/N1) ≤ 2β n(t)(t/R)/n(T)
  have hmin : min 1 (B / N1) ≤ nnf a t / nnf a T := by
    apply le_trans (min_le_right _ _)
    rw [div_le_div_iff₀ hN1 hnT]
    exact mul_le_mul hBn hnTN hnT.le hnt0
  have hm0 : 0 ≤ min 1 (B / N1) := le_min zero_le_one (div_nonneg hB0 hN1.le)
  have k1 : 2 * (30 / 31) * A * min 1 (B / N1) ≤ 2 * β * nnf a t * (t / Rr a t) / nnf a T := by
    have e : 2 * β * nnf a t * (t / Rr a t) / nnf a T = 2 * β * (t / Rr a t) * (nnf a t / nnf a T) := by
      ring
    rw [e]
    have hq : 0 ≤ nnf a t / nnf a T := div_nonneg hnt0 hnT.le
    have : A * min 1 (B / N1) ≤ (t / Rr a t) * (nnf a t / nnf a T) := mul_le_mul hAt hmin hm0 htR
    nlinarith [mul_nonneg (sub_nonneg.2 hβ) (mul_nonneg htR hq)]
  -- second term
  have hL : 0 ≤ 1 - β * t := by nlinarith
  have hsq0 : 0 ≤ t * t / (a * a + t * t) := div_nonneg (mul_self_nonneg t) (by nlinarith [mul_self_nonneg a, mul_self_nonneg t])
  have k2 : (if flag then C / N1 else 0) ≤ (1 - β * t) * (t * t / (a * a + t * t)) / nnf a T := by
    cases flag with
    | false => rw [if_neg (by decide)]; exact div_nonneg (mul_nonneg hL hsq0) hnT.le
    | true =>
      rw [if_pos rfl]
      have hTl : T ≤ tl := hflag rfl
      have hsq : tl * tl / (a2 * a2 + tl * tl) ≤ t * t / (a * a + t * t) := sqR_mono ha haa htl ht
      have hLb : 1 - tr ≤ 1 - β * t := by nlinarith
      have hsl0 : 0 ≤ tl * tl / (a2 * a2 + tl * tl) := div_nonneg (mul_self_nonneg tl) (by nlinarith [mul_self_nonneg a2, mul_self_nonneg tl])
      have hC' : C ≤ (1 - β * t) * (t * t / (a * a + t * t)) := by
        have h1r : 0 ≤ 1 - tr := by linarith
        exact le_trans hC (mul_le_mul hLb hsq hsl0 hL)
      exact div_le_div₀ (mul_nonneg hL hsq0) hC' hnT hnTN
  have e2 : (2 * β * nnf a t * (t / Rr a t) + (1 - β * t) * (t * t / (a * a + t * t))) / nnf a T =
      2 * β * nnf a t * (t / Rr a t) / nnf a T + (1 - β * t) * (t * t / (a * a + t * t)) / nnf a T := add_div _ _ _
  rw [e2]
  linarith

end WDB234SA

namespace WDB234SA

open Real Finset

noncomputable def wpc (N : ℕ) (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))

noncomputable def mpc (N : ℕ) (i : ℕ) : ℝ := (((i : ℝ) + 1) ^ 2 - (i : ℝ) ^ 2) / (2 * (N : ℝ) ^ 2)

lemma piece_le (N : ℕ) (i : ℕ) (hN : 0 < N) : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
  div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast hN.le)

lemma int_id_piece (N i : ℕ) : ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t = mpc N i := by
  rw [integral_id, mpc]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have hN : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    first | (field_simp; done) | (field_simp; ring)

lemma wpc_lip (N : ℕ) (hN : 0 < N) (ξ η : ℝ) (i : ℕ) : |wpc N ξ i - wpc N η i| ≤ |ξ - η| * mpc N i := by
  have hle := piece_le N i hN
  have h0 : 0 ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cf : ∀ x : ℝ, Continuous (fun t : ℝ => 1 - Real.cos (x * t)) := fun x => by fun_prop
  have e : wpc N ξ i - wpc N η i = ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (Real.cos (η * t) - Real.cos (ξ * t)) := by
    unfold wpc
    rw [← intervalIntegral.integral_sub ((cf ξ).intervalIntegrable _ _) ((cf η).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr; intro t _; simp only; ring
  rw [e, ← int_id_piece, ← intervalIntegral.integral_const_mul]
  have hb := intervalIntegral.norm_integral_le_of_norm_le hle
    (f := fun t => Real.cos (η * t) - Real.cos (ξ * t)) (g := fun t => |ξ - η| * t)
    (Filter.Eventually.of_forall fun t ht => by
      have ht0 : 0 ≤ t := le_trans h0 ht.1.le
      have := Real.abs_cos_sub_cos_le (η * t) (ξ * t)
      rw [Real.norm_eq_abs]
      calc |Real.cos (η * t) - Real.cos (ξ * t)| ≤ |η * t - ξ * t| := this
        _ = |ξ - η| * t := by rw [← sub_mul, abs_mul, abs_of_nonneg ht0, abs_sub_comm])
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := MeasureTheory.volume) _ _)
  simpa [Real.norm_eq_abs] using hb

lemma wpc_closed (N : ℕ) {ξ : ℝ} (hξ : ξ ≠ 0) (i : ℕ) :
    wpc N ξ i = (((i : ℝ) + 1) / N - (i : ℝ) / N) - (Real.sin (ξ * (((i : ℝ) + 1) / N)) - Real.sin (ξ * ((i : ℝ) / N))) / ξ := by
  unfold wpc
  have hd : ∀ t ∈ Set.uIcc ((i : ℝ) / N) (((i : ℝ) + 1) / N),
      HasDerivAt (fun t => t - Real.sin (ξ * t) / ξ) (1 - Real.cos (ξ * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => ξ * t) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
    have h := (hasDerivAt_id t).sub ((h1.sin).div_const ξ)
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ => 1 - Real.cos (ξ * t)).intervalIntegrable _ _)]
  ring

lemma abel_id (c s : ℕ → ℝ) (hs0 : s 0 = 0) : ∀ n : ℕ,
    ∑ i ∈ range (n + 1), c i * (s (i + 1) - s i) = c n * s (n + 1) - ∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)
  | 0 => by simp [hs0]
  | n + 1 => by
    rw [sum_range_succ, abel_id c s hs0 n, sum_range_succ]
    ring

lemma abel_bound (c s : ℕ → ℝ) (hs0 : s 0 = 0) (hs : ∀ j, |s j| ≤ 1) (n : ℕ) :
    |∑ i ∈ range (n + 1), c i * (s (i + 1) - s i)| ≤ |c n| + ∑ i ∈ range n, |c (i + 1) - c i| := by
  rw [abel_id c s hs0 n]
  have h1 : |c n * s (n + 1)| ≤ |c n| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs _)
  have h2 : |∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)| ≤ ∑ i ∈ range n, |c (i + 1) - c i| := by
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs _)
  calc |c n * s (n + 1) - ∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)|
      ≤ |c n * s (n + 1)| + |∑ i ∈ range n, (c (i + 1) - c i) * s (i + 1)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

lemma tail_bound (n : ℕ) (c : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∑ i ∈ range (n + 1), c i) / ((n + 1 : ℕ) : ℝ) - (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ ≤
      ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
  set N : ℕ := n + 1 with hNdef
  have hNp : (0 : ℝ) < N := by rw [hNdef]; positivity
  set s : ℕ → ℝ := fun j => Real.sin (ξ * ((j : ℝ) / N)) with hsdef
  have hs0 : s 0 = 0 := by simp [hsdef]
  have hs : ∀ j, |s j| ≤ 1 := fun j => Real.abs_sin_le_one _
  have hw : ∀ i, c i * wpc N ξ i = c i * (1 / N) - c i * (s (i + 1) - s i) / ξ := by
    intro i
    rw [wpc_closed N hξ.ne' i]
    simp only [hsdef]
    push_cast
    ring
  rw [sum_congr rfl (fun i _ => hw i), sum_sub_distrib, ← sum_mul, ← sum_div]
  have hab := abel_bound c s hs0 hs n
  have k : (∑ i ∈ range N, c i * (s (i + 1) - s i)) / ξ ≤ (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ :=
    div_le_div_of_nonneg_right (le_trans (le_abs_self _) hab) hξ.le
  have e : (∑ i ∈ range N, c i) * (1 / N) = (∑ i ∈ range N, c i) / N := by ring
  rw [e]
  linarith

theorem check_sound (n G : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (K : ℝ → ℝ) (hK : Monotone K) (Kinf : ℝ) (hKinf : ∀ ξ, K ξ ≤ Kinf)
    (hcen : ∀ g : ℕ, g < G → K ((14 + 2 * (g : ℝ)) / 4) ≤
      ∑ i ∈ range (n + 1), c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - (1 / 4) * ∑ i ∈ range (n + 1), c i * mpc (n + 1) i)
    (htail : Kinf ≤ (∑ i ∈ range (n + 1), c i) / ((n + 1 : ℕ) : ℝ) -
      (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ((6 + (G : ℝ)) / 2)) :
    ∀ ξ : ℝ, 3 ≤ ξ → K ξ ≤ ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
  intro ξ hξ
  have hNp : 0 < n + 1 := Nat.succ_pos n
  rcases le_or_gt ((6 + (G : ℝ)) / 2) ξ with hT | hT
  · -- tail
    have hX : 0 < (6 + (G : ℝ)) / 2 := by positivity
    have hV : 0 ≤ |c n| + ∑ i ∈ range n, |c (i + 1) - c i| := by positivity
    have k1 : (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ξ ≤ (|c n| + ∑ i ∈ range n, |c (i + 1) - c i|) / ((6 + (G : ℝ)) / 2) :=
      div_le_div_of_nonneg_left hV hX hT
    have k2 := tail_bound n c (show 0 < ξ by linarith)
    linarith [hKinf ξ]
  · -- centre g = ⌊2(ξ − 3)⌋
    set g : ℕ := ⌊2 * (ξ - 3)⌋₊ with hg
    have hx0 : 0 ≤ 2 * (ξ - 3) := by linarith
    have hfl := Nat.floor_le hx0
    have hfl2 := Nat.lt_floor_add_one (2 * (ξ - 3))
    rw [← hg] at hfl hfl2
    have hgG : g < G := by
      have : (g : ℝ) < G := by linarith
      exact_mod_cast this
    have hlo : (13 + 2 * (g : ℝ)) / 4 - 1 / 4 ≤ ξ := by linarith
    have hhi : ξ ≤ (14 + 2 * (g : ℝ)) / 4 := by linarith
    have hcg := hcen g hgG
    -- Lipschitz step from the centre
    have hstep : ∑ i ∈ range (n + 1), c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - (1 / 4) * ∑ i ∈ range (n + 1), c i * mpc (n + 1) i ≤
        ∑ i ∈ range (n + 1), c i * wpc (n + 1) ξ i := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      have hl := wpc_lip (n + 1) hNp ξ ((13 + 2 * (g : ℝ)) / 4) i
      have hd : |ξ - (13 + 2 * (g : ℝ)) / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      have hm : 0 ≤ mpc (n + 1) i := by
        unfold mpc; apply div_nonneg _ (by positivity); nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have h1 : wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * mpc (n + 1) i ≤ wpc (n + 1) ξ i := by
        have := (abs_le.1 hl).1
        nlinarith [mul_le_mul_of_nonneg_right hd hm]
      calc c i * wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * (c i * mpc (n + 1) i)
          = c i * (wpc (n + 1) ((13 + 2 * (g : ℝ)) / 4) i - 1 / 4 * mpc (n + 1) i) := by ring
        _ ≤ c i * wpc (n + 1) ξ i := mul_le_mul_of_nonneg_left h1 (hc i)
    have hKm : K ξ ≤ K ((14 + 2 * (g : ℝ)) / 4) := hK hhi
    linarith

end WDB234SA

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral

noncomputable def RR (a t : ℝ) : ℝ := Real.sqrt (a ^ 2 + t ^ 2)

lemma RR_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < RR a t := Real.sqrt_pos.2 (by positivity)

lemma RR_sq (a t : ℝ) : RR a t ^ 2 = a ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)

lemma hasDerivAt_RR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (RR a) (t / RR a t) t := by
  have hp : 0 < a ^ 2 + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * t) t := by
    have h := ((hasDerivAt_id t).pow 2).const_add (a ^ 2)
    exact h.congr_deriv (by norm_num)
  have h := h1.sqrt hp.ne'
  have hR := (RR_pos ha t).ne'
  unfold RR at hR
  have e : 2 * t / (2 * Real.sqrt (a ^ 2 + t ^ 2)) = t / RR a t := by
    unfold RR; field_simp
  exact (h.congr_deriv e : _)

lemma RR_cont {a : ℝ} (ha : 0 < a) : Continuous (RR a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_RR ha t).continuousAt

lemma hasDerivAt_tR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (fun t => t / RR a t) (a ^ 2 / RR a t ^ 3) t := by
  have hR := RR_pos ha t
  have h := (hasDerivAt_id t).div (hasDerivAt_RR ha t) hR.ne'
  have hs := RR_sq a t
  have hR0 := hR.ne'
  have e : (1 * RR a t - id t * (t / RR a t)) / RR a t ^ 2 = a ^ 2 / RR a t ^ 3 := by
    calc (1 * RR a t - id t * (t / RR a t)) / RR a t ^ 2 = (RR a t ^ 2 - t ^ 2) / RR a t ^ 3 := by
          simp only [id]; field_simp; try ring
      _ = a ^ 2 / RR a t ^ 3 := by rw [hs]; ring
  exact (h.congr_deriv e : _)

lemma hasDerivAt_invR {a : ℝ} (ha : 0 < a) (t : ℝ) : HasDerivAt (fun t => -(a ^ 2 / RR a t)) (a ^ 2 * t / RR a t ^ 3) t := by
  have hR := RR_pos ha t
  have h := ((hasDerivAt_const t (a ^ 2)).div (hasDerivAt_RR ha t) hR.ne').neg
  have hR0 := hR.ne'
  have e : -((0 * RR a t - a ^ 2 * (t / RR a t)) / RR a t ^ 2) = a ^ 2 * t / RR a t ^ 3 := by
    field_simp; try ring
  exact (h.congr_deriv e : _)

lemma cR3_cont {a : ℝ} (ha : 0 < a) : Continuous (fun t => a ^ 2 / RR a t ^ 3) :=
  continuous_const.div ((RR_cont ha).pow 3) (fun t => pow_ne_zero 3 (RR_pos ha t).ne')

theorem mass_eq {a β : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) = 1 / RR a 1 - β * (a - a ^ 2 / RR a 1) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t / RR a t + β * (a ^ 2 / RR a t)) ((1 - β * t) * (a ^ 2 / RR a t ^ 3)) t := by
    intro t _
    have h := (hasDerivAt_tR ha t).sub ((hasDerivAt_invR ha t).const_mul β)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hR0 : RR a 0 = a := by unfold RR; simp [Real.sqrt_sq ha.le]
  have hcont : Continuous (fun t => (1 - β * t) * (a ^ 2 / RR a t ^ 3)) := by
    have := cR3_cont ha; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1), hR0]
  have ha0 : a ≠ 0 := ha.ne'
  have hR1 := (RR_pos ha 1).ne'
  field_simp
  ring

lemma one_sub_cos_le_min {x : ℝ} (hx : 0 ≤ x) : 1 - Real.cos x ≤ min 2 x := by
  apply le_min
  · linarith [Real.neg_one_le_cos x]
  · rcases le_or_gt x 2 with h | h
    · have := Real.one_sub_sq_div_two_le_cos (x := x)
      nlinarith
    · linarith [Real.neg_one_le_cos x]

noncomputable def kplus (x : ℝ) : ℝ := x + 2 - Real.sqrt (x ^ 2 + 4)

lemma kplus_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) : kplus x ≤ kplus y := by
  unfold kplus
  have hy0 : 0 ≤ y := le_trans h0 hxy
  -- √(y²+4) − √(x²+4) ≤ y − x
  have hx4 : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hy4 : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have sx := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 4 by positivity)
  have sy := Real.sq_sqrt (show (0 : ℝ) ≤ y ^ 2 + 4 by positivity)
  have hle : Real.sqrt (x ^ 2 + 4) ≤ Real.sqrt (y ^ 2 + 4) := Real.sqrt_le_sqrt (by nlinarith)
  have hxs : x ≤ Real.sqrt (x ^ 2 + 4) := by nlinarith
  have hys : y ≤ Real.sqrt (y ^ 2 + 4) := by nlinarith
  -- (√Y − √X)(√Y + √X) = y² − x² = (y − x)(y + x) and √Y + √X ≥ y + x
  have key : (Real.sqrt (y ^ 2 + 4) - Real.sqrt (x ^ 2 + 4)) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) =
      (y - x) * (y + x) := by nlinarith [sx, sy]
  have hsum : 0 < Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4) := by linarith
  have k1 : (Real.sqrt (y ^ 2 + 4) - Real.sqrt (x ^ 2 + 4)) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) ≤
      (y - x) * (Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4)) := by
    rw [key]
    exact mul_le_mul_of_nonneg_left (show y + x ≤ Real.sqrt (y ^ 2 + 4) + Real.sqrt (x ^ 2 + 4) by linarith)
      (show 0 ≤ y - x by linarith)
  have k2 := le_of_mul_le_mul_right k1 hsum
  linarith

theorem kappa_le {a ξ β : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) ≤ kplus (a * ξ) := by
  set ts : ℝ := 2 / ξ with hts
  have hts0 : 0 < ts := by positivity
  set U : ℝ := max 1 ts with hU
  have hU1 : 1 ≤ U := le_max_left _ _
  have hUt : ts ≤ U := le_max_right _ _
  have hk := cR3_cont ha
  set f : ℝ → ℝ := fun t => a ^ 2 / RR a t ^ 3 * min 2 (ξ * t) with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hk0 : ∀ t, 0 ≤ a ^ 2 / RR a t ^ 3 := fun t => div_nonneg (by positivity) (pow_nonneg (RR_pos ha t).le 3)
  -- step 1: pointwise ≤ f on [0,1], then extend to [0, U]
  have s1 : ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) ≤ ∫ t in (0 : ℝ)..1, f t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t => (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))).intervalIntegrable 0 1)
      (hfc.intervalIntegrable 0 1)
    intro t ht
    have hL0 : 0 ≤ 1 - β * t := by nlinarith [ht.1, ht.2]
    have hL1 : 1 - β * t ≤ 1 := by nlinarith [ht.1]
    have hw := one_sub_cos_le_min (show 0 ≤ ξ * t by nlinarith [ht.1])
    have hw0 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
    simp only [hf]
    have := hk0 t
    calc (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))
        ≤ 1 * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) := by gcongr
      _ ≤ a ^ 2 / RR a t ^ 3 * min 2 (ξ * t) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hw this
  have hf0 : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => by
    simp only [hf]; exact mul_nonneg (hk0 t) (le_min (by norm_num) (by nlinarith))
  have s2 : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..U, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 1) (hfc.intervalIntegrable 1 U)]
    have : 0 ≤ ∫ t in (1 : ℝ)..U, f t := intervalIntegral.integral_nonneg hU1 fun t ht => hf0 t (by linarith [ht.1])
    linarith
  -- step 2: closed form on [0, ts] ∪ [ts, U]
  have e1 : ∫ t in (0 : ℝ)..ts, f t = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) := by
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) ts, f t = ξ * (a ^ 2 * t / RR a t ^ 3) := by
      intro t ht
      rw [uIcc_of_le hts0.le] at ht
      simp only [hf]
      have hm : min 2 (ξ * t) = ξ * t := min_eq_right (by
        have := ht.2; rw [hts] at this
        have k : ξ * t ≤ ξ * (2 / ξ) := mul_le_mul_of_nonneg_left this hξ.le
        have e2 : ξ * (2 / ξ) = 2 := by field_simp
        linarith)
      rw [hm]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_invR ha t)
        (((continuous_const.mul continuous_id).div ((RR_cont ha).pow 3) (fun t => pow_ne_zero 3 (RR_pos ha t).ne') :
          Continuous fun t => a ^ 2 * t / RR a t ^ 3).intervalIntegrable 0 ts)]
    ring
  have e2 : ∫ t in ts..U, f t = 2 * (U / RR a U - ts / RR a ts) := by
    have hcongr : ∀ t ∈ uIcc ts U, f t = 2 * (a ^ 2 / RR a t ^ 3) := by
      intro t ht
      rw [uIcc_of_le hUt] at ht
      simp only [hf]
      have hm : min 2 (ξ * t) = 2 := min_eq_left (by
        have := ht.1; rw [hts] at this
        have k : ξ * (2 / ξ) ≤ ξ * t := mul_le_mul_of_nonneg_left this hξ.le
        have e2 : ξ * (2 / ξ) = 2 := by field_simp
        linarith)
      rw [hm]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_tR ha t) (hk.intervalIntegrable ts U)]
  have s3 : ∫ t in (0 : ℝ)..U, f t = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (U / RR a U - ts / RR a ts) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 ts) (hfc.intervalIntegrable ts U), e1, e2]
  -- step 3: compare with k⁺(aξ)
  have hR0 : RR a 0 = a := by unfold RR; simp [Real.sqrt_sq ha.le]
  have hUR : U / RR a U ≤ 1 := by
    rw [div_le_one (RR_pos ha U)]
    unfold RR
    calc U = Real.sqrt (U ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (a ^ 2 + U ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  -- RR a ts = Q/ξ with Q = √((aξ)² + 4)
  have ha0 := ha.ne'
  have hξ0 := hξ.ne'
  set Q : ℝ := Real.sqrt ((a * ξ) ^ 2 + 4) with hQ
  have hQp : 0 < Q := Real.sqrt_pos.2 (by positivity)
  have hQ2 : Q ^ 2 = (a * ξ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs : RR a ts = Q / ξ := by
    have e : a ^ 2 + ts ^ 2 = ((a * ξ) ^ 2 + 4) / ξ ^ 2 := by rw [hts]; field_simp; ring
    unfold RR
    rw [e, Real.sqrt_div' _ (sq_nonneg ξ), Real.sqrt_sq hξ.le]
  have key : ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (1 - ts / RR a ts) = kplus (a * ξ) := by
    unfold kplus
    rw [hR0, hs, hts, ← hQ]
    have hQ0 := hQp.ne'
    calc ξ * (a ^ 2 / a - a ^ 2 / (Q / ξ)) + 2 * (1 - 2 / ξ / (Q / ξ))
        = a * ξ + 2 - ((a * ξ) ^ 2 + 4) / Q := by field_simp; ring
      _ = a * ξ + 2 - Q ^ 2 / Q := by rw [hQ2]
      _ = a * ξ + 2 - Q := by rw [pow_two, mul_div_assoc, div_self hQ0, mul_one]
  have hfin : 2 * (U / RR a U - ts / RR a ts) ≤ 2 * (1 - ts / RR a ts) := by linarith
  calc ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t))
      ≤ ∫ t in (0 : ℝ)..U, f t := le_trans s1 s2
    _ = ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (U / RR a U - ts / RR a ts) := s3
    _ ≤ ξ * (a ^ 2 / RR a 0 - a ^ 2 / RR a ts) + 2 * (1 - ts / RR a ts) := by linarith
    _ = kplus (a * ξ) := key

end WDB234SA

namespace WDB234SA

open Real

lemma ediv_le_div {p q : ℤ} (hq : 0 < q) : (((p / q : ℤ)) : ℝ) ≤ (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hqR]
  have := Int.ediv_mul_le p hq.ne'
  exact_mod_cast this

lemma div_le_cdiv {p q : ℤ} (hq : 0 < q) : (p : ℝ) / q ≤ ((-((-p) / q) : ℤ) : ℝ) := by
  have h := ediv_le_div (p := -p) hq
  push_cast at h ⊢
  have e : -(p : ℝ) / q = -((p : ℝ) / q) := neg_div _ _
  linarith

lemma encA {A a T D : ℤ} (hD : 0 < D) (hA : 0 ≤ A) (hT : 0 ≤ T) (ha : 0 < a)
    (h : A * A * (a * a + T * T) ≤ T * T * D * D) :
    (A : ℝ) / D ≤ ((T : ℝ) / D) / Real.sqrt (((a : ℝ) / D) ^ 2 + ((T : ℝ) / D) ^ 2) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  set x : ℝ := (A : ℝ) / D with hx
  set t : ℝ := (T : ℝ) / D with ht
  set b : ℝ := (a : ℝ) / D with hb
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast hA) hDR.le
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hT) hDR.le
  have hb0 : 0 < b := div_pos haR hDR
  have hS : 0 < b ^ 2 + t ^ 2 := by positivity
  have hsq : x * x * (b * b + t * t) ≤ t * t := by
    have hR : ((A * A * (a * a + T * T) : ℤ) : ℝ) ≤ ((T * T * D * D : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
    have e1 : x * x * (b * b + t * t) = ((A : ℝ) * A * ((a : ℝ) * a + (T : ℝ) * T)) / (D : ℝ) ^ 4 := by
      rw [hx, ht, hb]; field_simp; try ring
    have e2 : t * t = ((T : ℝ) * T * D * D) / (D : ℝ) ^ 4 := by rw [ht]; field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR hD4.le
  rw [le_div_iff₀ (Real.sqrt_pos.2 hS)]
  have hsx : x * Real.sqrt (b ^ 2 + t ^ 2) = Real.sqrt (x * x * (b ^ 2 + t ^ 2)) := by
    rw [Real.sqrt_mul (mul_self_nonneg x), Real.sqrt_mul_self hx0]
  rw [hsx]
  calc Real.sqrt (x * x * (b ^ 2 + t ^ 2)) ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith [hsq])
    _ = t := Real.sqrt_mul_self ht0

lemma sub_sqrt_core {b x y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hu : 0 ≤ x - y - b * b)
    (h : 4 * (b * b) * y ≤ (x - y - b * b) * (x - y - b * b)) : b ≤ Real.sqrt x - Real.sqrt y := by
  have hsy := Real.sq_sqrt hy
  have hsy0 := Real.sqrt_nonneg y
  have k1 : 2 * b * Real.sqrt y ≤ x - y - b * b := by
    have hl : 0 ≤ 2 * b * Real.sqrt y := by positivity
    have : (2 * b * Real.sqrt y) * (2 * b * Real.sqrt y) ≤ (x - y - b * b) * (x - y - b * b) := by
      have e : (2 * b * Real.sqrt y) * (2 * b * Real.sqrt y) = 4 * (b * b) * (Real.sqrt y) ^ 2 := by ring
      rw [e, hsy]; exact h
    exact (mul_self_le_mul_self_iff hl hu).2 this
  have k2 : (b + Real.sqrt y) ^ 2 ≤ x := by nlinarith [hsy, k1]
  have k3 : b + Real.sqrt y ≤ Real.sqrt x := by
    have : 0 ≤ b + Real.sqrt y := by positivity
    calc b + Real.sqrt y = Real.sqrt ((b + Real.sqrt y) ^ 2) := (Real.sqrt_sq this).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt k2
  linarith

lemma sub_sqrt_le_core {n x y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (h : x - n * n - y ≤ 0 ∨ (x - n * n - y) * (x - n * n - y) ≤ 4 * (n * n) * y) : Real.sqrt x - Real.sqrt y ≤ n := by
  have hsy := Real.sq_sqrt hy
  have hsy0 := Real.sqrt_nonneg y
  have k1 : x - n * n - y ≤ 2 * n * Real.sqrt y := by
    rcases h with h | h
    · have : 0 ≤ 2 * n * Real.sqrt y := by positivity
      linarith
    · have hr : 0 ≤ 2 * n * Real.sqrt y := by positivity
      by_contra hc
      push_neg at hc
      have hpos : 0 < x - n * n - y := lt_of_le_of_lt hr hc
      have : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) < (x - n * n - y) * (x - n * n - y) :=
        mul_self_lt_mul_self hr hc
      have e : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) = 4 * (n * n) * y := by
        have : (2 * n * Real.sqrt y) * (2 * n * Real.sqrt y) = 4 * (n * n) * (Real.sqrt y) ^ 2 := by ring
        rw [this, hsy]
      linarith
  have k2 : x ≤ (n + Real.sqrt y) ^ 2 := by nlinarith [hsy, k1]
  have k3 : Real.sqrt x ≤ n + Real.sqrt y := by
    have : 0 ≤ n + Real.sqrt y := by positivity
    calc Real.sqrt x ≤ Real.sqrt ((n + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt k2
      _ = n + Real.sqrt y := Real.sqrt_sq this
  linarith

lemma encB {B X Y D : ℤ} (hD : 0 < D) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hu : 0 ≤ X - Y - B * B)
    (h : 4 * B * B * Y ≤ (X - Y - B * B) * (X - Y - B * B)) :
    (B : ℝ) / D ≤ Real.sqrt ((X : ℝ) / D ^ 2) - Real.sqrt ((Y : ℝ) / D ^ 2) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  apply sub_sqrt_core (div_nonneg (by exact_mod_cast hB) hDR.le) (div_nonneg (by exact_mod_cast hY) hD2.le)
  · have hR : (0 : ℝ) ≤ ((X - Y - B * B : ℤ) : ℝ) := by exact_mod_cast hu
    push_cast at hR
    have e : (X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D) = ((X : ℝ) - Y - B * B) / D ^ 2 := by
      field_simp; try ring
    rw [e]; exact div_nonneg hR hD2.le
  · have hR : ((4 * B * B * Y : ℤ) : ℝ) ≤ (((X - Y - B * B) * (X - Y - B * B) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have e1 : 4 * ((B : ℝ) / D * ((B : ℝ) / D)) * ((Y : ℝ) / D ^ 2) = (4 * B * B * Y : ℝ) / D ^ 4 := by field_simp; try ring
    have e2 : ((X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D)) *
        ((X : ℝ) / D ^ 2 - (Y : ℝ) / D ^ 2 - (B : ℝ) / D * ((B : ℝ) / D)) = (((X : ℝ) - Y - B * B) * ((X : ℝ) - Y - B * B)) / D ^ 4 := by
      field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR (by positivity)

lemma encN {N X Y D : ℤ} (hD : 0 < D) (hN : 0 < N) (hY : 0 ≤ Y)
    (h : X - N * N - Y ≤ 0 ∨ (X - N * N - Y) * (X - N * N - Y) ≤ 4 * N * N * Y) :
    Real.sqrt ((X : ℝ) / D ^ 2) - Real.sqrt ((Y : ℝ) / D ^ 2) ≤ (N : ℝ) / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0 : (D : ℝ) ≠ 0 := hDR.ne'
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hD4 : (0 : ℝ) < (D : ℝ) ^ 4 := by positivity
  apply sub_sqrt_le_core (div_pos (by exact_mod_cast hN) hDR) (div_nonneg (by exact_mod_cast hY) hD2.le)
  have e : (X : ℝ) / D ^ 2 - (N : ℝ) / D * ((N : ℝ) / D) - (Y : ℝ) / D ^ 2 = ((X : ℝ) - N * N - Y) / D ^ 2 := by field_simp; try ring
  rw [e]
  rcases h with h | h
  · left
    have hR : ((X - N * N - Y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast at hR
    exact div_nonpos_of_nonpos_of_nonneg hR hD2.le
  · right
    have hR : (((X - N * N - Y) * (X - N * N - Y) : ℤ) : ℝ) ≤ ((4 * N * N * Y : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    have e1 : ((X : ℝ) - N * N - Y) / D ^ 2 * (((X : ℝ) - N * N - Y) / D ^ 2) = (((X : ℝ) - N * N - Y) * ((X : ℝ) - N * N - Y)) / D ^ 4 := by
      field_simp; try ring
    have e2 : 4 * ((N : ℝ) / D * ((N : ℝ) / D)) * ((Y : ℝ) / D ^ 2) = (4 * N * N * Y : ℝ) / D ^ 4 := by field_simp; try ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hR hD4.le

end WDB234SA

namespace WDB234SA

lemma cap_lower_gain {a e t g z L : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hg0 : 0 ≤ g) (hgz : g ≤ z) (hL : 0 ≤ L) :
    -(z * (1 + e / 2) * L * (a * a * (iR a t * iR a t) * iR a t)) + (z - g) * L * (a * a * (iR a t * iR a t) * iR a t) ≤
      g * L * (n2f a t * qf a e t) := by
  have hK : 0 ≤ a * a * (iR a t * iR a t) * iR a t := by have := iR_pos ha t; positivity
  have hq1 := one_le_qf ha he (t := t)
  have hq2 := qf_le ha he (t := t)
  unfold n2f
  have hLK : 0 ≤ L * (a * a * (iR a t * iR a t) * iR a t) := mul_nonneg hL hK
  -- difference = L K (z e/2 + g (1 − q)) ≥ 0
  have hgq : -(z * (e / 2)) ≤ g * (1 - qf a e t) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show -(z * (e / 2)) + 0 ≤ g * (1 - qf a e t) + 0 by linarith) hLK]

lemma gain_coef {a a1 a2 e eb t tl T T2 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a) (he : 0 ≤ e) (heb : e ≤ eb)
    (htl : 0 ≤ tl) (ht : tl ≤ t) (ht1 : t ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ T2) (hT21 : T2 < 1)
    (hnT2 : 0 < nnf a2 T2) :
    1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T := by
  have hT1 : T < 1 := lt_of_le_of_lt hT hT21
  have ht0 : 0 ≤ t := le_trans htl ht
  have hnTa : nnf a2 T2 ≤ nnf a T := le_trans (nnf_anti_a ha.le haa2 (le_trans hT0 hT) hT21.le) (nnf_anti_t hT0 hT)
  have hnT : 0 < nnf a T := lt_of_lt_of_le hnT2 hnTa
  have hnt0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hnt : nnf a t ≤ nnf a1 tl := le_trans (nnf_anti_t htl ht) (nnf_anti_a ha1 haa1 htl (le_trans ht ht1))
  have hq1 := one_le_qf ha he (t := T)
  have hq2 := qf_le ha he (t := t)
  -- (n(T) q(T) − n(t) q(t))/n(T) ≥ 1 − n(t) q(t)/n(T) ≥ 1 − (1+eb/2) n(a1,tl)/n(a2,T2)
  have hq1t := one_le_qf ha he (t := t)
  have k1 : nnf a t * qf a e t ≤ nnf a1 tl * (1 + eb / 2) := by
    have : qf a e t ≤ 1 + eb / 2 := by linarith
    exact mul_le_mul hnt this (by linarith) (le_trans hnt0 hnt)
  have k2 : nnf a t * qf a e t / nnf a T ≤ (1 + eb / 2) * nnf a1 tl / nnf a2 T2 := by
    rw [div_le_div_iff₀ hnT hnT2]
    have hpos : 0 ≤ nnf a1 tl * (1 + eb / 2) := mul_nonneg (le_trans hnt0 hnt) (by linarith)
    calc nnf a t * qf a e t * nnf a2 T2 ≤ nnf a1 tl * (1 + eb / 2) * nnf a2 T2 := mul_le_mul_of_nonneg_right k1 hnT2.le
      _ ≤ nnf a1 tl * (1 + eb / 2) * nnf a T := mul_le_mul_of_nonneg_left hnTa hpos
      _ = (1 + eb / 2) * nnf a1 tl * nnf a T := by ring
  have hnT0 := hnT.ne'
  have e1 : (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T = qf a e T - nnf a t * qf a e t / nnf a T := by
    field_simp
  rw [e1]
  linarith

end WDB234SA

namespace WDB234SA

lemma K_lower {a a1 a2 t tr : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a) (ht0 : 0 ≤ t) (htr : t ≤ tr) :
    a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 ≤ a * a * (iR a t * iR a t) * iR a t := by
  have hR := Rr_pos ha t
  have hRle : Rr a t ≤ Real.sqrt (a2 ^ 2 + tr ^ 2) := by
    unfold Rr; apply Real.sqrt_le_sqrt
    nlinarith [mul_self_le_mul_self ha.le haa2, mul_self_le_mul_self ht0 htr]
  have e : a * a * (iR a t * iR a t) * iR a t = a ^ 2 / Rr a t ^ 3 := by unfold iR; ring
  rw [e]
  have h1 : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1 haa1 2
  have h3 : Rr a t ^ 3 ≤ Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 := pow_le_pow_left₀ hR.le hRle 3
  exact div_le_div₀ (by positivity) h1 (by positivity) h3

lemma piece_gain {a a1 a2 e eb b t tl tr T T2 : ℝ} (ha1 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha : 0 < a)
    (he : 0 ≤ e) (heb : e ≤ eb) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (htl : 0 ≤ tl) (ht : tl ≤ t) (htr : t ≤ tr) (htr1 : tr ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ T2) (hT2t : T2 ≤ tl) (hT21 : T2 < 1)
    (hnT2 : 0 < nnf a2 T2) :
    max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) * (1 - tr) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3) ≤
      (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) / nnf a T := by
  have ht0 : 0 ≤ t := le_trans htl ht
  have ht1 : t ≤ 1 := le_trans htr htr1
  have hnT : 0 < nnf a T := lt_of_lt_of_le hnT2
    (le_trans (nnf_anti_a ha.le haa2 (le_trans hT0 hT) hT21.le) (nnf_anti_t hT0 hT))
  have hgc := gain_coef ha1 haa1 haa2 ha he heb htl ht ht1 hT0 hT hT21 hnT2
  -- z − g ≥ 0 (g decreasing, t ≥ T): from the coefficient bound being ≥ ... we use max with 0 directly
  have hzg : 0 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T := by
    -- n(t) q(t) ≤ n(T) q(T): n decreasing and q decreasing in t ≥ 0
    have hn : nnf a t ≤ nnf a T := nnf_anti_t hT0 (le_trans hT (le_trans hT2t ht))
    have hq : qf a e t ≤ qf a e T := by
      unfold qf
      have hiR : iR a t * iR a t ≤ iR a T * iR a T := by
        have h1 : Rr a T ≤ Rr a t := by
          unfold Rr; apply Real.sqrt_le_sqrt
          nlinarith [mul_self_le_mul_self hT0 (le_trans hT (le_trans hT2t ht))]
        have h2 : iR a t ≤ iR a T := by unfold iR; exact inv_anti₀ (Rr_pos ha T) h1
        exact mul_self_le_mul_self (iR_pos ha t).le h2
      have : 0 ≤ e * (a * a) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hiR this]
    have hn0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
    have hq0 : 0 ≤ qf a e t := le_trans zero_le_one (one_le_qf ha he)
    apply div_nonneg _ hnT.le
    nlinarith [mul_le_mul hn hq hq0 (le_trans hn0 hn)]
  have hmax : max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T :=
    max_le hzg hgc
  have hL : 1 - tr ≤ 1 - b * t := by nlinarith
  have hL0 : 0 ≤ 1 - tr := by linarith
  have hK := K_lower ha1 haa1 haa2 ha ht0 htr
  have hK0 : 0 ≤ a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3 := by positivity
  have hm0 : 0 ≤ max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) := le_max_left _ _
  have e1 : (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) / nnf a T =
      (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) := by
    ring
  rw [e1]
  calc max 0 (1 - (1 + eb / 2) * nnf a1 tl / nnf a2 T2) * (1 - tr) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3)
      ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a1 ^ 2 / Real.sqrt (a2 ^ 2 + tr ^ 2) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hK0
        exact mul_le_mul hmax hL hL0 hzg
    _ ≤ (nnf a T * qf a e T - nnf a t * qf a e t) / nnf a T * (1 - b * t) * (a * a * (iR a t * iR a t) * iR a t) := by
        apply mul_le_mul_of_nonneg_left hK
        exact mul_nonneg hzg (by linarith)

end WDB234SA

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral Finset

theorem steps_le_int {f : ℝ → ℝ} {c : ℕ → ℝ} {ξ : ℝ}
    (hfi : IntervalIntegrable (fun t => f t * (1 - Real.cos (ξ * t))) volume 0 1)
    (h : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), c i ≤ f t) :
    ∑ i ∈ range 64, c i * wpc 64 ξ i ≤ ∫ t in (0 : ℝ)..1, f t * (1 - Real.cos (ξ * t)) := by
  set a : ℕ → ℝ := fun k => (k : ℝ) / 64 with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have ha64 : a 64 = 1 := by simp [ha]
  have hsub : ∀ k, k < 64 → Icc (a k) (a (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    intro k hk t ht
    simp only [ha] at ht
    have hk' : (k : ℝ) + 1 ≤ 64 := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) ht.1
    · push_cast at ht; linarith [ht.2, (div_le_one (by norm_num : (0:ℝ) < 64)).2 hk']
  have hint : ∀ k, k < 64 → IntervalIntegrable (fun t => f t * (1 - Real.cos (ξ * t))) volume (a k) (a (k + 1)) := by
    intro k hk
    have hle : a k ≤ a (k + 1) := by simp only [ha]; push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ k + 1) (by norm_num : (0:ℝ) ≤ 64)]
    exact hfi.mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]; exact hsub k hk)
  have hlim : ∫ t in (0 : ℝ)..1, f t * (1 - Real.cos (ξ * t)) = ∫ t in (a 0)..(a 64), f t * (1 - Real.cos (ξ * t)) := by
    rw [ha0, ha64]
  rw [hlim, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  apply Finset.sum_le_sum
  intro i hi
  have hi64 : i < 64 := Finset.mem_range.1 hi
  have hle : a i ≤ a (i + 1) := by simp only [ha]; push_cast; linarith [div_le_div_of_nonneg_right (by linarith : (i : ℝ) ≤ i + 1) (by norm_num : (0:ℝ) ≤ 64)]
  have hw : Continuous fun t : ℝ => 1 - Real.cos (ξ * t) := by fun_prop
  have e : c i * wpc 64 ξ i = ∫ t in (a i)..(a (i + 1)), c i * (1 - Real.cos (ξ * t)) := by
    rw [intervalIntegral.integral_const_mul]; unfold wpc; simp only [ha]; push_cast; first | rfl | ring_nf
  rw [e]
  apply intervalIntegral.integral_mono_on hle ((hw.const_mul (c i)).intervalIntegrable _ _) (hint i hi64)
  intro t ht
  have hct : c i ≤ f t := h i hi64 t (by simpa [ha] using ht)
  have hw0 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
  exact mul_le_mul_of_nonneg_right hct hw0

end WDB234SA

namespace WDB234SA

open Real

lemma q2f_eq (a e t : ℝ) (ha : 0 < a) : q2f a e t = e / 2 * S2 a t := by
  have hd : 0 < a ^ 2 + t ^ 2 := by positivity
  have hd' : a ^ 2 + t ^ 2 ≠ 0 := hd.ne'
  have hiR2 : iR a t * iR a t = 1 / (a ^ 2 + t ^ 2) := by
    unfold iR; rw [← mul_inv, Rr_sq, one_div]; congr 1; ring
  have e1 : q2f a e t = -(e * (a * a) * ((iR a t * iR a t) * (iR a t * iR a t))) +
      4 * (e * (a * a)) * (t * t) * ((iR a t * iR a t) * (iR a t * iR a t) * (iR a t * iR a t)) := by
    unfold q2f; ring
  rw [e1, hiR2]
  unfold S2
  first | (field_simp; ring) | field_simp

lemma psi_tent {a e b z Λ t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hz : 0 ≤ z) (hzg : z ≤ ggf a e 0) (hΛ : 0 < Λ) (hbΛ : 1 / Λ ≤ b) (hb1 : b ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (ggf a e t) z * (1 - b * t) * nnf a t ≤ min (ggf a e 0) z * (1 - b * 0) * nnf a 0 * (1 - t / Λ) := by
  have hm0 : min (ggf a e 0) z = z := min_eq_right hzg
  rw [hm0, mul_zero, sub_zero, mul_one]
  have hn0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hnle : nnf a t ≤ nnf a 0 := nnf_anti_t le_rfl ht0
  have hL : 0 ≤ 1 - b * t := by nlinarith
  have hLΛ : 1 - b * t ≤ 1 - t / Λ := by
    have : t / Λ ≤ b * t := by
      rw [div_le_iff₀ hΛ]
      have : 1 ≤ b * Λ := by rw [div_le_iff₀ hΛ] at hbΛ; linarith
      nlinarith
    linarith
  have hmin : min (ggf a e t) z ≤ z := min_le_right _ _
  have hmin0 : 0 ≤ min (ggf a e t) z := by
    apply le_min _ hz
    unfold ggf; exact mul_nonneg hn0 (le_trans zero_le_one (one_le_qf ha he))
  calc min (ggf a e t) z * (1 - b * t) * nnf a t ≤ z * (1 - t / Λ) * nnf a 0 := by
        apply mul_le_mul (mul_le_mul hmin hLΛ hL hz) hnle hn0
        exact mul_nonneg hz (le_trans hL hLΛ)
    _ = z * nnf a 0 * (1 - t / Λ) := by ring

end WDB234SA

section S5F

open Real MeasureTheory Set Filter Topology

namespace WDB234S5F

theorem cauchy_laplace {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) * Real.cos (t * s) = a / (a ^ 2 + t ^ 2) := by
  set z : ℂ := (-a : ℂ) + (t : ℂ) * Complex.I with hz
  have hre : z.re < 0 := by simp [hz]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hpt : ∀ s : ℝ, Real.exp (-a * s) * Real.cos (t * s) = RCLike.re (Complex.exp (z * s)) := by
    intro s
    rw [RCLike.re_to_complex, Complex.exp_re]
    simp [hz, Complex.mul_re, Complex.mul_im]
  simp_rw [hpt]
  rw [integral_re hint, h]
  have hz0 : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hz] at this; linarith
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, RCLike.re_to_complex]
  rw [Complex.div_re]
  simp [hz, Complex.normSq_apply]
  first | (field_simp; ring) | field_simp | ring

theorem tent_cos {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * Real.cos (y * t) := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy
    apply intervalIntegral.integral_nonneg hL.le
    intro t ht
    simp only [zero_mul, Real.cos_zero, mul_one]
    have : t / L ≤ 1 := (div_le_one hL).2 ht.2
    linarith
  · have hd : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt
        (fun t => (1 - t / L) * (Real.sin (y * t) / y) - Real.cos (y * t) / (L * y ^ 2))
        ((1 - t / L) * Real.cos (y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => y * t) y t := by simpa using (hasDerivAt_id t).const_mul y
      have hs := (h1.sin).div_const y
      have hc := (h1.cos).div_const (L * y ^ 2)
      have hl : HasDerivAt (fun t => 1 - t / L) (-(1 / L)) t := by
        simpa using ((hasDerivAt_id t).div_const L).const_sub 1
      have := (hl.mul hs).sub hc
      have hL0 : L ≠ 0 := hL.ne'
      exact this.congr_deriv (by first | (field_simp; ring) | field_simp | ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x : ℝ => (1 - x / L) * Real.cos (y * x))).intervalIntegrable 0 L)]
    have e : ((1 - L / L) * (Real.sin (y * L) / y) - Real.cos (y * L) / (L * y ^ 2)) -
        ((1 - 0 / L) * (Real.sin (y * 0) / y) - Real.cos (y * 0) / (L * y ^ 2)) =
        (1 - Real.cos (y * L)) / (L * y ^ 2) := by
      rw [div_self hL.ne']; simp; ring
    rw [e]
    apply div_nonneg (by linarith [Real.cos_le_one (y * L)])
    positivity

theorem pd_mul_mix {L : ℝ} (hL : 0 ≤ L) {φ w : ℝ → ℝ} (hφ : Continuous φ) (hw : Continuous w)
    (hw0 : ∀ s, 0 < s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hpd : ∀ y, 0 ≤ ∫ t in (0 : ℝ)..L, φ t * Real.cos (y * t)) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * (∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s)) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t s => (φ t * Real.cos (ξ * t)) * (w s * Real.cos (t * s)) with hF
  have hrow : ∀ t, φ t * (∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s)) * Real.cos (ξ * t) =
      ∫ s in Ioi (0 : ℝ), F t s := by
    intro t
    simp only [hF]
    rw [integral_const_mul]
    ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL]
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => |φ t|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => |φ t|) (Icc 0 L) := (hφ.abs).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    have hg : Integrable (fun s : ℝ => |w s|) (volume.restrict (Ioi (0 : ℝ))) := Integrable.abs hwi
    refine (hf.mul_prod hg).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := Real.abs_cos_le_one (t * s)
    calc |φ t| * |Real.cos (ξ * t)| * (|w s| * |Real.cos (t * s)|) ≤ |φ t| * 1 * (|w s| * 1) := by gcongr
      _ = |φ t| * |w s| := by ring
  rw [integral_integral_swap hint]
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t s
  rw [← intervalIntegral.integral_of_le hL]
  have e : ∀ t, F t s = (w s / 2) * (φ t * Real.cos ((s - ξ) * t) + φ t * Real.cos ((s + ξ) * t)) := by
    intro t
    simp only [hF]
    rw [show (s - ξ) * t = t * s - ξ * t by ring, show (s + ξ) * t = t * s + ξ * t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add]
  · exact mul_nonneg (div_nonneg (hw0 s hs) (by norm_num)) (add_nonneg (hpd _) (hpd _))
  · exact (hφ.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  · exact (hφ.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem pd_mix {L : ℝ} (hL : 0 ≤ L) {φ w k : ℝ → ℝ} (hφ : Continuous φ) (hw : Continuous w)
    (hw0 : ∀ s, 0 < s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hk : ∀ t, k t = ∫ s in Ioi (0 : ℝ), w s * Real.cos (t * s))
    (hpd : ∀ y, 0 ≤ ∫ t in (0 : ℝ)..L, φ t * Real.cos (y * t)) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * k t * Real.cos (ξ * t) := by
  simp only [hk]
  exact pd_mul_mix hL hφ hw hw0 hwi hpd ξ

theorem cauchy_w {B : ℝ} (hB : 0 < B) :
    Continuous (fun s : ℝ => Real.exp (-B * s)) ∧ (∀ s : ℝ, 0 < s → 0 ≤ Real.exp (-B * s)) ∧
      IntegrableOn (fun s : ℝ => Real.exp (-B * s)) (Ioi 0) :=
  ⟨by fun_prop, fun s _ => (Real.exp_pos _).le, integrableOn_exp_mul_Ioi (by linarith) 0⟩

theorem tent_c1_pd {B L : ℝ} (hB : 0 < B) (hL : 0 < L) (y : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (B / (B ^ 2 + t ^ 2)) * Real.cos (y * t) := by
  obtain ⟨hw, hw0, hwi⟩ := cauchy_w hB
  exact pd_mix hL.le (φ := fun t => 1 - t / L) (k := fun t => B / (B ^ 2 + t ^ 2))
    (by fun_prop) hw hw0 hwi (fun t => (cauchy_laplace hB t).symm) (tent_cos hL) y

theorem tent_c2_pd {B L : ℝ} (hB : 0 < B) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, ((1 - t / L) * (B / (B ^ 2 + t ^ 2))) * (B / (B ^ 2 + t ^ 2)) * Real.cos (ξ * t) := by
  obtain ⟨hw, hw0, hwi⟩ := cauchy_w hB
  have hc : Continuous (fun t : ℝ => (1 - t / L) * (B / (B ^ 2 + t ^ 2))) :=
    (continuous_const.sub (continuous_id.div_const L)).mul
      (continuous_const.div (by fun_prop) (fun t => by positivity))
  exact pd_mix hL.le (φ := fun t => (1 - t / L) * (B / (B ^ 2 + t ^ 2))) (k := fun t => B / (B ^ 2 + t ^ 2))
    hc hw hw0 hwi (fun t => (cauchy_laplace hB t).symm) (fun y => tent_c1_pd hB hL y) ξ

noncomputable def Gs (s y : ℝ) : ℝ := y / (2 * s ^ 2 * (s ^ 2 + y ^ 2)) + Real.arctan (y / s) / (2 * s ^ 3)

theorem hasDerivAt_Gs {s : ℝ} (hs : 0 < s) (y : ℝ) : HasDerivAt (Gs s) (1 / (s ^ 2 + y ^ 2) ^ 2) y := by
  have hs0 : s ≠ 0 := hs.ne'
  have hD : s ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hD2 : 2 * s ^ 2 * (s ^ 2 + y ^ 2) ≠ 0 := by positivity
  have hE : 1 + (y / s) ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun y : ℝ => 2 * s ^ 2 * (s ^ 2 + y ^ 2)) (2 * s ^ 2 * (2 * y)) y := by
    have := ((hasDerivAt_id y).pow 2).const_add (s ^ 2)
    have := this.const_mul (2 * s ^ 2)
    simpa using this
  have h1 := (hasDerivAt_id y).div hden hD2
  have h2 := ((Real.hasDerivAt_arctan (y / s)).comp y ((hasDerivAt_id y).div_const s)).div_const (2 * s ^ 3)
  have := h1.add h2
  unfold Gs
  refine this.congr_deriv ?_
  simp only [id]
  first | (field_simp; ring) | field_simp

theorem tendsto_Gs {s : ℝ} (hs : 0 < s) : Tendsto (Gs s) atTop (𝓝 (π / (4 * s ^ 3))) := by
  have h2s : (0 : ℝ) < 2 * s ^ 2 := by positivity
  have hA : Tendsto (fun y : ℝ => y / (2 * s ^ 2 * (s ^ 2 + y ^ 2))) atTop (𝓝 0) := by
    have hup : Tendsto (fun y : ℝ => 1 / (2 * s ^ 2 * y)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop h2s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y hy
      positivity
    · filter_upwards [eventually_gt_atTop 0] with y hy
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hs 4]
  have hB : Tendsto (fun y : ℝ => Real.arctan (y / s) / (2 * s ^ 3)) atTop (𝓝 (π / 2 / (2 * s ^ 3))) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hs)).div_const _
  have := hA.add hB
  rw [zero_add] at this
  have e : π / 2 / (2 * s ^ 3) = π / (4 * s ^ 3) := by
    have : s ^ 3 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at this
  exact this

theorem inv_sq_int {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => 1 / (s ^ 2 + y ^ 2) ^ 2) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), 1 / (s ^ 2 + y ^ 2) ^ 2 = π / (4 * s ^ 3) := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (Gs s) (1 / (s ^ 2 + y ^ 2) ^ 2) y := fun y _ => hasDerivAt_Gs hs y
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 1 / (s ^ 2 + y ^ 2) ^ 2 := fun y _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_Gs hs), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos (tendsto_Gs hs)]
  simp [Gs]

theorem R3_rep {a : ℝ} (ha : 0 < a) (t : ℝ) :
    1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 = 4 / π * ∫ y in Ioi (0 : ℝ), 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2 := by
  have hp : 0 < a ^ 2 + t ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.2 hp
  have h := (inv_sq_int hsq).2
  rw [Real.sq_sqrt hp.le] at h
  rw [h]
  have : Real.sqrt (a ^ 2 + t ^ 2) ^ 3 ≠ 0 := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem pd_ymix {L : ℝ} (hL : 0 ≤ L) (ξ : ℝ) {φ h : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hK : Continuous (Function.uncurry K)) (hh : IntegrableOn h (Ioi 0)) (hKb : ∀ t y, |K t y| ≤ h y)
    (hpd : ∀ y, 0 < y → 0 ≤ ∫ t in (0 : ℝ)..L, φ t * K t y * Real.cos (ξ * t)) :
    0 ≤ ∫ t in (0 : ℝ)..L, φ t * (∫ y in Ioi (0 : ℝ), K t y) * Real.cos (ξ * t) := by
  set F : ℝ → ℝ → ℝ := fun t y => (φ t * Real.cos (ξ * t)) * K t y with hF
  have hrow : ∀ t, φ t * (∫ y in Ioi (0 : ℝ), K t y) * Real.cos (ξ * t) = ∫ y in Ioi (0 : ℝ), F t y := by
    intro t
    simp only [hF]
    rw [integral_const_mul]
    ring
  simp_rw [hrow]
  rw [intervalIntegral.integral_of_le hL]
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => φ p.1 * Real.cos (ξ * p.1)) := by fun_prop
    exact h1.mul hK
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun t : ℝ => |φ t|) (volume.restrict (Ioc (0 : ℝ) L)) := by
      have : IntegrableOn (fun t : ℝ => |φ t|) (Icc 0 L) := (hφ.abs).continuousOn.integrableOn_Icc
      exact this.mono_set Ioc_subset_Icc_self
    refine (hf.mul_prod hh).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    rintro ⟨t, y⟩
    simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
    have h1 := Real.abs_cos_le_one (ξ * t)
    have h2 := hKb t y
    calc |φ t| * |Real.cos (ξ * t)| * |K t y| ≤ |φ t| * 1 * h y := by gcongr
      _ = |φ t| * h y := by ring
  rw [integral_integral_swap hint]
  apply setIntegral_nonneg measurableSet_Ioi
  intro y hy
  show (0 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) L, F t y
  rw [← intervalIntegral.integral_of_le hL]
  have e : ∀ t, F t y = φ t * K t y * Real.cos (ξ * t) := by intro t; simp only [hF]; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t)]
  exact hpd y hy

theorem tent_R3_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have e : ∀ t, (1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      4 / π * ((1 - t / L) * (∫ y in Ioi (0 : ℝ), 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t)) := by
    intro t; rw [R3_rep ha t]; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul]
  refine mul_nonneg (by positivity) ?_
  have hK : Continuous (Function.uncurry (fun t y : ℝ => 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2)) := by
    show Continuous (fun p : ℝ × ℝ => 1 / (a ^ 2 + p.1 ^ 2 + p.2 ^ 2) ^ 2)
    exact continuous_const.div (by fun_prop) (fun p => by positivity)
  have hKb : ∀ t y : ℝ, |1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2| ≤ 1 / (a ^ 2 + y ^ 2) ^ 2 := by
    intro t y
    rw [abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have : a ^ 2 + y ^ 2 ≤ a ^ 2 + t ^ 2 + y ^ 2 := by nlinarith [sq_nonneg t]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hpd : ∀ y, 0 < y → 0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t) := by
    intro y _
    set B := Real.sqrt (a ^ 2 + y ^ 2) with hBdef
    have hp : 0 < a ^ 2 + y ^ 2 := by positivity
    have hB : 0 < B := Real.sqrt_pos.2 hp
    have hB2 : B ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt hp.le
    have e2 : ∀ t, (1 - t / L) * (1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2) * Real.cos (ξ * t) =
        1 / B ^ 2 * (((1 - t / L) * (B / (B ^ 2 + t ^ 2))) * (B / (B ^ 2 + t ^ 2)) * Real.cos (ξ * t)) := by
      intro t
      have h3 : a ^ 2 + t ^ 2 + y ^ 2 = B ^ 2 + t ^ 2 := by rw [hB2]; ring
      rw [h3]
      have : B ^ 2 + t ^ 2 ≠ 0 := by positivity
      have : B ≠ 0 := hB.ne'
      have : L ≠ 0 := hL.ne'
      first | (field_simp; ring) | field_simp
    rw [intervalIntegral.integral_congr (fun t _ => e2 t), intervalIntegral.integral_const_mul]
    exact mul_nonneg (by positivity) (tent_c2_pd hB hL ξ)
  exact pd_ymix hL.le ξ (φ := fun t => 1 - t / L) (K := fun t y => 1 / (a ^ 2 + t ^ 2 + y ^ 2) ^ 2)
    (h := fun y => 1 / (a ^ 2 + y ^ 2) ^ 2) (by fun_prop) hK (inv_sq_int ha).1 hKb hpd

theorem tent_aR3_pd {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ξ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..L, (1 - t / L) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have e : ∀ t, (1 - t / L) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      a ^ 2 * ((1 - t / L) * (1 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) := by
    intro t; ring
  rw [intervalIntegral.integral_congr (fun t _ => e t), intervalIntegral.integral_const_mul]
  exact mul_nonneg (by positivity) (tent_R3_pd ha hL ξ)

theorem Tg_bound {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ξ : ℝ) :
    -(a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - β) ^ 2 / (2 * β))) ≤
      ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
  have hc : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  set C : ℝ := a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 with hC
  set L : ℝ := 1 / β with hLdef
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ hβ0]; linarith
  have hβL : β * L = 1 := by rw [hLdef]; exact mul_one_div_cancel hβ0.ne'
  have hkc : Continuous (fun t : ℝ => (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      (continuous_const.div (by fun_prop) (fun t => by positivity))).mul (by fun_prop)
  have htent : ∀ t : ℝ, (1 - β * t) = (1 - t / L) := by
    intro t; rw [hLdef, div_div_eq_mul_div, div_one]; ring
  have hfull : 0 ≤ ∫ t in (0 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
    have := tent_aR3_pd ha hL ξ
    simp only [htent]
    exact this
  have hsplit : ∫ t in (0 : ℝ)..1, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) =
      (∫ t in (0 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)) -
        ∫ t in (1 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hkc.intervalIntegrable 0 1) (hkc.intervalIntegrable 1 L)]
    ring
  have htail : ∫ t in (1 : ℝ)..L, (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t) ≤
      ∫ t in (1 : ℝ)..L, (1 - β * t) * C := by
    apply intervalIntegral.integral_mono_on hL1 (hkc.intervalIntegrable 1 L)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - β * t) * C)).intervalIntegrable 1 L)
    intro t ht
    have hnn : 0 ≤ 1 - β * t := by nlinarith [ht.2]
    have hR : Real.sqrt (1 + a ^ 2) ≤ Real.sqrt (a ^ 2 + t ^ 2) := by
      apply Real.sqrt_le_sqrt; nlinarith [ht.1]
    have hq : a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 ≤ C := by
      rw [hC]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hc.le hR 3
    have hq0 : 0 ≤ a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3 := by positivity
    calc (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * Real.cos (ξ * t)
        ≤ (1 - β * t) * (a ^ 2 / Real.sqrt (a ^ 2 + t ^ 2) ^ 3) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (mul_nonneg hnn hq0)
      _ ≤ (1 - β * t) * C := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hq hnn
  have hval : ∫ t in (1 : ℝ)..L, (1 - β * t) * C = C * ((1 - β) ^ 2 / (2 * β)) := by
    have hd : ∀ t ∈ uIcc (1 : ℝ) L, HasDerivAt (fun t : ℝ => (t - β * (t * t) / 2) * C) ((1 - β * t) * C) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (t - β * (t * t) / 2) * C) ((1 - β * (1 * t + t * 1) / 2) * C) t :=
        ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul β).div_const 2)).mul_const C
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t : ℝ => (1 - β * t) * C)).intervalIntegrable 1 L)]
    rw [hLdef]
    have hβne : β ≠ 0 := hβ0.ne'
    first | (field_simp; ring) | field_simp
  rw [hsplit]
  linarith [hfull, htail, hval]

end WDB234S5F

end S5F

namespace WDB234SA

open Real MeasureTheory Set intervalIntegral Finset

lemma gl_nn_eq (a t : ℝ) : WDB234SI.nn a t = nnf a t := by
  unfold WDB234SI.nn nnf cc Rr; simp only [sq]

lemma gl_kplus_eq (x : ℝ) : WDB234SI.kplus x = kplus x := rfl

lemma gl_wpc_eq (ξ : ℝ) (i : ℕ) : WDB234SI.wpc ξ i = wpc 64 ξ i := by
  unfold WDB234SI.wpc wpc
  first | rfl | simp only [Nat.cast_ofNat] | norm_num

lemma gl_Rr_sqrt (a t : ℝ) : Rr a t = Real.sqrt (a ^ 2 + t ^ 2) := by unfold Rr; simp only [sq]

lemma gl_RR_Rr (a t : ℝ) : RR a t = Rr a t := by unfold RR Rr; simp only [sq]

lemma gl_cc_sqrt (a : ℝ) : cc a = Real.sqrt (1 + a ^ 2) := by unfold cc; simp only [sq]

lemma gl_RR_one (a : ℝ) : RR a 1 = cc a := by unfold RR cc; congr 1; ring

lemma gl_tR (a t : ℝ) : t / Rr a t = t * iR a t := by unfold iR; rw [div_eq_mul_inv]

lemma gl_iR_sq (a t : ℝ) : iR a t * iR a t = 1 / (a * a + t * t) := by
  unfold iR; rw [← mul_inv, Rr_sq, one_div]

lemma gl_tiR_sq (a t : ℝ) : (t * iR a t) * (t * iR a t) = t * t / (a * a + t * t) := by
  rw [show (t * iR a t) * (t * iR a t) = t * t * (iR a t * iR a t) by ring, gl_iR_sq, mul_one_div]

lemma gl_K (a t : ℝ) : a * a * (iR a t * iR a t) * iR a t = a ^ 2 / RR a t ^ 3 := by
  rw [gl_RR_Rr]; unfold iR; rw [div_eq_mul_inv, ← inv_pow]; ring

lemma gl_qf (a e t : ℝ) : qf a e t = 1 + e / 2 * (a * a / (a * a + t * t)) := by
  unfold qf; rw [gl_iR_sq]; ring

lemma gl_mul_div {N X : ℝ} (h : N ≠ 0) : N * (X / N) = X := by
  rw [mul_comm]; exact div_mul_cancel₀ X h

lemma gl_m_facts {m : ℕ} (hm : 30 ≤ m) :
    0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 / 30 ∧ 30 / 31 ≤ (m : ℝ) / ((m : ℝ) + 1) ∧ (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le (by norm_num) hm0, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

lemma gl_er {m : ℕ} (hm : 30 ≤ m) {a a1 a2 er : ℝ} (ha : 0 < a) (ha1 : a1 ≤ a) (ha2 : a ≤ a2)
    (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) (her0 : 0 ≤ er)
    (h : 2025 * a2 ≤ 208 * er ^ 3 ∨ (0 < a1 ∧ 1 ≤ 30 * a1 * er)) : 1 / (m : ℝ) / a ≤ er := by
  have hm0 : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by linarith
  have hx0 : 0 < 1 / (m : ℝ) / a := div_pos (one_div_pos.2 hmp) ha
  rcases h with h | ⟨h1, h2⟩
  · have key : 208 * (1 / (m : ℝ) / a) ^ 3 ≤ 2025 * a := by
      have e1 : (1 / (m : ℝ) / a) ^ 3 = 1 / ((m : ℝ) ^ 3 * a ^ 3) := by
        rw [div_div, div_pow, one_pow, mul_pow]
      rw [e1, mul_one_div, div_le_iff₀ (mul_pos (pow_pos hmp 3) (pow_pos ha 3))]
      nlinarith [hout]
    have k : (1 / (m : ℝ) / a) ^ 3 ≤ er ^ 3 := by nlinarith
    exact (pow_le_pow_iff_left₀ hx0.le her0 (by norm_num)).1 k
  · have k1 : 1 / (m : ℝ) / a ≤ 1 / (30 * a1) := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by linarith)
      exact mul_le_mul hm0 ha1 h1.le hmp.le
    have k2 : 1 / (30 * a1) ≤ er := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

lemma gl_nnf_pos {a t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < nnf a t := by
  unfold nnf cc Rr
  have : Real.sqrt (a * a + t * t) < Real.sqrt (1 + a * a) :=
    Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg a) (mul_self_nonneg t)) (by nlinarith)
  linarith

lemma gl_L_nonneg {b t : ℝ} (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) : 0 ≤ 1 - b * t := by
  nlinarith

lemma gl_L_le_one {b t : ℝ} (hb0 : 0 ≤ b) (ht0 : 0 ≤ t) : 1 - b * t ≤ 1 := by
  nlinarith

lemma gl_nnf_one (a : ℝ) : nnf a 1 = 0 := by
  unfold nnf cc Rr; rw [show a * a + 1 * 1 = 1 + a * a by ring, sub_self]

lemma gl_Rr_lip {a s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Rr a t ≤ Rr a s + (t - s) := by
  have hRs : s ≤ Rr a s := by
    unfold Rr
    calc s = Real.sqrt (s * s) := (Real.sqrt_mul_self hs).symm
      _ ≤ Real.sqrt (a * a + s * s) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg a])
  have hX : 0 ≤ Rr a s + (t - s) := by linarith
  have key : a * a + t * t ≤ (Rr a s + (t - s)) * (Rr a s + (t - s)) := by
    nlinarith [Rr_sq a s, mul_le_mul_of_nonneg_right hRs (sub_nonneg.2 hst)]
  calc Rr a t = Real.sqrt (a * a + t * t) := rfl
    _ ≤ Real.sqrt ((Rr a s + (t - s)) * (Rr a s + (t - s))) := Real.sqrt_le_sqrt key
    _ = Rr a s + (t - s) := Real.sqrt_mul_self hX

lemma gl_nnf_le_one {a t : ℝ} (ha : 0 ≤ a) : nnf a t ≤ 1 := by
  have h1 : cc a ≤ 1 + a := by
    unfold cc
    calc Real.sqrt (1 + a * a) ≤ Real.sqrt ((1 + a) * (1 + a)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + a := Real.sqrt_mul_self (by linarith)
  have h2 : a ≤ Rr a t := by
    unfold Rr
    calc a = Real.sqrt (a * a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a * a + t * t) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg t])
  unfold nnf; linarith

lemma gl_g_anti {a e s u : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ ggf a e u ∧ ggf a e u ≤ ggf a e s := by
  have hn := nnf_anti_t (a := a) hs hsu
  have hn0 := nnf_nonneg (a := a) (le_trans hs hsu) hu
  have hS : a * a / (a * a + u * u) ≤ a * a / (a * a + s * s) :=
    div_le_div_of_nonneg_left (mul_self_nonneg a) (by positivity) (by nlinarith)
  have hq : qf a e u ≤ qf a e s := by
    rw [gl_qf, gl_qf]
    have := mul_le_mul_of_nonneg_left hS (show 0 ≤ e / 2 by linarith)
    linarith
  have hq1 := one_le_qf ha he (t := u)
  unfold ggf
  exact ⟨mul_nonneg hn0 (by linarith), mul_le_mul hn hq (by linarith) (le_trans hn0 hn)⟩

lemma gl_ite_ii {f1 f2 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 1 := by
  have i1 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 T :=
    (h1.intervalIntegrable 0 T).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  have i2 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume T 1 :=
    (h2.intervalIntegrable T 1).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])
  exact i1.trans i2

lemma gl_ite_int {f1 f2 : ℝ → ℝ} (h1 : Continuous f1) (h2 : Continuous f2) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t < T then f1 t else f2 t) = (∫ t in (0 : ℝ)..T, f1 t) + ∫ t in T..1, f2 t := by
  have i1 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume 0 T :=
    (h1.intervalIntegrable 0 T).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  have i2 : IntervalIntegrable (fun t => if t < T then f1 t else f2 t) volume T 1 :=
    (h2.intervalIntegrable T 1).congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  congr 1
  · exact intervalIntegral.integral_congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT0] at ht; simp only [if_pos ht.2])
  · exact intervalIntegral.integral_congr_uIoo (fun t ht => by
      rw [Set.uIoo_of_le hT1] at ht; simp only [if_neg (not_lt.2 ht.1.le)])

theorem gl_int_le_steps {f : ℝ → ℝ} {M : ℕ → ℝ} (hfi : IntervalIntegrable f volume 0 1)
    (h : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), f t ≤ M i) :
    ∫ t in (0 : ℝ)..1, f t ≤ ∑ i ∈ range 64, M i / 64 := by
  set a : ℕ → ℝ := fun k => (k : ℝ) / 64 with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have ha64 : a 64 = 1 := by norm_num [ha]
  have hle : ∀ k, a k ≤ a (k + 1) := fun k => by
    simp only [ha]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hint : ∀ k, k < 64 → IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    apply hfi.mono_set
    rw [Set.uIcc_of_le (hle k), Set.uIcc_of_le zero_le_one]
    intro t ht
    simp only [ha] at ht
    have hk' : (k : ℝ) + 1 ≤ 64 := by exact_mod_cast hk
    push_cast at ht
    constructor
    · exact le_trans (by positivity) ht.1
    · linarith [ht.2, (div_le_one (by norm_num : (0:ℝ) < 64)).2 hk']
  have hlim : ∫ t in (0 : ℝ)..1, f t = ∫ t in (a 0)..(a 64), f t := by rw [ha0, ha64]
  rw [hlim, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  apply Finset.sum_le_sum
  intro i hi
  have hi64 : i < 64 := Finset.mem_range.1 hi
  have e : M i / 64 = ∫ t in (a i)..(a (i + 1)), M i := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; simp only [ha]; push_cast; ring
  rw [e]
  apply intervalIntegral.integral_mono_on (hle i) (hint i hi64) intervalIntegrable_const
  intro t ht
  exact h i hi64 t (by simpa [ha] using ht)

noncomputable def glG1 (a e b t : ℝ) : ℝ := (1 - b * t) * g2f a e t - 2 * (b * g1f a e t)
noncomputable def glG2 (a e b t : ℝ) : ℝ :=
  (1 - b * t) * (g1f a e t * g1f a e t + ggf a e t * g2f a e t) - 2 * (b * (ggf a e t * g1f a e t))
noncomputable def glK (a t : ℝ) : ℝ := a * a * (iR a t * iR a t) * iR a t
noncomputable def glQL (a e b T t : ℝ) : ℝ := 2 * b * (t * iR a t) * qf a e T
noncomputable def glQR (a e b T t : ℝ) : ℝ :=
  (2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t))) / nnf a T +
    (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * glK a t / nnf a T
noncomputable def glQ (a e b T t : ℝ) : ℝ := if t < T then glQL a e b T t else glQR a e b T t
noncomputable def glPsi (a e b z t : ℝ) : ℝ := min (ggf a e t) z * (1 - b * t) * nnf a t

lemma gl_pt {a e b T t ξ : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
        ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) +
      e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t))) ≤
    (if t < T then ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))) else glG2 a e b t * (1 - Real.cos (ξ * t))) := by
  have hw := w_nonneg ξ t
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hNTne : nnf a T ≠ 0 := hNT.ne'
  have hnn := nnf_nonneg (a := a) ht0 ht1
  have hL : 0 ≤ 1 - b * t := by nlinarith
  have hq1 := one_le_qf ha he (t := T)
  have hz0 : 0 ≤ ggf a e T := mul_nonneg hNT.le (by linarith)
  have hc := nq_cross_nonneg ha he ht0
  have hq2 : nnf a t * q2f a e t = e / 2 * nnf a t * S2 a t := by rw [q2f_eq a e t ha]; ring
  have e2 : nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) = (nnf a T * glQ a e b T t) * (1 - Real.cos (ξ * t)) := by ring
  by_cases htT : t < T
  · rw [if_pos htT]
    have hgz : ggf a e T ≤ ggf a e t := (gl_g_anti ha he ht0 htT.le hT1.le).2
    have hpsi : glPsi a e b (ggf a e T) t = ggf a e T * (1 - b * t) * nnf a t := by
      unfold glPsi; rw [min_eq_right hgz]
    have hQ : nnf a T * glQ a e b T t = 2 * b * ggf a e T * (t * iR a t) := by
      unfold glQ glQL; rw [if_pos htT]
      show nnf a T * (2 * b * (t * iR a t) * qf a e T) = 2 * b * (nnf a T * qf a e T) * (t * iR a t)
      ring
    have h1 := P_left ha he hb0 ht0 hnn hz0
    have h2 := cap_lower (t := t) (m := ggf a e T) (z := ggf a e T) (L := 1 - b * t) ha he hz0 le_rfl hL
    have e1 : ggf a e T * glG1 a e b t = ggf a e T * (-(2 * b) * g1f a e t) + ggf a e T * (1 - b * t) * (n2f a t * qf a e t) +
        ggf a e T * (1 - b * t) * (2 * (n1f a t * q1f a e t)) + ggf a e T * (1 - b * t) * (nnf a t * q2f a e t) := by
      unfold glG1; exact G1_split a e b (ggf a e T) t
    have hlow : 2 * b * ggf a e T * (t * iR a t) - ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t) +
        e / 2 * (glPsi a e b (ggf a e T) t * S2 a t) ≤ ggf a e T * glG1 a e b t := by
      rw [hpsi, e1]; unfold glK
      have h3 : 0 ≤ ggf a e T * (1 - b * t) * (2 * (n1f a t * q1f a e t)) := mul_nonneg (mul_nonneg hz0 hL) hc
      have h4 : ggf a e T * (1 - b * t) * (nnf a t * q2f a e t) = e / 2 * (ggf a e T * (1 - b * t) * nnf a t * S2 a t) := by
        rw [hq2]; ring
      linarith
    have := mul_le_mul_of_nonneg_right hlow hw
    rw [e2, hQ]; linarith [this]
  · rw [if_neg htT]
    have hTt : T ≤ t := not_lt.1 htT
    have hgz : ggf a e t ≤ ggf a e T := (gl_g_anti ha he hT0 hTt ht1).2
    have hg0 : 0 ≤ ggf a e t := (gl_g_anti ha he hT0 hTt ht1).1
    have hpsi : glPsi a e b (ggf a e T) t = ggf a e t * (1 - b * t) * nnf a t := by
      unfold glPsi; rw [min_eq_left hgz]
    have hQ : nnf a T * glQ a e b T t = 2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) +
        (ggf a e T - ggf a e t) * (1 - b * t) * glK a t := by
      unfold glQ; rw [if_neg htT]; unfold glQR
      rw [mul_add, gl_mul_div hNTne, gl_mul_div hNTne]
      try rfl
    have h1 := P_right (e := e) ha he hb0 ht0 hnn hL
    have h2 := cap_lower_gain (t := t) ha he hg0 hgz hL
    have e1 := G2_split a e b t
    have hlow : 2 * b * nnf a t * (t * iR a t) + (1 - b * t) * ((t * iR a t) * (t * iR a t)) +
        (ggf a e T - ggf a e t) * (1 - b * t) * glK a t - ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t) +
        e / 2 * (glPsi a e b (ggf a e T) t * S2 a t) ≤ glG2 a e b t := by
      rw [hpsi]; unfold glG2 glK; rw [e1]
      have h3 : 0 ≤ ggf a e t * (1 - b * t) * (2 * (n1f a t * q1f a e t)) := mul_nonneg (mul_nonneg hg0 hL) hc
      have h4 : ggf a e t * (1 - b * t) * (nnf a t * q2f a e t) = e / 2 * (ggf a e t * (1 - b * t) * nnf a t * S2 a t) := by
        rw [hq2]; ring
      linarith
    have := mul_le_mul_of_nonneg_right hlow hw
    rw [e2, hQ]; linarith [this]

lemma gl_pc_le {a e b T : ℝ} (Cl : WDB234SI.CellR) (ha : 0 < a) (he : 0 ≤ e) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1)
    (hA10 : 0 ≤ Cl.a1) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2) (heb : e ≤ Cl.eb)
    (hT0 : 0 ≤ T) (hT1 : T < 1) (hT10 : 0 ≤ Cl.T1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2)
    (i : ℕ) (hi : i < 64) (t : ℝ) (ht : t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64)) :
    WDB234SI.pc Cl i ≤ glQ a e b T t := by
  have hb0 : 0 ≤ b := by linarith
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hi' : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
  have htl0 : 0 ≤ (i : ℝ) / 64 := by positivity
  have htr1 : ((i : ℝ) + 1) / 64 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hi'
  have htl1 : (i : ℝ) / 64 < 1 := by
    have : (i : ℝ) / 64 < ((i : ℝ) + 1) / 64 := div_lt_div_of_pos_right (lt_add_one (i : ℝ)) (by norm_num)
    linarith
  obtain ⟨ht1, ht2⟩ := ht
  have ht0 : 0 ≤ t := le_trans htl0 ht1
  have ht1' : t ≤ 1 := le_trans ht2 htr1
  have htr0 : 0 ≤ ((i : ℝ) + 1) / 64 := le_trans ht0 ht2
  simp only [WDB234SI.pc, WDB234SI.gainR, gl_nn_eq]
  set tl : ℝ := (i : ℝ) / 64 with htl
  set tr : ℝ := ((i : ℝ) + 1) / 64 with htr
  have hA0 : 0 ≤ tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2) := div_nonneg htl0 (Real.sqrt_nonneg _)
  have hA : tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2) ≤ tl / Rr Cl.a2 tl := le_of_eq (by rw [gl_Rr_sqrt])
  by_cases htT : t < T
  · unfold glQ; rw [if_pos htT]
    have hnot : ¬ (Cl.T2 ≤ tl) := fun h => by linarith
    rw [if_neg hnot, add_zero]
    have hpl := piece_left (B := nnf Cl.a2 tr) (N1 := nnf Cl.a1 Cl.T1) ha ha2 hb30 htl0 ht1 hA0 hA (min_le_left _ _)
    rw [gl_tR] at hpl
    have hq := one_le_qf ha he (t := T)
    have h0 : 0 ≤ 2 * b * (t * iR a t) :=
      mul_nonneg (mul_nonneg (by norm_num) hb0) (mul_nonneg ht0 (iR_pos ha t).le)
    unfold glQL
    calc _ ≤ 2 * b * (t * iR a t) := hpl
      _ = 2 * b * (t * iR a t) * 1 := by ring
      _ ≤ 2 * b * (t * iR a t) * qf a e T := mul_le_mul_of_nonneg_left hq h0
  · unfold glQ; rw [if_neg htT]
    have hTt : T ≤ t := not_lt.1 htT
    have hL : 0 ≤ 1 - b * t := by nlinarith
    have hK : 0 ≤ glK a t := by
      unfold glK
      exact mul_nonneg (mul_nonneg (mul_self_nonneg a) (mul_self_nonneg _)) (iR_pos ha t).le
    have hgain0 : 0 ≤ (nnf a T * qf a e T - nnf a t * qf a e t) * (1 - b * t) * glK a t / nnf a T := by
      have hg := (gl_g_anti ha he hT0 hTt ht1').2
      have hd : 0 ≤ nnf a T * qf a e T - nnf a t * qf a e t := by
        show 0 ≤ ggf a e T - ggf a e t; linarith
      exact div_nonneg (mul_nonneg (mul_nonneg hd hL) hK) hNT.le
    have hC0 : 0 ≤ (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2)) :=
      mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by positivity))
    have hprA : ∀ (flag : Bool), (flag = true → T ≤ tl) →
        2 * (30 / 31) * (tl / Real.sqrt (Cl.a2 ^ 2 + tl ^ 2)) * min 1 (nnf Cl.a2 tr / nnf Cl.a1 Cl.T1) +
          (if flag then (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2)) / nnf Cl.a1 Cl.T1 else 0) ≤
        (2 * b * nnf a t * (t / Rr a t) + (1 - b * t) * (t * t / (a * a + t * t))) / nnf a T := fun flag hflag =>
      piece_right (β := b) (tr := tr) (C := (1 - tr) * (tl ^ 2 / (Cl.a2 ^ 2 + tl ^ 2))) (B := nnf Cl.a2 tr)
        (N1 := nnf Cl.a1 Cl.T1) hA10 ha1 ha ha2 hb30 hb1 htl0 ht1 ht2 htr1 hT10 hTC1 hTt hNT hA0 hA
        (nnf_nonneg htr0 htr1) le_rfl le_rfl hC0 (le_of_eq (by ring)) flag hflag
    by_cases hT2 : Cl.T2 ≤ tl
    · have hT21 : Cl.T2 < 1 := lt_of_le_of_lt hT2 htl1
      rw [if_pos hT2, if_pos hT21]
      have hpr := hprA true (fun _ => le_trans hTC2 hT2)
      rw [if_pos rfl] at hpr
      have hpg := piece_gain (a1 := Cl.a1) (a2 := Cl.a2) (eb := Cl.eb) (tl := tl) (tr := tr) (T2 := Cl.T2) hA10 ha1 ha2 ha he heb
        hb0 hb1 htl0 ht1 ht2 htr1 hT0 hTC2 hT2 hT21 (gl_nnf_pos (le_trans hT0 hTC2) hT21)
      unfold glQR glK
      rw [gl_tR, ← gl_tiR_sq] at hpr
      linarith [hpr, hpg]
    · rw [if_neg hT2, add_zero]
      have hpr := hprA false (fun h => by cases h)
      rw [if_neg (show ¬ (false = true) by decide), add_zero] at hpr
      unfold glQR
      rw [gl_tR, ← gl_tiR_sq] at hpr
      linarith [hpr, hgain0]

lemma gl_psi_le {a e b z t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hz : 0 ≤ z)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ glPsi a e b z t ∧ glPsi a e b z t ≤ z * nnf a 0 := by
  have hg0 := (gl_g_anti ha he ht0 le_rfl ht1).1
  have hmin0 : 0 ≤ min (ggf a e t) z := le_min hg0 hz
  have hL0 : 0 ≤ 1 - b * t := by nlinarith
  have hL1 : 1 - b * t ≤ 1 := by nlinarith
  have hn0 := nnf_nonneg (a := a) ht0 ht1
  have hn := nnf_anti_t (a := a) le_rfl ht0
  unfold glPsi
  refine ⟨mul_nonneg (mul_nonneg hmin0 hL0) hn0, ?_⟩
  calc min (ggf a e t) z * (1 - b * t) * nnf a t ≤ z * 1 * nnf a 0 :=
        mul_le_mul (mul_le_mul (min_le_right _ _) hL1 hL0 hz) hn hn0 (by linarith)
    _ = z * nnf a 0 := by ring

lemma gl_chi {a e b T t : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t ≤ nnf a T * (qf a e T * (1 + cc a) * t + t + e / 2) := by
  have hNT0 : 0 ≤ nnf a T := nnf_nonneg hT0 hT1
  have hNT1 : nnf a T ≤ 1 := gl_nnf_le_one ha.le
  have hnt0 : 0 ≤ nnf a t := nnf_nonneg ht0 ht1
  have hqT1 := one_le_qf ha he (t := T)
  have hqT2 := qf_le ha he (t := T)
  have hqt1 := one_le_qf ha he (t := t)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 ≤ ggf a e T := by rw [hz]; exact mul_nonneg hNT0 (by linarith)
  have hL0 : 0 ≤ 1 - b * t := by nlinarith
  have hL1 : 1 - b * t ≤ 1 := by nlinarith
  have hn0t : nnf a 0 - nnf a t ≤ t := by
    have := gl_Rr_lip (a := a) (s := 0) le_rfl ht0
    unfold nnf; linarith
  have hntc : nnf a t ≤ cc a := by
    have : 0 ≤ Rr a t := Real.sqrt_nonneg _
    unfold nnf; linarith
  have k1 : b * t * nnf a t ≤ t * cc a := by
    have h1 : b * nnf a t ≤ cc a := le_trans (mul_le_of_le_one_left hnt0 hb1) hntc
    nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
  have part1 : ggf a e T * nnf a 0 - ggf a e T * (1 - b * t) * nnf a t ≤ ggf a e T * t * (1 + cc a) := by
    nlinarith [mul_le_mul_of_nonneg_left hn0t hz0, mul_le_mul_of_nonneg_left k1 hz0]
  have htcz : 0 ≤ nnf a T * (t + e / 2) := mul_nonneg hNT0 (by linarith)
  have hzq : ggf a e T * t * (1 + cc a) = nnf a T * (qf a e T * (1 + cc a) * t) := by rw [hz]; ring
  unfold glPsi
  by_cases hgt : ggf a e T ≤ ggf a e t
  · rw [min_eq_right hgt]
    linarith
  · have hlt : ggf a e t < ggf a e T := not_le.1 hgt
    rw [min_eq_left hlt.le]
    have hTt : T < t := by
      by_contra h; push_neg at h
      have := (gl_g_anti ha he ht0 h hT1).2; linarith
    have hntNT : nnf a t ≤ nnf a T := nnf_anti_t hT0 hTt.le
    have hgnt : nnf a t ≤ ggf a e t := by
      show nnf a t ≤ nnf a t * qf a e t
      exact le_mul_of_one_le_right hnt0 hqt1
    have hNTnt : nnf a T - nnf a t ≤ t := by
      have := gl_Rr_lip (a := a) hT0 hTt.le
      unfold nnf; linarith
    have hLn : (1 - b * t) * nnf a t ≤ nnf a T := le_trans (mul_le_of_le_one_left hnt0 hL1) hntNT
    have hzg0 : 0 ≤ ggf a e T - ggf a e t := by linarith
    have k2 : (ggf a e T - ggf a e t) * ((1 - b * t) * nnf a t) ≤ (ggf a e T - ggf a e t) * nnf a T :=
      mul_le_mul_of_nonneg_left hLn hzg0
    have k3 : ggf a e T - ggf a e t ≤ nnf a T * (e / 2) + t := by
      have := mul_le_mul_of_nonneg_left hqT2 hNT0
      rw [hz]; linarith
    have k4 : (ggf a e T - ggf a e t) * nnf a T ≤ (nnf a T * (e / 2) + t) * nnf a T :=
      mul_le_mul_of_nonneg_right k3 hNT0
    have k5 : nnf a T * (e / 2) * nnf a T ≤ nnf a T * (e / 2) :=
      mul_le_of_le_one_right (mul_nonneg hNT0 (by linarith)) hNT1
    linarith [part1, hzq, k2, k4, k5]

lemma gl_dip_scal {a e b T er X : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (her : e / a ≤ er) (hX : qf a e T * (1 + cc a) + 1 + √3 / 2 * er ≤ X)
    (cg : Continuous (fun t => ggf a e t)) (cn : Continuous (fun t => nnf a t)) :
    2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤ nnf a T * (9 / 4 * X) := by
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) ha1
  have hNT0 : 0 ≤ nnf a T := nnf_nonneg hT0 hT1
  have her0 : 0 ≤ er := le_trans (div_nonneg he ha.le) her
  have hq1 := one_le_qf ha he (t := T)
  have hcc := one_le_cc a
  have hX0 : 0 ≤ X := by
    have h1 : 0 ≤ √3 / 2 * er := mul_nonneg (by positivity) her0
    have h2 : 0 ≤ qf a e T * (1 + cc a) := mul_nonneg (by linarith) (by linarith)
    linarith
  have cS2 := S2_cont ha
  have hpt : ∀ t ∈ Icc (a / √3) 1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * X * (t * S2 a t) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (div_nonneg ha.le hs3.le) ht.1
    have hat : a ≤ √3 * t := by
      have := (div_le_iff₀ hs3).1 ht.1; linarith
    have h3t : (√3 * t) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [← h3t]; exact pow_le_pow_left₀ ha.le hat 2)
    have hchi := gl_chi (b := b) ha he hb0 hb1 hT0 hT1 ht0 ht.2
    have he2 : e ≤ er * (√3 * t) := by
      have : e ≤ er * a := by rw [div_le_iff₀ ha] at her; linarith
      nlinarith [mul_le_mul_of_nonneg_left hat her0]
    have hin : qf a e T * (1 + cc a) * t + t + e / 2 ≤ X * t := by
      nlinarith [mul_le_mul_of_nonneg_right hX ht0]
    have hbound : nnf a T * (qf a e T * (1 + cc a) * t + t + e / 2) ≤ nnf a T * X * t := by
      nlinarith [mul_le_mul_of_nonneg_left hin hNT0]
    exact (mul_le_mul_of_nonneg_right (le_trans hchi hbound) hS).trans_eq (by ring)
  have i1 : IntervalIntegrable (fun t => (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t) volume (a / √3) 1 := by
    apply Continuous.intervalIntegrable; unfold glPsi; fun_prop
  have i2 : IntervalIntegrable (fun t => nnf a T * X * (t * S2 a t)) volume (a / √3) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint := intervalIntegral.integral_mono_on hs1 i1 i2 hpt
  rw [intervalIntegral.integral_const_mul] at hint
  have hts := tS2_int_le ha ha1
  have hNX : 0 ≤ nnf a T * X := mul_nonneg hNT0 hX0
  nlinarith [mul_le_mul_of_nonneg_left hts hNX]

set_option maxHeartbeats 1000000 in
lemma gl_dip_piece {a e b T a1 a2 T1 qb : ℝ} (ha : 0 < a) (ha1p : 0 < a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha21 : a2 ≤ 1)
    (he : 0 ≤ e) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT0 : 0 ≤ T) (hT1 : T < 1) (hT10 : 0 ≤ T1) (hTT1 : T1 ≤ T)
    (hqb : qf a e T ≤ qb) (cg : Continuous (fun t => ggf a e t)) (cn : Continuous (fun t => nnf a t)) :
    2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * (2 / 64 * ∑ i ∈ range 64,
        (qb * WDB234SI.nn a1 0 - min 1 (WDB234SI.nn a2 (((i : ℝ) + 1) / 64) / WDB234SI.nn a1 T1) * (1 - ((i : ℝ) + 1) / 64) *
          WDB234SI.nn a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
  simp only [gl_nn_eq]
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
  have hs0 : 0 ≤ a / √3 := div_nonneg ha.le hs3.le
  have hs1 : a / √3 ≤ 1 := le_trans (div_le_self ha.le h3) (le_trans haa2 ha21)
  have hNT := gl_nnf_pos (a := a) hT0 hT1
  have hq1 := one_le_qf ha he (t := T)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 ≤ ggf a e T := by rw [hz]; exact mul_nonneg hNT.le (by linarith)
  have hNz : nnf a T ≤ ggf a e T := by rw [hz]; exact le_mul_of_one_le_right hNT.le hq1
  have hN1 : nnf a T ≤ nnf a1 T1 :=
    le_trans (nnf_anti_t hT10 hTT1) (nnf_anti_a ha1p.le haa1 hT10 (le_trans hTT1 hT1.le))
  have hN1p : 0 < nnf a1 T1 := lt_of_lt_of_le hNT hN1
  have hn0 : nnf a 0 ≤ nnf a1 0 := nnf_anti_a ha1p.le haa1 le_rfl zero_le_one
  have hn00 : 0 ≤ nnf a 0 := nnf_nonneg le_rfl zero_le_one
  have hzn0 : ggf a e T * nnf a 0 ≤ nnf a T * (qb * nnf a1 0) := by
    rw [hz]
    have k : qf a e T * nnf a 0 ≤ qb * nnf a1 0 := mul_le_mul hqb hn0 hn00 (by linarith)
    calc nnf a T * qf a e T * nnf a 0 = nnf a T * (qf a e T * nnf a 0) := by ring
      _ ≤ nnf a T * (qb * nnf a1 0) := mul_le_mul_of_nonneg_left k hNT.le
  have cS2 := S2_cont ha
  set F : ℝ → ℝ := fun t => (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t with hF
  have cF : Continuous F := by simp only [hF]; unfold glPsi; fun_prop
  set G : ℝ → ℝ := fun t => max 0 (F t) with hG
  have cG : Continuous G := by simp only [hG]; fun_prop
  -- pointwise piece bound
  have hpt : ∀ i : ℕ, i < 64 → ∀ t ∈ Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), G t ≤
      nnf a T * ((qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) * (1 - ((i : ℝ) + 1) / 64) *
          nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
    intro i hi t ht
    have hi' : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast hi
    have htl0 : 0 ≤ (i : ℝ) / 64 := by positivity
    have htr1 : ((i : ℝ) + 1) / 64 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hi'
    obtain ⟨ht1, ht2⟩ := ht
    have ht0 : 0 ≤ t := le_trans htl0 ht1
    have ht1' : t ≤ 1 := le_trans ht2 htr1
    have htr0 : 0 ≤ ((i : ℝ) + 1) / 64 := le_trans ht0 ht2
    set tl : ℝ := (i : ℝ) / 64 with htl
    set tr : ℝ := ((i : ℝ) + 1) / 64 with htr
    have hpsi := gl_psi_le (b := b) ha he hb0 hb1 hz0 ht0 ht1'
    have K0 : 0 ≤ ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t := by linarith [hpsi.2]
    -- ψ(t) ≥ n(T) m (1 − tr) B
    have hB : nnf a2 tr ≤ nnf a t := le_trans (nnf_anti_a ha.le haa2 htr0 htr1) (nnf_anti_t ht0 ht2)
    have hB0 : 0 ≤ nnf a2 tr := nnf_nonneg htr0 htr1
    have hm1 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a T :=
      mul_le_of_le_one_right hNT.le (min_le_left _ _)
    have hm2 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a2 tr :=
      calc nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ nnf a T * (nnf a2 tr / nnf a1 T1) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hNT.le
        _ ≤ nnf a1 T1 * (nnf a2 tr / nnf a1 T1) := mul_le_mul_of_nonneg_right hN1 (div_nonneg hB0 hN1p.le)
        _ = nnf a2 tr := gl_mul_div hN1p.ne'
    have hgn : nnf a t ≤ ggf a e t := by
      have := mul_le_mul_of_nonneg_left (one_le_qf ha he (t := t)) (nnf_nonneg (a := a) ht0 ht1')
      rw [mul_one] at this; exact this
    have hmin : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) ≤ min (ggf a e t) (ggf a e T) :=
      le_min (le_trans hm2 (le_trans hB hgn)) (le_trans hm1 hNz)
    have hm0 : 0 ≤ nnf a T * min 1 (nnf a2 tr / nnf a1 T1) :=
      mul_nonneg hNT.le (le_min zero_le_one (div_nonneg hB0 hN1p.le))
    have hLt : 1 - tr ≤ 1 - b * t := by
      have := mul_le_of_le_one_left ht0 hb1
      linarith
    have hpsi2 : nnf a T * min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr ≤ glPsi a e b (ggf a e T) t := by
      unfold glPsi
      have hmin0 : 0 ≤ min (ggf a e t) (ggf a e T) := le_trans hm0 hmin
      exact mul_le_mul (mul_le_mul hmin hLt (by linarith) hmin0) hB hB0
        (mul_nonneg hmin0 (gl_L_nonneg hb1 ht0 ht1' hb0))
    have K1 : ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t ≤
        nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) := by
      linarith [hzn0, hpsi2]
    have hX0 : 0 ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) := le_trans K0 K1
    have hY0 : 0 ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3 :=
      div_nonneg (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)
    have hM0 := mul_nonneg hX0 hY0
    simp only [hG, hF]
    apply max_le (by rw [← mul_assoc]; exact hM0)
    by_cases hs : a ^ 2 ≤ 3 * t ^ 2
    · have hS0 : 0 ≤ S2 a t := S2_nonneg ha hs
      have hSY : S2 a t ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3 := by
        unfold S2
        have ha2' : a ^ 2 ≤ a2 ^ 2 := pow_le_pow_left₀ ha.le haa2 2
        have hnum0 : 0 ≤ 3 * t ^ 2 - a ^ 2 := by linarith
        have hnum1 : 3 * t ^ 2 - a ^ 2 ≤ max 0 (3 * tr ^ 2 - a1 ^ 2) := by
          have : t ^ 2 ≤ tr ^ 2 := pow_le_pow_left₀ ht0 ht2 2
          have : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1p.le haa1 2
          exact le_trans (by linarith) (le_max_right _ _)
        have hnum : 2 * a ^ 2 * (3 * t ^ 2 - a ^ 2) ≤ 2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) :=
          mul_le_mul (by linarith) hnum1 hnum0 (by positivity)
        have hden : (a1 ^ 2 + tl ^ 2) ^ 3 ≤ (a ^ 2 + t ^ 2) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity)
          have : a1 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha1p.le haa1 2
          have : tl ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htl0 ht1 2
          linarith
        exact div_le_div₀ (mul_nonneg (by positivity) (le_max_left _ _)) hnum
          (pow_pos (add_pos_of_pos_of_nonneg (pow_pos ha1p 2) (sq_nonneg tl)) 3) hden
      calc (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t
          ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) * S2 a t :=
            mul_le_mul_of_nonneg_right K1 hS0
        _ ≤ nnf a T * (qb * nnf a1 0 - min 1 (nnf a2 tr / nnf a1 T1) * (1 - tr) * nnf a2 tr) *
              (2 * a2 ^ 2 * max 0 (3 * tr ^ 2 - a1 ^ 2) / (a1 ^ 2 + tl ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hSY hX0
        _ = _ := by ring
    · have hS0 : S2 a t ≤ 0 := S2_nonpos ha (by linarith)
      have : (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos K0 hS0
      rw [← mul_assoc]; linarith
  have hsteps := gl_int_le_steps (cG.intervalIntegrable 0 1) hpt
  have hFG : ∫ t in (a / √3)..1, F t ≤ ∫ t in (a / √3)..1, G t :=
    intervalIntegral.integral_mono_on hs1 (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)
      (fun t _ => le_max_right _ _)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (cG.intervalIntegrable (μ := volume) 0 (a / √3))
    (cG.intervalIntegrable (μ := volume) (a / √3) 1)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..(a / √3), G t := intervalIntegral.integral_nonneg hs0 (fun t _ => le_max_left _ _)
  have hsum : 2 * ∑ i ∈ range 64, nnf a T * ((qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) *
        (1 - ((i : ℝ) + 1) / 64) * nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) / 64 =
      nnf a T * (2 / 64 * ∑ i ∈ range 64, (qb * nnf a1 0 - min 1 (nnf a2 (((i : ℝ) + 1) / 64) / nnf a1 T1) *
        (1 - ((i : ℝ) + 1) / 64) * nnf a2 (((i : ℝ) + 1) / 64)) *
        (2 * a2 ^ 2 * max 0 (3 * (((i : ℝ) + 1) / 64) ^ 2 - a1 ^ 2) / (a1 ^ 2 + ((i : ℝ) / 64) ^ 2) ^ 3)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  linarith

lemma gl_cap {a b ξ a1 a2 Mb : ℝ} (ha : 0 < a) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1) (hξ : 0 < ξ)
    (ha10 : 0 ≤ a1) (haa1 : a1 ≤ a) (haa2 : a ≤ a2) (ha2 : a2 ≤ 1 / 2)
    (hMb : 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) + a2 ^ 2 / 1860 ≤ Mb) :
    ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) ≤ min Mb (kplus (a2 * ξ)) := by
  have hK : ∀ t, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) = (1 - b * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) :=
    fun t => by unfold glK; rw [gl_K]
  rw [intervalIntegral.integral_congr (fun t _ => hK t)]
  have cR := cR3_cont ha
  have cK : Continuous (fun t => (1 - b * t) * (a ^ 2 / RR a t ^ 3)) := by fun_prop
  apply le_min
  · have hcos : Continuous fun t : ℝ => Real.cos (ξ * t) := by fun_prop
    have e1 : ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * (1 - Real.cos (ξ * t)) =
        (∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3)) -
          ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t) := by
      have cKc : Continuous (fun t => (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t)) := by fun_prop
      rw [← intervalIntegral.integral_sub (cK.intervalIntegrable (μ := volume) 0 1)
        (cKc.intervalIntegrable (μ := volume) 0 1)]
      congr 1; funext t; ring
    have hme := mass_eq (β := b) ha
    rw [gl_RR_one] at hme
    have hTg : -(a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - b) ^ 2 / (2 * b))) ≤
        ∫ t in (0 : ℝ)..1, (1 - b * t) * (a ^ 2 / RR a t ^ 3) * Real.cos (ξ * t) :=
      WDB234S5F.Tg_bound ha (by linarith) hb1 ξ
    have hml := mass_le ha10 haa1 (le_trans haa2 ha2) hb30
    have hml' : 1 / cc a - b * (a - a ^ 2 / cc a) ≤ 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) := by
      have e3 : 1 / cc a1 - 30 / 31 * (a1 - a1 * a1) = 1 / Real.sqrt (1 + a1 ^ 2) - 30 / 31 * (a1 - a1 ^ 2) := by
        rw [gl_cc_sqrt, sq]
      have e4 : 1 / cc a - b * (a - a ^ 2 / cc a) = 1 / cc a - b * (a - a * a / cc a) := by rw [sq]
      rw [e4, ← e3]; exact hml
    have hc1 : 1 ≤ Real.sqrt (1 + a ^ 2) := by rw [← gl_cc_sqrt]; exact one_le_cc a
    have k1 : a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 ≤ a2 ^ 2 :=
      le_trans (div_le_self (sq_nonneg a) (one_le_pow₀ hc1)) (pow_le_pow_left₀ ha.le haa2 2)
    have k2 : (1 - b) ^ 2 / (2 * b) ≤ 1 / 1860 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_le_mul (show 1 - b ≤ 1 / 31 by linarith) (show 1 - b ≤ 1 / 31 by linarith)
        (by linarith : (0 : ℝ) ≤ 1 - b) (by norm_num : (0 : ℝ) ≤ 1 / 31)]
    have k3 : a ^ 2 / Real.sqrt (1 + a ^ 2) ^ 3 * ((1 - b) ^ 2 / (2 * b)) ≤ a2 ^ 2 * (1 / 1860) :=
      mul_le_mul k1 k2 (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    rw [e1, hme]
    linarith
  · have hk := kappa_le (β := b) ha hξ (by linarith) hb1
    exact le_trans hk (kplus_mono (mul_nonneg ha.le hξ.le) (mul_le_mul_of_nonneg_right haa2 hξ.le))

lemma gl_qbar {a e T : ℝ} (Cl : WDB234SI.CellR) (ha : 0 < a) (ha2 : a ≤ Cl.a2) (hT10 : 0 ≤ Cl.T1) (hTC1 : Cl.T1 ≤ T)
    (he : 0 ≤ e) (heb : e ≤ Cl.eb) : qf a e T ≤ WDB234SI.qbar Cl := by
  rw [gl_qf]
  have := q_le ha ha2 hT10 hTC1 he heb
  simpa only [WDB234SI.qbar, sq] using this

set_option maxHeartbeats 1000000 in
theorem gl_cell_core {a e b : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb30 : 30 / 31 ≤ b) (hb1 : b ≤ 1)
    (Cl : WDB234SI.CellR) (hC : WDB234SI.CellOK Cl) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2)
    (heb : e ≤ Cl.eb) (her : e / a ≤ Cl.er)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2) {ξ : ℝ} (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) := by
  unfold WDB234SI.CellOK at hC
  obtain ⟨hA10, -, hA2, hT10, -, -, -, -, -, -, -, hcoef, hAq, hMb, hKc, hchk⟩ := hC
  have hξ0 : 0 < ξ := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha21 : a ≤ 1 / 2 := le_trans ha2 hA2
  -- continuity
  have ciR : Continuous (fun t => iR a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_iR ha t).continuousAt
  have cRr : Continuous (fun t => Rr a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_Rr ha t).continuousAt
  have cn : Continuous (fun t => nnf a t) := continuous_iff_continuousAt.2 fun t => (WDJ234.hd_nn ha t).continuousAt
  have hg : ∀ t, HasDerivAt (ggf a e) (g1f a e t) t := fun t => WDJ234.hd_g ha e t
  have hg1 : ∀ t, HasDerivAt (g1f a e) (g2f a e t) t := fun t => WDJ234.hd_g1 ha e t
  have cg : Continuous (fun t => ggf a e t) := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have cg1 : Continuous (fun t => g1f a e t) := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have cg2 : Continuous (fun t => g2f a e t) := by unfold g2f nnf n1f n2f qf q1f q2f; fun_prop
  have cq : Continuous (fun t => qf a e t) := by unfold qf; fun_prop
  have cS2 := S2_cont ha
  -- basic facts
  have hNT : 0 < nnf a T := gl_nnf_pos hT0 hT1
  have hq1T := one_le_qf ha he (t := T)
  have hz : ggf a e T = nnf a T * qf a e T := rfl
  have hz0 : 0 < ggf a e T := by rw [hz]; exact mul_pos hNT (by linarith)
  have hzg0 : ggf a e T ≤ ggf a e 0 := (gl_g_anti ha he le_rfl hT0 hT1.le).2
  have hg1z : ggf a e 1 = 0 := by show nnf a 1 * qf a e 1 = 0; rw [gl_nnf_one, zero_mul]
  have hqb := gl_qbar Cl ha ha2 hT10 hTC1 he heb
  -- (S1) the Huber identity
  have hI := WDG234S1.huber_I (ggf a e) (g1f a e) (g2f a e) hg hg1 cg2 b (ggf a e T) T ξ hξ0.ne' hT0 hT1.le rfl
    (fun t ht => (gl_g_anti ha he ht.1 ht.2 hT1.le).2) (fun t ht => (gl_g_anti ha he hT0 ht.1 ht.2).2) hg1z
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) =
      ggf a e T * (∫ t in (0 : ℝ)..T, glG1 a e b t * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, glG2 a e b t * (1 - Real.cos (ξ * t)) := hI
  have cG1 : Continuous (fun t => glG1 a e b t) := by unfold glG1; fun_prop
  have cG2 : Continuous (fun t => glG2 a e b t) := by unfold glG2; fun_prop
  have cw : Continuous (fun t => 1 - Real.cos (ξ * t)) := by fun_prop
  have hH := gl_ite_int (f1 := fun t => ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))))
    (f2 := fun t => glG2 a e b t * (1 - Real.cos (ξ * t))) (by fun_prop) (by fun_prop) hT0 hT1.le
  rw [intervalIntegral.integral_const_mul] at hH
  have iH := gl_ite_ii (f1 := fun t => ggf a e T * (glG1 a e b t * (1 - Real.cos (ξ * t))))
    (f2 := fun t => glG2 a e b t * (1 - Real.cos (ξ * t))) (by fun_prop) (by fun_prop) hT0 hT1.le
  -- the lower-bound integrand
  have cQL : Continuous (fun t => glQL a e b T t * (1 - Real.cos (ξ * t))) := by unfold glQL; fun_prop
  have cQR : Continuous (fun t => glQR a e b T t * (1 - Real.cos (ξ * t))) := by unfold glQR glK; fun_prop
  have eQ : (fun t => glQ a e b T t * (1 - Real.cos (ξ * t))) =
      (fun t => if t < T then glQL a e b T t * (1 - Real.cos (ξ * t)) else glQR a e b T t * (1 - Real.cos (ξ * t))) := by
    funext t; unfold glQ; split_ifs <;> rfl
  have iQ : IntervalIntegrable (fun t => glQ a e b T t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    rw [eQ]; exact gl_ite_ii cQL cQR hT0 hT1.le
  have iK : IntervalIntegrable (fun t => (1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold glK; fun_prop
  have cP : Continuous (glPsi a e b (ggf a e T)) := by unfold glPsi; fun_prop
  have iP : IntervalIntegrable (fun t => glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t))) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have iA : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iQ.const_mul (nnf a T)
  have iB : IntervalIntegrable (fun t => ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iK.const_mul (ggf a e T * (1 + e / 2))
  have iC : IntervalIntegrable (fun t => e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)))) volume 0 1 :=
    iP.const_mul (e / 2)
  have iAB : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
      ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t)))) volume 0 1 := iA.sub iB
  have iL : IntervalIntegrable (fun t => nnf a T * (glQ a e b T t * (1 - Real.cos (ξ * t))) -
      ggf a e T * (1 + e / 2) * ((1 - b * t) * glK a t * (1 - Real.cos (ξ * t))) +
      e / 2 * (glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)))) volume 0 1 := iAB.add iC
  have hmono := intervalIntegral.integral_mono_on zero_le_one iL iH
    (fun t ht => gl_pt (ξ := ξ) ha he hb0 hb1 hT0 hT1 ht.1 ht.2)
  rw [intervalIntegral.integral_add iAB iC, intervalIntegral.integral_sub iA iB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  -- (S) steps
  have hS : ∑ i ∈ range 64, Cl.c i * wpc 64 ξ i ≤ ∫ t in (0 : ℝ)..1, glQ a e b T t * (1 - Real.cos (ξ * t)) :=
    steps_le_int iQ (fun i hi t ht => le_trans (hcoef i hi).2
      (gl_pc_le Cl ha he hb30 hb1 hA10 ha1 ha2 heb hT0 hT1 hT10 hTC1 hTC2 i hi t ht))
  have hchk' := hchk ξ hξ
  simp only [gl_wpc_eq, gl_kplus_eq] at hchk'
  -- (C) cap
  have hcap := gl_cap ha hb30 hb1 hξ0 hA10 ha1 ha2 hA2 hMb
  have hK0 : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    have hL : 0 ≤ 1 - b * t := gl_L_nonneg hb1 ht.1 ht.2 hb0
    have hK : 0 ≤ glK a t := by
      unfold glK
      exact mul_nonneg (mul_nonneg (mul_self_nonneg a) (mul_self_nonneg _)) (iR_pos ha t).le
    exact mul_nonneg (mul_nonneg hL hK) (w_nonneg ξ t)
  have hpre : ggf a e T * (1 + e / 2) ≤ nnf a T * Cl.Aq := by
    rw [hz]
    have k : qf a e T * (1 + e / 2) ≤ Cl.Aq :=
      le_trans (mul_le_mul hqb (by linarith) (by linarith) (le_trans zero_le_one (le_trans hq1T hqb))) hAq
    calc nnf a T * qf a e T * (1 + e / 2) = nnf a T * (qf a e T * (1 + e / 2)) := by ring
      _ ≤ nnf a T * Cl.Aq := mul_le_mul_of_nonneg_left k hNT.le
  have hcapB : ggf a e T * (1 + e / 2) * ∫ t in (0 : ℝ)..1, (1 - b * t) * glK a t * (1 - Real.cos (ξ * t)) ≤
      nnf a T * Cl.Aq * min Cl.Mb (kplus (Cl.a2 * ξ)) :=
    mul_le_mul hpre hcap hK0 (le_trans (mul_nonneg hz0.le (by linarith)) hpre)
  -- (D) dipole
  have hpsi0 : glPsi a e b (ggf a e T) 0 = ggf a e T * nnf a 0 := by
    unfold glPsi; rw [min_eq_right hzg0]; ring
  have hdip := dipole (Λ := 1000) ha (by linarith) hξ0 (by norm_num) cP (by rw [hpsi0]; exact mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one))
    (fun t ht => psi_tent (b := b) (Λ := 1000) ha he hz0.le hzg0 (by norm_num) (by linarith) hb1 ht.1 ht.2)
  rw [hpsi0] at hdip
  have hD1 : ggf a e T * nnf a 0 ≤ nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0) := by
    rw [gl_nn_eq, hz]
    have hn0 : nnf a 0 ≤ nnf Cl.a1 0 := nnf_anti_a hA10 ha1 le_rfl zero_le_one
    have k : qf a e T * nnf a 0 ≤ WDB234SI.qbar Cl * nnf Cl.a1 0 :=
      mul_le_mul hqb hn0 (nnf_nonneg le_rfl zero_le_one) (le_trans zero_le_one (le_trans hq1T hqb))
    calc nnf a T * qf a e T * nnf a 0 = nnf a T * (qf a e T * nnf a 0) := by ring
      _ ≤ nnf a T * (WDB234SI.qbar Cl * nnf Cl.a1 0) := mul_le_mul_of_nonneg_left k hNT.le
  have hD2 : 5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 ≤ 5 / 1000 + 4 * Cl.a2 ^ 2 := by
    have k1 : 4 * a ^ 2 / (a ^ 2 + 1) ^ 2 ≤ 4 * a ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ (by have := sq_nonneg a; linarith))
    have k2 : a ^ 2 ≤ Cl.a2 ^ 2 := pow_le_pow_left₀ ha.le ha2 2
    linarith
  have hD12 : ggf a e T * nnf a 0 * (5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) ≤
      nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2)) := by
    have := mul_le_mul hD1 hD2 (by positivity) (le_trans (mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one)) hD1)
    linarith
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hchi0 : 0 ≤ ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t := by
    have h3 : (1 : ℝ) ≤ √3 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num); simpa using this
    apply intervalIntegral.integral_nonneg (le_trans (div_le_self ha.le h3) (by linarith))
    intro t ht
    have ht0 : 0 ≤ t := le_trans (div_nonneg ha.le hs3.le) ht.1
    have hat : a ≤ √3 * t := by have := (div_le_iff₀ hs3).1 ht.1; linarith
    have h3t : (√3 * t) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hS : 0 ≤ S2 a t := S2_nonneg ha (by rw [← h3t]; exact pow_le_pow_left₀ ha.le hat 2)
    have := (gl_psi_le (b := b) ha he hb0 hb1 hz0.le ht0 ht.2).2
    exact mul_nonneg (by linarith) hS
  have hscal := gl_dip_scal (b := b) (X := WDB234SI.qbar Cl * (1 + Real.sqrt (1 + Cl.a2 ^ 2)) + 1 + √3 / 2 * Cl.er)
    ha (by linarith) he hb0 hb1 hT0 hT1.le her
    (by
      have hcc : cc a ≤ Real.sqrt (1 + Cl.a2 ^ 2) := by
        rw [gl_cc_sqrt]; exact Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ ha.le ha2 2])
      have := mul_le_mul hqb (by linarith : 1 + cc a ≤ 1 + Real.sqrt (1 + Cl.a2 ^ 2)) (by linarith [one_le_cc a])
        (le_trans zero_le_one (le_trans hq1T hqb))
      linarith) cg cn
  have hDsel : 2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
      nnf a T * (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl) := by
    by_cases ha1p : 0 < Cl.a1
    · rw [if_pos ha1p]
      have hpiece : 2 * ∫ t in (a / √3)..1, (ggf a e T * nnf a 0 - glPsi a e b (ggf a e T) t) * S2 a t ≤
          nnf a T * WDB234SI.dxPiece Cl :=
        gl_dip_piece ha ha1p ha1 ha2 (by linarith) he hb0 hb1 hT0 hT1 hT10 hTC1 hqb cg cn
      rcases min_cases (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact hscal
      · exact hpiece
    · rw [if_neg ha1p]; exact hscal
  have hXb : 0 ≤ nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
      (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl)) := by
    have h0 : 0 ≤ ggf a e T * nnf a 0 * (5 / 1000 + 4 * a ^ 2 / (a ^ 2 + 1) ^ 2) :=
      mul_nonneg (mul_nonneg hz0.le (nnf_nonneg le_rfl zero_le_one)) (by positivity)
    rw [mul_add]; linarith
  have hDip : e / 2 * ∫ t in (0 : ℝ)..1, glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)) ≥ -(nnf a T * Cl.Kc) := by
    have k1 : -(nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
        (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl))) ≤
        ∫ t in (0 : ℝ)..1, glPsi a e b (ggf a e T) t * S2 a t * (1 - Real.cos (ξ * t)) := by
      rw [mul_add]; linarith
    have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ e / 2 by linarith)
    have k3 : e / 2 * (nnf a T * (WDB234SI.qbar Cl * WDB234SI.nn Cl.a1 0 * (5 / 1000 + 4 * Cl.a2 ^ 2) +
        (if 0 < Cl.a1 then min (WDB234SI.dxScal Cl) (WDB234SI.dxPiece Cl) else WDB234SI.dxScal Cl))) ≤ nnf a T * Cl.Kc := by
      have := mul_le_mul_of_nonneg_right (show e / 2 ≤ Cl.eb / 2 by linarith) hXb
      linarith [mul_le_mul_of_nonneg_left hKc hNT.le]
    linarith
  -- (S7) assembly
  have hSum := mul_le_mul_of_nonneg_left hS hNT.le
  have hChk := mul_le_mul_of_nonneg_left hchk' hNT.le
  have hfin : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub (ggf a e T) (ggf a e t) * Real.cos (ξ * t) := by
    rw [hI', ← hH]
    linarith
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg (pow_pos hξ0 2) hneg
  linarith

theorem gl_hub_of_cell {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3)
    (Cl : WDB234SI.CellR) (hC : WDB234SI.CellOK Cl) (ha1 : Cl.a1 ≤ a) (ha2 : a ≤ Cl.a2)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) (hTC1 : Cl.T1 ≤ T) (hTC2 : T ≤ Cl.T2) {ξ : ℝ} (hξ : 3 ≤ ξ) :
    WDG234HQ.HubCos m a (ggf a (1 / (m : ℝ)) T) ξ := by
  obtain ⟨he0, -, hb30, hb1⟩ := gl_m_facts hm
  have hC' := hC
  unfold WDB234SI.CellOK at hC'
  obtain ⟨-, -, -, -, -, -, -, heb0, heb, her0, her, -⟩ := hC'
  have heb' : 1 / (m : ℝ) ≤ Cl.eb := eps_le hm ha ha2 hout heb0 heb
  have her' : 1 / (m : ℝ) / a ≤ Cl.er := gl_er hm ha ha1 ha2 hout her0 her
  have hcore := gl_cell_core ha he0.le hb30 hb1 Cl hC ha1 ha2 heb' her' hT0 hT1 hTC1 hTC2 hξ
  have hm0 : 0 < m := by omega
  unfold WDG234HQ.HubCos
  simp only [WDG234HQ.gprof_eq m hm0 ha]
  unfold WDG234S1.hub at hcore
  exact hcore

theorem gl_lemmaC_of_cover0 {hi : ℝ} (hcov : WDB234SI.CellsCover0 0 hi) {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a)
    (hah : a ≤ hi) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) {ξ : ℝ} (hξ : 3 ≤ ξ) : WDG234LC.LemmaCcos m a ξ := by
  obtain ⟨Cl, ha1, ha2, hT1, hT2, hC⟩ := hcov a ha ha.le hah
  have hm0 : 0 < m := by omega
  have h := gl_hub_of_cell hm ha hout Cl hC ha1 ha2 le_rfl one_pos hT1.le hT2.symm.le hξ
  apply WDG234HQ.lemmaC_of_hub m hm0 a ξ ha
  rw [WDG234HQ.gprof_eq m hm0 ha]
  exact h

theorem gl_hub_range {lo hi : ℝ} (hcov : WDB234SI.CellsCover lo hi) {m : ℕ} (hm : 30 ≤ m) {a : ℝ} (ha : 0 < a)
    (hlo : lo ≤ a) (hhi : a ≤ hi) (hout : 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3) {z : ℝ} (hz : 0 < z)
    (hzg : z ≤ WDG234LC.gprof m a 0) {ξ : ℝ} (hξ : 3 ≤ ξ) : WDG234HQ.HubCos m a z ξ := by
  have hm0 : 0 < m := by omega
  obtain ⟨he0, -, -, -⟩ := gl_m_facts hm
  have hg : ∀ t, HasDerivAt (ggf a (1 / (m : ℝ))) (g1f a (1 / (m : ℝ)) t) t := fun t => WDJ234.hd_g ha _ t
  have cg : Continuous (ggf a (1 / (m : ℝ))) := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hg1z : ggf a (1 / (m : ℝ)) 1 = 0 := by show nnf a 1 * qf a _ 1 = 0; rw [gl_nnf_one, zero_mul]
  have hzg' : z ≤ ggf a (1 / (m : ℝ)) 0 := by
    have := WDG234HQ.gprof_eq m hm0 ha 0
    rw [this] at hzg; exact hzg
  have hzI : z ∈ Icc (ggf a (1 / (m : ℝ)) 1) (ggf a (1 / (m : ℝ)) 0) := ⟨by rw [hg1z]; exact hz.le, hzg'⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hgT⟩ := intermediate_value_Icc' zero_le_one cg.continuousOn hzI
  have hT1' : T < 1 := lt_of_le_of_ne hT1 (fun h => by rw [h, hg1z] at hgT; linarith)
  obtain ⟨Cl, ha1, ha2, hTC1, hTC2, hC⟩ := hcov a ha hlo hhi T hT0 hT1'
  have h := gl_hub_of_cell hm ha hout Cl hC ha1 ha2 hT0 hT1' hTC1 hTC2 hξ
  rw [hgT] at h
  exact h

end WDB234SA



theorem mo234Case1Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH4a_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)


theorem mo234Case2Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH4b_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)


theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H4 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1.main mo234Case1Proof mo234Case2Proof
