import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # mo-234062.R2.H3.R1.H2.R1.H1.R1.H2 (Huber lemma, 1 / 10 ≤ 1 / 4, outer regime) ⇐ 2 a-ranges
Each hypothesis is the parent `H2` verbatim except the a-range (cuts 7 / 40); every range is one small-a quadrature leaf
(data wDB run 16/17, kernel layer wDG run 15). wDG run 15, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 10 ≤ a → a ≤ 7 / 40 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 7 / 40 ≤ a → a ≤ 1 / 4 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm a hlo hhi hout
  rcases le_total a (7 / 40) with ha1 | ha1
  · exact h1 m hm a hlo ha1 hout
  exact h2 m hm a ha1 hhi hout

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H2_R1



/-!
# mo-234062.R2.H3.R1.H2.R1.H1.R1.H2.R1.H1 — the Huber lemma for `a ∈ [1 / 10, 7 / 40]` (outer regime)

Small-a route (wDB/wDG, 9 Dec 2026): Huber identity + Pólya part + cap bound + ε-dipole lemma, reduced to one finite check per cell
`[a1, a2] × [T1, T2]` (`WDB234SI.CellOK`), verified by the kernel (`WDG234SK.SH2a_cover`); IVT for the level `t_z` of `z`.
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

def SH2a_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH2a_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH2a_base_sin : (SH2a_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH2a_z0s).lo) (vz (SH2a_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH2a_z0s, vz, D]; norm_num) (by simp only [SH2a_z0s, vz, D]; norm_num)
  exact h
lemma SH2a_base_cos : (SH2a_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH2a_z0c).lo) (vz (SH2a_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH2a_z0c, vz, D]; norm_num) (by simp only [SH2a_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH2a_a0 : ACell := ⟨1844674407370955161, 2029142111990841344, [0, 2594234692704742047, 5041071937399944005, 7231601105593065533, 9112864216298846262, 10681495942521501182, 11965517644599812273, 13006602314632776835, 13848219333377666527, 14529627445555036680, 15083761348832231682, 15537164381477471871, 15910775664065089424, 16220944237936730479, 16480391317330779231, 16699023383399723052, 16884581793769796449, 17043146862910007582, 17179523216208734868, 17297532411266158019, 17400234764135615708, 17490097749602133465, 17569124280775648902, 17638950883918719040, 17700923243193426911, 17756154674822894102, 17805571665621945462, 17849949557922785798, 17889940686277801976, 17926096698097070666, 17958886366264102804, 17988709886847679316, 18015910420151707138, 18040783457312950942, 18063584462038475347, 18084535136625410926, 18103828584906258562, 18121633586184048462, 18138098149121399824, 18153352479638335507, 18167511469710535406, 18180676792714983734, 18192938674270708719, 18204377394331836675, 18215064565821748903, 18225064226750702990, 18234433776074963038, 18243224778179083490, 18251483656520433049, 18259252293453265785, 18266568550382265863, 18273466720052012372, 18279977920856438599, 18286130441469788180, 18291950042793224987, 18297460223127647878, 18302682451582186686, 18307636373976206199, 18312339994863728051, 18316809838781399260, 18321061093376956401, 18325107736700273145, 18328962650621863916, 18332637722074579372], [16508500547263316325, 16448574273006477904, 16352312246819272613, 16224206348224464829, 16069168940515708446, 15891894174702407105, 15696511997269182750, 15486475936087995228, 15264588426652465917, 15033086839468094410, 14793744547871379831, 14547965239297520822, 14296862612632594652, 14041324421110583985, 13782062589299804852, 13519651913075334057, 13254559778992037132, 12987168970614490311, 12717795209699252154, 12446700703793809338, 12174104664986395074, 11900191525837750080, 11625117397358927106, 11349015178157850524, 11071998622772856163, 10794165602029484634, 10515600732290215089, 10236377508685064854, 9956560046093298567, 9676204508060114903, 9395360285975360673, 9114070977247644324, 8832375200800351081, 8550307280203476506, 8267897818551008889, 7985174184362707296, 7702160924006841440, 7418880113163227082, 7135351657490062647, 6851593550784448644, 6567622097428983267, 6283452104714231813, 5999097049656615739, 5714569224144960574, 5429879861608945851, 5145039247879608800, 4860056818482782799, 4574941244252696840, 4289700506860503668, 4004341965609769883, 3718872416648786570, 3433298145580592715, 3147624974309925764, 2861858302847138388, 2576003146688564882, 2290064170307722265, 2004045717219506194, 1717951837018071347, 1431786309736626889, 1145552667832491538, 859254216062248619, 572894049478730497, 286475069753020385, 0], [0, 353435784575600284, 1313033868577289566, 2657788872936573178, 4150133944098253163, 5605217339290232053, 6912547717156367905, 8024464382882675544, 8934101041970803566, 9656128148046992118, 10213991171125033040, 10632788327989854342, 10935866109228342901, 11143524456423085987, 11272790156309942319, 11337666725022243477, 11349553541919362787, 11317687755105061295, 11249546900104982121, 11151191809092589469, 11027548455333909627, 10882635099848882824, 10719743411389362447, 10541582129686155331, 10350390811151191811, 10148029924603916331, 9936052349276313682, 9715760277007358884, 9488250657532066220, 9254451636345393992, 9015151892720692236, 8771024363436574539, 8522645510697945205, 8270511039775414322, 8015048776264099367, 7756629261399297801, 7495574506345938337, 7232165254943381742, 6966647033019832398, 6699235206492219760, 6430119226523417576, 6159466205330818331, 5887423938768570474, 5614123469957854005, 5339681270796499808, 5064201104199157771, 4787775618671826632, 4510487717741721263, 4232411739401561338, 3953614474738800142, 3674156050031684179, 3394090692589553011, 3113467397323513966, 2832330508319663307, 2550720227441960045, 2268673060128900535, 1986222206997575844, 1703397908574332413, 1420227749387668003, 1136736926749326204, 852948488783816392, 568883545620305968, 284561457113971093, 0], [0, 0, 0, 422824814884533205961, 1379541300630713684139, 1749633808534903270326, 1742326890126027190638, 1553812940509513949257, 1308642411409199227061, 1069472647569151603011, 861146899213057726193, 689370948347787920802, 551626143500965712629, 442654097336749996749, 356900068357405568336, 289443919061144396565, 236244829249783671281, 194106264758499439756, 160547550475956024716, 133661093247790029627, 111984801673353384497, 94397704925920597684, 80038176256216492834, 68241308219991121599, 58491515909882512633, 50386857481961282111, 43612213570411565863, 37919104134609224471, 33110458869191123040, 29029081954850173538, 25548875927554796888, 22568131974138347858, 20004373632306413184, 17790373295963118578, 15871058354732283735, 14201095509411653488, 12742994692025212581, 11465613137124267422, 10342969189916653271, 9353297082046226725, 8478290111066980729, 7702491847910582332, 7012804206852398125, 6398088205415870999, 5848838576397527369, 5356917483208898873, 4915335738580139686, 4518072362697711087, 4159925209949099510, 3836386871147222989, 3543541216556479120, 3277976857057333934, 3036714521753968588, 2817145922562479141, 2616982132278271048, 2434209867321081750, 2267054359142830706, 2113947734185675257, 1973502013014375297, 1844485993992152254, 1725805412831060982, 1616485872211373812, 1515658119929102687, 1422545323270315073], [16694073948172033010, 16671691736437412714, 16606099740777330984, 16501467222061798784, 16363420411302327132, 16197863391982558173, 16010194092782260834, 15804962627600746994, 15585828503540728337, 15355661740656343080, 15116687771207125067, 14870627530470181096, 14618815239879708453, 14362291199688572066, 14101872583383640901, 13838206646342359868, 13571810505945105535, 13303100893855520087, 13032416492691464485, 12760034802847496672, 12486184967702074245, 12211057599585398837, 11934812366929599909, 11657583898865022269, 11379486416106328891, 11100617390404120645, 10821060457530910600, 10540887752409196737, 10260161793655127933, 9978937014301054865, 9697261012787194661, 9415175581347514355, 9132717556133281768, 8849919523722280378, 8566810411258058134, 8283415981773135258, 7999759251848669884, 7715860845337763415, 7431739294198073515, 7147411295368140119, 6862891930950359090, 6578194857633198356, 6293332470220989047, 6008316043284016267, 5723155854250501880, 5437861290701241365, 5152440944170555894, 4866902692383082081, 4581253771548435522, 4295500840082080377, 4009650034910613506, 3723707021345004530, 3437677037359626676, 3151564932992950942, 2865375205483352637, 2579112030667190995, 2292779291093404045, 2006380601247057797, 1719919330221756049, 1433398622136040253, 1146821414550640039, 860190455110643169, 573508316608484052, 286777410639391861], [134501852374744183006, 123361367464445119840, 107904635058758956106, 91093041026260853157, 75108087494400059759, 61099998614168830351, 49419453870671631699, 39958788851754446304, 32414280402943515581, 26438050904946553345, 21708894252829123917, 17956876509899291428, 14965761300303889593, 12566632901601564668, 10629183834138227001, 9053394681750979313, 7762526074188373290, 6697554891713841898, 5812890381894029668, 5073127921977743537, 4450607575745213870, 3923582414842327672, 3474843276611084149, 3090683320292835178, 2760115204973269634, 2474276316434838840, 2225974393004932566, 2009338404341016639, 1819548715608646544, 1652627290912542093, 1505273613310705826, 1374735612653829494, 1258707553803666764, 1155248805541852061, 1062718872099942216, 979725160255327293, 905080773492864286, 837770242085415486, 776921566008991663, 721783304348689454, 671705718163028926, 626125184242722226, 584551260091560186, 546555907148386388, 511764478279383777, 479848153310228113, 450517567686117240, 423517427927967220, 398621946207411773, 375630957248557405, 354366605542548771, 334670510817950642, 316401335845352973, 299432693748691094, 283651342660077327, 268955624270700772, 255254109977758493, 242464424207940616, 230512219351701468, 219330280761136778, 208857743601459468, 199039406125470775, 189825126261858008, 181169290352426180], 614891469123651721, 18872866472481955842, 18558011332887829541, 18538748355542988169, 18538748355542988170, 16748664491476397707⟩
set_option maxRecDepth 100000 in
def SH2a_t0 : List TCell := [⟨0, 1844674407370955161, 7, 16694073948172033010, 15815705481990808106, 50⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15929984790476431730, 14347463579032971446, 47⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14413930984307393313, 12663706392223568841, 40⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12705375686829472288, 10905391100705599639, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10932960929078878875, 9114070977247644324, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9132717556133281768, 7305497400339578792, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7318031989786868077, 5486830150534243204, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5494930530210205959, 3661765747504401499, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3666507821628469708, 1832398192658416487, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1834511142333594215, 1221889127671102367, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1223248389536716021, 814714322793679475, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 815599799291174773, 543194357630186065, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 543775818454033692, 362152038589051095, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 362535839826905359, 241444877390438361, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 241699066731226416, 160967568650285583, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 161136290265676052, 107314345738069092, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107426501965258954, 71544103916941321, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71618731089454193, 47696442506399166, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47746130146138763, 31798158159899123, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31831255333740330, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a1 : ACell := ⟨2029142111990841344, 2213610476317704192, [0, 2381812521547338953, 4648789666711172031, 6711854431387963176, 8521182407405486105, 10064574581497517101, 11356624299637815882, 12426280344909780733, 13307243865419776588, 14032188695280059443, 14630026462054500518, 15125067168167992168, 15537162546695202095, 15882261922554054417, 16173075054983792463, 16419700097991833961, 16630163447131164180, 16810861295223171054, 16966911069425530243, 17102426994720377532, 17220734534975766066, 17324536777382153788, 17416043534046054213, 17497071714387019996, 17569123617552526391, 17633448253802437139, 17691089597273283977, 17742924744308249541, 17789694244539911772, 17832026336115702279, 17870456411136845226, 17905442730661425401, 17937379176097429755, 17966605647040195621, 17993416580753679699, 18018067965210510430, 18040783138164316729, 18061757603353572468, 18081163047304309131, 18099150703062509847, 18115854178100118525, 18131391840752561944, 18145868841457414636, 18159378830704180691, 18172005424155996732, 18183823456236675423, 18194900056105710288, 18205295573993604029, 18215064381047482913, 18224255561913671210, 18232913516080207002, 18241078481376736425, 18248786990869933745, 18256072272610701924, 18262964600214080639, 18269491601027354643, 18275678527620809049, 18281548497482250745, 18287122705081157344, 18292420609867072779, 18297460103260063808, 18302257657262698355, 18306828456960011800, 18311186518865534837], [16346789449274797659, 16291646791049646078, 16202583974892944820, 16083229611345269023, 15937686778495696589, 15770023152816354582, 15583951310321842804, 15382684423647353176, 15168911845553141418, 14944839724834497362, 14712258138281664809, 14472612703531655225, 14227070184771591853, 13976574307845637558, 13721891378005261926, 13463646740796030522, 13202353578493831166, 12938435527795255644, 12672244418751958860, 12404074203927565296, 12134171927909951233, 11862746400861832323, 11589975089116487697, 11316009617524287495, 11040980186859692861, 10764999139597777591, 10488163853970035442, 10210559105514346716, 9932259004289261015, 9653328592183512848, 9373825166538978099, 9093799382277877533, 8813296173874539646, 8532355530080614515, 8251013147730089480, 7969300985786808999, 7687247736727202039, 7404879229127678435, 7122218772761517199, 6839287455460047524, 6556104399346853060, 6272686982726184895, 5989051032831511206, 5705210993765576083, 5421180073249135741, 5136970371209986845, 4852592992761988932, 4568058147725696091, 4283375238512189166, 3998552937917148724, 3713599258143035792, 3428521612175326268, 3143326868477511388, 2858021399833707944, 2572611127052887068, 2287101558151393133, 2001497823547687795, 1715804707732737604, 1430026677819203986, 1144167909320968442, 858232309470186954, 572223538340895787, 286145028015251559, 0], [0, 297925132510974546, 1116631648193022579, 2289478721563377178, 3628708142950440688, 4976444237176904660, 6226925596906072889, 7324375904448410138, 8249720301451853982, 9006268612050505601, 9608738989667378029, 10076234615771750384, 10428309166418145647, 10683043964996451479, 10856293789536116816, 10961550324166900236, 11010098307475037670, 11011286558609548900, 10972823267904213248, 10901053484530098157, 10801202369188167648, 10677580553617845906, 10533753797112542839, 10372681398242191792, 10196828328791218247, 10008255768376567443, 9808694123287880995, 9599601950818380108, 9382213588189513067, 9157577743941352146, 8926588857960256741, 8690012668358226458, 8448507128026921311, 8202639578623328733, 7952900903618306908, 7699717235030519771, 7443459672442342135, 7184452381277793493, 6922979364882708219, 6659290147557192929, 6393604560113232719, 6126116783235377580, 5856998774933705726, 5586403185152876102, 5314465841933459175, 5041307878468428196, 4767037558218953156, 4491751845368091117, 4215537759840525031, 3938473549539233454, 3660629707059081726, 3382069853704882264, 3102851509985781788, 2823026768733612962, 2542642884483572009, 2261742790667506676, 1980365554427572073, 1698546777399806193, 1416318949593586565, 1133711762463485019, 850752386401694072, 567465717144897091, 283874594966976000, 0], [0, 0, 0, 0, 804587454467902572268, 1256564862300041351576, 1386518825280485639813, 1325977681095291327277, 1177282201451872352219, 1002967708701899903361, 835072796068195344288, 686989607774792840554, 562221542026810334760, 459670809957899157391, 376474593945291070377, 309387418753663424791, 255382550112014452811, 211863818244395836503, 176697512633050790752, 148170216076984334483, 124923127217262007555, 105885301982323777070, 90214544871677026648, 77248335488907382969, 66464459758213813756, 57450026356299545023, 49877340016616829517, 43485215701339958495, 38064536843150410440, 33447092516845503882, 29496935406671023236, 26103674007026608097, 23177249120821943516, 20643851054776466761, 18442715568061169832, 16523598858530835932, 14844779104116683083, 13371467874366320840, 12074541861836001149, 10929525978874834469, 9915774531898954454, 9015809135101703810, 8214781169310256657, 7500033612491197848, 6860742478814533761, 6287622288332751117, 5772683239158240918, 5309030287359629680, 4890696322287059608, 4512503182456844139, 4169945485307186500, 3859093216345913937, 3576509795665135586, 3319182955786574520, 3084466257782293390, 2870029468540317674, 2673816341115888304, 2494008598110232915, 2328995127324481459, 2177345569282575948, 2037787615289907506, 1909187448582428266, 1790532854663005846, 1680918603976068668], [16528869220896988198, 16508500547263316329, 16448574273006477908, 16352312246819272617, 16224206348224464833, 16069168940515708450, 15891894174702407109, 15696511997269182754, 15486475936087995232, 15264588426652465921, 15033086839468094414, 14793744547871379835, 14547965239297520826, 14296862612632594656, 14041324421110583989, 13782062589299804856, 13519651913075334061, 13254559778992037136, 12987168970614490315, 12717795209699252158, 12446700703793809342, 12174104664986395078, 11900191525837750084, 11625117397358927110, 11349015178157850528, 11071998622772856167, 10794165602029484638, 10515600732290215093, 10236377508685064858, 9956560046093298571, 9676204508060114907, 9395360285975360677, 9114070977247644328, 8832375200800351085, 8550307280203476510, 8267897818551008893, 7985174184362707300, 7702160924006841444, 7418880113163227086, 7135351657490062651, 6851593550784448648, 6567622097428983271, 6283452104714231817, 5999097049656615743, 5714569224144960578, 5429879861608945855, 5145039247879608804, 4860056818482782803, 4574941244252696844, 4289700506860503672, 4004341965609769887, 3718872416648786574, 3433298145580592719, 3147624974309925768, 2861858302847138392, 2576003146688564886, 2290064170307722269, 2004045717219506198, 1717951837018071351, 1431786309736626893, 1145552667832491542, 859254216062248623, 572894049478730501, 286475069753020389], [125953048235380788181, 117061925808803733228, 104387809067489988126, 90116760717676093305, 76026012834062194624, 63209155075702874471, 52145313433667236769, 42902277381822557408, 35329271348704834838, 29189139707683272910, 24232590350037254364, 20232863420416271308, 16997809790298066419, 14370757442888179632, 12226660261710967875, 10466839512123015738, 9013824346034022025, 7806867267026514065, 6798269749938141853, 5950466151499500582, 5233749952009424790, 4624517450952893531, 4103916990111139078, 3656811135900562451, 3270978408055307814, 2936497681884956203, 2645271782658837824, 2390657262063319484, 2167175374485416418, 1970285356662078447, 1796205700389840444, 1641772555216760980, 1504326988439263348, 1381624778734931000, 1271763889622539617, 1173125880869731776, 1084328360158316772, 1004186220769128020, 931679903546938927, 865929299994826009, 806172205653495913, 751746459608464441, 702075082544383015, 656653863912018235, 615040957321598260, 576848128931469124, 541733371474195799, 509394650565290330, 479564593079155378, 452005961972751524, 426507789787717093, 402882065564821226, 380960888153126701, 360594013746640798, 341646737607740786, 323998059871926884, 307539093494844561, 292171679136144134, 277807177344023488, 264365413024314467, 251773751021652300, 239966284847096722, 228883123269423746, 218469761737795275], 614891469123651721, 19428269225125588994, 18579086044846284545, 18558011332887829540, 18558011332887829541, 16588606311133219613⟩
set_option maxRecDepth 100000 in
def SH2a_t1 : List TCell := [⟨0, 1844674407370955161, 7, 16528869220896988198, 15697611594140035809, 46⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15815705481990808110, 14276602341483652192, 45⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14347463579032971450, 12618760184312486938, 39⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12663706392223568845, 10875499214790193886, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10905391100705599643, 9093799382277877533, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9114070977247644328, 7291848852672048140, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7305497400339578796, 5478000932073245989, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5486830150534243208, 3656593418938771305, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3661765747504401503, 1830092387111989233, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1832398192658416491, 1220405601206067551, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1221889127671102371, 813747815062286245, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 814714322793679479, 542559653042351837, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 543194357630186069, 361733078838075791, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 362152038589051099, 241167396622841591, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 241444877390438365, 160783384354456749, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 160967568650285587, 107191909651970677, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107314345738069096, 71462636152681250, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71544103916941325, 47642200091895146, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47696442506399170, 31762026927376586, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31798158159899127, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a2 : ACell := ⟨2213610476317704192, 2398078840644567040, [0, 2201311545852611399, 4311489938379101232, 6257128449981256991, 7992865833344054999, 9501941774287339659, 10789880124565414727, 11875930650154339588, 12785593255671367196, 13545489616513986794, 14180470509740888011, 14712329407119134892, 15159484409662140011, 15537160994187052969, 15857786192765091239, 16131435824557287637, 16366258203693818269, 16568843672518045144, 16744532838882720148, 16897667207236828331, 17031789993323484689, 17149805727174813537, 17254106615723136864, 17346672485602600287, 17429149899198380836, 17502914919742362363, 17569123056363578565, 17628749152069305110, 17682619367764448290, 17731436937642706858, 17775802999920996885, 17816233519422184680, 17853173096342040864, 17887006283809386524, 17918066903932647086, 17946645748923849582, 17972996973691249559, 17997343423705906489, 18019881092935610344, 18040782868115384320, 18060201685227283506, 18078273199985265311, 18095118054974922471, 18110843810813390006, 18125546596445525982, 18139312523838055256, 18152218904375562590, 18164335297812119496, 18175724419385234528, 18186442926415145643, 18196542102203153606, 18206068452157977934, 18215064224699972817, 18223567867524524484, 18231614428172066057, 18239235906491850912, 18246461565450730674, 18253318205786917067, 18259830409209807615, 18266020754174173409, 18271910007688917417, 18277517296139673719, 18282860257696329764, 18287955178529255981], [16186628015447030928, 16135574343867725348, 16052756023226458503, 15941137427178437279, 15804163403662471203, 15645355858307364397, 15468032181077858252, 15275151859725015693, 15069262083879155988, 14852505360433360692, 14626658878413167404, 14393185674347548580, 14153286370684778031, 13907946128341719704, 13657974883123923402, 13404040714915294152, 13146696999067062256, 12886404262633543347, 12623547683015778451, 12358451070865245449, 12091388048218559744, 11822591002210062583, 11552258278842683028, 11280559984379009752, 11007642683455177161, 10733633220703705097, 10458641843721620605, 10182764767002700112, 9906086286697692896, 9628680532913552864, 9350612928230172177, 9071941407040426952, 8792717439306872314, 8512986893682681168, 8232790768132332308, 7952165810799669277, 7671145049592586616, 7389758245542515211, 7108032282266170896, 6825991501662088097, 6543657994203037932, 6261051850750107430, 5978191381646663138, 5695093307897033080, 5411772928453303798, 5128244266990779267, 4844520201021913881, 4560612575758831089, 4276532304769021673, 3992289459163962620, 3707893346805324658, 3423352582799349664, 3138675152369748193, 2853868467047291744, 2568939414985419734, 2283894406101770503, 1998739412652394579, 1713480005765892633, 1428121388396671565, 1142668425098132240, 857125668966397417, 571497386061912740, 285787577578866224, 0], [0, 254480796819040140, 960472406304513692, 1989764576633545189, 3192694479120571282, 4435606658609657218, 5620932869919498575, 6689961773918030354, 7615611157740792509, 8392347895318788846, 9027291265237137818, 9533810764730504442, 9927487320962156198, 10223830472919746004, 10437139776029737661, 10580046838699945383, 10663430889911592697, 10696520700329800051, 10687075766294150361, 10641589089386206328, 10565482769238345652, 10463283759922605098, 10338775733440512748, 10195127291854224948, 10034998702549767994, 9860630011129491569, 9673913437515961670, 9476452723930497219, 9269611758749582637, 9054554438736881956, 8832277396056423533, 8603636922327381066, 8369371173278535904, 8130118531654879492, 7886432837785661884, 7638796060881833850, 7387628874191510482, 7133299508735761262, 6876131189340004742, 6616408399647091415, 6354382176959956616, 6090274600867901146, 5824282609861877276, 5556581256105476417, 5287326489057455822, 5016657542830449106, 4744698989296893080, 4471562508442625834, 4197348418863353961, 3922147004234016346, 3646039665763988289, 3369099925848121399, 3091394304146925778, 2812983084027529847, 2533920984548342893, 2254257750875838753, 1974038674101462320, 1693305049815173616, 1412094583436449799, 1130441749160217541, 848378108408571626, 565932592859979320, 283131756431855736, 0], [0, 0, 0, 0, 397441946394706017775, 865650810451785184087, 1074474240666034221230, 1105111996741065281778, 1034872231303896171963, 919146699742821765316, 791421882478551109257, 669261371458190880976, 560372148008525334411, 467006394284890576974, 388704189992715139148, 323846713852828361948, 270469778160231034333, 226654386498328454636, 190689953616788715868, 161122404082325333207, 136748290348161718178, 116586791759919362539, 99845388627941552478, 85886491753789696125, 74197953618064851506, 64368259588303998103, 56066230114979910300, 49024683962715405669, 43027415238237205189, 37898867042354140392, 33495963640905684451, 29701653545028269249, 26419801150935368940, 23571138371506581262, 21090048714001281643, 18922005408817179045, 17021524149965908787, 15350521579918482096, 13876994503384339120, 12573953364260053927, 11418557926858008503, 10391414291624600041, 9476001073634092426, 8658199344697783269, 7925906224385609506, 7268716138830221566, 6677657008404553393, 6144971175908690172, 5663932899481045900, 5228695827536976519, 4834165138111067725, 4475890032818393422, 4149973081155066430, 3852993556723291020, 3581942426484491764, 3334167073353716039, 3107324171772684324, 2899339411405001019, 2708372988463819910, 2532789967444590400, 2371134766159770888, 2222109140301793825, 2084553145360889886, 1957428637653144923], [16365475568528580354, 16346789449274797663, 16291646791049646082, 16202583974892944824, 16083229611345269027, 15937686778495696593, 15770023152816354586, 15583951310321842808, 15382684423647353180, 15168911845553141422, 14944839724834497366, 14712258138281664813, 14472612703531655229, 14227070184771591857, 13976574307845637562, 13721891378005261930, 13463646740796030526, 13202353578493831170, 12938435527795255648, 12672244418751958864, 12404074203927565300, 12134171927909951237, 11862746400861832327, 11589975089116487701, 11316009617524287499, 11040980186859692865, 10764999139597777595, 10488163853970035446, 10210559105514346720, 9932259004289261019, 9653328592183512852, 9373825166538978103, 9093799382277877537, 8813296173874539650, 8532355530080614519, 8251013147730089484, 7969300985786809003, 7687247736727202043, 7404879229127678439, 7122218772761517203, 6839287455460047528, 6556104399346853064, 6272686982726184899, 5989051032831511210, 5705210993765576087, 5421180073249135745, 5136970371209986849, 4852592992761988936, 4568058147725696095, 4283375238512189170, 3998552937917148728, 3713599258143035796, 3428521612175326272, 3143326868477511392, 2858021399833707948, 2572611127052887072, 2287101558151393137, 2001497823547687799, 1715804707732737608, 1430026677819203990, 1144167909320968446, 858232309470186958, 572223538340895791, 286145028015251563], [118333570672863510467, 111136209118582112458, 100652573252277665485, 88509732902482206846, 76136080677045715676, 64514827881902629250, 54171676154433055355, 45285182962630201303, 37819869834482777249, 31632634120205473120, 26541758907576584865, 22365210446322263021, 18938621988248390569, 16121557705679895692, 13797764623518035976, 11872759832075461589, 10270539850377893364, 8930278977890189421, 7803382403348305691, 6851005694312040825, 6042034002047813855, 5351466663629051393, 4759139812080386430, 4248722093439219598, 3806927044772398916, 3422895537332244206, 3087710940520889975, 2794017593531346583, 2535719653605349406, 2307742544178943230, 2105843258307684334, 1926458896589490189, 1766585225804776570, 1623678894320044193, 1495578360975017953, 1380439686010183144, 1276684173096411197, 1182955500075007448, 1098084477866617552, 1021059966580949583, 951004781312696400, 887155657329410028, 828846530485775707, 775494535287459649, 726588238911619626, 681677721446976598, 640366185857976261, 602302839729671014, 567176837829680919, 534712112353582922, 504662948289779846, 476810186128102536, 450957954304545135, 426930850238011999, 404571502297718401, 383738456116446534, 364304337792666379, 346154254069042079, 329184395828967181, 313300816452021925, 298418360903584063, 284459725056941574, 271354627782869307, 259039080893248258], 614891469123651721, 19953612390558438456, 18601966268297705260, 18579086044846284544, 18579086044846284545, 16430373298169389611⟩
set_option maxRecDepth 100000 in
def SH2a_t2 : List TCell := [⟨0, 1844674407370955161, 7, 16365475568528580354, 15576473615000299646, 44⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15697611594140035813, 14201730274310027181, 44⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14276602341483652196, 12570698147178262564, 38⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12618760184312486942, 10843360669783411342, 33⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10875499214790193890, 9071941407040426952, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9093799382277877537, 7277107142574108090, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7291848852672048144, 5468454098386450409, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5478000932073245993, 3650996501913057546, 15⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3656593418938771309, 1827595957257491842, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1830092387111989237, 1218799194099142573, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1220405601206067555, 812701156896713384, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 813747815062286249, 541872274430356359, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 542559653042351841, 361279332954185193, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 361733078838075795, 240866869461457936, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 241167396622841595, 160583899327529831, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 160783384354456753, 107059301056432161, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107191909651970681, 71374399091068148, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71462636152681254, 47583450311841480, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47642200091895150, 31722893189362833, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31762026927376590, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a3 : ACell := ⟨2398078840644567040, 2582547204971429888, [0, 2046082290691895650, 4018674639736189986, 5856788431900849851, 7519823355946576186, 8989035580666531948, 10263964023143968787, 11356619795914405813, 12285814412633591434, 13072828575546502991, 13738641571927665543, 14302441039524100177, 14781004970895384373, 15188601882458301015, 15537159663465727789, 15836548412090299002, 16094890663949281992, 16318855562476572465, 16513918554416201103, 16684581627576147824, 16834555682959036953, 16966909400680557029, 17084189741199999817, 17188519051467259354, 17281673175679766766, 17365144286682466753, 17440191491374445479, 17507881677465806577, 17569122575344369635, 17624689604753891301, 17675247750904400011, 17721369455860932972, 17763549306362943234, 17802216137864790156, 17837743047565999374, 17870455709211227772, 17900639303651768181, 17928544316969863352, 17954391408766219057, 17978375514183534169, 18000669312190511465, 18021426167873382100, 18040782636644806567, 18058860602345335109, 18075769108369633080, 18091605930563558957, 18106458932210601259, 18120407234564907346, 18133522230783559094, 18145868466517736436, 18157504406646284463, 18168483104520876929, 18178852787515513548, 18188657370535148423, 18197936907358928895, 18206727988208382573, 18215064090687781719, 18222975890200520467, 18230491535067215299, 18237636890830261723, 18244435757602726532, 18250910063787821871, 18257080039043230806, 18262964368979385117], [16028063656703637036, 15980543109729483378, 15903184167115257258, 15798434243508847405, 15669202398637579175, 15518540934487427760, 15349404009424803100, 15164498320987334816, 14966212753146716111, 14756603355242216642, 14537411095796815537, 14310095566922654801, 14075873901849972764, 13835758895878434330, 13590593448088269338, 13341080290265425770, 13087806957150842097, 12831266416488644180, 12571873948588637780, 12309980885016540992, 12045885765993404028, 11779843400090940668, 11512072230020406355, 11242760334828948183, 10972070335378173667, 10700143417170392968, 10427102641573886663, 10153055681923681944, 9878097093401702676, 9602310203707950198, 9325768694186945512, 9048537927331996300, 8770676065695134189, 8492235018578275534, 8213261245993889540, 7933796443886147045, 7653878130202315588, 7373540147869066459, 7092813097879318553, 6811724713391159492, 6530300183870483368, 6248562436786110731, 5966532383121560584, 5684229131946943241, 5401670178454489758, 5118871569167689121, 4835848047459451961, 4552613182037199264, 4269179480654639514, 3985558490977021164, 3701760890247322466, 3417796565165831142, 3133674683197272300, 2849403756351859491, 2564991698344288565, 2280445875913592237, 1995773154983485305, 1710979942254513898, 1426072222743621796, 1141055593721705623, 855935295443717860, 570716239017529869, 285403031715945383, 0], [0, 219855930994850326, 834441376828465802, 1743293962151110432, 2825970298642603430, 3969670829986468307, 5086340162273423916, 6117676435982653810, 7031870989349726732, 7816875517493378880, 8473518067781688499, 9009983161973844815, 9437965940043207953, 9770255145620549791, 10019352147193200854, 10196769600898701303, 10312743665224528540, 10376180841033539448, 10394727148349427163, 10374892896830829811, 10322195400157610681, 10241299702187171806, 10136147753085414086, 10010072306056838103, 9865894927503779552, 9706009064111624504, 9532449777702359227, 9346951948762380345, 9150998696565880446, 8945861599589715531, 8732634096266238341, 8512259240336701043, 8285552794964833159, 8053222482470385586, 7815884063526964294, 7574074799635557101, 7328264753130779001, 7078866297040041067, 6826242140006238680, 6570712116677530046, 6312558949273716631, 6052033149607360314, 5789357201131589616, 5524729136342088605, 5258325605047345885, 4990304512802102407, 4720807295496755787, 4449960885162901199, 4177879413050183488, 3904665688595203790, 3630412486750864071, 3355203671040851287, 3079115175459888574, 2802215864802500003, 2524568290046639912, 2246229352942055725, 1967250891873784860, 1687680199320926788, 1407560479754199138, 1126931255567118426, 845828727577341123, 564286095735727794, 282333844915383429, 0], [0, 0, 0, 0, 113240524246751460253, 562395834903116916356, 809942977772091240225, 901456463127335694512, 891635281625654762239, 825876262827832785147, 735479743100025261168, 639412641797031894488, 547874256521177650344, 465542533957263296144, 393920541517242931189, 332841801714060688296, 281362774800143057051, 238258696368551601154, 202280581037338694228, 172275861762233609496, 147234851395143719451, 126299062963781812750, 108751499547212405229, 93999719639828924135, 81557214291065053686, 71025730857174766721, 62079629584524997838, 54452566426128825866, 47926415665565422786, 42322185836240334401, 37492634950170493614, 33316297879371720513, 29692668866577154251, 26538319661046637303, 23783770954590333798, 21370968266096196749, 19251242067868866423, 17383655737852022062, 15733664316178951407, 14272022668206992463, 12973894147611551891, 11818120793889726017, 10786623988807479286, 9863910751495545812, 9036665810194855977, 8293413521463524489, 7624236830870057462, 7020542953559694157, 6474867433163069173, 5980709819167924313, 5532395469285440217, 5124958999896825439, 4754045725787138799, 4415828090553851637, 4106934623250294893, 3824389390217849927, 3565560263648587252, 3328114616048925548, 3109981285047101993, 2909317845949039136, 2724482388126937119, 2554009122154566679, 2396587252748851311, 2251042642198807694], [16203887427653138221, 16186628015447030932, 16135574343867725352, 16052756023226458507, 15941137427178437283, 15804163403662471207, 15645355858307364401, 15468032181077858256, 15275151859725015697, 15069262083879155992, 14852505360433360696, 14626658878413167408, 14393185674347548584, 14153286370684778035, 13907946128341719708, 13657974883123923406, 13404040714915294156, 13146696999067062260, 12886404262633543351, 12623547683015778455, 12358451070865245453, 12091388048218559748, 11822591002210062587, 11552258278842683032, 11280559984379009756, 11007642683455177165, 10733633220703705101, 10458641843721620609, 10182764767002700116, 9906086286697692900, 9628680532913552868, 9350612928230172181, 9071941407040426956, 8792717439306872318, 8512986893682681172, 8232790768132332312, 7952165810799669281, 7671145049592586620, 7389758245542515215, 7108032282266170900, 6825991501662088101, 6543657994203037936, 6261051850750107434, 5978191381646663142, 5695093307897033084, 5411772928453303802, 5128244266990779271, 4844520201021913885, 4560612575758831093, 4276532304769021677, 3992289459163962624, 3707893346805324662, 3423352582799349668, 3138675152369748197, 2853868467047291748, 2568939414985419738, 2283894406101770507, 1998739412652394583, 1713480005765892637, 1428121388396671569, 1142668425098132244, 857125668966397421, 571497386061912744, 285787577578866228], [111521149080732096941, 105620081411613802446, 96873009109750576436, 86502944148981366128, 75651445663877337442, 65174777671259287130, 55595684988119512857, 47155226713460051095, 39899652821878305653, 33761312842587818286, 28618073124099066573, 24330783662618044429, 20764012678895385235, 17795849538362687381, 15321305323322151530, 13252325384156480780, 11516228612549140393, 10053582496448399892, 8816030955099542230, 7764311212333336630, 6866545219739678023, 6096815633317518231, 5434002297413150897, 4860842888283282436, 4363179788365320688, 3929358460664053127, 3549747503123711636, 3216355691230874427, 2922526004053561382, 2662690641482349306, 2432174351384074489, 2227036057376388545, 2043940904834552213, 1880056521476184249, 1732968607281662365, 1600612001245148055, 1481214180663104551, 1373248781338356233, 1275397222899882822, 1186516912702871387, 1105614808065673295, 1031825358227913306, 964392038567674626, 902651841292420462, 846022207545898616, 793989982273484564, 746102050412346272, 701957375036247132, 661200208126117858, 623514285115897617, 588617847210919127, 556259362216078125, 526213836446771396, 498279628181266489, 472275687807487512, 448039161925286808, 425423308671206112, 404295679824932337, 384536532147708494, 366037436145167092, 348700055244639215, 332435072395745615, 317161244477959200, 302804567740012925], 614891469123651721, 20452660151492239362, 18626645349789752417, 18601966268297705259, 18601966268297705260, 16273984096790415869⟩
set_option maxRecDepth 100000 in
def SH2a_t3 : List TCell := [⟨0, 1844674407370955161, 7, 16203887427653138221, 15452945027592470768, 42⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15576473615000299650, 14123219460231528183, 42⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14201730274310027185, 12519685133054244123, 38⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12570698147178262568, 10809054367060104717, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10843360669783411346, 9048537927331996300, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9071941407040426956, 7261294402395140987, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7277107142574108094, 5458201635471587331, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5468454098386450413, 3644981059888367720, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3650996501913057550, 1824911294286258043, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1827595957257491846, 1217071389768227176, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1218799194099142577, 811575292569458178, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 812701156896713388, 541132832659306347, 6⟩, ⟨17900173545007218688, 18082363721241329664, 63, 541872274430356363, 360791200225042500, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 361279332954185197, 240543558656772920, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 240866869461457940, 160369287233918486, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 160583899327529835, 106916635068568897, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 107059301056432165, 71279469186220564, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71374399091068152, 47520244006983148, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47583450311841484, 31680790783090114, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31722893189362837, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a4 : ACell := ⟨2582547204971429888, 2767015569298292736, [0, 1911192216178127067, 3762286770230496938, 5502195291275094671, 7094892918864265522, 8521176414548266685, 9776744748408646931, 10868297853410085628, 11809307810743031875, 12616477360357999323, 13307238159326336231, 13898223240531617361, 14404479041657251220, 14839167109045913757, 15213555099857702756, 15537158510173871940, 15817946555932986880, 16062562647462180405, 16276533732297358174, 16464457031998697406, 16630160662906580213, 16776838744245013555, 16907163477591157763, 17023377335119566586, 17127368515728933389, 17220732556413441783, 17304822604945775809, 17380790463608662295, 17449620146779096227, 17512155375020752059, 17569122158460972503, 17621147399505051502, 17668774263586800804, 17712474920235139657, 17752661139134104296, 17789693131670685082, 17823886953134133651, 17855520720484788710, 17884839852393014875, 17912061499604630367, 17937378302660072035, 17960961589025061919, 17982964101547985945, 18003522333867594911, 18022758535181287062, 18040782436036924535, 18057692738044214963, 18073578403229240803, 18088519772870478091, 18102589540811426331, 18115853602247653047, 18128371795677373602, 18140198552958199589, 18151383470126470424, 18161971809727243723, 18172004943805782815, 18181520745370971826, 18190553935013280820, 18199136388408553254, 18207297409634382300, 18215063974543853209, 18222460947861917246, 18229511277176080533, 18236236166571737786], [15871129105815146598, 15826690463151229717, 15754139449153033687, 15655516583624457821, 15533293413349849759, 15390120876420313407, 15228625545226215172, 15051271185477269877, 14860281867537606455, 14657612409609527593, 14444950054868736110, 14223733898665808337, 13995182501681377318, 13760323684002239152, 13520023139154580166, 13275010247348505153, 13025900511537410778, 12773214613166354866, 12517394364958202878, 12258815948766799105, 11997800845446682155, 11734624837435666669, 11469525419695952293, 11202707904912511523, 10934350461374642445, 10664608279764944299, 10393617029036945909, 10121495731518757463, 9848349162715381421, 9574269861226168930, 9299339817979767834, 9023631900923340607, 8747211060789670708, 8470135355107736430, 8192456820812373168, 7914222220317604291, 7635473681481952673, 7356249248301581957, 7076583356250411416, 6796507243811699406, 6516049309806632874, 6235235424537516831, 5954089201458728932, 5672632235013790396, 5390884309388575661, 5108863582194247410, 4826586746481147427, 4544069173974174460, 4261325041993012617, 3978367446162244915, 3695208500714952797, 3411859427939127350, 3128330638101141898, 2844631800998133301, 2560771910136046108, 2276759340397887298, 1992601899953763884, 1708306877067501251, 1423881082371548346, 1139330887110368754, 854662257790841382, 569880787624883154, 284991725103326556, 0], [0, 191823022145062629, 731364589648576062, 1538592303658724871, 2515614014331338060, 3567199597551236727, 4614915067408968237, 5602880949540344257, 6496985213758497023, 7280652261393977273, 7949723654683759471, 8507896807336565340, 8963251689952157251, 9325870039479882557, 9606336756102177749, 9814874115684117949, 9960895161556793498, 10052817635412123710, 10098030136782758649, 10102940751457659654, 10073065291416470058, 10013129992683916138, 9927174685566392769, 9818649253761848910, 9690500201685026329, 9545246411942014308, 9385044383634392050, 9211743829273245477, 9026934739605162922, 8831987062169179241, 8628084075875973288, 8416250435154506058, 8197375733892060099, 7972234317807027544, 7741501962001816174, 7505769931475193700, 7265556856973495646, 7021318786045617424, 6773457708249936442, 6522328802652056012, 6268246613571690898, 6011490325622360244, 5752308280235009467, 5490921852030540780, 5227528783730703146, 4962306062039908892, 4695412403485389196, 4426990408069149245, 4157168429351119876, 3886062201911469193, 3613776260755041218, 3340405181896248053, 3066034668913376170, 2790742506535574471, 2514599399199480849, 2237669709883494642, 1960012112312257720, 1681680167752932694, 1402722836041435207, 1123184929133860857, 843107514337024587, 562528273400027306, 281481822819267219, 0], [0, 0, 0, 0, 0, 330794905249719693989, 590966222217541264589, 720054372750138539200, 754492597889612339632, 729396098214420330433, 671972630229815786035, 600668394674428746060, 526759673359307871273, 456461822078324908020, 392742441218420666908, 336636503160525077279, 288112785998544242282, 246608100924071489121, 211339045638208512778, 181473870452155172565, 156220376211042743811, 134865423585006974958, 116787754784854416502, 101456931795712881692, 88425716026535714584, 77319936723067526516, 67827981992683088195, 59690955609533043666, 52693938326977738416, 46658470130128048164, 41436208200860683393, 36903643060093364808, 32957731164716119278, 29512302683435257143, 26495115138137071181, 23845439946599307188, 21512085927099349364, 19451779731567531681, 17627837217671548603, 16009071762593193175, 14568895548676000433, 13284578121197281196, 12136633277625963013, 11108310839168321984, 10185174300141919201, 9354748940329484127, 8606227881388291652, 7930225904189578187, 7318572728789428886, 6764138981056797942, 6260689301115838957, 5802758045970953705, 5385543847871682054, 5004819947880994671, 4656857760134186333, 4338361559947694683, 4046412547105658332, 3778420829429691344, 3532084113258528695, 3305352086487083288, 3096395644200061227, 2903580243028140874, 2725442783285528175, 2560671511874035015], [16044098144818322530, 16028063656703637040, 15980543109729483382, 15903184167115257262, 15798434243508847409, 15669202398637579179, 15518540934487427764, 15349404009424803104, 15164498320987334820, 14966212753146716115, 14756603355242216646, 14537411095796815541, 14310095566922654805, 14075873901849972768, 13835758895878434334, 13590593448088269342, 13341080290265425774, 13087806957150842101, 12831266416488644184, 12571873948588637784, 12309980885016540996, 12045885765993404032, 11779843400090940672, 11512072230020406359, 11242760334828948187, 10972070335378173671, 10700143417170392972, 10427102641573886667, 10153055681923681948, 9878097093401702680, 9602310203707950202, 9325768694186945516, 9048537927331996304, 8770676065695134193, 8492235018578275538, 8213261245993889544, 7933796443886147049, 7653878130202315592, 7373540147869066463, 7092813097879318557, 6811724713391159496, 6530300183870483372, 6248562436786110735, 5966532383121560588, 5684229131946943245, 5401670178454489762, 5118871569167689125, 4835848047459451965, 4552613182037199268, 4269179480654639518, 3985558490977021168, 3701760890247322470, 3417796565165831146, 3133674683197272304, 2849403756351859495, 2564991698344288569, 2280445875913592241, 1995773154983485309, 1710979942254513902, 1426072222743621800, 1141055593721705627, 855935295443717864, 570716239017529873, 285403031715945387], [105407296072661606246, 100513239003957441510, 93154064216489080272, 84258772991101393674, 74738818116890273017, 65326087472277424463, 56512958698586752868, 48569198423765729102, 41595311287551550891, 35581262808023921457, 30454913006017212968, 26115990316546478111, 22457224928193843109, 19376065644460393299, 16780255959484691840, 14589752767700178941, 12736652748657377101, 11164154073219695231, 9825145832187682610, 8680743359225713551, 7698924759452773547, 6853332176331620493, 6122252510783387434, 5487768347193376690, 4935059681454351256, 4451834183616670131, 4027864463186756811, 3654613105099310726, 3324929036987459108, 3032801542621898903, 2773160716947805881, 2541715285322249126, 2334820481103266961, 2149370124286682644, 1982708214488620054, 1832556290518303661, 1696953558479679499, 1574207387401132677, 1462852246372914747, 1361615535019037391, 1269389059932263998, 1185205149486010735, 1108216590920274522, 1037679726830039836, 972940171091764124, 913420703095262778, 858610978830327829, 808058761795391682, 761362428918515505, 718164549136885587, 678146366894285868, 641023051115291637, 606539593417179390, 574467258396995501, 544600504558909871, 516754307449173607, 490761827343942342, 466472372793079540, 443749618787560113, 422470044554105449, 402521561203443393, 383802303843490051, 366219566459075152, 349688860972928764], 614891469123651721, 20928474830109192194, 18653116149364363472, 18626645349789752416, 18626645349789752417, 16119458153303725729⟩
set_option maxRecDepth 100000 in
def SH2a_t4 : List TCell := [⟨0, 1844674407370955161, 7, 16044098144818322530, 15327578774751271005, 40⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15452945027592470772, 14041427755990772406, 41⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14123219460231528187, 12465888322330384211, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12519685133054244127, 10772662236797568361, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10809054367060104721, 9023631900923340607, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9048537927331996304, 7244434049652889701, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7261294402395140991, 5447256277625643474, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5458201635471587335, 3638553552001103229, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3644981059888367724, 1822040949998777175, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1824911294286258047, 1215223772007145062, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1217071389768227180, 810371230532493667, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 811575292569458182, 540341980228497671, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 541132832659306351, 360269107200485407, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 360791200225042504, 240197744919706640, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 240543558656772924, 160139733617870561, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 160369287233918490, 106764034684189784, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106916635068568901, 71177928126539826, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71279469186220568, 47452635499532542, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47520244006983152, 31635755863226866, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31680790783090118, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a5 : ACell := ⟨2767015569298292736, 2951483933625155584, [0, 1792907934607519673, 3536060188286860413, 5186319922904038759, 6711847923361769644, 8093855762912325329, 9325675423547172760, 10410169387235757023, 11356616418123477065, 12177879272402660880, 12888231091997658720, 13501894794475050289, 14032182087497099112, 14491068215045655822, 14889050894493337822, 15235177057981941032, 15537157501043467075, 15801518994732827985, 16033764354117106513, 16238524664079726397, 16419696286650548957, 16580560153017787595, 16723883482907755132, 16852005365139118642, 16966908149121450879, 17070276690946855448, 17163547379089503691, 17247948653462867731, 17324534493303445669, 17394212117767600101, 17457764933761153755, 17515871583877889878, 17569121793687937000, 17618029589778295781, 17663044354703420325, 17704560098957941812, 17742923260038297440, 17778439281781951008, 17811378181040444149, 17841979271332195813, 17870455182766774788, 17896995292876071961, 17921768662929246340, 17944926557960122143, 17966604615383892001, 17986924716150811367, 18005996603417206702, 18023919286338270372, 18040782260504991210, 18056666571519393533, 18071645744034660200, 18085786595123473402, 18099149947952557559, 18111791259331363340, 18123761172684684851, 18135106006304788196, 18145868185312835903, 18156086624556568508, 18165797068654051770, 18175032394531130696, 18183822881067746036, 18192196449844549180, 18200178880448967450, 18207794003344630925], [15715846786663679773, 15674119080910385308, 15605830747193051799, 15512698551582395546, 15396835139142781004, 15260549453272020133, 15106176210131726850, 14935951261931648985, 14751934177604299986, 14555970175067983491, 14349680372782054940, 14134469977097081306, 13911546303754291871, 13681941047240202817, 13446533316644982314, 13206071484123544651, 12961192899183031382, 12712441136058223061, 12460280787233918757, 12205109991573909882, 11947270958988637929, 11687058769718087657, 11424728712670983490, 11160502400089923454, 10894572864227142478, 10627108810528163159, 10358258173324610721, 10088151095114114162, 9816902429282231914, 9544613848355493457, 9271375625166497316, 8997268142221491303, 8722363174665580491, 8446724984161963512, 8170411254412954374, 7893473893677417387, 7615959725254279258, 7337911083318702299, 7059366328564709851, 6780360295702715677, 6500924682883250194, 6221088391489068445, 5940877823392110562, 5660317141657271572, 5379428499749451099, 5098232243529772517, 4816747089683530433, 4534990283683888128, 4252977739943329113, 3970724166424465786, 3688243175660840444, 3405547383866836747, 3122648499585552643, 2839557403127716267, 2556284217887879834, 2272838374481589942, 1989228668525178627, 1705463312775065152, 1421549984253350098, 1137495866908803252, 853307690295237389, 568991764691161356, 284554013034205200, 0], [0, 168813809911309036, 646054916519684097, 1367005179642030920, 2251316376969274489, 3218394064256675982, 4198902120779672602, 5140482946918450304, 6008428639745070909, 6783243259076495999, 7456976977974182166, 8029584753765449463, 8505912344920895753, 8893467238294517584, 9200902157683449493, 9437056441800420458, 9610396323226708108, 9728722375567948961, 9799046315711684732, 9827569381400756212, 9819717606691629851, 9780205743348323893, 9713112669541539743, 9621958341669580800, 9509776891916114556, 9379183254646210236, 9232432348489653868, 9071470770376737222, 8897981448449226012, 8713421928640542176, 8519057045152947434, 8315986716055842550, 8105169552897481316, 7887442901831343560, 7663539857171339654, 7434103714034385627, 7199700258543484206, 6960828233477058754, 6717928264543816047, 6471390487258326795, 6221561075996733779, 5968747844414629098, 5713225059195215558, 5455237586302705784, 5195004469859092086, 4932722027843797917, 4668566535521691517, 4402696556399784011, 4135254971230098219, 3866370747809123817, 3596160487817618450, 3324729781486147029, 3052174396285751482, 2778581321983747501, 2504029691151117337, 2228591591460287713, 1952332783787347448, 1675313338162202821, 1397588197936687988, 1119207681116770746, 840217926591200837, 560661291952291249, 280576708717491767, 0], [0, 0, 0, 0, 0, 156069465425300435786, 412806186654686130073, 562441112703439750993, 627646598892464309979, 634300251380383481057, 604829047596563818600, 555989292546815290509, 499080832143078578842, 441093896916601258803, 385973857664603155597, 335674559852475775347, 290927846996815727638, 251762899812675103505, 217837478384217019250, 188639437227819464499, 163603611076820316085, 142175715186722863955, 123844219838796138653, 108153548376810382821, 94706849381328639228, 83163309079810715403, 73232912457697639036, 64670300723741720599, 57268615596813467762, 50853775692058775685, 45279375223034300322, 40422254266252926329, 36178716198038863145, 32461333210048620376, 29196267992588376931, 26321038646087386396, 23782658756524976637, 21536091997564463385, 19542968752998529276, 17770520123224473048, 16190691832905898635, 14779406823178106942, 13515950673728543279, 12382458517772070789, 11363485879596661565, 10445648982522380571, 9617322644095879353, 8868385985271864919, 8190007909978186915, 7574465728002966415, 7014991453960538779, 6505641264982220302, 6041184378279585167, 5617008248418642786, 5229037508800758023, 4873664513465371420, 4547689690986838814, 4248270215813110712, 3972875745168769394, 3719250170791473622, 3485378501752069464, 3269458133502589294, 3069873874059207970, 2885176194905769019], [15886100580066070737, 15871129105815146602, 15826690463151229721, 15754139449153033691, 15655516583624457825, 15533293413349849763, 15390120876420313411, 15228625545226215176, 15051271185477269881, 14860281867537606459, 14657612409609527597, 14444950054868736114, 14223733898665808341, 13995182501681377322, 13760323684002239156, 13520023139154580170, 13275010247348505157, 13025900511537410782, 12773214613166354870, 12517394364958202882, 12258815948766799109, 11997800845446682159, 11734624837435666673, 11469525419695952297, 11202707904912511527, 10934350461374642449, 10664608279764944303, 10393617029036945913, 10121495731518757467, 9848349162715381425, 9574269861226168934, 9299339817979767838, 9023631900923340611, 8747211060789670712, 8470135355107736434, 8192456820812373172, 7914222220317604295, 7635473681481952677, 7356249248301581961, 7076583356250411420, 6796507243811699410, 6516049309806632878, 6235235424537516835, 5954089201458728936, 5672632235013790400, 5390884309388575665, 5108863582194247414, 4826586746481147431, 4544069173974174464, 4261325041993012621, 3978367446162244919, 3695208500714952801, 3411859427939127354, 3128330638101141902, 2844631800998133305, 2560771910136046112, 2276759340397887302, 1992601899953763888, 1708306877067501255, 1423881082371548350, 1139330887110368758, 854662257790841386, 569880787624883158, 284991725103326560], [99898324723991920311, 95797284050900790464, 89556761973430884826, 81889946382373697835, 73525943614066126956, 65083571074349658909, 57011636294868602066, 49586236615313243756, 42940955324644128965, 37107712346349784281, 32054598476197425023, 27715079863907994893, 24007966876172916883, 20849765458355594065, 18161552808921291256, 15872268236402915111, 13919831754471809317, 12251047167256511989, 10820893995283655054, 9591567995291024414, 8531471592556161344, 7614258108613125873, 6817976432887935490, 6124330773740234354, 5518053329790758316, 4986379785771644627, 4518614556119702095, 4105772350139737397, 3740283569990722626, 3415752523796979187, 3126759036920363275, 2868695572325649101, 2637633336530299622, 2430212022483647263, 2243548827754953191, 2075163202957295762, 1922914454013802146, 1784949865831706164, 1659661455588537632, 1545649819894638401, 1441693827464300302, 1346725140794698507, 1259806737519575121, 1180114753338312609, 1106923090789096657, 1039590337314938714, 977548616612829772, 920294062799991258, 867378660389487743, 818403236770733048, 773011429704712963, 730884481765043347, 691736737885321287, 655311742176484825, 621378846733281444, 589730258884718812, 560178464767810895, 532553976629146157, 506703359219675543, 482487497317397009, 459780072012958403, 438466218106797637, 418441338942704742, 399610058364449025], 614891469123651721, 21383585150430380119, 18681371050631853592, 18653116149364363471, 18653116149364363472, 15966816246232586000⟩
set_option maxRecDepth 100000 in
def SH2a_t5 : List TCell := [⟨0, 1844674407370955161, 7, 15886100580066070737, 15200842200060893814, 39⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15327578774751271009, 13956696237770659398, 41⟩, ⟨3689348814741910323, 5534023222112865484, 20, 14041427755990772410, 12409475768236596353, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12465888322330384215, 10734268678207198837, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10772662236797568365, 8997268142221491303, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 9023631900923340611, 7226550689666550846, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7244434049652889705, 5435631463817258928, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5447256277625643478, 3631720814169610863, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3638553552001103233, 1818987630236990050, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1822040949998777179, 1213258021057043526, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1215223772007145066, 809090040973103965, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 810371230532493671, 539500409713268306, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 540341980228497675, 359713506683707598, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 360269107200485411, 239829726261890998, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 240197744919706644, 159895435469214219, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 160139733617870565, 106601630490724497, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106764034684189788, 71069862644396407, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71177928126539830, 47380682466765520, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47452635499532546, 31587826817816129, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31635755863226870, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a6 : ACell := ⟨2951483933625155584, 3135952297952018432, [0, 1688353274128967179, 3335060008729793350, 4903420680656897158, 6365327254425231413, 7702882200865315761, 8908051415965238158, 9980968324258401190, 10927661901012687835, 11757826783521509728, 12482984300372031950, 13115146878969903417, 13665951547070832416, 14146164527727842970, 14565448724364727330, 14932301409485588985, 15254092622432445649, 15537156610634262287, 15786905858321889782, 16007949517958240267, 16204206227349154979, 16379006440306436169, 16535182475015821966, 16675146217083919973, 16800955311016981514, 16914369071084559284, 17016895454572478857, 17109830399530723806, 17194290714208610601, 17271241561905093489, 17341519437912357695, 17405851397326953510, 17464871169379891626, 17519132687267618070, 17569121471829327421, 17615264231390803598, 17657936976874777196, 17697471899006488767, 17734163211382821230, 17768272127777739680, 17800031112992292646, 17829647522696970553, 17857306728117968359, 17883174805310402447, 17907400855503293790, 17930119012071924199, 17951450180667960536, 17971503551570440737, 17990377917129717564, 18008162822032614720, 18024939569833813607, 18040782105623845243, 18055757791713994354, 18069928090711608466, 18083349168252827151, 18096072425885630740, 18108144973098523579, 18119610046223168685, 18130507380864990682, 18140873543602854317, 18150742227921481828, 18160144518676780842, 18169109128826825504, 18177662611674958619], [15562231673582415527, 15522906430574392355, 15458420636909236978, 15370230797889413659, 15260153565630971965, 15130206667395927241, 14982466794705334237, 14818959447992172732, 14641584586854504562, 14452074349751640757, 14251975603244859970, 14042649592345098045, 13825282087449432896, 13600899083893109269, 13370384698860214298, 13134499179760780386, 12893895848610677208, 12649136410616460223, 12400704429154288929, 12149016985023252028, 11894434650911155535, 11637269961939349224, 11377794576303658521, 11116245313172287634, 10852829238383984704, 10587727948111158543, 10321101179849909137, 10053089860590681513, 9783818684576985355, 9513398297906006409, 9241927154308533785, 8969493095572686296, 8696174700998712895, 8422042442734995534, 8147159677608072878, 7871583500907608819, 7595365483335246442, 7318552308816935326, 7041186327980028632, 6763306039700151181, 6484946511138680332, 6206139745045916196, 5926915001737280873, 5647299082010827934, 5367316576323637748, 5086990084749364175, 4806340411572330392, 4525386737813079373, 4244146774508077175, 3962636899167490263, 3680872277497392459, 3398866972186332760, 3116634040312596296, 2834185620720835492, 2551533012539330516, 2268686745857214442, 1985656645450619013, 1702451888334564046, 1419081055820768676, 1135552180678093102, 851872789920081684, 568049943681435857, 284090270590817268, 0], [0, 149698911249978650, 574695033460649343, 1221939946865785298, 2024854344508338314, 2914974834000947905, 3831250859574789751, 4725346774222874809, 5563108012121410881, 6323363951807076921, 6995407555305322962, 7576174420691191042, 8067709145897042570, 8475156325603177143, 8805299265334259992, 9065568339300149834, 9263410708302739682, 9405918727635371163, 9499633615274319519, 9550462246213780966, 9563663402805407461, 9543874092516686522, 9495156870546778953, 9421056239316991283, 9324656961785977016, 9208640219013557813, 9075335497661488508, 8926767293521227096, 8764696427776883210, 8590656171933538314, 8405983582774111844, 8211846536582434486, 8009266970832985060, 7799140822147686941, 7582255110387230711, 7359302571611009598, 7130894193899849668, 6897569963329773653, 6659808084544319291, 6418032902146086284, 6172621715637829996, 5923910651669399752, 5672199732498975609, 5417757258398136616, 5160823603755114473, 4901614511418149567, 4640323956970017237, 4377126643780127213, 4112180180532794549, 3845626985213422959, 3577595953021826833, 3308203920181838688, 3037556950966896670, 2765751471326472222, 2492875269163891781, 2219008378486749177, 1944223862246680295, 1668588506638803036, 1392163437886545167, 1115004671047930162, 837163599105307561, 558687429508981250, 279619574408478388, 0], [0, 0, 0, 0, 0, 25667111192127326041, 269737105835018158222, 427993382798415380123, 513251772552756148608, 543721528223954175304, 537117592438595545386, 507924675681334225405, 466760411793210552732, 420792375065169187423, 374513672954658499132, 330517744134306812026, 290132358801305338019, 253887006637795808421, 221835276535952714192, 193766634382524632664, 169339943583655353904, 148164290687965865571, 129845610715064202109, 114011793062690501775, 100324649694935209467, 88484134287957346710, 78228196319628070866, 69330347325527444263, 61596182323517389829, 54859576291699356200, 48978953198977757114, 43833830195767414139, 39321724560874518883, 35355445374806350430, 31860756350000202679, 28774378706482830083, 26042295943154087714, 23618321226768135469, 21462890126304752945, 19542044912580133462, 17826580670108266908, 16291327502803530688, 14914546884208930586, 13677423583602904550, 12563637554360348232, 11559002709842134941, 10651161667838759578, 9829327360023148219, 9084063922961958809, 8407100555032609935, 7791173078201281101, 7229888819456598143, 6717611153434356105, 6249360650620043433, 5820730275683569932, 5427812495694943132, 5067136502907624160, 4735614043664178630, 4430492583843221268, 4149314740430485876, 3889883075102572617, 3650229484796511000, 3428588540746022048, 3223374225224285143], [15729887117006698009, 15715846786663679777, 15674119080910385312, 15605830747193051803, 15512698551582395550, 15396835139142781008, 15260549453272020137, 15106176210131726854, 14935951261931648989, 14751934177604299990, 14555970175067983495, 14349680372782054944, 14134469977097081310, 13911546303754291875, 13681941047240202821, 13446533316644982318, 13206071484123544655, 12961192899183031386, 12712441136058223065, 12460280787233918761, 12205109991573909886, 11947270958988637933, 11687058769718087661, 11424728712670983494, 11160502400089923458, 10894572864227142482, 10627108810528163163, 10358258173324610725, 10088151095114114166, 9816902429282231918, 9544613848355493461, 9271375625166497320, 8997268142221491307, 8722363174665580495, 8446724984161963516, 8170411254412954378, 7893473893677417391, 7615959725254279262, 7337911083318702303, 7059366328564709855, 6780360295702715681, 6500924682883250198, 6221088391489068449, 5940877823392110566, 5660317141657271576, 5379428499749451103, 5098232243529772521, 4816747089683530437, 4534990283683888132, 4252977739943329117, 3970724166424465790, 3688243175660840448, 3405547383866836751, 3122648499585552647, 2839557403127716271, 2556284217887879838, 2272838374481589946, 1989228668525178631, 1705463312775065156, 1421549984253350102, 1137495866908803256, 853307690295237393, 568991764691161360, 284554013034205204], [94914344348581033987, 91445607644643932769, 86114359945419396304, 79473824787265085343, 72109358972967549007, 64541086619889721452, 57169683884760824754, 50263608812871690742, 43973954653635368755, 38361638801633867871, 33425914623119808389, 29128476510077745267, 25411361624702837581, 22209019117284158620, 19455766463739490307, 17089960865696381183, 15056004809888918338, 13305016611380142497, 11794735176537602856, 10489026366332100606, 9357216021955770800, 8373380223380832633, 7515663430708762970, 6765658670529543267, 6107862629594038943, 5529206720340463314, 5018659143936491584, 4566890313442570755, 4165993236206824614, 3809250698876251412, 3490941825922030261, 3206181494713640288, 2950787024526108848, 2721167431375199376, 2514231319367643052, 2327310152029576079, 2158094216934015754, 2004579073325986013, 1865020667155193595, 1737897623027153553, 1621879489309905174, 1515799930944179648, 1418634042960829060, 1329479103523237007, 1247538204479775560, 1172106294869889835, 1102558252617974427, 1038338665064673748, 978953052701386652, 923960314661387984, 872966210939801509, 825617726390918744, 781598186441451894, 740623015100543611, 702436043003891406, 666806287520071352, 633525138876999766, 602403896247429895, 573271606101169849, 545973162164060127, 520367632245885271, 496326782197281278, 473733771482521802, 452481998437257221], 614891469123651721, 21820106291094876994, 18711401971417561540, 18681371050631853591, 18681371050631853592, 15816080438082503060⟩
set_option maxRecDepth 100000 in
def SH2a_t6 : List TCell := [⟨0, 1844674407370955161, 7, 15729887117006698009, 15073130337215418898, 38⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15200842200060893818, 13869347501270815705, 40⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13956696237770659402, 12350615083153263880, 37⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12409475768236596357, 10693960015133705837, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10734268678207198841, 8969493095572686296, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8997268142221491307, 7207670015805574495, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7226550689666550850, 5423341292511463463, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5435631463817258932, 3624490039400752632, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3631720814169610867, 1815754188009234924, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1818987630236990054, 1211175909489550765, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1213258021057043530, 807732853250975569, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 809090040973103969, 538608852130508928, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 539500409713268310, 359124876672748036, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 359713506683707602, 239439817303338770, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 239829726261891002, 159636600767592214, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 159895435469214223, 106429560365909019, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106601630490724501, 70955364316365710, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 71069862644396411, 47304445808336475, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47380682466765524, 31537044180035197, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31587826817816133, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2a_a7 : ACell := ⟨3135952297952018432, 3228180212899171533, [0, 1640504699794715135, 3242764918662027235, 4772838346762171825, 6204311438098561526, 7519830723809754396, 8710947542797558192, 9776754805576004674, 10721952205401385907, 11554876465153423658, 12285822445495180287, 12925781420966897419, 13485589437013291038, 13975413620964854802, 14404487082937852852, 14781011187992494059, 15112161574828304143, 15404152567446977929, 15662329873904336277, 15891272816220600517, 16094895178996429510, 16276538888567251425, 16439057921430367605, 16584891723794000519, 16716128467403175602, 16834558989569929068, 16941722477931762432, 17038944996836510616, 17127371895165112541, 17207995034434342066, 17281675659801950395, 17349163620850681546, 17411113541716069630, 17468098444670600645, 17520621248557946099, 17569124493007007043, 17613998580021304200, 17655588774967041259, 17694201167783684826, 17730107761115945198, 17763550823858109427, 17794746625308363282, 17823888645900396549, 17851150344597984538, 17876687549911706860, 17900640530635057672, 17923135793396427125, 17944287646652724820, 17964199564538564845, 17982965378809936903, 18000670322801450261, 18017391947702790122, 18033200928431074983, 18048161773831367193, 18062333453795554109, 18075769954082646002, 18088520768095589237, 18100631333575051992, 18112143421071341915, 18123095480120215203, 18133522948250737062, 18143458527271852857, 18152932430700845165, 18161972605696288097], [15486057610951505904, 15447833684486464951, 15385098524427677596, 15299197638933984750, 15191819289452379207, 15064852179032299903, 14920255806062283173, 14759957392484927207, 14585779886493383083, 14399398752057762737, 14202321791746107323, 13995885414331277054, 13781261455410252676, 13559469967479485282, 13331394749400013308, 13097799521859896700, 12859343504390861378, 12616595734067151021, 12370047842757824109, 12120125237505405679, 11867196756072700486, 11611582933173409288, 11353563037478177969, 11093381041702656468, 10831250678400404012, 10567359718871882491, 10301873595580090381, 10034938471687145378, 9766683845833264591, 9497224766510881653, 9226663718444622222, 8955092233195295913, 8682592267600028891, 8409237386446631882, 8135093779761840622, 7860221140086963152, 7584673420957365188, 7308499494352508121, 7031743722020404411, 6754446453203074239, 6476644459313455325, 6198371314469286252, 5919657729418016813, 5640531845241256403, 5361019492268560333, 5081144418826345015, 4800928493772008168, 4520391886194191628, 4239553225179684575, 3958429742140990127, 3677037397853907181, 3395390996061558743, 3113504285251801683, 2831390050001972953, 2549060193102720882, 2266525809516453787, 1983797253091718929, 1700884196839263448, 1417795687475826403, 1134540194855516587, 851125656833966196, 567559520045646941, 283848777018382990, 0], [0, 141334097764996267, 543326728839753287, 1157723914920591652, 1923709524089478834, 2778077940840082616, 3663582333147376725, 4533960973172993725, 5355631989305454702, 6106954394921464678, 6776175450692300581, 7358973895254708217, 7856160490120884233, 8271792821905869571, 8611761238679192350, 8882798945435700362, 9091830657134531521, 9245571423030730442, 9350300116349139434, 9411749228669084247, 9435068646866325359, 9424834099078463601, 9385080704178537424, 9319348999710012381, 9230735586610476472, 9121943704497566654, 8995331114377388376, 8852953971871076973, 8696606176991302620, 8527854161336498497, 8348067338611560692, 8158444578087551591, 7960037114212083798, 7753768312042112147, 7540450688374004639, 7320800555377293933, 7095450615080972356, 6864960793838513299, 6629827568480982999, 6390492001556136575, 6147346672375157744, 5900741663627136088, 5650989739903892076, 5398370834307601291, 5143135942042729738, 4885510505166334828, 4625697360147661706, 4363879309258794348, 4100221367806226073, 3834872731576304429, 3567968502396029495, 3299631204225006585, 3029972117541461954, 2759092455835383544, 2487084404665396328, 2214032040880456128, 1940012147174982892, 1665094935071143282, 1389344687649534462, 1112820331833174633, 835575948730481992, 557661229428000644, 279121882665358323, 0], [0, 0, 0, 0, 0, 0, 147490522251338252064, 297646967345176545503, 389454464703007881867, 434420870057092308009, 445286007379148467022, 433432143871676416546, 407859023885160003561, 375103269373788462994, 339598066404102660837, 304160732725380769293, 270451986032652495186, 239348282950806900053, 211219031482922857718, 186121604916477607150, 163932817492680646472, 144434423050862717823, 127366791303393190425, 112461278701233904537, 99458724486676522627, 88119143814454433802, 78225991405909898849, 69587192090010820361, 62034340241063446721, 55420944753487098418, 49620254424952277430, 44522979621402060034, 40035087923387915466, 36075765809218095362, 32575586533401441311, 29474893889102960535, 26722394500332625022, 24273942524023847861, 22091496869241251942, 20142230185786623622, 18397769642713969727, 16833551113312575132, 15428270328841131719, 14163416580362792392, 13022876482479135747, 11992597086851598427, 11060299215083793310, 10215233264265804918, 9447970933268124367, 8750227340004724481, 8114708868555334901, 7534982819826420168, 7005365558929222441, 6520826373584773758, 6076904695625108832, 5669638705092745648, 5295503644751918728, 4951358431551140173, 4634399368779350908, 4342119945120111559, 4072275860217072837, 3822854545476134819, 3592048557617394869, 3378232314266772362], [15575449673465543109, 15562231673582415531, 15522906430574392359, 15458420636909236982, 15370230797889413663, 15260153565630971969, 15130206667395927245, 14982466794705334241, 14818959447992172736, 14641584586854504566, 14452074349751640761, 14251975603244859974, 14042649592345098049, 13825282087449432900, 13600899083893109273, 13370384698860214302, 13134499179760780390, 12893895848610677212, 12649136410616460227, 12400704429154288933, 12149016985023252032, 11894434650911155539, 11637269961939349228, 11377794576303658525, 11116245313172287638, 10852829238383984708, 10587727948111158547, 10321101179849909141, 10053089860590681517, 9783818684576985359, 9513398297906006413, 9241927154308533789, 8969493095572686300, 8696174700998712899, 8422042442734995538, 8147159677608072882, 7871583500907608823, 7595365483335246446, 7318552308816935330, 7041186327980028636, 6763306039700151185, 6484946511138680336, 6206139745045916200, 5926915001737280877, 5647299082010827938, 5367316576323637752, 5086990084749364179, 4806340411572330396, 4525386737813079377, 4244146774508077179, 3962636899167490267, 3680872277497392463, 3398866972186332764, 3116634040312596300, 2834185620720835496, 2551533012539330520, 2268686745857214446, 1985656645450619017, 1702451888334564050, 1419081055820768680, 1135552180678093106, 851872789920081688, 568049943681435861, 284090270590817272], [98295212167539644867, 94897842480109721201, 89653312298713789796, 83080810309269664166, 75738048037131017185, 68130624820525068198, 60658264174243632881, 53598368174747912377, 47115989853027477233, 41286933857846061661, 36123705664570063161, 31598465335297950297, 27660745547548310117, 24249858905965534509, 21302893082439050000, 18759434590043535942, 16564052473131593843, 14667345167812748465, 13026123022845487428, 11603109707514628855, 10366406239641285140, 9288865237605148564, 8347459895766484269, 7522692381478983393, 6798062185796776793, 6159600898499204163, 5595472145645971398, 5095631542877110758, 4651539895391859556, 4255922528662986780, 3902567961776662028, 3586159781814074819, 3302136338745457591, 3046573644197611755, 2816087567629571392, 2607752055384629973, 2419030645199917415, 2247719013966203803, 2091896687305748937, 1949886365061364334, 1820219586430481070, 1701607680992865293, 1592917135076177592, 1493148653532560381, 1401419320789404062, 1316947366781886553, 1239039127048646611, 1167077855149961624, 1100514102336459539, 1038857426252919980, 981669229199964263, 928556558559511265, 879166728610754038, 833182645094969863, 790318732323568175, 750317378012757076, 712945823900190494, 677993440987973655, 645269337318340859, 614600253815459312, 585828710159613090, 558811368096654667, 533417584189702408, 509528127926963398], 614891469123651721, 22031951637263493231, 18727079708483439996, 18711401971417561539, 18711401971417561540, 15667256419657769970⟩
set_option maxRecDepth 100000 in
def SH2a_t7 : List TCell := [⟨0, 1844674407370955161, 7, 15575449673465543109, 15009019575004810377, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15073130337215418902, 13824790226640157518, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13869347501270815709, 12320320737690313446, 34⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12350615083153263884, 10673116324266704272, 31⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10693960015133705841, 8955092233195295913, 26⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8969493095572686300, 7197864662414970234, 23⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7207670015805574499, 5416951712171248724, 19⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5423341292511463467, 3620727987556432627, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3624490039400752636, 1814070966898934568, 11⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1815754188009234928, 1210091871229354379, 8⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1211175909489550769, 807026177181835829, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 807732853250975573, 538144598688528226, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 538608852130508932, 358818352704055074, 6⟩, ⟨18082363721241329664, 18203823472226861056, 64, 359124876672748040, 239236770624211402, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 239439817303338774, 159501809372027106, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 159636600767592218, 106339951752067434, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106429560365909023, 70895736831743217, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70955364316365714, 47264743731364242, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47304445808336479, 31510597815483900, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31537044180035201, 0, 6⟩]
def SH2a_L : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0), (SH2a_a1, SH2a_t1), (SH2a_a2, SH2a_t2), (SH2a_a3, SH2a_t3), (SH2a_a4, SH2a_t4), (SH2a_a5, SH2a_t5), (SH2a_a6, SH2a_t6), (SH2a_a7, SH2a_t7)]

set_option maxRecDepth 100000 in
theorem SH2a_pre0 : cellPre SH2a_a0 SH2a_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre1 : cellPre SH2a_a1 SH2a_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre2 : cellPre SH2a_a2 SH2a_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre3 : cellPre SH2a_a3 SH2a_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre4 : cellPre SH2a_a4 SH2a_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre5 : cellPre SH2a_a5 SH2a_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre6 : cellPre SH2a_a6 SH2a_t6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_pre7 : cellPre SH2a_a7 SH2a_t7 = true := by decide +kernel
def SH2a_S0_0 : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0)]
def SH2a_S0_1 : List (ACell × List TCell) := [(SH2a_a1, SH2a_t1)]
def SH2a_S0_2 : List (ACell × List TCell) := [(SH2a_a2, SH2a_t2)]
def SH2a_S0_3 : List (ACell × List TCell) := [(SH2a_a3, SH2a_t3)]
def SH2a_S0_4 : List (ACell × List TCell) := [(SH2a_a4, SH2a_t4)]
def SH2a_S0_5 : List (ACell × List TCell) := [(SH2a_a5, SH2a_t5)]
def SH2a_S0_6 : List (ACell × List TCell) := [(SH2a_a6, SH2a_t6)]
def SH2a_S0_7 : List (ACell × List TCell) := [(SH2a_a7, SH2a_t7)]
theorem SH2a_split0 : SH2a_L = SH2a_S0_0 ++ SH2a_S0_1 ++ SH2a_S0_2 ++ SH2a_S0_3 ++ SH2a_S0_4 ++ SH2a_S0_5 ++ SH2a_S0_6 ++ SH2a_S0_7 := rfl
set_option maxRecDepth 100000 in
theorem SH2a_c0_0 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_1 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_2 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_3 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_4 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_4) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_5 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_5) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_6 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_6) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c0_7 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S0_7) zc zs 10 0 c s) = true := by decide +kernel
def SH2a_S10_0 : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0), (SH2a_a1, SH2a_t1), (SH2a_a2, SH2a_t2)]
def SH2a_S10_1 : List (ACell × List TCell) := [(SH2a_a3, SH2a_t3), (SH2a_a4, SH2a_t4), (SH2a_a5, SH2a_t5)]
def SH2a_S10_2 : List (ACell × List TCell) := [(SH2a_a6, SH2a_t6), (SH2a_a7, SH2a_t7)]
theorem SH2a_split10 : SH2a_L = SH2a_S10_0 ++ SH2a_S10_1 ++ SH2a_S10_2 := rfl
set_option maxRecDepth 100000 in
theorem SH2a_c10_0 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c10_1 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S10_1) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c10_2 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S10_2) zc zs 10 10 c s) = true := by decide +kernel
def SH2a_S20_0 : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0), (SH2a_a1, SH2a_t1), (SH2a_a2, SH2a_t2), (SH2a_a3, SH2a_t3), (SH2a_a4, SH2a_t4)]
def SH2a_S20_1 : List (ACell × List TCell) := [(SH2a_a5, SH2a_t5), (SH2a_a6, SH2a_t6), (SH2a_a7, SH2a_t7)]
theorem SH2a_split20 : SH2a_L = SH2a_S20_0 ++ SH2a_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH2a_c20_0 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_c20_1 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH2a_S30_0 : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0), (SH2a_a1, SH2a_t1), (SH2a_a2, SH2a_t2), (SH2a_a3, SH2a_t3), (SH2a_a4, SH2a_t4), (SH2a_a5, SH2a_t5), (SH2a_a6, SH2a_t6), (SH2a_a7, SH2a_t7)]
theorem SH2a_split30 : SH2a_L = SH2a_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH2a_c30_0 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S30_0) zc zs 10 30 c s) = true := by decide +kernel
def SH2a_S40_0 : List (ACell × List TCell) := [(SH2a_a0, SH2a_t0), (SH2a_a1, SH2a_t1), (SH2a_a2, SH2a_t2), (SH2a_a3, SH2a_t3), (SH2a_a4, SH2a_t4), (SH2a_a5, SH2a_t5), (SH2a_a6, SH2a_t6), (SH2a_a7, SH2a_t7)]
theorem SH2a_split40 : SH2a_L = SH2a_S40_0 := rfl
set_option maxRecDepth 100000 in
theorem SH2a_c40_0 : (match rot SH2a_z0c SH2a_z0s SH2a_z0c SH2a_z0s, zpow SH2a_z0c SH2a_z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2a_S40_0) zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_gm : (SH2a_L.all fun x => x.2.all fun t => decide (t.G ≤ 50)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2a_cov : aCover 1844674407370955161 3228180212899171533 SH2a_L = true := by decide +kernel

theorem SH2a_preAll : ∀ x ∈ SH2a_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH2a_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH2a_pre0
  · exact SH2a_pre1
  · exact SH2a_pre2
  · exact SH2a_pre3
  · exact SH2a_pre4
  · exact SH2a_pre5
  · exact SH2a_pre6
  · exact SH2a_pre7

theorem SH2a_gmAll : ∀ x ∈ SH2a_L, ∀ t ∈ x.2, t.G ≤ 50 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH2a_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH2a_cenAll : ∀ x ∈ SH2a_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 50 := SH2a_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) by omega) with h | h | h | h | h
  · rw [SH2a_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_0 10 0 SH2a_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_1 10 0 SH2a_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_2 10 0 SH2a_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_3 10 0 SH2a_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_4 10 0 SH2a_c0_4 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_5 10 0 SH2a_c0_5 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_6 10 0 SH2a_c0_6 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S0_7 10 0 SH2a_c0_7 x hx t ht g (by omega) (by omega) hg
  · rw [SH2a_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S10_0 10 10 SH2a_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S10_1 10 10 SH2a_c10_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S10_2 10 10 SH2a_c10_2 x hx t ht g (by omega) (by omega) hg
  · rw [SH2a_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S20_0 10 20 SH2a_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S20_1 10 20 SH2a_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH2a_split30] at hx
    exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S30_0 10 30 SH2a_c30_0 x hx t ht g (by omega) (by omega) hg
  · rw [SH2a_split40] at hx
    exact slice_range_sound SH2a_z0c SH2a_z0s SH2a_base_cos SH2a_base_sin SH2a_S40_0 10 40 SH2a_c40_0 x hx t ht g (by omega) (by omega) hg

theorem SH2a_cover : WDB234SI.CellsCover (1 / 10) (7 / 40) :=
  cover_of_kernel2 SH2a_L 1844674407370955161 3228180212899171533 (1 / 10) (7 / 40) (by norm_num [vz, D]) (by norm_num [vz, D]) SH2a_preAll SH2a_cenAll SH2a_cov

end WDG234SK

namespace WDG234SK
open WDJ234 WDG234HQ

def SH2b_z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def SH2b_z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma SH2b_base_sin : (SH2b_z0s).mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz (SH2b_z0s).lo) (vz (SH2b_z0s).hi) (by norm_num) (by norm_num)
    (by simp only [SH2b_z0s, vz, D]; norm_num) (by simp only [SH2b_z0s, vz, D]; norm_num)
  exact h
lemma SH2b_base_cos : (SH2b_z0c).mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz (SH2b_z0c).lo) (vz (SH2b_z0c).hi) _ _ hs (by norm_num)
    (by simp only [SH2b_z0c, vz, D]; norm_num) (by simp only [SH2b_z0c, vz, D]; norm_num)
  exact h

set_option maxRecDepth 100000 in
def SH2b_a0 : ACell := ⟨3228180212899171532, 3412647697616732160, [0, 1552474641507735499, 3072477903382380406, 4530827411305541138, 5904174893065870384, 7176350294767671284, 8338458344401234005, 9388013815093356748, 10327546292236115554, 11163074000257978897, 11902720512825095333, 12555609212989494375, 13131064415322941223, 13638086568137648529, 14085043813601132646, 14479519741029113769, 14828265722706056369, 15137218190971457606, 15411552643294600922, 15655755480705182364, 15873701720497146769, 16068731472650698128, 16243721296980351709, 16401148614511456641, 16543148598510000671, 16671563690968471389, 16787986271443596778, 16893795177045923021, 16990186820422401574, 17078201631208129035, 17158746489483102729, 17232613747642559160, 17300497361590493721, 17363006579758499967, 17420677572335375995, 17473983324532977590, 17523342066876807548, 17569124471975071540, 17611659810288011954, 17651241226292221461, 17688130270316219761, 17722560799471875200, 17754742342856930894, 17784863010977207066, 17813092016635729226, 17839581863938614218, 17864470253219800437, 17887881742292653344, 17909929198249809874, 17930715068848944731, 17950332498172114643, 17968866307589816279, 17986393859981929419, 18002985822570367975, 18018706841523103089, 18033616139630453472, 18047768046777586918, 18061212471596731999, 18073995321540985880, 18086158877647452816, 18097742129424596336, 18108781074585282700, 18119308987734747906, 18129356661596308232], [15334960334777590448, 15298765472461237026, 15239267552712634697, 15157621107865305219, 15055290308516226949, 14933934552280088118, 14795300569489229666, 14641132759231341447, 14473106798793999059, 14292786245000622569, 14101598675522287138, 13900826695862950723, 13691609221703966209, 13474949190339129826, 13251724796939665763, 13022702233020643213, 12788548618533903779, 12549844346978035557, 12307094427817801283, 12060738648564863198, 11811160525428630480, 11558695095531292863, 11303635647023111585, 11046239501343916752, 10786732964676702336, 10525315560039286987, 10262163641676268612, 9997433481999579965, 9731263909759060102, 9463778567203220891, 9195087844097521984, 8925290537739220269, 8654475280541029287, 8382721770273872756, 8110101832551880056, 7836680340490039905, 7562516012548691537, 7287662106290435212, 7012167023017102657, 6736074835942707901, 6459425752620426554, 6182256520716258273, 5904600784857465158, 5626489401136908174, 5347950714888951633, 5069010806538647839, 4789693709638494010, 4510021604625441382, 4230014991337813195, 3949692842913046966, 3669072743330820655, 3388171010562250509, 3107002807026209269, 2825582238831521918, 2543922445093098073, 2262035678446139024, 1979933377741374786, 1697626233782450332, 1415124248861236143, 1132436790755580345, 849572641774815973, 566540043369468103, 283346736761614252, 0], [0, 126572985234063040, 487761676745788297, 1043293718376376048, 1742090620342416147, 2530087588010479892, 3356964018249262575, 4180572607295229192, 4968866100744197963, 5699826953890801095, 6360168847020775822, 6943512588970089793, 7448526088389247094, 7877296517105182930, 8234036504862640407, 8524125901016968757, 8753442462898060847, 8927919735195614056, 9053272767573867596, 9134841986256260870, 9177516832452572395, 9185711060101019652, 9163369919531522222, 9113995768048192115, 9040683221228577112, 8946158162513994204, 8832817114625841806, 8702764933381300207, 8557849733517869217, 8399694558635579810, 8229725677772817775, 8049197608771332068, 7859215087493250992, 7660752258402612267, 7454669380044159753, 7241727334244746689, 7022600210534117258, 6797886213717751389, 6568117116671392152, 6333766454607122637, 6095256632602358928, 5852965095756409749, 5607229691214717623, 5358353333509483749, 5106608069101795853, 4852238622498408506, 4595465494649316723, 4336487674297488531, 4075485014344771604, 3812620317928595599, 3548041172601865927, 3281881565622140197, 3014263308753526122, 2745297297051108474, 2475084622734413149, 2203717562378892664, 1931280453190477581, 1657850472016400834, 1383498328933496824, 1108288885698616179, 832281708007008776, 555531559351549176, 278088843281388983, 0], [0, 0, 0, 0, 0, 0, 108549641113697669321, 265636751993464628720, 366317447500152098634, 420316330713044989689, 439231492827907626852, 433905314200554378604, 413227972842819939911, 383875795330400463647, 350532619850774862065, 316290213142040355329, 283061417188040889122, 251933448383139395982, 223441538273924011683, 197767950458100931225, 174880332521246224509, 154624474817133457763, 136784492950654507201, 121120560722397967420, 107391606365979971287, 95368185458229561311, 84839093245894885345, 75614097121614396569, 67524349760218606047, 60421487045408094829, 54176044122125718806, 48675579475970534141, 43822739355248257204, 39533394330897646919, 35734916760326144068, 32364629258387253737, 29368431278073692914, 26699597844885692016, 24317737644397187058, 22187894623041877220, 20279776484926577514, 18567093975790297457, 17026996029493200851, 15639587339680455956, 14387516487778952783, 13255624282144432562, 12230643375528114320, 11300941499112608972, 10456301772915378754, 9687734528462589856, 8987315920902200690, 8348049327705720802, 7763746144181184145, 7228923106179331077, 6738713710592211662, 6288791676178340856, 5875304701168316308, 5494817038920916939, 5144259636267469443, 4820886767628764776, 4522238257048614442, 4246106514635498142, 3990507727474915192, 3753656641178064157], [15498899495584268464, 15486057610951505908, 15447833684486464955, 15385098524427677600, 15299197638933984754, 15191819289452379211, 15064852179032299907, 14920255806062283177, 14759957392484927211, 14585779886493383087, 14399398752057762741, 14202321791746107326, 13995885414331277057, 13781261455410252679, 13559469967479485286, 13331394749400013311, 13097799521859896704, 12859343504390861382, 12616595734067151024, 12370047842757824112, 12120125237505405683, 11867196756072700490, 11611582933173409291, 11353563037478177972, 11093381041702656472, 10831250678400404015, 10567359718871882494, 10301873595580090384, 10034938471687145382, 9766683845833264594, 9497224766510881656, 9226663718444622225, 8955092233195295917, 8682592267600028894, 8409237386446631885, 8135093779761840625, 7860221140086963155, 7584673420957365191, 7308499494352508124, 7031743722020404414, 6754446453203074242, 6476644459313455329, 6198371314469286255, 5919657729418016816, 5640531845241256406, 5361019492268560337, 5081144418826345018, 4800928493772008172, 4520391886194191631, 4239553225179684578, 3958429742140990130, 3677037397853907184, 3395390996061558746, 3113504285251801687, 2831390050001972956, 2549060193102720885, 2266525809516453791, 1983797253091718932, 1700884196839263452, 1417795687475826406, 1134540194855516590, 851125656833966199, 567559520045646944, 283848777018382994], [88277519088315205282, 85536778938678370225, 81272827291110175279, 75870726259249572990, 69755338385687055494, 63325716715125463164, 56911969402614764095, 50757247679486575706, 45019478212916994087, 39784626253493742858, 35084225116995462050, 30912393390146251244, 27239983856180569010, 24025203452086037536, 21220971848101383195, 18779659182890039406, 16655896871399875471, 14808062587427848418, 13198903708352274711, 11795632496683326398, 10569719688386132312, 9496533840740604221, 8554918133202625213, 7726758909897050917, 6996576000869358606, 6351149658771611721, 5779189764693114140, 5271047661969341622, 4818468128223929195, 4414377643710796218, 4052704646475922412, 3728227496203945889, 3436446160913077942, 3173474050894221154, 2935946869377815311, 2720945783471358344, 2525932618679936692, 2348695135948633268, 2187300759462524660, 2040057388362623740, 1905480150062974576, 1782263141745640821, 1669255364711004192, 1565440188131036642, 1469917788498051839, 1381890102272843985, 1300647904998213740, 1225559693070355613, 1156062096646161373, 1091651595640118864, 1031877346950614459, 976334961210718261, 924661092522667651, 876528725666061778, 831643062874490775, 789737927037005961, 750572610580290523, 713929109721322456, 679609692576331799, 647434757040753691, 617240940640804221, 588879449886012055, 562214581177691787, 537122409179089482], 614891469123651721, 22443858984700145666, 18759758293458560615, 18727079708483439994, 18727079708483439995, 15593606934404679279⟩
set_option maxRecDepth 100000 in
def SH2b_t0 : List TCell := [⟨0, 1844674407370955161, 7, 15498899495584268464, 14880455781761623151, 37⟩, ⟨1844674407370955161, 3689348814741910323, 13, 15009019575004810381, 13734078340965930833, 39⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13824790226640157521, 12258098710634091889, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12320320737690313449, 10630100058612587881, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10673116324266704275, 8925290537739220269, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8955092233195295917, 7177538454430006333, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7197864662414970237, 5403691353700111271, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5416951712171248727, 3612914426254759545, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3620727987556432631, 1810573017640464866, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1814070966898934571, 1207838748531213540, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1210091871229354382, 805557242289223324, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 807026177181835832, 537179517406443308, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 538144598688528229, 358181131288102503, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 358818352704055078, 238814653458832051, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 239236770624211405, 159221584517454586, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 159501809372027109, 106153657651266376, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106339951752067437, 70771771840842851, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70895736831743220, 47182203072965722, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47264743731364246, 31455615616746289, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31510597815483903, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2b_a1 : ACell := ⟨3412647697616732160, 3597116061943595008, [0, 1473381720724202242, 2918963249432622220, 4311492430134807491, 5630289541184965523, 6860408757319781376, 7992869802250441987, 9024128985140906309, 9955080805604736313, 10789884463974219650, 11534837762206163004, 12197426597937642776, 12785597316978474758, 13307245572371240753, 13769887955794392295, 14180474055873981566, 14545298760693597862, 14869981536919368728, 15159487418327424131, 15418171690945031458, 15649836095774664193, 15857788722963931102, 16044902849623453840, 16213672058566676984, 16366260333260584890, 16504546673325505229, 16630164280018648262, 16744534640892368658, 16848896979420917606, 16944333584169157995, 17031791529368323567, 17112101267863791946, 17185992532862594976, 17254107935544232004, 17317014596513662401, 17375214103035350375, 17429151042311265658, 17479220324206643427, 17525773474740521420, 17569124054032722907, 17609552328799349829, 17647309309438618325, 17682620244778820817, 17715687653233651076, 17746693957034504776, 17775803776039701619, 17803165929058445952, 17828915183417427994, 17853173787423531427, 17876052815254208200, 17897653349483898412, 17918067522801457129, 17937379437381982464, 17955665977756506779, 17972997530799342965, 17989438624562503688, 18005048496076915781, 18019881596867141538, 18033988043753182115, 18047414021508843683, 18060202143085241681, 18072391772368598226, 18084019313805306203, 18095118472678930315], [15185545607435959844, 15151176887120375072, 15094605132804976330, 15016827785353564163, 14919121500470755251, 14802949601530697957, 14669872186060676121, 14521468570414495756, 14359277049955686766, 14184752853033246636, 13999242426844347128, 13803970853604421788, 13600038913152169599, 13388426651231647319, 13170000925988066724, 12945525059486489935, 12715669298173055056, 12481021243368235510, 12242095749394504514, 11999344020829283704, 11753161794836098285, 11503896591280870361, 11251854070124481543, 10997303565786584589, 10740482881385447781, 10481602428571554376, 10220848795482246041, 9958387818988881710, 9694367229661900112, 9428918929810774500, 9162160957173804989, 8894199179654630755, 8625128760066552063, 8355035424183955402, 8083996560483989435, 7812082175731819731, 7539355726946722809, 7265874847208578358, 6991691980152606201, 6716854935788068459, 6441407378404921847, 6165389255749296607, 5888837177309533339, 5611784748421150387, 5334262865939128918, 5056299980411899946, 4777922329000327585, 4499154142797417755, 4220017831704169765, 3940534149590283016, 3660722342103889714, 3380600279182510053, 3100184574049965805, 2819490690254278891, 2538533038103938233, 2257325061689556778, 1975879317530829189, 1694207545761437370, 1412320734654260532, 1130229179193495626, 847942534317019755, 565469863379777071, 282819682325659078, 0], [0, 114004645404812263, 440237864154924118, 944728049000403959, 1584213733111623243, 2312215362630447509, 3084470610848149198, 3862770614867297078, 4616922368315945883, 5325098581047843355, 5973091315299148687, 6552998578057661445, 7061753014376050166, 7499747652612760209, 7869682232536635263, 8175664102801111213, 8422547203694196121, 8615470382215670890, 8759551113114825599, 8859694259449462382, 8920482508641424324, 8946122662833025632, 8940428697261194688, 8906827966913717663, 8848381126234292041, 8767809403564218490, 8667525067691842227, 8549662453226610596, 8416107954223887567, 8268528091756707964, 8108395215678738006, 7937010689570977881, 7755525584675904555, 7564959011072030214, 7366214268279783854, 7160093020480856303, 6947307705368787585, 6728492378142601956, 6504212178409131782, 6274971591041831844, 6041221654396106259, 5803366251932718089, 5561767606949660507, 5316751085124936954, 5068609396068707909, 4817606273082479161, 4563979699758275870, 4307944742814040767, 4049696042526460173, 3789410005158299417, 3527246735757206225, 3263351744508319251, 2997857455346038115, 2730884541674502032, 2462543110726482413, 2192933755231952817, 1922148488605738362, 1650271577742304331, 1377380285676613083, 1103545534791547998, 828832499889071265, 553301139263556618, 277006670895525771, 0], [0, 0, 0, 0, 0, 0, 29326160483733156015, 180104788097399659857, 284261239697441448730, 347603707439837652877, 378478662039603611750, 385476652045871709025, 376165725516614657231, 356598350332072957069, 331287328136857639232, 303409654228014585935, 275084753567833869831, 247645286088751296552, 221865755441592926237, 198140439720225563366, 176614621594955684078, 157277616622186427973, 140026633823935810578, 124709356388270461604, 111151499901865295438, 99174037119042176032, 88603472519318573209, 79277542218777339176, 71047972440871748188, 63781399652853178122, 57359185338744188703, 51676604343277629463, 46641713817933974961, 42174094940146284782, 38203583782242598768, 34669058363352493428, 31517317307055545762, 28702065693118714317, 26183011600247083116, 23925069779192685162, 21897665065158733900, 20074126339263268285, 18431161295690287936, 16948402453554472097, 15608015442622855877, 14394361382830518819, 13293706041237105255, 12293969310533743986, 11384509367467099900, 10555936615687325286, 9799953186698274160, 9109214363794500388, 8477208810609082701, 7898154934027232584, 7366911097627373057, 6878897733596846130, 6430029685086641529, 6016657353570074804, 5635515432688527922, 5283678186387644846, 4958520379320221363, 4657683095376527147, 4379043789122027461, 4120690007723168778], [15347110595841828456, 15334960334777590452, 15298765472461237030, 15239267552712634701, 15157621107865305223, 15055290308516226953, 14933934552280088122, 14795300569489229670, 14641132759231341451, 14473106798793999063, 14292786245000622573, 14101598675522287142, 13900826695862950727, 13691609221703966213, 13474949190339129830, 13251724796939665767, 13022702233020643217, 12788548618533903783, 12549844346978035561, 12307094427817801287, 12060738648564863202, 11811160525428630484, 11558695095531292867, 11303635647023111589, 11046239501343916756, 10786732964676702340, 10525315560039286991, 10262163641676268616, 9997433481999579969, 9731263909759060106, 9463778567203220895, 9195087844097521988, 8925290537739220273, 8654475280541029291, 8382721770273872760, 8110101832551880060, 7836680340490039909, 7562516012548691541, 7287662106290435216, 7012167023017102661, 6736074835942707905, 6459425752620426558, 6182256520716258277, 5904600784857465162, 5626489401136908178, 5347950714888951637, 5069010806538647843, 4789693709638494014, 4510021604625441386, 4230014991337813199, 3949692842913046970, 3669072743330820659, 3388171010562250513, 3107002807026209273, 2825582238831521922, 2543922445093098077, 2262035678446139028, 1979933377741374790, 1697626233782450336, 1415124248861236147, 1132436790755580349, 849572641774815977, 566540043369468107, 283346736761614256], [84331490763547186698, 81967150839951933174, 78264184547598512111, 73528576612838234438, 68105770387053780793, 62330184140114600219, 56489236843049341020, 50805221911309542087, 45432517206705578774, 40464894885213252446, 35947652048413555169, 31890642817857081057, 28279934702848183889, 25087134447955516305, 22276267105742414202, 19808515756818179733, 17645276523639213217, 15749979048714620266, 14089052083668039707, 12632326389799009270, 11353086395751204343, 10227916597934162954, 9236439519412901022, 8361006962665051119, 7586382215134512783, 6899434868716332809, 6288859602015446416, 5744923837970604580, 5259245327243945408, 4824598514534787111, 4434747407612257637, 4084302180872732422, 3768596642197748561, 3483583805079265255, 3225747031976940342, 2992024485525629437, 2779744903855438425, 2586572983979966310, 2410462902365115704, 2249618720076823439, 2102460610627403658, 1967596013106601906, 1843794953701340792, 1729968897976782926, 1625152597053975328, 1528488475673135068, 1439213181434929777, 1356645974349644855, 1280178686005544218, 1209267019743921920, 1143422998516396081, 1082208396711113084, 1025229017101780186, 972129694977700194, 922589929106227062, 876320054004842684, 833057880511114311, 792565742212087479, 754627894244063507, 719048218560614446, 685648196208953609, 654265112634099089, 624750466698322005, 596968558086924218], 614891469123651721, 22841179639365992450, 18794190881334345454, 18759758293458560614, 18759758293458560615, 15447741484152843708⟩
set_option maxRecDepth 100000 in
def SH2b_t1 : List TCell := [⟨0, 1844674407370955161, 7, 15347110595841828456, 14751658552174567183, 36⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14880455781761623155, 13641469402355481046, 38⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13734078340965930837, 12193838088795369438, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12258098710634091893, 10585389344542098737, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10630100058612587885, 8894199179654630755, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8925290537739220273, 7156283163250718884, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7177538454430006337, 5389803399828432034, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5403691353700111275, 3604722200946172841, 16⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3612914426254759549, 1806902658399739794, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1810573017640464870, 1205474061547677893, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1207838748531213544, 804015366880520360, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 805557242289223328, 536166428933453352, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 537179517406443312, 357512175277845303, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 358181131288102507, 238371498426723249, 6⟩, ⟨18203823472226861056, 18284797006054424576, 64, 238814653458832055, 158927386666247630, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 159221584517454590, 105958071246196496, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 106153657651266380, 70641622172701781, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70771771840842855, 47095543829005666, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47182203072965726, 31397889673943734, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31455615616746293, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2b_a2 : ACell := ⟨3597116061943595008, 3781584426270457856, [0, 1401934823059573089, 2779888735703791144, 4111878774403396287, 5379543315527992294, 6569137155440788064, 7671828053630596366, 8683392653290989099, 9603508417275657678, 10434856960000125019, 11182215647517343002, 11851651887044035368, 12449874463653842390, 12983751872698676284, 13459981277981929952, 13884880093892212496, 14264270163645985583, 14603427610491748167, 14907076564952581411, 15179410309226621632, 15424128062316364539, 15644479364935199661, 15843310822212099438, 16023111964106274597, 16186058361382436453, 16334051050552655289, 16468751907503679698, 16591614968766677345, 16703913906355699922, 16806765969744720837, 16901152753353220257, 16987938154438132911, 17067883870741453205, 17141662760055253384, 17209870351591018495, 17273034765652682293, 17331625265907424029, 17386059638745973560, 17436710567374886269, 17483911144531003896, 17527959646962489217, 17569123676865171280, 17607643760023481010, 17643736477191297641, 17677597193975887011, 17709402444893899863, 17739312019113952985, 17767470788475045724, 17794010312490392331, 17819050250053777164, 17842699603324599841, 17865057815662802286, 17886215742417793524, 17906256510763328137, 17925256282542963995, 17943284932189102449, 17960406650152861524, 17976680480890148439, 17992160803255882152, 18006897760133522998, 18020937643245715211, 18034323238332680951, 18047094135230056606, 18059287006811936978], [15037814796291043672, 15005098065493001005, 14951183310797718855, 14876937698889791726, 14783480066098771073, 14672105590817565030, 14544210736542463042, 14401226388005036869, 14244563789306107436, 14075574775745709182, 13895525504222234861, 13705581583350438579, 13506802026030766864, 13300139519517231908, 13086444870536689858, 12866473945670139832, 12640895876449975218, 12410301680434162810, 12175212747925115283, 11936088863446615657, 11693335584642348832, 11447310903887546590, 11198331183245456486, 10946676392560078199, 10692594701912080055, 10436306489519714140, 10178007828748326969, 9917873516132155522, 9656059698151292118, 9392706149193713392, 9127938247444095149, 8861868689840248262, 8594598981981688827, 8326220734089680254, 8056816789849804225, 7786462211214452813, 7515225138974479967, 7243167546084088614, 6970345898293194760, 6696811734559096193, 6422612177928883370, 6147790386064164363, 5872385949283286739, 5596435242890789414, 5319971739621058305, 5043026287218769597, 4765627355491868382, 4487801256585810908, 4209572341725526913, 3930963177241259951, 3651994702325302685, 3372686370649511352, 3093056277700620638, 2813121275455242117, 2532897075813478166, 2252398344034630185, 1971638783266552037, 1690631211128427095, 1409387629192268946, 1127919286108829047, 846236735036769135, 564349885958156926, 282268053397064294, 0], [0, 103216146247582473, 399286811869805828, 859274964790023673, 1446249203172657463, 2120044398218439090, 2841665013661830499, 3576573958591108022, 4296579339225894074, 4980432560001388222, 5613476382048738628, 6186733667522253333, 6695768412615128161, 7139548076301207930, 7519436482856832930, 7838370871225857498, 8100228552662786879, 8309363148692275586, 8470280282884318304, 8587421513814341780, 8665028668034440907, 8707065739589571098, 8717180631795726556, 8698693519720972115, 8654602274439440431, 8587598220693326147, 8500087609774382735, 8394215720218972703, 8271891584956928905, 8134812099093289239, 7984484778245124189, 7822248782383112612, 7649294045548886565, 7466678494657850502, 7275343427237914681, 7076127166950414533, 6869777139984476654, 6656960523772858359, 6438273617968917514, 6214250080293096843, 5985368159375528338, 5752057044822209628, 5514702442510527495, 5273651471241205711, 5029216965718257285, 4781681260589856209, 4531299521035366386, 4278302677127017306, 4022900011884839996, 3765281446512322888, 3505619560668461059, 3244071380717035278, 2980779964615545779, 2715875808388459326, 2449478095902739624, 2181695810865252988, 1912628727535643918, 1642368294545278554, 1370998424389559012, 1098596199579547599, 825232505066587013, 550972595362025646, 275876603738673082, 0], [0, 0, 0, 0, 0, 0, 0, 109851293628611611830, 213870693911132345322, 282761001010187176823, 322271502810591073389, 339011265679000396887, 339245290361172022449, 328293940110190201681, 310348578763140763161, 288525916820077007114, 265031442435652342961, 241352287832087006147, 218437964994010786608, 196851794260363100535, 176889447272204546002, 158667521792300597124, 142187446370007968285, 127380279375013067418, 114137308383479310626, 102330409387519420737, 91825194944451448251, 82489186957492275539, 74196621975086202078, 66831022504489862835, 60286320304144236266, 54467068621363072683, 49288104927873290601, 44673903802164550785, 40557775883184240172, 36881011948829051785, 33592032976120337722, 30645581707015285341, 28001974695827687824, 25626423215380453681, 23488424792866520767, 21561223192399906938, 19821332446726646452, 18248119448261208567, 16823439225060195247, 15531317074649250612, 14357672026092470183, 13290076530356309379, 12317547765718929281, 11430366442137712750, 10619919468435689469, 9878563293568809097, 9199505140688529458, 8576699717794783655, 8004759312078588161, 7478875458908495709, 6994750624046161570, 6548538552678222871, 6136792124862605093, 5756417717496689089, 5404635211158450785, 5078942899083366639, 4777086657736993642, 4497032826234043460], [15197074819390750447, 15185545607435959848, 15151176887120375076, 15094605132804976334, 15016827785353564167, 14919121500470755255, 14802949601530697961, 14669872186060676125, 14521468570414495760, 14359277049955686770, 14184752853033246640, 13999242426844347132, 13803970853604421792, 13600038913152169603, 13388426651231647323, 13170000925988066728, 12945525059486489939, 12715669298173055060, 12481021243368235514, 12242095749394504518, 11999344020829283708, 11753161794836098289, 11503896591280870365, 11251854070124481547, 10997303565786584593, 10740482881385447785, 10481602428571554380, 10220848795482246045, 9958387818988881714, 9694367229661900116, 9428918929810774504, 9162160957173804993, 8894199179654630759, 8625128760066552067, 8355035424183955406, 8083996560483989439, 7812082175731819735, 7539355726946722813, 7265874847208578362, 6991691980152606205, 6716854935788068463, 6441407378404921851, 6165389255749296611, 5888837177309533343, 5611784748421150391, 5334262865939128922, 5056299980411899950, 4777922329000327589, 4499154142797417759, 4220017831704169769, 3940534149590283020, 3660722342103889718, 3380600279182510057, 3100184574049965809, 2819490690254278895, 2538533038103938237, 2257325061689556782, 1975879317530829193, 1694207545761437374, 1412320734654260536, 1130229179193495630, 847942534317019759, 565469863379777075, 282819682325659082], [80714842498959414236, 78661493449935132514, 75427041980855119607, 71256778745334609868, 66433159686003644968, 61236838888255718563, 55917034706807282785, 50674530826392872797, 45656425344429941307, 40959394065887486983, 36637728316164807588, 32713055625299344679, 29183709808299850150, 26032698808143354803, 23233923609480146235, 20756716446753750040, 18568959789717624299, 16639101241164424400, 14937359440192859096, 13436365636159845249, 12111429162976295014, 10940564185463923460, 9904373910142013367, 8985857230178809177, 8170180157769352605, 7444438577536522076, 6797428109563088476, 6219429769626378824, 5702015553686933103, 5237875241933045606, 4820664036926082400, 4444869719475535864, 4105697551834560111, 3798970998168975211, 3521046347089812854, 3268739432946324122, 3039262812635308261, 2830171932803353496, 2639319000681185109, 2464813440446505115, 2304987970971638051, 2158369478124691612, 2023653975308417982, 1899685050498026608, 1785435288046308539, 1679990230534748694, 1582534511559939723, 1492339846075268585, 1408754612149217905, 1331194797994298962, 1259136121952065146, 1192107161731271053, 1129683353395740434, 1071481741074297425, 1017156375701117213, 966394275784614013, 918911875662631377, 874451897281476277, 832780590530711401, 793685294822010729, 756972281126636199, 722464839256823732, 690001579938325215, 659434925297940927], 614891469123651721, 23225138512952836754, 18830367699382551659, 18794190881334345453, 18794190881334345454, 15303868011423583722⟩
set_option maxRecDepth 100000 in
def SH2b_t2 : List TCell := [⟨0, 1844674407370955161, 7, 15197074819390750447, 14622850088935668151, 36⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14751658552174567187, 13547217554833486653, 38⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13641469402355481050, 12127697052849505004, 36⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12193838088795369442, 10539073501227391389, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10585389344542098741, 8861868689840248262, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8894199179654630759, 7134127582808802266, 24⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7156283163250718888, 5375303947609722728, 20⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5389803399828432038, 3596159626679465312, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3604722200946172845, 1803063215731258728, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1806902658399739798, 1202999881793758423, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1205474061547677897, 802401872624042378, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 804015366880520364, 535106189516463752, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 536166428933453356, 356812044872620382, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 357512175277845307, 237907674388309924, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 238371498426723253, 158619459712327445, 6⟩, ⟨18284797006054424576, 18338778628931715072, 64, 158927386666247634, 105753354249195528, 6⟩, ⟨18338778628931715072, 18374766744020451328, 64, 105958071246196500, 70505395245796447, 6⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70641622172701785, 47004837439189825, 6⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47095543829005670, 31337467537629221, 6⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31397889673943738, 0, 6⟩]
set_option maxRecDepth 100000 in
def SH2b_a3 : ACell := ⟨3781584426270457856, 3966052790597320704, [0, 1337079164866285655, 2653329922450940179, 3929507808536848107, 5149264359816188705, 6299995987024383942, 7373163791417887142, 8364138907536773943, 9271706025512126348, 10097382057925571317, 10844688536315742855, 11518475980536321579, 12124354926811279540, 12668252809355829821, 13156092328188697558, 13593574372818493057, 13986044056723720866, 14338418818740147974, 14655160395646606000, 14940276141374845599, 15197338750601355987, 15429516518958537129, 15639608714754985105, 15830082476927106274, 16003108984278184897, 16160597570513700986, 16304227088509818151, 16435474238841851561, 16555638836510232821, 16665866144169270607, 16767166484711581998, 16860432385220155156, 16946453514901180548, 17025929673023025637, 17099482066637829791, 17167663096826092084, 17230964849450650089, 17289826463795711727, 17344640531064489751, 17395758655066751008, 17443496289772207576, 17488136952766252125, 17529935899935303770, 17569123334782918917, 17605907215460343334, 17640475713705203530, 17672999372243986789, 17703633000664498287, 17732517344155654281, 17759780554712192795, 17785539490295661760, 17809900863929960399, 17832962261703060896, 17854813046071851368, 17875535158660591772, 17895203834850881933, 17913888240835991188, 17931652042415499539, 17948553913603971571, 17964647992091385214, 17979984287699107104, 17994609049202816807, 18008565094225484674, 18021892106324461934], [14891766236801919119, 14860550962458886433, 14809058902376723056, 14738048366050920735, 14648504611680266299, 14541578155659621816, 14418521926497405165, 14280633706617915599, 14129207976076580368, 13965498920476721926, 13790694500225301558, 13605900288646559777, 13412131223807333057, 13210309318774657880, 13001265554023340300, 12785744483859164719, 12564410425258980801, 12337854406022820635, 12106601305094013560, 11871116816382765864, 11631814013589281879, 11389059396545666727, 11143178369257418066, 10894460144859457815, 10643162100220705872, 10389513618395851068, 10133719464554607586, 9875962743284840517, 9616407484256468700, 9355200900494858124, 9092475359834052239, 8828350106070980456, 8562932762273198501, 8296320644810373529, 8028601913093678021, 7759856576766409945, 7490157379204546745, 7219570573646178898, 6948156606050136132, 6675970716857016891, 6403063472158792272, 6129481233345241016, 5855266573057618089, 5580458644215648096, 5305093507969447351, 5029204425642394510, 4752822119056022539, 4475975003047862276, 4198689393494181888, 3920989693720018412, 3642898561808753824, 3364437061004175120, 3085624795122159585, 2806480030650604049, 2527019807009653153, 2247260036265143832, 1967215593432607236, 1686900398373858817, 1406327490170348976, 1125509094754636876, 844456686491533820, 563181044321880797, 281692303013070091, 0], [0, 93887167271316703, 363758079240660786, 784743751169553205, 1325081811472193517, 1949884301160366340, 2624719649404521963, 3318415811587140227, 4004813528509023624, 4663496354086509837, 5279713299206945687, 5843777731833807946, 6350205244892583015, 6796788424782738077, 7183733437723163031, 7512921934528752501, 7787318638746804410, 8010519072163867816, 8186419004162307886, 8318982855371600269, 8412088774006243184, 8469430906424812850, 8494462958056757524, 8490370652437374788, 8460063763010087958, 8406180894068058460, 8331102137850152446, 8236966207242379354, 8125689727616688220, 7998987153291780594, 7858390327996287572, 7705267094308812582, 7540838620643454182, 7366195290829852592, 7182311116453733992, 6990056704584044741, 6790210856731077187, 6583470898369901381, 6370461848802454898, 6151744543159287881, 5927822815146814825, 5699149842892288497, 5466133752373395465, 5229142564390578588, 4988508562452578306, 4744532150669538873, 4497485262995659078, 4247614378042245052, 3995143187231462477, 3740274958277402461, 3483194630834649565, 3224070676601256115, 2963056752151815741, 2700293169254034679, 2435908204336610868, 2170019266077881644, 1902733937727841221, 1634150908719160147, 1364360808328399243, 1093446952583452142, 821486014247989454, 548548624522482060, 274699914061632689, 0], [0, 0, 0, 0, 0, 0, 0, 52562393919652649143, 153993657861944063543, 225551591543312518852, 270971281613586026462, 295185166553695384716, 303250471951621815045, 299724857790082073632, 288389281456442877738, 272196321211108549601, 253341862068916135234, 233389345562744171933, 213404167234708739725, 194076463969731554258, 175823580487378537850, 158870785759329895940, 143312317902804906444, 129156133244609766284, 116355872038514005879, 104833164715221788456, 94492838657244925766, 85233020370239359405, 76951635423758335398, 69550409974496003004, 62937169557646195606, 57026999845700172491, 51742664700143589211, 47014554701550275273, 42780352427327062570, 38984539584912056366, 35577828503253211024, 32516571098066770810, 29762178365899978430, 27280569929476402273, 25041664158703646965, 23018913519535261568, 21188886068023362689, 19530891719688598869, 18026650606356695311, 16660000153961443309, 15416637249475172391, 14283891859433532001, 13250528612974853714, 12306573100045062199, 11443159915330965901, 10652399771703451968, 9927263295586453894, 9261479390189220804, 8649446305291556561, 8086153781763308762, 7567114844745013744, 7088306002153532285, 6646114766342345118, 6237293558135234306, 5858919175993951771, 5508357120701493837, 5183230159482987212, 4881390594654264853], [15048783273112093804, 15037814796291043676, 15005098065493001009, 14951183310797718859, 14876937698889791730, 14783480066098771077, 14672105590817565034, 14544210736542463046, 14401226388005036873, 14244563789306107440, 14075574775745709186, 13895525504222234865, 13705581583350438583, 13506802026030766868, 13300139519517231912, 13086444870536689862, 12866473945670139836, 12640895876449975222, 12410301680434162814, 12175212747925115287, 11936088863446615661, 11693335584642348836, 11447310903887546594, 11198331183245456490, 10946676392560078203, 10692594701912080059, 10436306489519714144, 10178007828748326973, 9917873516132155526, 9656059698151292122, 9392706149193713396, 9127938247444095153, 8861868689840248266, 8594598981981688831, 8326220734089680258, 8056816789849804229, 7786462211214452817, 7515225138974479971, 7243167546084088618, 6970345898293194764, 6696811734559096197, 6422612177928883374, 6147790386064164367, 5872385949283286743, 5596435242890789418, 5319971739621058309, 5043026287218769601, 4765627355491868386, 4487801256585810912, 4209572341725526917, 3930963177241259955, 3651994702325302689, 3372686370649511356, 3093056277700620642, 2813121275455242121, 2532897075813478170, 2252398344034630189, 1971638783266552041, 1690631211128427099, 1409387629192268950, 1127919286108829051, 846236735036769139, 564349885958156930, 282268053397064298], [77389135943710821635, 75594884991647241514, 72754412427343902119, 69065987522112267132, 64761878704379593152, 60078146736732805352, 55230404465607511119, 50398502453447553912, 45720131671618002558, 41291426211066947092, 37171975395441989617, 33391876032013755971, 29959098537988460102, 26866139434302808778, 24095495369725251885, 21623866991451185029, 19425206964648949383, 17472813691306093334, 15740687772550922082, 14204347177487229557, 12841261867043290695, 11631031740637693853, 10555399089425861810, 9598160257823857071, 8745020952797757633, 7983424757178250940, 7302373812199194739, 6692253297115728491, 6144666375447163573, 5652283011396220351, 5208703970977137758, 4808340035669698076, 4446305706028002934, 4118326273386018941, 3820656962745023763, 3550012813535848348, 3303508010418207576, 3078603466559040447, 2873061573264361950, 2684907147738767812, 2512393726358029169, 2353974459269075634, 2208276960951189838, 2074081559692910724, 1950302466795662688, 1835971454267389210, 1730223688647276895, 1632285419346039529, 1541463263448753617, 1457134866220290979, 1378740748416785220, 1305777178695589019, 1237789932598737934, 1174368819344552348, 1115142874503963736, 1059776130997109377, 1007963893093793102, 959429448555933997, 913921162991108835, 871209908122981261, 831086782221198897, 793361086534943967, 757858526380250479, 724419609659595888], 614891469123651721, 23596805314580803586, 18868278714783266061, 18830367699382551658, 18830367699382551659, 15162014401028084397⟩
set_option maxRecDepth 100000 in
def SH2b_t3 : List TCell := [⟨0, 1844674407370955161, 7, 15048783273112093804, 14494218997882480578, 35⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14622850088935668155, 13451557435758256678, 37⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13547217554833486657, 12059828982231129731, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12127697052849505008, 10491241443459057062, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10539073501227391393, 8828350106070980456, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8861868689840248266, 7111101042002155883, 25⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7134127582808802270, 5360209477136286849, 21⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5375303947609722732, 3587235243632305041, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3596159626679465316, 1799058113251251457, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1803063215731258732, 1200418342305827262, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1202999881793758427, 800718120846791092, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 802401872624042382, 533999681257538310, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 535106189516463756, 356081317254538800, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 356812044872620386, 237423561414636882, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 237907674388309928, 158298054974404469, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 158619459712327449, 105539673300879384, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 105753354249195532, 70363201754574576, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70505395245796451, 46910157522966567, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 47004837439189829, 31274398209654219, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31337467537629225, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH2b_a4 : ACell := ⟨3966052790597320704, 4150521154924183552, [0, 1277944987348874036, 2537686295122942156, 3762288680642924461, 4937153729846600266, 6050742816123368953, 7094896121805391339, 8064776099091212617, 8958524696819117031, 9776748473283504737, 10521939124810373536, 11197911662532577943, 11809311503278424386, 12361214121360022108, 12858820766352006483, 13307241540714771397, 13711351360640694805, 14075702933558905225, 14404482019909096904, 14701492542255071748, 14970161700348137488, 15213557677764924669, 15434414578697784491, 15635160862112217773, 15817948774341619378, 15984683182750438847, 16137048851765978087, 16276535642027236930, 16404461406709719090, 16521992548005366627, 16630162312817576470, 16729886973126262249, 16821980069788059397, 16907164910432349585, 16986085510652360616, 17059316158336486201, 17127369767372293133, 17190705171446029961, 17249733492743002297, 17304823704928613599, 17356307495363879402, 17404483518334840395, 17449621119241935976, 17491963599192587403, 17531731080199380828, 17569123023107932843, 17604320443350066731, 17637487863524227236, 17668775036535102795, 17698318468474873990, 17726242766505439235, 17752661833620416396, 17777679929253515401, 17801392612191089454, 17823887580084827501, 17845245417996773223, 17865540266801003863, 17884840420878137233, 17903208863339257575, 17920703745978207212, 17937378820252659178, 17953283824815434999, 17968464834441449343, 17982964574608149089], [14747396388013651681, 14717551595752363328, 14668277119644872957, 14600239662961192781, 14514310805786862234, 14411516177421871511, 14292982663034785767, 14159888871057773148, 14013422451516286109, 13854746090354913454, 13684972507066083981, 13505147739670385333, 13316241423970026794, 13119142572570531126, 12914659409426024810, 12703522003839001887, 12486386689294678010, 12263841493835840320, 12036412021786391424, 11804567400689030647, 11568726041731564480, 11329261061201005248, 11086505281007619219, 10840755774529072732, 10592277955640025409, 10341309228463174593, 10088062226702158854, 9832727677078066709, 9575476923332534542, 9316464146853995414, 9055828318177086781, 8793694911037778799, 8530177407758735135, 8265378621758444642, 7999391860086953303, 7732301946183536390, 7464186120574106652, 7195114834995633851, 6925152453450075128, 6654357871939223159, 6382785067096618669, 6110483582592825854, 5837498961024963077, 5563873127990108030, 5289644734166087924, 5014849460464927975, 4739520290668362642, 4463687755387583684, 4187380150698755001, 3910623734381256537, 3633442902318008607, 3355860347298688769, 3077897202190386829, 2799573169200397964, 2520906636747399427, 2241914785275873123, 1962613683190615799, 1683018373950337392, 1403142955238953105, 1123000651027878686, 842603877250424163, 561964301728514417, 281092898920952715, 0], [0, 85766228089317960, 332740762162136198, 719375736779788721, 1218163592675873202, 1798645952669058752, 2430341157318539310, 3085126383822016746, 3738832279879483102, 4372028132128728814, 4970129935856890923, 5523034059258895445, 6024480965681121266, 6471315392754461833, 6862757757533205744, 7199753383930683836, 7484429148305260095, 7719662617846271189, 7908754761541480767, 8055190875317496060, 8162472702906929066, 8234005724273559468, 8273027791724206369, 8282567854770152405, 8265425963086554855, 8224167861965907904, 8161129233649426968, 8078426005113464886, 7977968186682975942, 7861475484703011957, 7730493501745990741, 7586409748386980574, 7430468981465449295, 7263787586469167270, 7087366860350974567, 6902105143835089216, 6708808812475801384, 6508202173171494673, 6300936334569382666, 6087597130869446168, 5868712182526825235, 5644757176770531115, 5416161447445614291, 5183312928640813701, 4946562550690839339, 4706228140975217885, 4462597885816845257, 4215933403924103983, 3966472476341732933, 3714431472838209884, 3460007510082000078, 3203380372840910703, 2944714225757628848, 2684159139981079051, 2421852456033912205, 2157920001736216317, 1892477181749885763, 1625629953324091429, 1357475701079326942, 1088104022137520566, 817597431563331271, 546031996904255125, 273477909584317427, 0], [0, 0, 0, 0, 0, 0, 0, 6161489910143820594, 103419637662235582915, 175514825162058863209, 224659467295678179599, 254409380476447287386, 268749035865234812853, 271495288793551714116, 265977317048833357029, 254915716079366862629, 240425080861534002793, 224081220498085723244, 207013600183458995689, 189999839039266314592, 173550563362290286320, 157980102534722111749, 143462538427008678848, 130074574072319834256, 117827416418632326562, 106689940034502188837, 96605163682976398818, 87501727741981401196, 79301709662238357667, 71925802898971236268, 65296627274958191421, 59340735515390315060, 53989725147338206538, 49180748486718217072, 44856627658850578874, 40965719246368345669, 37461628321604816243, 34302839684276508223, 31452311579472459482, 28877061396664500406, 26547761920428386473, 24438359214561064014, 22525718160050688095, 20789298307246447577, 19210860525498389154, 17774203572070373055, 16464928897036427041, 15270231570219817238, 14178715033091410533, 13180227354949979922, 12265716748213527818, 11427104231148330694, 10657171490274674702, 9949462170857022619, 9298195000665654975, 8698187322406353552, 8144787769703920525, 7633816968170362258, 7161515276094987064, 6724496698715164419, 6319708216435347522, 5944393861625917195, 5596062961766840601, 5272462039767809959], [14902225924185945358, 14891766236801919123, 14860550962458886437, 14809058902376723060, 14738048366050920739, 14648504611680266303, 14541578155659621820, 14418521926497405169, 14280633706617915603, 14129207976076580372, 13965498920476721930, 13790694500225301562, 13605900288646559781, 13412131223807333061, 13210309318774657884, 13001265554023340304, 12785744483859164723, 12564410425258980805, 12337854406022820639, 12106601305094013564, 11871116816382765868, 11631814013589281883, 11389059396545666731, 11143178369257418070, 10894460144859457819, 10643162100220705876, 10389513618395851072, 10133719464554607590, 9875962743284840521, 9616407484256468704, 9355200900494858128, 9092475359834052243, 8828350106070980460, 8562932762273198505, 8296320644810373533, 8028601913093678025, 7759856576766409949, 7490157379204546749, 7219570573646178902, 6948156606050136136, 6675970716857016895, 6403063472158792276, 6129481233345241020, 5855266573057618093, 5580458644215648100, 5305093507969447355, 5029204425642394514, 4752822119056022543, 4475975003047862280, 4198689393494181892, 3920989693720018416, 3642898561808753828, 3364437061004175124, 3085624795122159589, 2806480030650604053, 2527019807009653157, 2247260036265143836, 1967215593432607240, 1686900398373858821, 1406327490170348980, 1125509094754636880, 844456686491533824, 563181044321880801, 281692303013070095], [74321504014691400356, 72744779035069400164, 70237750967140006048, 66961934212768656552, 63109404439890346088, 58879265782014914679, 54457893360611626029, 50005472829879452401, 45649267338149402837, 41482542590018117718, 37567393955761622635, 33939700886039009467, 30614794202263135497, 27592899233878224007, 24863848772914486571, 22410876653089682643, 20213500364608400675, 18249603592315031550, 16496867802861168723, 14933702676397572632, 13539807348843187135, 12296470020976856821, 11186689057117718374, 10195177290423999051, 9308293875222407123, 8513934614773846905, 7801401714024737508, 7161266693795998459, 6585235115474766967, 6066018257765237589, 5597214523956707691, 5173201806755853660, 4789041051422818816, 4440390658152280183, 4123431024354882198, 3834798357818600913, 3571526831312341404, 3330998156290798698, 3110897699992625825, 2909176337967796625, 2724017311053070533, 2553807434610344843, 2397112084002620985, 2252653451322567129, 2119291633098408202, 1996008166674548213, 1881891684283608783, 1776125398858659266, 1677976174892829984, 1586784971712899863, 1501958475976381058, 1422961765587085023, 1349311869070428775, 1280572103226381296, 1216347088003503505, 1156278351380699733, 1100040448926037521, 1047337532903622218, 997900314561160242, 951483370759897866, 907862752582957821, 866833859129970081, 828209544505443900, 791818430146680990], 614891469123651721, 23957118981970015735, 18907913496163759474, 18868278714783266060, 18868278714783266061, 15022208819182435571⟩
set_option maxRecDepth 100000 in
def SH2b_t4 : List TCell := [⟨0, 1844674407370955161, 7, 14902225924185945358, 14365926097823407062, 35⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14494218997882480582, 13354705366234653616, 37⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13451557435758256682, 11990382225518310471, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 12059828982231129735, 10441981499931842382, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10491241443459057066, 8793694911037778799, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8828350106070980460, 7087233399442969468, 25⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7111101042002155887, 5344536864633798688, 21⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5360209477136286853, 3577957831293955450, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3587235243632305045, 1794890879938613669, 12⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1799058113251251461, 1197731643313489943, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1200418342305827266, 798965516360114027, 7⟩, ⟨17626887730900238336, 17900173545007218688, 63, 800718120846791096, 532847814679802473, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 533999681257538314, 355320588304821442, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 356081317254538804, 236919551933827541, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 237423561414636886, 157963431961187650, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 158298054974404473, 105317200480661075, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 105539673300879388, 70215156009962519, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70363201754574580, 46811580106600562, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 46910157522966571, 31208732294582807, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31274398209654223, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH2b_a5 : ACell := ⟨4150521154924183552, 4334989519251046400, [0, 1223808780396854101, 2431616548328607904, 3608447509163033382, 4741227270796619103, 5819398605323524600, 6835226354811624317, 7783804173974078290, 8662823064606235533, 9472184558776987864, 10213541436436185207, 10889833619785525680, 11504865278150798426, 12062948129928840829, 12568619264385024779, 13026430655032190831, 13440801352623232681, 13815920873228272654, 14155692208939398909, 14463704100557261172, 14743223965067497966, 14997204701536903100, 15228300261968667772, 15438886266886652235, 15631083051022863462, 15806779367241914392, 15967655598817071158, 16115205776497625433, 16250758008665773342, 16375493144806622727, 16490461631960123176, 16596598611822014181, 16694737358390482936, 16785621183950354703, 16869913952934065832, 16948209344562994907, 17021039000147438625, 17088879682227881397, 17152159562189566206, 17211263741759149554, 17266539102641373320, 17318298567921977003, 17366824848997238892, 17412373742805750764, 17455177036065187603, 17495445066034798522, 17533368980981694938, 17569122737958439888, 17602864870627103404, 17634740055616351556, 17664880502201695529, 17693407186888055630, 17720430951687478227, 17746053482468553289, 17770368181659288280, 17793460947769146117, 17815410872621217707, 17836290865819454071, 17856168214790206399, 17875105087707488506, 17893158985716188671, 17910383150088624307, 17926826929271582258, 17942536110189730661], [14604700158161648425, 14576111203267716256, 14528873814256314424, 14463577095578642115, 14380995377194678703, 14282046091442237958, 14167745267795078173, 14039164882308435104, 13897395150029432545, 13743513528099374526, 13578561007378430314, 13403525379256415657, 13219330613430183692, 13026831229172055239, 12826810506782512887, 12619981484147526916, 12406989847383776448, 12188418007010319057, 11964789823558835388, 11736575595061885093, 11504197038941046773, 11268032093395036496, 11028419432024051450, 10785662634552768012, 10540033990467051122, 10291777934947897925, 10041114130765696540, 9788240218203727983, 9533334259433908167, 9276556905408089448, 9018053313215291138, 8757954840664142967, 8496380543045321207, 8233438494923452748, 7969226957606439654, 7703835410771503390, 7437345464668666293, 7169831667416064852, 6901362220166490358, 6631999611365099159, 6361801179929389683, 6090819615954057648, 5819103406462211352, 5546697232776562298, 5273642325255467018, 4999976780415538209, 4725735844832363869, 4450952169662181333, 4175656039149822899, 3899875576072699748, 3623636926708921948, 3346964427602762004, 3069880756126357378, 2792407066597418884, 2514563113504084632, 2236367363205877068, 1957837095320473788, 1678988494866656971, 1399836736111739512, 1120396058964712725, 840679838662363514, 560700649412976355, 280470322589504504, 0], [0, 78653693699868842, 305506404581512931, 661747544090096815, 1123398559411635547, 1663736361443609905, 2255698036979024826, 2873903182024704896, 3496084181225110731, 4103877286622299471, 4683050957410378521, 5223314021250221972, 5717860486241918714, 6162788005259966296, 6556491833930471534, 6899099439946814893, 7191980256366958261, 7437342978199676849, 7637918843317482330, 7796721775798754738, 7916873125305083379, 8001478315059761162, 8053543762946556818, 8075924137663023128, 8071291858551866526, 8042122478294186825, 7990691083507311181, 7919076076618105216, 7829167675568274488, 7722679218636464870, 7601159928703167149, 7466008212107789125, 7318484874714289668, 7159725859138335207, 6990754264025132378, 6812491515696468676, 6625767637287805386, 6431330610343713974, 6229854855907672794, 6021948881698162213, 5808162152839235579, 5588991248573778029, 5364885368406966969, 5136251249605022849, 4903457554890467551, 4666838785207963669, 4426698768046062041, 4183313767297463701, 3936935256222608453, 3687792390871428752, 3436094217386330692, 3182031642990518018, 2925779197170459647, 2667496606584968357, 2407330204561771883, 2145414193655839301, 1881871777619509106, 1616816177249136108, 1350351542903263088, 1082573775010950779, 813571262585010333, 543425548604264525, 272211930114131143, 0], [0, 0, 0, 0, 0, 0, 0, 0, 60967744855582755547, 132067613385521082030, 183224196824992105372, 216890444055616573234, 236127831809456699509, 244066739009963976223, 243577902376471208500, 237111388328107971442, 226650321254263838744, 213733090530309900311, 199509779715997822602, 184810443007365906319, 170212262231183602527, 156099138115835203745, 142711339250548578612, 130185120160631278643, 118583341071612472023, 107918543274828029748, 98169972856867041438, 89295900299132929338, 81242369118209899533, 73949284604471528851, 67354552774836797460, 61396810598662353202, 56017152593021415925, 51160152823904719339, 46774400410336513683, 42812705869146867150, 39232090613342467393, 35993638903165161564, 33062267561143770209, 30406451476586447902, 27997930567982522456, 25811415111142244810, 23824300186377850759, 22016395720228259460, 20369675662678423093, 18868047861641586437, 17497144892088187012, 16244135265633916804, 15097553942905535108, 14047150792372677376, 13083755512353255387, 12199157505952421299, 11385999235657134075, 10637681660130404030, 9948280453264124956, 9312471813174557001, 8725466778911965380, 8182953080310206032, 7681043648636551220, 7216231010838730320, 6785346877430462164, 6385526313198098332, 6014175951113220831, 5668945773492012820], [14757392341239575923, 14747396388013651685, 14717551595752363332, 14668277119644872961, 14600239662961192785, 14514310805786862238, 14411516177421871515, 14292982663034785771, 14159888871057773152, 14013422451516286113, 13854746090354913458, 13684972507066083985, 13505147739670385337, 13316241423970026798, 13119142572570531130, 12914659409426024814, 12703522003839001891, 12486386689294678014, 12263841493835840324, 12036412021786391428, 11804567400689030651, 11568726041731564484, 11329261061201005252, 11086505281007619223, 10840755774529072736, 10592277955640025413, 10341309228463174597, 10088062226702158858, 9832727677078066713, 9575476923332534546, 9316464146853995418, 9055828318177086785, 8793694911037778803, 8530177407758735139, 8265378621758444646, 7999391860086953307, 7732301946183536394, 7464186120574106656, 7195114834995633855, 6925152453450075132, 6654357871939223163, 6382785067096618673, 6110483582592825858, 5837498961024963081, 5563873127990108034, 5289644734166087928, 5014849460464927979, 4739520290668362646, 4463687755387583688, 4187380150698755005, 3910623734381256541, 3633442902318008611, 3355860347298688773, 3077897202190386833, 2799573169200397968, 2520906636747399431, 2241914785275873127, 1962613683190615803, 1683018373950337396, 1403142955238953109, 1123000651027878690, 842603877250424167, 561964301728514421, 281092898920952719], [71483694459802413926, 70090890781452567043, 67867790069774570881, 64946932340621592200, 61488032886993723895, 57659549911237397526, 53622601449765447283, 49519319397463472055, 45466258974820636849, 41552328054265669059, 37840073680457976400, 34369021654493387101, 31159940501944153719, 28219213160708435938, 25542818300527571703, 23119680872281492819, 20934328904012940825, 18968898533783506086, 17204580110983682237, 15622613820316707741, 14204938876869706333, 12934586430022850071, 11795889381683014677, 10774565909421129048, 9857719216433855955, 9033784416116445014, 8292444419556653082, 7624529888453412177, 7021913325589209747, 6477403797543006921, 5984646272708732527, 5538027830901981926, 5132591840679392382, 4763960442401111741, 4428265197660489198, 4122085481030158433, 3842394035334676213, 3586509042620597992, 3352052048891249925, 3136911100393302594, 2939208488510061738, 2757272549648874809, 2589613019748702081, 2434899496302107223, 2291942611754288883, 2159677569514822962, 2037149736978298359, 1923502028714805716, 1817963847445042746, 1719841380798829797, 1628509078493949539, 1543402157823149855, 1464010005564323610, 1389870361982292998, 1320564187796581546, 1255711128145641707, 1194965498951400270, 1138012730915827069, 1084566214872202474, 1034364499550298383, 987168799155514186, 942760773644682662, 900940549324660898, 861524951506465757], 614891469123651721, 24306908704135958530, 18949261227102097287, 18907913496163759473, 18907913496163759474, 14884480354154739605⟩
set_option maxRecDepth 100000 in
def SH2b_t5 : List TCell := [⟨0, 1844674407370955161, 7, 14757392341239575923, 14238108735277426681, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14365926097823407066, 13256860256610475555, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13354705366234653620, 11919499698081295565, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11990382225518310475, 10391381066725546853, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10441981499931842386, 8757954840664142967, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8793694911037778803, 7062554945564125959, 25⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7087233399442969472, 5328303334087514388, 21⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5344536864633798692, 3568336386202021065, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3577957831293955454, 1790565142085130769, 13⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1794890879938613673, 1194942047376555194, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1197731643313489947, 797145504416276674, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 798965516360114031, 531651526780160097, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 532847814679802477, 354530471340103575, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 355320588304821446, 236396049903442803, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 236919551933827545, 157615857826067147, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 157963431961187654, 105086112946025166, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 105317200480661079, 70061375700122238, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70215156009962523, 46709183464225820, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 46811580106600566, 31140521893968482, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31208732294582811, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH2b_a6 : ACell := ⟨4334989519251046400, 4519457883577909248, [0, 1174063845583794062, 2333988631983509421, 3466471031044007276, 4559766860853419656, 5604216165366212004, 6592527224417783182, 7519822974587552263, 8383489861184468758, 9182889229945215928, 9918994867665072391, 10594011657908892148, 11211015527091378511, 11773639095662726962, 12285813996854178044, 12751571057948689411, 13174893480950700595, 13559615126651010956, 13909355100109913623, 14227480231585643650, 14517088111945770993, 14781004649099482408, 15021791407521982841, 15241759146047290849, 15442984929299177771, 15627330951265093978, 15796463794886827621, 15951873287692801183, 16094890430251148487, 16226704098706786516, 16348376377747125372, 16460856484379127482, 16564993310138220976, 16661546650555757008, 16751197213862659111, 16834555511809352131, 16912169738297998198, 16984532739191457893, 17052088171227737211, 17115235940825614086, 17174337005651677950, 17229717613740621849, 17281673047101963695, 17330470929334251046, 17376354149923645493, 17419543451679190923, 17460239722158645824, 17498626024945232628, 17534869402209556329, 17569122476086424904, 17601524872964283852, 17632204491776413780, 17661278634750929445, 17688855016777130611, 17715032667538793898, 17739902738814384889, 17763549227817606826, 17786049626120561081, 17807475502540860196, 17827893027361195622, 17847363444365797806, 17865943496406096028, 17883685809533042146, 17900639240143283967], [14463671154765878471, 14436237129613492804, 14390877214047042816, 14328114373589270876, 14248639324813428362, 14153275428474759357, 14042941032937067265, 13918612705210081043, 13781291981708625685, 13631977284863779003, 13471641713409459424, 13301216666630822241, 13121580759617471006, 12933553214484007614, 12737890822596734678, 12535287605987207672, 12326376409175219643, 12111731785270703774, 11891873675893216479, 11667271508017514300, 11438348435456091108, 11205485536716614365, 10969025845760867608, 10729278140441442878, 10486520448192719547, 10241003252851442705, 9992952402839698538, 9742571731456164933, 9490045406338894946, 9235540028541712966, 8979206503041842739, 8721181702549951743, 8461589945712188262, 8200544309518224645, 7938147794194092617, 7674494357220728207, 7409669831480667607, 7143752740959729399, 6876815025954664307, 6608922688380522108, 6340136366539831874, 6070511847608929111, 5800100525109520492, 5528949807757816728, 5257103485309936721, 4984602056341013022, 4711483022296864723, 4437781151632075050, 4163528717388302303, 3888755711163896360, 3613490036073390762, 3337757680986946555, 3061582878069803694, 2784988245405369870, 2507994916278462131, 2230622656513665564, 1952889971104512905, 1674814201229367294, 1396411612627024290, 1117697476196979409, 838686141594156017, 559391104504023843, 279825068210042070, 0], [0, 72389474173551569, 281467082398904215, 610698290494317006, 1039052737770117077, 1542972032044297134, 2098355284922254225, 2682276621569829763, 3274256361012510452, 3857027670705380877, 4416838342138927546, 4943386192140558798, 5429506879514944676, 5870725114527042977, 6264757366484776401, 6611027010899059308, 6910228154981479399, 7163955190935567979, 7374401965730059653, 7544126494100314476, 7675873073064098815, 7772442200432850488, 7836598819084526177, 7871010357500164054, 7878207327851424786, 7860560585255321814, 7820270591152385637, 7759365092182511624, 7679702506403649217, 7582979011317617510, 7470737875354608610, 7344379992388479401, 7205174892858862203, 7054271737587429827, 6892709970183402825, 6721429426225563430, 6541279784152865347, 6353029303246785413, 6157372835295708782, 5954939123802142185, 5746297421882906535, 5531963470242717038, 5312404881913663400, 5088045982403102169, 4859272153601859774, 4626433728074279408, 4389849477747322142, 4149809737932181050, 3906579204319229176, 3660399437267004088, 3411491104476162768, 3160055990072828248, 2906278795264029519, 2650328753090961980, 2392361077398967853, 2132518263962317643, 1870931259736935314, 1607720514451511382, 1342996927171550761, 1076862699065729666, 809412102353540668, 540732174302256342, 270903344155317975, 0], [0, 0, 0, 0, 0, 0, 0, 0, 25536219592633207440, 94574587548310256354, 146427324031978826080, 182682457107045533014, 205627003169043243230, 217776607280127545131, 221560613824760129820, 219142638619763143654, 212342384248794835875, 202624138174062210276, 191123705727390139088, 178693570103525464434, 165953318329387176924, 153337912537045623305, 141140177512828650428, 129546239092791136494, 118663983613065602653, 108545268531508917888, 99202864104463321674, 90623127360124213562, 82775317963843712784, 75618329343488006612, 69105465209322609893, 63187759902484512569, 57816228316272268963, 52943338934397377592, 48523930352988217444, 44515734829556281987, 40879628996569380048, 37579699144056801840, 34583184046551347677, 31860340238081583005, 29384261374710665431, 27130673659754359427, 25077722316670104290, 23205759077667431722, 21497137086368646468, 19936017098627664800, 18508187116935736306, 17200896397181353305, 16002703965370680243, 14903341262014827993, 13893588210221106225, 12965161820004892056, 12110616352699576738, 11323254044597519649, 10597045406059002361, 9926558155720177220, 9306893908246528841, 8733631800823918621, 8202778313182835300, 7710722605064190245, 7254196761526253341, 6830240399084630299, 6436169143683179111, 6069546544627630993], [14614271707851050888, 14604700158161648429, 14576111203267716260, 14528873814256314428, 14463577095578642119, 14380995377194678707, 14282046091442237962, 14167745267795078177, 14039164882308435108, 13897395150029432549, 13743513528099374530, 13578561007378430318, 13403525379256415661, 13219330613430183696, 13026831229172055243, 12826810506782512891, 12619981484147526920, 12406989847383776452, 12188418007010319061, 11964789823558835392, 11736575595061885097, 11504197038941046777, 11268032093395036500, 11028419432024051454, 10785662634552768016, 10540033990467051126, 10291777934947897929, 10041114130765696544, 9788240218203727987, 9533334259433908171, 9276556905408089452, 9018053313215291142, 8757954840664142971, 8496380543045321211, 8233438494923452752, 7969226957606439658, 7703835410771503394, 7437345464668666297, 7169831667416064856, 6901362220166490362, 6631999611365099163, 6361801179929389687, 6090819615954057652, 5819103406462211356, 5546697232776562302, 5273642325255467022, 4999976780415538213, 4725735844832363873, 4450952169662181337, 4175656039149822903, 3899875576072699752, 3623636926708921952, 3346964427602762008, 3069880756126357382, 2792407066597418888, 2514563113504084636, 2236367363205877072, 1957837095320473792, 1678988494866656975, 1399836736111739516, 1120396058964712729, 840679838662363518, 560700649412976359, 280470322589504508], [68851321300133535966, 67615047564495449537, 65635091803549166716, 63020968833191339590, 59906198074256224724, 56433785124789826672, 52743126017613976404, 48960033349784369447, 45190551775990432386, 41518354451018133077, 38004972240526981839, 34691913882120438810, 31603794971579184783, 28751786604377719610, 26136922159249994033, 23753003104860273143, 21588996693188175140, 19630917782752435879, 17863242965566648427, 16269930096970392876, 14835121658291366717, 13543604853508276281, 12381090870825999243, 11334363936142967126, 10391339604321528068, 9541062065557633689, 8773662348877348410, 8080293110651111635, 7453050980995476614, 6884893937972219887, 6369558630757254085, 5901480753811668988, 5475720300299112776, 5087892649329589599, 4734105856799460676, 4410904140197473797, 4115217312239392912, 3844315781869039120, 3595770671934267736, 3367418577956743576, 3157330495917586321, 2963784467844529516, 2785241524689390106, 2620324541492514413, 2467799656851572354, 2326559945163260771, 2195611064735247908, 2074058636979846751, 1961097141180381947, 1856000135686881446, 1758111639920965256, 1666838532410933845, 1581643838444976936, 1502040797051389406, 1427587611120861315, 1357882796800620145, 1292561059022691270, 1231289629370788732, 1173765010615852188, 1119710079314062164, 1068871504000703444, 1021017441849495528, 975935481305976922, 933430802237742545], 614891469123651721, 24646910822645192544, 18992310719930131192, 18949261227102097286, 18949261227102097287, 14748858955579758079⟩
set_option maxRecDepth 100000 in
def SH2b_t6 : List TCell := [⟨0, 1844674407370955161, 7, 14614271707851050888, 14110884367864180033, 34⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14238108735277426685, 13158204598314579599, 36⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13256860256610475559, 11847318586672112241, 35⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11919499698081295569, 10339526297053026547, 32⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10391381066725546857, 8721181702549951743, 28⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8757954840664142971, 7037096307257627325, 25⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7062554945564125963, 5311526409347116892, 21⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5328303334087514392, 3558380099675447302, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3568336386202021069, 1786084615191338989, 13⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1790565142085130773, 1192051874481047607, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1194942047376555198, 795259567636365442, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 797145504416276678, 530411779062460703, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 531651526780160101, 353711595835555018, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 354530471340103579, 235853469973994371, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 236396049903442807, 157255606815878255, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 157615857826067151, 104846592567847567, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 105086112946025170, 69901981648568189, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 70061375700122242, 46603047957137103, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 46709183464225824, 31069820499455875, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31140521893968486, 0, 7⟩]
set_option maxRecDepth 100000 in
def SH2b_a7 : ACell := ⟨4519457883577909248, 4611686018427387904, [0, 1150676280461235096, 2288037005217618225, 3399523441789621688, 4473992603802417233, 5502202461966283809, 6477084265261166352, 7393802451084216400, 8249634742471189717, 9043723616761405576, 9776754805576004674, 10450612206177618545, 11068046444225730969, 11632380769886284807, 12147265972709018523, 12616486965957891082, 13043817825332782212, 13432918899681300283, 13787268420063093581, 14110121110779780755, 14404487082937852852, 14673125367550090667, 14918547570314911221, 15143028166113778292, 15348618836104906050, 15537164968607778000, 15710323006494997268, 15869577749728705555, 16016259036523327577, 16151557453893600670, 16276538888567251425, 16392157839302697200, 16499269484942379435, 16598640549361745102, 16690959032607755263, 16776842892702460984, 16856847768998076170, 16931473838610374867, 17001171894449185487, 17066348728186396828, 17127371895165112541, 17184573931436487108, 17238256086255203877, 17288691626747173366, 17336128765246537125, 17380793254068816547, 17422890687276995374, 17462608544308197531, 17500118006140547654, 17535575570960956305, 17569124493007007043, 17600896065359613099, 17631010764917622352, 17659579275552749814, 17686703403487344608, 17712476897225789915, 17736986182873167975, 17760311024365681272, 17782525116992645680, 17803696621588849169, 17823888645900396549, 17843159678860793528, 17861563982842937537, 17879151948364642335], [14393784127433126055, 14366893399311986220, 14322417982440222472, 14260851424620204930, 14182847029246130271, 14089185739451261327, 13980741451024813414, 13858446852115779667, 13723262213992575881, 13576148705558620640, 13418046972795270128, 13249861043126038361, 13072447139235187852, 12886606713856170146, 12693082909258454896, 12492559653493882134, 12285662683507416021, 12072961896336840708, 11854974548601782512, 11632168936154623653, 11404968282542406280, 11173754644261811377, 10938872703117259681, 10700633363270115797, 10459317105320615479, 10215177074541681021, 9968441897478111798, 9719318232463699200, 9467993066741480172, 9214635777002073945, 8959399972192842549, 8702425138071286094, 8443838102669957349, 8183754340957079108, 7922279135761905063, 7659508610654624709, 7395530649039555690, 7130425712310102464, 6864267568569236717, 6597123942165566648, 6329057093144848115, 6060124334673847708, 5790378495556058147, 5519868334121775592, 5248638909031464023, 4976731911873237565, 4704185965854519612, 4431036894376483528, 4157317962830151779, 3883060096557988424, 3608292077578038368, 3333040722363349514, 3057331042702378729, 2781186391431726626, 2504628594626802584, 2227678071655310692, 1950353944339628267, 1672674136334471149, 1394655463703300426, 1116313717568625039, 837663739615863440, 558719491146149273, 279494116299009881, 0], [0, 69534176347883767, 270493122234683328, 587337370271412610, 1000328952526528993, 1487309770177871988, 2025509355696275680, 2593128367738678772, 3170534137668829184, 3741007908865243822, 4291070206753011919, 4810465588187189106, 5291909706145427619, 5730698067016386439, 6124257815400530064, 6471700753510367640, 6773413839565225984, 7030705725799735641, 7245515317744753840, 7420180380540987587, 7557259862514393287, 7659401760519375785, 7729248086965632226, 7769369120216841405, 7782220156096217088, 7770115134623330215, 7735212626938427189, 7679510651497992903, 7604847616925932937, 7512907361606240298, 7405226792133078543, 7283205034854099877, 7148113328562451251, 7001105121841206450, 6843226012825768063, 6675423296423843902, 6498554975709212207, 6313398159227094040, 6120656811221643504, 5920968852584178673, 5714912630594284579, 5503012788251215135, 5285745571368321705, 5063543615244798239, 4836800253815951090, 4605873393568563379, 4371088992803277763, 4132744184464949241, 3891110078048108544, 3646434273226811653, 3398943114996600754, 3148843717342396553, 2896325779816389903, 2641563218956470763, 2384715634213594895, 2125929625989461811, 1865339981510134494, 1603070742568179383, 1339236167644141307, 1073941599554839262, 807284248557698868, 539353899753844304, 270233552665165839, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 59971710690285160540, 109529563837413597814, 145837951901757555526, 170483338840316859522, 185368326769804439956, 192434373894031810795, 193486370186184827643, 190099717311866281794, 183586400492094812968, 174998677646086180017, 165153723577603894604, 154667597831818424631, 143991178802549636900, 133443896820399729930, 123243264735702998920, 113529555402823221316, 104385743097061133078, 95853208200943837790, 87943850136223406482, 80649264991801429375, 73947587670618992617, 67808513636046813872, 62196925047169036459, 57075461808955348042, 52406304838736766512, 48152377988904453200, 44278125988585493751, 40749987046081990628, 37536648700441101750, 34609152480602140271, 31940895463784490419, 29507563691178017493, 27287022597730559811, 25259182348659452402, 23405850627188832983, 21710581507130806703, 20158526204811242998, 18736289460700407547, 17431793843649905407, 16234153243940194014, 15133556109225681943, 14121158493712431029, 13188986671787601850, 12329848865913324313, 11537255520485078912, 10805347493406750441, 10128831517094478485, 9502922287303658731, 8923290562123116570, 8386016687978511492, 7887549009813118236, 7424666665501983090, 6994446307791125632, 6594232339179830819, 6221610285264053403], [14472852836352221945, 14463671154765878475, 14436237129613492808, 14390877214047042820, 14328114373589270880, 14248639324813428366, 14153275428474759361, 14042941032937067269, 13918612705210081047, 13781291981708625689, 13631977284863779007, 13471641713409459428, 13301216666630822245, 13121580759617471010, 12933553214484007618, 12737890822596734682, 12535287605987207676, 12326376409175219647, 12111731785270703778, 11891873675893216483, 11667271508017514304, 11438348435456091112, 11205485536716614369, 10969025845760867612, 10729278140441442882, 10486520448192719551, 10241003252851442709, 9992952402839698542, 9742571731456164937, 9490045406338894950, 9235540028541712970, 8979206503041842743, 8721181702549951747, 8461589945712188266, 8200544309518224649, 7938147794194092621, 7674494357220728211, 7409669831480667611, 7143752740959729403, 6876815025954664311, 6608922688380522112, 6340136366539831878, 6070511847608929115, 5800100525109520496, 5528949807757816732, 5257103485309936725, 4984602056341013026, 4711483022296864727, 4437781151632075054, 4163528717388302307, 3888755711163896364, 3613490036073390766, 3337757680986946559, 3061582878069803698, 2784988245405369874, 2507994916278462135, 2230622656513665568, 1952889971104512909, 1674814201229367298, 1396411612627024294, 1117697476196979413, 838686141594156021, 559391104504023847, 279825068210042074], [70451979759255525989, 69236142752803260501, 67285901540370561355, 64705251650971042066, 61621661898117692456, 58172618034046815009, 54493302379787569127, 50707000258398378915, 46918923085781634937, 43213345477629490950, 39653439297438535977, 36282975844121016532, 33129088845297173537, 30205444728869563430, 27515364610397392036, 25054627208013348727, 22813826438909502496, 20780256134459902193, 18939353083121127131, 17275758628322564943, 15774068393024134290, 14419337499283345060, 13197400656525557775, 12095056382433399105, 11100154509655606293, 10201617079047782127, 9389415133295903126, 8654517844100407562, 7988825689924395391, 7385095836377165994, 6836865233813146083, 6338375032299797364, 5884498549617938841, 5470674073532343949, 5092843125845350147, 4747394379247939234, 4431113136179408672, 4141136105662146692, 3874911115793511852, 3630161352071043077, 3404853697792684337, 3197170760306941212, 3005486187483082216, 2828342906676738083, 2664433949817255326, 2512585560505847116, 2371742310581799958, 2240953983521344456, 2119364009748719209, 2006199264220066107, 1900761059435621687, 1802417187410418132, 1710594882225098622, 1624774590761161702, 1544484453290012090, 1469295407926038918, 1398816843757699871, 1332692736913010026, 1270598212058616096, 1212236479021360599, 1157336100489325990, 1105648552212644156, 1056946041886092425, 1011019557046422532], 614891469123651721, 24813438833504047106, 19014468566160273243, 18992310719930131191, 18992310719930131192, 14615350329359504936⟩
set_option maxRecDepth 100000 in
def SH2b_t7 : List TCell := [⟨0, 1844674407370955161, 7, 14472852836352221945, 14047530716562390604, 31⟩, ⟨1844674407370955161, 3689348814741910323, 13, 14110884367864180037, 13108628862155753571, 33⟩, ⟨3689348814741910323, 5534023222112865484, 20, 13158204598314579603, 11810784719999122085, 33⟩, ⟨5534023222112865484, 7378697629483820646, 26, 11847318586672112245, 10313156789197629080, 30⟩, ⟨7378697629483820646, 9223372036854775808, 32, 10339526297053026551, 8702425138071286094, 27⟩, ⟨9223372036854775808, 11068046444225730969, 39, 8721181702549951747, 7024084918249064691, 25⟩, ⟨11068046444225730969, 12912720851596686131, 45, 7037096307257627329, 5302940287962452266, 21⟩, ⟨12912720851596686131, 14757395258967641292, 52, 5311526409347116896, 3553279648035015737, 17⟩, ⟨14757395258967641292, 16602069666338596454, 58, 3558380099675447306, 1783787641178846107, 13⟩, ⟨16602069666338596454, 17216960109251395584, 60, 1786084615191338993, 1190569909129245301, 9⟩, ⟨17216960109251395584, 17626887730900238336, 62, 1192051874481047611, 794292414149008807, 8⟩, ⟨17626887730900238336, 17900173545007218688, 63, 795259567636365446, 529775956491727483, 7⟩, ⟨17900173545007218688, 18082363721241329664, 63, 530411779062460707, 353291602211208291, 7⟩, ⟨18082363721241329664, 18203823472226861056, 64, 353711595835555022, 235575176491214629, 7⟩, ⟨18203823472226861056, 18284797006054424576, 64, 235853469973994375, 157070827204468349, 7⟩, ⟨18284797006054424576, 18338778628931715072, 64, 157255606815878259, 104723736218192574, 7⟩, ⟨18338778628931715072, 18374766744020451328, 64, 104846592567847571, 69820223429849461, 7⟩, ⟨18374766744020451328, 18398759187250151424, 64, 69901981648568193, 46548607372475083, 7⟩, ⟨18398759187250151424, 18414753782899408896, 64, 46603047957137107, 31033555146941246, 7⟩, ⟨18414753782899408896, 18446744073709551616, 64, 31069820499455879, 0, 7⟩]
def SH2b_L : List (ACell × List TCell) := [(SH2b_a0, SH2b_t0), (SH2b_a1, SH2b_t1), (SH2b_a2, SH2b_t2), (SH2b_a3, SH2b_t3), (SH2b_a4, SH2b_t4), (SH2b_a5, SH2b_t5), (SH2b_a6, SH2b_t6), (SH2b_a7, SH2b_t7)]

set_option maxRecDepth 100000 in
theorem SH2b_pre0 : cellPre SH2b_a0 SH2b_t0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre1 : cellPre SH2b_a1 SH2b_t1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre2 : cellPre SH2b_a2 SH2b_t2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre3 : cellPre SH2b_a3 SH2b_t3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre4 : cellPre SH2b_a4 SH2b_t4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre5 : cellPre SH2b_a5 SH2b_t5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre6 : cellPre SH2b_a6 SH2b_t6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_pre7 : cellPre SH2b_a7 SH2b_t7 = true := by decide +kernel
def SH2b_S0_0 : List (ACell × List TCell) := [(SH2b_a0, SH2b_t0)]
def SH2b_S0_1 : List (ACell × List TCell) := [(SH2b_a1, SH2b_t1)]
def SH2b_S0_2 : List (ACell × List TCell) := [(SH2b_a2, SH2b_t2)]
def SH2b_S0_3 : List (ACell × List TCell) := [(SH2b_a3, SH2b_t3)]
def SH2b_S0_4 : List (ACell × List TCell) := [(SH2b_a4, SH2b_t4)]
def SH2b_S0_5 : List (ACell × List TCell) := [(SH2b_a5, SH2b_t5)]
def SH2b_S0_6 : List (ACell × List TCell) := [(SH2b_a6, SH2b_t6)]
def SH2b_S0_7 : List (ACell × List TCell) := [(SH2b_a7, SH2b_t7)]
theorem SH2b_split0 : SH2b_L = SH2b_S0_0 ++ SH2b_S0_1 ++ SH2b_S0_2 ++ SH2b_S0_3 ++ SH2b_S0_4 ++ SH2b_S0_5 ++ SH2b_S0_6 ++ SH2b_S0_7 := rfl
set_option maxRecDepth 100000 in
theorem SH2b_c0_0 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_0) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_1 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_1) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_2 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_2) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_3 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_3) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_4 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_4) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_5 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_5) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_6 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_6) zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c0_7 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S0_7) zc zs 10 0 c s) = true := by decide +kernel
def SH2b_S10_0 : List (ACell × List TCell) := [(SH2b_a0, SH2b_t0), (SH2b_a1, SH2b_t1), (SH2b_a2, SH2b_t2)]
def SH2b_S10_1 : List (ACell × List TCell) := [(SH2b_a3, SH2b_t3), (SH2b_a4, SH2b_t4), (SH2b_a5, SH2b_t5)]
def SH2b_S10_2 : List (ACell × List TCell) := [(SH2b_a6, SH2b_t6), (SH2b_a7, SH2b_t7)]
theorem SH2b_split10 : SH2b_L = SH2b_S10_0 ++ SH2b_S10_1 ++ SH2b_S10_2 := rfl
set_option maxRecDepth 100000 in
theorem SH2b_c10_0 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S10_0) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c10_1 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S10_1) zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c10_2 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S10_2) zc zs 10 10 c s) = true := by decide +kernel
def SH2b_S20_0 : List (ACell × List TCell) := [(SH2b_a0, SH2b_t0), (SH2b_a1, SH2b_t1), (SH2b_a2, SH2b_t2), (SH2b_a3, SH2b_t3), (SH2b_a4, SH2b_t4)]
def SH2b_S20_1 : List (ACell × List TCell) := [(SH2b_a5, SH2b_t5), (SH2b_a6, SH2b_t6), (SH2b_a7, SH2b_t7)]
theorem SH2b_split20 : SH2b_L = SH2b_S20_0 ++ SH2b_S20_1 := rfl
set_option maxRecDepth 100000 in
theorem SH2b_c20_0 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S20_0) zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_c20_1 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S20_1) zc zs 10 20 c s) = true := by decide +kernel
def SH2b_S30_0 : List (ACell × List TCell) := [(SH2b_a0, SH2b_t0), (SH2b_a1, SH2b_t1), (SH2b_a2, SH2b_t2), (SH2b_a3, SH2b_t3), (SH2b_a4, SH2b_t4), (SH2b_a5, SH2b_t5), (SH2b_a6, SH2b_t6), (SH2b_a7, SH2b_t7)]
theorem SH2b_split30 : SH2b_L = SH2b_S30_0 := rfl
set_option maxRecDepth 100000 in
theorem SH2b_c30_0 : (match rot SH2b_z0c SH2b_z0s SH2b_z0c SH2b_z0s, zpow SH2b_z0c SH2b_z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => sCentres (prepAll SH2b_S30_0) zc zs 9 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_gm : (SH2b_L.all fun x => x.2.all fun t => decide (t.G ≤ 39)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem SH2b_cov : aCover 3228180212899171532 4611686018427387904 SH2b_L = true := by decide +kernel

theorem SH2b_preAll : ∀ x ∈ SH2b_L, cellPre x.1 x.2 = true := by
  intro x hx
  simp only [SH2b_L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SH2b_pre0
  · exact SH2b_pre1
  · exact SH2b_pre2
  · exact SH2b_pre3
  · exact SH2b_pre4
  · exact SH2b_pre5
  · exact SH2b_pre6
  · exact SH2b_pre7

theorem SH2b_gmAll : ∀ x ∈ SH2b_L, ∀ t ∈ x.2, t.G ≤ 39 := by
  intro x hx t ht
  have h1 := List.all_eq_true.1 SH2b_gm x hx
  have h2 := List.all_eq_true.1 h1 t ht
  simpa using h2

set_option maxRecDepth 100000 in
theorem SH2b_cenAll : ∀ x ∈ SH2b_L, ∀ t ∈ x.2, ∀ g : ℕ, g < t.G → ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧
    wu.length = 64 ∧ offOK (aqv x.1 t * min x.1.Mb (kap x.1.a2 g) + kcv x.1 t * D) (cvOf x.1 t) wu = true := by
  intro x hx t ht g hg
  have hGM : t.G ≤ 39 := SH2b_gmAll x hx t ht
  rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 39) by omega) with h | h | h | h
  · rw [SH2b_split0] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_0 10 0 SH2b_c0_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_1 10 0 SH2b_c0_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_2 10 0 SH2b_c0_2 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_3 10 0 SH2b_c0_3 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_4 10 0 SH2b_c0_4 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_5 10 0 SH2b_c0_5 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_6 10 0 SH2b_c0_6 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S0_7 10 0 SH2b_c0_7 x hx t ht g (by omega) (by omega) hg
  · rw [SH2b_split10] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx | hx
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S10_0 10 10 SH2b_c10_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S10_1 10 10 SH2b_c10_1 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S10_2 10 10 SH2b_c10_2 x hx t ht g (by omega) (by omega) hg
  · rw [SH2b_split20] at hx
    simp only [List.mem_append, or_assoc] at hx
    rcases hx with hx | hx
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S20_0 10 20 SH2b_c20_0 x hx t ht g (by omega) (by omega) hg
    · exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S20_1 10 20 SH2b_c20_1 x hx t ht g (by omega) (by omega) hg
  · rw [SH2b_split30] at hx
    exact slice_range_sound SH2b_z0c SH2b_z0s SH2b_base_cos SH2b_base_sin SH2b_S30_0 9 30 SH2b_c30_0 x hx t ht g (by omega) (by omega) hg

theorem SH2b_cover : WDB234SI.CellsCover (7 / 40) (1 / 4) :=
  cover_of_kernel2 SH2b_L 3228180212899171532 4611686018427387904 (7 / 40) (1 / 4) (by norm_num [vz, D]) (by norm_num [vz, D]) SH2b_preAll SH2b_cenAll SH2b_cov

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



theorem mo234Case1Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH2a_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)


theorem mo234Case2Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro m hm a h1 h2 hout g z hz hzg ξ hξ
  exact WDB234SA.gl_hub_range WDG234SK.SH2b_cover hm (lt_of_lt_of_le (by norm_num) h1) (h1) h2 hout hz hzg (by linarith)


theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H2_R1.main mo234Case1Proof mo234Case2Proof
