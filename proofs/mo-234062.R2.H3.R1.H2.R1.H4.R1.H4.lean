import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! # mo-234062.R2.H3.R1.H2.R1.H4.R1.H4 (Huber lemma, a ≥ 16 / 9) ⇐ 2 a-ranges (wDG run 16: heavy last hat range split in two leaves)
Each hypothesis is the Huber inequality (H2 of mo-234062.R2.H3.R1, ξ ≥ 157/50) on one a-range; every range is one leaf file =
kernel-checked quadrature data in the HAT form b = 1/a (data wDB run 15, checker + soundness wDG runs 12–14) + its soundness proof.
wDG, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 16 / 9 ≤ a → a ≤ 32 / 9 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 32 / 9 ≤ a →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 m hm a hlo
  rcases le_total a (32 / 9) with ha1 | ha1
  · exact h1 m hm a hlo ha1
  exact h2 m hm a ha1

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1



/-! # mo-234062.R2.H3.R1.H2.R1.H4.R1.H4.R1.H1 — the Huber lemma on a ∈ [16 / 9, 32 / 9], HAT form b = 1/a ∈ [9/32, 9/16], every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50
Quadrature route (wDG runs 12-14) on the hat profile ĝ = a·g = (1 − t²)(1 + 1/(2m(1 + b²t²)))/(√(1+b²) + √(1+b²t²)) (data: wDB run 15;
op sequence profIvB = wDB hatform.py): per b-subcell, kernel-checked enclosures of G1'' and F2 = 2 G2'' on 64 t-pieces, block configurations
for t_z, scaled last pieces, xi-steps at the centres (13 + 2g)/4, Abel / total-variation tail; soundness: interval arithmetic (wDJ, verbatim),
trig rotations, Taylor xi-step, the two-IBP Huber identity, IVT for t_z, concavity in z, h_z(ĝ/a) = h_{az}(ĝ)/a². Kit = S2.lean of wDJ
(credit wDJ) + wDG soundness parts 1-6. -/
/-!
# Lemma C (τ → 0), actual outer profile — Lean-ready statement + split glue (wDG run 8)

Profile (wDH7.2): for `m ≥ 30`, `ε = 1/m`, `β = m/(m+1)`, `c = √(1+a²)`, `R = √(a²+t²)`,
`g(t) = (c − R)(1 + a²/(2 m R²))`, `F(t) = (1 − β t) g(t)²` on `[0,1]`.
Lemma C: `∫₀¹ F(t) cos(ξ t) dt ≥ 0` for all real `ξ`
(equivalently `I(ξ) = ∫₀¹ F''(t)(1 − cos ξt) dt = ξ² ∫₀¹ F cos ξt ≥ 0`, two integrations by parts, `F(1) = F'(1) = 0`),
in the outer regime `a·m ≥ L0(m) = (2/3)(0.52 m)^{1/4}` ⟺ `2025 a⁴ m³ ≥ 208`.
Split used by the proof: END 1 (`0 ≤ ξ ≤ 157/50 < π`, all `a`), small `a ≤ 1/2` (R1d/R1e, wDH),
window `1/2 ≤ a ≤ 10` (Route A-2D certificate, wDG run 8: .oma/scratch/wDG/r8/final_cert.json),
large `a ≥ 10` (by hand, wDG run 8 N27 after wDH6.1/7.2d), and evenness in `ξ`.
-/

namespace WDG234LC

/-- actual outer profile `g(t) = (√(1+a²) − √(a²+t²)) (1 + a²/(2 m (a²+t²)))` -/
noncomputable def gprof (m : ℕ) (a t : ℝ) : ℝ :=
  (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))

/-- `F(t) = (1 − (m/(m+1)) t) g(t)²` -/
noncomputable def Fprof (m : ℕ) (a t : ℝ) : ℝ :=
  (1 - (m : ℝ) / ((m : ℝ) + 1) * t) * gprof m a t ^ 2

/-- cosine form of Lemma C at one `(m, a, ξ)` -/
def LemmaCcos (m : ℕ) (a ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, Fprof m a t * Real.cos (ξ * t)

/-- LEMMA C (τ → 0), outer regime `a·m ≥ L0(m)`, every real `ξ` -/
def LemmaC : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, LemmaCcos m a ξ

/-- END 1 piece: `0 ≤ ξ ≤ 157/50` (`< π`), every `a > 0` -/
def LemmaC_end1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 157 / 50 → LemmaCcos m a ξ

/-- small-`a` piece (wDH R1d/R1e + corner): `0 < a ≤ 1/2`, outer regime, `ξ ≥ 157/50` -/
def LemmaC_small : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- WINDOW piece (wDG run 8, Route A-2D certificate): `1/2 ≤ a ≤ 10`, `ξ ≥ 157/50` -/
def LemmaC_window : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 10 → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- large-`a` piece (by hand, dossier wDG N27): `a ≥ 10`, `ξ ≥ 157/50` -/
def LemmaC_large : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 10 ≤ a → ∀ ξ : ℝ, 157 / 50 ≤ ξ → LemmaCcos m a ξ

/-- evenness in `ξ` -/
theorem lemmaCcos_neg (m : ℕ) (a ξ : ℝ) : LemmaCcos m a (-ξ) ↔ LemmaCcos m a ξ := by
  unfold LemmaCcos
  have h : (fun t => Fprof m a t * Real.cos (-ξ * t)) = (fun t => Fprof m a t * Real.cos (ξ * t)) := by
    funext t; rw [neg_mul, Real.cos_neg]
  rw [h]

/-- GLUE: the four pieces give Lemma C -/
theorem lemmaC_of_split (h1 : LemmaC_end1) (h2 : LemmaC_small) (h3 : LemmaC_window)
    (h4 : LemmaC_large) : LemmaC := by
  intro m hm a ha hL ξ
  have key : ∀ x : ℝ, 0 ≤ x → LemmaCcos m a x := by
    intro x hx
    rcases le_or_gt x (157 / 50) with hx1 | hx1
    · exact h1 m hm a ha x hx hx1
    · rcases le_or_gt a (1 / 2) with ha1 | ha1
      · exact h2 m hm a ha ha1 hL x hx1.le
      · rcases le_or_gt a 10 with ha2 | ha2
        · exact h3 m hm a ha1.le ha2 x hx1.le
        · exact h4 m hm a ha2.le x hx1.le
  rcases le_or_gt 0 ξ with hξ | hξ
  · exact key ξ hξ
  · have := key (-ξ) (by linarith)
    exact (lemmaCcos_neg m a ξ).mp this

/-! ## END 1, proved: `0 ≤ ξ ≤ 157/50 (< π)` (universal END 1, wDH5.24): `F ≥ 0` decreasing on `[0,1]` ⇒
`∫₀¹ F cos ξt ≥ ∫₀¹ F cos πt = ∫₀^{1/2} (F t − F (1−t)) cos πt ≥ 0`. -/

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

/-! ## Fixed-point interval arithmetic (scale `D = 2^64`), kernel-evaluable -/

/-- fixed-point scale `D = 2^64` -/
def D : ℤ := 18446744073709551616

/-- floor / ceiling division by `D` -/
def fd (p : ℤ) : ℤ := p / D
def cd (p : ℤ) : ℤ := -((-p) / D)

/-- an interval `[lo/D, hi/D]` -/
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
/-- inverse of a positive interval -/
def Iz.inv (I : Iz) : Option Iz :=
  if 0 < I.lo then some ⟨(D * D) / I.hi, -((-(D * D)) / I.lo)⟩ else none
/-- square root of a nonnegative interval -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then isqrtAux n f ((x + n / x) / 2) else x
/-- Newton integer square root (any result is fine: `sqLo`/`sqHi` check it) -/
def isqrt (n : ℕ) : ℕ := isqrtAux n 80 (1 <<< (n.log2 / 2 + 1))
def sqLo (n : ℕ) : ℕ := if isqrt n * isqrt n ≤ n then isqrt n else 0
def sqHi (n : ℕ) : ℕ :=
  if n ≤ isqrt n * isqrt n then isqrt n else if n ≤ (isqrt n + 1) * (isqrt n + 1) then isqrt n + 1 else n + 1
def Iz.sqrt (I : Iz) : Option Iz :=
  if 0 ≤ I.lo then some ⟨(sqLo (I.lo.toNat * D.toNat) : ℤ), (sqHi (I.hi.toNat * D.toNat) : ℤ)⟩ else none
/-- the integer constant `k` -/
def Iz.c (k : ℤ) : Iz := ⟨k * D, k * D⟩
def Iz.half : Iz := ⟨D / 2, D / 2⟩
/-- upper bound of `|x|` -/
def Iz.absUp (I : Iz) : ℤ := max I.hi (-I.lo)

/-- interval enclosure of `F''` (straight-line program; mirrors `F2s`) -/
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

/-- the `t`-piece `[i/N, (i+1)/N]` (`N` divides `D`) -/
def tpiece (N i : ℕ) : Iz := ⟨(i : ℤ) * (D / N), ((i : ℤ) + 1) * (D / N)⟩

/-- `lo_i ≤ (F''-enclosure on piece i).lo` for every piece -/
def losOK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match F2iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOK N A E B (i + 1) ls

/-- rotation `(C + iS)(c + is)` -/
def rot (C S c s : Iz) : Iz × Iz := ((C.mul c).sub (S.mul s), (S.mul c).add (C.mul s))

/-- `[(C_1,S_1), …, (C_k,S_k)]`, `(C_{j+1}, S_{j+1}) = rot (C_j, S_j) (c, s)` -/
def rowAux (c s : Iz) : ℕ → Iz → Iz → List (Iz × Iz)
  | 0, _, _ => []
  | k + 1, C, S => match rot C S c s with
    | (C', S') => (C', S') :: rowAux c s k C' S'

/-- `[l_0 − l_1, …, l_{n−2} − l_{n−1}, l_{n−1}]` -/
def diffs : List ℤ → List ℤ
  | [] => []
  | [l] => [l]
  | l :: l' :: ls => (l - l') :: diffs (l' :: ls)

/-- exact integer × interval (scale `D · D`) -/
def smul (k : ℤ) (I : Iz) : Iz := if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- `(Σ d_j S_j, Σ j d_j C_j)` over `j = i, i+1, …` (exact, scale `D²`) -/
def accT : ℕ → List ℤ → List (Iz × Iz) → Iz × Iz
  | _, [], _ => (Iz.pt 0, Iz.pt 0)
  | _, _ :: _, [] => (Iz.pt 0, Iz.pt 0)
  | j, d :: ds, cs :: rs => match accT (j + 1) ds rs with
    | (T1, T2) => ((smul d cs.2).add T1, (smul ((j : ℤ) * d) cs.1).add T2)

/-- sum and `Σ |l_i| ((i+1)³ − i³)` -/
def sumL : List ℤ → ℤ
  | [] => 0
  | l :: ls => l + sumL ls
def absL : List ℤ → ℤ
  | [] => 0
  | l :: ls => |l| + absL ls
def s3L : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, l :: ls => |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + s3L (i + 1) ls

/-- the check at the centre `x = k/4` (ξ-cell `[x − 1/4, x + 1/4]`) for one `a`-cell with lower bounds `los`, given the trig row:
`J(x) − |J'(x)|/4 − L/32 > 0` multiplied by `96 N³ k² D²` -/
def centreOK (N : ℕ) (los : List ℤ) (k : ℤ) (row : List (Iz × Iz)) : Bool :=
  match accT 1 (diffs los) row with
  | (T1, T2) => decide (0 < 96 * (N : ℤ) ^ 2 * k ^ 2 * D * sumL los - 384 * (N : ℤ) ^ 3 * k * T1.hi
      - 96 * (N : ℤ) ^ 2 * k * T2.absUp - 384 * (N : ℤ) ^ 3 * T1.absUp - k ^ 2 * D * s3L 0 los)

/-- a cell: `a`-box, lower bounds, number of centres -/
structure Cell where
  A : Iz
  los : List ℤ
  G : ℕ

/-- the fixed `ε`- and `β`-boxes: `[0, 1/30]`, `[30/31, 1]` (outward) -/
def Ebox : Iz := ⟨0, 614891469123651721⟩
def Bbox : Iz := ⟨17851687813267308015, 18446744073709551616⟩

/-- per-cell checks: lower bounds, positivity of `A`, tail `A·(3 + G/2) ≥ V` -/
def cellPre (N : ℕ) (cl : Cell) : Bool :=
  losOK N cl.A Ebox Bbox 0 cl.los && decide (0 < sumL cl.los) &&
  decide (2 * (N : ℤ) * absL (diffs cl.los) ≤ sumL cl.los * (6 + (cl.G : ℤ)))

/-- centres `g, g+1, …` (`k` of them); `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)`, `(zc, zs) ∋ (cos, sin)(2θ₀)`, `θ₀ = 1/(4N)` -/
def centres (N : ℕ) (cells : List Cell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    (cells.all fun cl => decide (cl.G ≤ g) || centreOK N cl.los (13 + 2 * (g : ℤ)) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => centres N cells zc zs k (g + 1) c' s')

/-- `(cos, sin)(k θ)` from `(cos, sin) θ` -/
def zpow (c s : Iz) : ℕ → Iz × Iz
  | 0 => (Iz.c 1, Iz.pt 0)
  | k + 1 => match zpow c s k with
    | (C, S) => rot C S c s

/-- the whole check of a group of `a`-cells; `(z0c, z0s) ∋ (cos, sin)(1/(4N))`, `GM` = max centres -/
def groupOK (N GM : ℕ) (z0c z0s : Iz) (cells : List Cell) : Bool :=
  (cells.all fun cl => cellPre N cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => centres N cells zc zs GM 0 c s)

/-! ## Soundness of the fixed-point interval arithmetic -/

/-- real value of a fixed-point integer -/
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
lemma mem_half : Iz.half.mem (1 / 2) := by
  unfold Iz.mem Iz.half vz; norm_num [D]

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

/-- `vz (p / q) ≤ vz p / vz q`-type bounds: `⌊P/q⌋/D ≤ P/(q D)` and `P/(qD) ≤ ⌈P/q⌉/D` for `q > 0` -/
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

lemma mem_inv {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.inv = some J) : J.mem x⁻¹ := by
  unfold Iz.inv at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hlo : (0 : ℝ) < vz I.lo := by unfold vz; exact div_pos (by exact_mod_cast hc) D_pos
  have hhiZ : 0 < I.hi := by
    by_contra hh; push_neg at hh
    have : vz I.hi ≤ 0 := by unfold vz; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh) D_pos.le
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le hlo h1
  unfold Iz.mem
  constructor
  · refine le_trans (ediv_le _ _ hhiZ) ?_
    have e : (((D * D : ℤ) : ℝ)) / (((I.hi : ℤ) : ℝ) * D) = (vz I.hi)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hx0 h2
  · refine le_trans ?_ (le_cdiv _ _ hc)
    have e : (((D * D : ℤ) : ℝ)) / (((I.lo : ℤ) : ℝ) * D) = (vz I.lo)⁻¹ := by
      unfold vz; push_cast; field_simp
    rw [e]
    exact inv_anti₀ hlo h1

lemma isqrt_any_lo (n : ℕ) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp
lemma isqrt_any_hi (n : ℕ) : n ≤ sqHi n * sqHi n := by
  unfold sqHi; split_ifs with h1 h2
  · exact h1
  · exact h2
  · nlinarith

lemma mem_sqrt {x : ℝ} {I J : Iz} (hx : I.mem x) (h : I.sqrt = some J) : J.mem (Real.sqrt x) := by
  unfold Iz.sqrt at h
  split_ifs at h with hc
  cases h
  obtain ⟨h1, h2⟩ := hx
  have hDp := D_pos
  have hD : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast Int.toNat_of_nonneg D_posZ.le
  have hlo : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc
  have hlo0 : (0 : ℝ) ≤ I.lo := by exact_mod_cast hc
  have hx0 : 0 ≤ x := le_trans (div_nonneg hlo0 hDp.le) h1
  have hhi0 : 0 ≤ I.hi := by
    by_contra hh
    push_neg at hh
    have : vz I.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hh) hDp
    linarith
  have hhi : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi0
  have h1' : (I.lo : ℝ) ≤ x * D := by
    have := (div_le_iff₀ hDp).1 h1; linarith
  have h2' : x * D ≤ (I.hi : ℝ) := by
    have := (le_div_iff₀ hDp).1 h2; linarith
  unfold Iz.mem vz
  push_cast
  constructor
  · set r := sqLo (I.lo.toNat * D.toNat)
    have hs : ((r * r : ℕ) : ℝ) ≤ ((I.lo.toNat * D.toNat : ℕ) : ℝ) := by exact_mod_cast isqrt_any_lo _
    push_cast at hs
    rw [hlo, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.le_sqrt hr0 hx0, div_pow, div_le_iff₀ (pow_pos hDp 2)]
    nlinarith
  · set r := sqHi (I.hi.toNat * D.toNat)
    have hs : ((I.hi.toNat * D.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast isqrt_any_hi _
    push_cast at hs
    rw [hhi, hD] at hs
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hDp.le
    rw [Real.sqrt_le_left hr0, div_pow, le_div_iff₀ (pow_pos hDp 2)]
    nlinarith

/-! ## The profile, its closed-form derivatives, and the IBP identity -/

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
noncomputable def FFf (a e b t : ℝ) : ℝ := (1 - b * t) * (ggf a e t * ggf a e t)
noncomputable def F1f (a e b t : ℝ) : ℝ := -b * (ggf a e t * ggf a e t) + (1 - b * t) * (2 * (ggf a e t * g1f a e t))
noncomputable def F2f (a e b t : ℝ) : ℝ :=
  (1 - b * t) * (2 * (g1f a e t * g1f a e t) + 2 * (ggf a e t * g2f a e t)) - 4 * (b * (ggf a e t * g1f a e t))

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

lemma hd_F (t : ℝ) : HasDerivAt (fun t => FFf a e b t) (F1f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have h := hb.mul ((hd_g ha e t).mul (hd_g ha e t))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F1f
  ring

lemma hd_F1 (t : ℝ) : HasDerivAt (fun t => F1f a e b t) (F2f a e b t) t := by
  have hb : HasDerivAt (fun t : ℝ => 1 - b * t) (-(b * 1)) t := ((hasDerivAt_id' t).const_mul b).const_sub 1
  have hgg := (hd_g ha e t).mul (hd_g ha e t)
  have hgg1 := (hd_g ha e t).mul (hd_g1 ha e t)
  have h := (hgg.const_mul (-b)).add (hb.mul (hgg1.const_mul 2))
  refine h.congr_deriv ?_
  try simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  unfold F2f
  ring

lemma cont_iR : Continuous (fun t => iR a t) := by
  have hR : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop
  exact hR.inv₀ (fun t => (Rr_pos ha t).ne')

lemma cont_Rr : Continuous (fun t => Rr a t) := by unfold Rr; fun_prop

lemma cont_F2 : Continuous (fun t => F2f a e b t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold F2f g1f g2f ggf nnf n1f n2f qf q1f q2f
  fun_prop

end deriv

lemma Rr_one (a : ℝ) : Rr a 1 = cc a := by
  unfold Rr cc; congr 1; ring

lemma FF_one (a e b : ℝ) : FFf a e b 1 = 0 := by
  simp [FFf, ggf, nnf, Rr_one]
lemma F1_one (a e b : ℝ) : F1f a e b 1 = 0 := by
  simp [F1f, ggf, nnf, Rr_one]

/-- two integrations by parts as one FTC (wDG `ibp_cos2`, r10/lean/LargeFull.lean) -/
lemma ibp_cos2 (f f1 f2 : ℝ → ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hc2 : Continuous f2) (h1 : f 1 = 0) (h1' : f1 1 = 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t) = -(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hi1 : IntervalIntegrable (fun t => f t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hcf.mul hcc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => f2 t * Real.cos (ξ * t) / ξ ^ 2) MeasureTheory.volume 0 1 :=
    ((hc2.mul hcc).div_const _).intervalIntegrable 0 1
  have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => f t * Real.sin (ξ * t) / ξ + f1 t * Real.cos (ξ * t) / ξ ^ 2)
      (f t * Real.cos (ξ * t) + f2 t * Real.cos (ξ * t) / ξ ^ 2) t := by
    intro t _
    have hs : HasDerivAt (fun t => Real.sin (ξ * t)) (Real.cos (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).sin
    have hc : HasDerivAt (fun t => Real.cos (ξ * t)) (-Real.sin (ξ * t) * (ξ * 1)) t :=
      ((hasDerivAt_id t).const_mul ξ).cos
    have h := (((hf t).fun_mul hs).div_const ξ).fun_add (((hf1 t).fun_mul hc).div_const (ξ ^ 2))
    refine h.congr_deriv ?_
    field_simp <;> ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hFTC
  simp only [h1, h1', zero_mul, zero_div, add_zero, zero_add, mul_zero, Real.sin_zero, Real.cos_zero,
    mul_one, zero_sub] at hFTC
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  have e1 : ∫ t in (0:ℝ)..1, f t * Real.cos (ξ * t)
      = (-(f1 0) - ∫ t in (0:ℝ)..1, f2 t * Real.cos (ξ * t)) / ξ ^ 2 := by
    rw [sub_div, neg_div]
    linarith [hFTC]
  rw [e1, mul_div_assoc', mul_div_cancel_left₀ _ hξ2]

/-- `ξ² ∫₀¹ F cos ξt = ∫₀¹ F'' (1 − cos ξt)` for the profile -/
lemma ibp_main {a : ℝ} (ha : 0 < a) (e b : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ξ ^ 2 * ∫ t in (0:ℝ)..1, FFf a e b t * Real.cos (ξ * t)
      = ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t)) := by
  rw [ibp_cos2 (fun t => FFf a e b t) (fun t => F1f a e b t) (fun t => F2f a e b t) hξ
    (hd_F ha e b) (hd_F1 ha e b) (cont_F2 ha e b) (FF_one a e b) (F1_one a e b)]
  have hc2 := cont_F2 ha e b
  have hcc : Continuous (fun t : ℝ => Real.cos (ξ * t)) := by fun_prop
  have hftc : ∫ t in (0:ℝ)..1, F2f a e b t = F1f a e b 1 - F1f a e b 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_F1 ha e b t) (hc2.intervalIntegrable 0 1)
  have hi1 : IntervalIntegrable (fun t => F2f a e b t) MeasureTheory.volume 0 1 := hc2.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => F2f a e b t * Real.cos (ξ * t)) MeasureTheory.volume 0 1 :=
    (hc2.mul hcc).intervalIntegrable 0 1
  have e2 : ∫ t in (0:ℝ)..1, F2f a e b t * (1 - Real.cos (ξ * t))
      = (∫ t in (0:ℝ)..1, F2f a e b t) - ∫ t in (0:ℝ)..1, F2f a e b t * Real.cos (ξ * t) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    congr 1; funext t; ring
  rw [e2, hftc, F1_one]
  ring

/-! ## Second-order Taylor bound and the pointwise cosine step (copied verbatim from wDG r10/lean/Chord.lean, WDG234L5, compiled there) -/

lemma hd_tsq' (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/-- one side, `d ≥ 0`: `f'' ≥ −M` ⇒ `f d − f 0 − d f'(0) ≥ −M d²/2` -/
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

/-- SECOND-ORDER TAYLOR BOUND: `|f''| ≤ M` everywhere ⇒ `|f d − f 0 − d f'(0)| ≤ M d²/2` (every real `d`) -/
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

/-- (L7) pointwise cosine step: `|cos((x+d)t) − cos(xt) + d t sin(xt)| ≤ d² t²/2` -/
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

/-! ## Soundness of the `F''` enclosure and of the piecewise lower bounds -/

lemma nn_eq {a : ℝ} (ha : 0 < a) (t : ℝ) : (1 - t * t) * (cc a + Rr a t)⁻¹ = nnf a t := by
  have hc : 0 < cc a := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg a])
  have hR := Rr_pos ha t
  have hcs : cc a * cc a = 1 + a * a := Real.mul_self_sqrt (by nlinarith [mul_self_nonneg a])
  have hRs := Rr_sq a t
  have hne : cc a + Rr a t ≠ 0 := (add_pos hc hR).ne'
  unfold nnf
  rw [← div_eq_mul_inv, div_eq_iff hne]
  linear_combination (-1 : ℝ) * hcs + hRs

lemma mem_one : (Iz.c 1).mem 1 := by simpa using mem_c 1
lemma mem_two : (Iz.c 2).mem 2 := by simpa using mem_c 2
lemma mem_four : (Iz.c 4).mem 4 := by simpa using mem_c 4

theorem F2iv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : F2iv T A E B = some J) :
    J.mem (F2f a e b t) := by
  unfold F2iv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨R, hR, c, hc, icR, hicR, iRv, hiR, rfl⟩ := h
  have ma2 := mem_mul ha ha
  have mt2 := mem_mul ht ht
  have mR : R.mem (Rr a t) := mem_sqrt (mem_add ma2 mt2) hR
  have mc : c.mem (cc a) := mem_sqrt (mem_add mem_one ma2) hc
  have micR : icR.mem (cc a + Rr a t)⁻¹ := mem_inv (mem_add mc mR) hicR
  have mn : (((Iz.c 1).sub (T.mul T)).mul icR).mem (nnf a t) := by
    rw [← nn_eq ha0 t]; exact mem_mul (mem_sub mem_one mt2) micR
  have miR : iRv.mem (iR a t) := mem_inv mR hiR
  have miR2 := mem_mul miR miR
  have miR4 := mem_mul miR2 miR2
  have mn1 : ((T.mul iRv).neg).mem (n1f a t) := mem_neg (mem_mul ht miR)
  have mn2 : ((((A.mul A).mul (iRv.mul iRv)).mul iRv).neg).mem (n2f a t) :=
    mem_neg (mem_mul (mem_mul ma2 miR2) miR)
  have mea := mem_mul he ma2
  have mq : ((Iz.c 1).add (((E.mul (A.mul A)).mul (iRv.mul iRv)).mul Iz.half)).mem (qf a e t) :=
    mem_add mem_one (mem_mul (mem_mul mea miR2) mem_half)
  have mq1 : ((((E.mul (A.mul A)).mul T).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).mem (q1f a e t) :=
    mem_neg (mem_mul (mem_mul mea ht) miR4)
  have mq2 : ((((E.mul (A.mul A)).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).add
      ((((Iz.c 4).mul (E.mul (A.mul A))).mul (T.mul T)).mul
        (((iRv.mul iRv).mul (iRv.mul iRv)).mul (iRv.mul iRv)))).mem (q2f a e t) :=
    mem_add (mem_neg (mem_mul mea miR4)) (mem_mul (mem_mul (mem_mul mem_four mea) mt2) (mem_mul miR4 miR2))
  have mg := mem_mul mn mq
  have mg1 := mem_add (mem_mul mn1 mq) (mem_mul mn mq1)
  have mg2 := mem_add (mem_add (mem_mul mn2 mq) (mem_mul mem_two (mem_mul mn1 mq1))) (mem_mul mn mq2)
  have mbt := mem_sub mem_one (mem_mul hb ht)
  exact mem_sub (mem_mul mbt (mem_add (mem_mul mem_two (mem_mul mg1 mg1)) (mem_mul mem_two (mem_mul mg mg2))))
    (mem_mul mem_four (mem_mul hb (mem_mul mg mg1)))

/-- the lower bounds `los` (from index `i`) hold piecewise for `f` -/
def losBound (f : ℝ → ℝ) (N : ℕ) : ℕ → List ℤ → Prop
  | _, [] => True
  | i, l :: ls => (∀ t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), vz l ≤ f t) ∧ losBound f N (i + 1) ls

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

lemma mem_tpiece {i : ℕ} {t : ℝ} (ht : t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64)) : (tpiece 64 i).mem t := by
  unfold Iz.mem tpiece
  have h1 := vz_piece i
  have h2 := vz_piece (i + 1)
  push_cast at h2
  simp only [Nat.cast_ofNat] at h1 h2 ⊢
  constructor
  · rw [h1]; exact ht.1
  · rw [h2]; exact ht.2

theorem losOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), losOK 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (F2f a e b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [losOK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [losOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-! ## Trigonometric enclosures: rotations -/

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

/-- the row entries enclose `(cos, sin)(x j/N)` from index `j` on -/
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

/-! ## Exact accumulations and the Abel identity -/

/-- `Σ_j d_j s(j)` (raw integers) over a list starting at index `j` -/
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

lemma accT_sound {x : ℝ} {N : ℕ} : ∀ (ds : List ℤ) (j : ℕ) (row : List (Iz × Iz)), rowGood x N j row →
    ds.length ≤ row.length →
    (accT j ds row).1.mem (sumZ (fun k => Real.sin (x * ((k : ℝ) / N))) j ds) ∧
    (accT j ds row).2.mem (sumZ (fun k => (k : ℝ) * Real.cos (x * ((k : ℝ) / N))) j ds)
  | [], j, row, _, _ => by
    cases row <;> exact ⟨mem_zero, mem_zero⟩
  | d :: ds, j, [], _, h => by simp at h
  | d :: ds, j, r :: rs, hg, h => by
    obtain ⟨hr1, hr2, hg'⟩ := hg
    have ih := accT_sound ds (j + 1) rs hg' (by simp at h; omega)
    rcases hacc : accT (j + 1) ds rs with ⟨T1, T2⟩
    rw [hacc] at ih
    simp only [accT, hacc]
    refine ⟨mem_add (mem_smul hr2) ih.1, ?_⟩
    have := mem_add (mem_smul (k := (j : ℤ) * d) hr1) ih.2
    simp only [sumZ]
    convert this using 2
    push_cast
    ring

/-- `Σ_i vz(l_i) (s(i+1) − s(i))` -/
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

lemma sumZ_const_mul (c : ℝ) (f : ℕ → ℝ) : ∀ (ds : List ℤ) (j : ℕ),
    sumZ (fun k => c * f k) j ds = c * sumZ f j ds
  | [], j => by simp [sumZ]
  | d :: ds, j => by simp only [sumZ]; rw [sumZ_const_mul c f ds (j + 1)]; ring

/-! ## The quadrature lower bound and the second-order ξ-step -/

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} (1 − cos ξt)` -/
noncomputable def wsum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (ξ * t))) + wsum ξ N (i + 1) ls

/-- `Σ_i vz(l_i) ∫_{t_i}^{t_{i+1}} t sin ξt` -/
noncomputable def usum (ξ : ℝ) (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => vz l * (∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (ξ * t)) + usum ξ N (i + 1) ls

/-- `Σ_i |vz(l_i)| (t_{i+1}³ − t_i³)/3` -/
noncomputable def lsum (N : ℕ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, l :: ls => |vz l| * (((((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3) / 3) + lsum N (i + 1) ls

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

lemma wsum_step (x d : ℝ) (N : ℕ) (hN : 0 < N) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x N i ls + d * usum x N i ls - d ^ 2 / 2 * lsum N i ls ≤ wsum (x + d) N i ls
  | [], i => by simp [wsum, usum, lsum]
  | l :: ls, i => by
    have ih := wsum_step x d N hN ls (i + 1)
    simp only [wsum, usum, lsum]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h01 : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := div_le_div_of_nonneg_right (by linarith) hN'.le
    have hp := piece_step x d ((i : ℝ) / N) (((i : ℝ) + 1) / N) h01
    set W1 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos ((x + d) * t))
    set W0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), (1 - Real.cos (x * t))
    set U0 := ∫ t in ((i : ℝ) / N)..(((i : ℝ) + 1) / N), t * Real.sin (x * t)
    set E0 := (((i : ℝ) + 1) / N) ^ 3 - ((i : ℝ) / N) ^ 3
    have key : vz l * (W0 + d * U0) - |vz l| * (d ^ 2 / 2 * (E0 / 3)) ≤ vz l * W1 := by
      have h1 : |vz l * (W1 - (W0 + d * U0))| ≤ |vz l| * (d ^ 2 / 2 * (E0 / 3)) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have h2 := neg_abs_le (vz l * (W1 - (W0 + d * U0)))
      nlinarith [h1, h2]
    nlinarith [key, ih]

/-- QUADRATURE: piecewise lower bounds give a lower bound of `∫ f (1 − cos ξt)` -/
lemma quad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) : ∀ (ls : List ℤ) (i : ℕ), i + ls.length = 64 →
    losBound f 64 i ls → wsum ξ 64 i ls ≤ ∫ t in ((i : ℝ) / 64)..1, f t * (1 - Real.cos (ξ * t))
  | [], i, hl, _ => by
    simp only [List.length_nil, add_zero] at hl
    subst hl
    simp [wsum]
  | l :: ls, i, hl, hb => by
    obtain ⟨hb1, hb2⟩ := hb
    simp only [List.length_cons] at hl
    have ih := quad f hf ξ ls (i + 1) (by omega) hb2
    simp only [wsum]
    have hc : Continuous (fun t => f t * (1 - Real.cos (ξ * t))) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((i : ℝ) + 1) / 64))
      (hc.intervalIntegrable _ _)]
    have e : ((i + 1 : ℕ) : ℝ) / 64 = ((i : ℝ) + 1) / 64 := by push_cast; ring
    rw [e] at ih
    have h01 : (i : ℝ) / 64 ≤ ((i : ℝ) + 1) / 64 := by linarith
    have hp : vz l * (∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))) ≤
        ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), f t * (1 - Real.cos (ξ * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      have h1 : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
      have h2 := hb1 t (by simpa using ht)
      exact mul_le_mul_of_nonneg_right h2 h1
    linarith

/-! ## Closed forms of the sums in terms of the kernel accumulations -/

lemma wsum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    wsum x 64 i ls = vz (sumL ls) / 64 - sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x
  | [], i => by simp [wsum, sumL, sumW, vz]
  | l :: ls, i => by
    simp only [wsum, sumL, sumW]
    rw [wsum_closed x hx ls (i + 1), w_closed x _ _ hx, vz_add]
    push_cast
    field_simp
    ring

lemma usum_closed (x : ℝ) (hx : x ≠ 0) : ∀ (ls : List ℤ) (i : ℕ),
    usum x 64 i ls = -(sumW (fun k => (k : ℝ) / 64 * Real.cos (x * ((k : ℝ) / 64))) i ls) / x +
      sumW (fun k => Real.sin (x * ((k : ℝ) / 64))) i ls / x ^ 2
  | [], i => by simp [usum, sumW]
  | l :: ls, i => by
    simp only [usum, sumW]
    rw [usum_closed x hx ls (i + 1), u_closed x _ _ hx]
    push_cast
    field_simp
    ring

lemma lsum_closed : ∀ (ls : List ℤ) (i : ℕ), lsum 64 i ls = (s3L i ls : ℝ) / (3 * 64 ^ 3 * D)
  | [], i => by simp [lsum, s3L]
  | l :: ls, i => by
    simp only [lsum, s3L]
    rw [lsum_closed ls (i + 1)]
    unfold vz
    push_cast
    rw [abs_div, abs_of_pos D_pos]
    field_simp
    try ring

/-! ## Per-centre soundness -/

lemma diffs_length : ∀ ls : List ℤ, (diffs ls).length = ls.length
  | [] => rfl
  | [_] => rfl
  | l :: l' :: ls => by simp only [diffs, List.length_cons, diffs_length (l' :: ls)]

lemma abs_le_absUp {y : ℝ} {I : Iz} (h : I.mem y) : |y| ≤ vz I.absUp := by
  obtain ⟨h1, h2⟩ := h
  unfold Iz.absUp
  rw [abs_le]
  constructor
  · have : vz (-I.lo) ≤ vz (max I.hi (-I.lo)) := vz_le (le_max_right _ _)
    rw [vz_neg] at this; linarith
  · exact le_trans h2 (vz_le (le_max_left _ _))

/-! ## Base trigonometric values (`θ₀ = 1/256`) -/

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

/-! ## Assembly: one `a`-cell -/

lemma memE (m : ℕ) (hm : 30 ≤ m) : Ebox.mem (1 / (m : ℝ)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Ebox vz
  constructor
  · simp only [Int.cast_zero, zero_div]; positivity
  · have h1 : 1 / (m : ℝ) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) hm'
    have h2 : (1 : ℝ) / 30 ≤ ((614891469123651721 : ℤ) : ℝ) / ((D : ℤ) : ℝ) := by norm_num [D]
    linarith

lemma memB (m : ℕ) (hm : 30 ≤ m) : Bbox.mem ((m : ℝ) / ((m : ℝ) + 1)) := by
  have hm' : (30 : ℝ) ≤ m := by exact_mod_cast hm
  unfold Iz.mem Bbox vz
  constructor
  · have h1 : (30 : ℝ) / 31 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h2 : ((17851687813267308015 : ℤ) : ℝ) / ((D : ℤ) : ℝ) ≤ 30 / 31 := by norm_num [D]
    linarith
  · have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ((18446744073709551616 : ℤ) : ℝ) / ((D : ℤ) : ℝ) = 1 := by norm_num [D]
    linarith

lemma s3L_nonneg : ∀ (i : ℕ) (ls : List ℤ), 0 ≤ s3L i ls
  | _, [] => le_refl 0
  | i, l :: ls => by
    simp only [s3L]
    have h1 : (0 : ℤ) ≤ ((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3 := by
      have hi : (0 : ℤ) ≤ i := Nat.cast_nonneg i
      nlinarith [sq_nonneg (i : ℤ)]
    exact add_nonneg (mul_nonneg (abs_nonneg l) h1) (s3L_nonneg (i + 1) ls)

/-- Lemma C on the `a`-range `[lo, hi]` (piece of the window), `ξ ≥ 157/50` -/
def WinPart (lo hi : ℝ) : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, lo ≤ a → a ≤ hi → ∀ ξ : ℝ, 157 / 50 ≤ ξ → WDG234LC.LemmaCcos m a ξ

end WDJ234

/-! ===== wDG run 12: Huber band quadrature route (namespace WDG234HQ) on top of wDJ's compiled S2.lean (verbatim above, credit wDJ) ===== -/

namespace WDG234HQ
open WDJ234

/-! ## Huber band, QUADRATURE route (wDG run 12, manager decision 18:20): new kernel functions on top of wDJ's `Iz` kit

For an `a`-subcell `A` (with the fixed `ε`- and `β`-boxes): `lo1_i ≤ G₁''` and `lo2_i ≤ F₂ = 2G₂''` on the `N = 64` `t`-pieces
(`G₁ = (1 − βt) g`, `G₂ = (1 − βt) g²/2`), checked by `G1iv` / wDJ's `F2iv`; `z`-enclosures of `g` per piece by `gIv`.
For a split boundary `k` and `z` at an end of the `z`-hull of the pieces `k−1, k`:
`Φ = z Σ_{i<k} lo1_i w_i + ½ Σ_{i≥k} lo2_i w_i`, `w_i = ∫_{piece i} (1 − cos ξt) ≥ 0`; for `t_z` in piece `j` the Huber
integral `I = ∫₀¹ F''(1 − cos ξt)` is `≥ min(Φ_j, Φ_{j+1})` (`Φ` affine in `z`, so the two `z`-ends suffice).
Last pieces `j ≥ N − KS` (scaled form, `0 ≤ g ≤ z` on `[t_z, 1]`): `I/z ≥ Σ_{i<j} lo1_i w_i + min(lo1_j, −M_j) w_j − M_j Σ_{i>j} w_i`,
`M_j ≥ sup_{[j/N,1]} |(1 − βt) g''|`.
Checks: second-order `ξ`-steps at the centres `x = (13 + 2g)/4` (half-width `1/4`) and the total-variation tail beyond. -/

/-- `g`, `g'`, `g''` and `1 − B T` on a box (the straight-line program of `F2iv`) -/
def profIv (T A E B : Iz) : Option (Iz × Iz × Iz × Iz) := do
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
  pure (g, g1, g2, bt)

/-- enclosure of `G₁'' = (1 − βt) g'' − 2β g'` -/
def G1iv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, g1, g2, bt) => some ((bt.mul g2).sub ((Iz.c 2).mul (B.mul g1)))
  | none => none

/-- enclosure of `g` -/
def gIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (g, _, _, _) => some g
  | none => none

/-- enclosure of `(1 − βt) g''` -/
def MIv (T A E B : Iz) : Option Iz :=
  match profIv T A E B with
  | some (_, _, g2, bt) => some (bt.mul g2)
  | none => none

/-- `lo_i ≤ (G₁''-enclosure on piece i).lo` for every piece -/
def los1OK (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls =>
    (match G1iv (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && los1OK N A E B (i + 1) ls

/-- `z`-enclosures `0 ≤ zlo_i ≤ g ≤ zhi_i` on the pieces `i, i+1, …` -/
def zsOK (N : ℕ) (A E B : Iz) : ℕ → List (ℤ × ℤ) → Bool
  | i, [] => i == N
  | i, (zl, zh) :: zs =>
    (match gIv (tpiece N i) A E B with
     | some J => decide (0 ≤ zl) && decide (zl ≤ J.lo) && decide (J.hi ≤ zh)
     | none => false) && zsOK N A E B (i + 1) zs

/-- `M ≥ sup_{[j/N, 1]} |(1 − βt) g''|` -/
def MOK (N : ℕ) (A E B : Iz) (j : ℕ) (M : ℤ) : Bool :=
  match MIv ⟨(j : ℤ) * (D / N), D⟩ A E B with
  | some J => decide (J.absUp ≤ M)
  | none => false

/-- per-piece weights at `x`: `W_i ∋ ∫(1 − cos xt)`, `U_i ∋ ∫ t sin xt` over `[i/N, (i+1)/N]` from the trig row
`(C_{i+1}, S_{i+1}) ∋ (cos, sin)(x (i+1)/N)` (`(C_0, S_0) = (1, 0)`); `ix ∋ 1/x`, `ix2 ∋ 1/x²` -/
def wuRow (N : ℕ) (ix ix2 : Iz) : ℕ → Iz × Iz → List (Iz × Iz) → List (Iz × Iz)
  | _, _, [] => []
  | i, (C0, S0), (C1, S1) :: rs =>
    ((Iz.pt (D / N)).sub ((S1.sub S0).mul ix),
     ((((Iz.pt (((i : ℤ) + 1) * (D / N))).mul C1).sub ((Iz.pt ((i : ℤ) * (D / N))).mul C0)).neg.mul ix).add
       ((S1.sub S0).mul ix2)) :: wuRow N ix ix2 (i + 1) (C1, S1) rs

/-- prefix sums, element `k` = `(Σ_{m<k} l_m W_m, Σ_{m<k} l_m U_m, Σ_{m<k} |l_m| ((m+1)³ − m³))` (scale `D²`; exact) -/
def prefWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i, (P, Q, L) =>
    (P, Q, L) :: prefWU ls ws (i + 1) ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _, acc => [acc]

/-- suffix sums, element `k − i` = `(Σ_{m≥k} l_m W_m, Σ_{m≥k} l_m U_m, Σ_{m≥k} |l_m| ((m+1)³ − m³))` -/
def sufWU : List ℤ → List (Iz × Iz) → ℕ → List (Iz × Iz × ℤ)
  | l :: ls, (W, U) :: ws, i =>
    match sufWU ls ws (i + 1) with
    | (P, Q, L) :: rest =>
      ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L) :: (P, Q, L) :: rest
    | [] => []
  | _, _, _ => [(Iz.pt 0, Iz.pt 0, 0)]

/-- the `ξ`-step check of one configuration at the centre `x`: `Φ = (z/D)·P + ½·S` (values at scale `2D³`);
`Φ(x) − |Φ'(x)|/4 − L/32 > 0` multiplied by `96 N³ · 2D³` (`L = Σ|c_i|((i+1)³ − i³)/(3N³)`) -/
def cfgOK (N : ℕ) (z : ℤ) (P1 S2 : Iz × Iz × ℤ) : Bool :=
  decide (0 < 96 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.1).add (smul D S2.1)).lo
    - 24 * (N : ℤ) ^ 3 * ((smul (2 * z) P1.2.1).add (smul D S2.2.1)).absUp
    - D * (2 * z * P1.2.2 + D * S2.2.2))

/-- all split boundaries (`K` of them, from the current one), both `z`-ends of the hull of the pieces `k−1, k` -/
def splitsOK (N : ℕ) : ℕ → List (Iz × Iz × ℤ) → List (Iz × Iz × ℤ) → ℤ × ℤ → List (ℤ × ℤ) → Bool
  | 0, _, _, _, _ => true
  | K + 1, P :: ps, S :: ss, (zl0, zh0), (zl, zh) :: zs =>
    cfgOK N (min zl0 zl) P S && cfgOK N (max zh0 zh) P S && splitsOK N K ps ss (zl, zh) zs
  | _, _, _, _, _ => false

/-- the scaled list of a last piece `j`: `2·min(lo1_j, −M), −2M, …` (positions `j..N−1`) -/
def sclQ (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  2 * min (lo1.getD j 0) (-M) :: List.replicate (N - 1 - j) (-2 * M)

/-- one centre, one cell: all splits `k = 0..N−KS` and the scaled last pieces -/
def cellCentreOK (N KS : ℕ) (lo1 lo2 : List ℤ) (zs : List (ℤ × ℤ)) (Ms : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  let pre := prefWU lo1 wu 0 (Iz.pt 0, Iz.pt 0, 0)
  (match zs with
   | z0 :: _ => splitsOK N (N - KS + 1) pre (sufWU lo2 wu 0) z0 zs
   | [] => false) &&
  (List.range KS).all (fun r =>
    cfgOK N D (pre.getD (N - KS + r) (Iz.pt 0, Iz.pt 0, 0))
      ((sufWU (sclQ N (N - KS + r) lo1 (Ms.getD r 0)) (wu.drop (N - KS + r)) (N - KS + r)).headD (Iz.pt 0, Iz.pt 0, 0)))

/-- total variation `Σ |l_{m+1} − l_m|` -/
def tvL : List ℤ → ℤ
  | l :: l' :: ls => |l' - l| + tvL (l' :: ls)
  | _ => 0

/-- TAIL beyond the last centre (`X = (6 + G)/2`) for the split `k` at one `z`: `(6 + G)·Σc − 2N·TV(c) > 0` (scale `2D²`),
`TV(c) = Σ_{i≥1} |c_i − c_{i−1}| + |c_{N−1}|`, `c = (z·lo1/D on i < k, lo2/2 on i ≥ k)` -/
def tailCfg (N G : ℕ) (lo1 lo2 : List ℤ) (k : ℕ) (z : ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * (2 * z * (lo1.take k).sum + D * (lo2.drop k).sum)
    - 2 * (N : ℤ) * (2 * z * tvL (lo1.take k) + (if k = 0 then 0 else |D * lo2.getD k 0 - 2 * z * lo1.getD (k - 1) 0|)
      + D * tvL (lo2.drop k) + D * |lo2.getD (N - 1) 0|))

/-- the `z`-hull of the pieces `k − 1, k` -/
def zhull (zs : List (ℤ × ℤ)) (k : ℕ) : ℤ × ℤ :=
  if k = 0 then zs.getD 0 (0, 0)
  else (min (zs.getD (k - 1) (0, 0)).1 (zs.getD k (0, 0)).1, max (zs.getD (k - 1) (0, 0)).2 (zs.getD k (0, 0)).2)

/-- an `a`-subcell of the band: box, lower bounds of `G₁''` and `F₂`, piece `z`-enclosures, `M`'s of the last pieces -/
structure BCell where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ

/-- the scaled list of a last piece `j` at scale `D`: `lo1_0 … lo1_{j−1}, min(lo1_j, −M), −M, …` -/
def sclC (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ :=
  lo1.take j ++ (min (lo1.getD j 0) (-M) :: List.replicate (N - 1 - j) (-M))

def tailOK (N KS G : ℕ) (cl : BCell) : Bool :=
  (List.range (N - KS + 1)).all (fun k =>
    tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).1 && tailCfg N G cl.lo1 cl.lo2 k (zhull cl.zs k).2) &&
  (List.range KS).all (fun r =>
    decide (0 < (6 + (G : ℤ)) * (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).sum
      - 2 * (N : ℤ) * (tvL (sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0))
        + |(sclC N (N - KS + r) cl.lo1 (cl.Ms.getD r 0)).getLastD 0|)))

/-- per-cell checks: the three enclosure lists, the `M`'s, the tails -/
def bcellPre (N KS G : ℕ) (cl : BCell) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) && tailOK N KS G cl

/-- one centre, all cells (the weights `wu` are an argument: computed once per centre) -/
def wuCells (N KS : ℕ) (cells : List BCell) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cellCentreOK N KS cl.lo1 cl.lo2 cl.zs cl.Ms wu

/-- centres `g, g+1, …` (`k` of them), `x = (13 + 2g)/4`; `(c, s) ∋ (cos, sin)((13 + 2g)θ₀)`, `(zc, zs) ∋ (cos, sin)(2θ₀)`, `θ₀ = 1/(4N)` -/
def bandCentres (N KS : ℕ) (cells : List BCell) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells N KS cells (wuRow N ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩
      ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩
      0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres N KS cells zc zs k (g + 1) c' s')

/-- the whole check of a group of `a`-subcells; `(z0c, z0s) ∋ (cos, sin)(1/(4N))`, `G` centres -/
def bandOK (N KS G : ℕ) (z0c z0s : Iz) (cells : List BCell) : Bool :=
  (cells.all fun cl => bcellPre N KS G cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres N KS cells zc zs G 0 c s)

/-! ## Soundness, part 1 (wDG run 12): the new interval programs and the per-cell enclosure checks -/

/-- `G₁'' = (1 − βt) g'' − 2β g'` for `g = ggf` -/
noncomputable def G1f (a e b t : ℝ) : ℝ := (1 - b * t) * g2f a e t - 2 * (b * g1f a e t)

theorem profIv_sound {T A E B g g1 g2 bt : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : profIv T A E B = some (g, g1, g2, bt)) :
    g.mem (ggf a e t) ∧ g1.mem (g1f a e t) ∧ g2.mem (g2f a e t) ∧ bt.mem (1 - b * t) := by
  unfold profIv at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨R, hR, c, hc, icR, hicR, iRv, hiR, rfl, rfl, rfl, rfl⟩ := h
  have ma2 := mem_mul ha ha
  have mt2 := mem_mul ht ht
  have mR : R.mem (Rr a t) := mem_sqrt (mem_add ma2 mt2) hR
  have mc : c.mem (cc a) := mem_sqrt (mem_add mem_one ma2) hc
  have micR : icR.mem (cc a + Rr a t)⁻¹ := mem_inv (mem_add mc mR) hicR
  have mn : (((Iz.c 1).sub (T.mul T)).mul icR).mem (nnf a t) := by
    rw [← nn_eq ha0 t]; exact mem_mul (mem_sub mem_one mt2) micR
  have miR : iRv.mem (iR a t) := mem_inv mR hiR
  have miR2 := mem_mul miR miR
  have miR4 := mem_mul miR2 miR2
  have mn1 : ((T.mul iRv).neg).mem (n1f a t) := mem_neg (mem_mul ht miR)
  have mn2 : ((((A.mul A).mul (iRv.mul iRv)).mul iRv).neg).mem (n2f a t) :=
    mem_neg (mem_mul (mem_mul ma2 miR2) miR)
  have mea := mem_mul he ma2
  have mq : ((Iz.c 1).add (((E.mul (A.mul A)).mul (iRv.mul iRv)).mul Iz.half)).mem (qf a e t) :=
    mem_add mem_one (mem_mul (mem_mul mea miR2) mem_half)
  have mq1 : ((((E.mul (A.mul A)).mul T).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).mem (q1f a e t) :=
    mem_neg (mem_mul (mem_mul mea ht) miR4)
  have mq2 : ((((E.mul (A.mul A)).mul ((iRv.mul iRv).mul (iRv.mul iRv))).neg).add
      ((((Iz.c 4).mul (E.mul (A.mul A))).mul (T.mul T)).mul
        (((iRv.mul iRv).mul (iRv.mul iRv)).mul (iRv.mul iRv)))).mem (q2f a e t) :=
    mem_add (mem_neg (mem_mul mea miR4)) (mem_mul (mem_mul (mem_mul mem_four mea) mt2) (mem_mul miR4 miR2))
  exact ⟨mem_mul mn mq, mem_add (mem_mul mn1 mq) (mem_mul mn mq1),
    mem_add (mem_add (mem_mul mn2 mq) (mem_mul mem_two (mem_mul mn1 mq1))) (mem_mul mn mq2),
    mem_sub mem_one (mem_mul hb ht)⟩

theorem G1iv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : G1iv T A E B = some J) :
    J.mem (G1f a e b t) := by
  unfold G1iv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    obtain ⟨_, m1, m2, mb⟩ := profIv_sound ha0 ht ha he hb hp
    exact mem_sub (mem_mul mb m2) (mem_mul mem_two (mem_mul hb m1))

theorem gIv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : gIv T A E B = some J) :
    J.mem (ggf a e t) := by
  unfold gIv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    exact (profIv_sound ha0 ht ha he hb hp).1

theorem MIv_sound {T A E B J : Iz} {t a e b : ℝ} (ha0 : 0 < a)
    (ht : T.mem t) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) (h : MIv T A E B = some J) :
    J.mem ((1 - b * t) * g2f a e t) := by
  unfold MIv at h
  rcases hp : profIv T A E B with _ | ⟨g, g1, g2, bt⟩
  · rw [hp] at h; cases h
  · rw [hp] at h
    cases h
    obtain ⟨_, _, m2, mb⟩ := profIv_sound ha0 ht ha he hb hp
    exact mem_mul mb m2

theorem los1OK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), los1OK 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (G1f a e b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [los1OK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [los1OK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : G1iv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := G1iv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact le_trans (vz_le h1) hm.1

/-- the `z`-enclosures hold piecewise: `0 ≤ zlo ≤ g ≤ zhi` on piece `i` -/
def zsBound (f : ℝ → ℝ) (N : ℕ) : ℕ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | i, (zl, zh) :: zs => (0 ≤ zl ∧ ∀ t ∈ Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N), vz zl ≤ f t ∧ f t ≤ vz zh) ∧
      zsBound f N (i + 1) zs

theorem zsOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b) :
    ∀ (zs : List (ℤ × ℤ)) (i : ℕ), zsOK 64 A E B i zs = true → i + zs.length = 64 ∧ zsBound (ggf a e) 64 i zs := by
  intro zs
  induction zs with
  | nil =>
    intro i h
    simp only [zsOK, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons p zs ih =>
    obtain ⟨zl, zh⟩ := p
    intro i h
    simp only [zsOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    cases hJ : gIv (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨h0, hlo⟩, hhi⟩ := h1
      refine ⟨h0, fun t ht => ?_⟩
      have hm := gIv_sound ha0 (mem_tpiece (by exact_mod_cast ht)) ha he hb hJ
      exact ⟨le_trans (vz_le hlo) hm.1, le_trans hm.2 (vz_le hhi)⟩

theorem MOK_sound {A E B : Iz} {a e b : ℝ} (ha0 : 0 < a) (ha : A.mem a) (he : E.mem e) (hb : B.mem b)
    (j : ℕ) (M : ℤ) (h : MOK 64 A E B j M = true) :
    ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2f a e t| ≤ vz M := by
  intro t ht
  unfold MOK at h
  split at h
  · rename_i J hJ
    simp only [decide_eq_true_eq] at h
    have hm := MIv_sound (t := t) ha0 ?_ ha he hb hJ
    · exact le_trans (abs_le_absUp hm) (vz_le h)
    · unfold Iz.mem
      try simp only [Nat.cast_ofNat]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

/-! ## Soundness, part 2 (wDG run 12, DRAFT — not compiled yet): prefix quadrature and the `t_z`-split lower bound -/

lemma w_nonneg (ξ s u : ℝ) (h : s ≤ u) : 0 ≤ ∫ t in s..u, (1 - Real.cos (ξ * t)) :=
  intervalIntegral.integral_nonneg h (fun t _ => by linarith [Real.cos_le_one (ξ * t)])

/-! ## Soundness, part 3 (wDG run 12, DRAFT): real-coefficient sums over the 64 pieces — ξ-step and Abel/total-variation tail
(design-independent: whatever the kernel layout, a configuration is a real coefficient vector `c` on the pieces) -/

/-- `w_i(ξ) = ∫_{i/64}^{(i+1)/64} (1 − cos ξt)` -/
noncomputable def wP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), (1 - Real.cos (ξ * t))
/-- `u_i(ξ) = ∫_{i/64}^{(i+1)/64} t sin ξt` -/
noncomputable def uP (ξ : ℝ) (i : ℕ) : ℝ := ∫ t in ((i : ℝ) / 64)..(((i : ℝ) + 1) / 64), t * Real.sin (ξ * t)

lemma wP_closed (ξ : ℝ) (hξ : ξ ≠ 0) (i : ℕ) :
    wP ξ i = 1 / 64 - (Real.sin (ξ * (((i : ℝ) + 1) / 64)) - Real.sin (ξ * ((i : ℝ) / 64))) / ξ := by
  unfold wP; rw [w_closed ξ _ _ hξ]; ring

end WDG234HQ

/-!
# S1 for the Huber band (wDG run 12): the two-integration-by-parts identity for the Huber profile

`F_z(t) = (1 − b t) h_z(g t)`, `h_z(y) = y²/2` (`y ≤ z`), `z y − z²/2` (`y ≥ z`), with `g` decreasing through `z` at `t = T`:
`ξ² ∫₀¹ F_z cos ξt = z ∫₀^T G₁''(1 − cos ξt) + ∫_T^1 G₂''(1 − cos ξt)`,
`G₁'' = (1 − bt) g'' − 2b g'`, `G₂'' = (1 − bt)(g'² + g g'') − 2b g g'`  (boundary terms vanish: `C¹` matching at `T`, `g(1) = 0`, `cos 0 − 1 = 0`).
-/

namespace WDG234S1

/-- generic: `ξ² ∫ₐᵇ f cos ξt = [ξ f sin ξt + f'(cos ξt − 1)]ₐᵇ + ∫ₐᵇ f''(1 − cos ξt)` -/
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

/-- the Huber profile -/
noncomputable def hub (z y : ℝ) : ℝ := if y ≤ z then y ^ 2 / 2 else z * y - z ^ 2 / 2

/-- S1: two IBPs on `[0,T]` and `[T,1]` -/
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

/-! ===== wDG run 13: v3 kernel defs + soundness part 4 (glue g1–g8) ===== -/

namespace WDG234HQ
open WDJ234

/-! ## v3 (wDG run 13; = v2 of run 12 with proof-friendly generators mkVec/zminB/zmaxB/ixIv, SAME values): BLOCK configurations + per-block number of centres
For `t_z` in block `[s, s+len)` and `z` at an end of the block's `z`-hull: coefficients at scale `2D²`
`c_i = 2 z lo1_i` (`i < s`), `min(2 z lo1_i, D lo2_i)` (block), `D lo2_i` (`i ≥ s + len`); `Φ = Σ c_i w_i`. Per centre only the
blocks with `G_k > g` are evaluated; each block has its own tail `X_k = (6 + G_k)/2`. -/

/-- `(Σ l_i W_i, Σ l_i U_i, Σ |l_i| ((i+1)³ − i³))` over a list, piece indices from `i` -/
def sumWU : List ℤ → List (Iz × Iz) → ℕ → Iz × Iz × ℤ
  | l :: ls, (W, U) :: ws, i =>
    match sumWU ls ws (i + 1) with
    | (P, Q, L) => ((smul l W).add P, (smul l U).add Q, |l| * (((i : ℤ) + 1) ^ 3 - (i : ℤ) ^ 3) + L)
  | _, _, _ => (Iz.pt 0, Iz.pt 0, 0)

/-- `[f i, f (i+1), …]` (`n` entries) -/
def mkVec (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | i, n + 1 => f i :: mkVec f (i + 1) n

/-- the block coefficient of piece `i` (scale `2D²`): `2 z lo1_i` (`i < s`), `min(2 z lo1_i, D lo2_i)` (block), `D lo2_i` (after) -/
def blkCoef (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) (i : ℕ) : ℤ :=
  if i < s then 2 * z * lo1.getD i 0
  else if i < s + len then min (2 * z * lo1.getD i 0) (D * lo2.getD i 0) else D * lo2.getD i 0

/-- the coefficient vector of a block configuration (scale `2D²`) -/
def blkC (s len : ℕ) (z : ℤ) (lo1 lo2 : List ℤ) : List ℤ := mkVec (blkCoef s len z lo1 lo2) 0 lo1.length

/-- min / max of the `z`-enclosures of the pieces `i, …, i + n` -/
def zminB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).1
  | i, n + 1 => min (zs.getD i (0, 0)).1 (zminB zs (i + 1) n)
def zmaxB (zs : List (ℤ × ℤ)) : ℕ → ℕ → ℤ
  | i, 0 => (zs.getD i (0, 0)).2
  | i, n + 1 => max (zs.getD i (0, 0)).2 (zmaxB zs (i + 1) n)

/-- the `z`-hull of the pieces `[s, s+len)` -/
def zhullB (zs : List (ℤ × ℤ)) (s len : ℕ) : ℤ × ℤ := (zminB zs s (len - 1), zmaxB zs s (len - 1))

/-- centre check of one coefficient vector (scale `2D²`): `96N³·Φ.lo − 24N³·|Φ'| − D·L > 0` (values `Φ` at scale `2D³`) -/
def vecOK (N : ℕ) (c : List ℤ) (wu : List (Iz × Iz)) : Bool :=
  match sumWU c wu 0 with
  | (P, Q, L) => decide (0 < 96 * (N : ℤ) ^ 3 * P.lo - 24 * (N : ℤ) ^ 3 * Q.absUp - D * L)

/-- tail of one coefficient vector with `G` centres: `(6 + G)·Σc − 2N·(Σ|c_i − c_{i−1}| + |c_{N−1}|) > 0` -/
def vecTail (N G : ℕ) (c : List ℤ) : Bool :=
  decide (0 < (6 + (G : ℤ)) * c.sum - 2 * (N : ℤ) * (tvL c + |c.getLastD 0|))

/-- a band cell, v2: blocks `(s, len, G)` tiling `[0, N − KS)`, scaled last pieces with their `G` -/
structure BCell2 where
  A : Iz
  lo1 : List ℤ
  lo2 : List ℤ
  zs : List (ℤ × ℤ)
  Ms : List ℤ
  blocks : List (ℕ × ℕ × ℕ)
  Gs : List ℕ
  vecs : List (List ℤ × ℕ)

/-- the scaled coefficient of piece `i` for the last piece `j` (scale `2D²`): `2D·lo1_i` (`i < j`), `2D·min(lo1_j, −M)`, `2D·(−M)` -/
def sclCoef (j : ℕ) (lo1 : List ℤ) (M : ℤ) (i : ℕ) : ℤ :=
  if i < j then 2 * D * lo1.getD i 0 else if i = j then 2 * D * min (lo1.getD j 0) (-M) else 2 * D * (-M)

/-- the scaled vector of last piece `j` at scale `2D²` -/
def sclC2 (N j : ℕ) (lo1 : List ℤ) (M : ℤ) : List ℤ := mkVec (sclCoef j lo1 M) 0 N

/-- blocks tile `[s, stop)` -/
def blocksCover : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | s, stop, [] => s == stop
  | s, stop, (s', len, _) :: bs => (s == s') && (0 < len) && blocksCover (s + len) stop bs

/-- the expected coefficient vectors with their numbers of centres: both `z`-ends of every block, then the scaled last pieces -/
def expVecs (N KS : ℕ) (cl : BCell2) : List (List ℤ × ℕ) :=
  cl.blocks.flatMap (fun (s, len, G) =>
    [(blkC s len (zhullB cl.zs s len).1 cl.lo1 cl.lo2, G), (blkC s len (zhullB cl.zs s len).2 cl.lo1 cl.lo2, G)]) ++
  (List.range KS).map (fun r => (sclC2 N (N - KS + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0))

/-- per-cell checks: enclosures, `M`'s, block coverage, the data vectors are the expected ones, every tail -/
def bcell2Pre (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OK N cl.A Ebox Bbox 0 cl.lo1 && losOK N cl.A Ebox Bbox 0 cl.lo2 && zsOK N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOK N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
  blocksCover 0 (N - KS) cl.blocks && decide (cl.vecs = expVecs N KS cl) &&
  cl.vecs.all (fun (c, G) => vecTail N G c)

/-- one centre `g`, one cell: the active vectors (`g < G`) -/
def cell2CentreOK (g N : ℕ) (cl : BCell2) (wu : List (Iz × Iz)) : Bool :=
  cl.vecs.all (fun (c, G) => decide (G ≤ g) || vecOK N c wu)

def wuCells2 (N g : ℕ) (cells : List BCell2) (wu : List (Iz × Iz)) : Bool :=
  cells.all fun cl => cell2CentreOK g N cl wu

/-- `1/x` and `1/x²` at the centre `x = (13 + 2g)/4` (outward) -/
def ixIv (g : ℕ) : Iz := ⟨(4 * D) / (13 + 2 * (g : ℤ)), -((-(4 * D)) / (13 + 2 * (g : ℤ)))⟩
def ix2Iv (g : ℕ) : Iz :=
  ⟨(16 * D) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))), -((-(16 * D)) / ((13 + 2 * (g : ℤ)) * (13 + 2 * (g : ℤ))))⟩

/-- centres `g, g+1, …` (`k` of them) -/
def bandCentres2 (N KS : ℕ) (cells : List BCell2) (zc zs : Iz) : ℕ → ℕ → Iz → Iz → Bool
  | 0, _, _, _ => true
  | k + 1, g, c, s =>
    wuCells2 N g cells (wuRow N (ixIv g) (ix2Iv g) 0 (Iz.c 1, Iz.pt 0) (rowAux c s N (Iz.c 1) (Iz.pt 0))) &&
    (match rot c s zc zs with
     | (c', s') => bandCentres2 N KS cells zc zs k (g + 1) c' s')

/-- the whole v2 check of a group of cells, `GM` = max centres -/
def band2OK (N KS GM : ℕ) (z0c z0s : Iz) (cells : List BCell2) : Bool :=
  (cells.all fun cl => bcell2Pre N KS cl) &&
  (match rot z0c z0s z0c z0s, zpow z0c z0s 13 with
   | (zc, zs), (c, s) => bandCentres2 N KS cells zc zs GM 0 c s)

/-! ## Soundness, part 4 (wDG run 13): the glue g1–g8.
g1 weight rows (`wuRow` ⇒ `W_i ∋ w_i(x)`, `U_i ∋ u_i(x)`); g2+g4 one coefficient vector: centre checks (second-order ξ-step) and the
Abel/total-variation tail ⇒ `Σ c_i w_i(ξ) ≥ 0` for every `ξ ≥ 3`; g3 the MASTER quadrature bound (`t_z` in piece `j`: `G₁''`-bounds before,
`G₂''`-bounds after, the middle piece split at `t_z`) for any real coefficients below the bounds; block configurations as convex combinations
of the two `z`-end vectors (concavity in `z`); g5 scaled last pieces (`G₂'' ≥ (1 − βt) g g'' ≥ −zM` on `[t_z, 1]`); g6 `t_z` by the IVT and
the Huber identity (`WDG234S1.huber_I`); g7 one `a`-subcell ⇒ the Huber inequality; g8 centre ranges and the `a`-covering. -/

/-! ### g1: the weight rows -/

/-- the weight row encloses the piece integrals from index `i` on -/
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

/-! ### g2 + g4: one coefficient vector -/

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

/-- `sumWU` computes enclosures of `Σ c_i w_i(x)`, `Σ c_i u_i(x)` and the exact `Σ |c_i| ((i+1)³ − i³)` -/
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

/-- ξ-STEP in the raw integer coefficients -/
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

/-- one coefficient vector: centre checks + tail ⇒ `Σ c_i w_i(ξ) ≥ 0` for every `ξ ≥ 3` -/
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

/-! ### g3: the master quadrature bound -/

lemma wP_nonneg (ξ : ℝ) (i : ℕ) : 0 ≤ wP ξ i := w_nonneg ξ _ _ (by linarith)

/-- piecewise quadrature over the pieces `p, …, p + n − 1` -/
lemma pquad (f : ℝ → ℝ) (hf : Continuous f) (ξ : ℝ) (κ : ℕ → ℝ) (p : ℕ) : ∀ n : ℕ,
    (∀ i, p ≤ i → i < p + n → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), κ i ≤ f t) →
    ∑ i ∈ Finset.Ico p (p + n), κ i * wP ξ i ≤
      ∫ t in ((p : ℝ) / 64)..(((p + n : ℕ) : ℝ) / 64), f t * (1 - Real.cos (ξ * t))
  | 0, _ => by simp
  | n + 1, h => by
    have ih := pquad f hf ξ κ p n (fun i h1 h2 => h i h1 (by omega))
    have hc : Continuous (fun t => f t * (1 - Real.cos (ξ * t))) := by fun_prop
    rw [show p + (n + 1) = (p + n) + 1 by ring, Finset.sum_Ico_succ_top (Nat.le_add_right p n),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (((p + n : ℕ) : ℝ) / 64))
        (hc.intervalIntegrable _ _)]
    have hp : κ (p + n) * wP ξ (p + n) ≤
        ∫ t in (((p + n : ℕ) : ℝ) / 64)..(((p + n + 1 : ℕ) : ℝ) / 64), f t * (1 - Real.cos (ξ * t)) := by
      unfold wP
      rw [← intervalIntegral.integral_const_mul]
      have e : (((p + n + 1 : ℕ) : ℝ) / 64) = (((p + n : ℕ) : ℝ) + 1) / 64 := by push_cast; ring
      rw [e]
      have h01 : (((p + n : ℕ) : ℝ) / 64) ≤ (((p + n : ℕ) : ℝ) + 1) / 64 := by linarith
      apply intervalIntegral.integral_mono_on h01 (by apply Continuous.intervalIntegrable; fun_prop)
        (hc.intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right (h (p + n) (by omega) (by omega) t ht)
        (by linarith [Real.cos_le_one (ξ * t)])
    linarith

/-- the middle piece, split at `T` -/
lemma mid_piece (G1 G2 : ℝ → ℝ) (h1c : Continuous G1) (h2c : Continuous G2) (ξ z κ p q T : ℝ)
    (hpT : p ≤ T) (hTq : T ≤ q) (h1 : ∀ t ∈ Set.Icc p T, κ ≤ z * G1 t) (h2 : ∀ t ∈ Set.Icc T q, κ ≤ G2 t) :
    κ * ∫ t in p..q, (1 - Real.cos (ξ * t)) ≤
      z * (∫ t in p..T, G1 t * (1 - Real.cos (ξ * t))) + ∫ t in T..q, G2 t * (1 - Real.cos (ξ * t)) := by
  have hcw : Continuous (fun t : ℝ => 1 - Real.cos (ξ * t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable p T) (hcw.intervalIntegrable T q),
    mul_add]
  have a1 : κ * ∫ t in p..T, (1 - Real.cos (ξ * t)) ≤ z * ∫ t in p..T, G1 t * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpT (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have hw : 0 ≤ 1 - Real.cos (ξ * t) := by linarith [Real.cos_le_one (ξ * t)]
    calc κ * (1 - Real.cos (ξ * t)) ≤ (z * G1 t) * (1 - Real.cos (ξ * t)) := mul_le_mul_of_nonneg_right (h1 t ht) hw
      _ = z * (G1 t * (1 - Real.cos (ξ * t))) := by ring
  have a2 : κ * ∫ t in T..q, (1 - Real.cos (ξ * t)) ≤ ∫ t in T..q, G2 t * (1 - Real.cos (ξ * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hTq (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    exact mul_le_mul_of_nonneg_right (h2 t ht) (by linarith [Real.cos_le_one (ξ * t)])
  linarith

/-- MASTER: `t_z = T` in piece `j`; `A_i ≤ G₁''` before (and on `[j/64, T]`), `B_i ≤ G₂''` after (and on `[T, (j+1)/64]`); then every real
coefficient vector below `(z A_i | min(z A_j, B_j) | B_i)` gives a lower bound of `z ∫₀^T G₁''(1 − cos) + ∫_T^1 G₂''(1 − cos)` -/
theorem master (G1 G2 : ℝ → ℝ) (h1c : Continuous G1) (h2c : Continuous G2) (ξ z T : ℝ) (hz : 0 ≤ z) (j : ℕ)
    (hj : j < 64) (hT1 : (j : ℝ) / 64 ≤ T) (hT2 : T ≤ ((j : ℝ) + 1) / 64) (A B c : ℕ → ℝ)
    (hA : ∀ i, i < j → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), A i ≤ G1 t)
    (hAj : ∀ t ∈ Set.Icc ((j : ℝ) / 64) T, A j ≤ G1 t)
    (hBj : ∀ t ∈ Set.Icc T (((j : ℝ) + 1) / 64), B j ≤ G2 t)
    (hB : ∀ i, j < i → i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), B i ≤ G2 t)
    (hc1 : ∀ i, i < j → c i ≤ z * A i) (hcj1 : c j ≤ z * A j) (hcj2 : c j ≤ B j)
    (hc2 : ∀ i, j < i → i < 64 → c i ≤ B i) :
    ∑ i ∈ Finset.range 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1 t * (1 - Real.cos (ξ * t))) + ∫ t in T..1, G2 t * (1 - Real.cos (ξ * t)) := by
  have hc1' : Continuous (fun t => G1 t * (1 - Real.cos (ξ * t))) := by fun_prop
  have hc2' : Continuous (fun t => G2 t * (1 - Real.cos (ξ * t))) := by fun_prop
  -- split the sum at j and j + 1
  have hsplit : ∑ i ∈ Finset.range 64, c i * wP ξ i =
      ∑ i ∈ Finset.Ico 0 j, c i * wP ξ i + c j * wP ξ j + ∑ i ∈ Finset.Ico (j + 1) 64, c i * wP ξ i := by
    have s1 := Finset.sum_Ico_consecutive (fun i => c i * wP ξ i) (Nat.zero_le j) (show j ≤ 64 by omega)
    have s2 := Finset.sum_Ico_consecutive (fun i => c i * wP ξ i) (Nat.le_succ j) (show j + 1 ≤ 64 by omega)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at s2
    rw [Finset.range_eq_Ico, ← s1, ← s2]
    ring
  -- before j
  have P1 : ∑ i ∈ Finset.Ico 0 j, c i * wP ξ i ≤ z * ∑ i ∈ Finset.Ico 0 j, A i * wP ξ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    calc c i * wP ξ i ≤ (z * A i) * wP ξ i := mul_le_mul_of_nonneg_right (hc1 i hi.2) (wP_nonneg ξ i)
      _ = z * (A i * wP ξ i) := by ring
  have Q1 := pquad G1 h1c ξ A 0 j (fun i _ h2 t ht => hA i (by omega) t ht)
  simp only [zero_add, Nat.cast_zero, zero_div] at Q1
  -- the middle piece
  have M := mid_piece G1 G2 h1c h2c ξ z (c j) ((j : ℝ) / 64) (((j : ℝ) + 1) / 64) T hT1 hT2
    (fun t ht => le_trans hcj1 (mul_le_mul_of_nonneg_left (hAj t ht) hz)) (fun t ht => le_trans hcj2 (hBj t ht))
  -- after j
  have P3 : ∑ i ∈ Finset.Ico (j + 1) 64, c i * wP ξ i ≤ ∑ i ∈ Finset.Ico (j + 1) 64, B i * wP ξ i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact mul_le_mul_of_nonneg_right (hc2 i (by omega) hi.2) (wP_nonneg ξ i)
  have Q3 := pquad G2 h2c ξ B (j + 1) (63 - j) (fun i h1 h2 t ht => hB i (by omega) (by omega) t ht)
  rw [show j + 1 + (63 - j) = 64 by omega] at Q3
  have e64 : ((64 : ℕ) : ℝ) / 64 = 1 := by norm_num
  have ej : ((j + 1 : ℕ) : ℝ) / 64 = ((j : ℝ) + 1) / 64 := by push_cast; ring
  rw [e64, ej] at Q3
  -- glue the integrals
  have I1 : (∫ t in (0 : ℝ)..T, G1 t * (1 - Real.cos (ξ * t))) =
      (∫ t in (0 : ℝ)..((j : ℝ) / 64), G1 t * (1 - Real.cos (ξ * t))) + ∫ t in ((j : ℝ) / 64)..T, G1 t * (1 - Real.cos (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc1'.intervalIntegrable _ _) (hc1'.intervalIntegrable _ _)).symm
  have I2 : (∫ t in T..1, G2 t * (1 - Real.cos (ξ * t))) =
      (∫ t in T..(((j : ℝ) + 1) / 64), G2 t * (1 - Real.cos (ξ * t))) +
        ∫ t in (((j : ℝ) + 1) / 64)..1, G2 t * (1 - Real.cos (ξ * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc2'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _)).symm
  have hwj : c j * wP ξ j = c j * ∫ t in ((j : ℝ) / 64)..(((j : ℝ) + 1) / 64), (1 - Real.cos (ξ * t)) := rfl
  rw [I1, I2]
  have hzQ := mul_le_mul_of_nonneg_left Q1 hz
  linarith

/-! ### profile facts on `[0, 1]` -/

/-- `gprof = ggf` at `e = 1/m` -/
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

lemma cont_gg {a : ℝ} (ha : 0 < a) (e : ℝ) : Continuous (fun t => ggf a e t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold ggf nnf qf
  fun_prop

lemma cont_g2 {a : ℝ} (ha : 0 < a) (e : ℝ) : Continuous (fun t => g2f a e t) := by
  have h1 := cont_iR ha
  have h2 := cont_Rr ha
  unfold g2f nnf n1f n2f qf q1f q2f
  fun_prop

/-! ### per-piece readings of the enclosure lists -/

lemma losBound_get (f : ℝ → ℝ) : ∀ (ls : List ℤ) (i k : ℕ), losBound f 64 i ls → k < ls.length →
    ∀ t ∈ Set.Icc (((i + k : ℕ) : ℝ) / 64) ((((i + k : ℕ) : ℝ) + 1) / 64), vz (ls.getD k 0) ≤ f t
  | [], _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | l :: ls, i, 0, h, _ => by
    intro t ht
    obtain ⟨h1, _⟩ := h
    have := h1 t (by simpa using ht)
    simpa using this
  | l :: ls, i, k + 1, h, hk => by
    intro t ht
    obtain ⟨_, h2⟩ := h
    have := losBound_get f ls (i + 1) k h2 (by simpa using hk) t
      (by rw [show i + 1 + k = i + (k + 1) by ring]; exact ht)
    simpa using this

lemma zsBound_get (f : ℝ → ℝ) : ∀ (zs : List (ℤ × ℤ)) (i k : ℕ), zsBound f 64 i zs → k < zs.length →
    0 ≤ (zs.getD k (0, 0)).1 ∧ ∀ t ∈ Set.Icc (((i + k : ℕ) : ℝ) / 64) ((((i + k : ℕ) : ℝ) + 1) / 64),
      vz (zs.getD k (0, 0)).1 ≤ f t ∧ f t ≤ vz (zs.getD k (0, 0)).2
  | [], _, k, _, hk => absurd hk (Nat.not_lt_zero k)
  | (zl, zh) :: zs, i, 0, h, _ => by
    obtain ⟨⟨h0, h1⟩, _⟩ := h
    refine ⟨by simpa using h0, fun t ht => ?_⟩
    have := h1 t (by simpa using ht)
    simpa using this
  | (zl, zh) :: zs, i, k + 1, h, hk => by
    obtain ⟨_, h2⟩ := h
    have ih := zsBound_get f zs (i + 1) k h2 (by simpa using hk)
    refine ⟨by simpa using ih.1, fun t ht => ?_⟩
    have := ih.2 t (by rw [show i + 1 + k = i + (k + 1) by ring]; exact ht)
    simpa using this

lemma zminB_le (zs : List (ℤ × ℤ)) : ∀ (n i k : ℕ), k ≤ n → zminB zs i n ≤ (zs.getD (i + k) (0, 0)).1
  | 0, i, k, hk => by
    have : k = 0 := by omega
    subst this; simp [zminB]
  | n + 1, i, 0, _ => by simp only [zminB, add_zero]; exact min_le_left _ _
  | n + 1, i, k + 1, hk => by
    simp only [zminB]
    have := zminB_le zs n (i + 1) k (by omega)
    rw [show i + (k + 1) = i + 1 + k by ring]
    exact le_trans (min_le_right _ _) this

lemma le_zmaxB (zs : List (ℤ × ℤ)) : ∀ (n i k : ℕ), k ≤ n → (zs.getD (i + k) (0, 0)).2 ≤ zmaxB zs i n
  | 0, i, k, hk => by
    have : k = 0 := by omega
    subst this; simp [zmaxB]
  | n + 1, i, 0, _ => by simp only [zmaxB, add_zero]; exact le_max_left _ _
  | n + 1, i, k + 1, hk => by
    simp only [zmaxB]
    have := le_zmaxB zs n (i + 1) k (by omega)
    rw [show i + (k + 1) = i + 1 + k by ring]
    exact le_trans this (le_max_right _ _)

lemma blocksCover_le : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true → s ≤ stop
  | [], s, stop, h => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h => by
    simp only [blocksCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := blocksCover_le bs (s + len) stop h.2
    omega

lemma blocksCover_sound : ∀ (bs : List (ℕ × ℕ × ℕ)) (s stop : ℕ), blocksCover s stop bs = true →
    ∀ j, s ≤ j → j < stop → ∃ s' len G, (s', len, G) ∈ bs ∧ s' ≤ j ∧ j < s' + len ∧ s' + len ≤ stop
  | [], s, stop, h, j, h1, h2 => by simp [blocksCover] at h; omega
  | (s', len, G) :: bs, s, stop, h, j, h1, h2 => by
    simp only [blocksCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hs, _⟩, hrest⟩ := h
    have hle := blocksCover_le bs (s + len) stop hrest
    rcases lt_or_ge j (s + len) with hj | hj
    · exact ⟨s', len, G, List.mem_cons_self .., by omega, by omega, by omega⟩
    · obtain ⟨s'', len', G', hm, ha, hb, hc⟩ := blocksCover_sound bs (s + len) stop hrest j hj h2
      exact ⟨s'', len', G', List.mem_cons_of_mem _ hm, ha, hb, hc⟩

/-! ### the configuration vectors -/

lemma mkVec_length (f : ℕ → ℤ) : ∀ (n i : ℕ), (mkVec f i n).length = n
  | 0, _ => rfl
  | n + 1, i => by simp only [mkVec, List.length_cons, mkVec_length f n (i + 1)]

lemma sumZ_mkVec (g : ℕ → ℝ) (f : ℕ → ℤ) : ∀ (n i : ℕ),
    sumZ g i (mkVec f i n) = ∑ k ∈ Finset.range n, ((f (i + k) : ℤ) : ℝ) * g (i + k)
  | 0, i => by simp [mkVec, sumZ]
  | n + 1, i => by
    show ((f i : ℤ) : ℝ) * g i + sumZ g (i + 1) (mkVec f (i + 1) n) = _
    rw [sumZ_mkVec g f n (i + 1), Finset.sum_range_succ']
    have hs : ∑ k ∈ Finset.range n, ((f (i + 1 + k) : ℤ) : ℝ) * g (i + 1 + k) =
        ∑ k ∈ Finset.range n, ((f (i + (k + 1)) : ℤ) : ℝ) * g (i + (k + 1)) :=
      Finset.sum_congr rfl (fun k _ => by rw [show i + 1 + k = i + (k + 1) by ring])
    rw [hs, add_zero]
    ring

lemma sumZ_vec64 (ξ : ℝ) (f : ℕ → ℤ) :
    sumZ (wP ξ) 0 (mkVec f 0 64) = ∑ k ∈ Finset.range 64, ((f k : ℤ) : ℝ) * wP ξ k := by
  rw [sumZ_mkVec]; simp only [zero_add]

lemma blk_int (s len : ℕ) (zE : ℤ) (lo1 lo2 : List ℤ) (i : ℕ) :
    (i < s + len → blkCoef s len zE lo1 lo2 i ≤ 2 * zE * lo1.getD i 0) ∧
    (s ≤ i → blkCoef s len zE lo1 lo2 i ≤ D * lo2.getD i 0) := by
  unfold blkCoef
  constructor
  · intro hi
    split_ifs with h1 h2 <;> first | exact le_refl _ | exact min_le_left _ _ | omega
  · intro hi
    split_ifs with h1 h2 <;> first | exact le_refl _ | exact min_le_right _ _ | omega

lemma scl_int (j : ℕ) (lo1 : List ℤ) (M : ℤ) (i : ℕ) :
    (i ≤ j → sclCoef j lo1 M i ≤ 2 * D * lo1.getD i 0) ∧ (j ≤ i → sclCoef j lo1 M i ≤ 2 * D * (-M)) := by
  have hD : (0 : ℤ) ≤ 2 * D := by norm_num [D]
  unfold sclCoef
  constructor
  · intro hi
    split_ifs with h1 h2 <;>
      first | exact le_refl _ | (subst h2; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hD) | omega
  · intro hi
    split_ifs with h1 h2 <;>
      first | exact le_refl _ | (subst h2; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hD) | omega

lemma vz_mul_vz (u v : ℤ) : ((2 * u * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (vz u * vz v) := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma vz_half (v : ℤ) : ((D * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (vz v / 2) := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma vz_2D (v : ℤ) : ((2 * D * v : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * vz v := by
  have hD0 : (D : ℝ) ≠ 0 := ne_of_gt D_pos
  unfold vz; push_cast; field_simp
  try ring

lemma mem_expVecs_blk (cl : BCell2) {s len G : ℕ} (hb : (s, len, G) ∈ cl.blocks) :
    (blkC s len (zhullB cl.zs s len).1 cl.lo1 cl.lo2, G) ∈ expVecs 64 2 cl ∧
    (blkC s len (zhullB cl.zs s len).2 cl.lo1 cl.lo2, G) ∈ expVecs 64 2 cl := by
  unfold expVecs
  constructor
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(s, len, G), hb, by simp⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨(s, len, G), hb, by simp⟩)

lemma mem_expVecs_scl (cl : BCell2) {r : ℕ} (hr : r < 2) :
    (sclC2 64 (64 - 2 + r) cl.lo1 (cl.Ms.getD r 0), cl.Gs.getD r 0) ∈ expVecs 64 2 cl := by
  unfold expVecs
  exact List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)

/-! ### g6 + g7: the PROFILE-GENERIC core (any `C²` profile `g` that is `≥ 0`, decreasing, `g(1) = 0`, `g' ≤ 0` on `[0,1]`; any
`b ∈ [0,1]`), then its instance for the outer profile in the `a`-form. The same core serves the hat form of wDH (`b = 1/a`,
`ĝ = a·g`, `h_z(g) = h_{az}(ĝ)/a²`) and, at `z = g(0)` (`t_z = 0`), Lemma C (`lemmaC_of_hub`). -/

/-- `G₁'' = (1 − bt) g'' − 2b g'` for a profile `(g, g', g'')` -/
noncomputable def G1g (g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ := (1 - b * t) * g2 t - 2 * (b * g1 t)

/-- `G₂'' = (1 − bt)(g'² + g g'') − 2b g g'` -/
noncomputable def G2g (g g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (1 - b * t) * (g1 t * g1 t + g t * g2 t) - 2 * (b * (g t * g1 t))

/-- on `[t_z, 1]`: `G₂'' ≥ (1 − bt) g g'' ≥ −z M` (`0 ≤ g ≤ z`, `g' ≤ 0`, `0 ≤ b ≤ 1`) -/
lemma G2_lower_g (g g1 g2 : ℝ → ℝ) {b z M t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg0 : 0 ≤ g t) (hgz : g t ≤ z) (hg1 : g1 t ≤ 0) (hM : |(1 - b * t) * g2 t| ≤ M) : -(z * M) ≤ G2g g g1 g2 b t := by
  have hbt : b * t ≤ 1 := by nlinarith
  have h1bt : 0 ≤ 1 - b * t := by linarith
  have k1 : 0 ≤ (1 - b * t) * (g1 t * g1 t) := mul_nonneg h1bt (mul_self_nonneg _)
  have k2 : 0 ≤ -(2 * (b * (g t * g1 t))) := by
    have := mul_nonneg (mul_nonneg hb0 hg0) (neg_nonneg.2 hg1); linarith
  have k3 : -M ≤ (1 - b * t) * g2 t := (abs_le.1 hM).1
  have k4 : g t * (-M) ≤ g t * ((1 - b * t) * g2 t) := mul_le_mul_of_nonneg_left k3 hg0
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM
  have k5 : z * (-M) ≤ g t * (-M) := by
    have := mul_le_mul_of_nonneg_right hgz hM0; linarith
  have hG : G2g g g1 g2 b t = (1 - b * t) * (g1 t * g1 t) + g t * ((1 - b * t) * g2 t) - 2 * (b * (g t * g1 t)) := by
    unfold G2g; ring
  rw [hG]
  linarith

/-- THE CORE: one `a`-subcell (kernel structure facts + per-piece real bounds) ⇒ the Huber inequality for `ξ ≥ 3` -/
theorem hub_core (g g1 g2 : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ g u ∧ g u ≤ g s) (hgone : g 1 = 0)
    (hg1np : ∀ t ∈ Set.Icc (0 : ℝ) 1, g1 t ≤ 0) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (cl : BCell2)
    (h5 : blocksCover 0 (64 - 2) cl.blocks = true) (h6 : cl.vecs = expVecs 64 2 cl)
    (h7 : cl.vecs.all (fun (c, G) => vecTail 64 G c) = true) (hl1 : cl.lo1.length = 64)
    (hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), vz (cl.lo1.getD i 0) ≤ G1g g1 g2 b t)
    (hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64), vz (cl.lo2.getD i 0) / 2 ≤ G2g g g1 g2 b t)
    (hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ g t ∧ g t ≤ vz (cl.zs.getD k (0, 0)).2)
    (hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz (cl.Ms.getD r 0))
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (z : ℝ) (hz : 0 < z) (hzg : z ≤ g 0) (ξ : ℝ) (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
  have hξ0 : 0 < ξ := by linarith
  have hD := D_pos
  have hK : (0 : ℝ) < 2 * (D : ℝ) ^ 2 := mul_pos two_pos (pow_pos hD 2)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hc1 : Continuous g1 := continuous_iff_continuousAt.2 fun t => (hg1 t).continuousAt
  have cG1 : Continuous (G1g g1 g2 b) := by unfold G1g; fun_prop
  have cG2 : Continuous (G2g g g1 g2 b) := by unfold G2g; fun_prop
  -- vector positivity (g2 + g4)
  have vpos : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → v.length = 64 → 0 ≤ sumZ (wP ξ) 0 v := by
    intro v G hv hlen
    have ht : vecTail 64 G v = true := List.all_eq_true.1 h7 (v, G) hv
    refine vec_pos v G ht (fun g' hg' => ?_) ξ hξ
    obtain ⟨wu, w1, w2, w3⟩ := hcen v G hv g' hg'
    exact ⟨wu, w1, by rw [hlen, w2], w3⟩
  -- t_z by the intermediate value theorem
  have hzI : z ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hgone]; exact hz.le, hzg⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hgT⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hgc.continuousOn hzI
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) T, z ≤ g t := fun t ht => by
    rw [← hgT]; exact (hanti t T ht.1 ht.2 hT1).2
  have hge : ∀ t ∈ Set.Icc T 1, g t ≤ z := fun t ht => by
    rw [← hgT]; exact (hanti T t hT0 ht.1 ht.2).2
  -- S1: the Huber identity
  have hI := WDG234S1.huber_I g g1 g2 hg hg1 hc2 b z T ξ hξ0.ne' hT0 hT1 hgT hle hge hgone
  have hI' : ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) =
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - Real.cos (ξ * t))) +
        ∫ t in T..1, G2g g g1 g2 b t * (1 - Real.cos (ξ * t)) := hI
  -- the piece of t_z
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = min ⌊T * 64⌋₊ 63 := ⟨_, rfl⟩
  have hj : j < 64 := by rw [hjdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hjT : (j : ℝ) / 64 ≤ T := by
    have h1' : (j : ℝ) ≤ ⌊T * 64⌋₊ := by rw [hjdef]; exact_mod_cast min_le_left _ _
    have h2' : (⌊T * 64⌋₊ : ℝ) ≤ T * 64 := Nat.floor_le (mul_nonneg hT0 (by norm_num))
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hTj : T ≤ ((j : ℝ) + 1) / 64 := by
    rcases le_or_gt ⌊T * 64⌋₊ 63 with h | h
    · have hj' : j = ⌊T * 64⌋₊ := by rw [hjdef]; exact min_eq_left h
      have := Nat.lt_floor_add_one (T * 64)
      rw [le_div_iff₀ (by norm_num), hj']; linarith
    · have hj' : j = 63 := by rw [hjdef]; exact min_eq_right h.le
      rw [hj']; norm_num; linarith
  have hzT := hZ j hj T ⟨hjT, hTj⟩
  rw [hgT] at hzT
  have hz0 : 0 ≤ z := hz.le
  -- final step: ξ² ∫ ≥ Σ c_i w_i ≥ 0
  suffices hS : ∃ c : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range 64, c i * wP ξ i ∧ ∑ i ∈ Finset.range 64, c i * wP ξ i ≤
      z * (∫ t in (0 : ℝ)..T, G1g g1 g2 b t * (1 - Real.cos (ξ * t))) + ∫ t in T..1, G2g g g1 g2 b t * (1 - Real.cos (ξ * t)) by
    obtain ⟨c, hc0, hc1'⟩ := hS
    have hpos : 0 ≤ ξ ^ 2 * ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
      rw [hI']; linarith
    have hξ2 : 0 < ξ ^ 2 := pow_pos hξ0 2
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hpos) hξ2
  rcases lt_or_ge j 62 with hj62 | hj62
  · -- BLOCK configurations (concavity in z: convex combination of the two z-end vectors)
    obtain ⟨s, len, G, hbm, hsj, hjs, hse⟩ := blocksCover_sound cl.blocks 0 (64 - 2) h5 j (Nat.zero_le j) (by omega)
    obtain ⟨zl, hzl⟩ : ∃ zl : ℤ, zl = (zhullB cl.zs s len).1 := ⟨_, rfl⟩
    obtain ⟨zh, hzh⟩ : ∃ zh : ℤ, zh = (zhullB cl.zs s len).2 := ⟨_, rfl⟩
    have hzl1 : zl ≤ (cl.zs.getD j (0, 0)).1 := by
      have := zminB_le cl.zs (len - 1) s (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at this; rw [hzl]; exact this
    have hzh1 : (cl.zs.getD j (0, 0)).2 ≤ zh := by
      have := le_zmaxB cl.zs (len - 1) s (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at this; rw [hzh]; exact this
    have hzlz : vz zl ≤ z := le_trans (vz_le hzl1) hzT.1
    have hzzh : z ≤ vz zh := le_trans hzT.2 (vz_le hzh1)
    obtain ⟨lam, hl0, hl1', hzlam⟩ : ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ z = (1 - lam) * vz zl + lam * vz zh := by
      rcases eq_or_lt_of_le (le_trans hzlz hzzh) with h | h
      · exact ⟨0, le_refl _, zero_le_one, by linarith⟩
      · have hne : vz zh - vz zl ≠ 0 := by linarith
        obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (z - vz zl) / (vz zh - vz zl) := ⟨_, rfl⟩
        have hw2 : w * (vz zh - vz zl) = z - vz zl := by rw [hw]; exact div_mul_cancel₀ _ hne
        refine ⟨w, by rw [hw]; exact div_nonneg (by linarith) (by linarith),
          by rw [hw]; exact (div_le_one (by linarith)).2 (by linarith), by linarith⟩
    obtain ⟨hml, hmh⟩ := mem_expVecs_blk cl hbm
    rw [← h6, ← hzl] at hml
    rw [← h6, ← hzh] at hmh
    have hlenl : (blkC s len zl cl.lo1 cl.lo2).length = 64 := by
      unfold blkC; rw [mkVec_length, hl1]
    have hlenh : (blkC s len zh cl.lo1 cl.lo2).length = 64 := by
      unfold blkC; rw [mkVec_length, hl1]
    have Vl := vpos _ _ hml hlenl
    have Vh := vpos _ _ hmh hlenh
    have el : blkC s len zl cl.lo1 cl.lo2 = mkVec (blkCoef s len zl cl.lo1 cl.lo2) 0 64 := by
      unfold blkC; rw [hl1]
    have eh : blkC s len zh cl.lo1 cl.lo2 = mkVec (blkCoef s len zh cl.lo1 cl.lo2) 0 64 := by
      unfold blkC; rw [hl1]
    rw [el, sumZ_vec64] at Vl
    rw [eh, sumZ_vec64] at Vh
    obtain ⟨vl, hvl⟩ : ∃ f : ℕ → ℝ, f = fun i => ((blkCoef s len zl cl.lo1 cl.lo2 i : ℤ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨vh, hvh⟩ : ∃ f : ℕ → ℝ, f = fun i => ((blkCoef s len zh cl.lo1 cl.lo2 i : ℤ) : ℝ) := ⟨_, rfl⟩
    have Vl' : 0 ≤ ∑ i ∈ Finset.range 64, vl i * wP ξ i := by rw [hvl]; exact Vl
    have Vh' : 0 ≤ ∑ i ∈ Finset.range 64, vh i * wP ξ i := by rw [hvh]; exact Vh
    refine ⟨fun i => ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ Finset.range 64, (((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          (1 - lam) / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, vl i * wP ξ i) +
            lam / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, vh i * wP ξ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hK.le) Vl') (mul_nonneg (div_nonneg hl0 hK.le) Vh')
    · have bl1 : ∀ i, i < s + len → vl i ≤ 2 * (D : ℝ) ^ 2 * (vz zl * vz (cl.lo1.getD i 0)) := by
        intro i hi; simp only [hvl]; rw [← vz_mul_vz]; exact_mod_cast (blk_int s len zl cl.lo1 cl.lo2 i).1 hi
      have bh1 : ∀ i, i < s + len → vh i ≤ 2 * (D : ℝ) ^ 2 * (vz zh * vz (cl.lo1.getD i 0)) := by
        intro i hi; simp only [hvh]; rw [← vz_mul_vz]; exact_mod_cast (blk_int s len zh cl.lo1 cl.lo2 i).1 hi
      have bl2 : ∀ i, s ≤ i → vl i ≤ 2 * (D : ℝ) ^ 2 * (vz (cl.lo2.getD i 0) / 2) := by
        intro i hi; simp only [hvl]; rw [← vz_half]; exact_mod_cast (blk_int s len zl cl.lo1 cl.lo2 i).2 hi
      have bh2 : ∀ i, s ≤ i → vh i ≤ 2 * (D : ℝ) ^ 2 * (vz (cl.lo2.getD i 0) / 2) := by
        intro i hi; simp only [hvh]; rw [← vz_half]; exact_mod_cast (blk_int s len zh cl.lo1 cl.lo2 i).2 hi
      have cA : ∀ i, i < s + len → ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2) ≤ z * vz (cl.lo1.getD i 0) := by
        intro i hi
        rw [div_le_iff₀ hK, hzlam]
        have := add_le_add (mul_le_mul_of_nonneg_left (bl1 i hi) (by linarith : (0 : ℝ) ≤ 1 - lam))
          (mul_le_mul_of_nonneg_left (bh1 i hi) hl0)
        linarith
      have cB : ∀ i, s ≤ i → ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2) ≤ vz (cl.lo2.getD i 0) / 2 := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := add_le_add (mul_le_mul_of_nonneg_left (bl2 i hi) (by linarith : (0 : ℝ) ≤ 1 - lam))
          (mul_le_mul_of_nonneg_left (bh2 i hi) hl0)
        linarith
      exact master (G1g g1 g2 b) (G2g g g1 g2 b) cG1 cG2 ξ z T hz0 j hj hjT hTj
        (fun i => vz (cl.lo1.getD i 0)) (fun i => vz (cl.lo2.getD i 0) / 2)
        (fun i => ((1 - lam) * vl i + lam * vh i) / (2 * (D : ℝ) ^ 2))
        (fun i hi t ht => hA1 i (by omega) t ht)
        (fun t ht => hA1 j hj t ⟨ht.1, le_trans ht.2 hTj⟩)
        (fun t ht => hB2 j hj t ⟨le_trans hjT ht.1, ht.2⟩)
        (fun i _ hi t ht => hB2 i hi t ht)
        (fun i hi => cA i (by omega)) (cA j (by omega)) (cB j hsj) (fun i hi _ => cB i (by omega))
  · -- SCALED last pieces j ∈ {62, 63}
    obtain ⟨r, hr, hjr⟩ : ∃ r, r < 2 ∧ j = 64 - 2 + r := ⟨j - 62, by omega, by omega⟩
    obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = cl.Ms.getD r 0 := ⟨_, rfl⟩
    have hMj : ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz M := by
      have := hM r hr
      rw [← hjr, ← hMdef] at this; exact this
    have hmem := mem_expVecs_scl cl hr
    rw [← h6, ← hjr, ← hMdef] at hmem
    have hlen : (sclC2 64 j cl.lo1 M).length = 64 := mkVec_length _ 64 0
    have Vs := vpos _ _ hmem hlen
    unfold sclC2 at Vs
    rw [sumZ_vec64] at Vs
    obtain ⟨sv, hsv⟩ : ∃ f : ℕ → ℝ, f = fun i => ((sclCoef j cl.lo1 M i : ℤ) : ℝ) := ⟨_, rfl⟩
    have Vs' : 0 ≤ ∑ i ∈ Finset.range 64, sv i * wP ξ i := by rw [hsv]; exact Vs
    -- G₂'' ≥ −zM on [T, 1]
    have hG2 : ∀ t ∈ Set.Icc T 1, -(z * vz M) ≤ G2g g g1 g2 b t := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans hT0 ht.1
      exact G2_lower_g g g1 g2 hb0 hb1 ht0 ht.2 (hanti 0 t le_rfl ht0 ht.2).1 (hge t ht) (hg1np t ⟨ht0, ht.2⟩)
        (hMj t ⟨le_trans hjT ht.1, ht.2⟩)
    refine ⟨fun i => z * sv i / (2 * (D : ℝ) ^ 2), ?_, ?_⟩
    · have hsum : ∑ i ∈ Finset.range 64, (z * sv i / (2 * (D : ℝ) ^ 2)) * wP ξ i =
          z / (2 * (D : ℝ) ^ 2) * (∑ i ∈ Finset.range 64, sv i * wP ξ i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      exact mul_nonneg (div_nonneg hz0 hK.le) Vs'
    · have s1 : ∀ i, i ≤ j → sv i ≤ 2 * (D : ℝ) ^ 2 * vz (cl.lo1.getD i 0) := by
        intro i hi; simp only [hsv]; rw [← vz_2D]; exact_mod_cast (scl_int j cl.lo1 M i).1 hi
      have s2 : ∀ i, j ≤ i → sv i ≤ 2 * (D : ℝ) ^ 2 * (-vz M) := by
        intro i hi
        have h' := (scl_int j cl.lo1 M i).2 hi
        have e' : ((2 * D * (-M) : ℤ) : ℝ) = 2 * (D : ℝ) ^ 2 * (-vz M) := by
          rw [vz_2D, vz_neg]
        simp only [hsv]; rw [← e']; exact_mod_cast h'
      have cA : ∀ i, i ≤ j → z * sv i / (2 * (D : ℝ) ^ 2) ≤ z * vz (cl.lo1.getD i 0) := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := mul_le_mul_of_nonneg_left (s1 i hi) hz0
        linarith
      have cB : ∀ i, j ≤ i → z * sv i / (2 * (D : ℝ) ^ 2) ≤ -(z * vz M) := by
        intro i hi
        rw [div_le_iff₀ hK]
        have := mul_le_mul_of_nonneg_left (s2 i hi) hz0
        linarith
      exact master (G1g g1 g2 b) (G2g g g1 g2 b) cG1 cG2 ξ z T hz0 j hj hjT hTj
        (fun i => vz (cl.lo1.getD i 0)) (fun _ => -(z * vz M)) (fun i => z * sv i / (2 * (D : ℝ) ^ 2))
        (fun i hi t ht => hA1 i (by omega) t ht)
        (fun t ht => hA1 j hj t ⟨ht.1, le_trans ht.2 hTj⟩)
        (fun t ht => hG2 t ⟨ht.1, le_trans ht.2 (by
          have : (j : ℝ) + 1 ≤ 64 := by exact_mod_cast Nat.succ_le_of_lt hj
          linarith)⟩)
        (fun i hij hi t ht => hG2 t ⟨by
            have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hij
            have h1' : ((j : ℝ) + 1) / 64 ≤ (i : ℝ) / 64 := by linarith
            linarith [ht.1],
          by
            have : (i : ℝ) + 1 ≤ 64 := by exact_mod_cast Nat.succ_le_of_lt hi
            linarith [ht.2]⟩)
        (fun i hi => cA i hi.le) (cA j le_rfl) (cB j le_rfl) (fun i hi _ => cB i hi.le)

/-- the Huber inequality at one `(m, a, z, ξ)` (= `WDG234HB.HcosP`, written out with `WDG234LC.gprof`) -/
def HubCos (m : ℕ) (a z ξ : ℝ) : Prop :=
  0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
    (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
      Real.cos (ξ * t)

/-- `t_z = 0` slice: the Huber inequality at the top level `z = g(0)` IS Lemma C (`I_{g(0)} = ½ I_LemmaC`) -/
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

/-- the `a`-form instance: per-subcell kernel checks ⇒ the Huber inequality on the subcell, every `ξ ≥ 3` -/
theorem bcell2_sound (cl : BCell2) (hpre : bcell2Pre 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (hA : 0 < vz cl.A.lo) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, cl.A.mem a → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 → ∀ ξ : ℝ, 3 ≤ ξ →
      HubCos m a z ξ := by
  intro m hm a ha z hz hzg ξ hξ
  have ha0 : 0 < a := lt_of_lt_of_le hA ha.1
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (m : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  have hE : Ebox.mem e := by rw [he]; exact memE m hm
  have hB : Bbox.mem b := by rw [hb]; exact memB m hm
  unfold bcell2Pre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hpre
  obtain ⟨hl1, hb1'⟩ := los1OK_sound ha0 ha hE hB cl.lo1 0 h1
  obtain ⟨hl2, hb2'⟩ := losOK_sound ha0 ha hE hB cl.lo2 0 h2
  obtain ⟨hl3, hb3'⟩ := zsOK_sound ha0 ha hE hB cl.zs 0 h3
  simp only [zero_add] at hl1 hl2 hl3
  have hg_eq : ∀ t, WDG234LC.gprof m a t = ggf a e t := fun t => by rw [he]; exact gprof_eq m hm0 ha0 t
  have hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ ggf a e u ∧ ggf a e u ≤ ggf a e s := by
    intro s u hs hsu hu
    have := WDG234LC.gprof_anti hm0 ha0 hs hsu hu
    rw [hg_eq, hg_eq] at this
    exact this
  have hg1 : ggf a e 1 = 0 := by simp [ggf, nnf, Rr_one]
  have hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo1.getD i 0) ≤ G1g (g1f a e) (g2f a e) b t := by
    intro i hi t ht
    exact losBound_get _ cl.lo1 0 i hb1' (by omega) t (by simpa using ht)
  have hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo2.getD i 0) / 2 ≤ G2g (ggf a e) (g1f a e) (g2f a e) b t := by
    intro i hi t ht
    have := losBound_get _ cl.lo2 0 i hb2' (by omega) t (by simpa using ht)
    have hF : F2f a e b t = 2 * G2g (ggf a e) (g1f a e) (g2f a e) b t := by unfold F2f G2g; ring
    rw [hF] at this; linarith
  have hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ ggf a e t ∧ ggf a e t ≤ vz (cl.zs.getD k (0, 0)).2 := by
    intro k hk t ht
    exact (zsBound_get _ cl.zs 0 k hb3' (by omega)).2 t (by simpa using ht)
  have hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1,
      |(1 - b * t) * g2f a e t| ≤ vz (cl.Ms.getD r 0) := by
    intro r hr
    exact MOK_sound ha0 ha hE hB (64 - 2 + r) (cl.Ms.getD r 0) (List.all_eq_true.1 h4 r (List.mem_range.2 hr))
  have hcore := hub_core (ggf a e) (g1f a e) (g2f a e) (hd_g ha0 e) (hd_g1 ha0 e) (cont_g2 ha0 e) hanti hg1
    (fun t ht => g1f_nonpos ha0 he0 ht.1 ht.2) b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz
    (by rw [← hg_eq 0]; exact hzg) ξ hξ
  have hgoal : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
        Real.cos (ξ * t)) = (fun t => (1 - b * t) * WDG234S1.hub z (ggf a e t) * Real.cos (ξ * t)) := by
    funext t; rw [hg_eq t, hb]; rfl
  unfold HubCos
  rw [hgoal]
  exact hcore

/-! ### g8: centre ranges, the cell list, the `a`-covering -/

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

lemma centre_of_wuCells (cells : List BCell2) (cl : BCell2) (hcl : cl ∈ cells) (g : ℕ) (wu : List (Iz × Iz))
    (h : wuCells2 64 g cells wu = true) : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → g < G → vecOK 64 v wu = true := by
  intro v G hv hg
  unfold wuCells2 at h
  have h1 := List.all_eq_true.1 h cl hcl
  unfold cell2CentreOK at h1
  have h2 := List.all_eq_true.1 h1 (v, G) hv
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h3 | h3
  · omega
  · exact h3

/-- covering of `[vz p, vz q]` by consecutive subcells -/
def coverOK2 : ℤ → ℤ → List BCell2 → Bool
  | p, q, [] => decide (q < p)
  | p, q, cl :: cls => decide (cl.A.lo ≤ p) && (decide (q ≤ cl.A.hi) || coverOK2 cl.A.hi q cls)

lemma coverOK2_sound : ∀ (cls : List BCell2) (p q : ℤ), coverOK2 p q cls = true →
    ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∃ cl ∈ cls, cl.A.mem a
  | [], p, q, h, a, h1, h2 => by
    simp only [coverOK2, decide_eq_true_eq] at h
    have : vz q < vz p := by unfold vz; exact div_lt_div_of_pos_right (by exact_mod_cast h) D_pos
    linarith
  | cl :: cls, p, q, h, a, h1, h2 => by
    simp only [coverOK2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    rcases le_or_gt a (vz cl.A.hi) with ha | ha
    · exact ⟨cl, List.mem_cons_self .., le_trans (vz_le hlo) h1, ha⟩
    · rcases hrest with hq | hc
      · exact absurd (le_trans h2 (vz_le hq)) (not_le.2 ha)
      · obtain ⟨cl', hm, hmem⟩ := coverOK2_sound cls cl.A.hi q hc a ha.le h2
        exact ⟨cl', List.mem_cons_of_mem _ hm, hmem⟩

/-- LEAF ASSEMBLY: per-cell checks + centre facts + covering ⇒ the Huber inequality on `[vz p, vz q]`, `ξ ≥ 3` -/
theorem leaf_sound (cells : List BCell2) (hpre : ∀ cl ∈ cells, bcell2Pre 64 2 cl = true)
    (hcen : ∀ cl ∈ cells, ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (hA : ∀ cl ∈ cells, 0 < vz cl.A.lo) (p q : ℤ) (hcov : coverOK2 p q cells = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, vz p ≤ a → a ≤ vz q → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  obtain ⟨cl, hcl, hmem⟩ := coverOK2_sound cells p q hcov a h1 h2
  exact bcell2_sound cl (hpre cl hcl) (hcen cl hcl) (hA cl hcl) m hm a hmem z hz hzg ξ hξ

/-! ===== wDG run 14: HAT instance (v5 parametric checker + soundness part 6) ===== -/

/-! ## v5 (wDG run 13; manager 21:06/21:15/21:31): ONE checker for both profiles — the per-subcell checks take the profile PROGRAM
`prof : T A E B ↦ (g, g', g'', 1 − βt)` as a parameter. Instances: the a-form `profIv` (band, R1) and the HAT form `profIvB`
(R2, `b = 1/a`, wDB r15/hub/hatform.py op sequence copied 1:1). `F2ivP profIv` has the same op sequence as wDJ's `F2iv`, so the
a-form data of the band is unchanged. Everything after the per-piece enclosures (blocks, vectors, centres, tails) is shared (v3). -/

def QUARTER : Iz := ⟨D / 4, D / 4⟩

/-- HAT profile `ĝ = (1 − t²)(1 + ε/(2(1 + b²t²))) / (√(1 + b²) + √(1 + b²t²))` with its two derivatives and `1 − βt`
(wDB r15/hub/hatform.py `profIvB`, every line one kit op, same order) -/
def profIvB (T Bb E B : Iz) : Option (Iz × Iz × Iz × Iz) := do
  let one := Iz.c 1
  let b2 := Bb.mul Bb
  let t2 := T.mul T
  let w := one.add (b2.mul t2)
  let w1 := (Iz.c 2).mul (b2.mul T)
  let w2 := (Iz.c 2).mul b2
  let iw ← w.inv
  let iw2 := iw.mul iw
  let iw3 := iw2.mul iw
  let eh := E.mul Iz.half
  let v := one.add (eh.mul iw)
  let v1 := ((eh.mul w1).mul iw2).neg
  let v2 := (eh.mul ((w2.mul iw2).sub ((Iz.c 2).mul ((w1.mul w1).mul iw3)))).neg
  let st ← w.sqrt
  let s1 ← (one.add b2).sqrt
  let ist ← st.inv
  let d := s1.add st
  let d1 := (w1.mul Iz.half).mul ist
  let d2 := ((w2.mul Iz.half).mul ist).sub (((w1.mul w1).mul QUARTER).mul (iw.mul ist))
  let u := one.sub t2
  let u1 := ((Iz.c 2).mul T).neg
  let u2 := Iz.c (-2)
  let N0 := u.mul v
  let N1 := (u1.mul v).add (u.mul v1)
  let N2 := ((u2.mul v).add ((Iz.c 2).mul (u1.mul v1))).add (u.mul v2)
  let idd ← d.inv
  let g := N0.mul idd
  let g1 := ((N1.mul d).sub (N0.mul d1)).mul (idd.mul idd)
  let g2 := ((N2.sub ((Iz.c 2).mul (g1.mul d1))).sub (g.mul d2)).mul idd
  let bt := one.sub (B.mul T)
  pure (g, g1, g2, bt)

/-- the profile program type -/
abbrev ProfProg := Iz → Iz → Iz → Iz → Option (Iz × Iz × Iz × Iz)

def G1ivP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (_, g1, g2, bt) => some ((bt.mul g2).sub ((Iz.c 2).mul (B.mul g1)))
  | none => none

def F2ivP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (g, g1, g2, bt) =>
    some ((bt.mul (((Iz.c 2).mul (g1.mul g1)).add ((Iz.c 2).mul (g.mul g2)))).sub ((Iz.c 4).mul (B.mul (g.mul g1))))
  | none => none

def gIvP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (g, _, _, _) => some g
  | none => none

def MIvP (prof : ProfProg) (T A E B : Iz) : Option Iz :=
  match prof T A E B with
  | some (_, _, g2, bt) => some (bt.mul g2)
  | none => none

def los1OKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls => (match G1ivP prof (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && los1OKP prof N A E B (i + 1) ls

def losOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List ℤ → Bool
  | i, [] => i == N
  | i, l :: ls => (match F2ivP prof (tpiece N i) A E B with
     | some J => decide (l ≤ J.lo)
     | none => false) && losOKP prof N A E B (i + 1) ls

def zsOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) : ℕ → List (ℤ × ℤ) → Bool
  | i, [] => i == N
  | i, (zl, zh) :: zs =>
    (match gIvP prof (tpiece N i) A E B with
     | some J => decide (0 ≤ zl) && decide (zl ≤ J.lo) && decide (J.hi ≤ zh)
     | none => false) && zsOKP prof N A E B (i + 1) zs

def MOKP (prof : ProfProg) (N : ℕ) (A E B : Iz) (j : ℕ) (M : ℤ) : Bool :=
  match MIvP prof ⟨(j : ℤ) * (D / N), D⟩ A E B with
  | some J => decide (J.absUp ≤ M)
  | none => false

/-- per-subcell checks with the profile program as a parameter (`bcellPreP profIv` = `bcell2Pre` up to wDJ's `F2iv`) -/
def bcellPreP (prof : ProfProg) (N KS : ℕ) (cl : BCell2) : Bool :=
  los1OKP prof N cl.A Ebox Bbox 0 cl.lo1 && losOKP prof N cl.A Ebox Bbox 0 cl.lo2 && zsOKP prof N cl.A Ebox Bbox 0 cl.zs &&
  (List.range KS).all (fun r => MOKP prof N cl.A Ebox Bbox (N - KS + r) (cl.Ms.getD r 0)) &&
  blocksCover 0 (N - KS) cl.blocks && decide (cl.vecs = expVecs N KS cl) &&
  cl.vecs.all (fun (c, G) => vecTail N G c)

/-! ## Soundness, part 6 (wDG run 14): the HAT instance of the ONE checker.
(h7) the parametric per-piece checks `los1OKP/losOKP/zsOKP/MOKP` are sound for ANY profile program that encloses a real
profile (`ProfOK`); (gen) one subcell ⇒ Huber inequality for any such profile (`bcellP_sound` = `hub_core` behind the
parametric checks); (h1–h2) the real hat profile with the expression tree of `profIvB` and `profIvB_sound`; (h3) its derivative
chain and continuity; (h4) `ĝ ≥ 0` decreasing, `ĝ(1) = 0`, `ĝ' ≤ 0` on `[0,1]`; (h5) `a·g = ĝ(·; 1/a, 1/m)`; (h6) scaling
`h_z(y/a) = h_{az}(y)/a²`; (h8) the hat cell theorem `hatcell_sound` and the leaf assembly `hatleaf_sound`. -/

/-- `prof` encloses `(g, g', g'', 1 − bt)` at every point of every input interval `T` (parameters `A E B` fixed) -/
def ProfOK (prof : ProfProg) (A E B : Iz) (g g1 g2 : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ (T : Iz) (t : ℝ) (gI g1I g2I btI : Iz), T.mem t → prof T A E B = some (gI, g1I, g2I, btI) →
    gI.mem (g t) ∧ g1I.mem (g1 t) ∧ g2I.mem (g2 t) ∧ btI.mem (1 - b * t)

/-- `F₂ = 2 G₂''` for a profile `(g, g', g'')` -/
noncomputable def F2g (g g1 g2 : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (1 - b * t) * (2 * (g1 t * g1 t) + 2 * (g t * g2 t)) - 4 * (b * (g t * g1 t))

section profsound
variable {prof : ProfProg} {A E B : Iz} {g g1 g2 : ℝ → ℝ} {b : ℝ}

theorem G1ivP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : G1ivP prof T A E B = some J) : J.mem (G1g g1 g2 b t) := by
  unfold G1ivP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨_, m1, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_sub (mem_mul mb m2) (mem_mul mem_two (mem_mul hb m1))

theorem F2ivP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : F2ivP prof T A E B = some J) : J.mem (F2g g g1 g2 b t) := by
  unfold F2ivP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨m0, m1, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_sub (mem_mul mb (mem_add (mem_mul mem_two (mem_mul m1 m1)) (mem_mul mem_two (mem_mul m0 m2))))
      (mem_mul mem_four (mem_mul hb (mem_mul m0 m1)))

theorem gIvP_sound (hp : ProfOK prof A E B g g1 g2 b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : gIvP prof T A E B = some J) : J.mem (g t) := by
  unfold gIvP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    exact (hp T t _ _ _ _ ht hq).1

theorem MIvP_sound (hp : ProfOK prof A E B g g1 g2 b) {T J : Iz} {t : ℝ} (ht : T.mem t)
    (h : MIvP prof T A E B = some J) : J.mem ((1 - b * t) * g2 t) := by
  unfold MIvP at h
  rcases hq : prof T A E B with _ | ⟨gI, g1I, g2I, btI⟩
  · rw [hq] at h; cases h
  · rw [hq] at h
    cases h
    obtain ⟨_, _, m2, mb⟩ := hp T t gI g1I g2I btI ht hq
    exact mem_mul mb m2

theorem los1OKP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), los1OKP prof 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (G1g g1 g2 b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [los1OKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [los1OKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : G1ivP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := G1ivP_sound hp hb (mem_tpiece (by exact_mod_cast ht)) hJ
      exact le_trans (vz_le h1) hm.1

theorem losOKP_sound (hp : ProfOK prof A E B g g1 g2 b) (hb : B.mem b) :
    ∀ (ls : List ℤ) (i : ℕ), losOKP prof 64 A E B i ls = true → i + ls.length = 64 ∧ losBound (F2g g g1 g2 b) 64 i ls := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    simp only [losOKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons l ls ih =>
    intro i h
    simp only [losOKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    intro t ht
    cases hJ : F2ivP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, decide_eq_true_eq] at h1
      have hm := F2ivP_sound hp hb (mem_tpiece (by exact_mod_cast ht)) hJ
      exact le_trans (vz_le h1) hm.1

theorem zsOKP_sound (hp : ProfOK prof A E B g g1 g2 b) :
    ∀ (zs : List (ℤ × ℤ)) (i : ℕ), zsOKP prof 64 A E B i zs = true → i + zs.length = 64 ∧ zsBound g 64 i zs := by
  intro zs
  induction zs with
  | nil =>
    intro i h
    simp only [zsOKP, beq_iff_eq] at h
    exact ⟨by simpa using h, trivial⟩
  | cons p zs ih =>
    obtain ⟨zl, zh⟩ := p
    intro i h
    simp only [zsOKP, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hl, hb'⟩ := ih (i + 1) h2
    refine ⟨by simp only [List.length_cons]; omega, ?_, hb'⟩
    cases hJ : gIvP prof (tpiece 64 i) A E B with
    | none => simp [hJ] at h1
    | some J =>
      simp only [hJ, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨h0, hlo⟩, hhi⟩ := h1
      refine ⟨h0, fun t ht => ?_⟩
      have hm := gIvP_sound hp (mem_tpiece (by exact_mod_cast ht)) hJ
      exact ⟨le_trans (vz_le hlo) hm.1, le_trans hm.2 (vz_le hhi)⟩

theorem MOKP_sound (hp : ProfOK prof A E B g g1 g2 b) (j : ℕ) (M : ℤ) (h : MOKP prof 64 A E B j M = true) :
    ∀ t ∈ Set.Icc ((j : ℝ) / 64) 1, |(1 - b * t) * g2 t| ≤ vz M := by
  intro t ht
  unfold MOKP at h
  split at h
  · rename_i J hJ
    simp only [decide_eq_true_eq] at h
    have hm := MIvP_sound hp (t := t) ?_ hJ
    · exact le_trans (abs_le_absUp hm) (vz_le h)
    · unfold Iz.mem
      try simp only [Nat.cast_ofNat]
      rw [vz_piece j, vz_D]; exact ht
  · simp at h

end profsound

/-- GENERIC CELL THEOREM: the parametric per-subcell checks with a profile program that encloses a `C²` profile `g ≥ 0`
(decreasing, `g(1) = 0`, `g' ≤ 0` on `[0,1]`) ⇒ the Huber inequality for this profile, every `ξ ≥ 3` -/
theorem bcellP_sound (prof : ProfProg) (cl : BCell2) (hpre : bcellPreP prof 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (g g1 g2 : ℝ → ℝ) (hd0 : ∀ t, HasDerivAt g (g1 t) t) (hd1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hc2 : Continuous g2) (hanti : ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 → 0 ≤ g u ∧ g u ≤ g s) (hgone : g 1 = 0)
    (hg1np : ∀ t ∈ Set.Icc (0 : ℝ) 1, g1 t ≤ 0) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : Bbox.mem b)
    (hp : ProfOK prof cl.A Ebox Bbox g g1 g2 b) (z : ℝ) (hz : 0 < z) (hzg : z ≤ g 0) (ξ : ℝ) (hξ : 3 ≤ ξ) :
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - b * t) * WDG234S1.hub z (g t) * Real.cos (ξ * t) := by
  unfold bcellPreP at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hpre
  obtain ⟨hl1, hb1'⟩ := los1OKP_sound hp hB cl.lo1 0 h1
  obtain ⟨hl2, hb2'⟩ := losOKP_sound hp hB cl.lo2 0 h2
  obtain ⟨hl3, hb3'⟩ := zsOKP_sound hp cl.zs 0 h3
  simp only [zero_add] at hl1 hl2 hl3
  have hA1 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo1.getD i 0) ≤ G1g g1 g2 b t := by
    intro i hi t ht
    exact losBound_get _ cl.lo1 0 i hb1' (by omega) t (by simpa using ht)
  have hB2 : ∀ i : ℕ, i < 64 → ∀ t ∈ Set.Icc ((i : ℝ) / 64) (((i : ℝ) + 1) / 64),
      vz (cl.lo2.getD i 0) / 2 ≤ G2g g g1 g2 b t := by
    intro i hi t ht
    have := losBound_get _ cl.lo2 0 i hb2' (by omega) t (by simpa using ht)
    have hF : F2g g g1 g2 b t = 2 * G2g g g1 g2 b t := by unfold F2g G2g; ring
    rw [hF] at this; linarith
  have hZ : ∀ k : ℕ, k < 64 → ∀ t ∈ Set.Icc ((k : ℝ) / 64) (((k : ℝ) + 1) / 64),
      vz (cl.zs.getD k (0, 0)).1 ≤ g t ∧ g t ≤ vz (cl.zs.getD k (0, 0)).2 := by
    intro k hk t ht
    exact (zsBound_get _ cl.zs 0 k hb3' (by omega)).2 t (by simpa using ht)
  have hM : ∀ r : ℕ, r < 2 → ∀ t ∈ Set.Icc (((64 - 2 + r : ℕ) : ℝ) / 64) 1,
      |(1 - b * t) * g2 t| ≤ vz (cl.Ms.getD r 0) := by
    intro r hr
    exact MOKP_sound hp (64 - 2 + r) (cl.Ms.getD r 0) (List.all_eq_true.1 h4 r (List.mem_range.2 hr))
  exact hub_core g g1 g2 hd0 hd1 hc2 hanti hgone hg1np b hb0 hb1 cl h5 h6 h7 hl1 hA1 hB2 hZ hM hcen z hz hzg ξ hξ

/-! ### (h1) the real hat profile (expression trees of `profIvB`, line by line) -/

lemma mem_quarter : QUARTER.mem (1 / 4) := by
  unfold Iz.mem QUARTER vz; norm_num [D]

noncomputable def hw (b t : ℝ) : ℝ := 1 + b * b * (t * t)
noncomputable def hw1 (b t : ℝ) : ℝ := 2 * (b * b * t)
noncomputable def hw2 (b : ℝ) : ℝ := 2 * (b * b)
noncomputable def hv (e b t : ℝ) : ℝ := 1 + e * (1 / 2) * (hw b t)⁻¹
noncomputable def hv1 (e b t : ℝ) : ℝ := -(e * (1 / 2) * hw1 b t * ((hw b t)⁻¹ * (hw b t)⁻¹))
noncomputable def hv2 (e b t : ℝ) : ℝ :=
  -(e * (1 / 2) * (hw2 b * ((hw b t)⁻¹ * (hw b t)⁻¹) - 2 * (hw1 b t * hw1 b t * ((hw b t)⁻¹ * (hw b t)⁻¹ * (hw b t)⁻¹))))
noncomputable def hst (b t : ℝ) : ℝ := Real.sqrt (hw b t)
noncomputable def hs1 (b : ℝ) : ℝ := Real.sqrt (1 + b * b)
noncomputable def hdd (b t : ℝ) : ℝ := hs1 b + hst b t
noncomputable def hdd1 (b t : ℝ) : ℝ := hw1 b t * (1 / 2) * (hst b t)⁻¹
noncomputable def hdd2 (b t : ℝ) : ℝ :=
  hw2 b * (1 / 2) * (hst b t)⁻¹ - hw1 b t * hw1 b t * (1 / 4) * ((hw b t)⁻¹ * (hst b t)⁻¹)
noncomputable def hN0 (e b t : ℝ) : ℝ := (1 - t * t) * hv e b t
noncomputable def hN1 (e b t : ℝ) : ℝ := -(2 * t) * hv e b t + (1 - t * t) * hv1 e b t
noncomputable def hN2 (e b t : ℝ) : ℝ :=
  ((-2 : ℤ) : ℝ) * hv e b t + 2 * (-(2 * t) * hv1 e b t) + (1 - t * t) * hv2 e b t
/-- the hat profile `ĝ(t; b, e) = (1 − t²)(1 + e/(2(1 + b²t²)))/(√(1 + b²) + √(1 + b²t²))` and its derivatives -/
noncomputable def hg (e b t : ℝ) : ℝ := hN0 e b t * (hdd b t)⁻¹
noncomputable def hg1 (e b t : ℝ) : ℝ :=
  (hN1 e b t * hdd b t - hN0 e b t * hdd1 b t) * ((hdd b t)⁻¹ * (hdd b t)⁻¹)
noncomputable def hg2 (e b t : ℝ) : ℝ :=
  (hN2 e b t - 2 * (hg1 e b t * hdd1 b t) - hg e b t * hdd2 b t) * (hdd b t)⁻¹

/-! ### (h2) the interval program `profIvB` encloses the hat profile -/

theorem profIvB_sound {T Bb E B g g1 g2 bt : Iz} {t b e β : ℝ}
    (ht : T.mem t) (hb : Bb.mem b) (he : E.mem e) (hB : B.mem β) (h : profIvB T Bb E B = some (g, g1, g2, bt)) :
    g.mem (hg e b t) ∧ g1.mem (hg1 e b t) ∧ g2.mem (hg2 e b t) ∧ bt.mem (1 - β * t) := by
  unfold profIvB at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨iw, hiw, st, hstq, s1, hs1q, ist, hist, idd, hidd, rfl, rfl, rfl, rfl⟩ := h
  have mb2 := mem_mul hb hb
  have mt2 := mem_mul ht ht
  have mw : (((Iz.c 1).add ((Bb.mul Bb).mul (T.mul T)))).mem (hw b t) := mem_add mem_one (mem_mul mb2 mt2)
  have mw1 : ((Iz.c 2).mul ((Bb.mul Bb).mul T)).mem (hw1 b t) := mem_mul mem_two (mem_mul mb2 ht)
  have mw2 : ((Iz.c 2).mul (Bb.mul Bb)).mem (hw2 b) := mem_mul mem_two mb2
  have miw : iw.mem (hw b t)⁻¹ := mem_inv mw hiw
  have miw2 := mem_mul miw miw
  have miw3 := mem_mul miw2 miw
  have meh := mem_mul he mem_half
  have mv : ((Iz.c 1).add ((E.mul Iz.half).mul iw)).mem (hv e b t) := mem_add mem_one (mem_mul meh miw)
  have mv1 : (((E.mul Iz.half).mul ((Iz.c 2).mul ((Bb.mul Bb).mul T))).mul (iw.mul iw)).neg.mem (hv1 e b t) :=
    mem_neg (mem_mul (mem_mul meh mw1) miw2)
  have mv2 : ((E.mul Iz.half).mul ((((Iz.c 2).mul (Bb.mul Bb)).mul (iw.mul iw)).sub
      ((Iz.c 2).mul ((((Iz.c 2).mul ((Bb.mul Bb).mul T)).mul ((Iz.c 2).mul ((Bb.mul Bb).mul T))).mul ((iw.mul iw).mul iw))))).neg.mem
      (hv2 e b t) :=
    mem_neg (mem_mul meh (mem_sub (mem_mul mw2 miw2) (mem_mul mem_two (mem_mul (mem_mul mw1 mw1) miw3))))
  have mst : st.mem (hst b t) := mem_sqrt mw hstq
  have ms1 : s1.mem (hs1 b) := mem_sqrt (mem_add mem_one mb2) hs1q
  have mist : ist.mem (hst b t)⁻¹ := mem_inv mst hist
  have md : (s1.add st).mem (hdd b t) := mem_add ms1 mst
  have md1 := mem_mul (mem_mul mw1 mem_half) mist
  have md2 := mem_sub (mem_mul (mem_mul mw2 mem_half) mist) (mem_mul (mem_mul (mem_mul mw1 mw1) mem_quarter) (mem_mul miw mist))
  have mu := mem_sub mem_one mt2
  have mu1 := mem_neg (mem_mul mem_two ht)
  have mu2 := mem_c (-2)
  have mN0 := mem_mul mu mv
  have mN1 := mem_add (mem_mul mu1 mv) (mem_mul mu mv1)
  have mN2 := mem_add (mem_add (mem_mul mu2 mv) (mem_mul mem_two (mem_mul mu1 mv1))) (mem_mul mu mv2)
  have midd : idd.mem (hdd b t)⁻¹ := mem_inv md hidd
  have mg := mem_mul mN0 midd
  have mg1 := mem_mul (mem_sub (mem_mul mN1 md) (mem_mul mN0 md1)) (mem_mul midd midd)
  have mg2 := mem_mul (mem_sub (mem_sub mN2 (mem_mul mem_two (mem_mul mg1 md1))) (mem_mul mg md2)) midd
  exact ⟨mg, mg1, mg2, mem_sub mem_one (mem_mul hB ht)⟩

/-! ### (h3) derivative chain and continuity of the hat profile (`b`, `e` fixed; `w = 1 + b²t² ≥ 1` for EVERY real `t`) -/
section hatderiv
variable (e b : ℝ)

lemma hw_pos (t : ℝ) : 0 < hw b t := by
  unfold hw; have := mul_nonneg (mul_self_nonneg b) (mul_self_nonneg t); linarith
lemma hst_pos (t : ℝ) : 0 < hst b t := Real.sqrt_pos.2 (hw_pos b t)
lemma hst_sq (t : ℝ) : hst b t * hst b t = hw b t := Real.mul_self_sqrt (hw_pos b t).le
lemma hdd_pos (t : ℝ) : 0 < hdd b t := by
  unfold hdd; have := hst_pos b t; have : 0 ≤ hs1 b := Real.sqrt_nonneg _; linarith

lemma hd_hw (t : ℝ) : HasDerivAt (fun t => hw b t) (hw1 b t) t := by
  have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (b * b)).const_add 1
  refine h.congr_deriv ?_; unfold hw1; ring
lemma hd_hw1 (t : ℝ) : HasDerivAt (fun t => hw1 b t) (hw2 b) t := by
  have h := ((hasDerivAt_id' t).const_mul (b * b)).const_mul 2
  refine h.congr_deriv ?_; unfold hw2; ring
lemma hd_hv (t : ℝ) : HasDerivAt (fun t => hv e b t) (hv1 e b t) t := by
  have h := (((hd_hw b t).inv (hw_pos b t).ne').const_mul (e * (1 / 2))).const_add 1
  refine h.congr_deriv ?_; unfold hv1; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hv1 (t : ℝ) : HasDerivAt (fun t => hv1 e b t) (hv2 e b t) t := by
  have hi := (hd_hw b t).inv (hw_pos b t).ne'
  have h := (((hd_hw1 b t).const_mul (e * (1 / 2))).mul (hi.mul hi)).neg
  refine h.congr_deriv ?_; unfold hv2; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hst (t : ℝ) : HasDerivAt (fun t => hst b t) (hdd1 b t) t := by
  have h := (hd_hw b t).sqrt (hw_pos b t).ne'
  refine h.congr_deriv ?_; unfold hdd1 hst; ring
lemma hd_hdd (t : ℝ) : HasDerivAt (fun t => hdd b t) (hdd1 b t) t :=
  (hd_hst b t).const_add (hs1 b)
lemma hd_hdd1 (t : ℝ) : HasDerivAt (fun t => hdd1 b t) (hdd2 b t) t := by
  have h := ((hd_hw1 b t).mul_const (1 / 2)).mul ((hd_hst b t).inv (hst_pos b t).ne')
  refine h.congr_deriv ?_
  unfold hdd2 hdd1
  rw [← hst_sq b t]
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring
lemma hd_hN0 (t : ℝ) : HasDerivAt (fun t => hN0 e b t) (hN1 e b t) t := by
  have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_sub 1).mul (hd_hv e b t)
  refine h.congr_deriv ?_; unfold hN1; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); ring
lemma hd_hN1 (t : ℝ) : HasDerivAt (fun t => hN1 e b t) (hN2 e b t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).neg.mul (hd_hv e b t)).add
    ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_sub 1).mul (hd_hv1 e b t))
  refine h.congr_deriv ?_; unfold hN2; (try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]); push_cast; ring
lemma hd_hg (t : ℝ) : HasDerivAt (fun t => hg e b t) (hg1 e b t) t := by
  have h := (hd_hN0 e b t).mul ((hd_hdd b t).inv (hdd_pos b t).ne')
  refine h.congr_deriv ?_
  have hi : hdd b t * (hdd b t)⁻¹ = 1 := mul_inv_cancel₀ (hdd_pos b t).ne'
  unfold hg1
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  linear_combination (-(hN1 e b t * (hdd b t)⁻¹)) * hi
lemma hd_hg1 (t : ℝ) : HasDerivAt (fun t => hg1 e b t) (hg2 e b t) t := by
  have hi' := (hd_hdd b t).inv (hdd_pos b t).ne'
  have h := (((hd_hN1 e b t).mul (hd_hdd b t)).sub ((hd_hN0 e b t).mul (hd_hdd1 b t))).mul (hi'.mul hi')
  refine h.congr_deriv ?_
  have hi : hdd b t * (hdd b t)⁻¹ = 1 := mul_inv_cancel₀ (hdd_pos b t).ne'
  unfold hg2 hg1 hg
  try simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  linear_combination (hN2 e b t * (hdd b t)⁻¹) * hi

lemma hc_hw : Continuous (fun t => hw b t) := by unfold hw; fun_prop
lemma hc_hw1 : Continuous (fun t => hw1 b t) := by unfold hw1; fun_prop
lemma hc_iw : Continuous (fun t => (hw b t)⁻¹) := (hc_hw b).inv₀ (fun t => (hw_pos b t).ne')
lemma hc_hst : Continuous (fun t => hst b t) := Real.continuous_sqrt.comp (hc_hw b)
lemma hc_ist : Continuous (fun t => (hst b t)⁻¹) := (hc_hst b).inv₀ (fun t => (hst_pos b t).ne')
lemma hc_hdd : Continuous (fun t => hdd b t) := by unfold hdd; exact continuous_const.add (hc_hst b)
lemma hc_idd : Continuous (fun t => (hdd b t)⁻¹) := (hc_hdd b).inv₀ (fun t => (hdd_pos b t).ne')
lemma hc_hv : Continuous (fun t => hv e b t) := by
  unfold hv; exact continuous_const.add (continuous_const.mul (hc_iw b))
lemma hc_hv1 : Continuous (fun t => hv1 e b t) := by
  unfold hv1; exact ((continuous_const.mul (hc_hw1 b)).mul ((hc_iw b).mul (hc_iw b))).neg
lemma hc_hv2 : Continuous (fun t => hv2 e b t) := by
  unfold hv2
  exact (continuous_const.mul ((continuous_const.mul ((hc_iw b).mul (hc_iw b))).sub
    (continuous_const.mul (((hc_hw1 b).mul (hc_hw1 b)).mul (((hc_iw b).mul (hc_iw b)).mul (hc_iw b)))))).neg
lemma hc_hdd1 : Continuous (fun t => hdd1 b t) := by
  unfold hdd1; exact ((hc_hw1 b).mul continuous_const).mul (hc_ist b)
lemma hc_hdd2 : Continuous (fun t => hdd2 b t) := by
  unfold hdd2
  exact (continuous_const.mul (hc_ist b)).sub ((((hc_hw1 b).mul (hc_hw1 b)).mul continuous_const).mul ((hc_iw b).mul (hc_ist b)))
lemma hc_hN0 : Continuous (fun t => hN0 e b t) := by
  unfold hN0; exact (continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv e b)
lemma hc_hN1 : Continuous (fun t => hN1 e b t) := by
  unfold hN1
  exact ((continuous_const.mul continuous_id).neg.mul (hc_hv e b)).add
    ((continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv1 e b))
lemma hc_hN2 : Continuous (fun t => hN2 e b t) := by
  unfold hN2
  exact ((continuous_const.mul (hc_hv e b)).add (continuous_const.mul ((continuous_const.mul continuous_id).neg.mul (hc_hv1 e b)))).add
    ((continuous_const.sub (continuous_id.mul continuous_id)).mul (hc_hv2 e b))
lemma hc_hg : Continuous (fun t => hg e b t) := by
  unfold hg; exact (hc_hN0 e b).mul (hc_idd b)
lemma hc_hg1 : Continuous (fun t => hg1 e b t) := by
  unfold hg1; exact (((hc_hN1 e b).mul (hc_hdd b)).sub ((hc_hN0 e b).mul (hc_hdd1 b))).mul ((hc_idd b).mul (hc_idd b))
lemma hc_hg2 : Continuous (fun t => hg2 e b t) := by
  unfold hg2
  exact (((hc_hN2 e b).sub (continuous_const.mul ((hc_hg1 e b).mul (hc_hdd1 b)))).sub ((hc_hg e b).mul (hc_hdd2 b))).mul (hc_idd b)

end hatderiv

/-! ### (h4) profile facts on `[0,1]` -/
lemma hg_one (e b : ℝ) : hg e b 1 = 0 := by unfold hg hN0; ring

lemma hg_anti {e b : ℝ} (he : 0 ≤ e) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    0 ≤ hg e b u ∧ hg e b u ≤ hg e b s := by
  have hss : s * s ≤ u * u := mul_le_mul hsu hsu hs (le_trans hs hsu)
  have hws : hw b s ≤ hw b u := by
    unfold hw; have := mul_le_mul_of_nonneg_left hss (mul_self_nonneg b); linarith
  have hw0 := hw_pos b s
  have hwu := hw_pos b u
  have hinv : (hw b u)⁻¹ ≤ (hw b s)⁻¹ := inv_anti₀ hw0 hws
  have he2 : 0 ≤ e * (1 / 2) := by linarith
  have hvsu : hv e b u ≤ hv e b s := by
    unfold hv; have := mul_le_mul_of_nonneg_left hinv he2; linarith
  have hv0 : 0 < hv e b u := by
    unfold hv; have := mul_nonneg he2 (inv_nonneg.2 hwu.le); linarith
  have hdsu : hdd b s ≤ hdd b u := by
    unfold hdd hst; have := Real.sqrt_le_sqrt hws; linarith
  have hd0 := hdd_pos b s
  have huu : u * u ≤ 1 * 1 := mul_le_mul hu hu (le_trans hs hsu) zero_le_one
  have hu2 : 0 ≤ 1 - u * u := by linarith
  have hsu2 : 1 - u * u ≤ 1 - s * s := by linarith
  have hid : (hdd b u)⁻¹ ≤ (hdd b s)⁻¹ := inv_anti₀ hd0 hdsu
  have hid0 : 0 ≤ (hdd b u)⁻¹ := (inv_pos.2 (hdd_pos b u)).le
  have k0 : 0 ≤ (1 - u * u) * hv e b u := mul_nonneg hu2 hv0.le
  have k1 : (1 - u * u) * hv e b u ≤ (1 - s * s) * hv e b s := mul_le_mul hsu2 hvsu hv0.le (by linarith)
  unfold hg hN0
  exact ⟨mul_nonneg k0 hid0, mul_le_mul k1 hid hid0 (le_trans k0 k1)⟩

lemma hg1_nonpos {e b : ℝ} (he : 0 ≤ e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : hg1 e b t ≤ 0 := by
  have hw0 := hw_pos b t
  have hiw := inv_nonneg.2 hw0.le
  have he2 : 0 ≤ e * (1 / 2) := by linarith
  have hv0 : 0 ≤ hv e b t := by unfold hv; have := mul_nonneg he2 hiw; linarith
  have hbt : 0 ≤ 2 * (b * b * t) := mul_nonneg zero_le_two (mul_nonneg (mul_self_nonneg b) ht0)
  have hv1n : hv1 e b t ≤ 0 := by
    unfold hv1 hw1
    have : 0 ≤ e * (1 / 2) * (2 * (b * b * t)) * ((hw b t)⁻¹ * (hw b t)⁻¹) :=
      mul_nonneg (mul_nonneg he2 hbt) (mul_nonneg hiw hiw)
    linarith
  have htt : t * t ≤ 1 * 1 := mul_le_mul ht1 ht1 ht0 zero_le_one
  have h1 : 0 ≤ 1 - t * t := by linarith
  have hN1n : hN1 e b t ≤ 0 := by
    unfold hN1
    have k1 : 0 ≤ (2 * t) * hv e b t := mul_nonneg (by linarith) hv0
    have k2 : 0 ≤ (1 - t * t) * (-hv1 e b t) := mul_nonneg h1 (by linarith)
    have e1 : -(2 * t) * hv e b t = -((2 * t) * hv e b t) := by ring
    have e2 : (1 - t * t) * hv1 e b t = -((1 - t * t) * (-hv1 e b t)) := by ring
    rw [e1, e2]; linarith
  have hN00 : 0 ≤ hN0 e b t := by unfold hN0; exact mul_nonneg h1 hv0
  have hd1 : 0 ≤ hdd1 b t := by
    unfold hdd1
    exact mul_nonneg (mul_nonneg (by unfold hw1; exact hbt) (by norm_num)) (inv_nonneg.2 (hst_pos b t).le)
  have hd0 := hdd_pos b t
  have hnum : hN1 e b t * hdd b t - hN0 e b t * hdd1 b t ≤ 0 := by
    have k1 : 0 ≤ (-hN1 e b t) * hdd b t := mul_nonneg (by linarith) hd0.le
    have k2 : 0 ≤ hN0 e b t * hdd1 b t := mul_nonneg hN00 hd1
    have e1 : hN1 e b t * hdd b t = -((-hN1 e b t) * hdd b t) := by ring
    rw [e1]; linarith
  have hii : 0 ≤ (hdd b t)⁻¹ * (hdd b t)⁻¹ := mul_nonneg (inv_nonneg.2 hd0.le) (inv_nonneg.2 hd0.le)
  unfold hg1
  have k := mul_nonneg (neg_nonneg.2 hnum) hii
  have e3 : (hN1 e b t * hdd b t - hN0 e b t * hdd1 b t) * ((hdd b t)⁻¹ * (hdd b t)⁻¹) =
      -((-(hN1 e b t * hdd b t - hN0 e b t * hdd1 b t)) * ((hdd b t)⁻¹ * (hdd b t)⁻¹)) := by ring
  rw [e3]; linarith

/-! ### (h5) the hat profile IS `a·g`: `a · gprof m a t = ĝ(t; 1/a, 1/m)` -/
lemma gprof_hat (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    a * WDG234LC.gprof m a t = hg (1 / (m : ℝ)) (1 / a) t := by
  have ha' : a ≠ 0 := ha.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm' : (m : ℝ) ≠ 0 := hmR.ne'
  have h1a : a * (1 / a) = 1 := mul_one_div_cancel ha'
  have e1 : Real.sqrt (1 + a ^ 2) = a * hs1 (1 / a) := by
    unfold hs1
    have hx : (1 : ℝ) + a ^ 2 = (a * a) * (1 + 1 / a * (1 / a)) := by
      calc (1 : ℝ) + a ^ 2 = (a * (1 / a)) * (a * (1 / a)) + a * a := by rw [h1a]; ring
        _ = (a * a) * (1 + 1 / a * (1 / a)) := by ring
    rw [hx, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha.le]
  have e2 : Real.sqrt (a ^ 2 + t ^ 2) = a * hst (1 / a) t := by
    unfold hst hw
    have hx : a ^ 2 + t ^ 2 = (a * a) * (1 + 1 / a * (1 / a) * (t * t)) := by
      calc a ^ 2 + t ^ 2 = a * a + (a * (1 / a)) * (a * (1 / a)) * (t * t) := by rw [h1a]; ring
        _ = (a * a) * (1 + 1 / a * (1 / a) * (t * t)) := by ring
    rw [hx, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self ha.le]
  have hs1sq : hs1 (1 / a) * hs1 (1 / a) = 1 + 1 / a * (1 / a) :=
    Real.mul_self_sqrt (by have := mul_self_nonneg (1 / a); linarith)
  have hssq := hst_sq (1 / a) t
  have hdpos : 0 < hs1 (1 / a) + hst (1 / a) t := hdd_pos (1 / a) t
  have k1 : a * (a * hs1 (1 / a) - a * hst (1 / a) t) = (1 - t * t) * (hs1 (1 / a) + hst (1 / a) t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hdpos.ne']
    calc a * (a * hs1 (1 / a) - a * hst (1 / a) t) * (hs1 (1 / a) + hst (1 / a) t)
        = a * a * (hs1 (1 / a) * hs1 (1 / a) - hst (1 / a) t * hst (1 / a) t) := by ring
      _ = a * a * ((1 + 1 / a * (1 / a)) - hw (1 / a) t) := by rw [hs1sq, hssq]
      _ = (a * (1 / a)) * (a * (1 / a)) * (1 - t * t) := by unfold hw; ring
      _ = 1 - t * t := by rw [h1a]; ring
  have hw' : hw (1 / a) t * (a * a) = a ^ 2 + t ^ 2 := by
    unfold hw
    calc (1 + 1 / a * (1 / a) * (t * t)) * (a * a) = a * a + (a * (1 / a)) * (a * (1 / a)) * (t * t) := by ring
      _ = a ^ 2 + t ^ 2 := by rw [h1a]; ring
  have hwne : hw (1 / a) t ≠ 0 := (hw_pos (1 / a) t).ne'
  have k2 : (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2))) = 1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹ := by
    rw [← hw']
    field_simp <;> ring
  unfold WDG234LC.gprof
  rw [e1, e2, k2]
  unfold hg hN0 hv hdd
  rw [show a * ((a * hs1 (1 / a) - a * hst (1 / a) t) * (1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹)) =
      (a * (a * hs1 (1 / a) - a * hst (1 / a) t)) * (1 + 1 / (m : ℝ) * (1 / 2) * (hw (1 / a) t)⁻¹) by ring, k1]
  ring

/-! ### (h6) scaling of the Huber function -/
lemma hub_scale {a : ℝ} (ha : 0 < a) (z y : ℝ) : WDG234S1.hub z (y / a) = WDG234S1.hub (a * z) y / (a * a) := by
  have ha' : a ≠ 0 := ha.ne'
  unfold WDG234S1.hub
  have hle : y / a ≤ z ↔ y ≤ a * z := by
    rw [div_le_iff₀ ha]; constructor <;> intro h <;> linarith
  by_cases h : y ≤ a * z
  · rw [if_pos (hle.2 h), if_pos h]
    field_simp <;> ring
  · rw [if_neg (fun h' => h (hle.1 h')), if_neg h]
    field_simp <;> ring

/-! ### (h8) the HAT cell theorem and leaf assembly (`b̂ = 1/a` in the subcell's interval `cl.A`) -/
theorem hatcell_sound (cl : BCell2) (hpre : bcellPreP profIvB 64 2 cl = true)
    (hcen : ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g' : ℕ, g' < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g' : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → cl.A.mem (1 / a) → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a ha hA z hz hzg ξ hξ
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (m : ℝ) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨bh, hbh⟩ : ∃ bh : ℝ, bh = 1 / a := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hE : Ebox.mem e := by rw [he]; exact memE m hm
  have hB : Bbox.mem β := by rw [hβ]; exact memB m hm
  have hA' : cl.A.mem bh := by rw [hbh]; exact hA
  have hp : ProfOK profIvB cl.A Ebox Bbox (hg e bh) (hg1 e bh) (hg2 e bh) β := by
    intro T t gI g1I g2I btI ht hq
    exact profIvB_sound ht hA' hE hB hq
  have hgp : ∀ t, a * WDG234LC.gprof m a t = hg e bh t := fun t => by rw [he, hbh]; exact gprof_hat m hm0 ha t
  have haz : 0 < a * z := mul_pos ha hz
  have hazg : a * z ≤ hg e bh 0 := by rw [← hgp 0]; exact mul_le_mul_of_nonneg_left hzg ha.le
  have hcore := bcellP_sound profIvB cl hpre hcen (hg e bh) (hg1 e bh) (hg2 e bh) (hd_hg e bh) (hd_hg1 e bh)
    (hc_hg2 e bh) (fun s u hs hsu hu => hg_anti he0 hs hsu hu) (hg_one e bh) (fun t ht => hg1_nonpos he0 ht.1 ht.2)
    β hβ0 hβ1 hB hp (a * z) haz hazg ξ hξ
  have hfun : (fun t => (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) *
        Real.cos (ξ * t)) =
      (fun t => (1 / (a * a)) * ((1 - β * t) * WDG234S1.hub (a * z) (hg e bh t) * Real.cos (ξ * t))) := by
    funext t
    have h1 : WDG234LC.gprof m a t = hg e bh t / a := by
      rw [eq_div_iff ha.ne', mul_comm]; exact hgp t
    have h2 : (if WDG234LC.gprof m a t ≤ z then WDG234LC.gprof m a t ^ 2 / 2 else z * WDG234LC.gprof m a t - z ^ 2 / 2) =
        WDG234S1.hub z (WDG234LC.gprof m a t) := rfl
    rw [h2, h1, hub_scale ha, hβ]
    ring
  unfold HubCos
  rw [hfun, intervalIntegral.integral_const_mul]
  exact mul_nonneg (div_nonneg zero_le_one (mul_self_nonneg a)) hcore

/-- HAT LEAF ASSEMBLY: per-cell checks + centre facts + covering of `[vz p, vz q] ∋ 1/a` ⇒ the Huber inequality, `ξ ≥ 3` -/
theorem hatleaf_sound (cells : List BCell2) (hpre : ∀ cl ∈ cells, bcellPreP profIvB 64 2 cl = true)
    (hcen : ∀ cl ∈ cells, ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G → ∃ wu : List (Iz × Iz),
      wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true)
    (p q : ℤ) (hcov : coverOK2 p q cells = true) :
    ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → vz p ≤ 1 / a → 1 / a ≤ vz q → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
      ∀ ξ : ℝ, 3 ≤ ξ → HubCos m a z ξ := by
  intro m hm a ha h1 h2 z hz hzg ξ hξ
  obtain ⟨cl, hcl, hmem⟩ := coverOK2_sound cells p q hcov (1 / a) h1 h2
  exact hatcell_sound cl (hpre cl hcl) (hcen cl hcl) m hm a ha hmem z hz hzg ξ hξ

end WDG234HQ



/-! ## Leaf data and kernel checks: HAT form, b = 1/a ∈ [9/32, 9/16] (2 subcells, centres 0..50 shared by all subcells) -/

namespace WDG234HQ
open WDJ234

def z0c : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0s : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sin : z0s.mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0s.lo) (vz z0s.hi) (by norm_num) (by norm_num)
    (by simp only [z0s, vz, D]; norm_num) (by simp only [z0s, vz, D]; norm_num)
  exact h
lemma base_cos : z0c.mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0c.lo) (vz z0c.hi) _ _ hs (by norm_num)
    (by simp only [z0c, vz, D]; norm_num) (by simp only [z0c, vz, D]; norm_num)
  exact h

-- subcell b ∈ [9/32, 27/64]
set_option maxRecDepth 100000 in
def hd0 : BCell2 := ⟨⟨(Int.ofNat 5188146770730811392), (Int.ofNat 7782220156096217088)⟩, [(Int.negSucc 19253980301394706431), (Int.negSucc 18429003603315261439), (Int.negSucc 17602885132891455487), (Int.negSucc 16775753897519087615), (Int.negSucc 15947739270052052991), (Int.negSucc 15118970900990394367), (Int.negSucc 14289578630399918079), (Int.negSucc 13459692399714369535), (Int.negSucc 12629442163738935295), (Int.negSucc 11798957802653745151), (Int.negSucc 10968369034453581823), (Int.negSucc 10137805327907684351), (Int.negSucc 9307395816073199615), (Int.negSucc 8477269210546831359), (Int.negSucc 7647553716622458879), (Int.negSucc 6818376949522497535), (Int.negSucc 5989865851669446655), (Int.negSucc 5162146611266060287), (Int.negSucc 4335344582351912959), (Int.negSucc 3509584206185365503), (Int.negSucc 2684988934336806911), (Int.negSucc 1861681153560281087), (Int.negSucc 1039782112376389631), (Int.negSucc 219411849601351679), (Int.ofNat 599310875127447552), (Int.ofNat 1416268648644870144), (Int.ofNat 2231345469571727360), (Int.ofNat 3044426811162230784), (Int.ofNat 3855399682071068672), (Int.ofNat 4664152684587122688), (Int.ofNat 5470576070501597184), (Int.ofNat 6274561794526674944), (Int.ofNat 7076003565214367744), (Int.ofNat 7874796893241344000), (Int.ofNat 8670839137277837312), (Int.ofNat 9464029547054759936), (Int.ofNat 10254269304014897152), (Int.ofNat 11041461559195860992), (Int.ofNat 11825511468562907136), (Int.ofNat 12606326225640620032), (Int.ofNat 13383815091611238400), (Int.ofNat 14157889422695071744), (Int.ofNat 14928462694964002816), (Int.ofNat 15695450526655184896), (Int.ofNat 16458770697817161728), (Int.ofNat 17218343167489736704), (Int.ofNat 17974090088367259648), (Int.ofNat 18725935819096326144), (Int.ofNat 19473806934040117248), (Int.ofNat 20217632230727483392), (Int.ofNat 20957342735104212992), (Int.ofNat 21692871704267718656), (Int.ofNat 22424154627339452416), (Int.ofNat 23151129223837515776), (Int.ofNat 23873735440254107648), (Int.ofNat 24591915444384825344), (Int.ofNat 25305613617913135104), (Int.ofNat 26014776546864136192), (Int.ofNat 26719353010464489472), (Int.ofNat 27419293968072966144), (Int.ofNat 28114552544517160960), (Int.ofNat 28805084013752483840), (Int.ofNat 29490845781078310912), (Int.ofNat 30171797363676413952)], [(Int.negSucc 19202371877712429055), (Int.negSucc 18387703665679925247), (Int.negSucc 17548357908608057343), (Int.negSucc 16686443876562501631), (Int.negSucc 15804080403511246847), (Int.negSucc 14903394285687668735), (Int.negSucc 13986518672856842239), (Int.negSucc 13055591455270109183), (Int.negSucc 12112753648824483839), (Int.negSucc 11160147780926701567), (Int.negSucc 10199916279914037247), (Int.negSucc 9234199870330372095), (Int.negSucc 8265135976892858367), (Int.negSucc 7294857139380551679), (Int.negSucc 6325489441246806015), (Int.negSucc 5359150954019028991), (Int.negSucc 4397950200186929151), (Int.negSucc 3443984636709961727), (Int.negSucc 2499339161543114751), (Int.negSucc 1566084645093638143), (Int.negSucc 646276489007857663), (Int.ofNat 258046785765769216), (Int.ofNat 1144864919942856704), (Int.ofNat 2012177263667183616), (Int.ofNat 2858004089646612480), (Int.ofNat 3680387869899227136), (Int.ofNat 4477394514431967232), (Int.ofNat 5247114570727686144), (Int.ofNat 5987664382346133504), (Int.ofNat 6697187205632229376), (Int.ofNat 7373854283390779392), (Int.ofNat 8015865874420334592), (Int.ofNat 8621452238100889600), (Int.ofNat 9188874573213335552), (Int.ofNat 9716425910336356352), (Int.ofNat 10202431957183234048), (Int.ofNat 10645251896492687360), (Int.ofNat 11043279136154976256), (Int.ofNat 11394942011170619392), (Int.ofNat 11687315993259933696), (Int.ofNat 11907514026357161984), (Int.ofNat 12075239511991255040), (Int.ofNat 12189054012045131776), (Int.ofNat 12247557725390635008), (Int.ofNat 12249389897370042368), (Int.ofNat 12193229181294739456), (Int.ofNat 12077793952749584384), (Int.ofNat 11901842576988176384), (Int.ofNat 11664173630324998144), (Int.ofNat 11363626076296183808), (Int.ofNat 10999079397293555712), (Int.ofNat 10569453682728894464), (Int.ofNat 10073709674500194304), (Int.ofNat 9510848771051749376), (Int.ofNat 8879912990648827904), (Int.ofNat 8179984895527878656), (Int.ofNat 7410187477576581120), (Int.ofNat 6569684007053688832), (Int.ofNat 5657677845338521600), (Int.ofNat 4673412223220056064), (Int.ofNat 3616169985715470336), (Int.ofNat 2485273304894537728), (Int.ofNat 1280083361984937984), (Int.ofNat 0)], [((Int.ofNat 8843634507551604736), (Int.ofNat 9198649684166443008)), ((Int.ofNat 8836879474994708480), (Int.ofNat 9196357453996883968)), ((Int.ofNat 8825622065533943808), (Int.ofNat 9189480905507340288)), ((Int.ofNat 8809863745766424576), (Int.ofNat 9178020464637771776)), ((Int.ofNat 8789606567495335936), (Int.ofNat 9161976841148301312)), ((Int.ofNat 8764853166521974784), (Int.ofNat 9141351028401111040)), ((Int.ofNat 8735606760884142080), (Int.ofNat 9116144303041675264)), ((Int.ofNat 8701871148742213632), (Int.ofNat 9086358224579330048)), ((Int.ofNat 8663650705979998208), (Int.ofNat 9051994634883956736)), ((Int.ofNat 8620950383335833600), (Int.ofNat 9013055657649111040)), ((Int.ofNat 8573775703198138368), (Int.ofNat 8969543697653825536)), ((Int.ofNat 8522132756082196480), (Int.ofNat 8921461440074743808)), ((Int.ofNat 8466028196721065984), (Int.ofNat 8868811849596928000)), ((Int.ofNat 8405469239804166144), (Int.ofNat 8811598169457557504)), ((Int.ofNat 8340463655397097472), (Int.ofNat 8749823920489627648)), ((Int.ofNat 8271019763958808576), (Int.ofNat 8683492899947544576)), ((Int.ofNat 8197146431140659200), (Int.ofNat 8612609180383051776)), ((Int.ofNat 8118853062199607296), (Int.ofNat 8537177108336607232)), ((Int.ofNat 8036149596059074560), (Int.ofNat 8457201302944874496)), ((Int.ofNat 7949046499185262592), (Int.ofNat 8372686654564990976)), ((Int.ofNat 7857554759010484224), (Int.ofNat 8283638323231064064)), ((Int.ofNat 7761685877255831552), (Int.ofNat 8190061737043558400)), ((Int.ofNat 7661451862800859136), (Int.ofNat 8091962590525128704)), ((Int.ofNat 7556865224368717824), (Int.ofNat 7989346842808680448)), ((Int.ofNat 7447938963009961984), (Int.ofNat 7882220715858984960)), ((Int.ofNat 7334686564217257984), (Int.ofNat 7770590692543299584)), ((Int.ofNat 7217121989922652160), (Int.ofNat 7654463514668433408)), ((Int.ofNat 7095259670176071680), (Int.ofNat 7533846180917149696)), ((Int.ofNat 6969114494656053248), (Int.ofNat 7408745944717459456)), ((Int.ofNat 6838701803995922432), (Int.ofNat 7279170312061583360)), ((Int.ofNat 6704037380858314752), (Int.ofNat 7145127039291359232)), ((Int.ofNat 6565137440942587904), (Int.ofNat 7006624130699100160)), ((Int.ofNat 6422018623623135232), (Int.ofNat 6863669836178784256)), ((Int.ofNat 6274697982705139712), (Int.ofNat 6716272648793358336)), ((Int.ofNat 6123192976760897536), (Int.ofNat 6564441302207823872)), ((Int.ofNat 5967521459550027776), (Int.ofNat 6408184768172654592)), ((Int.ofNat 5807701670137692160), (Int.ofNat 6247512253923328000)), ((Int.ofNat 5643752223096700928), (Int.ofNat 6082433199361753088)), ((Int.ofNat 5475692098424406016), (Int.ofNat 5912957274489356288)), ((Int.ofNat 5303540631442817024), (Int.ofNat 5739094376471068672)), ((Int.ofNat 5127317502732271616), (Int.ofNat 5560854626900639744)), ((Int.ofNat 4947042727796670464), (Int.ofNat 5378248368864624640)), ((Int.ofNat 4762736646795821056), (Int.ofNat 5191286163989594112)), ((Int.ofNat 4574419914277781504), (Int.ofNat 4999978789489344512)), ((Int.ofNat 4382113488760209408), (Int.ofNat 4804337235161776128)), ((Int.ofNat 4185838622345265152), (Int.ofNat 4604372700285108224)), ((Int.ofNat 3985616850368069632), (Int.ofNat 4400096590530871296)), ((Int.ofNat 3781469980944498688), (Int.ofNat 4191520514793013248)), ((Int.ofNat 3573420084636418048), (Int.ofNat 3978656282067337216)), ((Int.ofNat 3361489484066586624), (Int.ofNat 3761515898213498880)), ((Int.ofNat 3145700743516782592), (Int.ofNat 3540111562717003776)), ((Int.ofNat 2926076658744033280), (Int.ofNat 3314455665400872960)), ((Int.ofNat 2702640246578741248), (Int.ofNat 3084560783154085888)), ((Int.ofNat 2475414734841577472), (Int.ofNat 2850439676592914432)), ((Int.ofNat 2244423552109379584), (Int.ofNat 2612105286722256896)), ((Int.ofNat 2009690317665599488), (Int.ofNat 2369570731546640384)), ((Int.ofNat 1771238831568191488), (Int.ofNat 2122849302714777600)), ((Int.ofNat 1529093064616837120), (Int.ofNat 1871954462097014784)), ((Int.ofNat 1283277148622159872), (Int.ofNat 1616899838312448000)), ((Int.ofNat 1033815366691717120), (Int.ofNat 1357699223356702720)), ((Int.ofNat 780732143532769280), (Int.ofNat 1094366569145827328)), ((Int.ofNat 524052036023484416), (Int.ofNat 826915984009854976)), ((Int.ofNat 263799723800920064), (Int.ofNat 555361729253474304)), ((Int.ofNat 0), (Int.ofNat 279718215649591296))], [(Int.ofNat 1064366102340960256), (Int.ofNat 803584265949282304)], [(0, 8, 39), (8, 8, 40), (16, 8, 40), (24, 8, 40), (32, 8, 38), (40, 8, 34), (48, 8, 29), (56, 6, 24)], [24, 22], [([(Int.negSucc 354221239636358705484064793507970154495), (Int.negSucc 339193263624008559434139369802477600767), (Int.negSucc 323710067253949823202675349511055867903), (Int.negSucc 307810559691266363812057054693988237311), (Int.negSucc 291533826523900351971889269179173306367), (Int.negSucc 274919100217665799484290252750901477375), (Int.negSucc 258005730440349937494755791268049059839), (Int.negSucc 240833154306276947218937564120003641343), (Int.negSucc 223440866587756794618537589329037885439), (Int.negSucc 205868389939532435489699161539124133887), (Int.negSucc 188155245188837842633522944574402592767), (Int.negSucc 170340921733466301454232492982598107135), (Int.negSucc 152464848100151940644796519177873522687), (Int.negSucc 134566362704426004266246800323515514879), (Int.negSucc 116684684863631861860856351431491321855), (Int.negSucc 98858886101165412807203308132024451071), (Int.negSucc 81127861791767971498357075177879109631), (Int.negSucc 63530303187176229590497564411400552447), (Int.negSucc 46104669866385651726419867021955039231), (Int.negSucc 28889162645808595853557697928394440703), (Int.negSucc 11921696993583514540977957114189185023), (Int.ofNat 4760123016064501565377564112695853056), (Int.ofNat 21119030177153852157247479993979633664), (Int.ofNat 37118119013805721242164216188901523456), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 39), ([(Int.negSucc 354221239636742662954652898043638054911), (Int.negSucc 339193263624008559434139369802477600767), (Int.negSucc 323845547536180324363976398761841655807), (Int.negSucc 308628566582135861246115028048445177855), (Int.negSucc 293395333599266195226638485089127759871), (Int.negSucc 278148233806633866869727782259432357887), (Int.negSucc 262889655910799519381028338656377569279), (Int.negSucc 247621990483220117424697649260790808575), (Int.negSucc 223440866587756794618537589329037885439), (Int.negSucc 205868389939532435489699161539124133887), (Int.negSucc 188155245188837842633522944574402592767), (Int.negSucc 170340921733466301454232492982598107135), (Int.negSucc 152464848100151940644796519177873522687), (Int.negSucc 134566362704426004266246800323515514879), (Int.negSucc 116684684863631861860856351431491321855), (Int.negSucc 98858886101165412807203308132024451071), (Int.negSucc 81127861791767971498357075177879109631), (Int.negSucc 63530303187176229590497564411400552447), (Int.negSucc 46104669866385651726419867021955039231), (Int.negSucc 28889162645808595853557697928394440703), (Int.negSucc 11921696993583514540977957114189185023), (Int.ofNat 4760123016064501565377564112695853056), (Int.ofNat 21119030177153852157247479993979633664), (Int.ofNat 37118119013805721242164216188901523456), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 39), ([(Int.negSucc 318500103215418389595535049808007921663), (Int.negSucc 304853306066177252783490826840708218879), (Int.negSucc 291187621673683813805684073086033330175), (Int.negSucc 277505184083378774094942562675832389631), (Int.negSucc 263808133386125107030986338542272118783), (Int.negSucc 250098614265619334102111863595320999935), (Int.negSucc 236378774541362331143029581609602908159), (Int.negSucc 222650763709687428981018594859099881471), (Int.negSucc 223440866587756794618537589329037885439), (Int.negSucc 205868389939532435489699161539124133887), (Int.negSucc 188155245188837842633522944574402592767), (Int.negSucc 170340921733466301454232492982598107135), (Int.negSucc 153963309491457916014515026887161413631), (Int.negSucc 140231322369664657271442438475187486719), (Int.negSucc 126506135872241998190106265536702709759), (Int.negSucc 112789861015243497653955387420911337471), (Int.negSucc 81127861791767971498357075177879109631), (Int.negSucc 63530303187176229590497564411400552447), (Int.negSucc 46104669866385651726419867021955039231), (Int.negSucc 28889162645808595853557697928394440703), (Int.negSucc 11921696993583514540977957114189185023), (Int.ofNat 4760123016064501565377564112695853056), (Int.ofNat 21119030177153852157247479993979633664), (Int.ofNat 37118119013805721242164216188901523456), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 348573852776772541841396893666617851903), (Int.negSucc 333638483486933706076211820482978119679), (Int.negSucc 318682443562824041736159017254923534335), (Int.negSucc 303708068552952815343596207461474762751), (Int.negSucc 288717700622078744272003760481814708223), (Int.negSucc 273713686961463422547996538969780125695), (Int.negSucc 258698378194264994038286489361328373759), (Int.negSucc 243674126778805683867561182502680788991), (Int.negSucc 228643285415484144297649296928734707711), (Int.negSucc 213608205453687800606686102141475487743), (Int.negSucc 198571235306602294967733984297303932927), (Int.negSucc 183534718875436701019060907074224390143), (Int.negSucc 168500993983671978202957964827271626751), (Int.negSucc 153472390824673745795942392128256081919), (Int.negSucc 138451230425706722014751815231718031359), (Int.negSucc 123439823131388173582535531008981204991), (Int.negSucc 81127861791767971498357075177879109631), (Int.negSucc 63530303187176229590497564411400552447), (Int.negSucc 46104669866385651726419867021955039231), (Int.negSucc 28889162645808595853557697928394440703), (Int.negSucc 11921696993583514540977957114189185023), (Int.ofNat 4760123016064501565377564112695853056), (Int.ofNat 21119030177153852157247479993979633664), (Int.ofNat 37118119013805721242164216188901523456), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 290999468340579962907478082177451687935), (Int.negSucc 278530992899317784783013449888295813119), (Int.negSucc 266045261018609112092665675215456436223), (Int.negSucc 253544222481459945109224445936473735167), (Int.negSucc 241029832594311439292845783107885858815), (Int.negSucc 228504050859873784818634312176541630463), (Int.negSucc 215968839645903024979357615928471715839), (Int.negSucc 203426162852202910346030873241691619327), (Int.negSucc 190877984580669548772152436460835831807), (Int.negSucc 178326267805336055397939408771791978495), (Int.negSucc 165772973049009926982473588590302461951), (Int.negSucc 153220057067770972165279005390296580095), (Int.negSucc 140669471543836930297939536742258311167), (Int.negSucc 128123161789586008369103300298308321279), (Int.negSucc 115583065465271999225916269575526154239), (Int.negSucc 103051111312967644294927562389038563327), (Int.negSucc 90529217906229108161857912164568793087), (Int.negSucc 78019292419538626135099240292888346623), (Int.negSucc 65523229420060987995987778377697198079), (Int.negSucc 53042909679431761053112536410559086591), (Int.negSucc 40580199011409277867656749231401598975), (Int.negSucc 28136947136404653930989280815191425023), (Int.negSucc 15714986571875570013289006844174401535), (Int.negSucc 3316131552133747667461603957816688639), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 331654015005412973538333006671552446463), (Int.negSucc 317443611238450723344808659164992634879), (Int.negSucc 303213540193538571784776495759806693375), (Int.negSucc 288966024051239311101939046770416812031), (Int.negSucc 274703291287211241054648098142063427583), (Int.negSucc 260427575159628180561147577923205595135), (Int.negSucc 246141112191975619999444621221597020159), (Int.negSucc 231846140653823935043580463246970191871), (Int.negSucc 217544899045069495008930198490963771391), (Int.negSucc 203239624580175771197502539907049979903), (Int.negSucc 188932551679928216679468788054489038847), (Int.negSucc 174625910472147873556349704430162018303), (Int.negSucc 160321925301941690124031766677822636031), (Int.negSucc 146022813254668451235555932967240990719), (Int.negSucc 131730782694510233954536303990941941759), (Int.negSucc 117448031821539300590066071026240847871), (Int.negSucc 103176747246702446694939272373036122111), (Int.negSucc 88919102589346663372560179683682942975), (Int.negSucc 74677257100176025983397702632650833919), (Int.negSucc 60453354307038888369213162323032670207), (Int.negSucc 46249520690192180404033426859621351423), (Int.negSucc 32067864388198773708212364467635224575), (Int.negSucc 17910473933301950689237658778011172863), (Int.negSucc 3779417020322853836483330106049167359), (Int.ofNat 52720870003326310850311193794109767680), (Int.ofNat 67891173128016088438882559299499851776), (Int.ofNat 82593350724757547011810953607524646912), (Int.ofNat 96792179611645982296833200511416008704), (Int.ofNat 110452912460405300987938062691114942464), (Int.ofNat 123541298396019759463915361103423471616), (Int.ofNat 136023602802536652315154993093093097472), (Int.ofNat 147866626314613940030487074689014300672), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 252810053927714880700961877384868397055), (Int.negSucc 241977883110781773764779386663883243519), (Int.negSucc 231130720509114672964254378415886434303), (Int.negSucc 220270260025282215853448581271915593727), (Int.negSucc 209398200360418299957480150161252417535), (Int.negSucc 198516243861227060475846930542933049343), (Int.negSucc 187626095363463216660425529329597808639), (Int.negSucc 176729461033870391988641051239239385087), (Int.negSucc 165828047214762907830629980127696519167), (Int.negSucc 154923559268607577116403060321147682815), (Int.negSucc 144017700428333023906659992073553313791), (Int.negSucc 133112170654467976156419751557690556415), (Int.negSucc 122208665499549110587132059553238089727), (Int.negSucc 111308874982221633703430381730927738879), (Int.negSucc 100414482473235493532854081350050775039), (Int.negSucc 89527163595540116666867345186606809087), (Int.negSucc 78648585138037091687509358528637698047), (Int.negSucc 67780403986515430304999922546407112703), (Int.negSucc 56924266073972300784628134854713671679), (Int.negSucc 46081805348336628542429274531778527231), (Int.negSucc 35254642762662221439803419474469584895), (Int.negSucc 24444385288671577608406844416777519103), (Int.negSucc 13652624952769217973985151284628422655), (Int.negSucc 2880937897608595888806801031236157439), (Int.ofNat 7869116530126547753804666801819222016), (Int.ofNat 18595996663303199886679343898770276352), (Int.ofNat 29298179371925934611743737339843706880), (Int.ofNat 39974160888341222241547527757309673472), (Int.ofNat 50622457605125845569527829357161086976), (Int.ofNat 61241606839711608007526375599745531904), (Int.ofNat 71830167567949228168887251356637724672), (Int.ofNat 82386721125509973607971361135108554752), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 303528244788788355857376917457406525439), (Int.negSucc 290522947949382866642084690630855884799), (Int.negSucc 277499651706726343751550790993402920959), (Int.negSucc 264460389790354119610730886030132510719), (Int.negSucc 251407201691044278801592442434502000639), (Int.negSucc 238342131276511338236194661973161410559), (Int.negSucc 225267225402868192305459911231904153599), (Int.negSucc 212184532524236673954810179934612357119), (Int.negSucc 199096101305531917028034918851354296319), (Int.negSucc 186003979235246718611158877706481827839), (Int.negSucc 172910211245112470790811265529890734079), (Int.negSucc 159816838337959079022192641613590691839), (Int.negSucc 146725896224302833984678100338443550719), (Int.negSucc 133639413970571554754268847827792691199), (Int.negSucc 120559412661611837683084986752276889599), (Int.negSucc 107487904080123245376092325610122117119), (Int.negSucc 94426889402490468887024649218052587519), (Int.negSucc 81378357915245198157809956531690536959), (Int.negSucc 68344285754802535091693482119738163199), (Int.negSucc 55326634668091598308883966600077639679), (Int.negSucc 42327350800163438682166653583664087039), (Int.negSucc 29348363509834199408560139655928872959), (Int.negSucc 16391584212305586860939950865975869439), (Int.negSucc 3458905252465420365898788577581465599), (Int.ofNat 9447801190338288775098710420713635840), (Int.ofNat 22326684163140411192054601589698068480), (Int.ofNat 35175914968992727548501027686921011200), (Int.ofNat 47993688157718891107729213847010017280), (Int.ofNat 60778222483873443860627540240750346240), (Int.ofNat 73527761824763833361608088237333544960), (Int.ofNat 86240576061180264662814476394068705280), (Int.ofNat 98914961919510970151514578111409684480), (Int.ofNat 159037722979957535372638643786717593600), (Int.ofNat 169504817577483482961061015849671852032), (Int.ofNat 179236422079135116679095334449113464832), (Int.ofNat 188201651243594764532265204030864621568), (Int.ofNat 196370237334771845731805468328470773760), (Int.ofNat 203712543959187144816821578116886429696), (Int.ofNat 210199579014825622579367266657314537472), (Int.ofNat 215592927036238543804781214870049652736), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 40), ([(Int.negSucc 204228533690892883575294531087143796735), (Int.negSucc 195477938814377143760665818489285509119), (Int.negSucc 186715233065821051803393543524449255423), (Int.negSucc 177941784837155361371521458114624749567), (Int.negSucc 169158966396754549942259000766015471615), (Int.negSucc 160368152958008344743441462589248241663), (Int.negSucc 151570721745045931999358392268058787839), (Int.negSucc 142768051057214465122243105567935561727), (Int.negSucc 133961519335693060425486015633406558207), (Int.negSucc 125152504230106792836847963285326135295), (Int.negSucc 116342381669767581242075159026888343551), (Int.negSucc 107532524940431749926300662086968016895), (Int.negSucc 98724303766930180700186366632230125567), (Int.negSucc 89919083403628585939052330870930145279), (Int.negSucc 81118223734497475469763299705607946239), (Int.negSucc 72323078384571390240142271591877705727), (Int.negSucc 63534993842441488183957139471873343487), (Int.negSucc 54755308596628798977112166833873485823), (Int.negSucc 45985352287617720619814149555308462079), (Int.negSucc 37226444873948142203420397937667080191), (Int.negSucc 28479895816459210611939195444868939775), (Int.negSucc 19747003281396570332090674407983284223), (Int.negSucc 11029053361671247198020168433413390335), (Int.negSucc 2327319318761578179341832434630000639), (Int.ofNat 6356939154207940907056514515385450496), (Int.ofNat 15022476646253359533200487788065062912), (Int.ofNat 23668062721319015965931998048189153280), (Int.ofNat 32292482584905558631695307441944133632), (Int.ofNat 40894537728631263090176937635669344256), (Int.ofNat 49473046547921797692920832930846081024), (Int.ofNat 58026844934608010861688629112531320832), (Int.ofNat 66554786843541953519180102702634893312), (Int.ofNat 75055744832697264791682845420879347712), (Int.ofNat 83528610575330262635835283327680512000), (Int.ofNat 91972295346515184204703846503311998976), (Int.ofNat 100385730479960558203203632751787900928), (Int.ofNat 108767867799199726982833221841029431296), (Int.ofNat 117117680019418415212706953899190255616), (Int.ofNat 125434161122232789942085477821503766528), (Int.ofNat 133716326701816396413111704096170049536), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 38), ([(Int.negSucc 264305927642126687621234187007567069183), (Int.negSucc 252981192285810170484443923979991777279), (Int.negSucc 241640783432694106434119439932358393855), (Int.negSucc 230286472011120875167174802602450747391), (Int.negSucc 218920033966200277942684377374894587903), (Int.negSucc 207543249054385092626810201936458940415), (Int.negSucc 196157899634361724053113166432787496959), (Int.negSucc 184765769456328708583344608532005650431), (Int.negSucc 173368642454038897181700054362254999551), (Int.negSucc 161968301536841638489072959449227853823), (Int.negSucc 150566527387712932009809765713877925887), (Int.negSucc 139165097268425084124908835311110324223), (Int.negSucc 127765783832316480017240285621772091391), (Int.negSucc 116370353947194843479460359115710136319), (Int.negSucc 104980567530677050032505449647502786559), (Int.negSucc 93598176400268558782550906746471186431), (Int.negSucc 82224923137721849930857593588649295871), (Int.negSucc 70862539971358772621122393149282451455), (Int.negSucc 59512747678659868552217784097460715519), (Int.negSucc 48177254507047912471223877027441410047), (Int.negSucc 36857755118162720030888690618355154943), (Int.negSucc 25555929556548449182670716346937901055), (Int.negSucc 14273442241832168934209723128646467583), (Int.negSucc 3011940987617987070264972073406300159), (Int.ofNat 8226943952212343534513622175526682624), (Int.ofNat 19441600807258968040307749801823305728), (Int.ofNat 30630437187187300717808529749384888320), (Int.ofNat 41791880944456334233983046700035473408), (Int.ofNat 52924381008488937632065380687296856064), (Int.ofNat 64026408185065866350482301129909600256), (Int.ofNat 75096455923246549708598746846706270208), (Int.ofNat 86133041048665123145340531272033763328), (Int.ofNat 97134704462510785582328736403242876928), (Int.ofNat 108100011804350029569217698230960128000), (Int.ofNat 119027554081784729267487241682229919744), (Int.ofNat 129915948261649035788553385484832735232), (Int.ofNat 140763837828042130370333296544473677824), (Int.ofNat 151569893302360397993705738555468283904), (Int.ofNat 162332812728323006495117672875013701632), (Int.ofNat 173051322119918132290240402255599632384), (Int.ofNat 219654863798317339429397311710920966144), (Int.ofNat 222748852906448102046271824311500144640), (Int.ofNat 224848359860819168169189870364593750016), (Int.ofNat 225927562888265332319634516885192572928), (Int.ofNat 225961360495868481736355872576202866688), (Int.ofNat 224925378139431102995893283641303760896), (Int.ofNat 222795974021368456005653851274995564544), (Int.ofNat 219550244023280660536510136998160236544), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 38), ([(Int.negSucc 145616697046841587273932112310338322431), (Int.negSucc 139377447809309318671380216160913981439), (Int.negSucc 133129563416086502878817871189652799487), (Int.negSucc 126874019542362207686622864776538095615), (Int.negSucc 120611794627263140487494843805300948991), (Int.negSucc 114343869209737153501697356042357178367), (Int.negSucc 108071225262406587764929595883734958079), (Int.negSucc 101794845524533421574848645762998337535), (Int.negSucc 95515712836507039865619439283177783295), (Int.negSucc 89234809474332003582464724348700721151), (Int.negSucc 82953116487414831066941756699337293823), (Int.negSucc 76671613040284216839623941231164260351), (Int.negSucc 70391275758498457934858708058548207615), (Int.negSucc 64113078080135823638293701564154511359), (Int.negSucc 57837989614136719400527717206987898879), (Int.negSucc 51566975506766495700242820858470465535), (Int.negSucc 45300995815945131702146363712555974655), (Int.negSucc 39041004895473954947093188401889804287), (Int.negSucc 32787950790428247847744461090020392959), (Int.negSucc 26542774642573775293742338246656917503), (Int.negSucc 20306410108725590145120268076986662911), (Int.negSucc 14079782792556656923291500513054425087), (Int.negSucc 7863809689348753390273231859201605631), (Int.negSucc 1659398645462041098845392769573191679), (Int.ofNat 4532552167096039854348990011305623552), (Int.ofNat 10711154759606816022069779897876742144), (Int.ofNat 16875531820603986674139786426827407360), (Int.ofNat 23024817191185123496765230101282422784), (Int.ofNat 29158156324589420702236416086923804672), (Int.ofNat 35274706726615798460946242881022066688), (Int.ofNat 41373638378150210429082980724384989184), (Int.ofNat 47454134139167729985319102371220946944), (Int.ofNat 53515390133828759944489235785915039744), (Int.ofNat 59556616115654285129572090950713344000), (Int.ofNat 65577035814429673807339725985322893312), (Int.ofNat 71575887261918671208954352607413927936), (Int.ofNat 77552423099305941914232480905037873152), (Int.ofNat 83505910863703574475527890403948756992), (Int.ofNat 89435633255371054286596792630835675136), (Int.ofNat 95340888384506739000424393879461036032), (Int.ofNat 101220989998879687269369292949710438400), (Int.ofNat 107075267690906104956933635612547743744), (Int.ofNat 112903067085312374517179817093880610816), (Int.ofNat 118703750007892207851136306485338832896), (Int.ofNat 124476694634089071866836158311959625728), (Int.ofNat 130221295618926507671015932980786888704), (Int.ofNat 135936964207905688160468095679382683648), (Int.ofNat 141623128330012179709067685017256198144), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 34), ([(Int.negSucc 214137170890529054807856651351743266815), (Int.negSucc 204962019913328467204976712109229342719), (Int.negSucc 195774170476079865932133307876999430143), (Int.negSucc 186575057361530917976803009843175620607), (Int.negSucc 177366119416947979909837537730778628095), (Int.negSucc 168148798577497137169337168996109123583), (Int.negSucc 158924538886639782249480581834384343039), (Int.negSucc 149694785515222053660273137976048877567), (Int.negSucc 140460983782803370708577840127644008447), (Int.negSucc 131224578178984968279146289412677042175), (Int.negSucc 121987011389589805895095437875700826111), (Int.negSucc 112749723328626807650031250484836171775), (Int.negSucc 103514150176412615648699722406830276607), (Int.negSucc 94281723425903361459007703312163143679), (Int.negSucc 85053868939102368759815757580667453439), (Int.negSucc 75832006015409700368905289278127341567), (Int.negSucc 66617546471540367014239486129762992127), (Int.negSucc 57411893735996658943561648683345772543), (Int.negSucc 48216441959960513556733133532409364479), (Int.negSucc 39032575142926597194848904616137981951), (Int.negSucc 29861666277367701410255818998002221055), (Int.negSucc 20705076513178818991234538671328722943), (Int.negSucc 11564154341153534467584176843617468415), (Int.negSucc 2440234798105007555272799118258339839), (Int.ofNat 6665361305808676504525551765213413376), (Int.ofNat 15751328135502285209164855874810806272), (Int.ofNat 24816375557363441482314815358296391680), (Int.ofNat 33859229838223702551035789319541358592), (Int.ofNat 42878634321192315336266090701112999936), (Int.ofNat 51873350073314682758835627222833823744), (Int.ofNat 60842156506921454145408115246777761792), (Int.ofNat 69783851973735283142150752133470748672), (Int.ofNat 78697254331175479180810678428156035072), (Int.ofNat 87581201479367821949676446780751872000), (Int.ofNat 96434551871285226009147395131106656256), (Int.ofNat 105256184991727655227785797757480992768), (Int.ofNat 114045001809432887362976920590327218176), (Int.ofNat 122799925198399711098952300163388932096), (Int.ofNat 131519900330849242681899143733725626368), (Int.ofNat 140203895040145040286193844587243503616), (Int.ofNat 148850900155537929296161841400197939200), (Int.ofNat 157459929806683034000521369899155587072), (Int.ofNat 166030021699608337565473112802835038208), (Int.ofNat 174560237364881135560196639594012213248), (Int.ofNat 183049662376106469850351407251025035264), (Int.ofNat 191497406540996638680864996583435927552), (Int.ofNat 199902604064452008992687915510712500224), (Int.ofNat 208264413685332452839476975267345334272), (Int.ofNat 215166025789916885825269689550272200704), (Int.ofNat 209621901978767953698798266499599433728), (Int.ofNat 202897202688285725632293243457835630592), (Int.ofNat 194972007084226829360451950228824653824), (Int.ofNat 185827144238357035493316807052717195264), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 34), ([(Int.negSucc 77389075576474245084036842462099013631), (Int.negSucc 74073180211614250754016539194100285439), (Int.negSucc 70752695629103375276090948856775180287), (Int.negSucc 67428140358770107819105046918873481215), (Int.negSucc 64100034399358132153794837337648136191), (Int.negSucc 60768898865576681124334079680517767167), (Int.negSucc 57435255634071946846198316138579886079), (Int.negSucc 54099626988926452784292717242808795135), (Int.negSucc 50762535267967634036341952661365456895), (Int.negSucc 47424502509076417616280061996907364351), (Int.negSucc 44086050098249087182374713259641012223), (Int.negSucc 40747698419749602295611692799913623551), (Int.negSucc 37409966508487240242549964213862793215), (Int.negSucc 34073371705361334610804152546476687359), (Int.negSucc 30738429316247450788206141359658106879), (Int.negSucc 27405652275299338556697470232885723135), (Int.negSucc 24075550812431793746742195182953824255), (Int.negSucc 20748632126063373225942912110939865087), (Int.negSucc 17425400061793303392911630843993128959), (Int.negSucc 14106354796405676022448980961110523903), (Int.negSucc 10791992528751913855450630808364122111), (Int.negSucc 7482805177781242001961594730617765887), (Int.negSucc 4179280087449429088957753492695416831), (Int.negSucc 881899739449874392326950484631879679), (Int.ofNat 2408858526030656995634830018716106752), (Int.ofNat 5692522780789876775055346219345772544), (Int.ofNat 8968626771130602028908068860183183360), (Int.ofNat 12236710170468583298974344045536477184), (Int.ofNat 15496318823578514540764630223392079872), (Int.ofNat 18747004980657506495559252897051967488), (Int.ofNat 21988327521880363650620364633705283584), (Int.ofNat 25219852172109494702049266586137657344), (Int.ofNat 28441151705557154468973585257300230144), (Int.ofNat 31651806139860545122222954453663744000), (Int.ofNat 34851402920446418949860396265228992512), (Int.ofNat 38039537093634200266150519666729025536), (Int.ofNat 41215811470028608857383418145487716352), (Int.ofNat 44379836776785670605345722463988744192), (Int.ofNat 47531231799628757510806002395026292736), (Int.ofNat 50669623514007750963067998618603487232), (Int.ofNat 53794647206075668426643372348171878400), (Int.ofNat 56905946582740979356887116361859334144), (Int.ofNat 60003173871402516498542146249520316416), (Int.ofNat 63085989909636718635613746902645866496), (Int.ofNat 66154064224162864621522186679539990528), (Int.ofNat 69207075099895506894795524326874415104), (Int.ofNat 72244709638881802428987102387343720448), (Int.ofNat 75266663809730647270764245904254828544), (Int.ofNat 78272642486859274495116478855457538048), (Int.ofNat 81262359480433957800050452154487406592), (Int.ofNat 84235537557476858860507764516236296192), (Int.ofNat 87191908452857772116507469808723296256), (Int.ofNat 90131212872800693662614852404579926016), (Int.ofNat 93053200488342721588740057775395045376), (Int.ofNat 95957629921577516490683666112811368448), (Int.ofNat 98844268722862603688589652543871647744), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 29), ([(Int.negSucc 153209939361889623075274732544536346623), (Int.negSucc 146645341917143717502059168311363502079), (Int.negSucc 140071659032976646959742552517499682815), (Int.negSucc 133489917261559869444133776757843034111), (Int.negSucc 126901146063129142935113746335131500543), (Int.negSucc 120306377107237403966316649150966398975), (Int.negSucc 113706643571871621368123204020270530559), (Int.negSucc 107102979441635139148977899983498903551), (Int.negSucc 100496418807532037996722251051273551871), (Int.negSucc 93887995166751496779928050949018353663), (Int.negSucc 87278740725923194392598661298512723967), (Int.negSucc 80669685708511259700578339666540888063), (Int.negSucc 74061857666613772693005610052707418111), (Int.negSucc 67456280798636333907158689962807787519), (Int.negSucc 60853975274174717643372986928107356159), (Int.negSucc 54255956567441624486710677330882199551), (Int.negSucc 47663234798970530032046364964151099391), (Int.negSucc 41076814087732654639256839902164156415), (Int.negSucc 34497691915002069735194950542001438719), (Int.negSucc 27926858498767426697435577241963593727), (Int.negSucc 21365296181760844008157737135567273983), (Int.negSucc 14813978833637958884834825265286742015), (Int.negSucc 8273871266775137181060986891900289023), (Int.negSucc 1745928667552863280865638983936245759), (Int.ofNat 4768903956474185358479855254675390464), (Int.ofNat 11269692312051861946815344672356958208), (Int.ofNat 17755513339948091004620896705466859520), (Int.ofNat 24225455715049680911349614866688114688), (Int.ofNat 30678620329904944046928296765034594304), (Int.ofNat 37114120758107582631389897934520713216), (Int.ofNat 43531083698856855779317814331847999488), (Int.ofNat 49928649402026520010761977072931831808), (Int.ofNat 56305972073342038563622755550162321408), (Int.ofNat 62662220258598047094158658642116608000), (Int.ofNat 68996577208651595937301850734182006784), (Int.ofNat 75308241222120633238417452971277156352), (Int.ofNat 81596425968858264644870659321484017664), (Int.ofNat 87860360791399256972373640443848556544), (Int.ofNat 94099290986114306017796252078809546752), (Int.ofNat 100312478062870554553428536386937421824), (Int.ofNat 106499199984533376019375029096336588800), (Int.ofNat 112658751384840906845732858312322449408), (Int.ofNat 118790443765852841369565646563691200512), (Int.ofNat 124893605675507495553345221229723779072), (Int.ofNat 130967582863952123988181120487570538496), (Int.ofNat 137011738420248508801853910212440752128), (Int.ofNat 143025452889053315816648307972490919936), (Int.ofNat 149008124368474731921998125692729950208), (Int.ofNat 154959168587770368145263018127587803136), (Int.ofNat 160878018966621948592321053860607033344), (Int.ofNat 166764126656921296119653117833504620544), (Int.ofNat 172616960564531085256227120969932603392), (Int.ofNat 178436007356226922890234067049315827712), (Int.ofNat 175444193203346629893040831237367791616), (Int.ofNat 163805482335307727174963281719789092864), (Int.ofNat 150894087894612541305308603361416708096), (Int.ofNat 136693831937062528678541128657451089920), (Int.ofNat 121189279523262054558296593045506752512), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 29), ([(Int.negSucc 20180175157003916056731308436093927423), (Int.negSucc 19315513720402986989180092837611438079), (Int.negSucc 18449655587558582585501623583051350015), (Int.negSucc 17582735971647563994540291595029184511), (Int.negSucc 16714890468884911079429860932236345343), (Int.negSucc 15846254966487661574248172962684338175), (Int.negSucc 14976965550357501946156465605113282559), (Int.negSucc 14107158412640268378688211662722301951), (Int.negSucc 13236969759496458975924495855776694271), (Int.negSucc 12366535718871745966669391854215102463), (Int.negSucc 11495992248724678887212839824489709567), (Int.negSucc 10625475045799500084717082281838116863), (Int.negSucc 9755119454979241078041081364466368511), (Int.negSucc 8885060379412526728482244670280171519), (Int.negSucc 8015432191589929904507575238561628159), (Int.negSucc 7146368645545719324546361258988797951), (Int.negSucc 6278002790149832041029982391518625791), (Int.negSucc 5410466883771418860194217628968943615), (Int.negSucc 4543892310489805381716170284696862719), (Int.negSucc 3678409497694610242520906081215971327), (Int.negSucc 2814147835479458738123670179266166783), (Int.negSucc 1951235597899628895136529380295049215), (Int.negSucc 1089799866023292921310593269391949823), (Int.negSucc 229966453022533790814776114030837759), (Int.ofNat 628140168643110230027265806658699264), (Int.ofNat 1484396937757146164062694301455351808), (Int.ofNat 2338682272801683232584085494321643520), (Int.ofNat 3190876137828102308743926990438924288), (Int.ofNat 4040860106147276088474881820515631104), (Int.ofNat 4888517421364564731921107090896060416), (Int.ofNat 5733733055935429659452742921866969088), (Int.ofNat 6576393767153744160227513882963345408), (Int.ofNat 7416388150520048008077808250554155008), (Int.ofNat 8253606690349071937465542621790208000), (Int.ofNat 9087941807845127468798562142030659584), (Int.ofNat 9919287906240923909742710506234314752), (Int.ofNat 10747541413404250705895435573829566464), (Int.ofNat 11572600821543255504269487874028601344), (Int.ofNat 12394366724238913418880462258702385152), (Int.ofNat 13212741850646429082773278678658842624), (Int.ofNat 14027631097041414170559717665721548800), (Int.ofNat 14838941555517413438987683379971883008), (Int.ofNat 15646582539993037701207098246312230912), (Int.ofNat 16450465609599040808361275413309161472), (Int.ofNat 17250504589269497954431653451919261696), (Int.ofNat 18046615587748096525222431992974409728), (Int.ofNat 18838717012956786686263473628707291136), (Int.ofNat 19626729584885050125296376102474743808), (Int.ofNat 20410576345823944265271599204281614336), (Int.ofNat 21190182668173517437150396629221638144), (Int.ofNat 21965476259946684891362033706513465344), (Int.ofNat 22736387167635464548179271392576929792), (Int.ofNat 23502847777125358954893367299499098112), (Int.ofNat 24264792811989681250314554545780293632), (Int.ofNat 25022159329902364409700883875428827136), (Int.ofNat 25774886716694478523120716972931678208), (Int.ofNat 26522916678581984159465217721293078528), (Int.ofNat 27266193232160283642744975563627167744), (Int.ofNat 28004662692728266829701530831976136704), (Int.ofNat 28738273660590166020589570878559223808), (Int.ofNat 29466977005686905371274028174247198720), (Int.ofNat 30190725850469023464606022583063674880), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 24), ([(Int.negSucc 81746597314599632011888590760339046399), (Int.negSucc 78243994898051853199641098990911487999), (Int.negSucc 74736544860253903025657409980438937599), (Int.negSucc 71224794927726215572723566864708403199), (Int.negSucc 67709294378614153997215539793389158399), (Int.negSucc 64190593669864943055786565690825113599), (Int.negSucc 60669244063264905590867441290838015999), (Int.negSucc 57145797250978081998147483228910387199), (Int.negSucc 53620804981939621724945773178860339199), (Int.negSucc 50094818688249174768582402989516390399), (Int.negSucc 46568389113416289241678670751124684799), (Int.negSucc 43042065942813970017257179893360230399), (Int.negSucc 39516397436482860458790222155690803199), (Int.negSucc 35991930065069588263512539054211071999), (Int.negSucc 32469208149611585444740366048690175999), (Int.negSucc 28948773505880692478938663613575987199), (Int.negSucc 25431165093143084612388154372207411199), (Int.negSucc 21916918668475216368639213020223897599), (Int.negSucc 18406566447348094282494513241915391999), (Int.negSucc 14900636769838798837352717836143820799), (Int.negSucc 11399653774107568665119591720445542399), (Int.negSucc 7904137077425371018983299494812057599), (Int.negSucc 4414601464467034508757125883651686399), (Int.negSucc 931556583867178134828284941172735999), (Int.ofNat 2544493346747370371564610718688870400), (Int.ofNat 6013049826465125873409326043679948800), (Int.ofNat 9473620348392238849243310060470272000), (Int.ofNat 12925718666483831036071010596867276800), (Int.ofNat 16368865053542686753081576877614694400), (Int.ofNat 19802586548462062836663808643668377600), (Int.ofNat 23226417193424927212460255998692556800), (Int.ofNat 26639898260703471091589517880904908800), (Int.ofNat 30042578468845201783314167899147468800), (Int.ofNat 33434014187675768103560784170188800000), (Int.ofNat 36813769633044521412756558622123622400), (Int.ofNat 40181417049674499223776106095260467200), (Int.ofNat 43536536883755144439204852909106790400), (Int.ofNat 46878717943781909163861006067590758400), (Int.ofNat 50207557550568746126040578567385907200), (Int.ofNat 53522661675792408684317757025969766400), (Int.ofNat 56823645069780869445642515833159680000), (Int.ofNat 60110131377762316466419383202008268800), (Int.ofNat 63381753245215806059735072902427443200), (Int.ofNat 66638152412608496219031743359038259200), (Int.ofNat 69878979798807150632483979909503385600), (Int.ofNat 73103895574018685318969785267834060800), (Int.ofNat 76312569222046064877913006931548569600), (Int.ofNat 79504679592500627376164915316051148800), (Int.ofNat 82679914942258527846183028412488089600), (Int.ofNat 85837972967087303428971658433947238400), (Int.ofNat 88978560823941177179803513392621158400), (Int.ofNat 92101395142571711487812735620821811200), (Int.ofNat 95206202029231820209852803630445363200), (Int.ofNat 98292717059766361420800061336662835200), (Int.ofNat 101360685265081012888418872301558169600), (Int.ofNat 104409861107066193203285257647606988800), (Int.ofNat 107440008447112958640994730252225740800), (Int.ofNat 110450900505582562697447945554781798400), (Int.ofNat 104365735264456198461349822868330905600), (Int.ofNat 86209239232686349368539652175821799424), (Int.ofNat 66706562253523206342110427421108862976), (Int.ofNat 45845200608611865413748466098475368448), (Int.ofNat 23613370171549853489735694546206982144), (Int.ofNat 0)], 24), ([(Int.negSucc 710346494040146494690715517077342388223), (Int.negSucc 679910226007655542813535223664428974079), (Int.negSucc 649431834010710858935825659236204937215), (Int.negSucc 618916077582140284344837333953556774911), (Int.negSucc 588367729737795598204540022041182470143), (Int.negSucc 557791573736863434745782582376583397375), (Int.negSucc 527192399832272680142169736879863234559), (Int.negSucc 496575002016769079248440017941379940351), (Int.negSucc 465944174776417482574555997498792476671), (Int.negSucc 435304709844104093259794516114107531263), (Int.negSucc 404661392969131934557546855624414855167), (Int.negSucc 374019000706004387929042306053559025663), (Int.negSucc 343382297223634741785280507059646758911), (Int.negSucc 312756031141790421093242155430334955519), (Int.negSucc 282144932400961598042804980000395100159), (Int.negSucc 251553709171843883970791885366049636351), (Int.negSucc 220987044803197162502865884121181192191), (Int.negSucc 190449594817984084227554859814607650815), (Int.negSucc 159945983963977923098833062002918686719), (Int.negSucc 129480803313269064390475122161827708927), (Int.negSucc 99058607424906434653964463617379139583), (Int.negSucc 68683911573149753758526866046809276415), (Int.negSucc 38361189038856728934718423999262490623), (Int.negSucc 8094868472670771096565561360656629759), (Int.ofNat 22110668668133856498814827824953688064), (Int.ofNat 52251090602340787038045520665570705408), (Int.ofNat 82322117634441836620481670512398827520), (Int.ofNat 112319524473298697839728061845904293888), (Int.ofNat 142239142474052350929462788118129147904), (Int.ofNat 172076861786568001943214718840121327616), (Int.ofNat 201828633416605248164521657288976498688), (Int.ofNat 231490471196618620649255738147243819008), (Int.ofNat 261058453664331593841187994662346948608), (Int.ofNat 290528725844132302103650574226423808000), (Int.ofNat 319897500939337573422651574163429392384), (Int.ofNat 349161061921088969829660624562161713152), (Int.ofNat 378315763028117144995847091316550795264), (Int.ofNat 407358031164376148585274406486769926144), (Int.ofNat 436284367202594287622405497768013463552), (Int.ofNat 465091347188170814697135105829895143424), (Int.ofNat 493775623449608143203775890900962508800), (Int.ofNat 522333925608670919397928737086382276608), (Int.ofNat 550763061495842681448021465655842701312), (Int.ofNat 579059917973555985560086717851471183872), (Int.ofNat 607221461661006298979352105841271504896), (Int.ofNat 635244739567977300104354913467475427328), (Int.ofNat 663126879635820675654653276377459982336), (Int.ofNat 690865091191161145068918052774276497408), (Int.ofNat 718456665306137011936978483412295745536), (Int.ofNat 745898975073222852721176612624813522944), (Int.ofNat 773189475798967132904529301345763590144), (Int.ofNat 800325705104884320192486719513996296192), (Int.ofNat 827305282959641325534352233220655808512), (Int.ofNat 854125911619017411217941461376572588032), (Int.ofNat 880785375499634306862473487672552718336), (Int.ofNat 907281540969744342779341594121425911808), (Int.ofNat 933612356075645701290044220305339056128), (Int.ofNat 959775850189488475549494275166955372544), (Int.ofNat 985770133598278576503272885742945173504), (Int.ofNat 1011593397021700087585973780090776977408), (Int.ofNat 1037243911071135467553492107157800222720), (Int.ofNat 1062720025646788751351044242905371770880), (Int.negSucc 39268178181230885430856424841273147391), (Int.negSucc 39268178181230885430856424841273147391)], 24), ([(Int.negSucc 710346494040146494690715517077342388223), (Int.negSucc 679910226007655542813535223664428974079), (Int.negSucc 649431834010710858935825659236204937215), (Int.negSucc 618916077582140284344837333953556774911), (Int.negSucc 588367729737795598204540022041182470143), (Int.negSucc 557791573736863434745782582376583397375), (Int.negSucc 527192399832272680142169736879863234559), (Int.negSucc 496575002016769079248440017941379940351), (Int.negSucc 465944174776417482574555997498792476671), (Int.negSucc 435304709844104093259794516114107531263), (Int.negSucc 404661392969131934557546855624414855167), (Int.negSucc 374019000706004387929042306053559025663), (Int.negSucc 343382297223634741785280507059646758911), (Int.negSucc 312756031141790421093242155430334955519), (Int.negSucc 282144932400961598042804980000395100159), (Int.negSucc 251553709171843883970791885366049636351), (Int.negSucc 220987044803197162502865884121181192191), (Int.negSucc 190449594817984084227554859814607650815), (Int.negSucc 159945983963977923098833062002918686719), (Int.negSucc 129480803313269064390475122161827708927), (Int.negSucc 99058607424906434653964463617379139583), (Int.negSucc 68683911573149753758526866046809276415), (Int.negSucc 38361189038856728934718423999262490623), (Int.negSucc 8094868472670771096565561360656629759), (Int.ofNat 22110668668133856498814827824953688064), (Int.ofNat 52251090602340787038045520665570705408), (Int.ofNat 82322117634441836620481670512398827520), (Int.ofNat 112319524473298697839728061845904293888), (Int.ofNat 142239142474052350929462788118129147904), (Int.ofNat 172076861786568001943214718840121327616), (Int.ofNat 201828633416605248164521657288976498688), (Int.ofNat 231490471196618620649255738147243819008), (Int.ofNat 261058453664331593841187994662346948608), (Int.ofNat 290528725844132302103650574226423808000), (Int.ofNat 319897500939337573422651574163429392384), (Int.ofNat 349161061921088969829660624562161713152), (Int.ofNat 378315763028117144995847091316550795264), (Int.ofNat 407358031164376148585274406486769926144), (Int.ofNat 436284367202594287622405497768013463552), (Int.ofNat 465091347188170814697135105829895143424), (Int.ofNat 493775623449608143203775890900962508800), (Int.ofNat 522333925608670919397928737086382276608), (Int.ofNat 550763061495842681448021465655842701312), (Int.ofNat 579059917973555985560086717851471183872), (Int.ofNat 607221461661006298979352105841271504896), (Int.ofNat 635244739567977300104354913467475427328), (Int.ofNat 663126879635820675654653276377459982336), (Int.ofNat 690865091191161145068918052774276497408), (Int.ofNat 718456665306137011936978483412295745536), (Int.ofNat 745898975073222852721176612624813522944), (Int.ofNat 773189475798967132904529301345763590144), (Int.ofNat 800325705104884320192486719513996296192), (Int.ofNat 827305282959641325534352233220655808512), (Int.ofNat 854125911619017411217941461376572588032), (Int.ofNat 880785375499634306862473487672552718336), (Int.ofNat 907281540969744342779341594121425911808), (Int.ofNat 933612356075645701290044220305339056128), (Int.ofNat 959775850189488475549494275166955372544), (Int.ofNat 985770133598278576503272885742945173504), (Int.ofNat 1011593397021700087585973780090776977408), (Int.ofNat 1037243911071135467553492107157800222720), (Int.ofNat 1062720025646788751351044242905371770880), (Int.ofNat 1088020169281577329291916244612320067584), (Int.negSucc 29647026591252327148824542449686806527)], 22)]⟩
-- subcell b ∈ [27/64, 9/16]
set_option maxRecDepth 100000 in
def hd1 : BCell2 := ⟨⟨(Int.ofNat 7782220156096217088), (Int.ofNat 10376293541461622784)⟩, [(Int.negSucc 19444472994569650175), (Int.negSucc 18623062308229742591), (Int.negSucc 17799215241158983679), (Int.negSucc 16973180462920892415), (Int.negSucc 16145208317394812927), (Int.negSucc 15315550488372445183), (Int.negSucc 14484459662822342655), (Int.negSucc 13652189192627683327), (Int.negSucc 12818992756374372351), (Int.negSucc 11985124021625683967), (Int.negSucc 11150836309159837695), (Int.negSucc 10316382260076478463), (Int.negSucc 9482013506594144255), (Int.negSucc 8647980347864121343), (Int.negSucc 7814531431387889663), (Int.negSucc 6981913441095122943), (Int.negSucc 6150370793172762623), (Int.negSucc 5320145339863269375), (Int.negSucc 4491476082792333311), (Int.negSucc 3664598895758934015), (Int.negSucc 2839746258313150463), (Int.negSucc 2017147000239161343), (Int.negSucc 1197026057782296575), (Int.negSucc 379604241938907135), (Int.ofNat 434901980570189824), (Int.ofNat 1246280693659467776), (Int.ofNat 2054324724716011520), (Int.ofNat 2858831824233168896), (Int.ofNat 3659604831720439808), (Int.ofNat 4456451827839270912), (Int.ofNat 5249186272798310400), (Int.ofNat 6037627130974568448), (Int.ofNat 6821598981592711168), (Int.ofNat 7600932116016136192), (Int.ofNat 8375462621364617216), (Int.ofNat 9145032450894725120), (Int.ofNat 9909489481310797824), (Int.ofNat 10668687557308448768), (Int.ofNat 11422486523686158336), (Int.ofNat 12170752245293383680), (Int.ofNat 12913356615368835072), (Int.ofNat 13650177552436690944), (Int.ofNat 14381098986465394688), (Int.ofNat 15106010834523914240), (Int.ofNat 15824808966472335360), (Int.ofNat 16537395161324322816), (Int.ofNat 17243677054432444416), (Int.ofNat 17943568076452659200), (Int.ofNat 18636987384138301440), (Int.ofNat 19323859783869530112), (Int.ofNat 20004115648136347648), (Int.ofNat 20677690825646276608), (Int.ofNat 21344526545576787968), (Int.ofNat 22004569316308025344), (Int.ofNat 22657770819323691008), (Int.ofNat 23304087798598860800), (Int.ofNat 23943481946129039360), (Int.ofNat 24575919783835336704), (Int.ofNat 25201372542432968704), (Int.ofNat 25819816037699289088), (Int.ofNat 26431230544476897280), (Int.ofNat 27035600668831252480), (Int.ofNat 27632915218866110464), (Int.ofNat 28223167074196783104)], [(Int.negSucc 18959478470335266815), (Int.negSucc 18169390526527176703), (Int.negSucc 17353688747945754623), (Int.negSucc 16514586535518011391), (Int.negSucc 15654316176517890047), (Int.negSucc 14775125700230774783), (Int.negSucc 13879275706724122623), (Int.negSucc 12969036178270453759), (Int.negSucc 12046683283556139007), (Int.negSucc 11114496183853121535), (Int.negSucc 10174753851203125247), (Int.negSucc 9229731907875373055), (Int.negSucc 8281699496392392703), (Int.negSucc 7332916189418487807), (Int.negSucc 6385628948100808703), (Int.negSucc 5442069137486512127), (Int.negSucc 4504449607169736703), (Int.negSucc 3574961844869136383), (Int.negSucc 2655773210334724095), (Int.negSucc 1749024256429129727), (Int.negSucc 856826143825723391), (Int.ofNat 18741844787593216), (Int.ofNat 875634685680549888), (Int.ofNat 1711843885178683392), (Int.ofNat 2525399636877770752), (Int.ofNat 3314372860964765696), (Int.ofNat 4076877122541453312), (Int.ofNat 4811070426383908864), (Int.ofNat 5515156885889613824), (Int.ofNat 6187388264886829056), (Int.ofNat 6826065390964047872), (Int.ofNat 7429539440168534016), (Int.ofNat 7996213092889395200), (Int.ofNat 8524541561411731456), (Int.ofNat 9013033490198822912), (Int.ofNat 9460251730143870976), (Int.ofNat 9864813988771004416), (Int.ofNat 10225393358482702336), (Int.ofNat 10540718725370216448), (Int.ofNat 10799744728917082112), (Int.ofNat 10989113564727345152), (Int.ofNat 11128414135031693312), (Int.ofNat 11216603316391772160), (Int.ofNat 11252695212838879232), (Int.ofNat 11235760886129885184), (Int.ofNat 11164927991379656704), (Int.ofNat 11039380322700492800), (Int.ofNat 10858357273529417728), (Int.ofNat 10621153216223510528), (Int.ofNat 10327116805989990400), (Int.ofNat 9975650213714460672), (Int.ofNat 9566208292670144512), (Int.ofNat 9098297683872841728), (Int.ofNat 8571475864946999296), (Int.ofNat 7985350146999189504), (Int.ofNat 7339576624481828864), (Int.ofNat 6633859082425991168), (Int.ofNat 5867947865472499712), (Int.ofNat 5041638713264701440), (Int.ofNat 4154771566246232064), (Int.ofNat 3207229346058076160), (Int.ofNat 2198936714527899648), (Int.ofNat 1129858815076859904), (Int.ofNat 0)], [((Int.ofNat 8588227524532633600), (Int.ofNat 8993317720959221760)), ((Int.ofNat 8581472777272295424), (Int.ofNat 8991022011765489664)), ((Int.ofNat 8570216603721924608), (Int.ofNat 8984135205484756992)), ((Int.ofNat 8554461609517383680), (Int.ofNat 8972658265783533568)), ((Int.ofNat 8534211438384775168), (Int.ofNat 8956592797972955136)), ((Int.ofNat 8509470767895805952), (Int.ofNat 8935941047935041536)), ((Int.ofNat 8480245304031969280), (Int.ofNat 8910705900428197888)), ((Int.ofNat 8446541774725316608), (Int.ofNat 8880890877057171456)), ((Int.ofNat 8408367922023497728), (Int.ofNat 8846500133756469248)), ((Int.ofNat 8365732493382385664), (Int.ofNat 8807538457871122432)), ((Int.ofNat 8318645231616524288), (Int.ofNat 8764011264667025408)), ((Int.ofNat 8267116863943606272), (Int.ofNat 8715924593522507776)), ((Int.ofNat 8211159089888100352), (Int.ofNat 8663285103717253120)), ((Int.ofNat 8150784568127913984), (Int.ofNat 8606100069634015232)), ((Int.ofNat 8086006902518972416), (Int.ofNat 8544377375725453312)), ((Int.ofNat 8016840626945392640), (Int.ofNat 8478125510960873472)), ((Int.ofNat 7943301189465014272), (Int.ofNat 8407353562920648704)), ((Int.ofNat 7865404935431520256), (Int.ofNat 8332071211487985664)), ((Int.ofNat 7783169089878360064), (Int.ofNat 8252288722171592704)), ((Int.ofNat 7696611739030257664), (Int.ofNat 8168016939042471936)), ((Int.ofNat 7605751811210739712), (Int.ofNat 8079267277368721408)), ((Int.ofNat 7510609056826916864), (Int.ofNat 7986051715797352448)), ((Int.ofNat 7411204027985166336), (Int.ofNat 7888382788351557632)), ((Int.ofNat 7307558057251176448), (Int.ofNat 7786273575941439488)), ((Int.ofNat 7199693235990560768), (Int.ofNat 7679737697757298688)), ((Int.ofNat 7087632392172601344), (Int.ofNat 7568789302142828544)), ((Int.ofNat 6971399067721007104), (Int.ofNat 7453443057451532288)), ((Int.ofNat 6851017495411687424), (Int.ofNat 7333714142383046656)), ((Int.ofNat 6726512575502090240), (Int.ofNat 7209618236218802176)), ((Int.ofNat 6597909851907555328), (Int.ofNat 7081171508822802432)), ((Int.ofNat 6465235488293781504), (Int.ofNat 6948390610323636224)), ((Int.ofNat 6328516243766640640), (Int.ofNat 6811292660662272000)), ((Int.ofNat 6187779448511660032), (Int.ofNat 6669895238955302912)), ((Int.ofNat 6043052979282509824), (Int.ofNat 6524216372589756416)), ((Int.ofNat 5894365234772049920), (Int.ofNat 6374274526301126656)), ((Int.ofNat 5741745111016931328), (Int.ofNat 6220088590882308096)), ((Int.ofNat 5585221976701534208), (Int.ofNat 6061677872043524096)), ((Int.ofNat 5424825648646455296), (Int.ofNat 5899062078852825088)), ((Int.ofNat 5260586367263440896), (Int.ofNat 5732261312327581696)), ((Int.ofNat 5092534772178092032), (Int.ofNat 5561296053740765184)), ((Int.ofNat 4920701878020341760), (Int.ofNat 5386187152977559552)), ((Int.ofNat 4745119050416259072), (Int.ofNat 5206955816707424256)), ((Int.ofNat 4565817982214733824), (Int.ofNat 5023623596707151872)), ((Int.ofNat 4382830669915488256), (Int.ofNat 4836212377848381440)), ((Int.ofNat 4196189390499741696), (Int.ofNat 4644744366387101696)), ((Int.ofNat 4005926678395092992), (Int.ofNat 4449242077967941632)), ((Int.ofNat 3812075303094714368), (Int.ofNat 4249728325829787648)), ((Int.ofNat 3614668246726213632), (Int.ofNat 4046226208893960192)), ((Int.ofNat 3413738682442579968), (Int.ofNat 3838759099936276480)), ((Int.ofNat 3209319952897015808), (Int.ofNat 3627350633842999296)), ((Int.ofNat 3001445549372080128), (Int.ofNat 3412024695799676928)), ((Int.ofNat 2790149091177267200), (Int.ofNat 3192805409614200832)), ((Int.ofNat 2575464305700896768), (Int.ofNat 2969717126174081024)), ((Int.ofNat 2357425008747216896), (Int.ofNat 2742784411786280960)), ((Int.ofNat 2136065085544595456), (Int.ofNat 2512032036902928384)), ((Int.ofNat 1911418472139587584), (Int.ofNat 2277484964612145152)), ((Int.ofNat 1683519137344651264), (Int.ofNat 2039168339531530240)), ((Int.ofNat 1452401065189179392), (Int.ofNat 1797107476617756672)), ((Int.ofNat 1218098237974511616), (Int.ofNat 1551327850227826688)), ((Int.ofNat 980644619698044928), (Int.ofNat 1301855083230658560)), ((Int.ofNat 740074140198764544), (Int.ofNat 1048714936336777216)), ((Int.ofNat 496420679705427968), (Int.ofNat 791933297495113728)), ((Int.ofNat 249718053971951616), (Int.ofNat 531536171491131392)), ((Int.ofNat 0), (Int.ofNat 267549669695946752))], [(Int.ofNat 956835529964388352), (Int.ofNat 719535539413319680)], [(0, 8, 49), (8, 8, 51), (16, 8, 51), (24, 8, 49), (32, 8, 45), (40, 8, 39), (48, 8, 32), (56, 6, 26)], [26, 24], [([(Int.negSucc 349740647113280918048065178199083974655), (Int.negSucc 335166097018129666547768124490240753663), (Int.negSucc 320119055068168477930450270425798672383), (Int.negSucc 304640351303830432193971125996300009471), (Int.negSucc 288771164157156955361832895640468717567), (Int.negSucc 272552962449045733796151733052919250943), (Int.negSucc 256027446890394157767012850826041360383), (Int.negSucc 239236491263235264866554829030461276159), (Int.negSucc 222222083468795129199875544243847036927), (Int.negSucc 205026266611759996725035471620513202175), (Int.negSucc 187691080306134687625144056167968800767), (Int.negSucc 170258502373527991133911631166487658495), (Int.negSucc 152770391105319748255692051805229809663), (Int.negSucc 135268428260164317821041212108442697727), (Int.negSucc 117794062955286750906320120338830065663), (Int.negSucc 100388456610646968665513898202625998847), (Int.negSucc 83092429096381658347440407256617713663), (Int.negSucc 65946406225577507006345889061791596543), (Int.negSucc 48990368728858662237100794391230939135), (Int.negSucc 32263802837058303942104589531976040447), (Int.negSucc 15805652590816570901296046071162601471), (Int.ofNat 345726014265919407438866711163437056), (Int.ofNat 16152608948812209624095100056799019008), (Int.ofNat 31577946044035812002387788865545961472), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 49), ([(Int.negSucc 349740647113552520620290978008814059519), (Int.negSucc 335166097018129666547768124490240753663), (Int.negSucc 320147995694965111673556308730681753599), (Int.negSucc 305290409276450617518934009368092344319), (Int.negSucc 290397976138809980958491150463333826559), (Int.negSucc 275475223226651149055642673769800007679), (Int.negSucc 260526695528358416621076236819622789119), (Int.negSucc 245556949991893029562912555173213634559), (Int.negSucc 222222083468795129199875544243847036927), (Int.negSucc 205026266611759996725035471620513202175), (Int.negSucc 187691080306134687625144056167968800767), (Int.negSucc 170258502373527991133911631166487658495), (Int.negSucc 152770391105319748255692051805229809663), (Int.negSucc 135268428260164317821041212108442697727), (Int.negSucc 117794062955286750906320120338830065663), (Int.negSucc 100388456610646968665513898202625998847), (Int.negSucc 83092429096381658347440407256617713663), (Int.negSucc 65946406225577507006345889061791596543), (Int.negSucc 48990368728858662237100794391230939135), (Int.negSucc 32263802837058303942104589531976040447), (Int.negSucc 15805652590816570901296046071162601471), (Int.ofNat 345726014265919407438866711163437056), (Int.ofNat 16152608948812209624095100056799019008), (Int.ofNat 31577946044035812002387788865545961472), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 49), ([(Int.negSucc 311766482144817021150619514839530209279), (Int.negSucc 298596245021503281187059905335142645759), (Int.negSucc 285386943746137949554925023841904230399), (Int.negSucc 272142565407240033663602594016636436479), (Int.negSucc 258867123938774799754784506088616099839), (Int.negSucc 245564654758435135758609920879514091519), (Int.negSucc 232239209368531839969445334061080903679), (Int.negSucc 218894849932404861157542074813083811839), (Int.negSucc 222222083468795129199875544243847036927), (Int.negSucc 205026266611759996725035471620513202175), (Int.negSucc 187691080306134687625144056167968800767), (Int.negSucc 170258502373527991133911631166487658495), (Int.negSucc 152770391105319748255692051805229809663), (Int.negSucc 138658960387564874580216602765369016319), (Int.negSucc 125295706119384331846086931074955345919), (Int.negSucc 111945774656774978256504651430305464319), (Int.negSucc 83092429096381658347440407256617713663), (Int.negSucc 65946406225577507006345889061791596543), (Int.negSucc 48990368728858662237100794391230939135), (Int.negSucc 32263802837058303942104589531976040447), (Int.negSucc 15805652590816570901296046071162601471), (Int.ofNat 345726014265919407438866711163437056), (Int.ofNat 16152608948812209624095100056799019008), (Int.ofNat 31577946044035812002387788865545961472), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 51), ([(Int.negSucc 344031065894568928847411769520523575295), (Int.negSucc 329497846401418957548894924651607621631), (Int.negSucc 314921520023346270335469008945707745279), (Int.negSucc 300306486471004730775153501394840846335), (Int.negSucc 285657175078718544751450237757489676287), (Int.negSucc 270978038887881588468872691648523403263), (Int.negSucc 256273548689096075540994248709165285375), (Int.negSucc 241548187037298848945469346750228594687), (Int.negSucc 226806442267778190840582982951178862591), (Int.negSucc 212052802520798971709907769265517232127), (Int.negSucc 197291749800957996106567303003390345215), (Int.negSucc 182527754087298866504616459596300550143), (Int.negSucc 167765267508731490329168602789079678975), (Int.negSucc 153008718608206533852183378062552858623), (Int.negSucc 138262506706034198005079371604866105343), (Int.negSucc 123530996381048191200267343003830452223), (Int.negSucc 83092429096381658347440407256617713663), (Int.negSucc 65946406225577507006345889061791596543), (Int.negSucc 48990368728858662237100794391230939135), (Int.negSucc 32263802837058303942104589531976040447), (Int.negSucc 15805652590816570901296046071162601471), (Int.ofNat 345726014265919407438866711163437056), (Int.ofNat 16152608948812209624095100056799019008), (Int.ofNat 31577946044035812002387788865545961472), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 51), ([(Int.negSucc 284183230600940716102616392103620509695), (Int.negSucc 272178218042389895053338983312425746431), (Int.negSucc 260137597496558545740354573368064737279), (Int.negSucc 248065003297991640616220922348082036735), (Int.negSucc 235964094251554349078794893241759039487), (Int.negSucc 223838548745086504383928207140783652863), (Int.negSucc 211692059827974137129549146150745931775), (Int.negSucc 199528330267407721387198365961591717887), (Int.negSucc 187351067605376023713318968539209531391), (Int.negSucc 175163979222770779998171089321305571327), (Int.negSucc 162970767432179884625162629137475567615), (Int.negSucc 150775124612609943776172813033872031743), (Int.negSucc 138580728398153039918854824647643365375), (Int.negSucc 126391236939968583309446365987653812223), (Int.negSucc 114210284250162284108221177368038866943), (Int.negSucc 102041475643009905582420980038394445823), (Int.negSucc 89888383289463860791343477468486959103), (Int.negSucc 77754541888130265232521542479061712895), (Int.negSucc 65643444475520134721375653973880471551), (Int.negSucc 53558538374593924664667236444810510335), (Int.negSucc 41503221300970286561281752106474143743), (Int.negSucc 29480837628515448449768152609769652223), (Int.negSucc 17494674826573267298539025686484484095), (Int.negSucc 5547960073494771577175084158844665855), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 51), ([(Int.negSucc 326953118620018967853402148768535543807), (Int.negSucc 313141338499177132947554547511156801535), (Int.negSucc 299288591349898989788675867885898301439), (Int.negSucc 285399058478066220747645250898627657727), (Int.negSucc 271476949342690744287528009428971290623), (Int.negSucc 257526495933018316617037608271921283071), (Int.negSucc 243551947106419681037647614840980635647), (Int.negSucc 229557562900610255708848594692891213823), (Int.negSucc 215547608846716133333685942937364463615), (Int.negSucc 201526350290521096073680095868505554943), (Int.negSucc 187498046746719795354703242111345491967), (Int.negSucc 173466946301410711128869379213531021311), (Int.negSucc 159437280076651985290359668470550888447), (Int.negSucc 145413256779366343145914399622904676351), (Int.negSucc 131399057344468742009935817416913190911), (Int.negSucc 117398829689989297250101463614228529151), (Int.negSucc 103416683602528244056241645291770478591), (Int.negSucc 89456685756710286587031751600434577407), (Int.negSucc 75522854894874004023208431417657655295), (Int.negSucc 61619157165867897633601717380503830527), (Int.negSucc 47749501645239292754714407937677197311), (Int.negSucc 33917736038790823497837557818800996351), (Int.negSucc 20127642583609698855051008337676075007), (Int.negSucc 6382934151929725699221551467869503487), (Int.ofNat 46585400785323271238301188327559135232), (Int.ofNat 61139387931065563284045812626658164736), (Int.ofNat 75205108899483603330474938000518152192), (Int.ofNat 88748584876096656455294674642847924224), (Int.ofNat 101736687600362659621007368238435139584), (Int.ofNat 114137167807041139246702070701800554496), (Int.ofNat 125918681297519923567984474621478961152), (Int.ofNat 137050812638320284696654205791403769856), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 51), ([(Int.negSucc 246109326395231610309326803807009505279), (Int.negSucc 235712704652620389951844097967532277759), (Int.negSucc 225285245559946784256463583660369510399), (Int.negSucc 214830096535954913623281364638346772479), (Int.negSucc 204350426191258691792350544039604387839), (Int.negSucc 193849420095786250817858575292453355519), (Int.negSucc 183330276516707748295536132776190279679), (Int.negSucc 172796202137039345705490934264590499839), (Int.negSucc 162250407774884236058928652871071170559), (Int.negSucc 151696104108831814815782360843330519039), (Int.negSucc 141136497428201773653938463923115130879), (Int.negSucc 130574785419600004560026737301174353919), (Int.negSucc 120014153000191452871930258361344327679), (Int.negSucc 109457768214465550942041926424403640319), (Int.negSucc 98908778201926474299950280344516689919), (Int.negSucc 88370305249086255696183493493333688319), (Int.negSucc 77845442939563491944565152001262878719), (Int.negSucc 67337252405048190546692537429818081279), (Int.negSucc 56848758696881284519037188426809999359), (Int.negSucc 46382947277399416350818288695488020479), (Int.negSucc 35942760647820622761675571488274513919), (Int.negSucc 25531095114157368634878282795654840319), (Int.negSucc 15150797701774418524188361591388897279), (Int.negSucc 4804663222626191325662737311287214079), (Int.ofNat 5504568496969460470997818247185694720), (Int.ofNat 15774215228233396719515647771704033280), (Int.ofNat 26001654780673422576438452499880345600), (Int.ofNat 36184327275713254074161723679315066880), (Int.ofNat 46319737246619373500738103238973194240), (Int.ofNat 56405455564088725282586584170218127360), (Int.ofNat 66439121187921951906026276951949312000), (Int.ofNat 76418442744357470341710015685397053440), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 49), ([(Int.negSucc 298656904538840585272737823749807538175), (Int.negSucc 286040467312390016345907052582998638591), (Int.negSucc 273386608556049830574126173800554823679), (Int.negSucc 260699147703862511023587660852851900415), (Int.negSucc 247981929906483261503348652448759676927), (Int.negSucc 235238820894918147492946226482390237183), (Int.negSucc 222473701808443433216357171404950470655), (Int.negSucc 209690463999075198207449478945547747327), (Int.negSucc 196893003836812021584505538325986148351), (Int.negSucc 184085217522350654179105111584138067967), (Int.negSucc 171270995929951331318804667162947485695), (Int.negSucc 158454219494367945026903698656894910463), (Int.negSucc 145638753154469848220802486451103072255), (Int.negSucc 132828441373912740581172774928167993343), (Int.negSucc 120027103247877759364444549339271921663), (Int.negSucc 107238527712113197049114643713379794943), (Int.negSucc 94466468871028646179097378840981274623), (Int.negSucc 81714641448191531476761270139670757375), (Int.negSucc 68986716383191128206874551715272589311), (Int.negSucc 56286316573839309846030581293190742015), (Int.negSucc 43617012784065474729774598695067582463), (Int.negSucc 30982319719309476331932474680063033343), (Int.negSucc 18385692282297018994003141717263384575), (Int.negSucc 5830522014093614595402149484493275135), (Int.ofNat 6679866270028398090226003147252301824), (Int.ofNat 19142217650167460588983993475086155776), (Int.ofNat 31553350063672877416767332273377771520), (Int.ofNat 43910157064223469756166995846046416896), (Int.ofNat 56209610370116433793154784050762743808), (Int.ofNat 68448762200993336004479702801068326912), (Int.ofNat 80624747403518623868489838709073510400), (Int.ofNat 92734785365495273526665258206073192448), (Int.ofNat 147504096483376175272094678073422643200), (Int.ofNat 157250036529062624989194517583962832896), (Int.ofNat 166261122121470852621545295534507425792), (Int.ofNat 174510842538831984266695104811516297216), (Int.ofNat 181973698985608608972376698405315936256), (Int.ofNat 188625214336939797971378323278555774976), (Int.ofNat 194441940679862338998259009982948179968), (Int.ofNat 199220127075727152482780919718574292992), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 49), ([(Int.negSucc 198043309703047632807855907674745995263), (Int.negSucc 189677184738198329845809308410092453887), (Int.negSucc 181286245066168776761767788797252075519), (Int.negSucc 172873023403756979023790743075237658623), (Int.negSucc 164440069520784060489166551193214779391), (Int.negSucc 155989946834171672587713558367254347775), (Int.negSucc 147525228978267484975905800581214633983), (Int.negSucc 139048496359620859024416369518672084991), (Int.negSucc 130562332712271152640822833337784598527), (Int.negSucc 122069321657991461332212530594501885951), (Int.negSucc 113572043286524981339108042040141676543), (Int.negSucc 105073070765041358873629845466115997695), (Int.negSucc 96574966985186003936209732363704336383), (Int.negSucc 88080281261221660536789123596095062015), (Int.negSucc 79591546085242932230726268916907114495), (Int.negSucc 71111273950229021007815503036773564415), (Int.negSucc 62641954252041691796263101501523623935), (Int.negSucc 54186050272589865033988645034670424063), (Int.negSucc 45745996260052408697275623475110739967), (Int.negSucc 37324194605475621339888538186126721023), (Int.negSucc 28923013129244697968590640132911005695), (Int.negSucc 20544782478625318537107100595457622015), (Int.negSucc 12191793644919214644567878565692964863), (Int.negSucc 3866295603480379561123305167419080703), (Int.ofNat 4429506917085625285602259504763764736), (Int.ofNat 12693455536710144474939382408532721664), (Int.ofNat 20923440187922950710730177109064417280), (Int.ofNat 29117400945433480014705607204975673344), (Int.ofNat 37273329715934589532342229914680819712), (Int.ofNat 45389271787616206616036323980233146368), (Int.ofNat 53463327239730623409036772450605465600), (Int.ofNat 61493652211867682706695329782454812672), (Int.ofNat 69478460031231083977827420448596426752), (Int.ofNat 77416022203554754232966083326444044288), (Int.ofNat 85304669264754372840257412089799245824), (Int.ofNat 93142791497756855193735308909404487680), (Int.ofNat 100928839516216566351182404272034676736), (Int.ofNat 108661324718194052652549477975722033152), (Int.ofNat 116338819613214833553347086920663957504), (Int.ofNat 123959958025442287460540364191453675520), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 45), ([(Int.negSucc 259385195700950142484492017775908225023), (Int.negSucc 248427749248859027955511783118296055807), (Int.negSucc 237437801988293937998691350408928952319), (Int.negSucc 226418671119130449236637103117287030783), (Int.negSucc 215373696176266439669643843815627292671), (Int.negSucc 204306234568749872967205705633671151615), (Int.negSucc 193219657087797750831798788411877228543), (Int.negSucc 182117343394448851654582693758104502271), (Int.negSucc 171002677507887882809830008492075778047), (Int.negSucc 159879043300259964790392622505244229631), (Int.negSucc 148749820017670247253558033744872341503), (Int.negSucc 137618377839454102474398711302728974335), (Int.negSucc 126488073486684318972504340275809746943), (Int.negSucc 115362245897595854465266255944489107455), (Int.negSucc 104244211977761307266206798459107803135), (Int.negSucc 93137262439116792541640504178802425855), (Int.negSucc 82044657742385518931439348731583922175), (Int.negSucc 70969624145808524635056484809466445823), (Int.negSucc 59915349880996395763374874720456409087), (Int.negSucc 48884981455006748771410219847001309183), (Int.negSucc 37881620096328036125037494556306702335), (Int.negSucc 26908318346336307025439630800722067455), (Int.negSucc 15968076807415150503410826538200858623), (Int.negSucc 5063841051991107262124817762236760063), (Int.ofNat 5801501299234681520653855742519934976), (Int.ofNat 16625123330082392977158240381565927424), (Int.ofNat 27404261401302977062631891876163092480), (Int.ofNat 38136217546853433175376671322673250304), (Int.ofNat 48818361687099967950313280845006241792), (Int.ofNat 59448133658277620587326590452380991488), (Int.ofNat 70023045058653964806881055027599769600), (Int.ofNat 80540680910949278340420922520635441152), (Int.ofNat 90998701138775134493128738721530642432), (Int.ofNat 101394841864476965805049580878412382208), (Int.ofNat 111726916524575922524455979296420265984), (Int.ofNat 121992816808628944095762412945151098880), (Int.ofNat 132190513423745089124415873700620926976), (Int.ofNat 142318056688786605651130189548546424832), (Int.ofNat 152373576962730832660317096000947748864), (Int.ofNat 162355284910773805562596447127674552320), (Int.ofNat 202713365525455399331941092447991365632), (Int.ofNat 205283007495181494503318719976745992192), (Int.ofNat 206909810753800825847623148905231810560), (Int.ofNat 207575588730695437049484082642694438912), (Int.ofNat 207263205539834039719865566450201657344), (Int.ofNat 205956569258376570096093784875848433664), (Int.ofNat 203640623545201153060189910550236364800), (Int.ofNat 200301337685699791215663278516441448448), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 45), ([(Int.negSucc 140570638215592572564455706454564798463), (Int.negSucc 134632383964723673475755916980322828287), (Int.negSucc 128676516297725286585520093415363051519), (Int.negSucc 122704832930547770513333289892209229823), (Int.negSucc 116719143683333980215047560324806868991), (Int.negSucc 110721268062904062748441508899587096575), (Int.negSucc 104713032828381201594540420413924573183), (Int.negSucc 98696269545780140249189000442745454591), (Int.negSucc 92672812142959570234286117378932604927), (Int.negSucc 86644494468091875165752229253770903551), (Int.negSucc 80613147862323587188314883635485343743), (Int.negSucc 74580598753176115331028324334222442495), (Int.negSucc 68548666274629864638006568852163395583), (Int.negSucc 62519159923473509125469339255429922815), (Int.negSucc 56493877256163503461157534995417399295), (Int.negSucc 50474601633834986179020287029297545215), (Int.negSucc 44463100023347803521850300505297780735), (Int.negSucc 38461120855944399730402827465878667263), (Int.negSucc 32470391954799370788520327656524218367), (Int.negSucc 26492618530975529064713481608415412223), (Int.negSucc 20529481257368241901297938671647850495), (Int.negSucc 14582634421487061130298137704520482815), (Int.negSucc 8653704163139050510484898315516248063), (Int.negSucc 2744286799318285743406127858690555903), (Int.ofNat 3144052759210811755757999374032961536), (Int.ofNat 9009782499757595472402724721591844864), (Int.ofNat 14851404701791073657515217628986081280), (Int.ofNat 20667457235572023101359263229667180544), (Int.ofNat 26456514761571404479320772339210125312), (Int.ofNat 32217189830311214850252111986470944768), (Int.ofNat 37948133882870353587089924398094745600), (Int.ofNat 43648038151812925459971766520509366272), (Int.ofNat 49315634461326099472978230500080484352), (Int.ofNat 54949695930570032070782565733197938688), (Int.ofNat 60549037578177956337123125201442177024), (Int.ofNat 66112516831059928822169318998073671680), (Int.ofNat 71639033938723115397654414625169473536), (Int.ofNat 77127532295291802657747195304190410752), (Int.ofNat 82576998671652897663409155458627272704), (Int.ofNat 87986463359667526268434576695644651520), (Int.ofNat 93355000232451238643455504898492203008), (Int.ofNat 98681726721935703396784968009007497216), (Int.ofNat 103965803718805992167366460733371973632), (Int.ofNat 109206435396511488648252371582173839360), (Int.ofNat 114402868963231642517006038898615255040), (Int.ofNat 119554394346405517588746126276295655424), (Int.ofNat 124660343810916727450819322987962957824), (Int.ofNat 129720091517847182552679405027380428800), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 39), ([(Int.negSucc 209463141279540291713106688821694562303), (Int.negSucc 200614597907375311720397462130621677567), (Int.negSucc 191739808930025784727385254813992222719), (Int.negSucc 182841453109108435625563078867250315263), (Int.negSucc 173922227242596764227872496378038976511), (Int.negSucc 164984842562501704629863649382431195135), (Int.negSucc 156032021107430751942478872108779700223), (Int.negSucc 147066492078700618023525123345835098111), (Int.negSucc 138090988196992078560837996169404612607), (Int.negSucc 129108242064246003221797642134903324671), (Int.negSucc 120120982546704848518816212452988944383), (Int.negSucc 111131931188859057721245208602010976255), (Int.negSucc 102143798667154159891331839233437466623), (Int.negSucc 93159281297736273638769253811828555775), (Int.negSucc 84181057604561581363575722172330541055), (Int.negSucc 75211784959255792372825884525043122175), (Int.negSucc 66254096304471074157884914674639568895), (Int.negSucc 57310596963089947689475765008915759103), (Int.negSucc 48383861550084078633018391371026792447), (Int.negSucc 39476430986305042681985521337357041663), (Int.negSucc 30590809628484770603819836342592864255), (Int.negSucc 21729462516710786152359581488592715775), (Int.negSucc 12894812748412759374965559012731387903), (Int.negSucc 4089238982294253875062828686475526143), (Int.ofNat 4684926921103305299040097433808797696), (Int.ofNat 13425402122385173589618425023329992704), (Int.ofNat 22129954880619085710527797177436078080), (Int.ofNat 30796406488416189834443887043028189184), (Int.ofNat 39422633059174473218865230687902892032), (Int.ofNat 48006567165942487919187722849482702848), (Int.ofNat 56546199332264837489978493801961881600), (Int.ofNat 65039579374647963773321449102840430592), (Int.ofNat 73484817594838929268595881023710953472), (Int.ofNat 81880085827881299952295502609245011968), (Int.ofNat 90223618342875710888302299332648894464), (Int.ofNat 98513712601144106343275535454940692480), (Int.ofNat 106748729873604958912794506283184029696), (Int.ofNat 114927095720612615768404500478922063872), (Int.ofNat 123047300337875381036843154807082450944), (Int.ofNat 131107898771344021520468947237569822720), (Int.ofNat 139107511007034800627499179343492415488), (Int.ofNat 147044821937594345017696039191158194176), (Int.ofNat 154918581213197022887182827741408919552), (Int.ofNat 162727602979305060200284376435481640960), (Int.ofNat 170470765507074769286435147789830717440), (Int.ofNat 178147010723276646923581665541424676864), (Int.ofNat 185755343641355915963154006419139723264), (Int.ofNat 193294831703935146178746323353521356800), (Int.ofNat 195925695147332186703992089856335413248), (Int.ofNat 190501680739402168726837855368144486400), (Int.ofNat 184018266461236649445399437988386045952), (Int.ofNat 176465396130684156173846179369443131392), (Int.ofNat 167833968880826682656092110130614632448), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 39), ([(Int.negSucc 74333049725679584088899347319586029567), (Int.negSucc 71192930607513671768882425018718355455), (Int.negSucc 68043497603079531094615793703573258239), (Int.negSucc 64885701335571500184564474614946725887), (Int.negSucc 61720498828820309939530906253502971903), (Int.negSucc 58548852228923147261613937126813990911), (Int.negSucc 55371727516958736273741534129142366207), (Int.negSucc 52190093215865992474830887486545199103), (Int.negSucc 49004919097515086578389370760264155135), (Int.negSucc 45817174891638468624377099746881306623), (Int.negSucc 42627829002265869745262838651633532927), (Int.negSucc 39437847235126655888208644584035581951), (Int.negSucc 36248191539162224989583882994485035007), (Int.negSucc 33059818767215235932417797253383585791), (Int.negSucc 29873679458140448926933941386112663551), (Int.negSucc 26690716644377780666424432187871854591), (Int.negSucc 23511864689156450733015880314579320831), (Int.negSucc 20338048154163994548237372269074055167), (Int.negSucc 17170180703644843055057010089489596415), (Int.negSucc 14009164044671922886799201995417714687), (Int.negSucc 10855886908658065353551887193396477951), (Int.negSucc 7711224074556180174092356644390305791), (Int.negSucc 4576035436955022010679254098030624767), (Int.negSucc 1451165120289144468502839429429198847), (Int.ofNat 1662559358463905677769273335907090432), (Int.ofNat 4764327878663290591497854995155386368), (Int.ofNat 7853348453190515197134741148385935360), (Int.ofNat 10928847915159587380634535221713174528), (Int.ofNat 13990072552163471171659832264432287744), (Int.ofNat 17036288687864423224139108461855113216), (Int.ofNat 20066783211056485717471179736036147200), (Int.ofNat 23080864052071862556082326062197899264), (Int.ofNat 26077860605889813255866564639901876224), (Int.ofNat 29057124104064571035358477560112480256), (Int.ofNat 32018027934381963572140415304532492288), (Int.ofNat 34959967909912287014304819915689820160), (Int.ofNat 37882362488100798858441184698729234432), (Int.ofNat 40784652941050287794792780804625793024), (Int.ofNat 43666303478278451742522184416727400448), (Int.ofNat 46526801322976269053436831518152458240), (Int.ofNat 49365656743883869402024005881189892096), (Int.ofNat 52182403043425269973264777139655278592), (Int.ofNat 54976596504795712516398859760208707584), (Int.ofNat 57747816298899513120697716517969592320), (Int.ofNat 60495664353190794669948360431480340480), (Int.ofNat 63219765184854291299232019228643033088), (Int.ofNat 65919765698903453904320227518487461888), (Int.ofNat 68595334954851640689064592776206745600), (Int.ofNat 71246163902148802434221090199746641920), (Int.ofNat 73871965087847036789644277487098658816), (Int.ofNat 76472472337328786884761801453536804864), (Int.ofNat 79047440410663146703207263932612870144), (Int.ofNat 81596644636578506617166949229866778624), (Int.ofNat 84119880525334270304379446851159457792), (Int.ofNat 86616963363121242054813188635538489344), (Int.ofNat 89087727789209279128813982328448614400), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 32), ([(Int.negSucc 149285295302738849866355365211233320959), (Int.negSucc 142978899808794404364475726066687672319), (Int.negSucc 136653798957447028999894377360575692799), (Int.negSucc 130311901913796395074696873707422351359), (Int.negSucc 123955130697532393830079940180972666879), (Int.negSucc 117585417615546414702948726243736944639), (Int.negSucc 111204702676638397598050233582627061759), (Int.negSucc 104814930994502413472436181537789050879), (Int.negSucc 98418050191098667063475451511879761919), (Int.negSucc 92016007803760913671179128190302945279), (Int.negSucc 85610748707374339538959120998764380159), (Int.negSucc 79204212558579504416712787446139453439), (Int.negSucc 72798331268313907984210015033239797759), (Int.negSucc 66395026512866963248255008212506378239), (Int.negSucc 59996207287956635255034535170476605439), (Int.negSucc 53603767513942610132193793022351114239), (Int.negSucc 47219583700548474237547435994948567039), (Int.negSucc 40845512672767399369807275513306152959), (Int.negSucc 34483389369930420491363600584692203519), (Int.negSucc 28135024717422076438387346506105487359), (Int.negSucc 21802203581219196731725358380288573439), (Int.negSucc 15486682806154486156871100394624778239), (Int.negSucc 9190189344345276172170460536986664959), (Int.negSucc 2914418476234783387743317624681922559), (Int.ofNat 3338967870988251781100988594693079040), (Int.ofNat 9568342707720353667137477263973416960), (Int.ofNat 15772115462455350670845793491170099200), (Int.ofNat 21948733360925005588857589554384732160), (Int.ofNat 28096682699875208134552037438972231680), (Int.ofNat 34214490015091307507249893726507499520), (Int.ofNat 40300723143930199772372502822518784000), (Int.ofNat 46353992182101555290199352536025006080), (Int.ofNat 52372950333410112381392252076063457280), (Int.ofNat 58356294656709680808331501250092728320), (Int.ofNat 64302766707879129592149769975087759360), (Int.ofNat 70211153080169351076226705931842355200), (Int.ofNat 76080285844209275047976200297292759040), (Int.ofNat 81909042889989465780223785437526753280), (Int.ofNat 87696348173399449615838024431105474560), (Int.ofNat 93441171869379691194546980318399692800), (Int.ofNat 99142530435938861900985133861825413120), (Int.ofNat 104799486590324474345802679751792394240), (Int.ofNat 110411149202756792889531306984582676480), (Int.ofNat 115976673109529323545771165320898150400), (Int.ofNat 121495258849597719461561193616480665600), (Int.ofNat 126966152329551782459894143777096335360), (Int.ofNat 132388644418129827075025037279216271360), (Int.ofNat 137762070477617427808015054884831232000), (Int.ofNat 143085809832516971746060438530844262400), (Int.ofNat 148359285182443615129498827041034731520), (Int.ofNat 153581961960922139821874534575851438080), (Int.ofNat 158753347645237004930390491559289159680), (Int.ofNat 163872991021328622393425830880770785280), (Int.ofNat 158115821614655512274101313712827662336), (Int.ofNat 147303710500652995819844922255253438464), (Int.ofNat 135391291601197331747849229905086644224), (Int.ofNat 122373100714565936471705986497656127488), (Int.ofNat 108244532512241447297379969750209134592), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 32), ([(Int.negSucc 19305277000956208253105065724253044735), (Int.negSucc 18489746498495890215095513923675226111), (Int.negSucc 17671797056478711329881861084655124479), (Int.negSucc 16851675564332159881784509891530981375), (Int.negSucc 16029630573813724082144520099078340607), (Int.negSucc 15205911967001297005891083138681012223), (Int.negSucc 14380770621968242690369827497643606015), (Int.negSucc 13554458076942664865579293885237035007), (Int.negSucc 12727226194516647026229119087093481471), (Int.negSucc 11899326826338548808074737140312834047), (Int.negSucc 11071011479754184695298719354198163455), (Int.negSucc 10242530987296369211729509566910562303), (Int.negSucc 9414135179839027178985463214417903615), (Int.negSucc 8586072564731781042849185671606697983), (Int.negSucc 7758590009498014255792104562967445503), (Int.negSucc 6931932432145808893905158498192195583), (Int.negSucc 6106342499174469914372623813589336063), (Int.negSucc 5282060331493178534716483635496615935), (Int.negSucc 4459323219800886330284308604525740031), (Int.negSucc 3638365349360821594218371009505918975), (Int.negSucc 2819417535485519961210987790995554303), (Int.negSucc 2002706969848979092630079353844137983), (Int.negSucc 1188456978458793120043422327962075135), (Int.negSucc 376886791604752012012417970178359295), (Int.ofNat 431788673599780920043549969837195264), (Int.ofNat 1237359018100370490852737482370318336), (Int.ofNat 2039618552358377274197594927236382720), (Int.ofNat 2838366474698676564593075753012166656), (Int.ofNat 3633407036031858135579042859647500288), (Int.ofNat 4424549690900935452805063916107333632), (Int.ofNat 5211609234885878569788734758610534400), (Int.ofNat 5994405928332656478466391743899107328), (Int.ofNat 6772765606240217775130517429706293248), (Int.ofNat 7546519774855094401792635154267635712), (Int.ofNat 8315505694690457525982009947561394176), (Int.ofNat 9079566450402710521434964406640312320), (Int.ofNat 9838551007692190189080505162886283264), (Int.ofNat 10592314257527804269252512071284686848), (Int.ofNat 11340717048028747523939881377381482496), (Int.ofNat 12083626204269810212123735866453524480), (Int.ofNat 12820914536559963718240497566736187392), (Int.ofNat 13552460837360794473176518634539843584), (Int.ofNat 14278149867544384953298192058147667968), (Int.ofNat 14997872332223841352685516059458928640), (Int.ofNat 15711524846689495574667338202438696960), (Int.ofNat 16419009893083751872399922594133835776), (Int.ofNat 17120235767964492163953966243303653376), (Int.ofNat 17815116521706495516522529655305011200), (Int.ofNat 18503571889790843141571590351581347840), (Int.ofNat 19185527216881793053723975704045944832), (Int.ofNat 19860913373907666874604079400540438528), (Int.ofNat 20529666668812033339266144052694745088), (Int.ofNat 21191728751491559037363766392466178048), (Int.ofNat 21847046513253668667872016313020841984), (Int.ofNat 22495571981476956478925521828066623488), (Int.ofNat 23137262209790834057643341642517708800), (Int.ofNat 23772079164424041913622838283033640960), (Int.ofNat 24399989606955224451270525667397074944), (Int.ofNat 25020964974048567318889825810140626944), (Int.ofNat 25634981254607582096980543296784826368), (Int.ofNat 26242018864680180604561448782350254080), (Int.ofNat 26842062520531466672030210583722721280), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 26), ([(Int.negSucc 79301107418804549933364205037530644479), (Int.negSucc 75951118088130142019909007486127964159), (Int.negSucc 72591192376556940669237199987172966399), (Int.negSucc 69222344442286811922704140141781319679), (Int.negSucc 65845595271945263874800695364749885439), (Int.negSucc 62461971316771512172085104748076728319), (Int.negSucc 59072503119297729693549294506611834879), (Int.negSucc 55678223933801790910917101883951677439), (Int.negSucc 52280168346965285655098589988215848959), (Int.negSucc 48879370900515803808819908283350384639), (Int.negSucc 45476864721874726839340699345831854079), (Int.negSucc 42073680166505375482068688624649502719), (Int.negSucc 38670843475314247208954275725972602879), (Int.negSucc 35269375452510771177108855042730885119), (Int.negSucc 31870290166320390396134593244398878719), (Int.negSucc 28474593676861628643443573154507653119), (Int.negSucc 25083282795634645927614940829995499519), (Int.negSucc 21697343877510783259799783205219860479), (Int.negSucc 18317751651586448324012555126974709759), (Int.negSucc 14945468090627649504767601207337287679), (Int.negSucc 11581441324510605967504500314572062719), (Int.negSucc 8226604598137395739499778205150085119), (Int.negSucc 4881875277247798560533170461584916479), (Int.negSucc 1548153903427373075630344958671585279), (Int.ofNat 1773676699156575620859461339992555520), (Int.ofNat 5082752265359561225236254898499092480), (Int.ofNat 8378227875515434343819001630136729600), (Int.ofNat 11659278688042893064034155646502830080), (Int.ofNat 14925100616081868780276727792103587840), (Int.ofNat 18174910947954517868387803034560757760), (Int.ofNat 21407948911587665479519233997012992000), (Int.ofNat 24623476182759855182614783346123735040), (Int.ofNat 27820777336488773101654078602755440640), (Int.ofNat 30999160243817010015376379604012892160), (Int.ofNat 34157956412832968117932976680657223680), (Int.ofNat 37296521275705913960487674275535257600), (Int.ofNat 40414234422419408927618996435964395520), (Int.ofNat 43510499782434733685460659759365488640), (Int.ofNat 46584745755652769309287586658024161280), (Int.ofNat 49636425293769105256713277235684966400), (Int.ofNat 52665015934280337654215540004681154560), (Int.ofNat 55670019787825789250844217876540293120), (Int.ofNat 58650963481738422725296182444414730240), (Int.ofNat 61607398060762871241752687563453235200), (Int.ofNat 64538898847130126586810718814522572800), (Int.ofNat 67445065262588964032152157296451911680), (Int.ofNat 70325520613009912141419030536446279680), (Int.ofNat 73179911839461886238260578186428416000), (Int.ofNat 76007909235966754941708223435191091200), (Int.ofNat 78809206137626689079688086874237173760), (Int.ofNat 81583518580013793740680770180129751040), (Int.ofNat 84330584932558948878942955345113251840), (Int.ofNat 87050165508060975670237092398120304640), (Int.ofNat 89742042149684591325776448482044805120), (Int.ofNat 92406017798252500915185427662336163840), (Int.ofNat 95041916041131665770797070689501184000), (Int.ofNat 97649580645382250753316916803980492800), (Int.ofNat 100228875076127174274248318589515857920), (Int.ofNat 93001819055700280664719694662509527040), (Int.ofNat 76642007767269633064115421686922215424), (Int.ofNat 59162938932424177083640730849179074560), (Int.ofNat 40563222807179884924157788176324231168), (Int.ofNat 20842216401147561621652980101088804864), (Int.ofNat 0)], 26), ([(Int.negSucc 717374433957966225610753322709870968831), (Int.negSucc 687069728537321454473929522342835257343), (Int.negSucc 656675136533060419575279830446123253759), (Int.negSucc 626199832232777432137687595323869888511), (Int.negSucc 595653051695417853665583812334160183295), (Int.negSucc 565044080413967664426847304244357234687), (Int.negSucc 534382240892106199204370972480941064191), (Int.negSucc 503676880164532611260143245871437316095), (Int.negSucc 472937357319149246358257599798694641663), (Int.negSucc 442173031037195147357560089341199384575), (Int.negSucc 411393247205799051102491628494989033471), (Int.negSucc 380607326636376258672830282899440795647), (Int.negSucc 349824552919198909954825392801963835391), (Int.negSucc 319054160463038294085496047120110583807), (Int.negSucc 288305322741543146457588063411841794047), (Int.negSucc 257587140785349043522678952413267755007), (Int.negSucc 226908631960151946669205726078087200767), (Int.negSucc 196278719038792505430770520905568223231), (Int.negSucc 165706219624915331851494219339880464383), (Int.negSucc 135199835925727365929847308690980339711), (Int.negSucc 104768144922753963692730498435564699647), (Int.negSucc 74419588944925498037303926860239863807), (Int.negSucc 44162466674942973322699463919384133631), (Int.negSucc 14004924600683084084827222919245463551), (Int.ofNat 16045051065455391398944183886091911168), (Int.ofNat 45979641999882832714876335924321452032), (Int.ofNat 75791204882260183085941444150181232640), (Int.ofNat 105472278022810949686105652717915471872), (Int.ofNat 135015587483315727886891808219994259456), (Int.ofNat 164414052689932339377293626079742787584), (Int.ofNat 193660791539079524196326634372779212800), (Int.ofNat 222749124995146246638930514802362023936), (Int.ofNat 251672581173836914838795939454151294976), (Int.ofNat 280424898931578524676324677866219372544), (Int.ofNat 309000030950467237677797242077668442112), (Int.ofNat 337392146334847613416458013229543587840), (Int.ofNat 365595632725714196611944751092536967168), (Int.ofNat 393605097944076919281630908995575218176), (Int.ofNat 421415371175669718336734556904281341952), (Int.ofNat 449021503706905888937476954848504053760), (Int.ofNat 476418769232506184255499551234750152704), (Int.ofNat 503602663740989361839966307418015531008), (Int.ofNat 530568905004021917412344334305896431616), (Int.ofNat 557313431678292586364860502919274823680), (Int.ofNat 583832402039718653591200113307963883520), (Int.ofNat 610122192373504932395869847044396941312), (Int.ofNat 636179395025626142659009214532405952512), (Int.ofNat 662000816151013979376283834965714534400), (Int.ofNat 687583473160305781632788619348494254080), (Int.ofNat 712924591898579183071666124000260521984), (Int.ofNat 738021603564119354112795046331952398336), (Int.ofNat 762872141391977636707256468391178797056), (Int.ofNat 787474037121509642236501242437567512576), (Int.ofNat 811825317260272212949072321297208311808), (Int.ofNat 835924199169657017740232329131622137856), (Int.ofNat 859769086984021212647707485232798105600), (Int.ofNat 883358567387454996829612796204831211520), (Int.ofNat 906691405256851644299556178456454627328), (Int.ofNat 929766539192943962106415665815201251328), (Int.ofNat 952583076955400395469499645836883132416), (Int.ofNat 975140290814360180261943927559380008960), (Int.ofNat 997437612833881793333412894136976015360), (Int.negSucc 35301000283770637859717371747226353663), (Int.negSucc 35301000283770637859717371747226353663)], 26), ([(Int.negSucc 717374433957966225610753322709870968831), (Int.negSucc 687069728537321454473929522342835257343), (Int.negSucc 656675136533060419575279830446123253759), (Int.negSucc 626199832232777432137687595323869888511), (Int.negSucc 595653051695417853665583812334160183295), (Int.negSucc 565044080413967664426847304244357234687), (Int.negSucc 534382240892106199204370972480941064191), (Int.negSucc 503676880164532611260143245871437316095), (Int.negSucc 472937357319149246358257599798694641663), (Int.negSucc 442173031037195147357560089341199384575), (Int.negSucc 411393247205799051102491628494989033471), (Int.negSucc 380607326636376258672830282899440795647), (Int.negSucc 349824552919198909954825392801963835391), (Int.negSucc 319054160463038294085496047120110583807), (Int.negSucc 288305322741543146457588063411841794047), (Int.negSucc 257587140785349043522678952413267755007), (Int.negSucc 226908631960151946669205726078087200767), (Int.negSucc 196278719038792505430770520905568223231), (Int.negSucc 165706219624915331851494219339880464383), (Int.negSucc 135199835925727365929847308690980339711), (Int.negSucc 104768144922753963692730498435564699647), (Int.negSucc 74419588944925498037303926860239863807), (Int.negSucc 44162466674942973322699463919384133631), (Int.negSucc 14004924600683084084827222919245463551), (Int.ofNat 16045051065455391398944183886091911168), (Int.ofNat 45979641999882832714876335924321452032), (Int.ofNat 75791204882260183085941444150181232640), (Int.ofNat 105472278022810949686105652717915471872), (Int.ofNat 135015587483315727886891808219994259456), (Int.ofNat 164414052689932339377293626079742787584), (Int.ofNat 193660791539079524196326634372779212800), (Int.ofNat 222749124995146246638930514802362023936), (Int.ofNat 251672581173836914838795939454151294976), (Int.ofNat 280424898931578524676324677866219372544), (Int.ofNat 309000030950467237677797242077668442112), (Int.ofNat 337392146334847613416458013229543587840), (Int.ofNat 365595632725714196611944751092536967168), (Int.ofNat 393605097944076919281630908995575218176), (Int.ofNat 421415371175669718336734556904281341952), (Int.ofNat 449021503706905888937476954848504053760), (Int.ofNat 476418769232506184255499551234750152704), (Int.ofNat 503602663740989361839966307418015531008), (Int.ofNat 530568905004021917412344334305896431616), (Int.ofNat 557313431678292586364860502919274823680), (Int.ofNat 583832402039718653591200113307963883520), (Int.ofNat 610122192373504932395869847044396941312), (Int.ofNat 636179395025626142659009214532405952512), (Int.ofNat 662000816151013979376283834965714534400), (Int.ofNat 687583473160305781632788619348494254080), (Int.ofNat 712924591898579183071666124000260521984), (Int.ofNat 738021603564119354112795046331952398336), (Int.ofNat 762872141391977636707256468391178797056), (Int.ofNat 787474037121509642236501242437567512576), (Int.ofNat 811825317260272212949072321297208311808), (Int.ofNat 835924199169657017740232329131622137856), (Int.ofNat 859769086984021212647707485232798105600), (Int.ofNat 883358567387454996829612796204831211520), (Int.ofNat 906691405256851644299556178456454627328), (Int.ofNat 929766539192943962106415665815201251328), (Int.ofNat 952583076955400395469499645836883132416), (Int.ofNat 975140290814360180261943927559380008960), (Int.ofNat 997437612833881793333412894136976015360), (Int.ofNat 1019474630105873801261385444478731419648), (Int.negSucc 26546175894992120618108818621737205759)], 24)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0 : bcellPreP profIvB 64 2 hd0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1 : bcellPreP profIvB 64 2 hd1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c40 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 40) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 10 40 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c50 : (match rot z0c z0s z0c z0s, zpow z0c z0s (13 + 2 * 50) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0, hd1] zc zs 1 50 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gm : ([hd0, hd1].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 51)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_cover : coverOK2 5188146770730811392 10376293541461622784 [hd0, hd1] = true := by decide +kernel

theorem lf_prec : ∀ cl ∈ [hd0, hd1], bcellPreP profIvB 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0
  · exact lf_pre1

set_option maxRecDepth 100000 in
theorem lf_cen : ∀ cl ∈ [hd0, hd1], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 51 := by
    have h1 := List.all_eq_true.1 lf_gm cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0, hd1] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 40) ∨ (40 ≤ g ∧ g < 50) ∨ (50 ≤ g ∧ g < 51) by omega) with h | h | h | h | h | h
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 0 lf_c0 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 10 lf_c10 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 20 lf_c20 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 30 lf_c30 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 10 40 lf_c40 g (by omega) (by omega)
    · exact range_sound z0c z0s base_cos base_sin [hd0, hd1] 1 50 lf_c50 g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ∈ [16 / 9, 32 / 9] (b = 1/a ∈ [9/32, 9/16]), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50 -/
theorem lf_main : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (16 / 9 : ℝ) ≤ a → a ≤ 32 / 9 → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 h2 z hz hzg ξ hξ
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h1
  have hp0 : vz 5188146770730811392 ≤ 1 / (32 / 9 : ℝ) := by norm_num [vz, D]
  have hp : vz 5188146770730811392 ≤ 1 / a := le_trans hp0 (one_div_le_one_div_of_le ha h2)
  have hq0 : 1 / (16 / 9 : ℝ) ≤ vz 10376293541461622784 := by norm_num [vz, D]
  have hq : 1 / a ≤ vz 10376293541461622784 := le_trans (one_div_le_one_div_of_le (by norm_num) h1) hq0
  exact hatleaf_sound [hd0, hd1] lf_prec lf_cen 5188146770730811392 10376293541461622784 lf_cover m hm a ha hp hq z hz hzg ξ (by linarith)


end WDG234HQ

/-! ## Leaf data and kernel checks: HAT form, b = 1/a ∈ [0, 9/32] (2 subcells, centres 0..31 shared by all subcells) -/

namespace WDG234HQ
open WDJ234

def z0cB : Iz := ⟨18446603336400153160, 18446603336400153243⟩
def z0sB : Iz := ⟨72057410785822201, 72057410786157746⟩
lemma base_sinB : z0sB.mem (Real.sin (1 / 256)) := by
  have h := sin_enc (1 / 256) (vz z0sB.lo) (vz z0sB.hi) (by norm_num) (by norm_num)
    (by simp only [z0sB, vz, D]; norm_num) (by simp only [z0sB, vz, D]; norm_num)
  exact h
lemma base_cosB : z0cB.mem (Real.cos (1 / 256)) := by
  have hs := sin_enc (1 / 512) (1 / 512 - (1 / 512) ^ 3 / 6 - (1 / 512) ^ 5 / 100)
    (1 / 512 - (1 / 512) ^ 3 / 6 + (1 / 512) ^ 5 / 100) (by norm_num) (by norm_num) le_rfl le_rfl
  rw [show (1 : ℝ) / 512 = 1 / 256 / 2 by norm_num] at hs
  have h := cos_enc (1 / 256) (vz z0cB.lo) (vz z0cB.hi) _ _ hs (by norm_num)
    (by simp only [z0cB, vz, D]; norm_num) (by simp only [z0cB, vz, D]; norm_num)
  exact h

-- subcell b ∈ [0, 9/64]
set_option maxRecDepth 100000 in
def hd0B : BCell2 := ⟨⟨(Int.ofNat 0), (Int.ofNat 2594073385365405696)⟩, [(Int.negSucc 18852987525109121023), (Int.negSucc 18015477172700971007), (Int.negSucc 17177934037025554431), (Int.negSucc 16340368267140923391), (Int.negSucc 15502790010712621055), (Int.negSucc 14665209413627805695), (Int.negSucc 13827636619441602559), (Int.negSucc 12990081768940896255), (Int.negSucc 12152554999674568703), (Int.negSucc 11315066445450182655), (Int.negSucc 10477626235864219647), (Int.negSucc 9640244495832317951), (Int.negSucc 8802931345119510527), (Int.negSucc 7965696897820131327), (Int.negSucc 7128551261971939327), (Int.negSucc 6291504539002470399), (Int.negSucc 5454566823292829695), (Int.negSucc 4617748201674375167), (Int.negSucc 3781058753042841599), (Int.negSucc 2944508547754360831), (Int.negSucc 2108107647306694655), (Int.negSucc 1271866103735255039), (Int.negSucc 435793959277559807), (Int.ofNat 400098754213969920), (Int.ofNat 1235802015657885696), (Int.ofNat 2071305815179919360), (Int.ofNat 2906600154683408384), (Int.ofNat 3741675048184840192), (Int.ofNat 4576520522367500288), (Int.ofNat 5411126616933793792), (Int.ofNat 6245483385175670784), (Int.ofNat 7079580894326947840), (Int.ofNat 7913409226066624512), (Int.ofNat 8746958476921536512), (Int.ofNat 9580218758752894976), (Int.ofNat 10413180199209271296), (Int.ofNat 11245832942095695872), (Int.ofNat 12078167147893751808), (Int.ofNat 12910172994097119232), (Int.ofNat 13741840675798777856), (Int.ofNat 14573160405959442432), (Int.ofNat 15404122415910879232), (Int.ofNat 16234716955808890880), (Int.ofNat 17064934295002415104), (Int.ofNat 17894764722469732352), (Int.ofNat 18724198547271450624), (Int.ofNat 19553226098902827008), (Int.ofNat 20381837727746752512), (Int.ofNat 21210023805509959680), (Int.ofNat 22037774725541789696), (Int.ofNat 22865080903337508864), (Int.ofNat 23691932776873852928), (Int.ofNat 24518320807011680256), (Int.ofNat 25344235477932179456), (Int.ofNat 26169667297472413696), (Int.ofNat 26994606797595082752), (Int.ofNat 27819044534640181248), (Int.ofNat 28642971089861869568), (Int.ofNat 29466377069680132096), (Int.ofNat 30289253106150539264), (Int.ofNat 31111589857249460224), (Int.ofNat 31933378007327047680), (Int.ofNat 32754608267392450560), (Int.ofNat 33575271375550021632)], [(Int.negSucc 19167203983852830719), (Int.negSucc 18314878681564053503), (Int.negSucc 17438072247871864831), (Int.negSucc 16538831815738130431), (Int.negSucc 15619205308398698495), (Int.negSucc 14681241292277547007), (Int.negSucc 13726988830035148799), (Int.negSucc 12758497333365178367), (Int.negSucc 11777816415875104767), (Int.negSucc 10786995746101002239), (Int.negSucc 9788084900404920319), (Int.negSucc 8783133216023248895), (Int.negSucc 7774189644182192127), (Int.negSucc 6763302603347460095), (Int.negSucc 5752519832574623743), (Int.negSucc 4743888245094350847), (Int.negSucc 3739453781947973631), (Int.negSucc 2741261265908269055), (Int.negSucc 1751354255668674559), (Int.negSucc 771774900183498751), (Int.ofNat 195436206673100800), (Int.ofNat 1148240171196481536), (Int.ofNat 2084599944555003904), (Int.ofNat 3002480467174752256), (Int.ofNat 3899848812889374720), (Int.ofNat 4774674332569829376), (Int.ofNat 5624928797334700032), (Int.ofNat 6448586541559185408), (Int.ofNat 7243624605129113600), (Int.ofNat 8008022875510407168), (Int.ofNat 8739764229181014016), (Int.ofNat 9436834672542744576), (Int.ofNat 10097223482447233024), (Int.ofNat 10718923346034032640), (Int.ofNat 11299930500098949120), (Int.ofNat 11838244869740953600), (Int.ofNat 12331870206606442496), (Int.ofNat 12778814226344968192), (Int.ofNat 13167563886011875328), (Int.ofNat 13478672865838497792), (Int.ofNat 13735172624818896896), (Int.ofNat 13935050142164975616), (Int.ofNat 14076297168277209088), (Int.ofNat 14156910360656871424), (Int.ofNat 14174891418895515648), (Int.ofNat 14128247218909478912), (Int.ofNat 14014989946419412992), (Int.ofNat 13833137229540622336), (Int.ofNat 13580712270467432448), (Int.ofNat 13255743976402583552), (Int.ofNat 12856267089530322944), (Int.ofNat 12380322316083527680), (Int.ofNat 11825956454521634816), (Int.ofNat 11191222522752270336), (Int.ofNat 10474179884379799552), (Int.ofNat 9672894373997576192), (Int.ofNat 8785438421557444608), (Int.ofNat 7809891175598391296), (Int.ofNat 6744338625602781184), (Int.ofNat 5586873723178188800), (Int.ofNat 4335596502366814208), (Int.ofNat 2988614198696607744), (Int.ofNat 1544041367326425088), (Int.ofNat 0)], [((Int.ofNat 9175966665467232256), (Int.ofNat 9377094904150228992)), ((Int.ofNat 9169211306794811392), (Int.ofNat 9374805574341885952)), ((Int.ofNat 9157952484373692416), (Int.ofNat 9367937584900079616)), ((Int.ofNat 9142190361295192064), (Int.ofNat 9356490935841587200)), ((Int.ofNat 9121925165796556800), (Int.ofNat 9340465627183185920)), ((Int.ofNat 9097157191361626112), (Int.ofNat 9319861658874544128)), ((Int.ofNat 9067886796620169216), (Int.ofNat 9294679030965993472)), ((Int.ofNat 9034114405314330624), (Int.ofNat 9264917743423979520)), ((Int.ofNat 8995840506365739008), (Int.ofNat 9230577796265279488)), ((Int.ofNat 8953065653724512256), (Int.ofNat 9191659189489893376)), ((Int.ofNat 8905790466386034688), (Int.ofNat 9148161923081043968)), ((Int.ofNat 8854015628357402624), (Int.ofNat 9100085997072285696)), ((Int.ofNat 8797741888590315520), (Int.ofNat 9047431411413286912)), ((Int.ofNat 8736970060897189888), (Int.ofNat 8990198166154379264)), ((Int.ofNat 8671701023934382080), (Int.ofNat 8928386261278785536)), ((Int.ofNat 8601935721151856640), (Int.ofNat 8861995696769728512)), ((Int.ofNat 8527675160642191360), (Int.ofNat 8791026472643985408)), ((Int.ofNat 8448920415207686144), (Int.ofNat 8715478588884779008)), ((Int.ofNat 8365672622108704768), (Int.ofNat 8635352045508886528)), ((Int.ofNat 8277932983130783744), (Int.ofNat 8550646842533085184)), ((Int.ofNat 8185702764416860160), (Int.ofNat 8461362979907043328)), ((Int.ofNat 8088983296416940032), (Int.ofNat 8367500457681092608)), ((Int.ofNat 7987775973770657792), (Int.ofNat 8269059275821678592)), ((Int.ofNat 7882082255189835776), (Int.ofNat 8166039434345578496)), ((Int.ofNat 7771903663408152576), (Int.ofNat 8058440933252792320)), ((Int.ofNat 7657241785013370880), (Int.ofNat 7946263772526542848)), ((Int.ofNat 7538098270363451392), (Int.ofNat 7829507952200384512)), ((Int.ofNat 7414474833469112320), (Int.ofNat 7708173472223985664)), ((Int.ofNat 7286373251876388864), (Int.ofNat 7582260332647677952)), ((Int.ofNat 7153795366498861056), (Int.ofNat 7451768533454684160)), ((Int.ofNat 7016743081550544896), (Int.ofNat 7316698074628227072)), ((Int.ofNat 6875218364361342976), (Int.ofNat 7177048956185083904)), ((Int.ofNat 6729223245226049536), (Int.ofNat 7032821178108477440)), ((Int.ofNat 6578759817320464384), (Int.ofNat 6884014740415184896)), ((Int.ofNat 6423830236516843520), (Int.ofNat 6730629643121983488)), ((Int.ofNat 6264436721182572544), (Int.ofNat 6572665886178541568)), ((Int.ofNat 6100581552146612224), (Int.ofNat 6410123469635190784)), ((Int.ofNat 5932267072380731392), (Int.ofNat 6243002393458376704)), ((Int.ofNat 5759495686982729728), (Int.ofNat 6071302657664876544)), ((Int.ofNat 5582269862874447872), (Int.ofNat 5895024262254690304)), ((Int.ofNat 5400592128734658560), (Int.ofNat 5714167207211040768)), ((Int.ofNat 5214465074780962816), (Int.ofNat 5528731492567482368)), ((Int.ofNat 5023891352534908928), (Int.ofNat 5338717118273683456)), ((Int.ofNat 4828873674721329152), (Int.ofNat 5144124084379975680)), ((Int.ofNat 4629414815033458688), (Int.ofNat 4944952390869581824)), ((Int.ofNat 4425517607948386304), (Int.ofNat 4741202037725724672)), ((Int.ofNat 4217184948475396096), (Int.ofNat 4532873024965181440)), ((Int.ofNat 4004419792072081408), (Int.ofNat 4319965352571174912)), ((Int.ofNat 3787225154325577728), (Int.ofNat 4102479020560482304)), ((Int.ofNat 3565604110784790528), (Int.ofNat 3880414028949880832)), ((Int.ofNat 3339559796759068672), (Int.ofNat 3653770377689038848)), ((Int.ofNat 3109095407049768960), (Int.ofNat 3422548066828288000)), ((Int.ofNat 2874214195816038400), (Int.ofNat 3186747096334073856)), ((Int.ofNat 2634919476256047104), (Int.ofNat 2946367466223173632)), ((Int.ofNat 2391214620422438912), (Int.ofNat 2701409176495587328)), ((Int.ofNat 2143103059004227584), (Int.ofNat 2451872227134537728)), ((Int.ofNat 1890588281041584128), (Int.ofNat 2197756618173579264)), ((Int.ofNat 1633673833741287424), (Int.ofNat 1939062349562380288)), ((Int.ofNat 1372363322191511552), (Int.ofNat 1675789421351272448)), ((Int.ofNat 1106660409126944768), (Int.ofNat 1407937833523478528)), ((Int.ofNat 836568814693908480), (Int.ofNat 1135507586062221312)), ((Int.ofNat 562092316131590144), (Int.ofNat 858498678984278016)), ((Int.ofNat 283234747637825536), (Int.ofNat 576911112272871424)), ((Int.ofNat 0), (Int.ofNat 290744885944778752))], [(Int.ofNat 1172516761476530176), (Int.ofNat 888700500482981888)], [(0, 8, 25), (8, 8, 26), (16, 8, 27), (24, 8, 27), (32, 8, 27), (40, 8, 26), (48, 8, 25), (56, 6, 20)], [21, 19], [([(Int.negSucc 353572506498719313349376736503550443519), (Int.negSucc 337849879779851110110114605363273662463), (Int.negSucc 321675655895349321796555374988479168511), (Int.negSucc 305087597783046340508206134216844378111), (Int.negSucc 288123482958756460969212089098133569535), (Int.negSucc 270821100803020799424624345384042364927), (Int.negSucc 253218249850328092615238451567840460799), (Int.negSucc 235352735073693221605112765893142642687), (Int.negSucc 217262365170783160658193548706303705087), (Int.negSucc 198984949852518806193510815358611619839), (Int.negSucc 180558297129510410671624773627407237119), (Int.negSucc 162020210601278381569464366755727015935), (Int.negSucc 143408486746712020394451196766844878847), (Int.negSucc 124760912217004141777194208328612315135), (Int.negSucc 106115261130442602623112443030147170303), (Int.negSucc 87509292371534621401556624620669370367), (Int.negSucc 68980746891059552464394779454510989311), (Int.negSucc 50567345011382905531560723104447594495), (Int.negSucc 32306783736722125333744068074626088959), (Int.negSucc 14236734066197736343472337132015583231), (Int.ofNat 3605161687235297307201367056370892800), (Int.ofNat 21181292573213936761690516255382962176), (Int.ofNat 38454081673275278147976374412969508864), (Int.ofNat 55385988764284547101103659105644445696), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 25), ([(Int.negSucc 353572506499417152220310759274883055615), (Int.negSucc 337865678383938100262044840047906127871), (Int.negSucc 322158235444842194994213308497120985087), (Int.negSucc 306450368019490520885317924022258761727), (Int.negSucc 290742266419128785658395449773841711103), (Int.negSucc 275034120921650529144683978993763876863), (Int.negSucc 259326121761213901204100707590906839039), (Int.negSucc 243618459120060941298951694352230907903), (Int.negSucc 217262365170783160658193548706303705087), (Int.negSucc 198984949852518806193510815358611619839), (Int.negSucc 180558297129510410671624773627407237119), (Int.negSucc 162020210601278381569464366755727015935), (Int.negSucc 143408486746712020394451196766844878847), (Int.negSucc 124760912217004141777194208328612315135), (Int.negSucc 106115261130442602623112443030147170303), (Int.negSucc 87509292371534621401556624620669370367), (Int.negSucc 68980746891059552464394779454510989311), (Int.negSucc 50567345011382905531560723104447594495), (Int.negSucc 32306783736722125333744068074626088959), (Int.negSucc 14236734066197736343472337132015583231), (Int.ofNat 3605161687235297307201367056370892800), (Int.ofNat 21181292573213936761690516255382962176), (Int.ofNat 38454081673275278147976374412969508864), (Int.ofNat 55385988764284547101103659105644445696), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 25), ([(Int.negSucc 324344373685332967797565370112115998719), (Int.negSucc 309935953250904676793087291900024586239), (Int.negSucc 295526968817360873206910003524361256959), (Int.negSucc 281117594987791545775959857329613045759), (Int.negSucc 266708006341330138657591048030314823679), (Int.negSucc 252298377426514990883439111199134842879), (Int.negSucc 237888882751764445141036812401953996799), (Int.negSucc 223479696777872388025996362880049479679), (Int.negSucc 217262365170783160658193548706303705087), (Int.negSucc 198984949852518806193510815358611619839), (Int.negSucc 180558297129510410671624773627407237119), (Int.negSucc 165849526978675173110907906399204802559), (Int.negSucc 151444499176861760402118599910453411839), (Int.negSucc 137040825378455037338791511911657635839), (Int.negSucc 122638679480837143295757507937267875839), (Int.negSucc 108238235267668789161685645013286911999), (Int.negSucc 68980746891059552464394779454510989311), (Int.negSucc 50567345011382905531560723104447594495), (Int.negSucc 32306783736722125333744068074626088959), (Int.negSucc 14236734066197736343472337132015583231), (Int.ofNat 3605161687235297307201367056370892800), (Int.ofNat 21181292573213936761690516255382962176), (Int.ofNat 38454081673275278147976374412969508864), (Int.ofNat 55385988764284547101103659105644445696), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 26), ([(Int.negSucc 348047936085077111758285035746753511423), (Int.negSucc 332586527158915153789068679068210167807), (Int.negSucc 317124513015755356341697007989274181631), (Int.negSucc 301662081018937536785541590826553966591), (Int.negSucc 286199418506094188506178062409747398655), (Int.negSucc 270736712782026764620719781067196727295), (Int.negSucc 255274151108484693743296553866032578559), (Int.negSucc 239811920696112483315431814074105593855), (Int.negSucc 224350208695777369346448812272835887103), (Int.negSucc 208889202189277512563905821120980320255), (Int.negSucc 193429088180669648154002326467481960447), (Int.negSucc 177970053587596735501985218464319537151), (Int.negSucc 162512285232615607932554982679356899327), (Int.negSucc 147055969833595442065315411685569200127), (Int.negSucc 131601293996594041530107262046597808127), (Int.negSucc 116148444205636852732486979556894310399), (Int.negSucc 68980746891059552464394779454510989311), (Int.negSucc 50567345011382905531560723104447594495), (Int.negSucc 32306783736722125333744068074626088959), (Int.negSucc 14236734066197736343472337132015583231), (Int.ofNat 3605161687235297307201367056370892800), (Int.ofNat 21181292573213936761690516255382962176), (Int.ofNat 38454081673275278147976374412969508864), (Int.ofNat 55385988764284547101103659105644445696), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 26), ([(Int.negSucc 297201596857955882557330477188537909247), (Int.negSucc 283998945883447752185032475774514364415), (Int.negSucc 270795778108121244015998726034857918463), (Int.negSucc 257592253523397116685032162906953744383), (Int.negSucc 244388532098744389003771280022319398911), (Int.negSucc 231184773775597327720536127898954760191), (Int.negSucc 217981138458627647349672572217322373119), (Int.negSucc 204777786008868061552247770037786509311), (Int.negSucc 191574876236306876930645298034778308607), (Int.negSucc 178372568891953629237059932747687002111), (Int.negSucc 165171023660433677168092778815025053695), (Int.negSucc 151970400152582796159346397208593301503), (Int.negSucc 138770857898041772180019933467646099455), (Int.negSucc 125572556337057559148353723958145581055), (Int.negSucc 112375654814400266691475294065111597055), (Int.negSucc 99180312570635359974743616468602060799), (Int.negSucc 85986688735247211082444587361152008191), (Int.negSucc 72794942318704735226285806698664820735), (Int.negSucc 59605232206378378505242576392762163199), (Int.negSucc 46417717149018881355751636611853451263), (Int.negSucc 33232555757732181483757859940033626111), (Int.negSucc 20049906494458177314907987678152622079), (Int.negSucc 6869927666681152133547150011076182015), (Int.ofNat 6307222581826983674037223699607715840), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 331474224843322192948024109750324035583), (Int.negSucc 316749073485055312577618090105166102527), (Int.negSucc 302023345729647632023239825362635456511), (Int.negSucc 287297220018375168037962067136187727871), (Int.negSucc 272570874768030771675975372146995101695), (Int.negSucc 257844488364139636592897855446566567935), (Int.negSucc 243118239151225028346219618953550888959), (Int.negSucc 228392305425138858995652907270611664895), (Int.negSucc 213666865424802305903509198564138942463), (Int.negSucc 198942097323356474735103230506797367295), (Int.negSucc 184218179219903018259130091157237792767), (Int.negSucc 169495289131244755148042309839808888831), (Int.negSucc 154773604983626288778426948024268750847), (Int.negSucc 140053304603589692331423092799751323647), (Int.negSucc 125334565711190017093031610097386651647), (Int.negSucc 110617565910261021754559573227103846399), (Int.negSucc 95902482680745747012970418694506151935), (Int.negSucc 81189493369847178571287972143419097087), (Int.negSucc 66478775185243755438906201578510745599), (Int.negSucc 51770505184470165532074048496349478911), (Int.negSucc 37064860269312765574151310982351159295), (Int.negSucc 22362017175190376696093474841836912639), (Int.negSucc 7662152465254726436721064228398563327), (Int.ofNat 7034557479933777756808994756461854720), (Int.ofNat 71939512977530303148177372021805547520), (Int.ofNat 88077195448225608788897932314585071616), (Int.ofNat 103761621957272073330562683236580851712), (Int.ofNat 118955425569310076605211257949890019328), (Int.ofNat 133621289256842167244810417243527577600), (Int.ofNat 147721948520952125848404091494872383488), (Int.ofNat 161220194000263597776052310019571449856), (Int.ofNat 174078874070304690638308433290976034816), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 259236812111411069173834178503112654847), (Int.negSucc 247720679000972562980954051468240879615), (Int.negSucc 236204095106291747149276994549017739263), (Int.negSucc 224687199981349223158360469915706589183), (Int.negSucc 213170133160977986579116485514270605311), (Int.negSucc 201653034155557463990692975221084782591), (Int.negSucc 190136042443400609426434039934479237119), (Int.negSucc 178619297464755859149484986010500595711), (Int.negSucc 167102938615347698334213135886039646207), (Int.negSucc 155587105239455839653444410889325248511), (Int.negSucc 144071936623455789959884141863051984895), (Int.negSucc 132557571989359416967537879787507810303), (Int.negSucc 121044150488355515933132206403701702655), (Int.negSucc 109531811193658294196259203117540704255), (Int.negSucc 98020693095201408096257831154541920255), (Int.negSucc 86510935092025059418174172651375820799), (Int.negSucc 75002675986277950168366469091627630591), (Int.negSucc 63496054476296461161741704116291239935), (Int.negSucc 51991209151298688938636983678481203199), (Int.negSucc 40488278483079460069503435416025432063), (Int.negSucc 28987400821627144260156044431444672511), (Int.negSucc 17488714386818668656457552664545198079), (Int.negSucc 5992357263805636902476180766081417215), (Int.ofNat 5501532605059962507738358623334563840), (Int.ofNat 16992817425531719313273480718520942592), (Int.ofNat 28481359557466846710748690153964830720), (Int.ofNat 39967021522669778955447453798595821568), (Int.ofNat 51449666009506052303159478882123382784), (Int.ofNat 62929155880515208564220471903493554176), (Int.ofNat 74405354177255370092446530663543209984), (Int.ofNat 85878124128146837386266017079773626368), (Int.ofNat 97347329153316664077653949219004743680), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 303851372772887193213711736697635471359), (Int.negSucc 290353317361149578420215179182730117119), (Int.negSucc 276854733585366230399750041720303124479), (Int.negSucc 263355785016706831090829877054411898879), (Int.negSucc 249856635203898160541337907156054179839), (Int.negSucc 236357447667004979517147533972802109439), (Int.negSucc 222858385888506948027534376591320678399), (Int.negSucc 209359613306268318708834239910867107839), (Int.negSucc 195861293305966837391459388599367106559), (Int.negSucc 182363589212981850850273126332068003839), (Int.negSucc 168866664284823207371606069747615006719), (Int.negSucc 155370681703560157320272422404127457279), (Int.negSucc 141875804568250253706586248735275089919), (Int.negSucc 128382195886557063528415205930219601919), (Int.negSucc 114890018568531050379801054683248721919), (Int.negSucc 101399435417686492976371696356294655999), (Int.negSucc 87910609123971178538999141652433469439), (Int.negSucc 74423702255654510544174089854538219519), (Int.negSucc 60938877253108391332626439574913023999), (Int.negSucc 47456296419072951409774783841676820479), (Int.negSucc 33976121913519017687630310283243683839), (Int.negSucc 20498515743913842785246296214706585599), (Int.negSucc 7023639759813176862301161463606149119), (Int.ofNat 6448344356602606672131189184974028800), (Int.ofNat 19917275096747628550960855238773309440), (Int.ofNat 33382991132660810265423971824854630400), (Int.ofNat 46845331326199351947991519885797621760), (Int.ofNat 60304134734446660538786273353929850880), (Int.ofNat 73759240618635431260170761988808376320), (Int.ofNat 87210488449825972191485065910162554880), (Int.ofNat 100657717918099682151955625794087157760), (Int.ofNat 114100768938237375275433037405985177600), (Int.ofNat 186260897435754416559805448578907766784), (Int.ofNat 197729235710000249040167117770708746240), (Int.ofNat 208446925986030099539921463267997777920), (Int.ofNat 218377073394016438644096415928261017600), (Int.ofNat 227482853651472776990103181357047873536), (Int.ofNat 235727515598864350734016387970102198272), (Int.ofNat 242898681079481475048501896878172930048), (Int.ofNat 248637628809376047433290644119326031872), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 210484928173129138751519992270454521855), (Int.negSucc 201134510572942390545654202972558589951), (Int.negSucc 191783726962665904987254987333365137407), (Int.negSucc 182432690651861483633820239776498843647), (Int.negSucc 173081514934544206797731845915923185663), (Int.negSucc 163730313084874305972307872885793357823), (Int.negSucc 154379198350975937312660059813723504639), (Int.negSucc 145028283950067124378187598193663934463), (Int.negSucc 135677683063215081086031972287461195775), (Int.negSucc 126327508829716914875492859555101016063), (Int.negSucc 116977874341854949661482971056268378111), (Int.negSucc 107628892639652048787982891851907596287), (Int.negSucc 98280676705626937981495921405782392831), (Int.negSucc 88933339458987598620944504029060268031), (Int.negSucc 79586993751323140163722419210165420031), (Int.negSucc 70241752360422573626552272088045977599), (Int.negSucc 60897727985404754327979273825051213823), (Int.negSucc 51555033241099085052787142037174484991), (Int.negSucc 42213780653737388478050291123906150399), (Int.negSucc 32874082654210750970432912784525099007), (Int.negSucc 23536051574510634590319046290585944063), (Int.negSucc 14199799640985720889111659002210549759), (Int.negSucc 4865438970595713018843246654916657151), (Int.ofNat 4466918435644510576005616138432020480), (Int.ofNat 13797160696973023732454085557772877824), (Int.ofNat 23125176057750909826527268202967203840), (Int.ofNat 32450852893830798186918200606191517696), (Int.ofNat 41774079716303061985377248945108942848), (Int.ofNat 51094745177677044755854618569601974272), (Int.ofNat 60412738075814568179409223700602421248), (Int.ofNat 69727947360298468497870666942482743296), (Int.ofNat 79040262136366104298748108981885992960), (Int.ofNat 88349571670528653350814368157482876928), (Int.ofNat 97655765395066550072573200115777404928), (Int.ofNat 106958732913461472473323927395205382144), (Int.ofNat 116258364005453709305187129038915764224), (Int.ofNat 125554548631162977742532980279259168768), (Int.ofNat 134847176936895030112084822093203505152), (Int.ofNat 144136139258887851783308560915505348608), (Int.ofNat 153421326129867507476594118136759844864), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 265179379874404713843256038882667397119), (Int.negSucc 253399258787802450420598893288924119039), (Int.negSucc 241618676583487547290773516510728028159), (Int.negSucc 229837776014480817720019758529600552959), (Int.negSucc 218056699814216542415490403351689953279), (Int.negSucc 206275590691114876165504150725438996479), (Int.negSucc 194494591320794431279908589910412492799), (Int.negSucc 182713844339936737270366179010312929279), (Int.negSucc 170933492339678735890662222716228075519), (Int.negSucc 159153677858533311537034848460110561279), (Int.negSucc 147374543375781786288482984158025482239), (Int.negSucc 135596231304866414947074335953398005759), (Int.negSucc 123818883986782880078253365960260976639), (Int.negSucc 112042643682764840091182267621850480639), (Int.negSucc 100267652568856335878993947428273520639), (Int.negSucc 88494052728124374259154998685335551999), (Int.negSucc 76721986144523387653751680847556116479), (Int.negSucc 64951594695815764489819895671648419839), (Int.negSucc 53183020148144255839598168934187007999), (Int.negSucc 41416404147536611900923621815783260159), (Int.negSucc 29651888215421917917440955798289121279), (Int.negSucc 17889613740135230658998424048972595199), (Int.negSucc 6129721972197932021867815522837463039), (Int.ofNat 5627645983941652170870572858317209600), (Int.ofNat 17382349175335845529074954488229396480), (Int.ofNat 29134246806673161415256073743158476800), (Int.ofNat 40883198248301701824203233007941713920), (Int.ofNat 52629063040948803782764308573674536960), (Int.ofNat 64371700903508455909482776868883005440), (Int.ofNat 76110971737996927134366731152088104960), (Int.ofNat 87846735637576165578514908537862225920), (Int.ofNat 99578852891509427273885706689393459200), (Int.ofNat 111307183992240745762967207665006018560), (Int.ofNat 123031589641058507778513196995376578560), (Int.ofNat 134751930754938940523224186735170682880), (Int.ofNat 146468068472917634309450436924911124480), (Int.ofNat 158179864161281153598949973078426255360), (Int.ofNat 169887179420882488922547610824254423040), (Int.ofNat 181589876091860703279914971803324252160), (Int.ofNat 193287816261900313339185511489895137280), (Int.ofNat 253369214218255652946665307407894183936), (Int.ofNat 257056303626827208680051712154933395456), (Int.ofNat 259661851368692149768093053068360286208), (Int.ofNat 261148902297484493951366295892403421184), (Int.ofNat 261480594276987230598924600367191687168), (Int.ofNat 260620160657321884288879215095727521792), (Int.ofNat 258530932737211252947020844318244995072), (Int.ofNat 255176342209839440464909726044154494976), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 27), ([(Int.negSucc 150990552770470022148090415610104643583), (Int.negSucc 144283066707973102724907070978447638527), (Int.negSucc 137575318089547601298388088478878400511), (Int.negSucc 130867388197371387272029224713030991871), (Int.negSucc 124159358302469949425485682322173853695), (Int.negSucc 117451309661625977187483763709036199935), (Int.negSucc 110743323512945281592607156812602408959), (Int.negSucc 104035481072363278459370978445828816895), (Int.negSucc 97327863529882739505070744043954110463), (Int.negSucc 90620552045542811397406263823403319295), (Int.negSucc 83913627745656766869330612530098208767), (Int.negSucc 77207171719049755833899099187767672831), (Int.negSucc 70501265013296556499118236846258126847), (Int.negSucc 63795988630556228387957101945734299647), (Int.negSucc 57091423524481693611258988038505627647), (Int.negSucc 50387650595785657824527691563820646399), (Int.negSucc 43684750688747093406001555185583783935), (Int.negSucc 36982804587180258508277363951259353087), (Int.negSucc 30281893011344278331221999013697945599), (Int.negSucc 23582096613105967983921113021821222911), (Int.negSucc 16883495973386877884040931021261111295), (Int.negSucc 10186171597326116619776925845044592639), (Int.negSucc 3490203911593030317603082219529699327), (Int.ofNat 3204326740315608464166891050206494720), (Int.ofNat 9897340101166019462467907358541479936), (Int.ofNat 16588756003480931531409458961590517760), (Int.ofNat 23278494374108027717101867997115449344), (Int.ofNat 29966475236907265889907022378588700672), (Int.ofNat 36652618717184957787652090020398891008), (Int.ofNat 43336845044515455679492791526618038272), (Int.ofNat 50019074557309597440739651210910367744), (Int.ofNat 56699227705636393216721269785299517440), (Int.ofNat 63377225055254006371160428201264545792), (Int.ofNat 70052987290834538244874970722616737792), (Int.ofNat 76726435219860643072541371971892412416), (Int.ofNat 83397489776253410836233230387339329536), (Int.ofNat 90066072023328419960897077706387095552), (Int.ofNat 96732103157961084294341019601446371328), (Int.ofNat 103395504513273973739485471573972877312), (Int.ofNat 110056197563339625360801946769079402496), (Int.ofNat 116714103925330399890113644690787008512), (Int.ofNat 123369145363549462674971555043121037312), (Int.ofNat 130021243793058666532192951187097518080), (Int.ofNat 136670321282634604443337199624193572864), (Int.ofNat 143316300058262126376631716658630623232), (Int.ofNat 149959102506762222140510461854360797184), (Int.ofNat 156598651178613708047477210723834134528), (Int.ofNat 163234868791581109767644048184984993792), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 26), ([(Int.negSucc 215458246147874754836657016305419812863), (Int.negSucc 205886897765013928578769232423748108287), (Int.negSucc 196315174724011582696310249733910167551), (Int.negSucc 186743193011697127925531711561753690111), (Int.negSucc 177171068598985917298432860733902422015), (Int.negSucc 167598917436469326537967705704477229055), (Int.negSucc 158026855448087478103342258910826332159), (Int.negSucc 148454998526144114680248724568949129215), (Int.negSucc 138883462525938001401117700914721849343), (Int.negSucc 129312363260010856795388396890925039615), (Int.negSucc 119741816492778755009760834388469219327), (Int.negSucc 110171937935163528028448050487620534271), (Int.negSucc 100602843239224167893428299699226411007), (Int.negSucc 91034647992213022019724277874643959807), (Int.negSucc 81467467712165873590610288332461047807), (Int.negSucc 71901417841574665602909480214226534399), (Int.negSucc 62336613742402374357228036279874093055), (Int.negSucc 52773170690330940408225389594749698047), (Int.negSucc 43211203870351348959821389656332697599), (Int.negSucc 33650828369861147005520562418668797951), (Int.negSucc 24092159175021466263583247527487471615), (Int.negSucc 14535311163854540317349858344634941439), (Int.negSucc 4980399102408991915421026406092505087), (Int.ofNat 4572462361950914253027145776491397120), (Int.ofNat 14123158704955191163035918589080109056), (Int.ofNat 23671575530413255963629727519824936960), (Int.ofNat 33217598576732941567509937580433997824), (Int.ofNat 42761113720755209350874698848153894912), (Int.ofNat 52302006984081425108121708110039482368), (Int.ofNat 61840164537099807386659057182034624512), (Int.ofNat 71375472705504439076598987330341044224), (Int.ofNat 80907817974321715745568737590499082240), (Int.ofNat 90437086993662414688440328080360210432), (Int.ofNat 99963166583323350167114386650465042432), (Int.ofNat 109485943738347706825258939419916763136), (Int.ofNat 119005305634201901833066215758056390656), (Int.ofNat 128521139630993768857054489380642619392), (Int.ofNat 138033333279416362744788854439923417088), (Int.ofNat 147541774324582672224701081066617700352), (Int.ofNat 157046350712736367130774362568383266816), (Int.ofNat 166546950594319568562399199863402135552), (Int.ofNat 176043462329724917934103184793353060352), (Int.ofNat 185535774494472439120307805105086791680), (Int.ofNat 195023775883427722425130285546805919744), (Int.ofNat 204507355515787051092149400072641052672), (Int.ofNat 213986402640254263449162276824326078464), (Int.ofNat 223460806739067201242995246450278924288), (Int.ofNat 232930457533174571784260647087276818432), (Int.ofNat 250519923591999698787613076472849235968), (Int.ofNat 244525316639315444559482006321896620032), (Int.ofNat 237156268743820630210111768237917077504), (Int.ofNat 228376637314827924509949370496324730880), (Int.ofNat 218150392143394187605369902058654662656), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 26), ([(Int.negSucc 80807790472859798327497926668590252031), (Int.negSucc 77218048476472568405125578667635769343), (Int.negSucc 73628165964244612246956384259015704575), (Int.negSucc 70038186437130644769840257642954489855), (Int.negSucc 66448153390116800604052117618748817407), (Int.negSucc 62858110310566690158457852714631036927), (Int.negSucc 59268100675848349627056792895834030079), (Int.negSucc 55678167951464565236560626667915051007), (Int.negSucc 52088355589039376282247619495719862271), (Int.negSucc 48498707024160756952092133537987166207), (Int.negSucc 44909265674367119362618846066312740863), (Int.negSucc 41320074937133816594756967884113575935), (Int.negSucc 37731178187859645729694461745592008703), (Int.negSucc 34142618777637619067145212748160303103), (Int.negSucc 30554440031601020190514993462304047103), (Int.negSucc 26966685246550353973443935639647027199), (Int.negSucc 23379397689083670827385447316275068927), (Int.negSucc 19792620593439248525735732547340468223), (Int.negSucc 16206397159841648268999756536925388799), (Int.negSucc 12620770551912932873746669319567179775), (Int.negSucc 9035783895306365261225168258841182207), (Int.negSucc 5451480275117626646318921728886046719), (Int.negSucc 1867902734446604420299582270806687743), (Int.ofNat 1714905728119479054355440383620546560), (Int.ofNat 5296902160160010378797014182084476928), (Int.ofNat 8878043657290660870225367648415252480), (Int.ofNat 12458287365608347161209967516699328512), (Int.ofNat 16037590483129443316936505574876512256), (Int.ofNat 19615910262162830828664426956675088384), (Int.ofNat 23193204010820021336836266327388717056), (Int.ofNat 26769429095460117230397525517991411712), (Int.ofNat 30344542942199934369906009710914437120), (Int.ofNat 33918503039071320263402307705441878016), (Int.ofNat 37491266937747008607106176130027094016), (Int.ofNat 41062792255626026855424670365508435968), (Int.ofNat 44633036677775282579235576783965257728), (Int.ofNat 48201957958511596794859098276674666496), (Int.ofNat 51769513923630932745790683861686943744), (Int.ofNat 55335662471846608019948015527422590976), (Int.ofNat 58900361577306165754853235208967159808), (Int.ofNat 62463569290741944331430534262948888576), (Int.ofNat 66025243741628395549876633732934270976), (Int.ofNat 69585343140123670987944216588284067840), (Int.ofNat 73143825778651655329913613252110057472), (Int.ofNat 76700650033771642119013884497951195136), (Int.ofNat 80255774368119920115706253688629624832), (Int.ofNat 83809157331919896020793442962027577344), (Int.ofNat 87360757564923680833703105469943382016), (Int.ofNat 90910533798281765604908908274767626240), (Int.ofNat 94458444855909322947315169850900348928), (Int.ofNat 98004449656643525212127340350146609152), (Int.ofNat 101548507215681756606098988445313531904), (Int.ofNat 105090576646307467732228185542526763008), (Int.ofNat 108630617161759851342178588677906628608), (Int.ofNat 112168588076672054453526427361165180928), (Int.ofNat 115704448809084675313906285156642062336), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 25), ([(Int.negSucc 154687971593297316193914668965892718591), (Int.negSucc 147816234292784012894726196587202084863), (Int.negSucc 140944228006938336616360241389849542655), (Int.negSucc 134072036008355761707365736150871310335), (Int.negSucc 127199741558206285190165279302691586047), (Int.negSucc 120327427903068330634538198909916807167), (Int.negSucc 113455178270386088497835383592562196479), (Int.negSucc 106583075864890450938481876586775707647), (Int.negSucc 99711203864744633922825823194848428031), (Int.negSucc 92839645417414486625333771624511438847), (Int.negSucc 85968483635814113535439620438946217983), (Int.negSucc 79097801594451496564393566006795042815), (Int.negSucc 72227682325574117152111049952171393023), (Int.negSucc 65358208814901609314041236688600039423), (Int.negSucc 58489463998459663514650077395811303423), (Int.negSucc 51621530758037367007635140942967603199), (Int.negSucc 44754491917608138649428207949387399167), (Int.negSucc 37888430239200038299390571623842054143), (Int.negSucc 31023428419729670693296101741350092799), (Int.negSucc 24159569086046556723565605650333433855), (Int.negSucc 17296934792317662726057185470838734847), (Int.negSucc 10435608015071771760300599101693624319), (Int.negSucc 3575671150446356542960794113371275263), (Int.ofNat 3282793490630392918600907939496591360), (Int.ofNat 10139703685605665452843747541325447168), (Int.ofNat 16994977303881093910544933154854010880), (Int.ofNat 23848532311493071177911633603274473472), (Int.ofNat 30700286773865877243117444177367924736), (Int.ofNat 37550158860354338856087555712277807104), (Int.ofNat 44398066847134612948362044000002113536), (Int.ofNat 51243929121884502646207862171523612672), (Int.ofNat 58087664186674240690482130109302046720), (Int.ofNat 64929190662096180036436833607977271296), (Int.ofNat 71768427290568546333562583702931767296), (Int.ofNat 78605292940327472172066492525637009408), (Int.ofNat 85439706609143718622696402548286291968), (Int.ofNat 92271587427351115009930999301643698176), (Int.ofNat 99100854662113905865111333841104011264), (Int.ofNat 105927427720179877992977288853828141056), (Int.ofNat 112751226152698332838106394346230120448), (Int.ofNat 119572169657422588138143000529685446656), (Int.ofNat 126390178082839668523602976981234221056), (Int.ofNat 133205171431887027057697941888213975040), (Int.ofNat 140017069864980985009525374766108639232), (Int.ofNat 146825793703595797040566022397824598016), (Int.ofNat 153631263433980372744508128078323515392), (Int.ofNat 160433399710049060067110721027114532864), (Int.ofNat 167232123357098366846027845632887095296), (Int.ofNat 174027355375386025997305967392787005440), (Int.ofNat 180819016942746466228593615714195079168), (Int.ofNat 187607029418720502638946083075430285312), (Int.ofNat 194391314347308463785361891132885172224), (Int.ofNat 201171793460273944162626550049588379648), (Int.ofNat 206441617749145300493936188712577662976), (Int.ofNat 193214515709150863930020435225877676032), (Int.ofNat 178433406969158251770609198583116726272), (Int.ofNat 162062734137804988780934382442436886528), (Int.ofNat 144067063759786147772252766919077134336), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 25), ([(Int.negSucc 21194238847977122664727528870523174911), (Int.negSucc 20252722580438560009440016343765090303), (Int.negSucc 19311169458454740910843277102773436415), (Int.negSucc 18369590891440759482147920898892496895), (Int.negSucc 17427998287246272699417682086752944127), (Int.negSucc 16486403051721704568384140899881320447), (Int.negSucc 15544816588095843407267845280922337279), (Int.negSucc 14603250296485463948394952323632201727), (Int.negSucc 13661715573367228063015149825794506751), (Int.negSucc 12720223811011864109320857953058684927), (Int.negSucc 11778786396956067657265150791855898623), (Int.negSucc 10837414713474402213379677902314930175), (Int.negSucc 9896120137051199945592585871178072063), (Int.negSucc 8954914037795880342848360031100862463), (Int.negSucc 8013807779009154381922545736261566463), (Int.negSucc 7072812716560621810242870192583475199), (Int.negSucc 6131940198398393247505883899728232447), (Int.negSucc 5191201563983269533696162314934288383), (Int.negSucc 4250608143854945895901027128626380799), (Int.negSucc 3310171258953027165933588261021679615), (Int.negSucc 2369902220258674700744904915894140927), (Int.negSucc 1429812328115621600047027577180651519), (Int.negSucc 489912871852958938325799118206664703), (Int.ofNat 449784870874988329136743257168936960), (Int.ofNat 1389269634522457199447646738944360448), (Int.ofNat 2328530166142624520486401468981575680), (Int.ofNat 3267555226028870396483178655322734592), (Int.ofNat 4206333588091991956006029462964535296), (Int.ofNat 5144854040482606069139763183635922944), (Int.ofNat 6083105385987223803872506071111172096), (Int.ofNat 7021076442669513831673939455526305792), (Int.ofNat 7958756044266376883881858578692177920), (Int.ofNat 8896133040753766403682970930256019456), (Int.ofNat 9833196298799345067697534916630675456), (Int.ofNat 10769934702309444749560798252617433088), (Int.ofNat 11706337152938305106705716463951413248), (Int.ofNat 12642392570503008725148871667153371136), (Int.ofNat 13578089893568162459870630850229960704), (Int.ofNat 14513418079823111202802344763448098816), (Int.ofNat 15448366106742061976803945978190102528), (Int.ofNat 16382922971885854950053707999573180416), (Int.ofNat 17317077693467784088029043602610978816), (Int.ofNat 18250819310862835740289223334758973440), (Int.ofNat 19184136885022623785261294295766269952), (Int.ofNat 20117019498965767528623438695682277376), (Int.ofNat 21049456258287130290087692357402099712), (Int.ofNat 21981436291553893859786503551979618304), (Int.ofNat 22912948750814797085055451501172883456), (Int.ofNat 23843982812090513768816604935450787840), (Int.ofNat 24774527675732005749166361040228712448), (Int.ofNat 25704572566986343551356243792030072832), (Int.ofNat 26634106736373920155780102849260683264), (Int.ofNat 27563119460141107519558752221137993728), (Int.ofNat 28491600040750634474923328825697763328), (Int.ofNat 29419537807258800497202491380568424448), (Int.ofNat 30346922115843574980004498850055192576), (Int.ofNat 31273742350087507561207609613220839424), (Int.ofNat 32199987921581270151739599689124675584), (Int.ofNat 33125648270206567261568161904903323648), (Int.ofNat 34050712864664235274882984342854828032), (Int.ofNat 34975171202794874152884869397596864512), (Int.ofNat 35899012812088086020568452278612131840), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 20), ([(Int.negSucc 82868556211304999202937119158065692671), (Int.negSucc 79187268371717202472208732767307956223), (Int.negSucc 75505836432844204870469350926996996095), (Int.negSucc 71824305005005010841396570245327486975), (Int.negSucc 68142718692397833403912394972822765567), (Int.negSucc 64461122091403971227250964421293375487), (Int.negSucc 60779559788154240956055727086690631679), (Int.negSucc 57098076356611620860456002079233671167), (Int.negSucc 53416716356506405536149429894315507711), (Int.negSucc 49735524331123871654490312524188090367), (Int.negSucc 46054544805239432662572064228868358143), (Int.negSucc 42373822283053793483309662307044294655), (Int.negSucc 38693401246128105215522097866980982783), (Int.negSucc 35013326151097886409023660608595165183), (Int.negSucc 31333641427976900139691666242413789183), (Int.negSucc 27654391477723586334563630612427571199), (Int.negSucc 23975620670323705421913831126218047487), (Int.negSucc 20297373342578004081341646866642632703), (Int.negSucc 16619693796406092318839286010793164799), (Int.negSucc 12942626296191642366897793964017975295), (Int.negSucc 9266215067381243659563002097322426367), (Int.negSucc 5590504293829601732541535881390981119), (Int.negSucc 1915538116324648723259708294377242623), (Int.ofNat 1758639369993513254033416714463477760), (Int.ofNat 5431984117328735033198296805815615488), (Int.ofNat 9104452127146176746128349820176302080), (Int.ofNat 12775999452679619972649834984612298752), (Int.ofNat 16446582200406357240462959504969957376), (Int.ofNat 20116156532480759700044704443021656064), (Int.ofNat 23784678668282911099586986638286258176), (Int.ofNat 27452104886925919934896539914786045952), (Int.ofNat 31118391528804553424333077002867179520), (Int.ofNat 34783494997807571758720949427514638336), (Int.ofNat 38447371763087595501278475419004174336), (Int.ofNat 42109978361199695362532544471606755328), (Int.ofNat 45771271398092493025239111243072012288), (Int.ofNat 49431207550730539594318412806059196416), (Int.ofNat 53089743569380394321763683866062618624), (Int.ofNat 56746836279085514106582263353621610496), (Int.ofNat 60402442582247310119692530960687955968), (Int.ofNat 64056519459805059403876792414393860096), (Int.ofNat 67709023973448239123692939365366890496), (Int.ofNat 71359913267607627390394943287213424640), (Int.ofNat 75009144571077681711868072727949606912), (Int.ofNat 78656675198933895342552331879874297856), (Int.ofNat 82302462554523898108362954479052521472), (Int.ofNat 85946464131016090381628565727135924224), (Int.ofNat 89588637513390743906011676190846222336), (Int.ofNat 93228940380357358146432120371848151040), (Int.ofNat 96867330505755805314011107969348927488), (Int.ofNat 100503765760768664615982883768413192192), (Int.ofNat 104138204115396111755635834232172969984), (Int.ofNat 107770603640225786332241815412479623168), (Int.ofNat 111400922508350148190979591519776800768), (Int.ofNat 115029118996841366922875941515310399488), (Int.ofNat 118655151488816167164723208340222509056), (Int.ofNat 122278978474541995724035128859708882944), (Int.ofNat 125900558553796844778952604410554875904), (Int.ofNat 124411088572928526228915594795201593344), (Int.ofNat 103059629743600872247944002918993100800), (Int.ofNat 79977639086030889967894510030058160128), (Int.ofNat 55130201258410869261123624430473314304), (Int.ofNat 28482535942291124895699817944693342208), (Int.ofNat 0)], 20), ([(Int.negSucc 695552471801053569385161416301837549567), (Int.negSucc 664653793541142690568139841294991097855), (Int.negSucc 633753905792149479247095535033043124223), (Int.negSucc 602853182988226887894216035017051602943), (Int.negSucc 571951999512153357351345597339760852991), (Int.negSucc 541050729681096506378203323524261609471), (Int.negSucc 510149747726187121004174385988155473919), (Int.negSucc 479249427776425934017600084469866299391), (Int.negSucc 448350143841352464415782522180052451327), (Int.negSucc 417452269792475916815703901678119944191), (Int.negSucc 386556179345944020904031201023634702335), (Int.negSucc 355662246045211870887120849927734820863), (Int.negSucc 324770843243710764941023405904542826495), (Int.negSucc 293882344085660134602560160010229252095), (Int.negSucc 262997121491831234317541263681672708095), (Int.negSucc 232115548139121130792556954200624332799), (Int.negSucc 201237996444459482484267611120019177471), (Int.negSucc 170364838546239439010123052140489342975), (Int.negSucc 139496446290081330696580659949024051199), (Int.negSucc 108633191206549747871968537270785409023), (Int.negSucc 77775444499393110493274394257566728191), (Int.negSucc 46923577023260747439008703539608289279), (Int.negSucc 16077959271323496116350897476606099455), (Int.ofNat 14761038646390248226344786653022781440), (Int.ofNat 45593047017230842951331179813480169472), (Int.ofNat 76417696542020618542178124785275371520), (Int.ofNat 107234618356098859271623940838510297088), (Int.ofNat 138043444041701203594429226481870700544), (Int.ofNat 168843805648385654795585633998461730816), (Int.ofNat 199635335706030951402812362332248735744), (Int.ofNat 230417667245881547854407621761342373888), (Int.ofNat 261190433813545984911745126784439418880), (Int.ofNat 291953269487565990248554800244309622784), (Int.ofNat 322705808894271758922347336626585206784), (Int.ofNat 353447687225732083944052216045798162432), (Int.ofNat 384178540256466546808370337956518428672), (Int.ofNat 414898004357062857925913204177244258304), (Int.ofNat 445605716513364927232126313151338643456), (Int.ofNat 476301314338852264580142962696020557824), (Int.ofNat 506984436096303930428278404813099630592), (Int.ofNat 537654720707702056154312887888169140224), (Int.ofNat 568311807772800944644772360814092877824), (Int.ofNat 598955337585839260825281106702143324160), (Int.ofNat 629584951149157372092700925905892016128), (Int.ofNat 660200290189290568825841079594898161664), (Int.ofNat 690800997173681254915810923465846816768), (Int.ofNat 721386715323677318178516400628989689856), (Int.ofNat 751957088631244320885012675319283318784), (Int.ofNat 782511761875058720272214076470077685760), (Int.ofNat 813050380632268298916105210324657897472), (Int.ofNat 843572591297061265321021664559731048448), (Int.ofNat 874078041093045654312503811034417463296), (Int.ofNat 904566378088104607508721369089040187392), (Int.ofNat 935037251210489593831183349118813601792), (Int.ofNat 965490310261199809897591855322834665472), (Int.ofNat 995925205931313340571837409552670654464), (Int.ofNat 1026341589811271709258639303374102593536), (Int.ofNat 1056739114410686918532111682465511243776), (Int.ofNat 1087117433167626000430403898679620534272), (Int.ofNat 1117476200465942177005695833892085301248), (Int.ofNat 1147815071645797350658123632338133843968), (Int.ofNat 1178133703020374294666132334323706101760), (Int.negSucc 43258233242184597831252810760907128831), (Int.negSucc 43258233242184597831252810760907128831)], 21), ([(Int.negSucc 695552471801053569385161416301837549567), (Int.negSucc 664653793541142690568139841294991097855), (Int.negSucc 633753905792149479247095535033043124223), (Int.negSucc 602853182988226887894216035017051602943), (Int.negSucc 571951999512153357351345597339760852991), (Int.negSucc 541050729681096506378203323524261609471), (Int.negSucc 510149747726187121004174385988155473919), (Int.negSucc 479249427776425934017600084469866299391), (Int.negSucc 448350143841352464415782522180052451327), (Int.negSucc 417452269792475916815703901678119944191), (Int.negSucc 386556179345944020904031201023634702335), (Int.negSucc 355662246045211870887120849927734820863), (Int.negSucc 324770843243710764941023405904542826495), (Int.negSucc 293882344085660134602560160010229252095), (Int.negSucc 262997121491831234317541263681672708095), (Int.negSucc 232115548139121130792556954200624332799), (Int.negSucc 201237996444459482484267611120019177471), (Int.negSucc 170364838546239439010123052140489342975), (Int.negSucc 139496446290081330696580659949024051199), (Int.negSucc 108633191206549747871968537270785409023), (Int.negSucc 77775444499393110493274394257566728191), (Int.negSucc 46923577023260747439008703539608289279), (Int.negSucc 16077959271323496116350897476606099455), (Int.ofNat 14761038646390248226344786653022781440), (Int.ofNat 45593047017230842951331179813480169472), (Int.ofNat 76417696542020618542178124785275371520), (Int.ofNat 107234618356098859271623940838510297088), (Int.ofNat 138043444041701203594429226481870700544), (Int.ofNat 168843805648385654795585633998461730816), (Int.ofNat 199635335706030951402812362332248735744), (Int.ofNat 230417667245881547854407621761342373888), (Int.ofNat 261190433813545984911745126784439418880), (Int.ofNat 291953269487565990248554800244309622784), (Int.ofNat 322705808894271758922347336626585206784), (Int.ofNat 353447687225732083944052216045798162432), (Int.ofNat 384178540256466546808370337956518428672), (Int.ofNat 414898004357062857925913204177244258304), (Int.ofNat 445605716513364927232126313151338643456), (Int.ofNat 476301314338852264580142962696020557824), (Int.ofNat 506984436096303930428278404813099630592), (Int.ofNat 537654720707702056154312887888169140224), (Int.ofNat 568311807772800944644772360814092877824), (Int.ofNat 598955337585839260825281106702143324160), (Int.ofNat 629584951149157372092700925905892016128), (Int.ofNat 660200290189290568825841079594898161664), (Int.ofNat 690800997173681254915810923465846816768), (Int.ofNat 721386715323677318178516400628989689856), (Int.ofNat 751957088631244320885012675319283318784), (Int.ofNat 782511761875058720272214076470077685760), (Int.ofNat 813050380632268298916105210324657897472), (Int.ofNat 843572591297061265321021664559731048448), (Int.ofNat 874078041093045654312503811034417463296), (Int.ofNat 904566378088104607508721369089040187392), (Int.ofNat 935037251210489593831183349118813601792), (Int.ofNat 965490310261199809897591855322834665472), (Int.ofNat 995925205931313340571837409552670654464), (Int.ofNat 1026341589811271709258639303374102593536), (Int.ofNat 1056739114410686918532111682465511243776), (Int.ofNat 1087117433167626000430403898679620534272), (Int.ofNat 1117476200465942177005695833892085301248), (Int.ofNat 1147815071645797350658123632338133843968), (Int.ofNat 1178133703020374294666132334323706101760), (Int.ofNat 1208431751886399143520401608562096209920), (Int.negSucc 32787261381174317312176116806258262015)], 19)]⟩
-- subcell b ∈ [9/64, 9/32]
set_option maxRecDepth 100000 in
def hd1B : BCell2 := ⟨⟨(Int.ofNat 2594073385365405696), (Int.ofNat 5188146770730811392)⟩, [(Int.negSucc 19053826992152510463), (Int.negSucc 18223402132906704895), (Int.negSucc 17392633998986969087), (Int.negSucc 16561572524941377535), (Int.negSucc 15730267671675011071), (Int.negSucc 14898769413716049919), (Int.negSucc 14067127726683193343), (Int.negSucc 13235392574602084351), (Int.negSucc 12403613897255288831), (Int.negSucc 11571841597616160767), (Int.negSucc 10740125529299484671), (Int.negSucc 9908515483978563583), (Int.negSucc 9077061179020410879), (Int.negSucc 8245812244902838271), (Int.negSucc 7414818213050974207), (Int.negSucc 6584128503388569599), (Int.negSucc 5753792412258402303), (Int.negSucc 4923859100225241087), (Int.negSucc 4094377580080136191), (Int.negSucc 3265396704978927615), (Int.negSucc 2436965156547198975), (Int.negSucc 1609131433220112383), (Int.negSucc 781943838699683839), (Int.ofNat 44549529520832512), (Int.ofNat 870300791448010752), (Int.ofNat 1695262295745101824), (Int.ofNat 2519386630754664448), (Int.ofNat 3342626635336646656), (Int.ofNat 4164935409572249600), (Int.ofNat 4986266325300019200), (Int.ofNat 5806573036484165632), (Int.ofNat 6625809489348001792), (Int.ofNat 7443929932406718464), (Int.ofNat 8260888926248501248), (Int.ofNat 9076641353214984192), (Int.ofNat 9891142426729381888), (Int.ofNat 10704347700574289920), (Int.ofNat 11516213077850718208), (Int.ofNat 12326694819853238272), (Int.ofNat 13135749554609586176), (Int.ofNat 13943334285252493312), (Int.ofNat 14749406398190190592), (Int.ofNat 15553923671025254400), (Int.ofNat 16356844280305680384), (Int.ofNat 17158126808906858496), (Int.ofNat 17957730253396770816), (Int.ofNat 18755614030948204544), (Int.ofNat 19551737986200633344), (Int.ofNat 20346062397736222720), (Int.ofNat 21138547984505503744), (Int.ofNat 21929155911732953088), (Int.ofNat 22717847796906459136), (Int.ofNat 23504585715313803264), (Int.ofNat 24289332205327482880), (Int.ofNat 25072050273655980032), (Int.ofNat 25852703400125267968), (Int.ofNat 26631255542309322752), (Int.ofNat 27407671139959308288), (Int.ofNat 28181915119197880320), (Int.ofNat 28953952896294060032), (Int.ofNat 29723750381538770944), (Int.ofNat 30491273982482841600), (Int.ofNat 31256490607292448768), (Int.ofNat 32019367667685130240)], [(Int.negSucc 19276556963063791615), (Int.negSucc 18440571252809662463), (Int.negSucc 17580292035271720959), (Int.negSucc 16697772699920891903), (Int.negSucc 15795070354092720127), (Int.negSucc 14874245177970524159), (Int.negSucc 13937359778545139711), (Int.negSucc 12986478542953906175), (Int.negSucc 12023666991584772095), (Int.negSucc 11050991131599831039), (Int.negSucc 10070516810895065087), (Int.negSucc 9084309073419042815), (Int.negSucc 8094431515900903423), (Int.negSucc 7102945646507720703), (Int.negSucc 6111910245968117759), (Int.negSucc 5123380731480899583), (Int.negSucc 4139408523861688319), (Int.negSucc 3162040418195996671), (Int.negSucc 2193317958686605311), (Int.negSucc 1235276817863016447), (Int.negSucc 289946180538859519), (Int.ofNat 640651866861993984), (Int.ofNat 1554502941543497728), (Int.ofNat 2449600963518922752), (Int.ofNat 3323948748484116480), (Int.ofNat 4175558593996652544), (Int.ofNat 5002452858675658752), (Int.ofNat 5802664533919006720), (Int.ofNat 6574237807970091008), (Int.ofNat 7315228622032207872), (Int.ofNat 8023705217843331072), (Int.ofNat 8697748676795170816), (Int.ofNat 9335453450009313280), (Int.ofNat 9934927879236222976), (Int.ofNat 10494294708157677568), (Int.ofNat 11011691584159744000), (Int.ofNat 11485271549787766784), (Int.ofNat 11913203524286021632), (Int.ofNat 12293672774399950848), (Int.ofNat 12601777079948673024), (Int.ofNat 12845541133014532096), (Int.ofNat 13034656600365727744), (Int.ofNat 13167351128112758784), (Int.ofNat 13241871409405231104), (Int.ofNat 13256483593863036928), (Int.ofNat 13209473684877606912), (Int.ofNat 13099147924800012288), (Int.ofNat 12923833167814590464), (Int.ofNat 12681877240598757376), (Int.ofNat 12371649290316021760), (Int.ofNat 11991540120177082368), (Int.ofNat 11539962512384458752), (Int.ofNat 11015351538359992320), (Int.ofNat 10416164856188108800), (Int.ofNat 9740882995476168704), (Int.ofNat 8988009629162143744), (Int.ofNat 8156071832789712896), (Int.ofNat 7243620330713907200), (Int.ofNat 6249229729807728640), (Int.ofNat 5171498740099317760), (Int.ofNat 4009050382842986496), (Int.ofNat 2760532185839566848), (Int.ofNat 1424616366123515904), (Int.ofNat 0)], [((Int.ofNat 9045600359396933632), (Int.ofNat 9331188770285813760)), ((Int.ofNat 9038845123030417408), (Int.ofNat 9328898704880435200)), ((Int.ofNat 9027586830551220224), (Int.ofNat 9322028544064225280)), ((Int.ofNat 9011826134039396352), (Int.ofNat 9310578393936297984)), ((Int.ofNat 8991563946125164544), (Int.ofNat 9294548431362064384)), ((Int.ofNat 8966801439787581440), (Int.ofNat 9273938903956455424)), ((Int.ofNat 8937540047935111168), (Int.ofNat 9248750129966481408)), ((Int.ofNat 8903781462986194944), (Int.ofNat 9218982498405449728)), ((Int.ofNat 8865527636500152320), (Int.ofNat 9184636468868415488)), ((Int.ofNat 8822780778489315328), (Int.ofNat 9145712571599290368)), ((Int.ofNat 8775543356815048704), (Int.ofNat 9102211407423733760)), ((Int.ofNat 8723818096499884032), (Int.ofNat 9054133647631712256)), ((Int.ofNat 8667607978955767808), (Int.ofNat 9001480034044608512)), ((Int.ofNat 8606916241078091776), (Int.ofNat 8944251378897780736)), ((Int.ofNat 8541746374322946048), (Int.ofNat 8882448564706344960)), ((Int.ofNat 8472102123784372224), (Int.ofNat 8816072544349061120)), ((Int.ofNat 8397987487036735488), (Int.ofNat 8745124340833452032)), ((Int.ofNat 8319406712993873920), (Int.ofNat 8669605047346135040)), ((Int.ofNat 8236364300801802240), (Int.ofNat 8589515827085049856)), ((Int.ofNat 8148864998429425664), (Int.ofNat 8504857913192349696)), ((Int.ofNat 8056913801393471488), (Int.ofNat 8415632608653737984)), ((Int.ofNat 7960515951382757376), (Int.ofNat 8321841286197805056)), ((Int.ofNat 7859676934681133056), (Int.ofNat 8223485388228919296)), ((Int.ofNat 7754402480724639744), (Int.ofNat 8120566426609123328)), ((Int.ofNat 7644698560407011328), (Int.ofNat 8013085982658134016)), ((Int.ofNat 7530571384469061632), (Int.ofNat 7901045706952015872)), ((Int.ofNat 7412027401770631168), (Int.ofNat 7784447319222517760)), ((Int.ofNat 7289073297461870592), (Int.ofNat 7663292608222855168)), ((Int.ofNat 7161715991137746944), (Int.ofNat 7537583431593492480)), ((Int.ofNat 7029962634992549888), (Int.ofNat 7407321715660816384)), ((Int.ofNat 6893820611739516928), (Int.ofNat 7272509455370027008)), ((Int.ofNat 6753297532698230784), (Int.ofNat 7133148714117365760)), ((Int.ofNat 6608401235663912960), (Int.ofNat 6989241623481679872)), ((Int.ofNat 6459139782776717312), (Int.ofNat 6840790383241199616)), ((Int.ofNat 6305521458357469184), (Int.ofNat 6687797261004439552)), ((Int.ofNat 6147554766642741248), (Int.ofNat 6530264592193421312)), ((Int.ofNat 5985248429587038208), (Int.ofNat 6368194779792015360)), ((Int.ofNat 5818611384413323264), (Int.ofNat 6201590294144614400)), ((Int.ofNat 5647652781314539520), (Int.ofNat 6030453672805138432)), ((Int.ofNat 5472381981054468096), (Int.ofNat 5854787520318930944)), ((Int.ofNat 5292808552400814080), (Int.ofNat 5674594508038209536)), ((Int.ofNat 5108942269726064640), (Int.ofNat 5489877373870407680)), ((Int.ofNat 4920793110407020544), (Int.ofNat 5300638922160734208)), ((Int.ofNat 4728371252224327680), (Int.ofNat 5106882023339851776)), ((Int.ofNat 4531687070812340224), (Int.ofNat 4908609613856768000)), ((Int.ofNat 4330751136874102784), (Int.ofNat 4705824695843291136)), ((Int.ofNat 4125574213614436352), (Int.ofNat 4498530336879149056)), ((Int.ofNat 3916167253938143232), (Int.ofNat 4286729669891325952)), ((Int.ofNat 3702541397681766400), (Int.ofNat 4070425892717854720)), ((Int.ofNat 3484707968878903296), (Int.ofNat 3849622268057485312)), ((Int.ofNat 3262678472908079104), (Int.ofNat 3624322123067031552)), ((Int.ofNat 3036464593623842816), (Int.ofNat 3394528849210376192)), ((Int.ofNat 2806078190504640512), (Int.ofNat 3160245901939703808)), ((Int.ofNat 2571531295800688640), (Int.ofNat 2921476800477396992)), ((Int.ofNat 2332836111530852352), (Int.ofNat 2678225127514046464)), ((Int.ofNat 2090005006580187136), (Int.ofNat 2430494528990347264)), ((Int.ofNat 1843050513797480448), (Int.ofNat 2178288713744777216)), ((Int.ofNat 1591985326925021184), (Int.ofNat 1921611453329047552)), ((Int.ofNat 1336822297645809664), (Int.ofNat 1660466581605449728)), ((Int.ofNat 1077574432580435968), (Int.ofNat 1394857994612637696)), ((Int.ofNat 814254890267181056), (Int.ofNat 1124789650146197504)), ((Int.ofNat 546876978125340672), (Int.ofNat 850265567490211840)), ((Int.ofNat 275454149351440384), (Int.ofNat 571289827199156224)), ((Int.ofNat 0), (Int.ofNat 287866570695245824))], [(Int.ofNat 1143096256034242560), (Int.ofNat 865379016792604672)], [(0, 8, 31), (8, 8, 32), (16, 8, 32), (24, 8, 32), (32, 8, 32), (40, 8, 30), (48, 8, 27), (56, 6, 22)], [23, 21], [([(Int.negSucc 355589712919921590057413057620220051455), (Int.negSucc 340168498473585362787316816413745741823), (Int.negSucc 324299147915731850186768848686269071359), (Int.negSucc 308019539596414851901815236914644516863), (Int.negSucc 291367620448185314008211983124658126847), (Int.negSucc 274381394087630641419992496698095042559), (Int.negSucc 257098908898035424698933032987595374591), (Int.negSucc 239558246100591221500628364388693180415), (Int.negSucc 221797507821273547883068620449708507135), (Int.negSucc 203854805165455994860749754699758960639), (Int.negSucc 185768246300570955214138983263615582207), (Int.negSucc 167575924563838636094669174043265990655), (Int.negSucc 149315906595992812454726221672359133183), (Int.negSucc 131026220510597356607091105373999857663), (Int.negSucc 112744844108857064228119671921086300159), (Int.negSucc 94509693145802991991265700004960927743), (Int.negSucc 76358609656208402096123562867944325119), (Int.negSucc 58329350345187073850132010299348221951), (Int.negSucc 40459575056162867705614217812683784191), (Int.negSucc 22786835319305391850367553691312979967), (Int.negSucc 5348562987549926577694000483212984319), (Int.ofNat 11817941028347448200739001512329478144), (Int.ofNat 28675517924481582259921908491194728448), (Int.ofNat 45187162056745895821020857581260767232), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 31), ([(Int.negSucc 355589712920284459408001777578310369279), (Int.negSucc 340168498473585362787316816413745741823), (Int.negSucc 324587902114076902899674087172090101759), (Int.negSucc 309078319126014104574239319226287390719), (Int.negSucc 293564194103047674707439883705059901439), (Int.negSucc 278046459688689924575541156399965798399), (Int.negSucc 262526048546804843494470245396911226879), (Int.negSucc 247003893124902428081596458544964567039), (Int.negSucc 221797507821273547883068620449708507135), (Int.negSucc 203854805165455994860749754699758960639), (Int.negSucc 185768246300570955214138983263615582207), (Int.negSucc 167575924563838636094669174043265990655), (Int.negSucc 149315906595992812454726221672359133183), (Int.negSucc 131026220510597356607091105373999857663), (Int.negSucc 112744844108857064228119671921086300159), (Int.negSucc 94509693145802991991265700004960927743), (Int.negSucc 76358609656208402096123562867944325119), (Int.negSucc 58329350345187073850132010299348221951), (Int.negSucc 40459575056162867705614217812683784191), (Int.negSucc 22786835319305391850367553691312979967), (Int.negSucc 5348562987549926577694000483212984319), (Int.ofNat 11817941028347448200739001512329478144), (Int.ofNat 28675517924481582259921908491194728448), (Int.ofNat 45187162056745895821020857581260767232), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 31), ([(Int.negSucc 322851936252870561790760020503661903871), (Int.negSucc 308781047825551106340340939823574417407), (Int.negSucc 294704342882043559341567193029147623423), (Int.negSucc 280622667523529505095231345391071920127), (Int.negSucc 266536868297789026613773472191538528255), (Int.negSucc 252447791983434785492611228680490844159), (Int.negSucc 238356285377557420676784859637310554111), (Int.negSucc 224263195080812458056116004228427677695), (Int.negSucc 221797507821273547883068620449708507135), (Int.negSucc 203854805165455994860749754699758960639), (Int.negSucc 185768246300570955214138983263615582207), (Int.negSucc 167891910150730250706407182237414981631), (Int.negSucc 153803578584999001482305200126678794239), (Int.negSucc 139718726864737036284315446750641913855), (Int.negSucc 125638194260528404694283084097791197183), (Int.negSucc 111562818153655041438795889346661580799), (Int.negSucc 76358609656208402096123562867944325119), (Int.negSucc 58329350345187073850132010299348221951), (Int.negSucc 40459575056162867705614217812683784191), (Int.negSucc 22786835319305391850367553691312979967), (Int.negSucc 5348562987549926577694000483212984319), (Int.ofNat 11817941028347448200739001512329478144), (Int.ofNat 28675517924481582259921908491194728448), (Int.ofNat 45187162056745895821020857581260767232), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 350004948527266671782127391394039332863), (Int.negSucc 334750647633498778571568328637463658495), (Int.negSucc 319490041033552848168538322900392869887), (Int.negSucc 304224045988771483531191882784635355135), (Int.negSucc 288953580244656330825326504426992566271), (Int.negSucc 273679561796955467206304359889418321919), (Int.negSucc 258402908661449011719046369922456223743), (Int.negSucc 243124538640961068859471988448718487551), (Int.negSucc 227845369092988042655617717775244460031), (Int.negSucc 212566316698867877047952450628058349567), (Int.negSucc 197288297233257481529532177551166799871), (Int.negSucc 182012225332993786266475963576676777983), (Int.negSucc 166739014269961205596353674632631418879), (Int.negSucc 151469575719952693148661954213127913471), (Int.negSucc 136204819539235428461284334159431467007), (Int.negSucc 120945653535877354179682134245611929599), (Int.negSucc 76358609656208402096123562867944325119), (Int.negSucc 58329350345187073850132010299348221951), (Int.negSucc 40459575056162867705614217812683784191), (Int.negSucc 22786835319305391850367553691312979967), (Int.negSucc 5348562987549926577694000483212984319), (Int.ofNat 11817941028347448200739001512329478144), (Int.ofNat 28675517924481582259921908491194728448), (Int.ofNat 45187162056745895821020857581260767232), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 295502086590491055988162471823180562431), (Int.negSucc 282623189413308887021138221383441973247), (Int.negSucc 269738968456160528864364303558528466943), (Int.negSucc 256850198144212906988971285425388781567), (Int.negSucc 243957653311398617498796629268822491135), (Int.negSucc 231062109002928247938644060205440040959), (Int.negSucc 218164340280925032951424208627797327871), (Int.negSucc 205265122027717758798634296533399371775), (Int.negSucc 192365228749654057022318036323733078015), (Int.negSucc 179465434382214670960726060778372726783), (Int.negSucc 166566512095387916834716459264100007935), (Int.negSucc 153669234098523755692675101473994964991), (Int.negSucc 140774371448570394775057342221716029439), (Int.negSucc 127882693854928359459308345180590964735), (Int.negSucc 114994969490809429473286062498071445503), (Int.negSucc 102111964800172267406102408414940364799), (Int.negSucc 89234444310382327775246770054839140351), (Int.negSucc 76363170443050404098528774568693202943), (Int.negSucc 63498903327993510814902331099312029695), (Int.negSucc 50642400619277321771210522626105540607), (Int.negSucc 37794417310738219567450285339771404287), (Int.negSucc 24955705555148068892398575307185979391), (Int.negSucc 12127014485200351854419278781397073919), (Int.ofNat 690909964462918404769452548325113856), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 333256172430204718149634103320244125695), (Int.negSucc 318731835130557342945661991803991097343), (Int.negSucc 304201493871496809725168754495829573631), (Int.negSucc 289666022020686748074461176056516706303), (Int.negSucc 275126293406781382900756278603161796607), (Int.negSucc 260583182096706335292416286553674874879), (Int.negSucc 246037562176460675539496082145611350015), (Int.negSucc 231490307529278037034056292949219606527), (Int.negSucc 216942291614374605530528461159554613247), (Int.negSucc 202394387247164296806210417336256561151), (Int.negSucc 187847466379767372001787695032862507007), (Int.negSucc 173302399880932177601802863647052005375), (Int.negSucc 158760057319771575255463392834821816319), (Int.negSucc 144221306745684681757110985360731537407), (Int.negSucc 129687014475614551027341932186474381311), (Int.negSucc 115158044876317415533684772437386854399), (Int.negSucc 100635260153087556671850852938684563455), (Int.negSucc 86119520136428111386802601524966981631), (Int.negSucc 71611682072243130954134291024118284287), (Int.negSucc 57112600414377141201661130357472231423), (Int.negSucc 42623126616567827370956273860911038463), (Int.negSucc 28144108928506846499252403059426328575), (Int.negSucc 13676392193954703561525594668411125759), (Int.ofNat 779182349970621667316647846916128768), (Int.ofNat 61316031877413656618069705438716231680), (Int.ofNat 77025460748234738045945384423185711104), (Int.ofNat 92278967624786613222663710183346143232), (Int.ofNat 107040267602795034671355288591290859520), (Int.ofNat 121273282323329549523708071338393468928), (Int.ofNat 134942150231303120068092348955625521152), (Int.ofNat 148011236676443874298621103852960612352), (Int.ofNat 160445143858286411514252448721488838656), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 257352325629125001686132768153693847551), (Int.negSucc 246136113323053053037631674860781436927), (Int.negSucc 234915264544964122630176834896196009983), (Int.negSucc 223690453740578826253823437486002536447), (Int.negSucc 212462355711611191415067543756022480895), (Int.negSucc 201231645443776932643797950658049474559), (Int.negSucc 189998997937520963554288341632409403391), (Int.negSucc 178765088036705481340659222218262183935), (Int.negSucc 167530590257751257398013236786627608575), (Int.negSucc 156296178619911943257753938080221364223), (Int.negSucc 145062526475774979585741247314653085695), (Int.negSucc 133830306341309299054773533156900339711), (Int.negSucc 122600189728858869033946668001489059839), (Int.negSucc 111372846977190394461136106948967530495), (Int.negSucc 100148947087206097286396230818431238143), (Int.negSucc 88929157553804243847135949616893132799), (Int.negSucc 77714144202724939625701498358618652671), (Int.negSucc 66504571025809702567102398954926505983), (Int.negSucc 55301100018980273150777708840333869055), (Int.negSucc 44104391022030248965055794089597861887), (Int.negSucc 32915101557963513155940721412032954367), (Int.negSucc 21733886675505105755612318004896858111), (Int.negSucc 10561398793198316450783065336310661119), (Int.ofNat 601712455591810397598244826372898816), (Int.ofNat 11754800375182337043439258213218779136), (Int.ofNat 22897221358263469141903281357462700032), (Int.ofNat 34028335034776768033114980410367934464), (Int.ofNat 45147504418300729334662483781099716608), (Int.ofNat 56254096050623537031405960285703372800), (Int.ofNat 67347480144049786936919291682462105600), (Int.ofNat 78427030721441179526564839593634430976), (Int.ofNat 89492125753084769890854544568123129856), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 305359907973620954567402495688308686847), (Int.negSucc 292051376375074117493722446637062684671), (Int.negSucc 278737343397571536524583116627106594815), (Int.negSucc 265418609300767663885212458628679729151), (Int.negSucc 252095974766718867832504874375319650303), (Int.negSucc 238770240695807650180142261715012157439), (Int.negSucc 225442208005893358408298128406382379007), (Int.negSucc 212112677429043026834904406081105035263), (Int.negSucc 198782449308799966884348775280488218623), (Int.negSucc 185452323398796730099748268177490968575), (Int.negSucc 172123098661636945703938126835827605503), (Int.negSucc 158795573067239409063030150394898546687), (Int.negSucc 145470543394677539283269364236848988159), (Int.negSucc 132148805030523467674592367171499720703), (Int.negSucc 118831151773913989932067067048446918655), (Int.negSucc 105518375637045650989173072238687027199), (Int.negSucc 92211266651585069942817704932150345727), (Int.negSucc 78910612673197143137345225675627298815), (Int.negSucc 65617199189299741833129124355735814143), (Int.negSucc 52331809128969406264886455478582771711), (Int.negSucc 39055222672309290602561662375251935231), (Int.negSucc 25788217063581351594223978926506508287), (Int.negSucc 12531566426220659049971620047099002879), (Int.ofNat 713958421074795479303005681571856384), (Int.ofNat 13947590145296669987280272470849880064), (Int.ofNat 27168565077927846907858269487516090368), (Int.ofNat 40376123391593011621075688719789326336), (Int.ofNat 53569509273751610923166901935372500992), (Int.ofNat 66747971098239815106894993342804787200), (Int.ofNat 79910761594123734554732236881946214400), (Int.ofNat 93057138011863890844888018143594676224), (Int.ofNat 106186362285715444175323178769888313344), (Int.ofNat 172208720604350687624187072892874260480), (Int.ofNat 183267071979032600080989936106357129216), (Int.ofNat 193585568715469147195902582965181349888), (Int.ofNat 203129856471616101875631458357346304000), (Int.ofNat 211865864895992404319009005610618322944), (Int.ofNat 219759816510518913909239829031196557312), (Int.ofNat 226778235395286754820486012458518970368), (Int.ofNat 232461756667752042541236328893234806784), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 208539639003969304689767006741188313087), (Int.negSucc 199450834931256426087553292274637996031), (Int.negSucc 190358273798263211098649778926068432895), (Int.negSucc 181262502126831889663048096324006182911), (Int.negSucc 172164066727275904816069569231741517823), (Int.negSucc 163063514559010306870825282087566704639), (Int.negSucc 153961392593385619629411952801295106047), (Int.negSucc 144858247674869102572555949608569667583), (Int.negSucc 135754626382593258387379942801218207743), (Int.negSucc 126651074892822453840476143647725715455), (Int.negSucc 117548138841603163320040860751730049023), (Int.negSucc 108446363187046967039886421534470832127), (Int.negSucc 99346292074000643941250220411542568959), (Int.negSucc 90248468696329169896806640275343540223), (Int.negSucc 81153435163789282641211909928109735935), (Int.negSucc 72061732365781461327606565068550963199), (Int.negSucc 62973899839141604803466892915001786367), (Int.negSucc 53890475634647351203027154762408656895), (Int.negSucc 44811996185727869568437617795597860863), (Int.negSucc 35738996178642632823413126406730678271), (Int.negSucc 26672008422292945408759038636711739391), (Int.negSucc 17611563720604188284755606748925001727), (Int.negSucc 8558190746193422616971579869133537279), (Int.ofNat 487584085228515861676923622527074304), (Int.ofNat 9525236738435073129193051881297936384), (Int.ofNat 18554245680793051800275315883358814208), (Int.ofNat 27574092002902704699603146207202902016), (Int.ofNat 36584259537217979075447957996754173952), (Int.ofNat 45584234975197779460793676420297523200), (Int.ofNat 54573507982621003843844087749174886400), (Int.ofNat 63551571313065353147917016056247353344), (Int.ofNat 72517920918815423344480055782029656064), (Int.ofNat 81472056060669061551818399672684249088), (Int.ofNat 90413479414989382097782905147664367616), (Int.ofNat 99341697179655046568170256039216676864), (Int.ofNat 108256219176154467804815458133392490496), (Int.ofNat 117156558951129145896500382396988784640), (Int.ofNat 126042233874428173457697276882044583936), (Int.ofNat 134912765236244627562005691440220340224), (Int.ofNat 143767678340579508294363053676709281792), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 266343601400342130891244018633556361215), (Int.negSucc 254735521417512731683368229620494106623), (Int.negSucc 243122642975404691805677682447951593471), (Int.negSucc 231505664083261715287001720934088310783), (Int.negSucc 219885283118758477664052814429519085567), (Int.negSucc 208262198649999921096332164259622420479), (Int.negSucc 196637109260334789874475537732978343935), (Int.negSucc 185010713371058485633518931475209125887), (Int.negSucc 173383709064584962631737606023841579007), (Int.negSucc 161756793908791223193418548575723323391), (Int.negSucc 150130664781596333184419621364949843967), (Int.negSucc 138506017695071397422155338779769962495), (Int.negSucc 126883547622598295511809557676131614719), (Int.negSucc 115263948322979657256321254494587322367), (Int.negSucc 103647912170411838886037443139969482751), (Int.negSucc 92036129980471058730992437142382182399), (Int.negSucc 80429290841258973614494195689430450175), (Int.negSucc 68828081942906615017203870244873961471), (Int.negSucc 57233188409892565634655578733410254847), (Int.negSucc 45645293135237296197069664769544290303), (Int.negSucc 34065076614228462223592585625436422143), (Int.negSucc 22493216781429481235550399025901469695), (Int.negSucc 10930388849329750199209049356983336959), (Int.ofNat 622734852067056900318603603427196928), (Int.ofNat 12165485033074971124512214019355967488), (Int.ofNat 23697195600281550384589894286422573056), (Int.ofNat 35217203810627540982360674277431181312), (Int.ofNat 46724850422906818790423418652342616064), (Int.ofNat 58219479847390170170072259124160102400), (Int.ofNat 69700440293103872561335170419707084800), (Int.ofNat 81167083912763074745145689935297118208), (Int.ofNat 92618766944421896646501038565252661248), (Int.ofNat 104054849851716408940900127747359113216), (Int.ofNat 115474697460589812168981282050656960512), (Int.ofNat 126877679094610495654439847980169166848), (Int.ofNat 138263168705365175733425404540901916672), (Int.ofNat 149630545002148473885578916910312980480), (Int.ofNat 160979191577196614242122863131075018752), (Int.ofNat 172308497029748520930017932651284922368), (Int.ofNat 183617855085416514760386012254457298944), (Int.ofNat 236958409769028099034081199208200667136), (Int.ofNat 240446974395635579548758229623771234304), (Int.ofNat 242894756388966812045822518257405394944), (Int.ofNat 244269412946269894580314925920696664064), (Int.ofNat 244538960173320874981867133278930075648), (Int.ofNat 243671780413338268433974213322622369792), (Int.ofNat 241636629352449397962256064219770257408), (Int.ofNat 238402642897994737713851561724109389824), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 32), ([(Int.negSucc 149235946657740736594486860391221559295), (Int.negSucc 142731781376471505585701520747207327743), (Int.negSucc 136224927453127970777903190340200824831), (Int.negSucc 129715775991794151253487866280310472703), (Int.negSucc 123204718302990956344618269913443729407), (Int.negSucc 116692145803939966855647179924444282879), (Int.negSucc 110178449920404073499415495351642095615), (Int.negSucc 103664021987345472423144251167843811327), (Int.negSucc 97149253149846470269972422179891970047), (Int.negSucc 90634534264687313079609197724646244351), (Int.negSucc 84120255802055419956809150524249079807), (Int.negSucc 77606807746991807204201617222822526975), (Int.negSucc 71094579502545774436817702993862328319), (Int.negSucc 64583959791221328714919662076934750207), (Int.negSucc 58075336559708727872402632296483520511), (Int.negSucc 51569096881382142792207168872801894399), (Int.negSucc 45065626861688224573835449737261613055), (Int.negSucc 38565311542614838326107221732551032831), (Int.negSucc 32068534808736654173790476724326105087), (Int.negSucc 25575679294311976406815280987136589823), (Int.negSucc 19087126290116763093841816271783460863), (Int.negSucc 12603255652118312445348939102657970175), (Int.negSucc 6124445711068782551482999190071541759), (Int.ofNat 348926817375669808801765520276717568), (Int.ofNat 6816486921090297912550998045704060928), (Int.ofNat 13277861378865935695034838290672910336), (Int.ofNat 19732678846741930209389385696644431872), (Int.ofNat 26180569942893621640206326139803664384), (Int.ofNat 32621167331468585174539405554509414400), (Int.ofNat 39054105805108825194681961963900108800), (Int.ofNat 45479022366158921792715515917655605248), (Int.ofNat 51895556306034510535537842699777343488), (Int.ofNat 58303349283802333622953679580662071296), (Int.ofNat 64702045402789219528422020679909507072), (Int.ofNat 71091291286402634032866046873423577088), (Int.ofNat 77470736151191731134202278355541164032), (Int.ofNat 83840031879514189653401044723307642880), (Int.ofNat 90198833089706359251911966034348736512), (Int.ofNat 96546797205596382609974963068320350208), (Int.ofNat 102883584523389222248473384402670321664), (Int.ofNat 109208858277237639672558191895556128768), (Int.ofNat 115522284703236317301397416257349746688), (Int.ofNat 121823533101444908880582200232876441600), (Int.ofNat 128112275896597042216303900190809522176), (Int.ofNat 134388188695918417017427516208808198144), (Int.ofNat 140650950346813497969742227999371034624), (Int.ofNat 146900242991004279078993788535010492416), (Int.ofNat 153135752118274833710448235195574255616), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 30), ([(Int.negSucc 216245484013557665731642709556129169407), (Int.negSucc 206820835322328362838116173386730176511), (Int.negSucc 197392290741940193650499370525797646335), (Int.negSucc 187960416989017687978697061501702766591), (Int.negSucc 178525781079316022437801790183711965183), (Int.negSucc 169088950183201503627509843326392074239), (Int.negSucc 159650491483416944858107708777345056767), (Int.negSucc 150210972031133372716530659687445561343), (Int.negSucc 140770958602382549223516421831633403903), (Int.negSucc 131331017555441532968496548706093367295), (Int.negSucc 121891714688407648040035338180712464383), (Int.negSucc 112453615096392637365173666040982274047), (Int.negSucc 103017283031192117390890859748508303359), (Int.negSucc 93583281758479731423448531982912323583), (Int.negSucc 84152173419761497856422953065671294975), (Int.negSucc 74724518891093225874429216944239411199), (Int.negSucc 65300877645986902658891321392274341887), (Int.negSucc 55881807616984226024979457322921230335), (Int.negSucc 46467865059515030605117796765426253823), (Int.negSucc 37059604417278976396872613283969892351), (Int.negSucc 27657578187246421719745319285945270271), (Int.negSucc 18262336787325005309631085104120987647), (Int.negSucc 8874428425359082982110248965746196479), (Int.ofNat 505601031109204522070106817234468864), (Int.ofNat 9877208182984377940491622549913862144), (Int.ofNat 19239852226238803528179795413935587328), (Int.ofNat 28592995077010614732338781284787552256), (Int.ofNat 37936101494607148116063239441043423232), (Int.ofNat 47268639202985116917669844831384371200), (Int.ofNat 56590079010326706654553384788846182400), (Int.ofNat 65899894926711592771567440192291733504), (Int.ofNat 75197564279123249151739484853998977024), (Int.ofNat 84482567825312809853700735575584145408), (Int.ofNat 93754389864806813915902878874763001856), (Int.ofNat 103012518348772503387549548380447309824), (Int.ofNat 112256444985884557653029429567014567936), (Int.ofNat 121485665347620604369706739822745354240), (Int.ofNat 130699678969938982290308418967988862976), (Int.ofNat 139897989454004465107573611996941123584), (Int.ofNat 149080104563105829387952320713873948672), (Int.ofNat 158245536317669344549828639816589246464), (Int.ofNat 167393801087987369295173494316543770624), (Int.ofNat 176524419684090831107984253629811916800), (Int.ofNat 185636917443717627797248930115273883648), (Int.ofNat 194730824316092057537864463396699635712), (Int.ofNat 203805674945513841116007463129555402752), (Int.ofNat 212861008749806133694721329775318663168), (Int.ofNat 221896369998192313192860750709960736768), (Int.ofNat 233939343831527169086873501551732719616), (Int.ofNat 228216648228150054444748014870499164160), (Int.ofNat 221204871646526918552937287864379506688), (Int.ofNat 212874735086158402630010789616766943232), (Int.ofNat 203197370710069580954136937900403589120), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 30), ([(Int.negSucc 79645187616222909795287684610636382207), (Int.negSucc 76174003389398148110544283689614835711), (Int.negSucc 72701384270999093660111462048974503935), (Int.negSucc 69227538987936700475355943233013153791), (Int.negSucc 65752676377294472989055878857263939583), (Int.negSucc 62277005333100607502828427280635658239), (Int.negSucc 58800734753941680825032785579179245567), (Int.negSucc 55324073489945178530816631543634591743), (Int.negSucc 51847230289902281083908474560581730303), (Int.negSucc 48370413748741294612774778702602960895), (Int.negSucc 44893832255071210617650040260247158783), (Int.negSucc 41417693938585007815820956390389710847), (Int.negSucc 37942206618374630088259001508020879359), (Int.negSucc 34467577750334288324904595934605737983), (Int.negSucc 30994014376316985541775135591498776575), (Int.negSucc 27521723072098850173232796182721331199), (Int.negSucc 24050909896886305843457335097387122687), (Int.negSucc 20581780342332338621808212219512487935), (Int.negSucc 17114539282394311448662164039452852223), (Int.negSucc 13649390923752810008234413299756695551), (Int.negSucc 10186538756090230739653969757415145471), (Int.negSucc 6726185503351173880260293131342184447), (Int.negSucc 3268533075493739025010637142470164479), (Int.ofNat 186217479478663590620788678945931264), (Int.ofNat 3637866022714083568141158326200172544), (Int.ofNat 7086213371147769376553733114589872128), (Int.ofNat 10531061343576875935888929945452281856), (Int.ofNat 13972212805963753961132890710377234432), (Int.ofNat 17409471716178207859172416161002291200), (Int.ofNat 20842643168038464317010355360786022400), (Int.ofNat 24271533434650851581251450718759419904), (Int.ofNat 27695950010767673705366820838046695424), (Int.ofNat 31115701654724311211720716713572958208), (Int.ofNat 34530598429324387790502961302739091456), (Int.ofNat 37940451742304163413423662445283508224), (Int.ofNat 41345074385324219899075882505297985536), (Int.ofNat 44744280572750759685679444687836938240), (Int.ofNat 48137885979104454917238604961285144576), (Int.ofNat 51525707776158651875334951770714537984), (Int.ofNat 54907564668634996793461216915197263872), (Int.ofNat 58283276929197772362625542007096868864), (Int.ofNat 61652666432606687066480291629733249024), (Int.ofNat 65015556688817730553356549868014796800), (Int.ofNat 68371772875382739699569072421048680448), (Int.ofNat 71721141868306128193516240995103014912), (Int.ofNat 75063492272831487188907063254766845952), (Int.ofNat 78398654452334704824418402845451091968), (Int.ofNat 81726460557006698950733346090482925568), (Int.ofNat 85046744550923184447501616526749859840), (Int.ofNat 88359342238904053747681126114937274368), (Int.ofNat 91664091291198760504817938753898151936), (Int.ofNat 94960831268522347914691006004033748992), (Int.ofNat 98249403645197995903387132882015223808), (Int.ofNat 101529651831247634352281627028472463360), (Int.ofNat 104801421194342298461273038992078536704), (Int.ofNat 108064559079788874047575178143172919296), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 27), ([(Int.negSucc 155114381488447878091693232968863580159), (Int.negSucc 148354015790386464129293425322481418239), (Int.negSucc 141590855544082890311608194948629790719), (Int.negSucc 134825307259292003824666095399039139839), (Int.negSucc 128057777660337133943661586456174919679), (Int.negSucc 121288673582445242952320455629655244799), (Int.negSucc 114518401869721047008204126269325967359), (Int.negSucc 107747369271891909548559800715842682879), (Int.negSucc 100975982341325896353827084554028974079), (Int.negSucc 94204647330732734755285813623175249919), (Int.negSucc 87433770091001353671532121578725703679), (Int.negSucc 80663755968764261987298026351189032959), (Int.negSucc 73895009705737477707038143773094707199), (Int.negSucc 67127935336284906333749274037903687679), (Int.negSucc 60362936088397239968496001943622123519), (Int.negSucc 53600414282348982319856207762817023999), (Int.negSucc 46840771232360251947587870243170549759), (Int.negSucc 40084407147302519704498185748317470719), (Int.negSucc 33331721033043316124251574015340052479), (Int.negSucc 26583110595883585439803608323367895039), (Int.negSucc 19838972145721877944178464559401533439), (Int.negSucc 13099700501130673954841738003569704959), (Int.negSucc 6365688895388773579870943974103449599), (Int.ofNat 362671116939990200561019322137313280), (Int.ofNat 7084989751925649335591761873867898880), (Int.ofNat 13800879087098351874449368538478018560), (Int.ofNat 20509953151181966506606441304025989120), (Int.ofNat 27211828012325297984823495485963632640), (Int.ofNat 33906121865240655917566431512756224000), (Int.ofNat 40592455116976615273141601197621248000), (Int.ofNat 47270450471324968595548468496385966080), (Int.ofNat 53939733011315546616736902545911316480), (Int.ofNat 60599930280891553895895027394187100160), (Int.ofNat 67250672364536192026313463459605381120), (Int.ofNat 73891591966079797869280125681905172480), (Int.ofNat 80522324484638784382581970093966622720), (Int.ofNat 87142508090144838962522018739440844800), (Int.ofNat 93751783796279086038199814114005483520), (Int.ofNat 100349795532723345521650670849679687680), (Int.ofNat 106936190214679774681420116371376701440), (Int.ofNat 113510617811024701727855926039575265280), (Int.ofNat 120072731410823489452461271676333588480), (Int.ofNat 126622187287796686434824261820481536000), (Int.ofNat 133158644963420369961265076468931624960), (Int.ofNat 139681767267021710709261809687451402240), (Int.ofNat 146191220395737956603048071670047703040), (Int.ofNat 152686673970787734290848095910871695360), (Int.ofNat 159167801093332608135627124721959567360), (Int.ofNat 165634278397197280142792262069046476800), (Int.ofNat 172085786101180047401408604753216143360), (Int.ofNat 178522008057129253831739916499518750720), (Int.ofNat 184942631798702646076930504802529443840), (Int.ofNat 191347348586439047016324602884427612160), (Int.ofNat 192144327331669699985709822599023820800), (Int.ofNat 179687575669498160123967127585411825664), (Int.ofNat 165799513361191159822601589131579490304), (Int.ofNat 150452969746263037368827687981532839936), (Int.ofNat 133621210407798790011620532887434035200), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 27), ([(Int.negSucc 20840198654382828234067664360089583615), (Int.negSucc 19931918179213813197854087985940660223), (Int.negSucc 19023262246012106299015860177466294271), (Int.negSucc 18114285470887217607395310457935888383), (Int.negSucc 17205042498776737147759043338743840767), (Int.negSucc 16295587989518573801269914948316692479), (Int.negSucc 15385976604143395963457476433685774335), (Int.negSucc 14476262991001920884814567282560729087), (Int.negSucc 13566501771928904304143653107513950207), (Int.negSucc 12656747528498880813777524585442312191), (Int.negSucc 11747054788300254371174868628084359167), (Int.negSucc 10837478011172688517766095090426576895), (Int.negSucc 9928071575683048500672502482830622719), (Int.negSucc 9018889765362791491552104679439597567), (Int.negSucc 8109986755404110464817263402970775551), (Int.negSucc 7201416599044125587479492781565542399), (Int.negSucc 6293233214352778829241452988859416575), (Int.negSucc 5385490370892277547964838266663862271), (Int.negSucc 4478241676596739831636731720313602047), (Int.negSucc 3571540564798641011334937962457595903), (Int.negSucc 2665440281218559881443571294739103743), (Int.negSucc 1759993871211826969116855124252164095), (Int.negSucc 855254167143623828367026997386280959), (Int.ofNat 48726224162517080348267442107056128), (Int.ofNat 951894933774360900414985953437810688), (Int.ofNat 1854199842853817718352723350657171456), (Int.ofNat 2755589094712988732105767306093658112), (Int.ofNat 3656011106668360809210559612179185664), (Int.ofNat 4555414581748199873964179594831462400), (Int.ofNat 5453748520216442830844105216281804800), (Int.ofNat 6350962230913088024179251867348369408), (Int.ofNat 7247005342337683648572799924932968448), (Int.ofNat 8141827813622715281075788923185135616), (Int.ofNat 9035379945231741217737628258834317312), (Int.ofNat 9927612389547426931907374510189314048), (Int.ofNat 10818476161074226458662691903973097472), (Int.ofNat 11707922646586013340114196088991252480), (Int.ofNat 12595903614925058789587225519746711552), (Int.ofNat 13482371226709259123929251684777197568), (Int.ofNat 14367278043672360268319844713883500544), (Int.ofNat 15250577037820680797331916674803171328), (Int.ofNat 16132221600369633219494498097218715648), (Int.ofNat 17012165550404993066232431030933913600), (Int.ofNat 17890363143360666517057339793495556096), (Int.ofNat 18766769079092754804511412634595098624), (Int.ofNat 19641338509935268472736311169414856704), (Int.ofNat 20514027048260387683920529573476827136), (Int.ofNat 21384790773983672085622137084325134336), (Int.ofNat 22253586241647217311469459188932935680), (Int.ofNat 23120370487447761042737142117942951936), (Int.ofNat 23985101035695934532301178177188790272), (Int.ofNat 24847735905367264860468292234493558784), (Int.ofNat 25708233616157723238683777967971106816), (Int.ofNat 26566553194264021117616250648495390720), (Int.ofNat 27422654178127206002492655460058923008), (Int.ofNat 28276496623662453169936853350578388992), (Int.ofNat 29128041109323706067434356803201138688), (Int.ofNat 29977248740948114956298598834946179072), (Int.ofNat 30824081156343573505388990760568750080), (Int.ofNat 31668500529417501725457174180038443008), (Int.ofNat 32510469574415729781742506352350068736), (Int.ofNat 33349951549464076244322400789227110400), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 22), ([(Int.negSucc 83009472581302818679413186845577576447), (Int.negSucc 79391662384286351727146713016352899071), (Int.negSucc 75772356684574011454285530803277398015), (Int.negSucc 72151773025890791102096961784934039551), (Int.negSucc 68530129066788022771465094277946671103), (Int.negSucc 64907642525167125866907889667869245439), (Int.negSucc 61284531123680450426854887849468100607), (Int.negSucc 57661012534474299289229463334959448063), (Int.negSucc 54037304324078132738074514547145703423), (Int.negSucc 50413623898659229352786736074798923775), (Int.negSucc 46790188449350438097872607520493666303), (Int.negSucc 43167214897431747931660949163541004287), (Int.negSucc 39544919840462043541797793324765020159), (Int.negSucc 35923519497460674953958940029436821503), (Int.negSucc 32303229655916308153605427481444089855), (Int.negSucc 28684265617553224618869820465820467199), (Int.negSucc 25066842145705628144920263785162211327), (Int.negSucc 21451173412180312984672519548898902015), (Int.negSucc 17837472944996426875762603571957202943), (Int.negSucc 14225953576709963991693154513019994111), (Int.negSucc 10616827392592075411936369827886661631), (Int.negSucc 7010305679830656959340974017125285887), (Int.negSucc 3406598877243575721191203020870778879), (Int.ofNat 194083474715738467647345016579293184), (Int.ofNat 3791532783148697895842976465225252864), (Int.ofNat 7385541451317231922539436188230483968), (Int.ofNat 10975902926664732000123708781191233536), (Int.ofNat 14562411748032993051254937294462779392), (Int.ofNat 18144863592294424921719609215890227200), (Int.ofNat 21723055320253351428069576529045094400), (Int.ofNat 25296785021816397000042909846967681024), (Int.ofNat 28865852060139595955680720251617542144), (Int.ofNat 32430057115336954333313681578627432448), (Int.ofNat 35989202227092643115722803815315931136), (Int.ofNat 39543090836834644011169906944003538944), (Int.ofNat 43091527828373479183472046343890927616), (Int.ofNat 46634319568321667260510788415588925440), (Int.ofNat 50171273945124445772828870949109497856), (Int.ofNat 53702200407725037389618280529609621504), (Int.ofNat 57226910002768091344273998094146732032), (Int.ofNat 60745215411072212454730578563939958784), (Int.ofNat 64256930983225395257538131367238303744), (Int.ofNat 67761872774084089534112552075447500800), (Int.ofNat 71259858576541353431768588114762661888), (Int.ofNat 74750707953686999293275139443913654272), (Int.ofNat 78234242270894648245888842639461056512), (Int.ofNat 81710284725935321296301306984957739008), (Int.ofNat 85178660378871756704021200782762180608), (Int.ofNat 88639196180271628822756856039515095040), (Int.ofNat 92091720999201493220233723374267793408), (Int.ofNat 95536065648954903341838612560678486016), (Int.ofNat 98972062913145983376872516031455690752), (Int.ofNat 102399547569829537630717084386667266048), (Int.ofNat 105818356414524791289175353015308124160), (Int.ofNat 109228328283092948701769035531969101824), (Int.ofNat 112629304072568196930427752624922034176), (Int.ofNat 116021126761330888133482811572160036864), (Int.ofNat 119403641428403627063400386648044732416), (Int.ofNat 115277941483580260773052667945801482240), (Int.ofNat 95397313736123502608803071397105500160), (Int.ofNat 73953926390911870212478697950502977536), (Int.ofNat 50922830739420504355713768877738426368), (Int.ofNat 26279533509098603832796225357284900864), (Int.ofNat 0)], 22), ([(Int.negSucc 702962140297952827294257425980376219647), (Int.negSucc 672324870596045522469339761288383823871), (Int.negSucc 641674936294024263177551923406664892415), (Int.negSucc 611014179651546582566473397727869796351), (Int.negSucc 580344443900671914642349875577910984703), (Int.negSucc 549667572776063349361291439891745341439), (Int.negSucc 518985410052617027956183032538551287807), (Int.negSucc 488299799077520808086810710409859825663), (Int.negSucc 457612582303550869029273281782584705023), (Int.negSucc 426925600825463166963607393369300402175), (Int.negSucc 396240693917003860281055307505969659903), (Int.negSucc 365559698566681794852047299064771903487), (Int.negSucc 334884449021587599549539024153775964159), (Int.negSucc 304216776323166171516993917029768495103), (Int.negSucc 273558507858463411927432840447321440255), (Int.negSucc 242911466900850471408558003671216947199), (Int.negSucc 212277472164365335900016063512762646527), (Int.negSucc 181658337353721622373162394403959996415), (Int.negSucc 151055870721745014786537640121067372543), (Int.negSucc 120471874631761460198485786607759654911), (Int.negSucc 89908145118747424840486854523388690431), (Int.negSucc 59366471459145730465487253715537625087), (Int.negSucc 28848635745014180833728968654722170879), (Int.ofNat 1643587539349931722850495581109878784), (Int.ofNat 32108431933976649520148575810133950464), (Int.ofNat 62544139414838412584286592150607495168), (Int.ofNat 92948960800513361556857168325232295936), (Int.ofNat 123321156152039970384102060453571592192), (Int.ofNat 153658995167819918848948464744870707200), (Int.ofNat 183960757572331264906618423816382054400), (Int.ofNat 214224733498651916823811331637194522624), (Int.ofNat 244449223862317525042888776547768991744), (Int.ofNat 274632540731465553928203243454776475648), (Int.ofNat 304773007687694803217786463964192833536), (Int.ofNat 334868960183211109357181625689696108544), (Int.ofNat 364918745884974676420779088674623062016), (Int.ofNat 394920725016990496974224031401577021440), (Int.ofNat 424873270690838342563612984190494048256), (Int.ofNat 454774769233107904106476911909461295104), (Int.ofNat 484623620500454531889910493936544120832), (Int.ofNat 514418238188465275372274502747117584384), (Int.ofNat 544157050133097282749185900851803193344), (Int.ofNat 573838498602831650224867585672662220800), (Int.ofNat 603461040584637571087071233044893401088), (Int.ofNat 633023148056319144349860957694640259072), (Int.ofNat 662523308258243213376754283579348877312), (Int.ofNat 691960023948355013973510480516987486208), (Int.ofNat 721331813655336912421990830402917367808), (Int.ofNat 750637211917530833062237020265423831040), (Int.ofNat 779874769520003775815621464908898500608), (Int.ofNat 809043053712425263099074235296085180416), (Int.ofNat 838140648430039636837523437617573527552), (Int.ofNat 867166154497926164945982958650154549248), (Int.ofNat 896118189825974597516999859053432668160), (Int.ofNat 924995389602622782968816386391538663424), (Int.ofNat 953796406471263123643536664306254872576), (Int.ofNat 982519910701078301228509170453094334464), (Int.ofNat 1011164590350449361941996932787985186816), (Int.ofNat 1039729151421698221443850063929661194240), (Int.ofNat 1068212318000355919255111042085813223424), (Int.ofNat 1096612832398144693295476132803938091008), (Int.ofNat 1124929455272439193674334585499104051200), (Int.negSucc 42172808173358480448873986879567953919), (Int.negSucc 42172808173358480448873986879567953919)], 23), ([(Int.negSucc 702962140297952827294257425980376219647), (Int.negSucc 672324870596045522469339761288383823871), (Int.negSucc 641674936294024263177551923406664892415), (Int.negSucc 611014179651546582566473397727869796351), (Int.negSucc 580344443900671914642349875577910984703), (Int.negSucc 549667572776063349361291439891745341439), (Int.negSucc 518985410052617027956183032538551287807), (Int.negSucc 488299799077520808086810710409859825663), (Int.negSucc 457612582303550869029273281782584705023), (Int.negSucc 426925600825463166963607393369300402175), (Int.negSucc 396240693917003860281055307505969659903), (Int.negSucc 365559698566681794852047299064771903487), (Int.negSucc 334884449021587599549539024153775964159), (Int.negSucc 304216776323166171516993917029768495103), (Int.negSucc 273558507858463411927432840447321440255), (Int.negSucc 242911466900850471408558003671216947199), (Int.negSucc 212277472164365335900016063512762646527), (Int.negSucc 181658337353721622373162394403959996415), (Int.negSucc 151055870721745014786537640121067372543), (Int.negSucc 120471874631761460198485786607759654911), (Int.negSucc 89908145118747424840486854523388690431), (Int.negSucc 59366471459145730465487253715537625087), (Int.negSucc 28848635745014180833728968654722170879), (Int.ofNat 1643587539349931722850495581109878784), (Int.ofNat 32108431933976649520148575810133950464), (Int.ofNat 62544139414838412584286592150607495168), (Int.ofNat 92948960800513361556857168325232295936), (Int.ofNat 123321156152039970384102060453571592192), (Int.ofNat 153658995167819918848948464744870707200), (Int.ofNat 183960757572331264906618423816382054400), (Int.ofNat 214224733498651916823811331637194522624), (Int.ofNat 244449223862317525042888776547768991744), (Int.ofNat 274632540731465553928203243454776475648), (Int.ofNat 304773007687694803217786463964192833536), (Int.ofNat 334868960183211109357181625689696108544), (Int.ofNat 364918745884974676420779088674623062016), (Int.ofNat 394920725016990496974224031401577021440), (Int.ofNat 424873270690838342563612984190494048256), (Int.ofNat 454774769233107904106476911909461295104), (Int.ofNat 484623620500454531889910493936544120832), (Int.ofNat 514418238188465275372274502747117584384), (Int.ofNat 544157050133097282749185900851803193344), (Int.ofNat 573838498602831650224867585672662220800), (Int.ofNat 603461040584637571087071233044893401088), (Int.ofNat 633023148056319144349860957694640259072), (Int.ofNat 662523308258243213376754283579348877312), (Int.ofNat 691960023948355013973510480516987486208), (Int.ofNat 721331813655336912421990830402917367808), (Int.ofNat 750637211917530833062237020265423831040), (Int.ofNat 779874769520003775815621464908898500608), (Int.ofNat 809043053712425263099074235296085180416), (Int.ofNat 838140648430039636837523437617573527552), (Int.ofNat 867166154497926164945982958650154549248), (Int.ofNat 896118189825974597516999859053432668160), (Int.ofNat 924995389602622782968816386391538663424), (Int.ofNat 953796406471263123643536664306254872576), (Int.ofNat 982519910701078301228509170453094334464), (Int.ofNat 1011164590350449361941996932787985186816), (Int.ofNat 1039729151421698221443850063929661194240), (Int.ofNat 1068212318000355919255111042085813223424), (Int.ofNat 1096612832398144693295476132803938091008), (Int.ofNat 1124929455272439193674334585499104051200), (Int.ofNat 1153160965750060486619306660943863218176), (Int.negSucc 31926850499063157566531585675733499903)], 21)]⟩

set_option maxRecDepth 100000 in
theorem lf_pre0B : bcellPreP profIvB 64 2 hd0B = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_pre1B : bcellPreP profIvB 64 2 hd1B = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c0B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 0) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 0 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c10B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 10) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 10 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c20B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 20) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 10 20 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_c30B : (match rot z0cB z0sB z0cB z0sB, zpow z0cB z0sB (13 + 2 * 30) with
    | (zc, zs), (c, s) => bandCentres2 64 2 [hd0B, hd1B] zc zs 2 30 c s) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_gmB : ([hd0B, hd1B].all fun cl => cl.vecs.all fun v => decide (v.2 ≤ 32)) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lf_coverB : coverOK2 0 5188146770730811392 [hd0B, hd1B] = true := by decide +kernel

theorem lf_precB : ∀ cl ∈ [hd0B, hd1B], bcellPreP profIvB 64 2 cl = true := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact lf_pre0B
  · exact lf_pre1B

set_option maxRecDepth 100000 in
theorem lf_cenB : ∀ cl ∈ [hd0B, hd1B], ∀ (v : List ℤ) (G : ℕ), (v, G) ∈ cl.vecs → ∀ g : ℕ, g < G →
    ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧ vecOK 64 v wu = true := by
  intro cl hcl v G hv g hg
  have hGM : G ≤ 32 := by
    have h1 := List.all_eq_true.1 lf_gmB cl hcl
    have h2 := List.all_eq_true.1 h1 (v, G) hv
    simpa using h2
  have hr : ∃ wu : List (Iz × Iz), wuGood (((13 + 2 * g : ℕ) : ℝ) / 4) 0 wu ∧ wu.length = 64 ∧
      wuCells2 64 g [hd0B, hd1B] wu = true := by
    rcases (show g < 10 ∨ (10 ≤ g ∧ g < 20) ∨ (20 ≤ g ∧ g < 30) ∨ (30 ≤ g ∧ g < 32) by omega) with h | h | h | h
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 0 lf_c0B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 10 lf_c10B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 10 20 lf_c20B g (by omega) (by omega)
    · exact range_sound z0cB z0sB base_cosB base_sinB [hd0B, hd1B] 2 30 lf_c30B g (by omega) (by omega)
  obtain ⟨wu, h1, h2, h3⟩ := hr
  exact ⟨wu, h1, h2, centre_of_wuCells _ cl hcl g wu h3 v G hv hg⟩

/-- the Huber inequality on a ≥ 32 / 9 (b = 1/a ∈ (0, 9/32]), every m ≥ 30, level z ∈ (0, g(0)], ξ ≥ 157/50 -/
theorem lf_mainB : ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, (32 / 9 : ℝ) ≤ a → ∀ z : ℝ, 0 < z → z ≤ WDG234LC.gprof m a 0 →
    ∀ ξ : ℝ, 157 / 50 ≤ ξ → HubCos m a z ξ := by
  intro m hm a h1 z hz hzg ξ hξ
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h1
  have hp0 : vz 0 ≤ 0 := by norm_num [vz, D]
  have hp : vz 0 ≤ 1 / a := le_trans hp0 (le_of_lt (one_div_pos.2 ha))
  have hq0 : 1 / (32 / 9 : ℝ) ≤ vz 5188146770730811392 := by norm_num [vz, D]
  have hq : 1 / a ≤ vz 5188146770730811392 := le_trans (one_div_le_one_div_of_le (by norm_num) h1) hq0
  exact hatleaf_sound [hd0B, hd1B] lf_precB lf_cenB 0 5188146770730811392 lf_coverB m hm a ha hp hq z hz hzg ξ (by linarith)


end WDG234HQ

theorem mo234lfCase1Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro m hm a h1 h2 g z hz hzg ξ hξ
  exact WDG234HQ.lf_main m hm a h1 h2 z hz hzg ξ hξ


theorem mo234lfCase2Proof : OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro m hm a h1 g z hz hzg ξ hξ
  exact WDG234HQ.lf_mainB m hm a h1 z hz hzg ξ hξ


theorem OMA.solution : OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1.H4 :=
  OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1.main mo234lfCase1Proof mo234lfCase2Proof
