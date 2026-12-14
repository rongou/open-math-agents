import OMAStatements.S_mo_272169

/- Crux. Write S = {(t,w) ∈ ℂ² | w⁴ = t(1-t), w ≠ 0}, s = (1/2,1/√2),
and f : X → S for the projective cubic y²z = x(x-z)(x-tz).
There exists an additive map P from integral singular 1-cochains of the fiber
at s to ℤ², zero on every coboundary and nonzero on some cocycle, such that
for every g ∈ π₁(S,s) whose lift to u² = t changes the sign of u there are
a representative loop γ of g, integers p,q with p odd and 4 ∣ p+q, and an
integral matrix M of determinant one, with both diagonal entries 1 mod 4,
M₀₁ = 2q mod 8 and M₁₀ = -2p mod 8, such that for every integral singular
1-cocycle W on Along f γ the periods P of its restriction at 1 are M times
the periods P of its restriction at 0.

In the Lean names below, the period assertion is
∃ P : Periods proj base, (∀ c, IsCoboundary c → P c = 0) ∧
  (∃ c, delta c = 0 ∧ P c ≠ 0) ∧
  ∀ g : FundamentalGroup Curve base, g ∉ H →
    ∃ (γ : Path base base) (A : Mat) (p q : ℤ),
      Path.Homotopic.Quotient.mk γ = g.toPath ∧ Tracks P γ A ∧
      Mark A p q ∧ ¬ 2 ∣ p ∧ 4 ∣ p+q.

The geometric assertions for this specific S and f are
(∃ F : C(Center,ℂ), Separates F) ∧ ConnectedSpace Curve ∧ H ≠ ⊤ ∧
  ∃ B : BaseAtlas Curve 1 3, Nonempty (PolarizedFamily B proj 3 1). -/

open OMA.S_mo_272169
open Matrix
noncomputable section
namespace Legendre

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Vec := Fin 2 → ℤ

structure Mark (A : Mat) (p q : ℤ) : Prop where
  det : A.det = 1
  a : 4 ∣ A 0 0 - 1
  d : 4 ∣ A 1 1 - 1
  b : 8 ∣ A 0 1 - 2*q
  c : 8 ∣ A 1 0 + 2*p

lemma mark_one : Mark 1 0 0 := by
  constructor <;> simp

lemma mark_mul {A B : Mat} {p q r s : ℤ} (h : Mark A p q) (k : Mark B r s) :
    Mark (A * B) (p+r) (q+s) := by
  have hd := h.det
  have kd := k.det
  obtain ⟨a, ha⟩ := h.a
  obtain ⟨b, hb⟩ := h.b
  obtain ⟨c, hc⟩ := h.c
  obtain ⟨d, hd'⟩ := h.d
  obtain ⟨e, he⟩ := k.a
  obtain ⟨f, hf⟩ := k.b
  obtain ⟨g, hg⟩ := k.c
  obtain ⟨i, hi⟩ := k.d
  have hb' : A 0 1 = 8*b+2*q := by omega
  have hc' : A 1 0 = 8*c-2*p := by omega
  have hf' : B 0 1 = 8*f+2*s := by omega
  have hg' : B 1 0 = 8*g-2*r := by omega
  constructor
  · rw [det_mul, hd, kd, one_mul]
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_iff_eq_add.mp ha,
      sub_eq_iff_eq_add.mp hd', sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp hi,
      hb', hc', hf', hg']
  · exact ⟨4*a*e+a+e+(4*b+q)*(4*g-r), by ring⟩
  · exact ⟨4*d*i+d+i+(4*c-p)*(4*f+s), by ring⟩
  · exact ⟨b+f+a*(4*f+s)+(4*b+q)*i, by ring⟩
  · exact ⟨c+g+(4*c-p)*e+d*(4*g-r), by ring⟩

lemma trace_large {A : Mat} {p q : ℤ} (h : Mark A p q)
    (hp : ¬ 2 ∣ p) (hs : 4 ∣ p+q) : 2 < |A.trace| := by
  obtain ⟨a, ha⟩ := h.a
  obtain ⟨d, hd⟩ := h.d
  obtain ⟨b, hb⟩ := h.b
  obtain ⟨c, hc⟩ := h.c
  obtain ⟨s, hs⟩ := hs
  have ht := h.det
  rw [det_fin_two] at ht
  have ha' : A 0 0 = 4*a+1 := by omega
  have hd' : A 1 1 = 4*d+1 := by omega
  have hb' : A 0 1 = 8*b+2*(4*s-p) := by omega
  have hc' : A 1 0 = 8*c-2*p := by omega
  let t := p / 2
  have hp' : p = 2*t+1 := by unfold t; omega
  have hu : A.trace = 6 + 16 * ((2*b+2*s-t)*(2*c-t) - b - s - c + t - a*d) := by
    rw [trace_fin_two, ha', hd']
    rw [ha', hd', hb', hc', hp'] at ht
    linear_combination ht
  by_contra! hsmall
  have := abs_le.mp hsmall
  omega

lemma tr_rec (A B : Mat) (hd : A.det = 1) :
    (B * A * A).trace + B.trace = A.trace * (B * A).trace := by
  rw [det_fin_two] at hd
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(B 0 0 + B 1 1) * hd

lemma growing {A : Mat} (hd : A.det = 1) (ht : 2 < |A.trace|) (n : ℕ) :
    2 ≤ |(A^n).trace| ∧ |(A^n).trace| < |(A^(n+1)).trace| := by
  induction n with
  | zero => simpa [trace_fin_two] using And.intro (le_refl (2 : ℤ)) ht
  | succ n ih =>
    have h : (A^(n+1+1)).trace + (A^n).trace = A.trace * (A^(n+1)).trace := by
      simpa only [pow_succ] using tr_rec A (A^n) hd
    have b := abs_add_le (A^(n+1+1)).trace (A^n).trace
    rw [h, abs_mul] at b
    exact ⟨by omega, by nlinarith [abs_nonneg (A^(n+1)).trace]⟩

lemma no_fixed {A : Mat} (hd : A.det = 1) (ht : 2 < |A.trace|) {m : ℕ} (hm : 0 < m)
    {v : Vec} (hv : (A^m).mulVec v = v) : v = 0 := by
  have e : (A^m - 1).det = (A^m).det + 1 - (A^m).trace := by
    simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.one_apply]
    norm_num
    ring
  have e' : (A^m - 1).det ≠ 0 := by
    rw [e, det_pow, hd, one_pow]
    cases m with
    | zero => omega
    | succ n =>
      have h := growing hd ht n
      change (1 : ℤ) + 1 - (A^(n+1)).trace ≠ 0
      intro e0
      have he : (A^(n+1)).trace = 2 := by omega
      rw [he, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
      omega
  apply Matrix.eq_zero_of_mulVec_eq_zero e'
  rw [sub_mulVec, one_mulVec, hv, sub_self]

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
  {f : X → S} {s : S}

abbrev Periods (f : X → S) (s : S) := Cochain (Fiber f s) 1 →+ Vec

def Tracks (P : Periods f s) (γ : Path s s) (A : Mat) : Prop :=
  ∀ W : Cochain (Along f γ) 1, delta W = 0 →
    P (pull (inclusion f γ 1 γ.target) W) =
      A.mulVec (P (pull (inclusion f γ 0 γ.source) W))

lemma pull_closed {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (u : C(Y, Z)) {W : Cochain Z 1} (h : delta W = 0) : delta (pull u W) = 0 := by
  funext σ
  exact congrFun h (u.comp σ)

def part {γ η : Path s s} (f : X → S) (u : C(unitInterval, unitInterval))
    (h : ∀ t, γ (u t) = η t) : C(Along f η, Along f γ) :=
  ⟨fun z => ⟨(u z.val.1, z.val.2), z.property.trans (h _).symm⟩, by fun_prop⟩

def firstHalf : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩, by fun_prop⟩

def lastHalf : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩,
    by fun_prop⟩

lemma trans_first {s' : S} (γ : Path s s') (η : Path s' s) (t : unitInterval) :
    γ.trans η (firstHalf t) = γ t := by
  rw [Path.trans_apply, dif_pos (show (firstHalf t).val ≤ 1 / 2 by
    change t.val / 2 ≤ 1 / 2
    linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change 2 * (t.val / 2) = t.val
  ring

lemma trans_last {s' : S} (γ : Path s s') (η : Path s' s) (t : unitInterval) :
    γ.trans η (lastHalf t) = η t := by
  rw [Path.trans_apply]
  split
  · rename_i h
    change (t.val + 1) / 2 ≤ 1 / 2 at h
    have ht : t = 0 := Subtype.ext (show t.val = 0 by linarith [t.property.1])
    subst t
    rw [η.source]
    refine Eq.trans ?_ γ.target
    congr 1
    apply Subtype.ext
    change 2 * ((0 + 1) / 2) = (1 : ℝ)
    ring
  · congr 1
    apply Subtype.ext
    change 2 * ((t.val + 1) / 2) - 1 = t.val
    ring

lemma part_restrict {γ η : Path s s} {u : C(unitInterval, unitInterval)}
    (h : ∀ t, γ (u t) = η t) (t v : unitInterval) (ht : η t = s) (hv : γ v = s)
    (hu : u t = v) (W : Cochain (Along f γ) 1) :
    pull (inclusion f η t ht) (pull (part f u h) W) = pull (inclusion f γ v hv) W := by
  subst v
  rfl

lemma tracks_mul {P : Periods f s} {γ η : Path s s} {A B : Mat}
    (h : Tracks P γ A) (k : Tracks P η B) : Tracks P (γ.trans η) (B * A) := by
  intro W hw
  let l := part f firstHalf (trans_first γ η)
  let r := part f lastHalf (trans_last γ η)
  have left := h _ (pull_closed l hw)
  have right := k _ (pull_closed r hw)
  have he : firstHalf 1 = lastHalf 0 := by
    apply Subtype.ext
    change (1 : ℝ) / 2 = (0 + 1) / 2
    ring
  have hi : γ.trans η (lastHalf 0) = s := (trans_last γ η _).trans η.source
  unfold l at left
  unfold r at right
  rw [part_restrict _ _ _ _ hi he, part_restrict _ _ 0 _ (γ.trans η).source
    (by apply Subtype.ext; change (0 : ℝ)/2 = 0; ring)] at left
  rw [part_restrict _ _ 1 _ (γ.trans η).target
    (by apply Subtype.ext; change ((1 : ℝ)+1)/2 = 1; ring),
    part_restrict _ _ _ _ hi rfl, left, mulVec_mulVec] at right
  exact right

lemma tracks_pow {P : Periods f s} {γ : Path s s} {A : Mat}
    {g : FundamentalGroup S s} (e : Path.Homotopic.Quotient.mk γ = g.toPath)
    (h : Tracks P γ A) (m : ℕ) (hm : 0 < m) :
    ∃ η : Path s s, Path.Homotopic.Quotient.mk η = (g^m).toPath ∧ Tracks P η (A^m) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨γ, by simpa, by simpa⟩
    obtain ⟨η, he, ht⟩ := ih (by omega)
    refine ⟨η.trans γ, ?_, ?_⟩
    · rw [Path.Homotopic.Quotient.mk_trans, he, e, pow_succ']
      rfl
    · rw [pow_succ']
      exact tracks_mul ht h

lemma obstruction {r d : ℕ} {e : C(Fiber f s, Projective r)} {g : FundamentalGroup S s}
    (hq : QuasiUnipotent f e d 1 g) (P : Periods f s)
    (hP : ∀ c, IsCoboundary c → P c = 0)
    (hne : ∃ c, delta c = 0 ∧ P c ≠ 0)
    {γ : Path s s} {A : Mat} {p q : ℤ}
    (he : Path.Homotopic.Quotient.mk γ = g.toPath)
    (ht : Tracks P γ A) (ha : Mark A p q) (hp : ¬ 2 ∣ p) (hs : 4 ∣ p+q) : False := by
  obtain ⟨m, k, hm, _, H⟩ := hq
  obtain ⟨η, hη, hT⟩ := tracks_pow he ht m hm
  obtain ⟨u, hu, hnu⟩ := hne
  obtain ⟨c, hc, htr, hz⟩ := H η hη u ⟨hu, Or.inl le_rfl⟩
  have aux (j : ℕ) (hj : j ≤ k) : P (c j) = 0 := by
    induction hj using Nat.decreasingInduction with
    | self => exact hP _ hz
    | of_succ j hj ih =>
      obtain ⟨W, hW, h0, h1⟩ := htr j hj
      have l := hP _ h0
      have r := hP _ h1
      rw [map_sub, sub_eq_zero] at l
      rw [map_sub, sub_eq_zero, map_add, ih, add_zero] at r
      exact no_fixed ha.det (trace_large ha hp hs) hm (by rw [← l, ← hT W hW, r, l])
  exact hnu (hc ▸ aux 0 (Nat.zero_le _))

lemma fail_generation {a m r d : ℕ} {B : BaseAtlas S a m}
    (F : PolarizedFamily B f r d) (H : Subgroup (FundamentalGroup S s)) (hH : H ≠ ⊤)
    (P : Periods f s) (hP : ∀ c, IsCoboundary c → P c = 0)
    (hne : ∃ c, delta c = 0 ∧ P c ≠ 0)
    (mon : ∀ g : FundamentalGroup S s, g ∉ H →
      ∃ (γ : Path s s) (A : Mat) (p q : ℤ), Path.Homotopic.Quotient.mk γ = g.toPath ∧
        Tracks P γ A ∧ Mark A p q ∧ ¬ 2 ∣ p ∧ 4 ∣ p+q)
    (ex : ∃ (n : ℕ) (g : Fin n → FundamentalGroup S s),
      Subgroup.closure (Set.range g) = ⊤ ∧ ∀ l, F.actsQuasiUnipotently 1 (g l)) : False := by
  obtain ⟨n, g, hg, h⟩ := ex
  apply hH
  apply top_unique
  rw [← hg, Subgroup.closure_le]
  rintro _ ⟨l, rfl⟩
  by_contra hn
  obtain ⟨γ, A, p, q, he, ht, ha, hp, hs⟩ := mon (g l) hn
  obtain ⟨j, hj⟩ := B.cover s
  exact obstruction (h l j hj) P hP hne he ht ha hp hs

open Topology
open scoped Real

def root (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

lemma root_sq {z : ℂ} (hz : z ≠ 0) : root z ^ 2 = z := by
  rw [root, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

abbrev Curve := {z : ℂ × ℂ // z.2 ^ 4 = z.1 * (1-z.1) ∧ z.2 ≠ 0}

def t (z : Curve) : ℂ := z.val.1
def w (z : Curve) : ℂ := z.val.2

lemma ct : Continuous t := continuous_subtype_val.fst
lemma cw : Continuous w := continuous_subtype_val.snd
lemma w4 (z : Curve) : w z ^ 4 = t z * (1-t z) := z.property.1
lemma wn (z : Curve) : w z ≠ 0 := z.property.2
lemma tn (z : Curve) : t z ≠ 0 :=
  (mul_ne_zero_iff.mp ((w4 z) ▸ pow_ne_zero 4 (wn z) : t z * (1-t z) ≠ 0)).1
lemma un (z : Curve) : 1 - t z ≠ 0 :=
  (mul_ne_zero_iff.mp ((w4 z) ▸ pow_ne_zero 4 (wn z) : t z * (1-t z) ≠ 0)).2

def base : Curve :=
  ⟨(1/2, root (1/2)), by
    have h := root_sq (show (1:ℂ)/2 ≠ 0 by norm_num)
    change root (1/2) ^ 4 = (1:ℂ)/2*(1-1/2) ∧ root (1/2) ≠ 0
    constructor
    · rw [show 4 = 2 * 2 by rfl, pow_mul, h]
      norm_num
    · intro e
      rw [e] at h
      norm_num at h⟩

def cubic (z : Curve) (v : Aff 3) : ℂ :=
  v 1 ^ 2 * v 2 - v 0 * (v 0 - v 2) * (v 0 - t z * v 2)

abbrev Total := {x : Curve × Projective 3 //
  ∃ v : VectorRep 3, line v = x.2 ∧ cubic x.1 v.val = 0}

def proj (x : Total) : Curve := x.val.1

def affineVec (x y : ℂ) : VectorRep 3 :=
  ⟨![x, y, 1], fun h => one_ne_zero (congrFun h 2)⟩

def origin : Total :=
  ⟨(base, line (affineVec 0 0)), affineVec 0 0, rfl, by simp [cubic, affineVec]⟩

abbrev Nz := {z : ℂ // z ≠ 0}
def tMap : C(Curve, Nz) := ⟨fun x => ⟨t x, tn x⟩, ct.subtype_mk _⟩

def fixes (x : Nz) (g : FundamentalGroup Nz x) : Prop :=
  ∀ e, Complex.exp ((Complex.isCoveringMap_exp.monodromy g.toPath e).val / 2) =
    Complex.exp (e.val / 2)

def evenLoops (x : Nz) : Subgroup (FundamentalGroup Nz x) where
  carrier := {g | fixes x g}
  one_mem' := by
    intro e
    change Complex.exp ((Complex.isCoveringMap_exp.monodromy
      (Path.Homotopic.Quotient.refl x) e).val / 2) = _
    rw [IsCoveringMap.monodromy_refl]
    rfl
  mul_mem' := by
    intro a b ha hb e
    change Complex.exp ((Complex.isCoveringMap_exp.monodromy
      (b.toPath.trans a.toPath) e).val / 2) = _
    rw [IsCoveringMap.monodromy_trans_apply]
    exact (ha _).trans (hb _)
  inv_mem' := by
    intro a ha e
    have he : Complex.isCoveringMap_exp.monodromy a.toPath
        (Complex.isCoveringMap_exp.monodromy (a⁻¹).toPath e) = e := by
      rw [← IsCoveringMap.monodromy_trans_apply]
      change Complex.isCoveringMap_exp.monodromy (a * a⁻¹).toPath e = e
      rw [mul_inv_cancel]
      exact congrFun (Complex.isCoveringMap_exp.monodromy_refl (x := x)) e
    exact (ha _).symm.trans (congrArg (fun z => Complex.exp (z.val / 2)) he)

def H : Subgroup (FundamentalGroup Curve base) :=
  (evenLoops (tMap base)).comap (FundamentalGroup.map tMap base)

lemma missing_log (γ : Path base base)
    (h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∉ H) :
    ∃ L : C(unitInterval, ℂ), (∀ i, Complex.exp (L i) = t (γ i)) ∧
      Complex.exp (L 1 / 2) ≠ Complex.exp (L 0 / 2) := by
  change ¬ ∀ e, Complex.exp ((Complex.isCoveringMap_exp.monodromy
    (Path.Homotopic.Quotient.mk (γ.map tMap.continuous)) e).val / 2) =
      Complex.exp (e.val / 2) at h
  push Not at h
  obtain ⟨e, he⟩ := h
  let u := (γ.map tMap.continuous).toContinuousMap
  have h0 : u 0 = (⟨Complex.exp e.val, Complex.exp_ne_zero _⟩ : Nz) :=
    (γ.map tMap.continuous).source.trans (Eq.symm e.property)
  refine ⟨Complex.isCoveringMap_exp.liftPath u e.val h0, fun i => ?_, ?_⟩
  · exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts u e.val h0) i)
  · rw [IsCoveringMap.liftPath_zero]
    exact he

lemma exists_log (a : C(unitInterval, ℂ))
    (ha : ∀ i, a i ≠ 0) : ∃ L : C(unitInterval, ℂ), ∀ i, Complex.exp (L i) = a i := by
  let u : C(unitInterval, Nz) := ⟨fun i => ⟨a i, ha i⟩, a.continuous.subtype_mk _⟩
  have h0 : u 0 = (⟨Complex.exp (Complex.log (a 0)), Complex.exp_ne_zero _⟩ : Nz) :=
    Subtype.ext (Complex.exp_log (ha 0)).symm
  refine ⟨Complex.isCoveringMap_exp.liftPath u _ h0, fun i => ?_⟩
  exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts u _ h0) i)

def turn : ℂ := 2 * Real.pi * Complex.I

lemma turn_ne : turn ≠ 0 := by
  unfold turn
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma wind {L : C(unitInterval, ℂ)}
    (hne : Complex.exp (L 1 / 2) ≠ Complex.exp (L 0 / 2))
    {p : ℤ} (he : L 1 = L 0 + p * turn) : ¬ 2 ∣ p := by
  rintro ⟨n, rfl⟩
  apply hne
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n, ?_⟩
  rw [he]
  push_cast
  unfold turn
  ring

structure Frame (J : Type) where
  v : J → Vec
  l : ℂ
  r : ℂ

namespace Frame
variable {J : Type} {a b c : Frame J}

def Linked (a b : Frame J) : Prop :=
  ∃ (A : Mat) (p q : ℤ), Mark A p q ∧ b.l = a.l + p * turn ∧ b.r = a.r + q * turn ∧
    ∀ j, b.v j = A.mulVec (a.v j)

lemma refl (a : Frame J) : Linked a a :=
  ⟨1, 0, 0, mark_one, by simp, by simp, by simp⟩

lemma Linked.trans (h : Linked a b) (k : Linked b c) : Linked a c := by
  obtain ⟨A, p, q, ha, hl, hr, hv⟩ := h
  obtain ⟨B, r, s, hb, hi, hj, hu⟩ := k
  refine ⟨B * A, r+p, s+q, mark_mul hb ha, ?_, ?_, fun j => ?_⟩
  · rw [hi, hl, Int.cast_add]
    ring
  · rw [hj, hr, Int.cast_add]
    ring
  · rw [hu, hv, mulVec_mulVec]

lemma Linked.symm (h : Linked a b) : Linked b a := by
  obtain ⟨A, p, q, ha, hl, hr, hv⟩ := h
  let B : Mat := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hd := ha.det
  rw [det_fin_two] at hd
  have he : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hb : Mark B (-p) (-q) := by
    refine ⟨?_, ha.d, ha.a, ?_, ?_⟩
    · simp [det_fin_two, B]
      linarith
    · change 8 ∣ -A 0 1 - 2 * -q
      have := ha.b
      omega
    · change 8 ∣ -A 1 0 + 2 * -p
      have := ha.c
      omega
  refine ⟨B, -p, -q, hb, ?_, ?_, fun j => ?_⟩
  · rw [hl, Int.cast_neg]
    ring
  · rw [hr, Int.cast_neg]
    ring
  · rw [hv, mulVec_mulVec, he, one_mulVec]

open Filter
lemma global_link {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (D : Y → Frame J) (hl : ∀ i, ∀ᶠ j in 𝓝 i, Linked (D i) (D j)) (x y : Y) :
    Linked (D x) (D y) := by
  let U := {i | Linked (D x) (D i)}
  have h : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro i hi
      filter_upwards [hl i] with j hj
      exact fun he => hi (Linked.trans he hj.symm)
    · rw [isOpen_iff_mem_nhds]
      intro i hi
      filter_upwards [hl i] with j hj
      exact Linked.trans hi hj
  show y ∈ U
  rw [h.eq_univ ⟨x, refl _⟩]
  trivial

end Frame

lemma local_log {Y : Type} [TopologicalSpace Y] {i : Y}
    {u : Y → ℂ} (hc : ContinuousAt u i) (h : ∀ᶠ j in 𝓝 i, Complex.exp (u j) = 1) :
    ∀ᶠ j in 𝓝 i, u j = u i := by
  obtain ⟨U, ho, hi, hu⟩ :=
    Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (u i)
  filter_upwards [hc (ho.mem_nhds hi), h] with j hj hk
  exact hu hj hi (Subtype.ext (hk.trans h.self_of_nhds.symm))

open Filter

def lr (z : ℂ) := Complex.log (-z) + Real.pi * Complex.I
def rr (z : ℂ) := Complex.log (-z) - Real.pi * Complex.I

lemma lr_log {z : ℂ} (hi : z.im ≠ 0) :
    lr z = Complex.log z + (if 0 < z.im then 0 else turn) := by
  rcases lt_or_gt_of_ne hi with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    apply Complex.ext <;> simp [lr, turn, Complex.log_re, Complex.log_im,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg h] <;> ring
  · rw [if_pos h]
    apply Complex.ext <;> simp [lr, turn, Complex.log_re, Complex.log_im,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos h] <;> ring

lemma rr_log {z : ℂ} (hi : z.im ≠ 0) :
    rr (1-z) = Complex.log (1-z) - (if 0 < z.im then 0 else turn) := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hm : 0 < (1-z).im := by simpa using h
    rw [if_neg (not_lt.mpr h.le)]
    unfold rr
    have he : Complex.log (-(1-z)) = Complex.log (1-z) - Real.pi * Complex.I := by
      apply Complex.ext <;> simp only [Complex.log_re, Complex.log_im, norm_neg, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hm] <;> ring
    rw [he, turn]
    ring
  · have hm : (1-z).im < 0 := by simpa using h
    rw [if_pos h]
    unfold rr
    have he : Complex.log (-(1-z)) = Complex.log (1-z) + Real.pi * Complex.I := by
      apply Complex.ext <;> simp only [Complex.log_re, Complex.log_im, norm_neg, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hm] <;> ring
    rw [he]
    ring

lemma exp_lr {z : ℂ} (h : z ≠ 0) : Complex.exp (lr z) = z := by
  rw [lr, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr h), Complex.exp_pi_mul_I]
  ring

lemma exp_rr {z : ℂ} (h : z ≠ 0) : Complex.exp (rr z) = z := by
  rw [rr, Complex.exp_sub, Complex.exp_log (neg_ne_zero.mpr h), Complex.exp_pi_mul_I]
  ring

abbrev Time := ↥unitInterval

def Slit (z : ℂ) := z ∈ Complex.slitPlane

lemma slit_alt {z : ℂ} (h : ¬ Slit z) (hn : z ≠ 0) : Slit (-z) := by
  simp only [Slit, Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not,
    Complex.neg_re, Complex.neg_im] at *
  exact Or.inl (neg_pos.mpr (lt_of_le_of_ne h.1 (fun he => hn (Complex.ext he h.2))))

lemma both_slit {z : ℂ} (h : Slit z) (k : Slit (-z)) : z.im ≠ 0 := by
  simp only [Slit, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im] at *
  intro e
  rcases h with h | h
  · rcases k with k | k
    · linarith
    · simp [e] at k
  · exact h e

lemma slit_far {z : ℂ} (h : ¬ Slit z) : Slit (1-z) := by
  simp only [Slit, Complex.mem_slitPlane_iff, not_or, not_lt, Complex.sub_re,
    Complex.one_re] at *
  exact Or.inl (by linarith [h.1])

structure Edges (J : Type) (z : Time → ℂ) where
  a : Time → J → ℤ
  b : Time → J → ℤ
  c : Time → J → ℤ
  d : Time → J → ℤ
  ac : ∀ i, Slit (1-z i) → ∀ᶠ j in 𝓝 i, a j = a i
  bc : ∀ i, Slit (z i) → ∀ᶠ j in 𝓝 i, b j = b i
  cc : ∀ i, Slit (-z i) → ∀ᶠ j in 𝓝 i, c j = c i
  dc : ∀ i, Slit (-(1-z i)) → ∀ᶠ j in 𝓝 i, d j = d i
  tri : ∀ i, (z i).im ≠ 0 → ∀ j,
    c i j = (if 0 < (z i).im then a i j + b i j else b i j - a i j) ∧
    d i j = (if 0 < (z i).im then a i j + b i j else a i j - b i j)

namespace Edges
variable {J : Type} {z : Time → ℂ} (E : Edges J z) (L R : C(Time, ℂ))

def mid (i : Time) : Frame J :=
  ⟨fun j => ![E.a i j, -E.b i j], L i - Complex.log (z i), R i - Complex.log (1-z i)⟩

def left (i : Time) : Frame J :=
  ⟨fun j => ![E.a i j, E.a i j - E.c i j], L i - lr (z i), R i - Complex.log (1-z i)⟩

def right (i : Time) : Frame J :=
  ⟨fun j => ![E.d i j - E.b i j, -E.b i j], L i - Complex.log (z i), R i - rr (1-z i)⟩

lemma to_left (i : Time) (h : (z i).im ≠ 0) :
    Frame.Linked (E.mid L R i) (E.left L R i) := by
  by_cases hi : 0 < (z i).im
  · refine ⟨1, 0, 0, mark_one, by simp [left, mid, lr_log h, hi], by simp [left, mid],
      fun j => ?_⟩
    simp [left, mid, (E.tri i h j).1, hi]
  · refine ⟨!![1, 0; 2, 1], -1, 0, ?_, ?_, by simp [left, mid], fun j => ?_⟩
    · constructor <;> norm_num [det_fin_two]
    · simp [left, mid, lr_log h, hi]
      ring
    · ext k
      fin_cases k <;> simp [left, mid, (E.tri i h j).1, hi, mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring

lemma to_right (i : Time) (h : (z i).im ≠ 0) :
    Frame.Linked (E.mid L R i) (E.right L R i) := by
  by_cases hi : 0 < (z i).im
  · refine ⟨1, 0, 0, mark_one, by simp [right, mid], by simp [right, mid, rr_log h, hi],
      fun j => ?_⟩
    simp [right, mid, (E.tri i h j).2, hi]
  · refine ⟨!![1, 2; 0, 1], 0, 1, ?_, by simp [right, mid], ?_, fun j => ?_⟩
    · constructor <;> norm_num [det_fin_two]
    · simp [right, mid, rr_log h, hi]
      ring
    · ext k
      fin_cases k <;> simp [right, mid, (E.tri i h j).2, hi, mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring

open Classical in
def frame (i : Time) : Frame J :=
  if Slit (z i) then
    if Slit (1-z i) then E.mid L R i else E.right L R i
  else E.left L R i

lemma local_diff {u : Time → ℂ} {i : Time} {f : ℂ → ℂ}
    (h : ∀ j, Complex.exp (L j) = u j) (hf : ∀ a, a ≠ 0 → Complex.exp (f a) = a)
    (hc : ContinuousAt (fun j => f (u j)) i) :
    ∀ᶠ j in 𝓝 i, L j - f (u j) = L i - f (u i) := by
  apply local_log (L.continuous.continuousAt.sub hc)
  filter_upwards with j
  have hn : u j ≠ 0 := (h j).symm ▸ Complex.exp_ne_zero (L j)
  rw [Pi.sub_apply, Complex.exp_sub, hf _ hn, h, div_self hn]

lemma nearby {u : Time → ℂ} (hu : Continuous u) {i : Time} (hi : Slit (u i)) :
    ∀ᶠ j in 𝓝 i, Slit (u j) :=
  hu.continuousAt (Complex.isOpen_slitPlane.mem_nhds hi)

lemma near_link (hc : Continuous z) (hl : ∀ i, Complex.exp (L i) = z i)
    (hr : ∀ i, Complex.exp (R i) = 1-z i) (i : Time) :
    ∀ᶠ j in 𝓝 i, Frame.Linked (E.frame L R i) (E.frame L R j) := by
  have hd : Continuous (fun j => 1 - z j) := continuous_const.sub hc
  have hn : z i ≠ 0 := by rw [← hl]; exact Complex.exp_ne_zero _
  have hm : 1-z i ≠ 0 := by rw [← hr]; exact Complex.exp_ne_zero _
  have la (h : Slit (z i)) := local_diff L hl (f := Complex.log) (fun _ => Complex.exp_log)
    (hc.continuousAt.clog h)
  have rb (h : Slit (1-z i)) := local_diff R hr (f := Complex.log) (fun _ => Complex.exp_log)
    (hd.continuousAt.clog h)
  by_cases h : Slit (z i)
  · by_cases k : Slit (1-z i)
    · filter_upwards [nearby hc h, nearby hd k, E.ac i k, E.bc i h, la h, rb k]
        with j hj kj aj bj lj rj
      simp only [frame, if_pos h, if_pos hj, if_pos k, if_pos kj, mid, aj, bj, lj, rj]
      exact Frame.refl _
    · have u := slit_alt k hm
      have rr' := local_diff R hr (f := rr) (fun _ => exp_rr)
        ((hd.neg.continuousAt.clog u).sub continuousAt_const)
      filter_upwards [nearby hc h, nearby hd.neg u, E.dc i u, E.bc i h, la h, rr']
        with j hj uj dj bj lj rj
      have eq : E.right L R i = E.right L R j := by
        unfold right
        change R j - rr (1-z j) = R i - rr (1-z i) at rj
        rw [dj, bj, lj, rj]
      simp only [frame, if_pos h, if_neg k, if_pos hj]
      rw [eq]
      split
      · rename_i kj
        exact (E.to_right L R j (by simpa using both_slit kj uj)).symm
      · exact Frame.refl _
  · have u := slit_alt h hn
    have k := slit_far h
    have ll' := local_diff L hl (f := lr) (fun _ => exp_lr)
      ((hc.neg.continuousAt.clog u).add continuousAt_const)
    filter_upwards [nearby hc.neg u, nearby hd k, E.ac i k, E.cc i u, ll', rb k]
      with j uj kj aj cj lj rj
    have eq : E.left L R i = E.left L R j := by
      unfold left
      change L j - lr (z j) = L i - lr (z i) at lj
      rw [aj, cj, lj, rj]
    simp only [frame, if_neg h, if_pos kj]
    rw [eq]
    split
    · rename_i hj
      exact (E.to_left L R j (both_slit hj uj)).symm
    · exact Frame.refl _

end Edges

abbrev ClosedOne (Y : Type) [TopologicalSpace Y] := {W : Cochain Y 1 // delta W = 0}

abbrev Test (γ : Path base base) := ClosedOne (Along proj γ)

def agrees (P : Periods proj base) (γ : Path base base)
    (E : Edges (Test γ) (t ∘ γ)) : Prop :=
  ∀ i (hi : γ i = base) (W : Test γ),
    ![E.a i W, -E.b i W] = P (pull (inclusion proj γ i hi) W.val)

lemma slit_base : Slit (t base) ∧ Slit (1-t base) := by
  change Slit (1/2) ∧ Slit (1-1/2)
  norm_num [Slit, Complex.mem_slitPlane_iff, div_eq_mul_inv]

lemma tracking (P : Periods proj base)
    (E0 : ∀ γ : Path base base, ∃ E : Edges (Test γ) (t ∘ γ), agrees P γ E)
    (g : FundamentalGroup Curve base) (hg : g ∉ H) :
    ∃ (γ : Path base base) (A : Mat) (p q : ℤ), Path.Homotopic.Quotient.mk γ = g.toPath ∧
        Tracks P γ A ∧ Mark A p q ∧ ¬ 2 ∣ p ∧ 4 ∣ p+q := by
  obtain ⟨γ, e⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∉ H := by
    rw [e]
    exact hg
  obtain ⟨L, hl, hne⟩ := missing_log γ h
  obtain ⟨V, hv⟩ := exists_log ⟨w ∘ γ, cw.comp γ.continuous⟩ fun i => wn (γ i)
  change ∀ i, Complex.exp (V i) = w (γ i) at hv
  let R : C(Time, ℂ) := ⟨fun i => 4 * V i - L i, by fun_prop⟩
  have hr (i : Time) : Complex.exp (R i) = 1 - t (γ i) := by
    change Complex.exp (4 * V i - L i) = _
    rw [Complex.exp_sub, hl, div_eq_iff (tn _), mul_comm (1 - _), ← w4,
      ← hv, ← Complex.exp_nat_mul]
    norm_num
  obtain ⟨E, he⟩ := E0 γ
  have lk := Frame.global_link _ (E.near_link L R (ct.comp γ.continuous) hl hr) 0 1
  have ep (i : Time) (hi : γ i = base) :
      E.frame L R i = E.mid L R i := by
    have hi' : (t ∘ γ) i = t base := congrArg t hi
    unfold Edges.frame
    split
    · split
      · rfl
      · rename_i hh
        exact False.elim (hh (hi'.symm ▸ slit_base.2))
    · rename_i hh
      exact False.elim (hh (hi'.symm ▸ slit_base.1))
  rw [ep 0 γ.source, ep 1 γ.target] at lk
  obtain ⟨A, p, q, ha, hp, hq, hT⟩ := lk
  simp only [Edges.mid, Function.comp_apply, γ.source, γ.target] at hp hq
  have hL : L 1 = L 0 + p * turn := by linear_combination hp
  refine ⟨γ, A, p, q, e, ?_, ha, wind hne hL, ?_⟩
  · intro W hw
    rw [← he 1 γ.target ⟨W, hw⟩, ← he 0 γ.source ⟨W, hw⟩]
    exact hT ⟨W, hw⟩
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (show Complex.exp (V 1) = Complex.exp (V 0) by rw [hv, hv, γ.source, γ.target])
    change V 1 = V 0 + n * turn at hn
    change 4 * V 1 - L 1 - _ = 4 * V 0 - L 0 - _ + _ at hq
    refine ⟨n, ?_⟩
    have hh : ((p : ℂ) + q) * turn = (4 * n : ℂ) * turn := by
      linear_combination -hp - hq + 4 * hn
    have heq := mul_right_cancel₀ turn_ne hh
    exact_mod_cast heq

def coord {n : ℕ} (k : Fin (n+1)) (p : Simplex n) : Time :=
  ⟨p.val k, p.property.1 k, stdSimplex.le_one p k⟩

lemma cc_coord {n : ℕ} (k : Fin (n+1)) : Continuous (coord k) :=
  ((continuous_apply k).comp continuous_subtype_val).subtype_mk _

def par : C(Simplex 1, Time) := ⟨coord 1, cc_coord 1⟩

def side (k : Fin 3) : C(Simplex 1, Simplex 2) := faceMap k.succAbove

lemma bary (p : Simplex 1) : p.val 0 + p.val 1 = 1 := by
  simpa [Fin.sum_univ_two] using p.property.2

lemma coords0 (p : Simplex 1) :
    ((side 0 p).val 0 = 0 ∧ (side 0 p).val 1 = p.val 0 ∧ (side 0 p).val 2 = p.val 1) := by
  change (stdSimplex.map (0 : Fin 3).succAbove p) 0 = _ ∧
    (stdSimplex.map (0 : Fin 3).succAbove p) 1 = _ ∧
    (stdSimplex.map (0 : Fin 3).succAbove p) 2 = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two]
  norm_num [Fin.succAbove, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (0:Fin 3) < 2 by decide, show (1:Fin 3) < 2 by decide, show ¬ (2:Fin 3) ≤ 1 by decide]
  exact ⟨rfl,rfl⟩

lemma coords1 (p : Simplex 1) :
    ((side 1 p).val 0 = p.val 0 ∧ (side 1 p).val 1 = 0 ∧ (side 1 p).val 2 = p.val 1) := by
  change (stdSimplex.map (1 : Fin 3).succAbove p) 0 = _ ∧
    (stdSimplex.map (1 : Fin 3).succAbove p) 1 = _ ∧
    (stdSimplex.map (1 : Fin 3).succAbove p) 2 = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two]
  norm_num [Fin.succAbove, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (0:Fin 3) < 2 by decide, show (1:Fin 3) < 2 by decide, show ¬ (2:Fin 3) ≤ 1 by decide]
  exact ⟨rfl,rfl⟩

lemma coords2 (p : Simplex 1) :
    ((side 2 p).val 0 = p.val 0 ∧ (side 2 p).val 1 = p.val 1 ∧ (side 2 p).val 2 = 0) := by
  change (stdSimplex.map (2 : Fin 3).succAbove p) 0 = _ ∧
    (stdSimplex.map (2 : Fin 3).succAbove p) 1 = _ ∧
    (stdSimplex.map (2 : Fin 3).succAbove p) 2 = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two]
  norm_num [Fin.succAbove, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (0:Fin 3) < 2 by decide, show (1:Fin 3) < 2 by decide, show ¬ (2:Fin 3) ≤ 1 by decide]
  exact ⟨rfl,rfl⟩

lemma par0 (p : Simplex 0) :
    par (faceMap (0 : Fin 2).succAbove p) = 1 := by
  apply Subtype.ext
  change (stdSimplex.map (0 : Fin 2).succAbove p) 1 = 1
  have h : p.val 0 = 1 := by simpa using p.property.2
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  norm_num [Fin.succAbove, h, Finset.filter_singleton]

lemma par1 (p : Simplex 0) :
    par (faceMap (1 : Fin 2).succAbove p) = 0 := by
  apply Subtype.ext
  change (stdSimplex.map (1 : Fin 2).succAbove p) 1 = 0
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  norm_num [Fin.succAbove]

variable {Y : Type} [TopologicalSpace Y]
def ev (W : Cochain Y 1) (a : C(Time, Y)) : ℤ := W (a.comp par)

lemma ev_bound {W : Cochain Y 1} (h : IsCoboundary W)
    {a b : C(Time, Y)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : ev W a = ev W b := by
  obtain ⟨c, rfl⟩ := h
  have he0 : (a.comp par).comp (faceMap (0 : Fin 2).succAbove) =
      (b.comp par).comp (faceMap (0 : Fin 2).succAbove) := by
    ext x
    simp only [ContinuousMap.comp_apply, par0, h1]
  have he1 : (a.comp par).comp (faceMap (1 : Fin 2).succAbove) =
      (b.comp par).comp (faceMap (1 : Fin 2).succAbove) := by
    ext x
    simp only [ContinuousMap.comp_apply, par1, h0]
  unfold ev delta
  rw [Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]

lemma triangle {W : Cochain Y 1} (h : delta W = 0)
    (D : C(Simplex 2, Y)) (a b c : C(Time, Y))
    (ha : ∀ p, D (side 2 p) = a (par p)) (hb : ∀ p, D (side 0 p) = b (par p))
    (hc : ∀ p, D (side 1 p) = c (par p)) : ev W c = ev W a + ev W b := by
  have h' := congrFun h D
  have e2 : D.comp (side 2) = a.comp par := ContinuousMap.ext ha
  have e0 : D.comp (side 0) = b.comp par := ContinuousMap.ext hb
  have e1 : D.comp (side 1) = c.comp par := ContinuousMap.ext hc
  unfold side at e2 e0 e1
  rw [Fin.succAbove_zero] at e0
  norm_num [delta, Fin.sum_univ_succ, e2, e0, e1] at h'
  unfold ev
  linarith

def rem (p : Simplex 2) : Time := unitInterval.symm (coord 0 p)

lemma cc_rem : Continuous rem := by
  unfold rem
  have := cc_coord (n := 2) 0
  fun_prop

lemma square {W : Cochain Y 1} (h : delta W = 0) (D : C(Time × Time, Y)) :
    ev W ⟨fun u => D (0,u), by fun_prop⟩ + ev W ⟨fun u => D (u,1), by fun_prop⟩ =
    ev W ⟨fun u => D (u,0), by fun_prop⟩ + ev W ⟨fun u => D (1,u), by fun_prop⟩ := by
  have e0 (p : Simplex 1) : rem (side 0 p) = 1 ∧ coord 2 (side 0 p) = par p := by
    constructor
    · apply Subtype.ext
      change 1 - (side 0 p).val 0 = 1
      rw [(coords0 p).1, sub_zero]
    · exact Subtype.ext (coords0 p).2.2
  have e1 (p : Simplex 1) : rem (side 1 p) = par p ∧ coord 2 (side 1 p) = par p := by
    constructor
    · apply Subtype.ext
      change 1 - (side 1 p).val 0 = p.val 1
      rw [(coords1 p).1]
      linarith [bary p]
    · exact Subtype.ext (coords1 p).2.2
  have e2 (p : Simplex 1) : rem (side 2 p) = par p ∧ coord 2 (side 2 p) = 0 := by
    constructor
    · apply Subtype.ext
      change 1 - (side 2 p).val 0 = p.val 1
      rw [(coords2 p).1]
      linarith [bary p]
    · exact Subtype.ext (coords2 p).2.2
  have h2 := cc_coord (n := 2) 2
  have h3 := cc_rem
  let d : C(Time, Y) := ⟨fun u => D (u,u), by fun_prop⟩
  refine Eq.trans (b := ev W d) (Eq.symm ?_) ?_
  · apply triangle h ⟨fun p => D (coord 2 p, rem p), by fun_prop⟩
    all_goals
      intro p
      simp [d, (e0 p).1, (e0 p).2, (e1 p).1, (e1 p).2, (e2 p).1, (e2 p).2]
  · apply triangle h ⟨fun p => D (rem p, coord 2 p), by fun_prop⟩
    all_goals
      intro p
      simp [d, (e0 p).1, (e0 p).2, (e1 p).1, (e1 p).2, (e2 p).1, (e2 p).2]

lemma square_diff {W : Cochain Y 1} (h : delta W = 0)
    (D E : C(Time × Time, Y)) (h0 : ∀ i, D (i,0) = E (i,0)) (h1 : ∀ i, D (i,1) = E (i,1)) :
    ev W ⟨fun u => D (1,u), by fun_prop⟩ - ev W ⟨fun u => E (1,u), by fun_prop⟩ =
    ev W ⟨fun u => D (0,u), by fun_prop⟩ - ev W ⟨fun u => E (0,u), by fun_prop⟩ := by
  have a : (⟨fun i => D (i,0), by fun_prop⟩ : C(Time,Y)) =
      ⟨fun i => E (i,0), by fun_prop⟩ := ContinuousMap.ext h0
  have b : (⟨fun i => D (i,1), by fun_prop⟩ : C(Time,Y)) =
      ⟨fun i => E (i,1), by fun_prop⟩ := ContinuousMap.ext h1
  have k := square h D
  rw [a,b] at k
  linarith [square h E]

def rt (z : ℂ) : ℂ := z ^ ((1:ℂ)/2)
lemma rt_zero : rt 0 = 0 := Complex.zero_cpow (by norm_num)
lemma rt_sq (z : ℂ) : rt z ^ 2 = z := by
  unfold rt
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma rt_exp {z : ℂ} (h : z ≠ 0) : rt z = Complex.exp (Complex.log z / 2) := by
  rw [rt, Complex.cpow_def_of_ne_zero h]
  congr 1
  ring

lemma rt_cont {z : ℂ} (h : 0 ≤ z.re ∨ z.im ≠ 0) : ContinuousAt rt z :=
  Complex.continuousAt_cpow_const_of_re_pos h (by norm_num [div_eq_mul_inv])

lemma rt_s {z : ℂ} (h : Slit z) : ContinuousAt rt z :=
  rt_cont ((Complex.mem_slitPlane_iff.mp h).imp le_of_lt id)

lemma rt_scale (z : ℂ) {r : ℝ} (h : 0 ≤ r) : rt (r*z) = rt r * rt z := by
  rcases h.eq_or_lt with hr|hr
  · rw [← hr, Complex.ofReal_zero, zero_mul, rt_zero, zero_mul]
  by_cases hz : z = 0
  · rw [hz, mul_zero, rt_zero, mul_zero]
  have h' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [rt_exp (mul_ne_zero h' hz), rt_exp h', rt_exp hz, Complex.log_ofReal_mul hr hz,
    Complex.ofReal_log hr.le, ← Complex.exp_add]
  congr 1
  ring

lemma rt_turn (z : ℂ) (h : z.im ≠ 0) :
    Complex.I * rt (-z) = if 0 < z.im then rt z else -rt z := by
  have hz : z ≠ 0 := fun e => h (by rw [e]; rfl)
  have hh : Complex.I * rt (-z) = Complex.exp (lr z / 2) := by
    rw [rt_exp (neg_ne_zero.mpr hz), lr, add_div, Complex.exp_add, mul_comm]
    congr 1
    rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
  rw [hh, lr_log h]
  split
  · rw [add_zero, rt_exp hz]
  · rw [add_div, Complex.exp_add, ← rt_exp hz, turn,
      show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one]

lemma slit_seg {z : ℂ} (hz : Slit z) (u : Time) : Slit (1 - (u.val : ℂ)*(1-z)) := by
  simp only [Slit, Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, zero_sub, mul_neg, neg_neg] at *
  rcases hz with hz|hz
  · left
    rcases (u.property.1).eq_or_lt with h|h
    · rw [← h]
      norm_num
    · nlinarith [u.property.2]
  · by_cases h : u.val = 0
    · left
      rw [h]
      norm_num
    · exact Or.inr (mul_ne_zero h hz)

lemma slit_ray {z : ℂ} (hz : Slit z) (u : Time) :
    0 ≤ (z + (u.val : ℂ)).re ∨ (z + (u.val : ℂ)).im ≠ 0 := by
  simp only [Slit, Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero] at *
  exact hz.imp (fun h => add_nonneg h.le u.property.1) id

abbrev Pt := ℂ × ℂ
abbrev Raw := ℂ → Time → Pt

def On (z : ℂ) (p : Pt) := p.2 ^ 2 = p.1 * (1-p.1) * (z-p.1)

def U (u : Time) : ℂ := u.val
lemma cU : Continuous U := Complex.continuous_ofReal.comp continuous_subtype_val

def weight (u : Time) : ℂ := rt (U u) * rt (1-U u)

lemma weight_sq (u : Time) : weight u ^ 2 = U u * (1-U u) := by
  rw [weight, mul_pow, rt_sq, rt_sq]

lemma cwgt : Continuous weight := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hu : 0 ≤ (U u).re := u.property.1
  have hv : 0 ≤ (1-U u).re := by simpa [U] using sub_nonneg.mpr u.property.2
  exact ((rt_cont (.inl hu)).comp (cU.continuousAt (x := u))).mul
    ((rt_cont (.inl hv)).comp_of_eq (show ContinuousAt (fun x => 1-U x) u from continuousAt_const.sub cU.continuousAt) rfl)

def arcA : Raw := fun z u => (U u * z, z * weight u * rt (1 - U u*z))
def arcB : Raw := fun z u => (1 - (1-U u)*(1-z),
    Complex.I * (1-z) * weight u * rt (1 - (1-U u)*(1-z)))
def arcC : Raw := fun z u => (U u, Complex.I * weight u * rt (-z + U u))
def arcD : Raw := fun z u => (U u, weight u * rt (z - U u))

structure Good (a : Raw) (cut : ℂ → ℂ) : Prop where
  mem : ∀ z u, On z (a z u)
  zero : ∀ z, (a z 0).2 = 0
  one : ∀ z, (a z 1).2 = 0
  cont : ∀ z u, Slit (cut z) → ContinuousAt (Function.uncurry a) (z,u)
  cut_cont : Continuous cut

lemma w0 : weight 0 = 0 := by simp [weight, U, rt_zero]
lemma w1 : weight 1 = 0 := by simp [weight, U, rt_zero]

lemma goodA : Good arcA (fun z => 1-z) := by
  refine ⟨?_, by simp [arcA, w0], by simp [arcA, w1], ?_, by fun_prop⟩
  · intro z u
    simp only [On, arcA, mul_pow, weight_sq, rt_sq]
    ring
  · intro z u h
    have k : Slit (1-U u*z) := by simpa [U] using slit_seg h u
    have h1 := cU
    have h2 := cwgt
    exact (show ContinuousAt (fun p : ℂ × Time => U p.2 * p.1) (z,u) by fun_prop).prodMk
      ((show ContinuousAt (fun p : ℂ × Time => p.1 * weight p.2) (z,u) by fun_prop).mul
        ((rt_s k).comp_of_eq (show ContinuousAt (fun p : ℂ × Time => 1-U p.2*p.1) (z,u) by fun_prop) rfl))

lemma goodB : Good arcB id := by
  refine ⟨?_, by simp [arcB, w0], by simp [arcB, w1], ?_, continuous_id⟩
  · intro z u
    simp only [On, arcB, mul_pow, weight_sq, rt_sq, Complex.I_sq]
    ring
  · intro z u h
    have k : Slit (1-(1-U u)*(1-z)) := by
      have he : ((unitInterval.symm u).val : ℂ) = 1-U u := by
        change ((1-u.val : ℝ) : ℂ) = 1-(u.val : ℂ)
        push_cast
        rfl
      simpa only [he, id] using slit_seg h (unitInterval.symm u)
    have h1 := cU
    have h2 := cwgt
    have k1 : ContinuousAt (fun p : ℂ × Time => 1 - (1-U p.2)*(1-p.1)) (z,u) := by fun_prop
    exact k1.prodMk ((show ContinuousAt (fun p : ℂ × Time =>
      Complex.I * (1-p.1) * weight p.2) (z,u) by fun_prop).mul ((rt_s k).comp_of_eq k1 rfl))

lemma goodC : Good arcC Neg.neg := by
  refine ⟨?_, by simp [arcC, w0], by simp [arcC, w1], ?_, by fun_prop⟩
  · intro z u
    simp only [On, arcC, mul_pow, weight_sq, rt_sq, Complex.I_sq]
    ring
  · intro z u h
    have k := rt_cont (slit_ray h u)
    have h1 := cU
    have h2 := cwgt
    exact (show ContinuousAt (fun p : ℂ × Time => U p.2) (z,u) by fun_prop).prodMk
      ((show ContinuousAt (fun p : ℂ × Time => Complex.I * weight p.2) (z,u) by fun_prop).mul
        (k.comp_of_eq (show ContinuousAt (fun p : ℂ × Time => -p.1+U p.2) (z,u) by fun_prop) rfl))

lemma goodD : Good arcD (fun z => -(1-z)) := by
  refine ⟨?_, by simp [arcD, w0], by simp [arcD, w1], ?_, by fun_prop⟩
  · intro z u
    simp only [On, arcD, mul_pow, weight_sq, rt_sq]
  · intro z u h
    have he : -(1-z) + ((unitInterval.symm u).val : ℂ) = z - U u := by
      change -(1-z) + ((1-u.val : ℝ) : ℂ) = z - (u.val : ℂ)
      push_cast
      ring
    have k := rt_cont (slit_ray h (unitInterval.symm u))
    rw [he] at k
    have h1 := cU
    have h2 := cwgt
    exact (show ContinuousAt (fun p : ℂ × Time => U p.2) (z,u) by fun_prop).prodMk
      ((show ContinuousAt (fun p : ℂ × Time => weight p.2) (z,u) by fun_prop).mul
        (k.comp_of_eq (show ContinuousAt (fun p : ℂ × Time => p.1-U p.2) (z,u) by fun_prop) rfl))

def tx (z : ℂ) (p : Simplex 2) : ℂ := (p.val 1 : ℂ) * z + p.val 2

def triPt (z : ℂ) (p : Simplex 2) : Pt :=
  (tx z p, rt (tx z p) * rt (1-tx z p) * rt (z-tx z p))

lemma tri_mem (z : ℂ) (p : Simplex 2) : On z (triPt z p) := by
  simp only [On, triPt, mul_pow, rt_sq]

lemma tri_cont {z : ℂ} (h : z.im ≠ 0) : Continuous (triPt z) := by
  have hx : Continuous (tx z) := by
    exact ((cU.comp (cc_coord (n := 2) 1)).mul continuous_const).add
      (cU.comp (cc_coord (n := 2) 2))
  apply continuous_iff_continuousAt.mpr
  intro p
  have mx : (tx z p).im = p.val 1 * z.im := by simp [tx]
  have hu : 0 ≤ (tx z p).re ∨ (tx z p).im ≠ 0 := by
    by_cases hn : p.val 1 = 0
    · left
      simpa [tx, hn] using p.property.1 2
    · exact Or.inr (mx.symm ▸ mul_ne_zero hn h)
  have hv : 0 ≤ (1-tx z p).re ∨ (1-tx z p).im ≠ 0 := by
    by_cases hn : p.val 1 = 0
    · left
      simp [tx, hn]
      exact stdSimplex.le_one p 2
    · right
      simp [mx, hn, h]
  have hw : 0 ≤ (z-tx z p).re ∨ (z-tx z p).im ≠ 0 := by
    by_cases hn : p.val 1 = 1
    · have hsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
        simpa [Fin.sum_univ_succ, add_assoc] using p.property.2
      have hn2 : p.val 2 = 0 := by linarith [p.property.1 0, p.property.1 2]
      left
      simp [tx, hn, hn2]
    · right
      rw [Complex.sub_im, mx, ← one_sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hn)) h
  exact hx.continuousAt.prodMk ((((rt_cont hu).comp (hx.continuousAt (x := p))).mul
    ((rt_cont hv).comp_of_eq (show ContinuousAt (fun a => 1-tx z a) p by fun_prop) rfl)).mul
      ((rt_cont hw).comp_of_eq (show ContinuousAt (fun a => z-tx z a) p by fun_prop) rfl))

lemma tri_A (z : ℂ) (p : Simplex 1) : triPt z (side 2 p) = arcA z (par p) := by
  have e : tx z (side 2 p) = U (par p)*z := by
    rw [tx, (coords2 p).2.1, (coords2 p).2.2, Complex.ofReal_zero, add_zero]
    rfl
  let u := par p
  have e' : z - U u*z = ((1-u.val : ℝ) : ℂ)*z := by unfold U; push_cast; ring
  simp only [triPt, e, arcA, Prod.mk.injEq, true_and]
  change rt ((u.val : ℂ)*z) * rt (1-U u*z) * rt (z-U u*z) = z * weight u * rt (1-U u*z)
  rw [e', rt_scale z u.property.1, rt_scale z (sub_nonneg.mpr u.property.2)]
  rw [weight, U, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination rt (u.val : ℂ) * rt (1 - (u.val : ℂ)) * rt (1 - (u.val : ℂ)*z) * rt_sq z

lemma tri_D (z : ℂ) (p : Simplex 1) : triPt z (side 1 p) = arcD z (par p) := by
  have e : tx z (side 1 p) = U (par p) := by
    rw [tx, (coords1 p).2.1, (coords1 p).2.2, Complex.ofReal_zero, zero_mul, zero_add]
    rfl
  rw [triPt, e]
  rfl

def flipY (p : Pt) : Pt := (p.1, -p.2)

lemma arc_CD {z : ℂ} (h : z.im ≠ 0) (u : Time) :
    arcC z u = if 0 < z.im then arcD z u else flipY (arcD z u) := by
  have hm : (z-U u).im = z.im := by simp [U]
  have hk := rt_turn (z-U u) (by rw [hm]; exact h)
  rw [hm, neg_sub, show U u-z = -z+U u by ring] at hk
  unfold arcC arcD
  split <;> rename_i hp
  · rw [if_pos hp] at hk
    rw [mul_comm Complex.I, mul_assoc, hk]
  · rw [if_neg hp] at hk
    rw [mul_comm Complex.I, mul_assoc, hk]
    simp [flipY]

lemma tri_B {z : ℂ} (h : z.im ≠ 0) (p : Simplex 1) :
    triPt z (side 0 p) = if 0 < z.im then arcB z (par p) else flipY (arcB z (par p)) := by
  let u := par p
  let x := 1-(1-U u)*(1-z)
  have e : tx z (side 0 p) = x := by
    have h0 : p.val 0 = 1-p.val 1 := by linarith [bary p]
    rw [tx, (coords0 p).2.1, (coords0 p).2.2, h0, Complex.ofReal_sub, Complex.ofReal_one]
    change _ = 1-(1-(p.val 1 : ℂ))*(1-z)
    ring
  have e1 : 1-x = ((1-u.val : ℝ) : ℂ)*(1-z) := by unfold x U; push_cast; ring
  have e2 : z-x = (u.val : ℂ)*(z-1) := by unfold x U; ring
  have hm : (z-1).im = z.im := by simp
  have hk := rt_turn (z-1) (by rw [hm]; exact h)
  rw [hm, neg_sub] at hk
  rw [triPt, e, e1, e2, rt_scale (1-z) (sub_nonneg.mpr u.property.2),
      rt_scale (z-1) u.property.1, Complex.ofReal_sub, Complex.ofReal_one]
  have aux : rt x * (rt (1-(u.val : ℂ)) * rt (1-z)) * (rt (u.val : ℂ) *
      (Complex.I * rt (1-z))) = Complex.I * (1-z) * weight u * rt x := by
    rw [weight, U]
    linear_combination Complex.I * rt x * rt (1-(u.val : ℂ)) * rt (u.val : ℂ) * rt_sq (1-z)
  split <;> rename_i hp
  · rw [if_pos hp] at hk
    rw [← hk, aux]
    rfl
  · rw [if_neg hp] at hk
    rw [show rt (z-1) = -(Complex.I * rt (1-z)) by rw [hk, neg_neg], mul_neg, mul_neg, aux]
    rfl

def point (z : Curve) (p : Pt) (h : On (t z) p) : Total :=
  ⟨(z, line (affineVec p.1 p.2)), affineVec p.1 p.2, rfl, by
    change p.2^2 * 1 - p.1 * (p.1 - 1) * (p.1 - t z * 1) = 0
    rw [show p.2^2 = _ from h]
    ring⟩

lemma point_cont {s : Y → Curve} {a : Y → Pt} (hs : Continuous s) (ha : Continuous a)
    (h : ∀ y, On (t (s y)) (a y)) : Continuous (fun y => point (s y) (a y) (h y)) := by
  have hv : Continuous (fun y => affineVec (a y).1 (a y).2) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · exact ha.fst
    · exact ha.snd
    · exact continuous_const
  have hl : Continuous (line (r := 3)) := continuous_quotient_mk'
  exact (hs.prodMk (hl.comp hv)).subtype_mk _

def signed (s : Bool) (p : Pt) : Pt := if s then p else flipY p
lemma signed_on {z : ℂ} {p : Pt} (h : On z p) (s : Bool) : On z (signed s p) := by
  cases s <;> simpa [signed, flipY, On] using h
lemma signed_cont (s : Bool) : Continuous (signed s) := by
  cases s
  · exact continuous_fst.prodMk continuous_snd.neg
  · exact continuous_id

def place (γ : Path base base) (i : Time) (p : Pt) (h : On (t (γ i)) p) (s : Bool) :
    Along proj γ :=
  ⟨(i, point (γ i) (signed s p) (signed_on h s)), rfl⟩

lemma place_eq {γ : Path base base} {i j : Time} {a b : Pt}
    {h : On (t (γ i)) a} {k : On (t (γ j)) b} {s r : Bool}
    (hi : i = j) (he : signed s a = signed r b) : place γ i a h s = place γ j b k r := by
  subst j
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change line (affineVec (signed s a).1 (signed s a).2) =
    line (affineVec (signed r b).1 (signed r b).2)
  rw [he]

def placeMap (γ : Path base base) (i : C(Y, Time)) (a : C(Y, Pt))
    (h : ∀ y, On (t (γ (i y))) (a y)) (s : Bool) : C(Y, Along proj γ) :=
  ⟨fun y => place γ (i y) (a y) (h y) s,
    (i.continuous.prodMk (point_cont (γ.continuous.comp i.continuous)
      ((signed_cont s).comp a.continuous) (fun y => signed_on (h y) s))).subtype_mk _⟩

variable {a : Raw} {cut : ℂ → ℂ}

def onArc (ha : Good a cut) (z : ℂ) (hz : Slit (cut z)) : C(Time, Pt) :=
  ⟨a z, continuous_iff_continuousAt.mpr fun u =>
    (ha.cont z u hz).comp_of_eq (show ContinuousAt (fun x => (z,x)) u by fun_prop) rfl⟩

def pathArc (γ : Path base base) (ha : Good a cut) (i : Time)
    (hi : Slit (cut (t (γ i)))) (s : Bool) : C(Time, Along proj γ) :=
  placeMap γ (ContinuousMap.const _ i) (onArc ha _ hi) (ha.mem _) s

open Classical in
def readArc (γ : Path base base) (ha : Good a cut) (i : Time) (W : Test γ) : ℤ :=
  if hi : Slit (cut (t (γ i))) then
    ev W.val (pathArc γ ha i hi true) - ev W.val (pathArc γ ha i hi false)
  else 0

def interpolate (i j : Time) : C(Time, Time) :=
  ⟨fun x => ⟨i.val + x.val * (j.val - i.val),
    (convex_Icc (𝕜 := ℝ) 0 1).add_smul_sub_mem i.property j.property x.property⟩, by fun_prop⟩

lemma interp_zero (i j : Time) : interpolate i j 0 = i := by
  apply Subtype.ext
  change i.val + 0 * (j.val - i.val) = i.val
  ring

lemma interp_one (i j : Time) : interpolate i j 1 = j := by
  apply Subtype.ext
  change i.val + 1 * (j.val - i.val) = j.val
  ring

lemma interp_mem {i j b c : Time} (hi : i ∈ Set.Icc b c) (hj : j ∈ Set.Icc b c) (x : Time) :
    interpolate i j x ∈ Set.Icc b c :=
  (convex_Icc (𝕜 := ℝ) b.val c.val).add_smul_sub_mem
    (show i.val ∈ Set.Icc b.val c.val from hi)
    (show j.val ∈ Set.Icc b.val c.val from hj) x.property

def surf (γ : Path base base) (ha : Good a cut) (e : C(Time, Time))
    (h : ∀ i, Slit (cut (t (γ (e i))))) (s : Bool) : C(Time × Time, Along proj γ) :=
  placeMap γ ⟨fun p => e p.1, by fun_prop⟩
    ⟨fun p => a (t (γ (e p.1))) p.2, continuous_iff_continuousAt.mpr fun p =>
      (ha.cont _ _ (h p.1)).comp_of_eq
        (show ContinuousAt (fun x : Time × Time => (t (γ (e x.1)), x.2)) p from
          ((ct.comp (γ.continuous.comp (e.continuous.comp continuous_fst))).prodMk
            continuous_snd).continuousAt) rfl⟩
    (fun p => ha.mem _ _) s

lemma surf_end {γ : Path base base} {ha : Good a cut} {e : C(Time, Time)}
    {h : ∀ i, Slit (cut (t (γ (e i))))} {x i : Time} (he : e x = i)
    (hi : Slit (cut (t (γ i)))) (s : Bool) :
    (⟨fun u => surf γ ha e h s (x,u), by fun_prop⟩ : C(Time, Along proj γ)) =
    pathArc γ ha i hi s := by
  subst i
  rfl

lemma moving (γ : Path base base) (ha : Good a cut) (i : Time)
    (hi : Slit (cut (t (γ i)))) : ∀ᶠ j in 𝓝 i, readArc γ ha j = readArc γ ha i := by
  obtain ⟨b,c,hib,hbc,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (show {x | Slit (cut (t (γ x)))} ∈ 𝓝 i from
      (ha.cut_cont.comp (ct.comp γ.continuous)).continuousAt
        (Complex.isOpen_slitPlane.mem_nhds hi))
  filter_upwards [hbc] with j hj
  have hj' : Slit (cut (t (γ j))) := hsub hj
  have h (x : Time) : Slit (cut (t (γ (interpolate i j x)))) :=
    hsub (interp_mem hib hj x)
  funext W
  have k := square_diff W.property (surf γ ha _ h true) (surf γ ha _ h false)
    (fun x => place_eq (h := ha.mem _ 0) (k := ha.mem _ 0) rfl (show signed true (a (t (γ (interpolate i j x))) 0) = signed false (a (t (γ (interpolate i j x))) 0) by
      refine Prod.ext rfl ?_
      simp [signed, flipY, ha.zero]))
    (fun x => place_eq (h := ha.mem _ 1) (k := ha.mem _ 1) rfl (show signed true (a (t (γ (interpolate i j x))) 1) = signed false (a (t (γ (interpolate i j x))) 1) by
      refine Prod.ext rfl ?_
      simp [signed, flipY, ha.one]))
  rw [surf_end (interp_one i j) hj', surf_end (interp_one i j) hj',
      surf_end (interp_zero i j) hi, surf_end (interp_zero i j) hi] at k
  simpa only [readArc, dif_pos hj', dif_pos hi] using k

lemma shift {x y : Pt} {s : Bool} (h : x = flipY y) : signed s x = signed (!s) y := by
  cases s <;> simp [h, signed, flipY]

lemma edge_rel (γ : Path base base) (i : Time) (h : (t (γ i)).im ≠ 0) (W : Test γ) :
    readArc γ goodC i W =
      (if 0 < (t (γ i)).im then readArc γ goodA i W + readArc γ goodB i W
        else readArc γ goodB i W - readArc γ goodA i W) ∧
    readArc γ goodD i W =
      (if 0 < (t (γ i)).im then readArc γ goodA i W + readArc γ goodB i W
        else readArc γ goodA i W - readArc γ goodB i W) := by
  let z := t (γ i)
  have ha : Slit (1-z) := Complex.mem_slitPlane_iff.mpr (.inr (by simpa using h))
  have hb : Slit (id z) := Complex.mem_slitPlane_iff.mpr (.inr h)
  have hc : Slit (-z) := Complex.mem_slitPlane_iff.mpr (.inr (by simpa using h))
  have hd : Slit (-(1-z)) := Complex.mem_slitPlane_iff.mpr (.inr (by simpa using h))
  let A := pathArc γ goodA i ha
  let B := pathArc γ goodB i hb
  let C := pathArc γ goodC i hc
  let D := pathArc γ goodD i hd
  let T (s : Bool) : C(Simplex 2, Along proj γ) :=
    placeMap γ (ContinuousMap.const _ i) ⟨triPt z, tri_cont h⟩ (tri_mem z) s
  have ta (s : Bool) (p : Simplex 1) : T s (side 2 p) = A s (par p) :=
    place_eq (h := tri_mem z (side 2 p)) (k := goodA.mem z (par p)) rfl (congrArg (signed s) (tri_A z p))
  have td (s : Bool) (p : Simplex 1) : T s (side 1 p) = D s (par p) :=
    place_eq (h := tri_mem z (side 1 p)) (k := goodD.mem z (par p)) rfl (congrArg (signed s) (tri_D z p))
  have tb (s : Bool) (p : Simplex 1) :
      T s (side 0 p) = B (if 0 < z.im then s else !s) (par p) := by
    have e := tri_B h p
    change triPt z _ = (if 0 < z.im then _ else _) at e
    split <;> rename_i hp
    · rw [if_pos hp] at e
      exact place_eq (h := tri_mem z (side 0 p)) (k := goodB.mem z (par p)) rfl (congrArg (signed s) e)
    · rw [if_neg hp] at e
      exact place_eq (h := tri_mem z (side 0 p)) (k := goodB.mem z (par p)) rfl (shift e)
  have cd (s : Bool) : C s = D (if 0 < z.im then s else !s) := by
    apply ContinuousMap.ext
    intro u
    have e := arc_CD h u
    change arcC z u = (if 0 < z.im then _ else _) at e
    split <;> rename_i hp
    · rw [if_pos hp] at e
      exact place_eq (h := goodC.mem z u) (k := goodD.mem z u) rfl (congrArg (signed s) e)
    · rw [if_neg hp] at e
      exact place_eq (h := goodC.mem z u) (k := goodD.mem z u) rfl (shift e)
  have e (s : Bool) := triangle W.property (T s) (A s)
    (B (if 0 < z.im then s else !s)) (D s) (ta s) (tb s) (td s)
  unfold readArc
  rw [dif_pos hc, dif_pos ha, dif_pos hb, dif_pos hd]
  change ev W.val (C true) - ev W.val (C false) =
      (if 0 < z.im then _ else _) ∧ ev W.val (D true) - ev W.val (D false) =
      (if 0 < z.im then _ else _)
  rw [cd, cd]
  by_cases hp : 0 < z.im
  · simp only [if_pos hp, e]
    unfold A B
    constructor <;> ring
  · simp only [if_neg hp, Bool.not_true, Bool.not_false, e]
    unfold A B
    constructor <;> ring

def edges (γ : Path base base) : Edges (Test γ) (t ∘ γ) where
  a := readArc γ goodA
  b := readArc γ goodB
  c := readArc γ goodC
  d := readArc γ goodD
  ac := moving γ goodA
  bc := moving γ goodB
  cc := moving γ goodC
  dc := moving γ goodD
  tri := edge_rel γ

def fiberArc (ha : Good a cut) (hi : Slit (cut (t base))) (s : Bool) :
    C(Time, Fiber proj base) :=
  ⟨fun u => ⟨point base (signed s (a (t base) u)) (signed_on (ha.mem _ _) s), rfl⟩,
    (point_cont (s := fun _ => base) continuous_const
      ((signed_cont s).comp (onArc ha _ hi).continuous)
      (fun u => signed_on (ha.mem _ _) s)).subtype_mk _⟩

def countArc (ha : Good a cut) (hi : Slit (cut (t base))) :
    Cochain (Fiber proj base) 1 →+ ℤ where
  toFun c := ev c (fiberArc ha hi true) - ev c (fiberArc ha hi false)
  map_zero' := sub_self _
  map_add' c d := by
    simp only [ev, Pi.add_apply]
    ring

def period : Periods proj base where
  toFun c := ![countArc goodA slit_base.2 c, -countArc goodB slit_base.1 c]
  map_zero' := by ext k; fin_cases k <;> simp
  map_add' c d := by ext k; fin_cases k <;> simp <;> ring

lemma count_bound (ha : Good a cut) (hi : Slit (cut (t base))) {W : Cochain (Fiber proj base) 1}
    (h : IsCoboundary W) : countArc ha hi W = 0 := by
  change ev W (fiberArc ha hi true) - ev W (fiberArc ha hi false) = 0
  apply sub_eq_zero.mpr
  apply ev_bound h
  all_goals
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
  · have e : signed true (a (t base) 0) = signed false (a (t base) 0) := by
      refine Prod.ext rfl ?_
      simp [signed, flipY, ha.zero]
    change line (affineVec (signed true (a (t base) 0)).1 (signed true (a (t base) 0)).2) =
      line (affineVec (signed false (a (t base) 0)).1 (signed false (a (t base) 0)).2)
    rw [e]
  · have e : signed true (a (t base) 1) = signed false (a (t base) 1) := by
      refine Prod.ext rfl ?_
      simp [signed, flipY, ha.one]
    change line (affineVec (signed true (a (t base) 1)).1 (signed true (a (t base) 1)).2) =
      line (affineVec (signed false (a (t base) 1)).1 (signed false (a (t base) 1)).2)
    rw [e]

lemma period_bound (c : Cochain (Fiber proj base) 1) (h : IsCoboundary c) : period c = 0 := by
  change ![countArc goodA slit_base.2 c, -countArc goodB slit_base.1 c] = (0 : Vec)
  rw [count_bound _ _ h, count_bound _ _ h, neg_zero]
  ext k
  fin_cases k <;> rfl

lemma compare_arc (γ : Path base base) (i : Time) (hi : γ i = base)
    (ha : Good a cut) (hs : Slit (cut (t base))) (W : Test γ) :
    readArc γ ha i W = countArc ha hs (pull (inclusion proj γ i hi) W.val) := by
  have hk : Slit (cut (t (γ i))) := by rw [hi]; exact hs
  have e (s : Bool) : pathArc γ ha i hk s =
      (inclusion proj γ i hi).comp (fiberArc ha hs s) := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    refine Prod.ext hi ?_
    let q (z : Curve) := signed s (a (t z) u)
    change line (affineVec (q (γ i)).1 (q (γ i)).2) =
      line (affineVec (q base).1 (q base).2)
    rw [hi]
  unfold readArc
  rw [dif_pos hk, e, e]
  rfl

lemma periods_agree (γ : Path base base) : agrees period γ (edges γ) := by
  intro i hi W
  change ![readArc γ goodA i W, -readArc γ goodB i W] = _
  rw [compare_arc γ i hi goodA slit_base.2, compare_arc γ i hi goodB slit_base.1]
  rfl

lemma monodromy (g : FundamentalGroup Curve base) (hg : g ∉ H) :
    ∃ (γ : Path base base) (A : Mat) (p q : ℤ), Path.Homotopic.Quotient.mk γ = g.toPath ∧
        Tracks period γ A ∧ Mark A p q ∧ ¬ 2 ∣ p ∧ 4 ∣ p+q :=
  tracking period (fun γ => ⟨edges γ, periods_agree γ⟩) g hg

def vertex {n : ℕ} (k : Fin (n+1)) : Simplex n := stdSimplex.vertex k

lemma vertex_side (j : Fin 3) (k : Fin 2) : side j (vertex k) = vertex (j.succAbove k) :=
  stdSimplex.map_vertex _ _

lemma par_vertex0 : par (vertex 0) = 0 := by
  apply Subtype.ext
  change (stdSimplex.vertex (0 : Fin 2) : Simplex 1).val 1 = 0
  simp [stdSimplex.vertex]

lemma par_vertex1 : par (vertex 1) = 1 := by
  apply Subtype.ext
  change (stdSimplex.vertex (1 : Fin 2) : Simplex 1).val 1 = 1
  simp [stdSimplex.vertex]

lemma simplex_log {n : ℕ} (F : C(Simplex n, ℂ)) (hf : ∀ x, F x ≠ 0) :
    ∃ L : C(Simplex n, ℂ), ∀ x, Complex.exp (L x) = F x := by
  let p : Simplex n := vertex 0
  haveI : ContractibleSpace (Simplex n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨p.val, p.property⟩
  haveI : LocallyPathConnectedSpace (Simplex n) :=
    Convex.locallyPathConnectedSpace _ (convex_stdSimplex ℝ _)
  let f : C(Simplex n, Nz) := ⟨fun x => ⟨F x, hf x⟩, F.continuous.subtype_mk _⟩
  obtain ⟨L, ⟨_, he⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f p (Complex.log (F p)) (Subtype.ext (Complex.exp_log (hf p)))
  exact ⟨L, fun x => congrArg Subtype.val (congrFun he x)⟩

def incr (F : C(Y, ℂ)) (σ : C(Simplex 1,Y)) (L : C(Simplex 1,ℂ)) : ℂ :=
  (L (vertex 1) - Complex.log (F (σ (vertex 1)))) -
    (L (vertex 0) - Complex.log (F (σ (vertex 0))))

lemma integral_incr (F : C(Y, ℂ)) (h : ∀ y, F y ≠ 0) (σ : C(Simplex 1,Y)) :
    ∃ m : ℤ, ∀ L : C(Simplex 1,ℂ), (∀ p, Complex.exp (L p) = F (σ p)) →
      (m : ℂ) * turn = incr F σ L := by
  obtain ⟨M, hm⟩ := simplex_log (F.comp σ) (fun x => h _)
  change ∀ p, Complex.exp (M p) = F (σ p) at hm
  have hw (k : Fin 2) : Complex.exp (M (vertex k) - Complex.log (F (σ (vertex k)))) = 1 := by
    rw [Complex.exp_sub, hm, Complex.exp_log (h _), div_self (h _)]
  have hz : Complex.exp (incr F σ M) = 1 := by
    rw [incr, Complex.exp_sub, hw, hw, div_one]
  obtain ⟨m, he⟩ := Complex.exp_eq_one_iff.mp hz
  refine ⟨m, fun L hl => ?_⟩
  have hc : IsLocallyConstant (fun p => L p - M p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    apply local_log (L.continuous.continuousAt.sub M.continuous.continuousAt)
    filter_upwards with q
    rw [Pi.sub_apply, Complex.exp_sub, hl, hm, div_self (h _)]
  have aux := hc.apply_eq_of_preconnectedSpace (vertex 0) (vertex 1)
  change L (vertex 0) - M (vertex 0) = L (vertex 1) - M (vertex 1) at aux
  change incr F σ M = (m:ℂ) * turn at he
  rw [← he, incr, incr]
  linear_combination aux

lemma winding_cocycle (F : C(Y, ℂ)) (h : ∀ y, F y ≠ 0) :
    ∃ c : Cochain Y 1, delta c = 0 ∧
      ∀ (a : C(Time,Y)) (L : C(Time,ℂ)), (∀ u, Complex.exp (L u) = F (a u)) →
        (ev c a : ℂ) * turn = (L 1 - Complex.log (F (a 1))) - (L 0 - Complex.log (F (a 0))) := by
  choose c hc using integral_incr F h
  refine ⟨c, ?_, fun a L hl => ?_⟩
  · funext σ
    obtain ⟨L, hL⟩ := simplex_log (F.comp σ) (fun x => h _)
    let f (k : Fin 3) := L (vertex k) - Complex.log (F (σ (vertex k)))
    have e (j : Fin 3) : (c (σ.comp (side j)) : ℂ) * turn =
        f (j.succAbove 1) - f (j.succAbove 0) := by
      rw [hc _ (L.comp (side j)) (fun x => hL _)]
      simp only [incr, ContinuousMap.comp_apply, vertex_side, f]
    have a : (c (σ.comp (side 0)) : ℂ) * turn = f 2 - f 1 := e 0
    have b : (c (σ.comp (side 1)) : ℂ) * turn = f 2 - f 0 := e 1
    have d : (c (σ.comp (side 2)) : ℂ) * turn = f 1 - f 0 := e 2
    have ht : c (σ.comp (side 0)) - c (σ.comp (side 1)) + c (σ.comp (side 2)) = 0 := by
      apply Int.cast_injective (α := ℂ)
      apply mul_right_cancel₀ turn_ne
      push_cast
      rw [add_mul, sub_mul, a, b, d]
      ring
    unfold side at ht
    rw [Fin.succAbove_zero] at ht
    norm_num [delta, Fin.sum_univ_succ]
    linarith
  · unfold ev
    rw [hc _ (L.comp par) (fun x => hl _)]
    simp only [incr, ContinuousMap.comp_apply, par_vertex0, par_vertex1]

lemma detect (F : C(Y,ℂ)) (hf : ∀ y, F y ≠ 0) (a b : C(Time,Y))
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hn : (F (a 0)).re < 0) (hp : 0 < (F (a 1)).re)
    (ha : ∀ u, Slit (-Complex.I * F (a u))) (hb : ∀ u, Slit (Complex.I * F (b u))) :
    ∃ c : Cochain Y 1, delta c = 0 ∧ ev c a ≠ ev c b := by
  obtain ⟨c, hc, he⟩ := winding_cocycle F hf
  refine ⟨c, hc, fun h => ?_⟩
  have lift (p : C(Time,Y)) (d : ℂ) (hd : d ≠ 0) (hs : ∀ u, Slit (d * F (p u))) :
      (ev c p : ℂ) * turn =
        (Complex.log (d * F (p 1)) - Complex.log d - Complex.log (F (p 1))) -
        (Complex.log (d * F (p 0)) - Complex.log d - Complex.log (F (p 0))) := by
    let L : C(Time,ℂ) := ⟨fun u => Complex.log (d * F (p u)) - Complex.log d,
      ((continuous_const.mul (F.continuous.comp p.continuous)).clog hs).sub continuous_const⟩
    apply he p L
    intro u
    change Complex.exp (Complex.log (d * F (p u)) - Complex.log d) = _
    rw [Complex.exp_sub, Complex.exp_log hd, Complex.exp_log (mul_ne_zero hd (hf _))]
    exact mul_div_cancel_left₀ _ hd
  have l := lift a (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) ha
  have r := lift b Complex.I Complex.I_ne_zero hb
  rw [← h, ← h0, ← h1] at r
  have e0 : (Complex.I * F (a 0)).im < 0 := by simpa using hn
  have e1 : 0 < (Complex.I * F (a 1)).im := by simpa using hp
  have q := congrArg Complex.im (l.symm.trans r)
  simp only [neg_mul, Complex.sub_im, Complex.log_im,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg e0,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos e1] at q
  linarith [Real.pi_pos]

abbrev Center := Fiber proj base

def branch (s : Bool) : C(Time, Center) := fiberArc goodB slit_base.1 s

lemma branch_end {i : Time} (hi : i = 0 ∨ i = 1) : branch true i = branch false i := by
  have e : signed true (arcB (t base) i) = signed false (arcB (t base) i) := by
    refine Prod.ext rfl ?_
    rcases hi with h|h
    · simp [h, signed, flipY, goodB.zero]
    · simp [h, signed, flipY, goodB.one]
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext rfl ?_
  let q (s : Bool) := signed s (arcB (t base) i)
  change line (affineVec (q true).1 (q true).2) = line (affineVec (q false).1 (q false).2)
  rw [show q true = q false from e]

def Separates (F : C(Center, ℂ)) : Prop :=
  (∀ y, F y ≠ 0) ∧ (F (branch true 0)).re < 0 ∧ 0 < (F (branch true 1)).re ∧
  (∀ u, Slit (-Complex.I * F (branch true u))) ∧
  (∀ u, Slit (Complex.I * F (branch false u)))

lemma period_of_separator {F : C(Center,ℂ)} (h : Separates F) :
    ∃ c, delta c = 0 ∧ period c ≠ 0 := by
  obtain ⟨hf, hn, hp, ha, hb⟩ := h
  obtain ⟨c, hc, hne⟩ := detect F hf _ _ (branch_end (Or.inl rfl)) (branch_end (Or.inr rfl))
    hn hp ha hb
  refine ⟨c, hc, fun h => hne ?_⟩
  have he := congrFun h 1
  change -(ev c (branch true) - ev c (branch false)) = 0 at he
  omega

/- On the base fiber a candidate is the map given in homogeneous coordinates by
    (‖X‖² + ‖Y‖² - ‖Z‖²/2 + I * Im (Y * conj X)) / (‖X‖² + ‖Y‖² + ‖Z‖²).
On the arc from 1/2 to 1 the two sheets have opposite imaginary parts.
At infinity the value is 1. -/
lemma sep_real_aux (x y : ℝ) (hy : y^2 = x*(1-x)*(1/2-x))
    (he : x^2 + y^2 = 1/2) : False := by
  have hx : x < 1 := by nlinarith [sq_nonneg y]
  have hu : x ≤ 1/2 := by
    by_contra! h
    have h1 : 0 < x*(1-x) := mul_pos (by linarith) (by linarith)
    have h2 := mul_neg_of_pos_of_neg h1 (show 1/2-x < 0 by linarith)
    nlinarith
  have hv : 0 ≤ x := by
    by_contra! h
    have h1 : x*(1-x) < 0 := mul_neg_of_neg_of_pos h (by linarith)
    have h2 := mul_neg_of_neg_of_pos h1 (show 0 < 1/2-x by linarith)
    nlinarith
  have h3 := mul_nonneg (show 0 ≤ 1/4 - x*(1-x) by nlinarith [sq_nonneg (x-1/2)])
    (show 0 ≤ 1/2-x by linarith)
  nlinarith

lemma sep_complex_aux (x y : ℂ) (hy : y^2 = x*(1-x)*(1/2-x))
    (he : Complex.normSq x + Complex.normSq y = 1/2)
    (hi : (y * star x).im = 0) : False := by
  have hx : x ≠ 0 := by
    intro h
    rw [h] at hy he
    simp at hy
    simp [hy] at he
  have hr : (y / x).im = 0 := by
    rw [Complex.div_im]
    simp [Complex.mul_im] at hi
    rw [← sub_div, show y.im * x.re - y.re * x.im = 0 by linarith, zero_div]
  let r := (y/x).re
  have hr' : (r : ℂ) = y / x := Complex.ext rfl hr.symm
  have hyr : y = r * x := (eq_div_iff hx |>.mp hr').symm
  have eq : (r : ℂ)^2 * x = (1-x)*(1/2-x) := by
    apply mul_right_cancel₀ hx
    rw [hyr] at hy
    linear_combination hy
  have h_im : x.im = 0 := by
    have q := congrArg Complex.im eq
    simp [sq, Complex.mul_im, Complex.mul_re, div_eq_mul_inv] at q
    by_contra hn
    have k : x.re = (r*r + 1 + 1/2)/2 := by
      apply mul_right_cancel₀ hn
      linarith
    have ex := Complex.normSq_nonneg y
    rw [Complex.normSq_apply] at he
    nlinarith [sq_nonneg x.im, sq_nonneg r]
  have hx' : (x.re : ℂ) = x := Complex.ext rfl h_im.symm
  have hy' : (y.re : ℂ) = y := by
    refine Complex.ext rfl ?_
    simp [hyr, h_im]
  apply sep_real_aux x.re y.re
  · apply Complex.ofReal_injective
    push_cast
    rw [hx', hy']
    exact hy
  · have k : y.im = 0 := by simp [hyr, h_im]
    rw [Complex.normSq_apply, Complex.normSq_apply, k, h_im] at he
    linarith

lemma line_scale {v u : VectorRep 3} (h : line v = line u) :
    ∃ c : ℂ, c ≠ 0 ∧ u.val = c • v.val := by
  have e : Submodule.span ℂ {v.val} = Submodule.span ℂ {u.val} := Quotient.exact h
  have hu : u.val ∈ Submodule.span ℂ {v.val} := e.symm ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨c, fun he => u.property ?_, hc.symm⟩
  rw [← hc, he, zero_smul]

lemma cubic_scale (z : Curve) (v : Aff 3) (c : ℂ) :
    cubic z (c • v) = c^3 * cubic z v := by
  simp only [cubic, Pi.smul_apply, smul_eq_mul]
  ring

def den (v : Aff 3) : ℝ :=
  Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2)

def ratio (v : Aff 3) : ℂ :=
  ⟨(Complex.normSq (v 0) + Complex.normSq (v 1) - Complex.normSq (v 2)/2) / den v,
    (v 1 * star (v 0)).im / den v⟩

lemma den_pos (v : VectorRep 3) : 0 < den v.val := by
  have h (i : Fin 3) := Complex.normSq_nonneg (v.val i)
  by_contra! hn
  unfold den at hn
  apply v.property
  funext i
  apply Complex.normSq_eq_zero.mp
  fin_cases i
  · change Complex.normSq (v.val 0) = 0
    linarith [h 0,h 1,h 2]
  · change Complex.normSq (v.val 1) = 0
    linarith [h 0,h 1,h 2]
  · change Complex.normSq (v.val 2) = 0
    linarith [h 0,h 1,h 2]

lemma ratio_scale (v : Aff 3) {c : ℂ} (hc : c ≠ 0) : ratio (c • v) = ratio v := by
  have h := (Complex.normSq_pos.mpr hc).ne'
  have hd : den (c • v) = Complex.normSq c * den v := by
    simp [den, map_mul, mul_add]
  have e : (c*v 1 * star (c*v 0)).im = Complex.normSq c * (v 1 * star (v 0)).im := by
    rw [star_mul, show c*v 1 * (star (v 0) * star c) = c*star c*(v 1*star (v 0)) by ring]
    rw [show c * star c = _ from Complex.mul_conj c]
    simp
  apply Complex.ext
  · simp only [ratio, hd, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← mul_add, mul_div_assoc, ← mul_sub, mul_div_mul_left _ _ h]
  · simp only [ratio, hd, Pi.smul_apply, smul_eq_mul, e, mul_div_mul_left _ _ h]

def projectRatio (p : Projective 3) : ℂ := ratio p.out.val

lemma projectRatio_line (v : VectorRep 3) : projectRatio (line v) = ratio v.val := by
  obtain ⟨c,hc,e⟩ := line_scale (v := v) (u := (line v).out) (Quotient.out_eq _).symm
  rw [projectRatio,e,ratio_scale _ hc]

lemma cont_projectRatio : Continuous projectRatio := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun v : VectorRep 3 => projectRatio (line v))
  simp_rw [projectRatio_line]
  have cv (i : Fin 3) : Continuous (fun v : VectorRep 3 => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have cn (i : Fin 3) := Complex.continuous_normSq.comp (cv i)
  have hd : Continuous (fun v : VectorRep 3 => den v.val) :=
    ((cn 0).add (cn 1)).add (cn 2)
  have hn : ∀ v : VectorRep 3, den v.val ≠ 0 := fun v => (den_pos v).ne'
  have cr : Continuous (fun v : VectorRep 3 => (ratio v.val).re) := by
    exact (((cn 0).add (cn 1)).sub ((cn 2).div_const _)).div hd hn
  have ci : Continuous (fun v : VectorRep 3 => (ratio v.val).im) := by
    exact (Complex.continuous_im.comp ((cv 1).mul (cv 0).star)).div hd hn
  have ce : Continuous (fun v : VectorRep 3 => ((ratio v.val).re : ℂ) +
      ((ratio v.val).im : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp cr).add ((Complex.continuous_ofReal.comp ci).mul continuous_const)
  simpa only [Complex.re_add_im] using ce

lemma sep_nz (v : VectorRep 3) (h : cubic base v.val = 0) : ratio v.val ≠ 0 := by
  intro he
  by_cases hz : v.val 2 = 0
  · have e := congrArg Complex.re he
    simp only [ratio, hz, map_zero, Complex.zero_re, zero_div, sub_zero] at e
    have hd := den_pos v
    unfold den at hd
    rw [hz, map_zero, add_zero] at hd
    exact div_ne_zero hd.ne' (den_pos v).ne' e
  let u := (v.val 2)⁻¹ • v.val
  have hu : cubic base u = 0 := by rw [show u = _ from rfl, cubic_scale, h, mul_zero]
  have hr : ratio u = 0 := (ratio_scale _ (inv_ne_zero hz)).trans he
  have h2 : u 2 = 1 := inv_mul_cancel₀ hz
  have hn : den u ≠ 0 := (den_pos ⟨u,fun h => one_ne_zero (h2.symm.trans (congrFun h 2))⟩).ne'
  apply sep_complex_aux (u 0) (u 1)
  · rw [cubic, h2, show t base = 1/2 from rfl] at hu
    linear_combination hu
  · have e := congrArg Complex.re hr
    simp only [ratio, h2, map_one, Complex.zero_re, div_eq_zero_iff, hn, or_false] at e
    linarith
  · have e := congrArg Complex.im hr
    simpa only [ratio, Complex.zero_im, div_eq_zero_iff, hn, or_false] using e

def sepF : C(Center,ℂ) :=
  ⟨fun p => projectRatio p.val.val.2, cont_projectRatio.comp
    (continuous_subtype_val.comp continuous_subtype_val).snd⟩

lemma sepF_ne (p : Center) : sepF p ≠ 0 := by
  obtain ⟨v, hv, he⟩ := p.val.property
  change cubic (proj p.val) v.val = 0 at he
  rw [p.property] at he
  change projectRatio p.val.val.2 ≠ 0
  rw [← hv, projectRatio_line]
  exact sep_nz v he

lemma sepF_branch (s : Bool) (u : Time) :
    sepF (branch s u) = ratio (affineVec (arcB (t base) u).1
      (if s then (arcB (t base) u).2 else -(arcB (t base) u).2)).val := by
  cases s
  · exact projectRatio_line (affineVec (arcB (t base) u).1 (-(arcB (t base) u).2))
  · exact projectRatio_line (affineVec (arcB (t base) u).1 (arcB (t base) u).2)

lemma real_rt {r : ℝ} (h : 0 ≤ r) : ∃ s : ℝ, 0 ≤ s ∧ rt r = s := by
  refine ⟨r ^ ((1:ℝ)/2), Real.rpow_nonneg h _, ?_⟩
  rw [Complex.ofReal_cpow h]
  simp [rt]

lemma arcB_sign (u : Time) :
    0 ≤ ((arcB (t base) u).2 * star (arcB (t base) u).1).im := by
  have a := u.property.1
  have b := u.property.2
  obtain ⟨r,hr,er⟩ := real_rt a
  obtain ⟨s,hs,es⟩ := real_rt (sub_nonneg.mpr b)
  obtain ⟨q,hq,eq⟩ := real_rt (show 0 ≤ (1+u.val)/2 by linarith)
  have hx : 1 - (1-U u)*(1-t base) = (((1+u.val)/2 : ℝ) : ℂ) := by
    change 1 - (1-(u.val : ℂ))*(1-1/2) = _
    push_cast
    ring
  simp only [arcB, hx, weight]
  rw [show (1-U u) = ((1-u.val : ℝ) : ℂ) by simp [U], es,
    show U u = (u.val : ℂ) from rfl, er, eq, show t base = 1/2 from rfl]
  have hx' : 0 ≤ (1+u.val)/2 := by linarith
  refine le_of_le_of_eq (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)
    (mul_nonneg hr hs)) hq) hx') ?_
  norm_num [Complex.mul_im, Complex.mul_re, div_eq_mul_inv] <;> ring

lemma slit_weak {z : ℂ} (hn : z ≠ 0) (hr : 0 ≤ z.re) : Slit z := by
  apply Complex.mem_slitPlane_iff.mpr
  rcases hr.eq_or_lt with e|e
  · exact Or.inr fun h => hn (Complex.ext e.symm h)
  · exact Or.inl e

theorem separator : ∃ F : C(Center,ℂ), Separates F := by
  refine ⟨sepF, sepF_ne, ?_, ?_, ?_, ?_⟩
  · rw [sepF_branch]
    norm_num [arcB, w0, U, show t base = 1/2 from rfl, ratio, den, affineVec,
      Complex.normSq_apply, div_eq_mul_inv, show ∀ x y : ℂ, ![x,y,(1:ℂ)] (2 : Fin 3) = 1 from fun _ _ => rfl]
  · rw [sepF_branch]
    norm_num [arcB, w1, U, show t base = 1/2 from rfl, ratio, den, affineVec,
      Complex.normSq_apply, div_eq_mul_inv, show ∀ x y : ℂ, ![x,y,(1:ℂ)] (2 : Fin 3) = 1 from fun _ _ => rfl]
  · intro u
    apply slit_weak (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sepF_ne _))
    rw [sepF_branch]
    simpa [ratio, affineVec] using div_nonneg (arcB_sign u)
      (den_pos (affineVec (arcB (t base) u).1 (arcB (t base) u).2)).le
  · intro u
    apply slit_weak (mul_ne_zero Complex.I_ne_zero (sepF_ne _))
    rw [sepF_branch]
    rw [Complex.I_mul_re]
    change 0 ≤ - ((-(arcB (t base) u).2 * star (arcB (t base) u).1).im / _)
    rw [neg_mul, Complex.neg_im, neg_div, neg_neg]
    exact div_nonneg (arcB_sign u) (den_pos _).le

theorem nonzero_period : ∃ c, delta c = 0 ∧ period c ≠ 0 := by
  obtain ⟨F, h⟩ := separator
  exact period_of_separator h

section Geometric

/- The two possible local square roots suffice to propagate membership in
a clopen subset through every affine fiber. The final point is a limit. -/

lemma line_of_scale (v u : VectorRep 3) {c : ℂ} (hc : c ≠ 0)
    (e : v.val = c • u.val) : line v = line u := by
  apply Quotient.sound
  change Submodule.span ℂ {v.val} = Submodule.span ℂ {u.val}
  rw [e, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]


lemma const_prop {D : Type} [TopologicalSpace D] [PreconnectedSpace D] (P : D → Prop)
    (h : ∀ i, ∀ᶠ j in 𝓝 i, P j ↔ P i) (i : D) (hi : P i) (j : D) : P j := by
  let V := {i | P i}
  have hc : IsClopen V := by
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [h x] with y hy
      exact fun k => hx (hy.mp k)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      filter_upwards [h x] with y hy
      exact hy.mpr hx
  show j ∈ V
  rw [hc.eq_univ ⟨i,hi⟩]
  trivial

lemma near_clopen {D E : Type} [TopologicalSpace D] [TopologicalSpace E] {f : D → E}
    {x : D} (hf : ContinuousAt f x) {V : Set E} (hV : IsClopen V) :
    ∀ᶠ y in 𝓝 x, f y ∈ V ↔ f x ∈ V := by
  by_cases h : f x ∈ V
  · filter_upwards [hf (hV.2.mem_nhds h)] with y hy
    exact iff_of_true hy h
  · filter_upwards [hf (hV.1.isOpen_compl.mem_nhds h)] with y hy
    exact iff_of_false hy h

def rhs (z : Curve) (x : ℂ) := x*(1-x)*(t z-x)

def atAff (z : Curve) (x y : ℂ) (h : y^2 = rhs z x) : Fiber proj z :=
  ⟨point z (x,y) h,rfl⟩

lemma cont_sub {D E : Type} [TopologicalSpace D] [TopologicalSpace E] {p : E → Prop}
    {f : D → Subtype p} {x : D} (h : ContinuousAt (fun y => (f y).val) x) :
    ContinuousAt f x := tendsto_subtype_rng.mpr h

lemma atAff_cont (z : Curve) {y : ℂ → ℂ} {x : ℂ} (hy : ContinuousAt y x)
    (h : ∀ a, (y a)^2 = rhs z a) :
    ContinuousAt (fun a => atAff z a (y a) (h a)) x := by
  have hv : ContinuousAt (fun a => affineVec a (y a)) x := by
    apply cont_sub
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact continuousAt_id
    · exact hy
    · exact continuousAt_const
  have hl : Continuous (line (r := 3)) := continuous_quotient_mk'
  apply cont_sub
  apply cont_sub
  exact continuousAt_const.prodMk (hl.continuousAt.comp hv)

lemma local_sqrt (a : ℂ) : ∃ r : ℂ → ℂ, ContinuousAt r a ∧ ∀ b, r b ^ 2 = b := by
  by_cases ha : 0 ≤ a.re ∨ a.im ≠ 0
  · exact ⟨rt,rt_cont ha,rt_sq⟩
  push Not at ha
  exact ⟨fun b => Complex.I * rt (-b), continuousAt_const.mul
    ((rt_cont (z := -a) (.inl (by simp; linarith [ha.1]))).comp_of_eq
      continuousAt_id.neg rfl), fun b => by rw [mul_pow,Complex.I_sq,rt_sq]; ring⟩

lemma affine_all (z : Curve) (V : Set (Fiber proj z)) (hV : IsClopen V)
    (h0 : atAff z 0 0 (by simp [rhs]) ∈ V) :
    ∀ x y (h : y^2 = rhs z x), atAff z x y h ∈ V := by
  let P := fun x => ∀ y (h : y^2 = rhs z x), atAff z x y h ∈ V
  refine const_prop P ?_ 0 ?_
  · intro x
    obtain ⟨r,hr,he⟩ := local_sqrt (rhs z x)
    let g := r ∘ rhs z
    have hg : ContinuousAt g x := hr.comp (by unfold rhs; fun_prop)
    have k (a) : (g a)^2 = rhs z a := he _
    have n (a) : (-g a)^2 = rhs z a := by rw [neg_sq,k]
    have e (a) : P a ↔ atAff z a (g a) (k a) ∈ V ∧ atAff z a (-g a) (n a) ∈ V := by
      refine ⟨fun H => ⟨H _ _,H _ _⟩,fun H y hy => ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans (k a).symm) with h|h
      · subst y
        exact H.1
      · subst y
        exact H.2
    filter_upwards [near_clopen (atAff_cont z hg k) hV,
      near_clopen (atAff_cont z hg.neg n) hV] with a ha hb
    exact (e a).trans ((and_congr ha hb).trans (e x).symm)
  · intro y hy
    have h : y = 0 := by simpa [rhs] using hy
    subst y
    exact h0

lemma clopen_point {D : Type} [TopologicalSpace D] (p : D)
    (h : ∀ V : Set D, IsClopen V → p ∈ V → ∀ q, q ∈ V) : ConnectedSpace D := by
  apply connectedSpace_iff_clopen.mpr
  refine ⟨⟨p⟩, fun V hv => ?_⟩
  by_cases hp : p ∈ V
  · exact Or.inr (Set.eq_univ_of_forall (h V hv hp))
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr (h Vᶜ hv.compl hp)

def inFiber (z : Curve) (v : VectorRep 3) (he : cubic z v.val = 0) : Fiber proj z :=
  ⟨⟨(z,line v),v,rfl,he⟩,rfl⟩

lemma inFiber_eq {z : Curve} {v u : VectorRep 3} {he : cubic z v.val = 0}
    {hu : cubic z u.val = 0} (h : line v = line u) : inFiber z v he = inFiber z u hu :=
  Subtype.ext (Subtype.ext (Prod.ext rfl h))

lemma finite_chart {z : Curve} {V : Set (Fiber proj z)} (hV : IsClopen V)
    (h0 : atAff z 0 0 (by simp [rhs]) ∈ V) {v : VectorRep 3} (he : cubic z v.val = 0)
    (hn : v.val 2 ≠ 0) : inFiber z v he ∈ V := by
  let u := (v.val 2)⁻¹ • v.val
  have h2 : u 2 = 1 := inv_mul_cancel₀ hn
  have e : (affineVec (u 0) (u 1)).val = u := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
  have k : (u 1)^2 = rhs z (u 0) := by
    have h : cubic z u = 0 := by unfold u; rw [cubic_scale,he,mul_zero]
    rw [cubic,h2] at h
    unfold rhs
    linear_combination h
  have h : atAff z (u 0) (u 1) k = inFiber z v he := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    exact line_of_scale _ _ (inv_ne_zero hn) e
  rw [← h]
  exact affine_all z V hV h0 _ _ k

def infY (z : Curve) (a : ℂ) := rt ((1-a^2)*(1-t z*a^2))

lemma infY_sq (z : Curve) (a : ℂ) : infY z a ^ 2 = (1-a^2)*(1-t z*a^2) :=
  rt_sq _

lemma infY_ne (z : Curve) : infY z 0 ≠ 0 := by
  intro h
  have e := infY_sq z 0
  simp [h] at e

def infVec (z : Curve) (a : ℂ) : VectorRep 3 :=
  ⟨![a,infY z a,a^3], by
    intro h
    have e : a = 0 := congrFun h 0
    subst a
    exact infY_ne z (congrFun h 1)⟩

lemma inf_mem (z : Curve) (a : ℂ) : cubic z (infVec z a).val = 0 := by
  change infY z a ^ 2 * a^3 - a * (a-a^3) * (a-t z*a^3) = 0
  rw [infY_sq]
  ring

lemma inf_cont (z : Curve) :
    ContinuousAt (fun a => inFiber z (infVec z a) (inf_mem z a)) 0 := by
  have hv : ContinuousAt (infVec z) 0 := by
    apply cont_sub
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact continuousAt_id
    · have hc : ContinuousAt (fun a : ℂ => (1-a^2)*(1-t z*a^2)) 0 := by fun_prop
      exact (rt_cont (z := (1-(0:ℂ)^2)*(1-t z*0^2)) (.inl (by simp))).comp_of_eq hc rfl
    · exact continuousAt_id.pow 3
  have hl : Continuous (line (r := 3)) := continuous_quotient_mk'
  apply cont_sub
  apply cont_sub
  exact continuousAt_const.prodMk (hl.continuousAt.comp hv)

lemma fiber_conn (z : Curve) : ConnectedSpace (Fiber proj z) := by
  apply clopen_point (atAff z 0 0 (by simp [rhs]))
  intro V hV h0 x
  obtain ⟨v,hv,he⟩ := x.val.property
  have hz : x.val.val.1 = z := x.property
  rw [hz] at he
  have ex : x = inFiber z v he := Subtype.ext (Subtype.ext (Prod.ext hz hv.symm))
  rw [ex]
  by_cases hn : v.val 2 = 0
  · have hx : v.val 0 = 0 := by simpa [cubic,hn] using he
    have hy : v.val 1 ≠ 0 := by
      intro hy
      apply v.property
      funext i
      fin_cases i
      · exact hx
      · exact hy
      · exact hn
    have ee : line v = line (infVec z 0) := by
      apply line_of_scale _ _ (div_ne_zero hy (infY_ne z))
      funext i
      fin_cases i
      · change v.val 0 = v.val 1 / infY z 0 * 0
        rw [hx,mul_zero]
      · change v.val 1 = v.val 1 / infY z 0 * infY z 0
        rw [div_mul_cancel₀ _ (infY_ne z)]
      · change v.val 2 = v.val 1 / infY z 0 * 0^3
        simp [hn]
    rw [inFiber_eq (he := he) (hu := inf_mem z 0) ee]
    have hlim := (inf_cont z).continuousWithinAt (s := {0}ᶜ)
    apply hV.1.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact finite_chart hV h0 (inf_mem z a) (pow_ne_zero 3 ha)
  exact finite_chart hV h0 he hn

/- A turn about zero multiplies the fourth root by I. Reflecting the
parameter across one half gives a path to the same point with no winding
about zero. Traversing one and reversing the other gives a loop outside H. -/

lemma curve_ext {x y : Curve} (h : t x = t y) (e : w x = w y) : x = y :=
  Subtype.ext (Prod.ext h e)

lemma curve_lift (z : Curve) (L R : C(Time,ℂ))
    (hr : ∀ i, Complex.exp (R i) = 1-Complex.exp (L i))
    (h0 : Complex.exp (L 0) = t z) :
    ∃ y : Curve, ∃ γ : Path z y, (∀ i, t (γ i) = Complex.exp (L i)) ∧
      w y = w z * Complex.exp (((L 1 + R 1) - (L 0 + R 0))/4) := by
  let W := fun i => w z * Complex.exp (((L i + R i) - (L 0 + R 0))/4)
  have hc : Continuous W := by unfold W; fun_prop
  have e (i) : W i ^ 4 = Complex.exp (L i) * (1-Complex.exp (L i)) := by
    have k (u : ℂ) : Complex.exp (u/4) ^ 4 = Complex.exp u := by
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [show W i = _ from rfl, mul_pow, w4,k,Complex.exp_sub,Complex.exp_add,
      Complex.exp_add,hr i,hr 0,h0]
    exact mul_div_cancel₀ _ (mul_ne_zero (tn z) (un z))
  let a : Time → Curve := fun i =>
    ⟨(Complex.exp (L i),W i),e i,mul_ne_zero (wn z) (Complex.exp_ne_zero _)⟩
  have ca : Continuous a :=
    ((Complex.continuous_exp.comp L.continuous).prodMk hc).subtype_mk _
  have ha : a 0 = z := curve_ext h0 (by change W 0 = w z; simp [W])
  exact ⟨a 1,⟨⟨a,ca⟩,ha,rfl⟩, fun i => rfl, rfl⟩

lemma orbit (z : Curve) (hz : t z = 1/2) :
    ∃ y : Curve, t y = 1/2 ∧ w y = Complex.I * w z ∧
    ∃ (γ : Path z y) (L R : C(Time,ℂ)), (∀ i, t (γ i) = Complex.exp (L i)) ∧
      (∀ i, 1-t (γ i) = Complex.exp (R i)) ∧ L 1 = L 0 + turn ∧ R 1 = R 0 := by
  let L : C(Time,ℂ) := ⟨fun i => Complex.log (t z) + turn * U i,
    continuous_const.add (continuous_const.mul cU)⟩
  have e (i) : Complex.exp (L i) = t z * Complex.exp (turn * U i) := by
    change Complex.exp (Complex.log (t z) + _) = _
    rw [Complex.exp_add, Complex.exp_log (tn z)]
  have h0 : Complex.exp (L 0) = t z := by simp [e,U]
  have h1 : L 1 = L 0 + turn := by simp [L,U]
  have h2 : Complex.exp (L 1) = Complex.exp (L 0) := by
    rw [h1,Complex.exp_add,turn, Complex.exp_two_pi_mul_I, mul_one]
  have hs (i) : Slit (1-Complex.exp (L i)) := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hn : ‖Complex.exp (L i)‖ = 1/2 := by
      rw [e,hz,norm_mul,Complex.norm_exp]
      norm_num [turn,U]
    simp only [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm (Complex.exp (L i))]
  let R : C(Time,ℂ) := ⟨fun i => Complex.log (1-Complex.exp (L i)),
    (continuous_const.sub (Complex.continuous_exp.comp L.continuous)).clog hs⟩
  have hr (i) : Complex.exp (R i) = 1-Complex.exp (L i) :=
    Complex.exp_log (Complex.slitPlane_ne_zero (hs i))
  have hr1 : R 1 = R 0 := by simp only [R,ContinuousMap.coe_mk,h2]
  obtain ⟨y,γ,ht,hw⟩ := curve_lift z L R hr h0
  refine ⟨y, ?_, ?_, γ,L,R,ht,fun i => by rw [hr,ht],h1,hr1⟩
  · rw [← γ.target,ht,h2,h0,hz]
  · rw [hw,h1,hr1, show (L 0 + turn + R 0 - (L 0 + R 0))/4 =
        (Real.pi : ℂ)/2*Complex.I by unfold turn; ring,
        Complex.exp_pi_div_two_mul_I,mul_comm]

lemma path_mem {z y : Curve} {V : Set Curve} (hV : IsClopen V) (γ : Path z y) :
    z ∈ V ↔ y ∈ V := by
  have e (i j : Time) (hi : γ i ∈ V) : γ j ∈ V := by
    change j ∈ γ ⁻¹' V
    rw [(hV.preimage γ.continuous).eq_univ ⟨i,hi⟩]
    trivial
  simpa only [γ.source,γ.target] using
    (show γ 0 ∈ V ↔ γ 1 ∈ V from ⟨e 0 1, e 1 0⟩)

lemma central_all {V : Set Curve} (hV : IsClopen V) (hb : base ∈ V)
    (y : Curve) (hy : t y = 1/2) : y ∈ V := by
  obtain ⟨a,ha,ea,γ,_⟩ := orbit base rfl
  obtain ⟨b,hb',eb,η,_⟩ := orbit a ha
  obtain ⟨c,hc,ec,δ,_⟩ := orbit b hb'
  have ma := (path_mem hV γ).mp hb
  have mb := (path_mem hV η).mp ma
  have mc := (path_mem hV δ).mp mb
  have eb' : w b = -w base := by rw [eb,ea,← mul_assoc, Complex.I_mul_I,neg_one_mul]
  have ec' : w c = -w a := by rw [ec,eb',mul_neg,ea]
  have e : (w y ^ 2)^2 = (w base ^ 2)^2 := by
    rw [← pow_mul,← pow_mul,show 2*2 = 4 from rfl,w4,w4,hy,show t base = 1/2 from rfl]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with h|h
    · rw [curve_ext (y := base) hy h]
      exact hb
    · rw [curve_ext (hy.trans hb'.symm) (h.trans eb'.symm)]
      exact mb
  · have h' : w y ^ 2 = w a ^ 2 := by rw [ea,mul_pow,Complex.I_sq,neg_one_mul,k]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h|h
    · rw [curve_ext (hy.trans ha.symm) h]
      exact ma
    · rw [curve_ext (hy.trans hc.symm) (h.trans ec'.symm)]
      exact mc

lemma curve_conn : ConnectedSpace Curve := by
  apply clopen_point base
  intro V hV hb z
  have hp : IsPathConnected ({0,1}ᶜ : Set ℂ) := by
    apply Set.Countable.isPathConnected_compl_of_one_lt_rank
    · rw [Complex.rank_real_complex]
      norm_num
    · exact Set.countable_insert.mpr (Set.countable_singleton _)
  have hm (x : Curve) : t x ∈ ({0,1}ᶜ : Set ℂ) := by
    simp [tn x, Ne.symm (sub_ne_zero.mp (un x))]
  obtain ⟨γ,hγ⟩ := hp.joinedIn _ (hm z) _ (hm base)
  have hh (i) : γ i ≠ 0 ∧ γ i ≠ 1 := by simpa using hγ i
  obtain ⟨L,hl⟩ := exists_log γ.toContinuousMap (fun i => (hh i).1)
  obtain ⟨R,hr⟩ := exists_log ⟨fun i => 1-γ i,continuous_const.sub γ.continuous⟩
    (fun i => sub_ne_zero.mpr (Ne.symm (hh i).2))
  change ∀ i, Complex.exp (L i) = γ i at hl
  change ∀ i, Complex.exp (R i) = 1-γ i at hr
  obtain ⟨y,η,he,_⟩ := curve_lift z L R (fun i => by rw [hr,hl]) ((hl 0).trans γ.source)
  exact (path_mem hV η).mpr (central_all hV hb y (by rw [← η.target,he,hl,γ.target]; rfl))

lemma fixed_log (γ : Path base base)
    (h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ H) :
    ∃ L : C(Time, ℂ), (∀ i, Complex.exp (L i) = t (γ i)) ∧
      Complex.exp (L 1 / 2) = Complex.exp (L 0 / 2) := by
  change ∀ e, Complex.exp ((Complex.isCoveringMap_exp.monodromy
    (Path.Homotopic.Quotient.mk (γ.map tMap.continuous)) e).val / 2) =
      Complex.exp (e.val / 2) at h
  let e : (fun z => (⟨Complex.exp z,Complex.exp_ne_zero z⟩ : Nz)) ⁻¹' {tMap base} :=
    ⟨Complex.log (t base),Subtype.ext (Complex.exp_log (tn base))⟩
  let u := (γ.map tMap.continuous).toContinuousMap
  have h0 : u 0 = (⟨Complex.exp e.val, Complex.exp_ne_zero _⟩ : Nz) :=
    (γ.map tMap.continuous).source.trans (Eq.symm e.property)
  refine ⟨Complex.isCoveringMap_exp.liftPath u e.val h0, fun i => ?_, ?_⟩
  · exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts u e.val h0) i)
  · rw [IsCoveringMap.liftPath_zero]
    exact h e

lemma log_incr_eq (L M : C(Time,ℂ)) (h : ∀ i, Complex.exp (L i) = Complex.exp (M i)) :
    L 1 - L 0 = M 1 - M 0 := by
  have hc : IsLocallyConstant (fun i => L i - M i) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    apply local_log (L.continuous.continuousAt.sub M.continuous.continuousAt)
    filter_upwards with i
    rw [Pi.sub_apply, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have he := hc.apply_eq_of_preconnectedSpace 1 0
  change L 1 - M 1 = L 0 - M 0 at he
  linear_combination he

def swap (z : Curve) : Curve :=
  ⟨(1-t z,w z),by
    change w z ^ 4 = (1-t z)*(1-(1-t z)) ∧ w z ≠ 0
    exact ⟨by rw [w4]; ring,wn z⟩⟩

lemma swap_fixed {z : Curve} (h : t z = 1/2) : swap z = z :=
  curve_ext (by change 1-t z = t z; rw [h]; ring) rfl

lemma odd_path : H ≠ ⊤ := by
  intro h
  obtain ⟨y,hy,_,γ,L,R,hl,hr,el,er⟩ := orbit base rfl
  have cs : Continuous swap :=
    ((continuous_const.sub ct).prodMk cw).subtype_mk _
  let η : Path base y := ⟨⟨swap ∘ γ,cs.comp γ.continuous⟩,
    (congrArg swap γ.source).trans (swap_fixed rfl),
    (congrArg swap γ.target).trans (swap_fixed hy)⟩
  obtain ⟨M,hm,em⟩ := fixed_log (γ.trans η.symm) (by rw [h]; trivial)
  have a := log_incr_eq (M.comp firstHalf) L (by
    intro i
    rw [ContinuousMap.comp_apply,hm,trans_first,hl])
  let rev : C(Time,Time) := ⟨unitInterval.symm,by fun_prop⟩
  have b := log_incr_eq (M.comp lastHalf) (R.comp rev) (by
    intro i
    rw [ContinuousMap.comp_apply,hm,trans_last]
    exact hr (unitInterval.symm i))
  have e0 : firstHalf 0 = 0 := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
  have e1 : lastHalf 1 = 1 := Subtype.ext (by change ((1:ℝ)+1)/2 = 1; norm_num)
  have ec : lastHalf 0 = firstHalf 1 := Subtype.ext (by
    change ((0:ℝ)+1)/2 = 1/2
    norm_num)
  simp only [ContinuousMap.comp_apply,e0,el] at a
  simp only [ContinuousMap.comp_apply,e1,ec,show rev 0 = 1 from unitInterval.symm_zero,
    show rev 1 = 0 from unitInterval.symm_one,er] at b
  have he : M 1 = M 0 + turn := by linear_combination a + b
  rw [he,add_div,Complex.exp_add, show turn/2 = Real.pi * Complex.I by unfold turn; ring,
    Complex.exp_pi_mul_I, mul_neg_one] at em
  exact (Complex.exp_ne_zero (M 0 / 2)) (by linear_combination -em / 2)

/- Algebraic coordinates on the base and the normalized cubic patches.
Euler's identity gives the radial direction in the kernel of the cubic
differential, so the normalization equation can be solved independently. -/

def coords (s : Curve) : Aff 3 := ![t s, w s, (w s)⁻¹]
def baseEq (u : Aff 3) : Prop := u 1 ^ 4 = u 0 * (1-u 0) ∧ u 1 * u 2 = 1

lemma base_iff (u : Aff 3) : u ∈ coords '' Set.univ ↔ baseEq u := by
  constructor
  · rintro ⟨s,_,rfl⟩
    exact ⟨w4 s, mul_inv_cancel₀ (wn s)⟩
  · rintro ⟨he,hi⟩
    have hn : u 1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
    refine ⟨⟨(u 0,u 1),he,hn⟩,Set.mem_univ _,?_⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · change (u 1)⁻¹ = u 2
      exact inv_eq_of_mul_eq_one_right hi

lemma coords_cont : Continuous coords := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ct
  · exact cw
  · exact cw.inv₀ wn

open MvPolynomial

def eT {m : ℕ} : Equation m 3 :=
  (MvPolynomial.X (.inr 1)) ^ 4 - MvPolynomial.X (.inr 0) * (1-MvPolynomial.X (.inr 0))
def eW {m : ℕ} : Equation m 3 := MvPolynomial.X (.inr 1) * MvPolynomial.X (.inr 2) - 1
def eC : Equation 3 3 :=
  MvPolynomial.X (.inr 1)^2 * MvPolynomial.X (.inr 2) -
  MvPolynomial.X (.inr 0) * (MvPolynomial.X (.inr 0) - MvPolynomial.X (.inr 2)) *
    (MvPolynomial.X (.inr 0) - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 2))
def eN (l : Fin 3) : Equation 3 3 := MvPolynomial.X (.inr l) - 1
def eqGraph (l : Fin 3) : Equation 3 3 := MvPolynomial.X (.inl l) - MvPolynomial.X (.inr l)
def fT : Equation 3 3 :=
  (MvPolynomial.X (.inl 1)) ^ 4 - MvPolynomial.X (.inl 0) * (1-MvPolynomial.X (.inl 0))
def fW : Equation 3 3 := MvPolynomial.X (.inl 1) * MvPolynomial.X (.inl 2) - 1

lemma graph_alg : Algebraic ((fun s => (coords s, coords s)) ''
    (Set.univ ∩ Set.univ)) := by
  refine ⟨insert fT (insert fW (Set.range eqGraph)), fun u v => ?_⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_range, value, fT, fW, eqGraph,
    map_sub, map_mul, map_pow, map_one, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  constructor
  · rintro ⟨s,_,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨w4 s, mul_inv_cancel₀ (wn s),fun _ => rfl⟩
  · rintro ⟨h,k,e⟩
    obtain rfl := funext e
    obtain ⟨s,hs,rfl⟩ := (base_iff u).mpr ⟨h,k⟩
    exact ⟨s,⟨hs,hs⟩,rfl⟩

def equations {m : ℕ} (p q : Equation m 3) : Fin (3-1) → Equation m 3 := ![p,q]

lemma smoothTwo {m : ℕ} {B : Set (Aff m)} {Z : Set (Aff m × Aff 3)}
    (p q : Equation m 3) (alg : Algebraic Z)
    (h : ∀ u v, (u,v) ∈ Z ↔ u ∈ B ∧ value p u v = 0 ∧ value q u v = 0)
    (rank : ∀ u v, (u,v) ∈ Z → Function.Surjective
      (fderiv ℂ (fun v j => value (equations p q j) u v) v)) :
    SmoothClosedOver B Z 1 := by
  refine ⟨fun z hz => ((h _ _).mp hz).1, alg, by omega, fun z hz =>
    ⟨1, equations p q, by simp [value], ?_, rank _ _ hz⟩⟩
  intro u hu v _
  rw [h, and_iff_right hu]
  constructor
  · rintro ⟨a,b⟩ j
    change Fin 2 at j
    fin_cases j
    · exact a
    · exact b
  · exact fun a => ⟨a 0,a 1⟩

lemma deriv_two {m : ℕ} (p q : Equation m 3) (u : Aff m) (v : Aff 3)
    (hp : DifferentiableAt ℂ (value p u) v) (hq : DifferentiableAt ℂ (value q u) v)
    (hs : ∀ a b : ℂ, ∃ d : Aff 3, fderiv ℂ (value p u) v d = a ∧
      fderiv ℂ (value q u) v d = b) :
    Function.Surjective (fderiv ℂ (fun v j => value (equations p q j) u v) v) := by
  have hd : ∀ i : Fin (3-1), DifferentiableAt ℂ (value (equations p q i) u) v := by
    intro i
    change Fin 2 at i
    fin_cases i
    · exact hp
    · exact hq
  rw [fderiv_pi (φ := fun i => value (equations p q i) u) hd]
  intro x
  obtain ⟨d,h,k⟩ := hs (x 0) (x 1)
  refine ⟨d, ?_⟩
  funext i
  change Fin 2 at i
  fin_cases i
  · exact h
  · exact k

lemma deriv_coord (i : Fin 3) (v d : Aff 3) :
    fderiv ℂ (fun v : Aff 3 => v i) v d = d i := by
  rw [(hasFDerivAt_apply i v (𝕜 := ℂ)).fderiv]
  rfl

lemma base_rank (u : Aff 0) (v : Aff 3) (hn : v 1 ≠ 0) :
    Function.Surjective (fderiv ℂ (fun v j => value (equations eT eW j) u v) v) := by
  apply deriv_two
  · unfold value
    simp only [eT,map_sub,map_mul,map_pow,map_one,eval_X,Sum.elim_inr]
    fun_prop
  · unfold value
    simp only [eW,map_sub,map_mul,map_one,eval_X,Sum.elim_inr]
    fun_prop
  intro a b
  let r := a / (4 * v 1 ^ 3)
  let s := (b - v 2 * r) / v 1
  let d : Aff 3 := ![0,r,s]
  have d0 : d 0 = 0 := rfl
  have d1 : d 1 = r := rfl
  have d2 : d 2 = s := rfl
  refine ⟨d,?_⟩
  unfold value
  simp only [eT,eW,map_sub,map_mul,map_pow,map_one,eval_X,Sum.elim_inr]
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_const, fderiv_fun_pow,
    fderiv_fun_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, deriv_coord,
    d0,d1,d2,smul_eq_mul, nsmul_eq_mul]
  constructor
  · dsimp [r]
    field_simp
    <;> ring
  · dsimp [s]
    field_simp
    <;> ring

lemma base_smooth : SmoothClosedOver (Set.univ : Set (Aff 0))
    (Set.univ ×ˢ (coords '' Set.univ)) 1 := by
  apply smoothTwo eT eW
  · refine ⟨{eT,eW},fun u v => ?_⟩
    rw [Set.mem_prod, base_iff]
    simp [baseEq, value,eT,eW,sub_eq_zero]
  · intro u v
    rw [Set.mem_prod, base_iff]
    simp [baseEq, value,eT,eW,sub_eq_zero]
  · intro u v h
    exact base_rank u v (left_ne_zero_of_mul_eq_one ((base_iff v).mp h.2).2)

def atlas : BaseAtlas Curve 1 3 where
  dim := 1
  U _ := Set.univ
  u _ := coords
  cover _ := ⟨0,Set.mem_univ _⟩
  open_set _ := isOpen_univ
  chart _ := by
    have hc : Continuous (fun u : Aff 3 => (u 0,u 1)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact IsEmbedding.of_comp (coords_cont.comp continuous_subtype_val) hc
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  smooth _ := base_smooth
  overlap _ _ _ _ := ⟨1,by simp,fun x _ _ => Set.mem_univ x⟩
  regular _ _ l _ _ := ⟨MvPolynomial.X l,1,by simp, fun _ _ _ => by simp⟩
  separated _ _ := graph_alg

def pol (t x y z : ℂ) := y^2*z - x*(x-z)*(x-t*z)
def gx (t x z : ℂ) := -((x-z)*(x-t*z) + x*(x-t*z) + x*(x-z))
def gy (y z : ℂ) := 2*y*z
def gz (t x y z : ℂ) := y^2 + x*(x-t*z) + t*x*(x-z)

lemma nonsing {t x y z : ℂ} (ht : t ≠ 0) (hu : 1-t ≠ 0)
    (he : pol t x y z = 0) (hn : x = 0 → y = 0 → z = 0 → False) :
    gx t x z ≠ 0 ∨ gy y z ≠ 0 ∨ gz t x y z ≠ 0 := by
  by_cases hz : z = 0
  · subst z
    have hx : x = 0 := by simpa [pol] using he
    have hy : y ≠ 0 := fun h => hn hx h rfl
    exact Or.inr (Or.inr (by simp [gz,hx,hy]))
  by_cases hy : y = 0
  · subst y
    have e : x = 0 ∨ x-z = 0 ∨ x-t*z = 0 := by
      simpa only [pol, sq, zero_mul, zero_sub, neg_eq_zero,
        mul_eq_zero, or_assoc] using he
    left
    rcases e with h|h|h
    · simp [gx,h,ht,hz]
    · rw [sub_eq_zero.mp h]
      have k : z - t*z ≠ 0 := by simpa [sub_mul] using mul_ne_zero hu hz
      simpa [gx] using mul_ne_zero hz k
    · rw [sub_eq_zero.mp h]
      have k : t*z - z ≠ 0 := by simpa [sub_mul] using mul_ne_zero (sub_ne_zero.mpr
        (Ne.symm (sub_ne_zero.mp hu))) hz
      simpa [gx] using mul_ne_zero (mul_ne_zero ht hz) k
  exact Or.inr (Or.inl (mul_ne_zero (mul_ne_zero two_ne_zero hy) hz))

lemma solve_grad {A B C : ℂ} (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0)
    {v : Aff 3} {l : Fin 3} (hl : v l = 1)
    (he : A * v 0 + B * v 1 + C * v 2 = 0) (a b : ℂ) :
    ∃ d : Aff 3, A * d 0 + B * d 1 + C * d 2 = a ∧ d l = b := by
  have aux : ∃ e : Aff 3, A * e 0 + B * e 1 + C * e 2 = a := by
    rcases hn with h|h|h
    · refine ⟨![a/A,0,0],?_⟩
      change A*(a/A)+B*0+C*0 = a
      simp
      field_simp
    · refine ⟨![0,a/B,0],?_⟩
      change A*0+B*(a/B)+C*0 = a
      simp
      field_simp
    · refine ⟨![0,0,a/C],?_⟩
      change A*0+B*0+C*(a/C) = a
      simp
      field_simp
  obtain ⟨e,he'⟩ := aux
  refine ⟨fun i => e i + (b-e l)*v i, ?_,by simp [hl]⟩
  linear_combination he' + (b-e l) * he

lemma cubic_rank (u v : Aff 3) (l : Fin 3) (ht : u 0 ≠ 0) (hu : 1-u 0 ≠ 0)
    (he : pol (u 0) (v 0) (v 1) (v 2) = 0) (hl : v l = 1) :
    Function.Surjective (fderiv ℂ (fun v j => value (equations eC (eN l) j) u v) v) := by
  apply deriv_two
  · unfold value
    simp only [eC,map_sub,map_mul,map_pow,eval_X,Sum.elim_inr,Sum.elim_inl]
    fun_prop
  · unfold value
    simp only [eN,map_sub,map_one,eval_X,Sum.elim_inr]
    fun_prop
  intro a b
  have hn := nonsing ht hu he (by
    intro h0 h1 h2
    have hz : v = 0 := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    simp [hz] at hl)
  have e : gx (u 0) (v 0) (v 2) * v 0 + gy (v 1) (v 2) * v 1 +
      gz (u 0) (v 0) (v 1) (v 2) * v 2 = 0 := by
    unfold gx gy gz
    unfold pol at he
    linear_combination 3 * he
  obtain ⟨d,hd,hb⟩ := solve_grad hn hl e a b
  refine ⟨d,?_⟩
  unfold value
  simp only [eC,eN,map_sub,map_mul,map_pow,map_one,eval_X,Sum.elim_inl,Sum.elim_inr]
  simp (disch := fun_prop) only [fderiv_fun_sub, fderiv_fun_const, fderiv_fun_pow,
    fderiv_fun_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, deriv_coord,
    smul_eq_mul, nsmul_eq_mul]
  constructor
  · unfold gx gy gz at hd
    norm_num
    linear_combination hd
  · simpa using hb
def rep (p : Projective 3) : VectorRep 3 := p.out
def pv (x : Total) : VectorRep 3 := rep x.val.2
lemma rep_line (p : Projective 3) : line (rep p) = p := Quotient.out_eq p
lemma pv_line (x : Total) : line (pv x) = x.val.2 := rep_line _

lemma pv_cubic (x : Total) : cubic (proj x) (pv x).val = 0 := by
  obtain ⟨v,hv,he⟩ := x.property
  obtain ⟨c,_,e⟩ := line_scale (hv.trans (pv_line x).symm)
  change cubic (proj x) v.val = 0 at he
  rw [e,cubic_scale,he,mul_zero]

def domain (l : Fin 3) := {p : Projective 3 | (rep p).val l ≠ 0}
def normalize (l : Fin 3) (p : Projective 3) : Aff 3 :=
  fun i => (rep p).val i / (rep p).val l

lemma dom_line (l : Fin 3) (v : VectorRep 3) :
    line v ∈ domain l ↔ v.val l ≠ 0 := by
  obtain ⟨c,hc,e⟩ := line_scale (v := v) (rep_line (line v)).symm
  change (rep (line v)).val l ≠ 0 ↔ _
  rw [e,Pi.smul_apply,smul_eq_mul]
  simp [hc]

lemma norm_line (l : Fin 3) (v : VectorRep 3) :
    normalize l (line v) = fun i => v.val i / v.val l := by
  obtain ⟨c,hc,e⟩ := line_scale (v := v) (rep_line (line v)).symm
  funext i
  simp only [normalize,e,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

lemma quotient_line : IsQuotientMap (line (r := 3)) := isQuotientMap_quotient_mk'

lemma domain_open (l : Fin 3) : IsOpen (domain l) := by
  apply (isOpen_coinduced (f := line (r := 3))).mpr
  have e : line ⁻¹' domain l = {v : VectorRep 3 | v.val l ≠ 0} := Set.ext (dom_line l)
  rw [e]
  exact isOpen_ne_fun ((continuous_apply l).comp continuous_subtype_val) continuous_const

lemma normalize_cont (l : Fin 3) : ContinuousOn (normalize l) (domain l) := by
  apply (quotient_line.continuousOn_isOpen_iff (domain_open l)).mpr
  simp only [Function.comp_def, norm_line]
  apply continuousOn_pi.mpr
  intro i
  have cv (j : Fin 3) : Continuous (fun v : VectorRep 3 => v.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  exact (cv i).continuousOn.div (cv l).continuousOn fun v hv => (dom_line l v).mp hv

abbrev Patch (l : Fin 3) := patch proj Set.univ pv l

lemma patch_open (l : Fin 3) : IsOpen (Patch l) := by
  have he : Patch l = (fun x : Total => x.val.2) ⁻¹' domain l := by
    ext x
    exact and_iff_right (Set.mem_univ _)
  rw [he]
  exact (domain_open l).preimage continuous_subtype_val.snd

def normalized (l : Fin 3) (x : Patch l) : VectorRep 3 :=
  ⟨normalize l x.val.val.2, fun e => one_ne_zero
    ((div_self x.property.2).symm.trans (congrFun e l))⟩

lemma normalized_eq (l : Fin 3) (x : Patch l) :
    (normalized l x).val = ((pv x.val).val l)⁻¹ • (pv x.val).val := by
  funext i
  exact div_eq_inv_mul _ _

lemma patch_embed (l : Fin 3) : IsEmbedding (fun x : Patch l =>
    patchMap proj coords pv l x.val) := by
  let g : Patch l → Aff 3 × VectorRep 3 := fun x => (coords (proj x.val),normalized l x)
  have cg : Continuous g := by
    have cp : Continuous (fun x : Patch l => proj x.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).fst
    have cl : Continuous (fun x : Patch l => x.val.val.2) :=
      (continuous_subtype_val.comp continuous_subtype_val).snd
    exact (coords_cont.comp cp).prodMk (((normalize_cont l).comp_continuous cl
      (fun x => x.property.2)).subtype_mk _)
  let h : Aff 3 × VectorRep 3 → (ℂ × ℂ) × Projective 3 :=
    fun p => ((p.1 0, p.1 1), line p.2)
  have ch : Continuous h :=
    (((continuous_apply _).comp continuous_fst).prodMk
      ((continuous_apply _).comp continuous_fst)).prodMk
      (quotient_line.continuous.comp continuous_snd)
  have he : h ∘ g = fun x : Patch l => ((t (proj x.val), w (proj x.val)), x.val.val.2) := by
    funext x
    refine Prod.ext rfl ?_
    exact (line_of_scale _ _ (inv_ne_zero x.property.2) (normalized_eq l x)).trans (pv_line _)
  have eg : IsEmbedding g := by
    apply IsEmbedding.of_comp cg ch
    rw [he]
    exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp eg

lemma patch_image (l : Fin 3) (u v : Aff 3) :
    (u,v) ∈ patchMap proj coords pv l '' Patch l ↔
    u ∈ coords '' Set.univ ∧ pol (u 0) (v 0) (v 1) (v 2) = 0 ∧ v l = 1 := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨⟨proj x,Set.mem_univ _,rfl⟩,?_,div_self hx.2⟩
    change cubic (proj x) (normalized l ⟨x,hx⟩).val = 0
    rw [normalized_eq,cubic_scale,pv_cubic,mul_zero]
  · rintro ⟨⟨z,_,rfl⟩,he,hl⟩
    let r : VectorRep 3 := ⟨v,fun h => one_ne_zero (hl.symm.trans (congrFun h l))⟩
    let x : Total := ⟨(z,line r),r,rfl,he⟩
    have hx : x ∈ Patch l := ⟨Set.mem_univ _, (dom_line l r).mpr (by
      change v l ≠ 0
      rw [hl]
      exact one_ne_zero)⟩
    refine ⟨x,hx,Prod.ext rfl ?_⟩
    change normalize l (line r) = v
    rw [norm_line]
    funext i
    change v i / v l = _
    rw [hl,div_one]

lemma patch_alg (l : Fin 3) : Algebraic (patchMap proj coords pv l '' Patch l) := by
  refine ⟨{fT,fW,eC,eN l}, fun u v => ?_⟩
  rw [patch_image,base_iff]
  simp [baseEq,pol,value,fT,fW,eC,eN,sub_eq_zero,and_assoc]

lemma patch_smooth (l : Fin 3) :
    SmoothClosedOver (coords '' Set.univ) (patchMap proj coords pv l '' Patch l) 1 := by
  apply smoothTwo eC (eN l) (patch_alg l)
  · intro u v
    rw [patch_image]
    simp only [value,eC,eN,map_sub,map_pow,map_mul,map_one,eval_X, Sum.elim_inl,
      Sum.elim_inr,sub_eq_zero,pol]
  · intro u v h
    obtain ⟨⟨z,_,rfl⟩,he,hl⟩ := (patch_image _ _ _).mp h
    exact cubic_rank _ _ _ (tn z) (un z) he hl

def family (hc : ∀ z, ConnectedSpace (Fiber proj z)) : PolarizedFamily atlas proj 3 1 where
  continuous := continuous_subtype_val.fst
  fibers := hc
  coordinates _ := pv
  change _ _ _ := 1
  entries _ _ l h _ _ :=
    ⟨MvPolynomial.C ((1 : Matrix (Fin 3) (Fin 3) ℂ) l h),1,by simp,fun _ _ _ => by simp⟩
  identity _ _ _ := rfl
  cocycle _ _ _ _ _ := one_mul _
  compatible _ _ x _ := ⟨1,one_ne_zero,by rw [one_mulVec,one_smul]⟩
  open_patch _ := patch_open
  embedding _ := patch_embed
  smooth _ := patch_smooth
  continuous_line _ z _ := by
    change Continuous (fun x : Fiber proj z => line (pv x.val))
    simp_rw [pv_line]
    exact (continuous_subtype_val.comp continuous_subtype_val).snd

end Geometric

theorem geometry : ConnectedSpace Curve ∧ H ≠ ⊤ ∧
    ∃ B : BaseAtlas Curve 1 3, Nonempty (PolarizedFamily B proj 3 1) := by
  exact ⟨curve_conn,odd_path,atlas,⟨family fiber_conn⟩⟩

end Legendre

open Legendre

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272169.main) := by
  intro h
  obtain ⟨hc, hh, B, ⟨F⟩⟩ := geometry
  exact fail_generation F H hh period period_bound nonzero_period monodromy
    (h Curve Total 1 3 3 1 B proj F origin 1)
