import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
# Proof of `Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2`

We construct a finite catalogue `W : ℝ → Finset ℕ` with `(W a).card ≤ 6` for every `a : ℝ`
containing every exterior distance word `r : Fin 5 → Fin 4` compatible with the symmetric
diameter-pentagon polynomial system `A r ∧ A ![r 3, r 2, r 1, r 0, r 4]`.

1. Using reflected polynomial arithmetic in `ℤ[a]` and the quadratic quotient ring
   `R = ℤ[a][b] / (b^2 + (a^2 - 3a - 2)b + 1)`, each of the six equations in `A r ∧ A (rev r)`
   is represented as a quadratic polynomial in `t` over `R`.
2. Eliminating `t` via norms and Sylvester resultants, taking pseudo-Euclidean GCDs in `ℤ[a]`,
   and stripping the forbidden factors `a, a - 1, a - 2, a - 3, a - 4, a^2 - 3a + 1` (plus
   `3a^2 - 9a + 4` for the ten words whose only solution at `3a^2 - 9a + 4 = 0` violates
   `t ≠ b` or `t ≠ (a - 1)^2`, certified in `ℚ[a]/(3a^2 - 9a + 4)`), every word produces a
   univariate polynomial in `ℤ[a]` vanishing at `a`.
3. A kernel-checked table of 32 pairwise coprime polynomials in `ℤ[a]`, each paired with at
   most six word codes, completely factors the resulting polynomial for all 1024 words.
-/

namespace OMA.E1082Catalogue

/- ### Part 1: Reflected polynomial arithmetic over `ℤ[a]` -/

/-- Evaluate a polynomial `List ℤ` at `a : ℝ` by Horner's rule. -/
def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, a => (c : ℝ) + a * evalZ p a

/-- Remove trailing zeros. -/
def ptrim : List ℤ → List ℤ
  | [] => []
  | c :: p =>
    match ptrim p with
    | [] => if c == 0 then [] else [c]
    | q => c :: q

private lemma evalZ_ptrim (p : List ℤ) (a : ℝ) : evalZ (ptrim p) a = evalZ p a := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [ptrim, evalZ]
    cases h : ptrim p with
    | nil =>
      rw [h] at ih
      simp only [evalZ] at ih
      by_cases hc : c = 0
      · subst hc; simp [evalZ, ← ih]
      · simp [hc, evalZ, ← ih]
    | cons d q =>
      rw [h] at ih
      simp only [evalZ, ← ih]

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c + d) :: padd p q

private lemma evalZ_padd (p q : List ℤ) (a : ℝ) : evalZ (padd p q) a = evalZ p a + evalZ q a := by
  induction p generalizing q with
  | nil => simp [padd, evalZ]
  | cons c p ih =>
    cases q with
    | nil => simp [padd, evalZ]
    | cons d q =>
      simp only [padd, evalZ, ih, Int.cast_add]
      ring

def psub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (fun x => -x)
  | p, [] => p
  | c :: p, d :: q => (c - d) :: psub p q

private lemma evalZ_neg (q : List ℤ) (a : ℝ) : evalZ (q.map (fun x => -x)) a = -evalZ q a := by
  induction q with
  | nil => simp [evalZ]
  | cons d q ih =>
    simp only [List.map_cons, evalZ, ih, Int.cast_neg]
    ring

private lemma evalZ_psub (p q : List ℤ) (a : ℝ) : evalZ (psub p q) a = evalZ p a - evalZ q a := by
  induction p generalizing q with
  | nil => simp [psub, evalZ, evalZ_neg]
  | cons c p ih =>
    cases q with
    | nil => simp [psub, evalZ]
    | cons d q =>
      simp only [psub, evalZ, ih, Int.cast_sub]
      ring

def pscale (p : List ℤ) (c : ℤ) : List ℤ :=
  if c == 0 then [] else p.map (· * c)

private lemma evalZ_pscale (p : List ℤ) (c : ℤ) (a : ℝ) :
    evalZ (pscale p c) a = (c : ℝ) * evalZ p a := by
  unfold pscale
  by_cases hc : c = 0
  · subst hc; simp [evalZ]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    induction p with
    | nil => simp [evalZ]
    | cons d p ih =>
      simp only [List.map_cons, evalZ, ih, Int.cast_mul]
      ring

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => padd (pscale q c) (0 :: pmul p q)

private lemma evalZ_pmul (p q : List ℤ) (a : ℝ) :
    evalZ (pmul p q) a = evalZ p a * evalZ q a := by
  induction p with
  | nil => simp [pmul, evalZ]
  | cons c p ih =>
    simp only [pmul, evalZ_padd, evalZ_pscale, evalZ, ih, Int.cast_zero, zero_add]
    ring

def pshift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => 0 :: pshift k p

private lemma evalZ_pshift (k : ℕ) (p : List ℤ) (a : ℝ) :
    evalZ (pshift k p) a = a ^ k * evalZ p a := by
  induction k with
  | zero => simp [pshift]
  | succ k ih =>
    simp only [pshift, evalZ, ih, Int.cast_zero, zero_add, pow_succ']
    ring

def pcontent : List ℤ → ℕ
  | [] => 0
  | c :: p => Nat.gcd c.natAbs (pcontent p)

def pprim (p : List ℤ) : List ℤ :=
  let p' := ptrim p
  let g := pcontent p'
  if g ≤ 1 then p'
  else
    let q := p'.map (· / (g : ℤ))
    if pscale q (g : ℤ) == p' then q else p'

private lemma evalZ_pprim_eq_zero {p : List ℤ} {a : ℝ} (h : evalZ p a = 0) :
    evalZ (pprim p) a = 0 := by
  unfold pprim
  dsimp only
  have hp' : evalZ (ptrim p) a = 0 := by rw [evalZ_ptrim]; exact h
  split_ifs with hg heq
  · exact hp'
  · have hEq : pscale ((ptrim p).map (· / (pcontent (ptrim p) : ℤ))) (pcontent (ptrim p) : ℤ) = ptrim p :=
      beq_iff_eq.mp heq
    have hmul : ((pcontent (ptrim p) : ℤ) : ℝ) *
        evalZ ((ptrim p).map (· / (pcontent (ptrim p) : ℤ))) a = 0 := by
      rw [← evalZ_pscale, hEq, hp']
    have hgnz : ((pcontent (ptrim p) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (pcontent (ptrim p) : ℤ) ≠ 0 by omega)
    exact (mul_eq_zero.mp hmul).resolve_left hgnz
  · exact hp'

def plast : List ℤ → ℤ
  | [] => 0
  | [c] => c
  | _ :: p => plast p

def pmodStep (a b : List ℤ) : List ℤ :=
  let a' := ptrim a
  let b' := ptrim b
  if a'.length < b'.length || b'.isEmpty then a'
  else
    let la := plast a'
    let lb := plast b'
    let g := Nat.gcd la.natAbs lb.natAbs
    let g' : ℤ := if g == 0 then 1 else (g : ℤ)
    let m1 := lb / g'
    let m2 := la / g'
    pprim (psub (pscale a' m1) (pscale (pshift (a'.length - b'.length) b') m2))

private lemma evalZ_pmodStep_eq_zero {p q : List ℤ} {x : ℝ}
    (hp : evalZ p x = 0) (hq : evalZ q x = 0) : evalZ (pmodStep p q) x = 0 := by
  unfold pmodStep
  dsimp only
  have hp' : evalZ (ptrim p) x = 0 := by rw [evalZ_ptrim]; exact hp
  have hq' : evalZ (ptrim q) x = 0 := by rw [evalZ_ptrim]; exact hq
  by_cases hcond : ((ptrim p).length < (ptrim q).length || (ptrim q).isEmpty) = true
  · simp only [hcond, ↓reduceIte]; exact hp'
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    apply evalZ_pprim_eq_zero
    simp only [evalZ_psub, evalZ_pscale, evalZ_pshift, hp', hq', mul_zero, sub_self]

def pmodFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, _ => ptrim a
  | fuel + 1, a, b =>
    let a' := ptrim a
    let b' := ptrim b
    if a'.length < b'.length || b'.isEmpty then a'
    else pmodFuel fuel (pmodStep a' b') b'

private lemma evalZ_pmodFuel_eq_zero (fuel : ℕ) :
    ∀ {p q : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ q x = 0 → evalZ (pmodFuel fuel p q) x = 0 := by
  induction fuel with
  | zero => intro p q x hp _; rw [pmodFuel, evalZ_ptrim]; exact hp
  | succ fuel ih =>
    intro p q x hp hq
    unfold pmodFuel
    dsimp only
    have hp' : evalZ (ptrim p) x = 0 := by rw [evalZ_ptrim]; exact hp
    have hq' : evalZ (ptrim q) x = 0 := by rw [evalZ_ptrim]; exact hq
    split_ifs
    · exact hp'
    · exact ih (evalZ_pmodStep_eq_zero hp' hq') hq'

def pgcdFuel : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, _ => pprim a
  | fuel + 1, a, b =>
    let a' := pprim a
    let b' := pprim b
    if b'.isEmpty then a'
    else pgcdFuel fuel b' (pmodFuel 25 a' b')

private lemma evalZ_pgcdFuel_eq_zero (fuel : ℕ) :
    ∀ {p q : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ q x = 0 → evalZ (pgcdFuel fuel p q) x = 0 := by
  induction fuel with
  | zero => intro p q x hp _; exact evalZ_pprim_eq_zero hp
  | succ fuel ih =>
    intro p q x hp hq
    unfold pgcdFuel
    dsimp only
    have hp' : evalZ (pprim p) x = 0 := evalZ_pprim_eq_zero hp
    have hq' : evalZ (pprim q) x = 0 := evalZ_pprim_eq_zero hq
    split_ifs
    · exact hp'
    · exact ih hq' (evalZ_pmodFuel_eq_zero 25 hp' hq')

def pdivLoop : ℕ → List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | 0, rem, _, acc => if (ptrim rem).isEmpty then some (ptrim acc) else none
  | fuel + 1, rem, b, acc =>
    let rem' := ptrim rem
    if rem'.isEmpty then some (ptrim acc)
    else if rem'.length < b.length then none
    else
      let la := plast rem'
      let lb := plast b
      if lb == 0 || la % lb != 0 then none
      else
        let c := la / lb
        let diff := rem'.length - b.length
        let term := pshift diff [c]
        let rem'' := ptrim (psub rem' (pscale (pshift diff b) c))
        pdivLoop fuel rem'' b (padd acc term)

def pdivExact (a b : List ℤ) : Option (List ℤ) :=
  let a' := ptrim a
  let b' := ptrim b
  if b'.isEmpty then none
  else
    match pdivLoop (a'.length + 1) a' b' [] with
    | some q => if ptrim (pmul q b') == a' then some q else none
    | none => none

private lemma pdivExact_sound {p d q : List ℤ} (h : pdivExact p d = some q) (x : ℝ) :
    evalZ p x = evalZ q x * evalZ d x := by
  unfold pdivExact at h
  dsimp only at h
  split_ifs at h with h1
  cases hloop : pdivLoop ((ptrim p).length + 1) (ptrim p) (ptrim d) [] with
  | none => rw [hloop] at h; cases h
  | some q' =>
    rw [hloop] at h
    dsimp only at h
    split_ifs at h with hmul
    cases h
    have heq : ptrim (pmul q (ptrim d)) = ptrim p := beq_iff_eq.mp hmul
    calc evalZ p x = evalZ (ptrim p) x := (evalZ_ptrim p x).symm
      _ = evalZ (ptrim (pmul q (ptrim d))) x := by rw [heq]
      _ = evalZ (pmul q (ptrim d)) x := evalZ_ptrim _ x
      _ = evalZ q x * evalZ (ptrim d) x := evalZ_pmul _ _ x
      _ = evalZ q x * evalZ d x := by rw [evalZ_ptrim]

def pstripFactor : ℕ → List ℤ → List ℤ → List ℤ
  | 0, p, _ => ptrim p
  | fuel + 1, p, f =>
    match pdivExact p f with
    | some q => pstripFactor fuel q f
    | none => ptrim p

private lemma evalZ_pstripFactor (fuel : ℕ) :
    ∀ {p f : List ℤ} {x : ℝ}, evalZ p x = 0 → evalZ f x ≠ 0 →
      evalZ (pstripFactor fuel p f) x = 0 := by
  induction fuel with
  | zero => intro p f x hp _; rw [pstripFactor, evalZ_ptrim]; exact hp
  | succ fuel ih =>
    intro p f x hp hf
    unfold pstripFactor
    cases hd : pdivExact p f with
    | none => rw [evalZ_ptrim]; exact hp
    | some q =>
      have hmul := pdivExact_sound hd x
      rw [hp] at hmul
      have hq : evalZ q x = 0 := (mul_eq_zero.mp hmul.symm).resolve_right hf
      exact ih hq hf

def isNonzeroConst (p : List ℤ) : Bool :=
  match ptrim p with
  | [c] => c != 0
  | _ => false

private lemma evalZ_ne_zero_of_isNonzeroConst {p : List ℤ} (h : isNonzeroConst p = true) (x : ℝ) :
    evalZ p x ≠ 0 := by
  unfold isNonzeroConst at h
  rw [← evalZ_ptrim]
  cases hp : ptrim p with
  | nil => rw [hp] at h; cases h
  | cons c tl =>
    rw [hp] at h
    cases tl with
    | nil =>
      simp only [bne_iff_ne, ne_eq] at h
      simp only [evalZ, mul_zero, add_zero]
      exact_mod_cast h
    | cons _ _ => cases h

/- ### Part 2: Quotient ring `R = ℤ[a][b] / (b^2 + (a^2 - 3a - 2)b + 1)` and quadratics in `t` -/

abbrev RPoly := List ℤ × List ℤ

def evalR (x : RPoly) (a b : ℝ) : ℝ := evalZ x.1 a + evalZ x.2 a * b

def bLin : List ℤ := [2, 3, -1]

def r0 : RPoly := ([], [])
def r1 : RPoly := ([1], [])
def ra : RPoly := ([0, 1], [])
def rb : RPoly := ([], [1])
def ra1sq : RPoly := ([1, -2, 1], [])
def r4aa2 : RPoly := ([0, 4, -1], [])

def radd (x y : RPoly) : RPoly := (ptrim (padd x.1 y.1), ptrim (padd x.2 y.2))
def rsub (x y : RPoly) : RPoly := (ptrim (psub x.1 y.1), ptrim (psub x.2 y.2))
def rscale (x : RPoly) (c : ℤ) : RPoly := (ptrim (pscale x.1 c), ptrim (pscale x.2 c))

def rmul (x y : RPoly) : RPoly :=
  let qq := pmul x.2 y.2
  (ptrim (psub (pmul x.1 y.1) qq),
   ptrim (padd (padd (pmul x.1 y.2) (pmul x.2 y.1)) (pmul qq bLin)))

def rnorm (x : RPoly) : List ℤ :=
  pprim (padd (padd (pmul x.1 x.1) (pmul (pmul x.1 x.2) bLin)) (pmul x.2 x.2))

def rzero (x : RPoly) : Bool := (ptrim x.1).isEmpty && (ptrim x.2).isEmpty

private lemma evalR_radd (x y : RPoly) (a b : ℝ) :
    evalR (radd x y) a b = evalR x a b + evalR y a b := by
  simp only [radd, evalR, evalZ_ptrim, evalZ_padd]; ring

private lemma evalR_rsub (x y : RPoly) (a b : ℝ) :
    evalR (rsub x y) a b = evalR x a b - evalR y a b := by
  simp only [rsub, evalR, evalZ_ptrim, evalZ_psub]; ring

private lemma evalR_rscale (x : RPoly) (c : ℤ) (a b : ℝ) :
    evalR (rscale x c) a b = (c : ℝ) * evalR x a b := by
  simp only [rscale, evalR, evalZ_ptrim, evalZ_pscale]; ring

private lemma evalR_rmul (x y : RPoly) {a b : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalR (rmul x y) a b = evalR x a b * evalR y a b := by
  simp only [rmul, evalR, evalZ_ptrim, evalZ_padd, evalZ_psub, evalZ_pmul, bLin, evalZ]
  linear_combination -(evalZ x.2 a * evalZ y.2 a) * hab

private lemma evalZ_rnorm_eq_zero {x : RPoly} {a b : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hx : evalR x a b = 0) : evalZ (rnorm x) a = 0 := by
  apply evalZ_pprim_eq_zero
  have h : evalZ (padd (padd (pmul x.1 x.1) (pmul (pmul x.1 x.2) bLin)) (pmul x.2 x.2)) a =
      evalR x a b * (evalZ x.1 a + evalZ x.2 a * (2 + 3 * a - a ^ 2 - b)) +
      (evalZ x.2 a) ^ 2 * (a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1) := by
    simp only [evalZ_padd, evalZ_pmul, evalR, bLin, evalZ]
    ring
  rw [h, hx, hab]; ring

private lemma evalR_of_rzero {x : RPoly} (h : rzero x = true) (a b : ℝ) :
    evalR x a b = 0 := by
  simp only [rzero, Bool.and_eq_true, List.isEmpty_iff] at h
  rw [evalR, ← evalZ_ptrim x.1, ← evalZ_ptrim x.2, h.1, h.2]
  simp [evalZ]

abbrev TPoly := RPoly × RPoly × RPoly

def evalT (f : TPoly) (a b t : ℝ) : ℝ :=
  evalR f.1 a b + evalR f.2.1 a b * t + evalR f.2.2 a b * t ^ 2

def t0 : TPoly := (r0, r0, r0)
def t1 : TPoly := (r1, r0, r0)
def ta : TPoly := (ra, r0, r0)
def tb : TPoly := (rb, r0, r0)
def ta1sq : TPoly := (ra1sq, r0, r0)
def tt : TPoly := (r0, r1, r0)

def tadd (f g : TPoly) : TPoly := (radd f.1 g.1, radd f.2.1 g.2.1, radd f.2.2 g.2.2)
def tsub (f g : TPoly) : TPoly := (rsub f.1 g.1, rsub f.2.1 g.2.1, rsub f.2.2 g.2.2)
def tscale (f : TPoly) (c : ℤ) : TPoly := (rscale f.1 c, rscale f.2.1 c, rscale f.2.2 c)
def tmulR (r : RPoly) (f : TPoly) : TPoly := (rmul r f.1, rmul r f.2.1, rmul r f.2.2)
def tmul11 (f g : TPoly) : TPoly :=
  (rmul f.1 g.1, radd (rmul f.1 g.2.1) (rmul f.2.1 g.1), rmul f.2.1 g.2.1)

private lemma evalT_tadd (f g : TPoly) (a b t : ℝ) :
    evalT (tadd f g) a b t = evalT f a b t + evalT g a b t := by
  simp only [tadd, evalT, evalR_radd]; ring

private lemma evalT_tsub (f g : TPoly) (a b t : ℝ) :
    evalT (tsub f g) a b t = evalT f a b t - evalT g a b t := by
  simp only [tsub, evalT, evalR_rsub]; ring

private lemma evalT_tscale (f : TPoly) (c : ℤ) (a b t : ℝ) :
    evalT (tscale f c) a b t = (c : ℝ) * evalT f a b t := by
  simp only [tscale, evalT, evalR_rscale]; ring

private lemma evalT_tmulR (r : RPoly) (f : TPoly) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tmulR r f) a b t = evalR r a b * evalT f a b t := by
  simp only [tmulR, evalT, evalR_rmul _ _ hab]; ring

private lemma evalT_tmul11 {f g : TPoly} (hf : f.2.2 = r0) (hg : g.2.2 = r0) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tmul11 f g) a b t = evalT f a b t * evalT g a b t := by
  simp only [tmul11, evalT, hf, hg, evalR_radd, evalR_rmul _ _ hab]
  have hz : evalR r0 a b = 0 := by simp [r0, evalR, evalZ]
  rw [hz]; ring

def th (x y : TPoly) : TPoly := tsub (tadd t1 x) y
def tv (x y z : TPoly) : TPoly := tsub (tscale (tsub (tadd x ta) z) 2) (tmulR ra (th x y))
def tE (x y z u w q l : TPoly) : TPoly :=
  tsub (tmulR r4aa2 (tsub (tscale (tsub (tadd x u) l) 2) (tmul11 (th x y) (th u w))))
       (tmul11 (tv x y z) (tv u w q))

private lemma th_snd2 {x y : TPoly} (hx : x.2.2 = r0) (hy : y.2.2 = r0) : (th x y).2.2 = r0 := by
  simp [th, tsub, tadd, t1, rsub, radd, hx, hy, r0, psub, padd, ptrim]

private lemma tv_snd2 {x y z : TPoly} (hx : x.2.2 = r0) (hy : y.2.2 = r0) (hz : z.2.2 = r0) :
    (tv x y z).2.2 = r0 := by
  have hth := th_snd2 hx hy
  simp [tv, tsub, tscale, tadd, tmulR, ta, ra, rsub, rscale, radd, rmul, hx, hz, hth, r0,
    psub, pscale, padd, pmul, ptrim]

private lemma evalT_th (x y : TPoly) (a b t : ℝ) :
    evalT (th x y) a b t = 1 + evalT x a b t - evalT y a b t := by
  simp only [th, evalT_tsub, evalT_tadd]
  have h1 : evalT t1 a b t = 1 := by simp [t1, evalT, r1, r0, evalR, evalZ]
  rw [h1]

private lemma evalT_tv (x y z : TPoly) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tv x y z) a b t =
      2 * (evalT x a b t + a - evalT z a b t) - a * (1 + evalT x a b t - evalT y a b t) := by
  simp only [tv, evalT_tsub, evalT_tscale, evalT_tadd, evalT_tmulR _ _ hab, evalT_th]
  have ha1 : evalT ta a b t = a := by simp [ta, ra, r0, evalT, evalR, evalZ]
  have ha2 : evalR ra a b = a := by simp [ra, evalR, evalZ]
  rw [ha1, ha2]; norm_num

private lemma evalT_tE {x y z u w q l : TPoly}
    (hx : x.2.2 = r0) (hy : y.2.2 = r0) (hz : z.2.2 = r0)
    (hu : u.2.2 = r0) (hw : w.2.2 = r0) (hq : q.2.2 = r0) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0) :
    evalT (tE x y z u w q l) a b t =
      (4 * a - a ^ 2) * (2 * (evalT x a b t + evalT u a b t - evalT l a b t) -
        (1 + evalT x a b t - evalT y a b t) * (1 + evalT u a b t - evalT w a b t)) -
      (2 * (evalT x a b t + a - evalT z a b t) - a * (1 + evalT x a b t - evalT y a b t)) *
      (2 * (evalT u a b t + a - evalT q a b t) - a * (1 + evalT u a b t - evalT w a b t)) := by
  have h1 := th_snd2 hx hy
  have h2 := th_snd2 hu hw
  have h3 := tv_snd2 hx hy hz
  have h4 := tv_snd2 hu hw hq
  simp only [tE, evalT_tsub, evalT_tmulR _ _ hab, evalT_tscale, evalT_tadd,
    evalT_tmul11 h1 h2 hab, evalT_tmul11 h3 h4 hab, evalT_th, evalT_tv _ _ _ hab,
    r4aa2, evalR, evalZ]
  ring

def tval : Nat → TPoly
  | 0 => ta
  | 1 => tb
  | 2 => ta1sq
  | _ => tt

private lemma tval_snd2 (k : Nat) : (tval k).2.2 = r0 := by
  rcases k with _ | _ | _ | _ <;> rfl

private lemma evalT_tval (i : Fin 4) (a b t : ℝ) :
    evalT (tval i.val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) i := by
  fin_cases i
  · simp [tval, ta, ra, r0, evalT, evalR, evalZ]
  · simp [tval, tb, rb, r0, evalT, evalR, evalZ]
  · simp [tval, ta1sq, ra1sq, r0, evalT, evalR, evalZ]; ring
  · simp [tval, tt, r0, r1, evalT, evalR, evalZ]

def tdeg (f : TPoly) : ℕ :=
  if !rzero f.2.2 then 2
  else if !rzero f.2.1 then 1
  else 0

def sylvesterRes (f g : TPoly) : RPoly :=
  let df := tdeg f
  let dg := tdeg g
  if df == 0 then f.1
  else if dg == 0 then g.1
  else if df == 1 && dg == 1 then rsub (rmul f.2.1 g.1) (rmul f.1 g.2.1)
  else if df == 1 then
    radd (rsub (rmul (rmul f.2.1 f.2.1) g.1) (rmul (rmul f.2.1 f.1) g.2.1))
         (rmul (rmul f.1 f.1) g.2.2)
  else if dg == 1 then
    radd (rsub (rmul (rmul g.2.1 g.2.1) f.1) (rmul (rmul g.2.1 g.1) f.2.1))
         (rmul (rmul g.1 g.1) f.2.2)
  else
    let A := rsub (rmul f.2.2 g.1) (rmul f.1 g.2.2)
    let B := rsub (rmul f.2.2 g.2.1) (rmul f.2.1 g.2.2)
    let C := rsub (rmul f.2.1 g.1) (rmul f.1 g.2.1)
    rsub (rmul A A) (rmul B C)

private lemma evalR_deg0 {f : TPoly} (hd : tdeg f = 0) {a b t : ℝ} (hf : evalT f a b t = 0) :
    evalR f.1 a b = 0 := by
  unfold tdeg at hd
  cases h2 : rzero f.2.2 <;> cases h1 : rzero f.2.1 <;> simp_all
  have hz2 := evalR_of_rzero h2 a b
  have hz1 := evalR_of_rzero h1 a b
  simp only [evalT, hz2, hz1, zero_mul, add_zero] at hf
  exact hf

private lemma evalR_deg1_snd2 {f : TPoly} (hd : tdeg f = 1) (a b : ℝ) :
    evalR f.2.2 a b = 0 := by
  unfold tdeg at hd
  cases h2 : rzero f.2.2 <;> simp_all
  exact evalR_of_rzero h2 a b

private lemma evalR_sylvesterRes_eq_zero {f g : TPoly} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hf : evalT f a b t = 0) (hg : evalT g a b t = 0) :
    evalR (sylvesterRes f g) a b = 0 := by
  unfold sylvesterRes
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact evalR_deg0 (beq_iff_eq.mp h1) hf
  · exact evalR_deg0 (beq_iff_eq.mp h2) hg
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have hf2 := evalR_deg1_snd2 h3.1 a b
    have hg2 := evalR_deg1_snd2 h3.2 a b
    simp only [evalT, hf2, hg2, zero_mul, add_zero] at hf hg
    simp only [evalR_rsub, evalR_rmul _ _ hab]
    linear_combination evalR f.2.1 a b * hg - evalR g.2.1 a b * hf
  · have hf2 := evalR_deg1_snd2 (beq_iff_eq.mp h4) a b
    simp only [evalT, hf2, zero_mul, add_zero] at hf
    simp only [evalT] at hg
    simp only [evalR_radd, evalR_rsub, evalR_rmul _ _ hab]
    linear_combination (evalR f.2.1 a b) ^ 2 * hg -
      (evalR f.2.1 a b * evalR g.2.1 a b + evalR g.2.2 a b * (evalR f.2.1 a b * t - evalR f.1 a b)) * hf
  · have hg2 := evalR_deg1_snd2 (beq_iff_eq.mp h5) a b
    simp only [evalT, hg2, zero_mul, add_zero] at hg
    simp only [evalT] at hf
    simp only [evalR_radd, evalR_rsub, evalR_rmul _ _ hab]
    linear_combination (evalR g.2.1 a b) ^ 2 * hf -
      (evalR g.2.1 a b * evalR f.2.1 a b + evalR f.2.2 a b * (evalR g.2.1 a b * t - evalR g.1 a b)) * hg
  · simp only [evalT] at hf hg
    simp only [evalR_rsub, evalR_rmul _ _ hab]
    set f0 := evalR f.1 a b; set f1 := evalR f.2.1 a b; set f2 := evalR f.2.2 a b
    set g0 := evalR g.1 a b; set g1 := evalR g.2.1 a b; set g2 := evalR g.2.2 a b
    linear_combination
      ((f2 * g0 - f0 * g2) * f2 - (f2 * g1 - f1 * g2) * (f1 + f2 * t)) * hg -
      ((f2 * g0 - f0 * g2) * g2 - (f2 * g1 - f1 * g2) * (g1 + g2 * t)) * hf

/- ### Part 3: Checker at `3a^2 - 9a + 4 = 0` over `ℚ[a] / (3a^2 - 9a + 4)` -/

abbrev QElem := ℚ × ℚ

def evalQ (x : QElem) (a : ℝ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * a

def q0 : QElem := (0, 0)
def q1 : QElem := (1, 0)
def qa : QElem := (0, 1)
def qa1sq : QElem := (-1 / 3, 1)
def q4aa2 : QElem := (4 / 3, 1)

def qadd (x y : QElem) : QElem := (x.1 + y.1, x.2 + y.2)
def qsub (x y : QElem) : QElem := (x.1 - y.1, x.2 - y.2)
def qscale (x : QElem) (c : ℚ) : QElem := (x.1 * c, x.2 * c)
def qmul (x y : QElem) : QElem :=
  (x.1 * y.1 - (4 / 3 : ℚ) * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + 3 * x.2 * y.2)
def qnorm (x : QElem) : ℚ := x.1 * x.1 + 3 * x.1 * x.2 + (4 / 3 : ℚ) * x.2 * x.2
def qzero (x : QElem) : Bool := x.1 == 0 && x.2 == 0

private lemma evalQ_qadd (x y : QElem) (a : ℝ) : evalQ (qadd x y) a = evalQ x a + evalQ y a := by
  simp only [qadd, evalQ, Rat.cast_add]; ring

private lemma evalQ_qsub (x y : QElem) (a : ℝ) : evalQ (qsub x y) a = evalQ x a - evalQ y a := by
  simp only [qsub, evalQ, Rat.cast_sub]; ring

private lemma evalQ_qscale (x : QElem) (c : ℚ) (a : ℝ) :
    evalQ (qscale x c) a = (c : ℝ) * evalQ x a := by
  simp only [qscale, evalQ, Rat.cast_mul]; ring

private lemma evalQ_qmul (x y : QElem) {a : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQ (qmul x y) a = evalQ x a * evalQ y a := by
  simp only [qmul, evalQ]
  push_cast
  linear_combination -(1 / 3 : ℝ) * (x.2 : ℝ) * (y.2 : ℝ) * hq

private lemma evalQ_ne_zero_of_qnorm {x : QElem} {a : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hn : qnorm x ≠ 0) : evalQ x a ≠ 0 := by
  intro hx
  have h : (qnorm x : ℝ) = evalQ x a * ((x.1 : ℝ) + (3 - a) * (x.2 : ℝ)) +
      (1 / 3 : ℝ) * (x.2 : ℝ) ^ 2 * (3 * a ^ 2 - 9 * a + 4) := by
    simp only [qnorm, evalQ]
    push_cast
    ring
  rw [hx, hq] at h
  have h0 : (qnorm x : ℝ) = 0 := by linarith
  exact hn (by exact_mod_cast h0)

private lemma evalQ_of_qzero {x : QElem} (h : qzero x = true) (a : ℝ) : evalQ x a = 0 := by
  simp only [qzero, Bool.and_eq_true, beq_iff_eq] at h
  simp [evalQ, h.1, h.2]

abbrev QTPoly := QElem × QElem × QElem

def evalQT (f : QTPoly) (a t : ℝ) : ℝ :=
  evalQ f.1 a + evalQ f.2.1 a * t + evalQ f.2.2 a * t ^ 2

def qt0 : QTPoly := (q0, q0, q0)
def qt1 : QTPoly := (q1, q0, q0)
def qta : QTPoly := (qa, q0, q0)
def qta1sq : QTPoly := (qa1sq, q0, q0)
def qtt : QTPoly := (q0, q1, q0)

def qtadd (f g : QTPoly) : QTPoly := (qadd f.1 g.1, qadd f.2.1 g.2.1, qadd f.2.2 g.2.2)
def qtsub (f g : QTPoly) : QTPoly := (qsub f.1 g.1, qsub f.2.1 g.2.1, qsub f.2.2 g.2.2)
def qtscale (f : QTPoly) (c : ℚ) : QTPoly := (qscale f.1 c, qscale f.2.1 c, qscale f.2.2 c)
def qtmulQ (r : QElem) (f : QTPoly) : QTPoly := (qmul r f.1, qmul r f.2.1, qmul r f.2.2)
def qtmul11 (f g : QTPoly) : QTPoly :=
  (qmul f.1 g.1, qadd (qmul f.1 g.2.1) (qmul f.2.1 g.1), qmul f.2.1 g.2.1)

private lemma evalQT_qtadd (f g : QTPoly) (a t : ℝ) :
    evalQT (qtadd f g) a t = evalQT f a t + evalQT g a t := by
  simp only [qtadd, evalQT, evalQ_qadd]; ring

private lemma evalQT_qtsub (f g : QTPoly) (a t : ℝ) :
    evalQT (qtsub f g) a t = evalQT f a t - evalQT g a t := by
  simp only [qtsub, evalQT, evalQ_qsub]; ring

private lemma evalQT_qtscale (f : QTPoly) (c : ℚ) (a t : ℝ) :
    evalQT (qtscale f c) a t = (c : ℝ) * evalQT f a t := by
  simp only [qtscale, evalQT, evalQ_qscale]; ring

private lemma evalQT_qtmulQ (r : QElem) (f : QTPoly) {a t : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtmulQ r f) a t = evalQ r a * evalQT f a t := by
  simp only [qtmulQ, evalQT, evalQ_qmul _ _ hq]; ring

private lemma evalQT_qtmul11 {f g : QTPoly} (hf : f.2.2 = q0) (hg : g.2.2 = q0) {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtmul11 f g) a t = evalQT f a t * evalQT g a t := by
  simp only [qtmul11, evalQT, hf, hg, evalQ_qadd, evalQ_qmul _ _ hq]
  have hz : evalQ q0 a = 0 := by simp [q0, evalQ]
  rw [hz]; ring

def qth (x y : QTPoly) : QTPoly := qtsub (qtadd qt1 x) y
def qtv (x y z : QTPoly) : QTPoly := qtsub (qtscale (qtsub (qtadd x qta) z) 2) (qtmulQ qa (qth x y))
def qtE (x y z u w q l : QTPoly) : QTPoly :=
  qtsub (qtmulQ q4aa2 (qtsub (qtscale (qtsub (qtadd x u) l) 2) (qtmul11 (qth x y) (qth u w))))
        (qtmul11 (qtv x y z) (qtv u w q))

private lemma qth_snd2 {x y : QTPoly} (hx : x.2.2 = q0) (hy : y.2.2 = q0) : (qth x y).2.2 = q0 := by
  simp [qth, qtsub, qtadd, qt1, qsub, qadd, hx, hy, q0]

private lemma qtv_snd2 {x y z : QTPoly} (hx : x.2.2 = q0) (hy : y.2.2 = q0) (hz : z.2.2 = q0) :
    (qtv x y z).2.2 = q0 := by
  have h1 := qth_snd2 hx hy
  simp [qtv, qtsub, qtscale, qtadd, qtmulQ, qta, qa, qsub, qscale, qadd, qmul, hx, hz, h1, q0]

private lemma evalQT_qth (x y : QTPoly) (a t : ℝ) :
    evalQT (qth x y) a t = 1 + evalQT x a t - evalQT y a t := by
  simp only [qth, evalQT_qtsub, evalQT_qtadd]
  have h1 : evalQT qt1 a t = 1 := by simp [qt1, evalQT, q1, q0, evalQ]
  rw [h1]

private lemma evalQT_qtv (x y z : QTPoly) {a t : ℝ} (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtv x y z) a t =
      2 * (evalQT x a t + a - evalQT z a t) - a * (1 + evalQT x a t - evalQT y a t) := by
  simp only [qtv, evalQT_qtsub, evalQT_qtscale, evalQT_qtadd, evalQT_qtmulQ _ _ hq, evalQT_qth]
  have ha1 : evalQT qta a t = a := by simp [qta, qa, q0, evalQT, evalQ]
  have ha2 : evalQ qa a = a := by simp [qa, evalQ]
  rw [ha1, ha2]; norm_num

private lemma evalQT_qtE {x y z u w q l : QTPoly}
    (hx : x.2.2 = q0) (hy : y.2.2 = q0) (hz : z.2.2 = q0)
    (hu : u.2.2 = q0) (hw : w.2.2 = q0) (hqq : q.2.2 = q0) {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) :
    evalQT (qtE x y z u w q l) a t =
      (4 * a - a ^ 2) * (2 * (evalQT x a t + evalQT u a t - evalQT l a t) -
        (1 + evalQT x a t - evalQT y a t) * (1 + evalQT u a t - evalQT w a t)) -
      (2 * (evalQT x a t + a - evalQT z a t) - a * (1 + evalQT x a t - evalQT y a t)) *
      (2 * (evalQT u a t + a - evalQT q a t) - a * (1 + evalQT u a t - evalQT w a t)) := by
  have h1 := qth_snd2 hx hy
  have h2 := qth_snd2 hu hw
  have h3 := qtv_snd2 hx hy hz
  have h4 := qtv_snd2 hu hw hqq
  simp only [qtE, evalQT_qtsub, evalQT_qtmulQ _ _ hq, evalQT_qtscale, evalQT_qtadd,
    evalQT_qtmul11 h1 h2 hq, evalQT_qtmul11 h3 h4 hq, evalQT_qth, evalQT_qtv _ _ _ hq,
    q4aa2, evalQ]
  push_cast
  linear_combination (1 / 3 : ℝ) *
    (2 * (evalQT x a t + evalQT u a t - evalQT l a t) -
      (1 + evalQT x a t - evalQT y a t) * (1 + evalQT u a t - evalQT w a t)) * hq

def qtdeg (f : QTPoly) : ℕ :=
  if !qzero f.2.2 then 2
  else if !qzero f.2.1 then 1
  else 0

def qtEvalAt (f : QTPoly) (r : QElem) : QElem :=
  qadd f.1 (qmul r (qadd f.2.1 (qmul r f.2.2)))

def divRootStep (f : QTPoly) (r : QElem) : QTPoly :=
  if qtdeg f ≥ 1 && qzero (qtEvalAt f r) then
    (qadd f.2.1 (qmul f.2.2 r), f.2.2, q0)
  else f

def divRoot2 (f : QTPoly) (r : QElem) : QTPoly :=
  divRootStep (divRootStep f r) r

private lemma evalQT_divRootStep_eq_zero {f : QTPoly} {r : QElem} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hne : t ≠ evalQ r a) :
    evalQT (divRootStep f r) a t = 0 := by
  unfold divRootStep
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    have hz := evalQ_of_qzero hc.2 a
    simp only [qtEvalAt, evalQ_qadd, evalQ_qmul _ _ hq] at hz
    have hfac : evalQT f a t = (t - evalQ r a) * evalQT (qadd f.2.1 (qmul f.2.2 r), f.2.2, q0) a t +
        (evalQ f.1 a + evalQ r a * (evalQ f.2.1 a + evalQ r a * evalQ f.2.2 a)) := by
      simp only [evalQT, evalQ_qadd, evalQ_qmul _ _ hq]
      have hz0 : evalQ q0 a = 0 := by simp [q0, evalQ]
      rw [hz0]; ring
    rw [hf, hz, add_zero] at hfac
    exact (mul_eq_zero.mp hfac.symm).resolve_left (sub_ne_zero.mpr hne)
  · exact hf

private lemma evalQT_divRoot2_eq_zero {f : QTPoly} {r : QElem} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hne : t ≠ evalQ r a) :
    evalQT (divRoot2 f r) a t = 0 :=
  evalQT_divRootStep_eq_zero hq (evalQT_divRootStep_eq_zero hq hf hne) hne

def qres (f g : QTPoly) : QElem :=
  let df := qtdeg f
  let dg := qtdeg g
  if df == 0 then f.1
  else if dg == 0 then g.1
  else if df == 1 && dg == 1 then qsub (qmul f.2.1 g.1) (qmul f.1 g.2.1)
  else if df == 1 then
    qadd (qsub (qmul (qmul f.2.1 f.2.1) g.1) (qmul (qmul f.2.1 f.1) g.2.1))
         (qmul (qmul f.1 f.1) g.2.2)
  else if dg == 1 then
    qadd (qsub (qmul (qmul g.2.1 g.2.1) f.1) (qmul (qmul g.2.1 g.1) f.2.1))
         (qmul (qmul g.1 g.1) f.2.2)
  else
    let A := qsub (qmul f.2.2 g.1) (qmul f.1 g.2.2)
    let B := qsub (qmul f.2.2 g.2.1) (qmul f.2.1 g.2.2)
    let C := qsub (qmul f.2.1 g.1) (qmul f.1 g.2.1)
    qsub (qmul A A) (qmul B C)

private lemma evalQ_deg0 {f : QTPoly} (hd : qtdeg f = 0) {a t : ℝ} (hf : evalQT f a t = 0) :
    evalQ f.1 a = 0 := by
  unfold qtdeg at hd
  cases h2 : qzero f.2.2 <;> cases h1 : qzero f.2.1 <;> simp_all
  have hz2 := evalQ_of_qzero h2 a
  have hz1 := evalQ_of_qzero h1 a
  simp only [evalQT, hz2, hz1, zero_mul, add_zero] at hf
  exact hf

private lemma evalQ_deg1_snd2 {f : QTPoly} (hd : qtdeg f = 1) (a : ℝ) : evalQ f.2.2 a = 0 := by
  unfold qtdeg at hd
  cases h2 : qzero f.2.2 <;> simp_all
  exact evalQ_of_qzero h2 a

private lemma evalQ_qres_eq_zero {f g : QTPoly} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hf : evalQT f a t = 0) (hg : evalQT g a t = 0) :
    evalQ (qres f g) a = 0 := by
  unfold qres
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact evalQ_deg0 (beq_iff_eq.mp h1) hf
  · exact evalQ_deg0 (beq_iff_eq.mp h2) hg
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have hf2 := evalQ_deg1_snd2 h3.1 a
    have hg2 := evalQ_deg1_snd2 h3.2 a
    simp only [evalQT, hf2, hg2, zero_mul, add_zero] at hf hg
    simp only [evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination evalQ f.2.1 a * hg - evalQ g.2.1 a * hf
  · have hf2 := evalQ_deg1_snd2 (beq_iff_eq.mp h4) a
    simp only [evalQT, hf2, zero_mul, add_zero] at hf
    simp only [evalQT] at hg
    simp only [evalQ_qadd, evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination (evalQ f.2.1 a) ^ 2 * hg -
      (evalQ f.2.1 a * evalQ g.2.1 a + evalQ g.2.2 a * (evalQ f.2.1 a * t - evalQ f.1 a)) * hf
  · have hg2 := evalQ_deg1_snd2 (beq_iff_eq.mp h5) a
    simp only [evalQT, hg2, zero_mul, add_zero] at hg
    simp only [evalQT] at hf
    simp only [evalQ_qadd, evalQ_qsub, evalQ_qmul _ _ hq]
    linear_combination (evalQ g.2.1 a) ^ 2 * hf -
      (evalQ g.2.1 a * evalQ f.2.1 a + evalQ f.2.2 a * (evalQ g.2.1 a * t - evalQ g.1 a)) * hg
  · simp only [evalQT] at hf hg
    simp only [evalQ_qsub, evalQ_qmul _ _ hq]
    set f0 := evalQ f.1 a; set f1 := evalQ f.2.1 a; set f2 := evalQ f.2.2 a
    set g0 := evalQ g.1 a; set g1 := evalQ g.2.1 a; set g2 := evalQ g.2.2 a
    linear_combination
      ((f2 * g0 - f0 * g2) * f2 - (f2 * g1 - f1 * g2) * (f1 + f2 * t)) * hg -
      ((f2 * g0 - f0 * g2) * g2 - (f2 * g1 - f1 * g2) * (g1 + g2 * t)) * hf

def qtval (bval : ℚ) : Nat → QTPoly
  | 0 => qta
  | 1 => ((bval, 0), q0, q0)
  | 2 => qta1sq
  | _ => qtt

private lemma qtval_snd2 (bval : ℚ) (k : Nat) : (qtval bval k).2.2 = q0 := by
  rcases k with _ | _ | _ | _ <;> rfl

private lemma evalQT_qtval (bval : ℚ) (i : Fin 4) {a b t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hb : b = (bval : ℝ)) :
    evalQT (qtval bval i.val) a t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) i := by
  fin_cases i
  · simp [qtval, qta, qa, q0, evalQT, evalQ]
  · simp [qtval, q0, evalQT, evalQ, hb]
  · simp only [qtval, qta1sq, qa1sq, q0, evalQT, evalQ]
    push_cast
    linear_combination -(1 / 3 : ℝ) * hq
  · simp [qtval, qtt, q0, q1, evalQT, evalQ]

def qWordEqs (bval : ℚ) (d0 d1 d2 d3 d4 : Nat) : List QTPoly :=
  let u0 := qtval bval d0; let u1 := qtval bval d1; let u2 := qtval bval d2
  let u3 := qtval bval d3; let u4 := qtval bval d4
  let qb : QTPoly := ((bval, 0), q0, q0)
  [ qtE u0 u1 u2 u0 u1 u2 qt0,
    qtE u0 u1 u2 qta1sq qta qt1 u3,
    qtE u0 u1 u2 qt1 qb qb u4,
    qtE u3 u2 u1 u3 u2 u1 qt0,
    qtE u3 u2 u1 qta1sq qta qt1 u0,
    qtE u3 u2 u1 qt1 qb qb u4 ]

def anyPairNonzeroQ : List QTPoly → Bool
  | [] => false
  | f :: fs =>
    (qtdeg f == 0 && qnorm f.1 != 0) ||
    fs.any (fun g => qnorm (qres f g) != 0) ||
    anyPairNonzeroQ fs

private lemma anyPairNonzeroQ_sound {fs : List QTPoly} {a t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0)
    (hfs : ∀ f ∈ fs, evalQT f a t = 0) (hchk : anyPairNonzeroQ fs = true) : False := by
  induction fs with
  | nil => simp [anyPairNonzeroQ] at hchk
  | cons f fs ih =>
    simp only [anyPairNonzeroQ, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      List.any_eq_true] at hchk
    have hf : evalQT f a t = 0 := hfs f List.mem_cons_self
    rcases hchk with (⟨hdeg, hnz⟩ | ⟨g, hg, hnz⟩) | hrest
    · exact evalQ_ne_zero_of_qnorm hq hnz (evalQ_deg0 hdeg hf)
    · exact evalQ_ne_zero_of_qnorm hq hnz
        (evalQ_qres_eq_zero hq hf (hfs g (List.mem_cons_of_mem f hg)))
    · exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hrest

def checkNotAtQForB (bval : ℚ) (code : ℕ) : Bool :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  let eqs := qWordEqs bval d0 d1 d2 d3 d4
  let red := eqs.map (fun f => divRoot2 (divRoot2 f (bval, 0)) qa1sq)
  anyPairNonzeroQ red

def checkNotAtQ (code : ℕ) : Bool :=
  checkNotAtQForB (1 / 3) code && checkNotAtQForB 3 code

/- ### Part 4: Elimination over `ℤ[a]` and the 32-entry basis table -/

def wordEqs (d0 d1 d2 d3 d4 : Nat) : List TPoly :=
  let u0 := tval d0; let u1 := tval d1; let u2 := tval d2
  let u3 := tval d3; let u4 := tval d4
  [ tE u0 u1 u2 u0 u1 u2 t0,
    tE u0 u1 u2 ta1sq ta t1 u3,
    tE u0 u1 u2 t1 tb tb u4,
    tE u3 u2 u1 u3 u2 u1 t0,
    tE u3 u2 u1 ta1sq ta t1 u0,
    tE u3 u2 u1 t1 tb tb u4 ]

def gcdAdd (g nrm : List ℤ) : List ℤ :=
  let n' := pprim nrm
  if n'.isEmpty then g
  else if g.isEmpty then n'
  else pgcdFuel 15 g n'

private lemma evalZ_gcdAdd_eq_zero {g nrm : List ℤ} {a : ℝ}
    (hg : evalZ g a = 0) (hn : evalZ nrm a = 0) : evalZ (gcdAdd g nrm) a = 0 := by
  unfold gcdAdd
  dsimp only
  split_ifs
  · exact hg
  · exact evalZ_pprim_eq_zero hn
  · exact evalZ_pgcdFuel_eq_zero 15 hg (evalZ_pprim_eq_zero hn)

def elimDeg0 : List TPoly → List ℤ → List ℤ
  | [], g => g
  | f :: fs, g =>
    if isNonzeroConst g then g
    else if tdeg f == 0 then elimDeg0 fs (gcdAdd g (rnorm f.1))
    else elimDeg0 fs g

private lemma evalZ_elimDeg0_eq_zero {fs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hfs : ∀ f ∈ fs, evalT f a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimDeg0 fs g) a = 0 := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f fs ih =>
    unfold elimDeg0
    split_ifs with hc hd
    · exact hg
    · have hf0 := evalR_deg0 (beq_iff_eq.mp hd) (hfs f List.mem_cons_self)
      have hn := evalZ_rnorm_eq_zero hab hf0
      exact ih (fun h hh => hfs h (List.mem_cons_of_mem f hh)) (evalZ_gcdAdd_eq_zero hg hn)
    · exact ih (fun h hh => hfs h (List.mem_cons_of_mem f hh)) hg

def elimPairsWith (f : TPoly) : List TPoly → List ℤ → List ℤ
  | [], g => g
  | h :: hs, g =>
    if isNonzeroConst g then g
    else elimPairsWith f hs (gcdAdd g (rnorm (sylvesterRes f h)))

private lemma evalZ_elimPairsWith_eq_zero {f : TPoly} {hs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hf : evalT f a b t = 0) (hhs : ∀ h ∈ hs, evalT h a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimPairsWith f hs g) a = 0 := by
  induction hs generalizing g with
  | nil => exact hg
  | cons h hs ih =>
    unfold elimPairsWith
    split_ifs
    · exact hg
    · have hr := evalR_sylvesterRes_eq_zero hab hf (hhs h List.mem_cons_self)
      have hn := evalZ_rnorm_eq_zero hab hr
      exact ih (fun k hk => hhs k (List.mem_cons_of_mem h hk)) (evalZ_gcdAdd_eq_zero hg hn)

def elimPairs : List TPoly → List ℤ → List ℤ
  | [], g => g
  | f :: fs, g =>
    if isNonzeroConst g then g
    else elimPairs fs (elimPairsWith f fs g)

private lemma evalZ_elimPairs_eq_zero {fs : List TPoly} {g : List ℤ} {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hfs : ∀ f ∈ fs, evalT f a b t = 0) (hg : evalZ g a = 0) :
    evalZ (elimPairs fs g) a = 0 := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f fs ih =>
    unfold elimPairs
    split_ifs
    · exact hg
    · have hf := hfs f List.mem_cons_self
      have hrest : ∀ h ∈ fs, evalT h a b t = 0 := fun h hh => hfs h (List.mem_cons_of_mem f hh)
      exact ih hrest (evalZ_elimPairsWith_eq_zero hab hf hrest hg)

def forbiddenFactors : List (List ℤ) :=
  [[0, 1], [-1, 1], [-2, 1], [-3, 1], [-4, 1], [1, -3, 1]]

def stripList : List (List ℤ) → List ℤ → List ℤ
  | [], p => p
  | f :: fs, p => stripList fs (pstripFactor 10 p f)

private lemma evalZ_stripList {fs : List (List ℤ)} {p : List ℤ} {a : ℝ}
    (hp : evalZ p a = 0) (hfs : ∀ f ∈ fs, evalZ f a ≠ 0) :
    evalZ (stripList fs p) a = 0 := by
  induction fs generalizing p with
  | nil => exact hp
  | cons f fs ih =>
    exact ih (evalZ_pstripFactor 10 hp (hfs f List.mem_cons_self))
      (fun g hg => hfs g (List.mem_cons_of_mem f hg))

def qSpecial : List ℤ := [4, -9, 3]

def keepSpecial : List ℕ := [198, 306, 601]

def computeWordPoly (code : ℕ) : List ℤ :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  let eqs := wordEqs d0 d1 d2 d3 d4
  let g0 := elimDeg0 eqs []
  let g1 := if isNonzeroConst g0 then g0 else
    let pos1 := eqs.filter (fun f => tdeg f == 1)
    let pos2 := eqs.filter (fun f => tdeg f == 2)
    elimPairs (pos1 ++ pos2) g0
  let g2 := stripList forbiddenFactors g1
  if !(keepSpecial.contains code) && (pdivExact g2 qSpecial).isSome && checkNotAtQ code then
    pstripFactor 10 g2 qSpecial
  else g2

/-- The 32 pairwise coprime polynomials in `ℤ[a]` and their admissible word codes (each `≤ 6`). -/
def basis : List (List ℤ × List ℕ) :=
  [ ([1, -4, 0, 1], [30, 263, 493, 780, 834, 949]),
    ([3, -5, 1], [301, 343, 376, 724, 901]),
    ([1, -6, 2], [83, 242, 316, 964]),
    ([4, -9, 3], [198, 306, 601]),
    ([-1, 8, -6, 1], [540, 840]),
    ([1, -6, 8, 1, -4, 1], [441, 741]),
    ([1, -4, 1], [3, 523]),
    ([1, 0, -3, -2, 1], [461, 821]),
    ([4, -16, 32, -24, 5], [503, 862]),
    ([-75, 299, -355, 184, -44, 4], [940]),
    ([-27, 79, -53, 10], [423]),
    ([-3, 5, 2, -4, 1], [500]),
    ([-3, 5, 4], [860]),
    ([-3, 9, -6, 1], [683]),
    ([-2, 4, 2, -4, 1], [762]),
    ([-1, 10, -30, 29, -10, 1], [243]),
    ([1, -52, 181, -210, 106, -24, 2], [1022]),
    ([1, -8, 17, -11, 2], [163]),
    ([1, -8, 18, -5, -12, 4], [781]),
    ([1, -8, 19, -16, 5], [942]),
    ([1, -6, 5, 5, -5, 1], [241]),
    ([1, -6, 42, -200, 414, -396, 189, -44, 4], [782]),
    ([1, -3, -2, 1], [240]),
    ([1, -2, -5, -1, 10, -6, 1], [761]),
    ([1, -2, -1, -20, 64, -48, 10], [502]),
    ([1, 0, -12, -14, 12, 7, -6, 1], [783]),
    ([1, 0, 3, -4, 1], [263]),
    ([4, -37, 45, 76, -89, -16, 45, -17, 2], [943]),
    ([4, -25, 71, -150, 250, -261, 151, -44, 5], [941]),
    ([4, -4, -5, 2], [863]),
    ([4, -1, -3, 1], [501]),
    ([9, -30, -5, 23, -9, 1], [1020]) ]

def checkCode (code : ℕ) : Bool :=
  let g := computeWordPoly code
  let qs := (basis.filter (fun entry => entry.2.contains code)).map Prod.fst
  isNonzeroConst (stripList qs g)

def revCode (code : ℕ) : ℕ :=
  let d0 := (code / 256) % 4
  let d1 := (code / 64) % 4
  let d2 := (code / 16) % 4
  let d3 := (code / 4) % 4
  let d4 := code % 4
  256 * d3 + 64 * d2 + 16 * d1 + 4 * d0 + d4

def checkSymRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
    (if start ≤ revCode start then checkCode start else true) && checkSymRange (start + 1) len

def checkPairwiseCoprimeAux : List (List ℤ × List ℕ) → Bool
  | [] => true
  | e :: es =>
    es.all (fun e' => isNonzeroConst (pgcdFuel 15 e.1 e'.1)) && checkPairwiseCoprimeAux es

/- ### Part 5: Kernel-verified certificates -/

private lemma cert_basis_cards : basis.all (fun e => e.2.length ≤ 6) = true := by decide

private lemma cert_basis_sym :
    basis.all (fun e => e.2.all (fun c => e.2.contains (revCode c))) = true := by decide

set_option maxHeartbeats 4000000 in
private lemma cert_basis_coprime : checkPairwiseCoprimeAux basis = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private lemma cert_s (i : ℕ) (hi : i < 32) : checkSymRange (32 * i) 32 = true := by
  interval_cases i <;> decide +kernel

private lemma checkSymRange_sound {start len code : ℕ} (h : checkSymRange start len = true)
    (hlo : start ≤ code) (hhi : code < start + len) (hsym : code ≤ revCode code) :
    checkCode code = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    simp only [checkSymRange, Bool.and_eq_true] at h
    by_cases heq : code = start
    · subst heq; simpa [hsym] using h.1
    · exact ih h.2 (by omega) (by omega)

private lemma checkCode_sym {code : ℕ} (hc : code < 1024) (hsym : code ≤ revCode code) :
    checkCode code = true := by
  have hr : code = 32 * (code / 32) + code % 32 := by omega
  have hmod : code % 32 < 32 := by omega
  exact checkSymRange_sound (cert_s (code / 32) (by omega)) (by omega) (by omega) hsym
/- ### Part 6: Connecting to the target statement -/

open scoped Classical in
noncomputable def W (a : ℝ) : Finset ℕ :=
  match basis.find? (fun e => decide (evalZ e.1 a = 0)) with
  | some e => e.2.toFinset
  | none => ∅

private lemma W_card_le (a : ℝ) : (W a).card ≤ 6 := by
  unfold W
  cases hf : basis.find? (fun e => @decide (evalZ e.1 a = 0) (Classical.propDecidable _)) with
  | none => simp
  | some e =>
    have hmem : e ∈ basis := List.mem_of_find?_eq_some hf
    have hall : e.2.length ≤ 6 := by
      have := List.all_eq_true.mp cert_basis_cards e hmem
      simpa using this
    exact (List.toFinset_card_le e.2).trans hall

private lemma pairwise_disjoint_roots {L : List (List ℤ × List ℕ)}
    (hcop : checkPairwiseCoprimeAux L = true) (a : ℝ) :
    ∀ e ∈ L, evalZ e.1 a = 0 →
      (L.find? (fun e' => @decide (evalZ e'.1 a = 0) (Classical.propDecidable _))) = some e := by
  induction L with
  | nil => intro e he; cases he
  | cons x xs ih =>
    simp only [checkPairwiseCoprimeAux, Bool.and_eq_true, List.all_eq_true] at hcop
    intro e he hea
    rw [List.find?_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [hea]
    · have hne : evalZ x.1 a ≠ 0 := by
        intro hx
        have hnz := hcop.1 e hmem
        exact evalZ_ne_zero_of_isNonzeroConst hnz a (evalZ_pgcdFuel_eq_zero 15 hx hea)
      simp only [decide_eq_false hne]
      exact ih hcop.2 e hmem hea

private lemma code_mem_W_of_basis {a : ℝ} {code : ℕ} {e : List ℤ × List ℕ}
    (he : e ∈ basis) (hea : evalZ e.1 a = 0) (hc : e.2.contains code = true) :
    code ∈ W a := by
  unfold W
  rw [pairwise_disjoint_roots cert_basis_coprime a e he hea]
  exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hc)

private lemma wordEqs_vanish (r : Fin 5 → Fin 4) {a b t : ℝ}
    (hab : a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0)
    (hE1 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hE2 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    ∀ f ∈ wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalT f a b t = 0 := by
  intro f hf
  simp only [wordEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h0 : evalT (tval (r 0).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 0) := evalT_tval (r 0) a b t
  have h1 : evalT (tval (r 1).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 1) := evalT_tval (r 1) a b t
  have h2 : evalT (tval (r 2).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 2) := evalT_tval (r 2) a b t
  have h3 : evalT (tval (r 3).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 3) := evalT_tval (r 3) a b t
  have h4 : evalT (tval (r 4).val) a b t = (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r 4) := evalT_tval (r 4) a b t
  have ht0 : evalT t0 a b t = 0 := by simp [t0, r0, evalT, evalR, evalZ]
  have ht1 : evalT t1 a b t = 1 := by simp [t1, r1, r0, evalT, evalR, evalZ]
  have hta : evalT ta a b t = a := by simp [ta, ra, r0, evalT, evalR, evalZ]
  have htb : evalT tb a b t = b := by simp [tb, rb, r0, evalT, evalR, evalZ]
  have hta1 : evalT ta1sq a b t = (a - 1) ^ 2 := by
    simp [ta1sq, ra1sq, r0, evalT, evalR, evalZ]; ring
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) hab,
      h0, h1, h2, ht0]
    exact hE1.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h0, h1, h2, h3, hta1, hta, ht1]
    exact hE1.2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h0, h1, h2, h4, ht1, htb]
    exact hE1.2.2
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) hab,
      h3, h2, h1, ht0]
    exact hE2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h3, h2, h1, h0, hta1, hta, ht1]
    exact hE2.2.1
  · rw [evalT_tE (tval_snd2 _) (tval_snd2 _) (tval_snd2 _) rfl rfl rfl hab,
      h3, h2, h1, h4, ht1, htb]
    exact hE2.2.2

private lemma qWordEqs_vanish (r : Fin 5 → Fin 4) (bval : ℚ) {a b t : ℝ}
    (hq : 3 * a ^ 2 - 9 * a + 4 = 0) (hb : b = (bval : ℝ))
    (hE1 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hE2 : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    ∀ f ∈ qWordEqs bval (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalQT f a t = 0 := by
  intro f hf
  simp only [qWordEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have h0 := evalQT_qtval bval (r 0) hq hb (t := t)
  have h1 := evalQT_qtval bval (r 1) hq hb (t := t)
  have h2 := evalQT_qtval bval (r 2) hq hb (t := t)
  have h3 := evalQT_qtval bval (r 3) hq hb (t := t)
  have h4 := evalQT_qtval bval (r 4) hq hb (t := t)
  have ht0 : evalQT qt0 a t = 0 := by simp [qt0, q0, evalQT, evalQ]
  have ht1 : evalQT qt1 a t = 1 := by simp [qt1, q1, q0, evalQT, evalQ]
  have hta : evalQT qta a t = a := by simp [qta, qa, q0, evalQT, evalQ]
  have htb : evalQT ((bval, 0), q0, q0) a t = b := by simp [q0, evalQT, evalQ, hb]
  have hta1 : evalQT qta1sq a t = (a - 1) ^ 2 := by
    simp only [qta1sq, qa1sq, q0, evalQT, evalQ]
    push_cast
    linear_combination -(1 / 3 : ℝ) * hq
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) hq,
      h0, h1, h2, ht0]
    exact hE1.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h0, h1, h2, h3, hta1, hta, ht1]
    exact hE1.2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h0, h1, h2, h4, ht1, htb]
    exact hE1.2.2
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) hq,
      h3, h2, h1, ht0]
    exact hE2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h3, h2, h1, h0, hta1, hta, ht1]
    exact hE2.2.1
  · rw [evalQT_qtE (qtval_snd2 _ _) (qtval_snd2 _ _) (qtval_snd2 _ _) rfl rfl rfl hq,
      h3, h2, h1, h4, ht1, htb]
    exact hE2.2.2

private lemma evalZ_forbidden_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ha2 : a ≠ (a - 1) ^ 2) :
    ∀ f ∈ forbiddenFactors, evalZ f a ≠ 0 := by
  intro f hf
  simp only [forbiddenFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp [evalZ]; linarith
  · simp only [evalZ]; push_cast
    intro h; apply ha2; linarith

private lemma decode_digits (r : Fin 5 → Fin 4) :
    let code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
    (code / 256) % 4 = (r 0).val ∧
    (code / 64) % 4 = (r 1).val ∧
    (code / 16) % 4 = (r 2).val ∧
    (code / 4) % 4 = (r 3).val ∧
    code % 4 = (r 4).val ∧
    code < 1024 := by
  have h0 := (r 0).isLt; have h1 := (r 1).isLt; have h2 := (r 2).isLt
  have h3 := (r 3).isLt; have h4 := (r 4).isLt
  omega

private lemma mem_W_of_rev {a : ℝ} {code : ℕ} (h : revCode code ∈ W a) (hinv : revCode (revCode code) = code) :
    code ∈ W a := by
  unfold W at h ⊢
  cases hf : basis.find? (fun e => @decide (evalZ e.1 a = 0) (Classical.propDecidable _)) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    have hmem : e ∈ basis := List.mem_of_find?_eq_some hf
    have hsym := List.all_eq_true.mp (List.all_eq_true.mp cert_basis_sym e hmem) (revCode code)
      (List.mem_toFinset.mp h)
    rw [hinv] at hsym
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hsym)

private lemma main_catalogue_sym (r : Fin 5 → Fin 4) {a b t : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (ha2 : a ≠ (a - 1) ^ 2) (htb : t ≠ b) (hta1 : t ≠ (a - 1) ^ 2)
    (hsym : let code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
      code ≤ revCode code)
    (hAr : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) (r i)
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0)
    (hArev : let h := fun x y : ℝ => 1 + x - y
      let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
      let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
      let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r 3, r 2, r 1, r 0, r 4] : Fin 5 → Fin 4) i)
      a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
      E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
      E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
      E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) :
    256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val ∈ W a := by
  dsimp only at hAr hArev hsym
  rcases hAr with ⟨hab, hE1a, hE1b, hE1c⟩
  rcases hArev with ⟨_, hE2a, hE2b, hE2c⟩
  set code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
  have ⟨hd0, hd1, hd2, hd3, hd4, hclt⟩ := decode_digits r
  have heqs : ∀ f ∈ wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val, evalT f a b t = 0 :=
    wordEqs_vanish r hab ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
  have hg_zero : evalZ (computeWordPoly code) a = 0 := by
    unfold computeWordPoly
    dsimp only
    rw [hd0, hd1, hd2, hd3, hd4]
    have hg0 : evalZ (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) a = 0 :=
      evalZ_elimDeg0_eq_zero hab heqs rfl
    have hg1 : evalZ (if isNonzeroConst (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) then
        elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []
      else elimPairs (List.filter (fun f => tdeg f == 1) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) ++
        List.filter (fun f => tdeg f == 2) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val))
        (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) [])) a = 0 := by
      split_ifs
      · exact hg0
      · exact evalZ_elimPairs_eq_zero hab (fun f hf => by
          simp only [List.mem_append, List.mem_filter] at hf
          rcases hf with ⟨h, _⟩ | ⟨h, _⟩ <;> exact heqs f h) hg0
    set g := stripList forbiddenFactors (if isNonzeroConst (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []) then
        elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []
      else elimPairs (List.filter (fun f => tdeg f == 1) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) ++
        List.filter (fun f => tdeg f == 2) (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val))
        (elimDeg0 (wordEqs (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val) []))
    have hg2 : evalZ g a = 0 :=
      evalZ_stripList hg1 (evalZ_forbidden_ne_zero ha0 ha1 ha2)
    by_cases hsp : ((!keepSpecial.contains code && (pdivExact g qSpecial).isSome && checkNotAtQ code) = true)
    · rw [if_pos hsp]
      simp only [Bool.and_eq_true] at hsp
      have hqne : evalZ qSpecial a ≠ 0 := by
        intro hqz
        have hq : 3 * a ^ 2 - 9 * a + 4 = 0 := by
          simp only [qSpecial, evalZ] at hqz; push_cast at hqz; linarith
        have hb3 : (3 * b - 1) * (b - 3) = 0 := by
          linear_combination 3 * hab - b * hq
        have hbc : b = ((1 / 3 : ℚ) : ℝ) ∨ b = ((3 : ℚ) : ℝ) := by
          rcases mul_eq_zero.mp hb3 with h | h
          · left; push_cast; linarith
          · right; push_cast; linarith
        have hchkQ := hsp.2
        simp only [checkNotAtQ, Bool.and_eq_true] at hchkQ
        have hne_a1 : t ≠ evalQ qa1sq a := by
          intro heq
          apply hta1
          rw [heq]
          simp only [qa1sq, evalQ]; push_cast
          linear_combination -(1 / 3 : ℝ) * hq
        rcases hbc with hb1 | hb2
        · have hne_b : t ≠ evalQ ((1 / 3 : ℚ), 0) a := by
            simp only [evalQ, Rat.cast_zero, zero_mul, add_zero]; rwa [← hb1]
          have hqeqs := qWordEqs_vanish r (1 / 3) hq hb1 ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
          have hred : ∀ f ∈ (qWordEqs (1 / 3) (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).map
              (fun f => divRoot2 (divRoot2 f ((1 / 3 : ℚ), 0)) qa1sq), evalQT f a t = 0 := by
            intro f hf
            obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
            exact evalQT_divRoot2_eq_zero hq (evalQT_divRoot2_eq_zero hq (hqeqs f0 hf0) hne_b) hne_a1
          have hchk1 := hchkQ.1
          unfold checkNotAtQForB at hchk1
          dsimp only at hchk1
          rw [hd0, hd1, hd2, hd3, hd4] at hchk1
          exact anyPairNonzeroQ_sound hq hred hchk1
        · have hne_b : t ≠ evalQ ((3 : ℚ), 0) a := by
            simp only [evalQ, Rat.cast_zero, zero_mul, add_zero]; rwa [← hb2]
          have hqeqs := qWordEqs_vanish r 3 hq hb2 ⟨hE1a, hE1b, hE1c⟩ ⟨hE2a, hE2b, hE2c⟩
          have hred : ∀ f ∈ (qWordEqs 3 (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).map
              (fun f => divRoot2 (divRoot2 f ((3 : ℚ), 0)) qa1sq), evalQT f a t = 0 := by
            intro f hf
            obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
            exact evalQT_divRoot2_eq_zero hq (evalQT_divRoot2_eq_zero hq (hqeqs f0 hf0) hne_b) hne_a1
          have hchk2 := hchkQ.2
          unfold checkNotAtQForB at hchk2
          dsimp only at hchk2
          rw [hd0, hd1, hd2, hd3, hd4] at hchk2
          exact anyPairNonzeroQ_sound hq hred hchk2
      exact evalZ_pstripFactor 10 hg2 hqne
    · rw [if_neg hsp]
      exact hg2
  have hchk := checkCode_sym hclt hsym
  unfold checkCode at hchk
  dsimp only at hchk
  by_contra hnotmem
  have hqs_nz : ∀ q ∈ (basis.filter (fun entry => entry.2.contains code)).map Prod.fst,
      evalZ q a ≠ 0 := by
    intro q hq hqz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_filter] at he
    exact hnotmem (code_mem_W_of_basis he.1 hqz he.2)
  exact evalZ_ne_zero_of_isNonzeroConst hchk a (evalZ_stripList hg_zero hqs_nz)

private lemma main_catalogue :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨W, W_card_le, ?_⟩
  intro r a b t
  dsimp only
  intro ha0 ha1 ha2 htb hta1 hAr hArev
  set code := 256 * (r 0).val + 64 * (r 1).val + 16 * (r 2).val + 4 * (r 3).val + (r 4).val
  have ⟨hd0, hd1, hd2, hd3, hd4, hclt⟩ := decode_digits r
  by_cases hle : code ≤ revCode code
  · exact main_catalogue_sym r ha0 ha1 ha2 htb hta1 hle hAr hArev
  · let r' : Fin 5 → Fin 4 := ![r 3, r 2, r 1, r 0, r 4]
    have hrev_r' : (![r' 3, r' 2, r' 1, r' 0, r' 4] : Fin 5 → Fin 4) = r := by
      ext i; fin_cases i <;> rfl
    have hcode' : 256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val =
        revCode code := by
      unfold revCode; dsimp only [r']; rw [hd0, hd1, hd2, hd3, hd4]; rfl
    have hinv : revCode (revCode code) = code := by
      have ⟨hd0', hd1', hd2', hd3', hd4', _⟩ := decode_digits r'
      rw [← hcode']; unfold revCode; dsimp only; rw [hd0', hd1', hd2', hd3', hd4']; rfl
    have hle' : 256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val ≤
        revCode (256 * (r' 0).val + 64 * (r' 1).val + 16 * (r' 2).val + 4 * (r' 3).val + (r' 4).val) := by
      rw [hcode', hinv]; omega
    have hArev' : (let h := fun x y : ℝ => 1 + x - y
        let v := fun x y z : ℝ => 2 * (x + a - z) - a * h x y
        let E := fun x y z u w q l : ℝ => (4 * a - a ^ 2) * (2 * (x + u - l) - h x y * h u w) - v x y z * v u w q
        let u := fun i : Fin 5 => (![a, b, (a - 1) ^ 2, t] : Fin 4 → ℝ) ((![r' 3, r' 2, r' 1, r' 0, r' 4] : Fin 5 → Fin 4) i)
        a ^ 2 * b + b ^ 2 - 3 * a * b - 2 * b + 1 = 0 ∧
        E (u 0) (u 1) (u 2) (u 0) (u 1) (u 2) 0 = 0 ∧
        E (u 0) (u 1) (u 2) ((a - 1) ^ 2) a 1 (u 3) = 0 ∧
        E (u 0) (u 1) (u 2) 1 b b (u 4) = 0) := by
      rw [hrev_r']; exact hAr
    have hmem' := main_catalogue_sym r' ha0 ha1 ha2 htb hta1 hle' hArev hArev'
    rw [hcode'] at hmem'
    exact mem_W_of_rev hmem' hinv

end OMA.E1082Catalogue

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.E1082Catalogue.main_catalogue
