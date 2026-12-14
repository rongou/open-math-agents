/-
SPDX-License-Identifier: Apache-2.0
Formal statement by jeremyfo (upstream commit 2a9c37cb4b5c419c6dc8247e1d3ed50c3c279479).
Proof from @bufoproover (PR #195204, commit 6633f391451c1eb8f12f16a8b5f0d1be3d3fbb93).
Source: https://github.com/lefttosolve2/open-math-agents/blob/6633f391451c1eb8f12f16a8b5f0d1be3d3fbb93/proofs/mo-79702.lean
Changes: added attribution, normalized line endings, and adapted the trivial-sign counterexample to the upstream bar and unit definitions and updated the tactics and lemma names for current Mathlib.
-/

import OMAStatements.S_mo_79702

namespace UnitWork

section
variable {S : Type*} [Ring S] [StarRing S]

lemma mul_norm (d e v w : S) (hc : ∀ r, Commute d r)
    (hv : star v * v = d) (hw : star w * w = e) : star (v*w) * (v*w) = d*e := by
  rw [star_mul, mul_assoc (star w), ← mul_assoc (star v), hv, (hc (star w)).symm.left_comm, hw]

-- Clear the central denominators of a commutator of two normalized units.
lemma clear_comm (F H C D A B : S)
    (hf : ∀ r, Commute F r) (hh : ∀ r, Commute H r)
    (hsf : star F = F) (hsh : star H = H)
    (rf : Function.Injective (F * ·)) (rh : Function.Injective (H * ·))
    (ha : A = F + H^2 * C) (hb : B = H + F^2 * D)
    (na : star A * A = F^2) (na' : A * star A = F^2)
    (nb : star B * B = H^2) (nb' : B * star B = H^2) :
    let u := 1 + (C*D-D*C) * (star A * star B)
    star u * u = 1 := by
  dsimp
  let U := 1 + (C*D-D*C) * (star A * star B)
  change star U * U = 1
  let L := F^2 * H^2
  have lc (x : S) : Commute L x := ((hf x).pow_left 2).mul_left ((hh x).pow_left 2)
  have ls : star L = L := by
    dsimp [L]
    rw [star_mul, star_pow, star_pow, hsf, hsh, ((hf H).pow_pow 2 2).symm.eq]
  have lr : Function.Injective (L * ·) := by
    intro x y he
    simp only [L, pow_two, mul_assoc] at he
    exact rh (rh (rf (rf he)))
  have hcomm : A*B-B*A = L * (C*D-D*C) := by
    rw [ha, hb]
    simp only [add_mul, mul_add, mul_sub]
    have h₁ : H^2 * C * (F^2 * D) = L * (C*D) := by
      rw [((hf C).pow_left 2).symm.mul_mul_mul_comm,
        ((hf H).pow_pow 2 2).symm.eq]
    have h₂ : F^2 * D * (H^2 * C) = L * (D*C) :=
      ((hh D).pow_left 2).symm.mul_mul_mul_comm _ _
    rw [h₁, h₂, (hf H).eq, (hf (F^2*D)).eq, (hh (H^2*C)).eq]
    abel
  have hp : B*A*(star A * star B) = L := by
    rw [mul_assoc B, ← mul_assoc A, na', ← mul_assoc, ← ((hf B).pow_left 2).eq,
      mul_assoc, nb']
  have he : L*U = (A*B)*(star A * star B) := by
    dsimp [U]
    rw [mul_add, mul_one, ← mul_assoc L, ← hcomm, sub_mul, hp]
    abel
  have hnorm : star (L*U) * (L*U) = L*L := by
    rw [he, mul_norm L L _ _ lc]
    · exact mul_norm _ _ _ _ (fun r => (hf r).pow_left 2) na nb
    · exact mul_norm _ _ _ _ (fun r => (hf r).pow_left 2)
        (by simpa only [star_star] using na') (by simpa only [star_star] using nb')
  apply lr
  apply lr
  rw [star_mul, ls, ← (lc (star U)).eq] at hnorm
  simpa only [mul_one, mul_assoc, (lc (star U)).symm.left_comm U] using hnorm

end

-- Affine coordinates for the Promislow group: the two bits give the signs
-- of the linear part and also determine the translation parities.
structure P where
  x : ℤ
  y : ℤ
  z : ℤ
  s : Bool
  t : Bool
  deriving DecidableEq, Ord

def trans (x y z : ℤ) : P := ⟨x,y,z,false,false⟩
def o : P := trans 0 0 0
def bit (b : Bool) : ℤ := if b then 1 else 0

def coord (x y : ℤ) (u v h : Bool) : ℤ :=
  x + (if h then -y else y) + (if v then bit u - bit h else 0)

def pmul (p q : P) : P :=
  ⟨coord p.x q.x p.s q.s p.t,
   coord p.y q.y (xor p.s p.t) (xor q.s q.t) p.s,
   coord p.z q.z p.t q.t (xor p.s p.t), xor p.s q.s, xor p.t q.t⟩

def ci (x : ℤ) (u h : Bool) : ℤ := if h then x else -x - bit u

def pinv (p : P) : P :=
  ⟨ci p.x p.s p.t, ci p.y (xor p.s p.t) p.s, ci p.z p.t (xor p.s p.t), p.s, p.t⟩

lemma pmul_assoc (p q r : P) : pmul (pmul p q) r = pmul p (pmul q r) := by
  rcases p with ⟨x,y,z,s,t⟩
  rcases q with ⟨a,b,c,u,v⟩
  rcases r with ⟨d,e,f,i,j⟩
  cases s <;> cases t <;> cases u <;> cases v <;> cases i <;> cases j <;>
    simp [pmul, coord, bit, P.mk.injEq] <;> omega

instance : Group P where
  mul := pmul
  one := o
  inv := pinv
  mul_assoc := pmul_assoc
  one_mul := by
    rintro ⟨x,y,z,s,t⟩
    change pmul (trans 0 0 0) _ = _
    cases s <;> cases t <;> simp [pmul, coord, trans, bit]
  mul_one := by
    rintro ⟨x,y,z,s,t⟩
    change pmul _ (trans 0 0 0) = _
    cases s <;> cases t <;> simp [pmul, coord, trans]
  inv_mul_cancel := by
    rintro ⟨x,y,z,s,t⟩
    change pmul (pinv _) _ = trans 0 0 0
    cases s <;> cases t <;> simp [pmul, coord, pinv, ci, trans, bit, P.mk.injEq] <;> omega

lemma trans_mul (x y z a b c : ℤ) : trans x y z * trans a b c = trans (x+a) (y+b) (z+c) := by
  change pmul _ _ = _
  simp [pmul, trans, coord]

lemma trans_pow (x y z : ℤ) (n : ℕ) :
    trans x y z ^ n = trans (n*x) (n*y) (n*z) := by
  induction n with
  | zero => simp; rfl
  | succ n ih => rw [pow_succ, ih, trans_mul]; simp [Nat.cast_succ, add_mul]

lemma trans_free (x y z : ℤ) (h : IsOfFinOrder (trans x y z)) : trans x y z = 1 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [trans_pow] at he
  change trans _ _ _ = trans 0 0 0 at he
  simp [trans, P.mk.injEq, mul_eq_zero, hn.ne'] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

lemma pfree (p : P) (h : IsOfFinOrder p) : p = 1 := by
  have h₂ : IsOfFinOrder (p * p) := by simpa [pow_two] using (h.pow (n := 2))
  rcases p with ⟨x,y,z,s,t⟩
  cases s <;> cases t
  · exact trans_free _ _ _ h
  all_goals
    change IsOfFinOrder (pmul _ _) at h₂
    simp [pmul, coord, bit] at h₂
    have hh := trans_free _ _ _ h₂
    change trans _ _ _ = trans 0 0 0 at hh
    simp [trans, P.mk.injEq] at hh
    omega

abbrev R := MonoidAlgebra (ZMod 2) P

noncomputable def sing (g : P) : R := MonoidAlgebra.single g 1

lemma sing_one : sing o = 1 := rfl

lemma sing_mul (a b : P) : sing a * sing b = sing (a*b) := by
  simp [sing, MonoidAlgebra.single_mul_single]

private noncomputable def unsignedInversion {K : Type*} {G : Type*} [Field K] [Group G] :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
  (Finsupp.linearCombination K (fun g : G => MonoidAlgebra.single g⁻¹ (1 : K))).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

private lemma bar_one {K : Type*} {G : Type*} [Field K] [Group G] (x : MonoidAlgebra K G) :
    OMA.S_mo_79702.bar (1 : G →* ℤˣ) x = unsignedInversion x := by
  classical
  simp [OMA.S_mo_79702.bar, unsignedInversion, Finsupp.linearCombination_apply, Finsupp.sum]

noncomputable def skew : R →ₗ[ZMod 2] R :=
  unsignedInversion

lemma skew_sing (p : P) : skew (sing p) = sing p⁻¹ := by
  simp [skew, sing, unsignedInversion]

lemma skew_mul (v w : R) : skew (v*w) = skew w * skew v := by
  induction v using MonoidAlgebra.induction_on with
  | add v₁ v₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
  | smul r v h => simp [h]
  | of p =>
    change skew (sing p*w) = skew w * skew (sing p)
    induction w using MonoidAlgebra.induction_on with
    | add v₁ v₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
    | smul r v h => simp [h]
    | of q =>
      change skew (sing p * sing q) = skew (sing q) * skew (sing p)
      simp [sing_mul, skew_sing, mul_inv_rev]

lemma skew_skew (v : R) : skew (skew v) = v := by
  induction v using MonoidAlgebra.induction_on with
  | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
  | smul r v h => simp [h]
  | of p =>
    change skew (skew (sing p)) = sing p
    simp [skew_sing]

noncomputable instance : StarRing R where
  star := skew
  star_involutive := skew_skew
  star_mul := skew_mul
  star_add := map_add skew

noncomputable def flank (g : P) : R := sing g⁻¹ + 1 + sing g

lemma flank_reg (g : P) (φ : P → ℤ) (hg : ∀ p, φ (g*p) = φ p + 1) :
    Function.Injective (flank g * ·) := by
  intro u v he
  apply sub_eq_zero.mp
  let f := u - v
  have hf : flank g * f = 0 := by simpa only [f, mul_sub] using sub_eq_zero.mpr he
  change f = 0
  by_contra h
  have hex : f.coeff.support.Nonempty := by
    by_contra hne
    apply h
    apply MonoidAlgebra.coeff_injective
    simpa using (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image _ φ hex
  have hz (q : P) (hq : φ p < φ q) : f.coeff q = 0 := by
    by_contra hq'
    exact (not_lt_of_ge (hm q (Finsupp.mem_support_iff.mpr hq'))) hq
  have hz₁ := hz (g*p) (by rw [hg]; omega)
  have hz₂ := hz (g*(g*p)) (by rw [hg, hg]; omega)
  have h' := congrArg (fun r : R => r.coeff (g*p)) hf
  simp [flank, sing, add_mul, hz₁, hz₂] at h'
  exact (Finsupp.mem_support_iff.mp hp) h'

noncomputable def ev : List P → R
  | [] => 0
  | a :: l => sing a + ev l

lemma ev_append (l m : List P) : ev (l ++ m) = ev l + ev m := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [ev, ih, add_assoc]

lemma ev_map_mul (p : P) (l : List P) : ev (l.map (pmul p)) = sing p * ev l := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [ev, ih, mul_add, sing_mul]; rfl

def lm (l m : List P) : List P := l.flatMap fun a => m.map (pmul a)

lemma ev_mul (l m : List P) : ev (lm l m) = ev l * ev m := by
  induction l with
  | nil => simp [lm, ev]
  | cons a l ih =>
    change ev (m.map (pmul a) ++ lm l m) = (sing a + ev l) * ev m
    rw [ev_append, ev_map_mul, ih, add_mul]

lemma ev_two (p : P) : sing p + sing p = 0 := by
  unfold sing
  rw [← MonoidAlgebra.single_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h]

lemma ev_dbl (l : List P) : ev l + ev l = 0 := by
  induction l with
  | nil => simp [ev]
  | cons a l ih =>
    simp only [ev]
    rw [show (sing a + ev l) + (sing a + ev l) = (sing a + sing a) + (ev l + ev l) by ac_rfl,
      ev_two, ih, zero_add]

lemma ev_star (l : List P) : star (ev l) = ev (l.map pinv) := by
  change skew (ev l) = _
  induction l with
  | nil => simp [ev]
  | cons a l ih =>
    simp only [ev, List.map_cons, map_add, skew_sing, ih]
    rfl

-- A merge cancels two equal terms in characteristic two.
def mg : ℕ → List P → List P → List P
  | 0, l, m => l ++ m
  | _+1, [], m => m
  | _+1, a::l, [] => a::l
  | n+1, a::l, b::m =>
      if a = b then mg n l m else
      if compare a b == .lt then a :: mg n l (b::m) else b :: mg n (a::l) m

lemma ev_mg (n : ℕ) (l m : List P) : ev (mg n l m) = ev l + ev m := by
  induction n generalizing l m with
  | zero => exact ev_append l m
  | succ n ih =>
    cases l with
    | nil => simp [mg, ev]
    | cons a l =>
      cases m with
      | nil => simp [mg, ev]
      | cons b m =>
        simp only [mg]
        split
        · next h =>
          subst b
          rw [ih]
          simp only [ev]
          calc
            ev l + ev m = (sing a + sing a) + (ev l + ev m) := by rw [ev_two, zero_add]
            _ = _ := by ac_rfl
        · split <;> simp only [ev, ih] <;> ac_rfl

def cs : ℕ → List P → List P
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::l =>
    let m := a::b::l
    let k := m.length / 2
    mg m.length (cs n (m.take k)) (cs n (m.drop k))

lemma ev_cs (n : ℕ) (l : List P) : ev (cs n l) = ev l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      cases l with
      | nil => rfl
      | cons b l =>
        simp only [cs, ev_mg, ih, ← ev_append, List.take_append_drop]

def clean (l : List P) : List P := cs 20 l

lemma ev_clean (l : List P) : ev (clean l) = ev l := ev_cs _ _

lemma calc_eq (l m : List P) (h : clean l = clean m) : ev l = ev m := by
  rw [← ev_clean l, ← ev_clean m, h]

def a : P := ⟨0,0,0,true,false⟩
def b : P := ⟨0,0,0,false,true⟩
def X (n : ℤ) : P := trans n 0 0
def Y (n : ℤ) : P := trans 0 n 0

def xf : List P := [X (-1), o, X 1]
def yf : List P := [Y (-1), o, Y 1]
def leftD : List P := lm [Y 4, Y 2] [o,a,pmul (X (-1)) a]
def rightD : List P := lm [X 4, X 2] [o,b,pmul (Y (-1)) b]
def leftI : List P := [X (-1), X 1, Y (-6)] ++ lm [Y 6, o] [a, pmul (X (-1)) a]
def rightI : List P := [Y (-1), Y 1, X (-6)] ++ lm [X 6, o] [b, pmul (Y (-1)) b]

lemma flankX : ev xf = flank (X 1) := by
  simp [xf, flank, ev, sing_one, add_assoc, show (X 1)⁻¹ = X (-1) by decide]

lemma flankY : ev yf = flank (Y 1) := by
  simp [yf, flank, ev, sing_one, add_assoc, show (Y 1)⁻¹ = Y (-1) by decide]

lemma x_comm (n : ℤ) (p : P) : X n * p = p * X (if p.t then -n else n) := by
  rcases p with ⟨x,y,z,s,t⟩
  change pmul _ _ = pmul _ _
  cases s <;> cases t <;> simp [X, pmul, coord, trans, P.mk.injEq] <;> omega

lemma y_comm (n : ℤ) (p : P) : Y n * p = p * Y (if p.s then -n else n) := by
  rcases p with ⟨x,y,z,s,t⟩
  change pmul _ _ = pmul _ _
  cases s <;> cases t <;> simp [Y, pmul, coord, trans, P.mk.injEq] <;> omega

lemma x_central (r : R) : Commute (ev xf) r := by
  change ev xf * r = r * ev xf
  induction r using MonoidAlgebra.induction_on with
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul c a ha => simp [ha]
  | of p =>
    change ev xf * sing p = sing p * ev xf
    simp only [flankX, flank, show (X 1)⁻¹ = X (-1) by decide, add_mul, mul_add,
      sing_mul, one_mul, mul_one, x_comm]
    cases p.t <;> simp
    all_goals abel

lemma y_central (r : R) : Commute (ev yf) r := by
  change ev yf * r = r * ev yf
  induction r using MonoidAlgebra.induction_on with
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]
  | smul c a ha => simp [ha]
  | of p =>
    change ev yf * sing p = sing p * ev yf
    simp only [flankY, flank, show (Y 1)⁻¹ = Y (-1) by decide, add_mul, mul_add,
      sing_mul, one_mul, mul_one, y_comm]
    cases p.s <;> simp
    all_goals abel

lemma x_reg : Function.Injective (ev xf * ·) := by
  rw [flankX]
  apply flank_reg _ P.x
  intro p
  change (pmul (X 1) p).x = _
  simp [pmul, X, trans, coord, bit, add_comm]

lemma y_reg : Function.Injective (ev yf * ·) := by
  rw [flankY]
  apply flank_reg _ P.y
  intro p
  change (pmul (Y 1) p).y = _
  simp [pmul, Y, trans, coord, bit, add_comm]

lemma x_star : star (ev xf) = ev xf := by
  rw [ev_star]
  exact calc_eq _ _ (by decide)

lemma y_star : star (ev yf) = ev yf := by
  rw [ev_star]
  exact calc_eq _ _ (by decide)

lemma x_expand : star (ev leftI) = ev xf + (ev yf)^2 * ev leftD := by
  simpa only [ev_star, ev_append, ev_mul, pow_two] using
    (calc_eq (leftI.map pinv) (xf ++ lm (lm yf yf) leftD) (by decide))

lemma y_expand : star (ev rightI) = ev yf + (ev xf)^2 * ev rightD := by
  simpa only [ev_star, ev_append, ev_mul, pow_two] using
    (calc_eq (rightI.map pinv) (yf ++ lm (lm xf xf) rightD) (by decide))

lemma x_norm : ev leftI * star (ev leftI) = (ev xf)^2 := by
  simpa only [ev_star, ev_mul, pow_two] using
    (calc_eq (lm leftI (leftI.map pinv)) (lm xf xf) (by decide))

lemma x_norm' : star (ev leftI) * ev leftI = (ev xf)^2 := by
  simpa only [ev_star, ev_mul, pow_two] using
    (calc_eq (lm (leftI.map pinv) leftI) (lm xf xf) (by decide))

lemma y_norm : ev rightI * star (ev rightI) = (ev yf)^2 := by
  simpa only [ev_star, ev_mul, pow_two] using
    (calc_eq (lm rightI (rightI.map pinv)) (lm yf yf) (by decide))

lemma y_norm' : star (ev rightI) * ev rightI = (ev yf)^2 := by
  simpa only [ev_star, ev_mul, pow_two] using
    (calc_eq (lm (rightI.map pinv) rightI) (lm yf yf) (by decide))

def witness : List P := clean (o :: lm (clean (lm leftD rightD ++ lm rightD leftD)) (clean (lm leftI rightI)))

lemma cert_norm : skew (ev witness) * ev witness = 1 := by
  have negD : -(ev rightD * ev leftD) = ev rightD * ev leftD := by
    rw [← ev_mul]
    exact neg_eq_iff_add_eq_zero.mpr (ev_dbl _)
  have h := clear_comm (ev xf) (ev yf) (ev leftD) (ev rightD) (star (ev leftI)) (star (ev rightI))
    x_central y_central x_star y_star x_reg y_reg x_expand y_expand
    (by simpa only [star_star] using x_norm) (by simpa only [star_star] using x_norm')
    (by simpa only [star_star] using y_norm) (by simpa only [star_star] using y_norm')
  change star (ev witness) * ev witness = 1
  have he : ev witness = 1 + (ev leftD * ev rightD + ev rightD * ev leftD) * (ev leftI * ev rightI) := by
    simp only [witness, ev_clean, ev, ev_mul, ev_append, sing_one]
  simpa only [he, star_star, sub_eq_add_neg, negD] using h

def parity (p : P) : List P → ZMod 2
  | [] => 0
  | a :: l => (if a = p then 1 else 0) + parity p l

lemma eval_coeff (l : List P) (p : P) : (ev l).coeff p = parity p l := by
  induction l with
  | nil => simp [ev, parity]
  | cons a l ih =>
    simp only [ev, parity, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, sing,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]

def g₀ : P := witness.headD o
def g₁ : P := (witness.drop 1).headD o

set_option maxRecDepth 26000 in
set_option maxHeartbeats 2000000 in
lemma coeffCert : parity g₀ witness = 1 ∧ parity g₁ witness = 1 ∧ g₀ ≠ g₁ := by
  decide

lemma cert_nontriv (g : P) (c : ZMod 2) : ev witness ≠ MonoidAlgebra.single g c := by
  intro h
  obtain ⟨h₀,h₁,hd⟩ := coeffCert
  have hn (p : P) (hp : parity p witness = 1) : g = p := by
    by_contra hh
    have he := congrArg (fun f : R => f.coeff p) h
    change (ev witness).coeff p = (MonoidAlgebra.single g c).coeff p at he
    rw [eval_coeff, hp, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hh] at he
    exact one_ne_zero he
  exact hd ((hn _ h₀).symm.trans (hn _ h₁))

universe u v

abbrev K := ULift.{u} (ZMod 2)

def ge : P ≃* ULift.{v} P where
  toEquiv := Equiv.ulift.symm
  map_mul' _ _ := rfl

noncomputable def upR : R ≃+* MonoidAlgebra K.{u} (ULift.{v} P) :=
  (MonoidAlgebra.mapRingEquiv P ULift.ringEquiv.symm).trans
    (MonoidAlgebra.mapDomainRingEquiv _ ge)

lemma upR_single (g : P) (c : ZMod 2) :
    upR.{u,v} (MonoidAlgebra.single g c) = MonoidAlgebra.single (ULift.up g) (ULift.up c) := by
  simp [upR]; rfl

noncomputable def upInv : MonoidAlgebra K.{u} (ULift.{v} P) →ₗ[K.{u}] MonoidAlgebra K.{u} (ULift.{v} P) :=
  unsignedInversion

lemma upInv_single (p : ULift.{v} P) :
    upInv.{u,v} (MonoidAlgebra.single p 1) = MonoidAlgebra.single p⁻¹ 1 := by
  simp [upInv, unsignedInversion]

lemma lift_free (p : ULift.{v} P) (hp : IsOfFinOrder p) : p = 1 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hp
  apply ge.symm.injective
  rw [map_one]
  apply pfree
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg ge.symm he⟩

lemma upInv_comm (l : List P) : upInv.{u,v} (upR.{u,v} (ev l)) = upR.{u,v} (skew (ev l)) := by
  induction l with
  | nil => simp [ev]
  | cons g l ih =>
    have hd : skew (MonoidAlgebra.single g 1) = MonoidAlgebra.single g⁻¹ 1 := skew_sing g
    simp only [ev, map_add, sing, hd, upR_single, ih]
    rw [show (ULift.up (1 : ZMod 2) : K.{u}) = 1 by rfl, upInv_single]
    rfl

lemma lift_norm : upInv.{u,v} (upR.{u,v} (ev witness)) * upR.{u,v} (ev witness) = 1 := by
  rw [upInv_comm, ← map_mul, cert_norm, map_one]

end UnitWork

open UnitWork in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79702.main) := by
  intro h
  have hn : OMA.S_mo_79702.bar (1 : ULift P →* ℤˣ) (upR (ev witness)) * upR (ev witness) = 1 := by
    rw [bar_one]
    exact lift_norm
  obtain ⟨c, ⟨g⟩, hc⟩ := h _ _ (fun p hne hp => hne (lift_free p hp)) 1 _ hn
  apply cert_nontriv g (c : K).down
  apply upR.injective
  rw [upR_single]
  exact hc
