import OMAStatements.S_mo_127288
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic

/- Crux. For every ring R : Type u, every D : BigradedDGA R, every
m : ℤ and q : ℕ, and every z : R with z ∈ D.part m q and D.d z = 0,
there is an additive square-zero extension R ⊕ B with a bigraded differential,
and its canonical inclusion ι : R →+* R ⊕ B commutes with the differential
and preserves every bidegree. There is a t of bidegree (m, q + 1) with
d t = ι z. For every n : ℤ, i : ℕ, and x : R ⊕ B homogeneous of
bidegree (n, i), if i ≤ q then the B-coordinate of x is zero.
For even q use B = R shifted by (m, q + 1). For odd q use B = zR
shifted by (0, 1), with the differential on the first coordinate induced
by the inclusion zR → R. -/

noncomputable section
open OMA.S_mo_127288
open scoped BigOperators
universe u

private def sgn (n : ℕ) : ℤ := (-1) ^ n

private lemma sgn_add (a b : ℕ) : sgn (a + b) = sgn a * sgn b := pow_add ..
private lemma sgn_sq (a : ℕ) : sgn a * sgn a = 1 := by
  rw [← sgn_add, show a+a=2*a by omega, sgn, pow_mul]
  norm_num
private lemma sgn_even {a : ℕ} (h : Even a) : sgn a = 1 := by
  obtain ⟨b, rfl⟩ := h
  rw [sgn_add, sgn_sq]
private lemma sgn_odd {a : ℕ} (h : Odd a) : sgn a = -1 := by
  obtain ⟨b, rfl⟩ := h
  rw [sgn_add, sgn_even ⟨b, by omega⟩]
  rfl

section DGA
variable {R : Type u} [Ring R] (D : BigradedDGA R)

private lemma hom_ind {P : R → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (hom : ∀ m p x, x ∈ D.part m p → P x) (x : R) : P x := by
  obtain ⟨s, e⟩ := D.sum_proj x
  rw [e]
  exact Finset.sum_induction _ _ add zero fun i _ => hom _ _ _ (D.proj_mem ..)

private def parity (x : R) : R :=
  ((D.sum_proj x).choose).sum fun mp => sgn mp.2 • D.proj mp.1 mp.2 x

private lemma parity_proj (m : ℤ) (p : ℕ) (x : R) :
    D.proj m p (parity D x) = sgn p • D.proj m p x := by
  classical
  unfold parity
  simp only [map_sum, map_zsmul, D.proj_of_mem (D.proj_mem ..)]
  rw [show (∑ mp ∈ (D.sum_proj x).choose,
       sgn mp.2 • (if m = mp.1 ∧ p = mp.2 then D.proj mp.1 mp.2 x else 0)) =
       ∑ mp ∈ (D.sum_proj x).choose,
       sgn p • (if m = mp.1 ∧ p = mp.2 then D.proj mp.1 mp.2 x else 0) by
    apply Finset.sum_congr rfl
    intro mp _
    split <;> simp_all]
  rw [← Finset.smul_sum]
  congr 1
  conv_lhs => arg 2; ext mp; rw [← D.proj_of_mem (D.proj_mem mp.1 mp.2 x)]
  rw [← map_sum, ← (D.sum_proj x).choose_spec]

private lemma proj_inj {x y : R} (h : ∀ m p, D.proj m p x = D.proj m p y) : x = y := by
  have hz : ∀ m p, D.proj m p (x-y) = 0 := by intro m p; simp [h]
  obtain ⟨s, hs⟩ := D.sum_proj (x-y)
  exact sub_eq_zero.mp (by simpa only [hz, Finset.sum_const_zero] using hs)

private lemma parity_hom {m : ℤ} {p : ℕ} {x : R} (hx : x ∈ D.part m p) :
    parity D x = sgn p • x := by
  classical
  apply proj_inj D
  intro n q
  rw [parity_proj, map_zsmul, D.proj_of_mem hx]
  split <;> simp_all

private def parityAdd : R →+ R where
  toFun := parity D
  map_zero' := by apply proj_inj D; simp [parity_proj]
  map_add' x y := by
    apply proj_inj D
    intro m p
    simp [parity_proj, smul_add]

private lemma parity_mul (x y : R) :
    parityAdd D (x * y) = parityAdd D x * parityAdd D y := by
  apply hom_ind D (P := fun x => ∀ y, parityAdd D (x*y) = parityAdd D x * parityAdd D y)
    (by simp) (by intro x y hx hy z; simp [add_mul, hx,hy]) _ x y
  intro m p a ha b
  apply hom_ind D (P := fun b => parityAdd D (a*b) = parityAdd D a * parityAdd D b)
    (by simp) (by intro x y hx hy; simp [mul_add,hx,hy]) _ b
  intro n q b hb
  change parity D (a*b) = parity D a * parity D b
  rw [parity_hom D (D.mul_mem ha hb), parity_hom D ha, parity_hom D hb, sgn_add,
    smul_mul_assoc, mul_smul_comm, smul_smul]

private def parityRing : R →+* R where
  __ := parityAdd D
  map_one' := by change parity D 1 = 1; rw [parity_hom D D.one_mem]; simp [sgn]
  map_mul' := parity_mul D

private lemma parity_d (x : R) : D.d (parityAdd D x) = -parityAdd D (D.d x) := by
  apply hom_ind D (P := fun x => D.d (parityAdd D x) = -parityAdd D (D.d x))
    (by simp) (by intro x y hx hy; simp [hx,hy,add_comm]) _ x
  intro m p x hx
  change D.d (parity D x) = -parity D (D.d x)
  cases p with
  | zero => rw [parity_hom D hx, show sgn 0 = 1 by rfl, one_zsmul, D.d_zero_deg hx]
            change 0 = -(parityAdd D) 0
            simp
  | succ p => rw [parity_hom D hx, parity_hom D (D.d_mem hx), map_zsmul]
              simp [sgn, pow_succ]
end DGA


section SquareZero
variable {R : Type u} [Ring R]

private def Sq (σ : R →+* R) := R × R
private instance (σ : R →+* R) : AddCommGroup (Sq σ) :=
  inferInstanceAs (AddCommGroup (R × R))
private def pair {σ : R →+* R} (a b : R) : Sq σ := (a,b)
private def left {σ : R →+* R} (x : Sq σ) : R := (show R × R from x).1
private def right {σ : R →+* R} (x : Sq σ) : R := (show R × R from x).2
private lemma pair_eta {σ : R →+* R} (x : Sq σ) : pair (left x) (right x) = x := rfl
private lemma pair_eq {σ : R →+* R} {x y : Sq σ} (h : left x = left y)
    (k : right x = right y) : x = y := Prod.ext h k

private instance (σ : R →+* R) : Ring (Sq σ) where
  __ := (inferInstance : AddCommGroup (Sq σ))
  one := pair 1 0
  mul x y := pair (left x * left y) (σ (left x) * right y + right x * left y)
  natCast n := pair n 0
  intCast n := pair n 0
  natCast_zero := pair_eq (Nat.cast_zero : (↑(0 : ℕ) : R) = 0) rfl
  natCast_succ n := pair_eq (Nat.cast_succ n : (↑(n+1) : R) = _) (by change (0:R) = 0+0; simp)
  intCast_ofNat n := pair_eq (Int.cast_natCast n : (↑(n : ℤ) : R) = _) rfl
  intCast_negSucc n := pair_eq (Int.cast_negSucc n : (↑(Int.negSucc n) : R) = _) (by change (0:R) = -0; simp)
  one_mul x := pair_eq (one_mul _) (by change σ 1 * right x + 0 * left x = _; simp)
  mul_one x := pair_eq (mul_one _) (by change σ (left x) * 0 + right x * 1 = _; simp)
  zero_mul x := pair_eq (zero_mul _) (by change σ 0 * right x + 0 * left x = 0; simp)
  mul_zero x := pair_eq (mul_zero _) (by change σ (left x) * 0 + right x * 0 = 0; simp)
  mul_assoc x y z := pair_eq (mul_assoc ..) (by
    change σ (left x * left y) * right z + (σ (left x) * right y + right x * left y) * left z =
      σ (left x) * (σ (left y) * right z + right y * left z) + right x * (left y * left z)
    simp only [map_mul, add_mul, mul_add, mul_assoc, add_assoc])
  left_distrib x y z := pair_eq (mul_add ..) (by
    change σ (left x) * (right y + right z) + right x * (left y + left z) =
      σ (left x) * right y + right x * left y + (σ (left x) * right z + right x * left z)
    rw [mul_add, mul_add]
    abel)
  right_distrib x y z := pair_eq (add_mul ..) (by
    change σ (left x + left y) * right z + (right x + right y) * left z =
      σ (left x) * right z + right x * left z + (σ (left y) * right z + right y * left z)
    rw [map_add, add_mul, add_mul]
    abel)

private lemma left_mul {σ : R →+* R} (x y : Sq σ) : left (x*y) = left x*left y := rfl
private lemma right_mul {σ : R →+* R} (x y : Sq σ) :
    right (x*y) = σ (left x) * right y + right x*left y := rfl

private def sqLeft (σ : R →+* R) : Sq σ →+ R where
  toFun := left
  map_zero' := rfl
  map_add' _ _ := rfl
private def sqRight (σ : R →+* R) : Sq σ →+ R where
  toFun := right
  map_zero' := rfl
  map_add' _ _ := rfl

private def sqSubring (σ : R →+* R) (B : AddSubgroup R)
    (bl : ∀ x b, b ∈ B → x*b ∈ B) (br : ∀ b x, b ∈ B → b*x ∈ B) :
    Subring (Sq σ) where
  carrier := {x | right x ∈ B}
  one_mem' := B.zero_mem
  zero_mem' := B.zero_mem
  add_mem' ha hb := B.add_mem ha hb
  neg_mem' ha := B.neg_mem ha
  mul_mem' ha hb := B.add_mem (bl _ _ hb) (br _ _ ha)

private lemma parity_invol (D : BigradedDGA R) (x : R) :
    parityRing D (parityRing D x) = x := by
  apply proj_inj D
  intro m p
  change D.proj m p (parity D (parity D x)) = _
  rw [parity_proj, parity_proj, smul_smul, sgn_sq, one_zsmul]

private lemma full_leibniz (D : BigradedDGA R) (x y : R) :
    D.d (x*y) = D.d x*y + parityRing D x * D.d y := by
  apply hom_ind D (P := fun x => D.d (x*y) = D.d x*y + parityRing D x * D.d y)
    (by simp) (by intro a b ha hb; simp only [add_mul, map_add, ha, hb]; abel) _ x
  intro m p a ha
  rw [D.d_mul y ha]
  change _ = D.d a*y + parity D a * D.d y
  rw [parity_hom D ha, smul_mul_assoc, sgn]

private lemma parity_mul_hom (D : BigradedDGA R) {a : R} {m p : _} (ha : a ∈ D.part m p) :
    parityRing D a = sgn p • a := parity_hom D ha

private lemma sign_comm (D : BigradedDGA R) {a b : R} {m p n q : _}
    (ha : a ∈ D.part m p) (hb : b ∈ D.part n q) :
    a*b = sgn (p*q) • (b*a) := D.mul_comm_graded ha hb

private lemma proj_outside (D : BigradedDGA R) {x : R} {s : Finset (ℤ × ℕ)}
    (hs : x = ∑ mp ∈ s, D.proj mp.1 mp.2 x) {mp : ℤ × ℕ} (hn : mp ∉ s) :
    D.proj mp.1 mp.2 x = 0 := by
  nth_rw 1 [hs]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [D.proj_of_mem (D.proj_mem a.1 a.2 x), if_neg]
  exact fun h => hn (Prod.ext h.1 h.2 ▸ ha)

private def shPart (D : BigradedDGA R) (h : ℤ) (r : ℕ) (m : ℤ) (p : ℕ) : AddSubgroup R :=
  if r ≤ p then D.part (m-h) (p-r) else ⊥

private def shProj (D : BigradedDGA R) (h : ℤ) (r : ℕ) (m : ℤ) (p : ℕ) : R →+ R :=
  if r ≤ p then D.proj (m-h) (p-r) else 0

private lemma sh_proj_mem (D : BigradedDGA R) (h : ℤ) (r : ℕ) (m : ℤ) (p : ℕ) (x : R) :
    shProj D h r m p x ∈ shPart D h r m p := by
  by_cases hr : r ≤ p
  · simpa [shProj, shPart, hr] using D.proj_mem (m-h) (p-r) x
  · simp [shProj, shPart, hr]

private lemma sh_proj_of_mem (D : BigradedDGA R) (h : ℤ) (r : ℕ) {m p n q : _} {x : R}
    (hx : x ∈ shPart D h r m p) :
    shProj D h r n q x = if n = m ∧ q = p then x else 0 := by
  by_cases hp : r ≤ p
  · have hx' : x ∈ D.part (m-h) (p-r) := by simpa [shPart,hp] using hx
    by_cases hq : r ≤ q
    · have he : (n-h = m-h ∧ q-r = p-r) ↔ (n = m ∧ q = p) := by omega
      rw [shProj, if_pos hq]
      rw [D.proj_of_mem hx']
      by_cases hh : n = m ∧ q = p
      · rw [if_pos (he.mpr hh), if_pos hh]
      · rw [if_neg (fun h => hh (he.mp h)), if_neg hh]
    · have hn : q ≠ p := by omega
      simp [shProj,hq,hn]
  · have hx' : x = 0 := by simpa [shPart,hp] using hx
    simp [hx']

private def shIndex (h : ℤ) (r : ℕ) : (ℤ × ℕ) ↪ (ℤ × ℕ) where
  toFun a := (a.1+h,a.2+r)
  inj' := by intro a b hh; apply Prod.ext
             · have := congrArg Prod.fst hh; dsimp at this; omega
             · have := congrArg Prod.snd hh; dsimp at this; omega

private lemma sh_idx (D : BigradedDGA R) (h : ℤ) (r : ℕ) (a : ℤ × ℕ) :
    shProj D h r (shIndex h r a).1 (shIndex h r a).2 = D.proj a.1 a.2 := by
  change (if r ≤ a.2+r then D.proj (a.1+h-h) (a.2+r-r) else 0) = _
  simp

private lemma sh_sum (D : BigradedDGA R) (h : ℤ) (r : ℕ) (x : R) :
    ∃ s : Finset (ℤ × ℕ), x = ∑ mp ∈ s, shProj D h r mp.1 mp.2 x := by
  obtain ⟨s, e⟩ := D.sum_proj x
  exact ⟨s.map (shIndex h r), by rw [Finset.sum_map]; simpa only [sh_idx] using e⟩


private lemma sh_parts (D : BigradedDGA R) {h : ℤ} {r : ℕ} {m p : _} {b : R}
    (hb : b ∈ shPart D h r m p) :
    b = 0 ∨ ∃ j, p = j+r ∧ b ∈ D.part (m-h) j := by
  by_cases hp : r ≤ p
  · exact Or.inr ⟨p-r, by omega, by simpa [shPart,hp] using hb⟩
  · exact Or.inl (by simpa [shPart,hp] using hb)

private lemma sh_of (D : BigradedDGA R) {h : ℤ} {r : ℕ} {m : ℤ} {j : ℕ} {b : R}
    (hb : b ∈ D.part (m-h) j) : b ∈ shPart D h r m (j+r) := by
  simpa [shPart] using hb

private lemma sign_mul_odd (p : ℕ) {r : ℕ} (hr : Odd r) : sgn (p*r) = sgn p := by
  rw [Nat.mul_comm, sgn, pow_mul, ← sgn, sgn_odd hr, sgn]

private lemma sh_sign (D : BigradedDGA R) {h : ℤ} {r : ℕ} (hr : Odd r)
    {m p : _} {b : R} (hb : b ∈ shPart D h r m p) :
    parityRing D b = -(sgn p • b) := by
  rcases sh_parts D hb with rfl | ⟨j,rfl,hbj⟩
  · simp
  · rw [parity_mul_hom D hbj,sgn_add,sgn_odd hr,mul_neg_one,neg_zsmul,neg_neg]

private lemma sh_cross (D : BigradedDGA R) {h : ℤ} {r : ℕ} (hr : Odd r)
    {m p n q : _} {a b : R} (ha : a ∈ D.part m p) (hb : b ∈ shPart D h r n q) :
    parityRing D a * b = sgn (p*q) • (b*a) := by
  rcases sh_parts D hb with rfl | ⟨j,rfl,hbj⟩
  · simp
  · rw [parity_mul_hom D ha, smul_mul_assoc, sign_comm D ha hbj, smul_smul,
      Nat.mul_add,sgn_add,sign_mul_odd p hr,mul_comm (sgn p)]

private lemma sh_prod_left (D : BigradedDGA R) {h : ℤ} {r : ℕ}
    {m p n q : _} {a b : R} (ha : a ∈ D.part m p) (hb : b ∈ shPart D h r n q) :
    a*b ∈ shPart D h r (m+n) (p+q) := by
  rcases sh_parts D hb with rfl | ⟨j,rfl,hbj⟩
  · simp
  · rw [← Nat.add_assoc]
    apply sh_of D
    convert D.mul_mem ha hbj using 2 <;> omega

private lemma sh_prod_right (D : BigradedDGA R) {h : ℤ} {r : ℕ} (hr : Odd r)
    {m p n q : _} {a b : R} (ha : a ∈ shPart D h r m p) (hb : b ∈ D.part n q) :
    a*b ∈ shPart D h r (m+n) (p+q) := by
  rcases sh_parts D ha with rfl | ⟨j,rfl,haj⟩
  · simp
  · rw [show j+r+q = (j+q)+r by omega]
    apply sh_of D
    convert D.mul_mem haj hb using 2 <;> omega

private lemma sh_d_mem (D : BigradedDGA R) {h : ℤ} {r : ℕ}
    {m p : _} {b : R} (hb : b ∈ shPart D h r m p) :
    D.d b ∈ shPart D h r m (p-1) := by
  rcases sh_parts D hb with rfl | ⟨j,rfl,hbj⟩
  · simp
  · cases j with
    | zero => simp [D.d_zero_deg hbj]
    | succ j =>
      rw [show j+1+r-1 = j+r by omega]
      exact sh_of D (D.d_mem hbj)

private structure Attachment (D : BigradedDGA R) where
  B : AddSubgroup R
  bl : ∀ x b, b ∈ B → x*b ∈ B
  br : ∀ b x, b ∈ B → b*x ∈ B
  bd : ∀ b, b ∈ B → D.d b ∈ B
  bp : ∀ m p b, b ∈ B → D.proj m p b ∈ B
  h : ℤ
  r : ℕ
  odd_r : Odd r
  f : R →+ R
  f_left : ∀ x b, f (x*b) = x*f b
  f_right : ∀ b x, f (b*x) = f b*x
  f_d : ∀ b, D.d (f b) = f (D.d b)
  f_parity : ∀ b, parityRing D (f b) = f (parityRing D b)
  f_deg : ∀ m j b, b ∈ B → b ∈ D.part (m-h) j → f b ∈ D.part m (j+r-1)

variable {D : BigradedDGA R}
private def Attachment.ring (F : Attachment D) : Subring (Sq (parityRing D)) :=
  sqSubring _ F.B F.bl F.br

private def Attachment.mkPair (F : Attachment D) (a b : R) (hb : b ∈ F.B) : F.ring :=
  ⟨pair a b,hb⟩

private abbrev xl {F : Attachment D} (x : F.ring) : R := left x.val
private abbrev xr {F : Attachment D} (x : F.ring) : R := right x.val

private lemma att_eq {F : Attachment D} {x y : F.ring} (hl : xl x = xl y) (hr : xr x = xr y) :
    x = y := Subtype.ext (pair_eq hl hr)

private def Attachment.incl (F : Attachment D) : R →+* F.ring where
  toFun x := F.mkPair x 0 F.B.zero_mem
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := att_eq rfl (by change (0:R) = 0+0; simp)
  map_mul' x y := att_eq rfl (by change (0:R) = parityRing D x * 0 + 0*y; simp)

private def Attachment.part (F : Attachment D) (m : ℤ) (p : ℕ) : AddSubgroup F.ring where
  carrier := {x | xl x ∈ D.part m p ∧ xr x ∈ shPart D F.h F.r m p}
  zero_mem' := ⟨(D.part m p).zero_mem,(shPart D F.h F.r m p).zero_mem⟩
  add_mem' hx hy := ⟨(D.part m p).add_mem hx.1 hy.1, (shPart D F.h F.r m p).add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨(D.part m p).neg_mem hx.1, (shPart D F.h F.r m p).neg_mem hx.2⟩

private lemma Attachment.mem_part {F : Attachment D} {m p : _} {x : F.ring} :
    x ∈ F.part m p ↔ xl x ∈ D.part m p ∧ xr x ∈ shPart D F.h F.r m p := Iff.rfl

private def Attachment.proj (F : Attachment D) (m : ℤ) (p : ℕ) : F.ring →+ F.ring :=
  AddMonoidHom.mk' (fun x => F.mkPair (D.proj m p (xl x)) (shProj D F.h F.r m p (xr x)) (by
    by_cases h : F.r ≤ p
    · simpa only [shProj, if_pos h] using F.bp _ _ _ x.property
    · simp [shProj,h])) fun x y =>
    att_eq ((D.proj m p).map_add ..) ((shProj D F.h F.r m p).map_add ..)

private def Attachment.diff (F : Attachment D) : F.ring →+ F.ring :=
  AddMonoidHom.mk' (fun x => F.mkPair (D.d (xl x) + F.f (xr x)) (-D.d (xr x))
    (F.B.neg_mem (F.bd _ x.property))) fun x y => att_eq
      (by change D.d (xl x + xl y) + F.f (xr x + xr y) = _
          simp only [map_add]; change _ = (D.d (xl x)+F.f (xr x))+(D.d (xl y)+F.f (xr y))
          abel)
      (by change -D.d (xr x + xr y) = -D.d (xr x) + -D.d (xr y)
          simp [add_comm])

private def attLeft (F : Attachment D) : F.ring →+ R := (sqLeft _).comp F.ring.subtype.toAddMonoidHom
private def attRight (F : Attachment D) : F.ring →+ R := (sqRight _).comp F.ring.subtype.toAddMonoidHom


private lemma sum_extend {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (f : α → G) {s t : Finset α} (hst : s ⊆ t) (hz : ∀ a, a ∉ s → f a = 0) :
    ∑ a ∈ s, f a = ∑ a ∈ t, f a :=
  Finset.sum_subset hst fun a _ ha => hz a ha

private lemma sh_outside (D : BigradedDGA R) (h : ℤ) (r : ℕ) {x : R}
    {s : Finset (ℤ × ℕ)} (hs : x = ∑ mp ∈ s, shProj D h r mp.1 mp.2 x)
    {mp : ℤ × ℕ} (hn : mp ∉ s) : shProj D h r mp.1 mp.2 x = 0 := by
  nth_rw 1 [hs]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [sh_proj_of_mem D h r (sh_proj_mem D h r a.1 a.2 x), if_neg]
  exact fun h => hn (Prod.ext h.1 h.2 ▸ ha)

private def Attachment.dga (F : Attachment D) : BigradedDGA F.ring where
  part := F.part
  proj := F.proj
  proj_mem m p x := ⟨D.proj_mem m p (xl x), sh_proj_mem D F.h F.r m p (xr x)⟩
  proj_of_mem := by
    intro m p n q x hx
    have h := Attachment.mem_part.mp hx
    have hl := D.proj_of_mem (m' := n) (p' := q) h.1
    have hr := sh_proj_of_mem D F.h F.r (n := n) (q := q) h.2
    by_cases he : n = m ∧ q = p
    · rw [if_pos he]
      apply att_eq
      · change D.proj n q (xl x) = xl x
        exact hl.trans (if_pos he)
      · change shProj D F.h F.r n q (xr x) = xr x
        exact hr.trans (if_pos he)
    · rw [if_neg he]
      apply att_eq
      · change D.proj n q (xl x) = 0
        exact hl.trans (if_neg he)
      · change shProj D F.h F.r n q (xr x) = 0
        exact hr.trans (if_neg he)
  sum_proj x := by
    classical
    obtain ⟨s, hs⟩ := D.sum_proj (xl x)
    obtain ⟨t, ht⟩ := sh_sum D F.h F.r (xr x)
    refine ⟨s ∪ t, att_eq ?_ ?_⟩
    · change attLeft F x = attLeft F (∑ mp ∈ s ∪ t, F.proj mp.1 mp.2 x)
      rw [map_sum]
      exact hs.trans (sum_extend _ Finset.subset_union_left fun _ => proj_outside D hs)
    · change attRight F x = attRight F (∑ mp ∈ s ∪ t, F.proj mp.1 mp.2 x)
      rw [map_sum]
      exact ht.trans (sum_extend _ Finset.subset_union_right fun _ => sh_outside D F.h F.r ht)
  one_mem := ⟨D.one_mem, (shPart D F.h F.r 0 0).zero_mem⟩
  mul_mem := by
    intro m p n q x y hx hy
    obtain ⟨hx, hx'⟩ := Attachment.mem_part.mp hx
    obtain ⟨hy, hy'⟩ := Attachment.mem_part.mp hy
    refine ⟨D.mul_mem hx hy, (shPart D F.h F.r _ _).add_mem ?_ ?_⟩
    · apply sh_prod_left D _ hy'
      rw [parity_mul_hom D hx]
      exact (D.part m p).zsmul_mem hx _
    · exact sh_prod_right D F.odd_r hx' hy
  mul_comm_graded := by
    intro m p n q x y hx hy
    obtain ⟨hx, hx'⟩ := Attachment.mem_part.mp hx
    obtain ⟨hy, hy'⟩ := Attachment.mem_part.mp hy
    refine att_eq (sign_comm D hx hy) ?_
    change parityRing D (xl x) * xr y + xr x * xl y =
      sgn (p*q) • (parityRing D (xl y) * xr x + xr y * xl x)
    rw [sh_cross D F.odd_r hx hy', sh_cross D F.odd_r hy hx', smul_add,
      smul_smul, Nat.mul_comm q p, sgn_sq, one_zsmul, add_comm]
  mul_self_odd := by
    intro m p x hp hx
    obtain ⟨hx,hx'⟩ := Attachment.mem_part.mp hx
    refine att_eq (D.mul_self_odd hp hx) ?_
    change parityRing D (xl x) * xr x + xr x * xl x = 0
    rw [sh_cross D F.odd_r hx hx', sgn_odd (hp.mul hp), neg_one_zsmul, neg_add_cancel]
  d := F.diff
  d_d := by
    intro x
    apply att_eq
    · change D.d (D.d (xl x) + F.f (xr x)) + F.f (-D.d (xr x)) = 0
      simp [D.d_d, F.f_d]
    · change -D.d (-D.d (xr x)) = 0
      simp [D.d_d]
  d_mem := by
    intro m p x hx
    obtain ⟨hx,hx'⟩ := Attachment.mem_part.mp hx
    refine ⟨(D.part m (p-1)).add_mem (D.d_mem hx) ?_,
      (shPart D F.h F.r m (p-1)).neg_mem (sh_d_mem D hx')⟩
    rcases sh_parts D hx' with h0 | ⟨j,rfl,hj⟩
    · change F.f (xr x) ∈ _
      simp [h0]
    · exact F.f_deg m j _ x.property hj
  d_zero_deg := by
    intro m x hx
    obtain ⟨hx,hx'⟩ := Attachment.mem_part.mp hx
    have hpos : 0 < F.r := by obtain ⟨a,ha⟩ := F.odd_r; omega
    have h0 : xr x = 0 := by simpa [shPart, show ¬ F.r ≤ 0 by omega] using hx'
    apply att_eq
    · change D.d (xl x) + F.f (xr x) = 0
      simp [h0,D.d_zero_deg hx]
    · change -D.d (xr x) = 0
      simp [h0]
  d_mul := by
    intro m p x y hx
    obtain ⟨hx,hx'⟩ := Attachment.mem_part.mp hx
    have hp := parity_mul_hom D hx
    have hb := sh_sign D F.odd_r hx'
    have hd : D.d (parityRing D (xl x)) = -parityRing D (D.d (xl x)) := parity_d D _
    have hc : parityRing D (F.f (xr x)) * xr y = parityRing D (xr x) * F.f (xr y) := by
      rw [F.f_parity, ← F.f_right, F.f_left]
    apply att_eq
    · change D.d (xl x * xl y) + F.f (parityRing D (xl x)*xr y + xr x*xl y) =
        (D.d (xl x)+F.f (xr x))*xl y + sgn p • (xl x*(D.d (xl y)+F.f (xr y)))
      rw [full_leibniz, map_add, F.f_left, F.f_right, add_mul, ← smul_mul_assoc, ← hp, mul_add]
      abel
    · change -D.d (parityRing D (xl x)*xr y + xr x*xl y) =
        (parityRing D (D.d (xl x)+F.f (xr x))*xr y + (-D.d (xr x))*xl y) +
        sgn p • (parityRing D (xl x)*(-D.d (xr y)) + xr x*(D.d (xl y)+F.f (xr y)))
      simp only [map_add, full_leibniz, hd, parity_invol, hc, add_mul, mul_add,
        smul_add, ← smul_mul_assoc, ← hp, ← neg_mul, ← hb, neg_add, neg_neg, mul_neg]
      have hb' : sgn p • xr x = -parityRing D (xr x) := by rw [hb,neg_neg]
      have hp' : sgn p • parityRing D (xl x) = xl x := by rw [hp,smul_smul,sgn_sq,one_zsmul]
      rw [zsmul_neg,hp',hb']
      simp only [neg_mul]
      abel

private lemma Attachment.solve (F : Attachment D) {m : ℤ} {q : ℕ} {z b : R}
    (hb : b ∈ F.B) (hb' : b ∈ shPart D F.h F.r m (q+1))
    (hdb : D.d b = 0) (hf : F.f b = z)
    (low : ∀ n i (x : F.ring), i ≤ q → x ∈ F.part n i → xr x = 0) :
    (∀ x, F.dga.d (F.incl x) = F.incl (D.d x)) ∧
    (∀ m' p' x, x ∈ D.part m' p' → F.incl x ∈ F.dga.part m' p') ∧
    (∃ t ∈ F.dga.part m (q + 1), F.dga.d t = F.incl z) ∧
    (∀ m' i, i ≤ q → ∀ y ∈ F.dga.part m' i, F.dga.d y = 0 →
      ∃ x ∈ D.part m' i, D.d x = 0 ∧ F.incl x = y) ∧
    (∀ m' i, i < q → ∀ x ∈ D.part m' i,
      (∃ u ∈ F.dga.part m' (i + 1), F.dga.d u = F.incl x) →
      ∃ v ∈ D.part m' (i + 1), D.d v = x) := by
  have hincl (x : R) : F.dga.d (F.incl x) = F.incl (D.d x) := by
    apply att_eq <;> change _ <;> simp [Attachment.dga,Attachment.diff,Attachment.incl,
      Attachment.mkPair,left,right,pair, AddMonoidHom.mk', sqSubring]
  refine ⟨hincl, ?_, ?_, ?_, ?_⟩
  · intro m p x hx
    exact ⟨hx,(shPart D F.h F.r m p).zero_mem⟩
  · refine ⟨F.mkPair 0 b hb, ⟨(D.part m (q+1)).zero_mem,hb'⟩, att_eq ?_ ?_⟩
    · change D.d 0 + F.f b = z
      simp [hf]
    · change -D.d b = 0
      simp [hdb]
  · intro n i hi y hy hdy
    have h0 := low n i y hi hy
    have he : F.incl (xl y) = y := att_eq rfl h0.symm
    refine ⟨xl y, (Attachment.mem_part.mp hy).1, ?_, he⟩
    have hh := congrArg (attLeft F) hdy
    change D.d (xl y) + F.f (xr y) = 0 at hh
    simpa [h0] using hh
  · rintro n i hi x _ ⟨y,hy,hdy⟩
    have h0 := low n (i+1) y (by omega) hy
    refine ⟨xl y, (Attachment.mem_part.mp hy).1, ?_⟩
    have hh := congrArg (attLeft F) hdy
    change D.d (xl y) + F.f (xr y) = x at hh
    simpa [h0] using hh


private def leftMult (z : R) : R →+ R :=
  AddMonoidHom.mk' (z * ·) fun _ _ => mul_add ..

private lemma commute_even (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hq : Even q) (x : R) : z*x = x*z := by
  apply hom_ind D (P := fun x => z*x=x*z) (by simp) (by intro x y hx hy; simp [mul_add,add_mul,hx,hy]) _ x
  intro n p y hy
  rw [sign_comm D hz hy, sgn_even (hq.mul_right p), one_zsmul]

private lemma commute_odd (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hq : Odd q) (x : R) : x*z = z*parityRing D x := by
  apply hom_ind D (P := fun x => x*z=z*parityRing D x)
    (by simp) (by intro x y hx hy; simp [mul_add,add_mul,hx,hy]) _ x
  intro n p y hy
  rw [sign_comm D hy hz, sign_mul_odd p hq, parity_mul_hom D hy, mul_smul_comm]

private def evenAttach (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hc : D.d z = 0) (hq : Even q) : Attachment D where
  B := ⊤
  bl := by simp
  br := by simp
  bd := by simp
  bp := by simp
  h := m
  r := q+1
  odd_r := by obtain ⟨a,ha⟩ := hq; exact ⟨a,by omega⟩
  f := leftMult z
  f_left x b := by
    change z*(x*b) = x*(z*b)
    rw [← mul_assoc, commute_even D hz hq x, mul_assoc]
  f_right b x := (mul_assoc z b x).symm
  f_d b := by
    change D.d (z*b) = z*D.d b
    rw [full_leibniz, hc, parity_mul_hom D hz, sgn_even hq]
    simp
  f_parity b := by
    change parityRing D (z*b) = z*parityRing D b
    rw [map_mul, parity_mul_hom D hz, sgn_even hq, one_zsmul]
  f_deg n j b _ hb := by
    change z*b ∈ D.part n (j+(q+1)-1)
    have he := D.mul_mem hz hb
    convert he using 2 <;> omega

private lemma proj_mul_shift (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (n : ℤ) (p : ℕ) (x : R) :
    D.proj n p (z*x) = z * shProj D m q n p x := by
  apply hom_ind D (P := fun x => D.proj n p (z*x) = z * shProj D m q n p x)
    (by simp) (by intro a b ha hb; simp [mul_add, ha,hb]) _ x
  intro l j a ha
  have h₁ := D.proj_of_mem (m' := n) (p' := p) (D.mul_mem hz ha)
  have h₂ := sh_proj_of_mem D m q (n := n) (q := p)
    (sh_of D (r := q) (m := l+m) (by simpa using ha))
  change shProj D m q n p a = _ at h₂
  rw [h₁,h₂,add_comm m l,add_comm q j]
  split <;> simp

private def oddAttach (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hc : D.d z = 0) (hq : Odd q) : Attachment D where
  B := (leftMult z).range
  bl := by
    rintro x b ⟨a,rfl⟩
    refine ⟨parityRing D x*a, ?_⟩
    change z*(_*_) = x*(z*a)
    rw [← mul_assoc, ← commute_odd D hz hq, mul_assoc]
  br := by
    rintro b x ⟨a,rfl⟩
    exact ⟨a*x, (mul_assoc z a x).symm⟩
  bd := by
    rintro b ⟨a,rfl⟩
    refine ⟨-D.d a, ?_⟩
    change z*(-D.d a) = D.d (z*a)
    rw [full_leibniz, hc, zero_mul, zero_add, parity_mul_hom D hz, sgn_odd hq, neg_one_zsmul,
      mul_neg, neg_mul]
  bp := by
    rintro n p b ⟨a,rfl⟩
    exact ⟨shProj D m q n p a, (proj_mul_shift D hz n p a).symm⟩
  h := 0
  r := 1
  odd_r := ⟨0,rfl⟩
  f := AddMonoidHom.id R
  f_left _ _ := rfl
  f_right _ _ := rfl
  f_d _ := rfl
  f_parity _ := rfl
  f_deg n j b _ hb := by simpa using hb

private lemma even_low (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hc : D.d z = 0) (hq : Even q)
    (n i) (x : (evenAttach D hz hc hq).ring) (hi : i ≤ q)
    (hx : x ∈ (evenAttach D hz hc hq).part n i) : xr x = 0 := by
  have hb := (Attachment.mem_part.mp hx).2
  change xr x ∈ shPart D m (q+1) n i at hb
  simpa [shPart, show ¬ q+1 ≤ i by omega] using hb

private lemma odd_low (D : BigradedDGA R) {m q : _} {z : R}
    (hz : z ∈ D.part m q) (hc : D.d z = 0) (hq : Odd q)
    (n i) (x : (oddAttach D hz hc hq).ring) (hi : i ≤ q)
    (hx : x ∈ (oddAttach D hz hc hq).part n i) : xr x = 0 := by
  have hb := (Attachment.mem_part.mp hx).2
  change xr x ∈ shPart D 0 1 n i at hb
  rcases sh_parts D hb with h|⟨j,he,hj⟩
  · exact h
  obtain ⟨a,ha⟩ := x.property
  change z*a = xr x at ha
  rw [← ha] at hj ⊢
  have hh := D.proj_of_mem (m' := n-0) (p' := j) hj
  simp only [true_and, if_true] at hh
  rw [← hh, proj_mul_shift D hz _ _ a, shProj, if_neg (show ¬ q ≤ j by omega)]
  simp

end SquareZero


section Regular
variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

private lemma coeff_mem (m : ℤ) (x : A) : GradedRing.proj 𝒜 m x ∈ 𝒜 m := by
  rw [GradedRing.proj_apply]
  exact Subtype.property _

private lemma coeff_of_mem {m n : ℤ} {x : A} (hx : x ∈ 𝒜 m) :
    GradedRing.proj 𝒜 n x = if n = m then x else 0 := by
  rw [GradedRing.proj_apply]
  split
  · subst n; exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm ‹n ≠ m›)

private lemma coeff_mul_left {d : ℤ} {a : A} (ha : a ∈ 𝒜 d) (m : ℤ) (x : A) :
    GradedRing.proj 𝒜 (d+m) (a*x) = a * GradedRing.proj 𝒜 m x := by
  classical
  generalize hx : (DirectSum.decompose 𝒜 x).support = t
  have hsum : ∑ i ∈ t, GradedRing.proj 𝒜 i x = x := by
    subst t
    simpa only [GradedRing.proj_apply] using DirectSum.sum_support_decompose 𝒜 x
  nth_rw 1 2 [← hsum]
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_of_mem 𝒜 (SetLike.mul_mem_graded ha (coeff_mem 𝒜 j x)),
    coeff_of_mem 𝒜 (coeff_mem 𝒜 j x)]
  split_ifs <;> simp_all

private lemma regular_all {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ)
    (ha : ∀ i, a i ∈ 𝒜 (deg i)) :
    IsGradedWeaklyRegular 𝒜 a ↔
      ∀ (i : Fin k) (x : A), a i * x ∈ Ideal.ofList ((List.ofFn a).take i.val) →
        x ∈ Ideal.ofList ((List.ofFn a).take i.val) := by
  classical
  refine ⟨?_, fun h i _ x _ => h i x⟩
  intro h i x hx
  let I := Ideal.ofList ((List.ofFn a).take i.val)
  have hI : I.IsHomogeneous 𝒜 := by
    apply Ideal.homogeneous_span
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hy)
    exact ⟨_,ha j⟩
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  apply I.sum_mem
  intro m _
  change GradedRing.proj 𝒜 m x ∈ I
  apply h i m _ (coeff_mem 𝒜 m x)
  rw [← coeff_mul_left 𝒜 (ha i)]
  exact hI _ hx

private lemma regular_equiv {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ)
    (ha : ∀ i, a i ∈ 𝒜 (deg i)) :
    IsGradedWeaklyRegular 𝒜 a ↔ RingTheory.Sequence.IsWeaklyRegular A (List.ofFn a) := by
  rw [regular_all 𝒜 a deg ha, RingTheory.Sequence.isWeaklyRegular_iff]
  have aux (I : Ideal A) (b : A) :
      IsSMulRegular (A ⧸ I • (⊤ : Submodule A A)) b ↔
        ∀ x, b*x ∈ I → x ∈ I := by
    have he : I • (⊤ : Submodule A A) = I := by rw [Ideal.smul_top_eq_map]; simp
    rw [he, isSMulRegular_iff_right_eq_zero_of_smul]
    constructor
    · intro h x hx
      apply (Submodule.Quotient.mk_eq_zero I).mp
      apply h
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero I).mpr hx
    · intro h v
      induction v using Submodule.Quotient.induction_on with
      | H x =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
          Submodule.Quotient.mk_eq_zero]
        exact h x
  constructor
  · intro h i hi
    have hi' : i < k := by simpa using hi
    rw [aux]
    simpa using h ⟨i,hi'⟩
  · intro h i
    have hi : i.val < (List.ofFn a).length := by simpa using i.isLt
    have hh := (aux _ _).mp (h i.val hi)
    simpa using hh

private lemma diff_empty {k : ℕ} (a : Fin k → A) (x : KoszulChain A k) :
    koszulDiff a x ∅ = ∑ i, x {i} * a i := by
  simp [koszulDiff, mul_comm]

private lemma image_degree_one {k : ℕ} (a : Fin k → A) (c : A) :
    (∃ x : KoszulChain A k, (∀ S, S.card ≠ 1 → x S = 0) ∧ koszulDiff a x ∅ = c) ↔
      c ∈ Ideal.span (Set.range a) := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, -, hx⟩
    exact ⟨fun i => x {i}, (diff_empty a x).symm.trans hx⟩
  · rintro ⟨f,hf⟩
    let x : KoszulChain A k := fun S => ∑ i : Fin k, if S = {i} then f i else 0
    refine ⟨x, ?_, ?_⟩
    · intro S hS
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by rintro rfl; simp at hS)
    · rw [diff_empty, ← hf]
      congr 1
      ext i
      simp [x, Finset.singleton_inj, eq_comm (a := i)]
end Regular


section Split
open Finset
private def up {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k+1)) :=
  S.map Fin.castSuccEmb
private def topUp {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k+1)) :=
  insert (Fin.last k) (up S)
private def down {k : ℕ} (S : Finset (Fin (k+1))) : Finset (Fin k) :=
  univ.filter fun i => i.castSucc ∈ S

private lemma mem_up {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : i.castSucc ∈ up S ↔ i ∈ S :=
  mem_map' Fin.castSuccEmb
private lemma not_last_up {k : ℕ} (S : Finset (Fin k)) : Fin.last k ∉ up S := by
  simp only [up, mem_map, not_exists]
  intro i
  exact fun h => (Fin.castSucc_lt_last i).ne h.2
private lemma mem_topUp {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : i.castSucc ∈ topUp S ↔ i ∈ S := by
  simp [topUp, (Fin.castSucc_lt_last i).ne, mem_up]
private lemma down_up {k : ℕ} (S : Finset (Fin k)) : down (up S) = S := by
  ext i
  simp [down,mem_up]
private lemma down_top {k : ℕ} (S : Finset (Fin k)) : down (topUp S) = S := by
  ext i
  simp [down,mem_topUp]
private lemma up_or_top {k : ℕ} (S : Finset (Fin (k+1))) :
    S = if Fin.last k ∈ S then topUp (down S) else up (down S) := by
  ext i
  induction i using Fin.lastCases with
  | last => split <;> simp_all [topUp,not_last_up]
  | cast i => split <;> simp_all [down,mem_up,mem_topUp]

private lemma up_card {k : ℕ} (S : Finset (Fin k)) : (up S).card = S.card := card_map _
private lemma top_card {k : ℕ} (S : Finset (Fin k)) : (topUp S).card = S.card+1 := by
  rw [topUp, card_insert_of_notMem (not_last_up S),up_card]

private lemma up_insert {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    up (insert i S) = insert i.castSucc (up S) := map_insert ..
private lemma top_insert {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    topUp (insert i S) = insert i.castSucc (topUp S) := by simp [topUp, up_insert, insert_comm]

private lemma up_filter {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    (up S).filter (· < i.castSucc) = up (S.filter (· < i)) := by
  rw [up, filter_map]
  rfl
private lemma top_filter {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    (topUp S).filter (· < i.castSucc) = up (S.filter (· < i)) := by
  rw [topUp, filter_insert, if_neg (not_lt_of_ge (Fin.le_last _)), up_filter]
private lemma last_filter {k : ℕ} (S : Finset (Fin k)) :
    (up S).filter (· < Fin.last k) = up S := by
  apply filter_true_of_mem
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  exact Fin.castSucc_lt_last a

private abbrev baseSeq {A : Type u} {k : ℕ} (a : Fin (k+1) → A) : Fin k → A :=
  fun i => a i.castSucc

private def kLeft {A : Type u} {k : ℕ} (x : KoszulChain A (k+1)) : KoszulChain A k :=
  fun S => x (up S)
private def kRight {A : Type u} [CommRing A] {k : ℕ} (x : KoszulChain A (k+1)) : KoszulChain A k :=
  fun S => sgn S.card • x (topUp S)
private def kJoin {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A k) :
    KoszulChain A (k+1) :=
  fun U => if Fin.last k ∈ U then sgn (down U).card • y (down U) else x (down U)

private lemma join_up {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A k) (S : Finset (Fin k)) :
    kJoin x y (up S) = x S := by simp [kJoin,not_last_up,down_up]
private lemma join_top {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A k) (S : Finset (Fin k)) :
    kJoin x y (topUp S) = sgn S.card • y S := by rw [kJoin,if_pos (show Fin.last k ∈ topUp S from mem_insert_self ..),down_top]
private lemma kExt {A : Type u} [CommRing A] {k : ℕ} {x y : KoszulChain A (k+1)}
    (hl : kLeft x = kLeft y) (hr : kRight x = kRight y) : x = y := by
  funext S
  rw [up_or_top S]
  split
  · have h := congrFun hr (down S)
    change sgn _ • x _ = sgn _ • y _ at h
    have hh := congrArg (fun a : A => sgn (down S).card • a) h
    simpa only [smul_smul,sgn_sq,one_zsmul] using hh
  · exact congrFun hl (down S)

private lemma kLeft_join {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A k) :
    kLeft (kJoin x y) = x := funext (join_up x y)
private lemma kRight_join {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A k) :
    kRight (kJoin x y) = y := by
  funext S
  change sgn S.card • kJoin x y (topUp S) = y S
  rw [join_top,smul_smul,sgn_sq,one_zsmul]

private lemma diff_left {A : Type u} [CommRing A] {k : ℕ} (a : Fin (k+1) → A)
    (x : KoszulChain A (k+1)) (S : Finset (Fin k)) :
    kLeft (koszulDiff a x) S =
      koszulDiff (baseSeq a) (kLeft x) S + a (Fin.last k) * kRight x S := by
  unfold kLeft koszulDiff
  rw [Fin.sum_univ_castSucc]
  simp only [mem_up, not_last_up, if_false, last_filter, up_filter, up_card, kRight, ← up_insert]
  rw [mul_smul_comm]
  rfl

private lemma diff_right {A : Type u} [CommRing A] {k : ℕ} (a : Fin (k+1) → A)
    (x : KoszulChain A (k+1)) (S : Finset (Fin k)) :
    kRight (koszulDiff a x) S = -koszulDiff (baseSeq a) (kRight x) S := by
  unfold kRight koszulDiff
  rw [Fin.sum_univ_castSucc]
  rw [if_pos (show Fin.last k ∈ topUp S from mem_insert_self ..), add_zero]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mem_topUp,top_filter,up_card,← top_insert]
  split_ifs with hi
  · simp
  · simp only [card_insert_of_notMem hi, mul_smul_comm, smul_smul, sgn_add]
    have hn : sgn 1 = -1 := rfl
    rw [hn]
    simp only [mul_neg_one, mul_neg, neg_zsmul, neg_neg]
    rw [Int.mul_comm (sgn S.card),mul_one]

private lemma up_deg {k : ℕ} (deg : Fin (k+1) → ℤ) (S : Finset (Fin k)) :
    ∑ i ∈ up S, deg i = ∑ i ∈ S, baseSeq deg i := sum_map ..
private lemma top_deg {k : ℕ} (deg : Fin (k+1) → ℤ) (S : Finset (Fin k)) :
    ∑ i ∈ topUp S, deg i = deg (Fin.last k) + ∑ i ∈ S, baseSeq deg i := by
  rw [topUp,sum_insert (not_last_up S),up_deg]

private lemma homog_split {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A)
    {k : ℕ} (deg : Fin (k+1) → ℤ) (m : ℤ) (p : ℕ) (x : KoszulChain A (k+1)) :
    IsKoszulHomog 𝒜 deg m p x ↔
      IsKoszulHomog 𝒜 (baseSeq deg) m p (kLeft x) ∧
      (if h : 1 ≤ p then IsKoszulHomog 𝒜 (baseSeq deg) (m-deg (Fin.last k)) (p-1) (kRight x)
        else kRight x = 0) := by
  have hz (S : Finset (Fin k)) :
      kRight x S = 0 ↔ x (topUp S) = 0 := by
    constructor
    · intro he
      have hh := congrArg (fun a : A => sgn S.card • a) he
      simpa only [kRight,smul_smul,sgn_sq,one_zsmul,smul_zero] using hh
    · intro he; simp [kRight,he]
  have hm (S : Finset (Fin k)) :
      kRight x S ∈ 𝒜 (m - deg (Fin.last k) - ∑ i ∈ S, baseSeq deg i) ↔
        x (topUp S) ∈ 𝒜 (m - ∑ i ∈ topUp S, deg i) := by
    rw [top_deg, ← sub_sub]
    constructor
    · intro hh
      have e := (𝒜 _).zsmul_mem hh (sgn S.card)
      simpa only [kRight,smul_smul,sgn_sq,one_zsmul] using e
    · intro hh
      exact (𝒜 _).zsmul_mem hh _
  constructor
  · intro hx
    refine ⟨fun S => ?_, ?_⟩
    · simpa only [kLeft,up_card,up_deg] using hx (up S)
    · split
      · rename_i hp
        intro S
        have h := hx (topUp S)
        rw [top_card] at h
        exact ⟨fun hn => (hz S).2 (h.1 (by omega)), (hm S).2 h.2⟩
      · rename_i hp
        funext S
        exact (hz S).2 ((hx (topUp S)).1 (by rw [top_card]; omega))
  · rintro ⟨hl,hr⟩ S
    rw [up_or_top S]
    split
    · rw [top_card]
      split at hr
      · rename_i hp
        exact ⟨fun hn => (hz _).1 ((hr _).1 (by omega)), (hm _).1 (hr _).2⟩
      · have h := (hz (down S)).1 (congrFun hr _)
        exact ⟨fun _ => h, h.symm ▸ (𝒜 _).zero_mem⟩
    · simpa only [kLeft,up_card,up_deg] using hl (down S)
end Split


section SplitMul
open Finset

private lemma inv_sum {k : ℕ} (S T : Finset (Fin k)) :
    koszulInv S T = ∑ i ∈ S, (T.filter (· < i)).card := by
  simp only [koszulInv,card_filter,sum_product]

private lemma inv_up {k : ℕ} (S T : Finset (Fin k)) :
    koszulInv (up S) (up T) = koszulInv S T := by
  rw [inv_sum,inv_sum,up,sum_map]
  apply sum_congr rfl
  intro i _
  change ((up T).filter (· < i.castSucc)).card = _
  rw [up_filter,up_card]

private lemma inv_L {k : ℕ} (S T : Finset (Fin k)) :
    koszulInv (topUp S) (up T) = koszulInv S T + T.card := by
  rw [inv_sum,topUp,sum_insert (not_last_up S),last_filter,up_card,← inv_sum,inv_up,add_comm]

private lemma inv_R {k : ℕ} (S T : Finset (Fin k)) :
    koszulInv (up S) (topUp T) = koszulInv S T := by
  rw [inv_sum,inv_sum,up,sum_map]
  apply sum_congr rfl
  intro i _
  change ((topUp T).filter (· < i.castSucc)).card = _
  rw [top_filter,up_card]

private def upEmb (k : ℕ) : Finset (Fin k) ↪ Finset (Fin (k+1)) :=
  ⟨up, fun _ _ h => Finset.map_injective _ h⟩

private lemma powerset_up {k : ℕ} (S : Finset (Fin k)) :
    (up S).powerset = S.powerset.map (upEmb k) := by
  ext T
  simp only [mem_powerset,mem_map]
  constructor
  · intro ht
    have hn : Fin.last k ∉ T := fun h => not_last_up S (ht h)
    have he := up_or_top T
    rw [if_neg hn] at he
    refine ⟨down T, ?_, he.symm⟩
    intro i hi
    apply (mem_up S i).mp
    apply ht
    simpa only [down,mem_filter,mem_univ,true_and] using hi
  · rintro ⟨V,hv,rfl⟩
    exact map_subset_map.mpr hv

private lemma up_sdiff {k : ℕ} (S T : Finset (Fin k)) :
    up S \ up T = up (S \ T) := (Finset.map_sdiff S T).symm
private lemma top_sdiff_up {k : ℕ} (S T : Finset (Fin k)) :
    topUp S \ up T = topUp (S \ T) := by rw [topUp,insert_sdiff_of_notMem _ (not_last_up T),up_sdiff]; rfl
private lemma top_sdiff_top {k : ℕ} (S T : Finset (Fin k)) :
    topUp S \ topUp T = up (S \ T) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [topUp,not_last_up]
  | cast i => simp [mem_topUp,mem_up,mem_sdiff]

private lemma power_disj {k : ℕ} (S : Finset (Fin k)) :
    Disjoint (up S).powerset ((up S).powerset.image (insert (Fin.last k))) := by
  apply disjoint_left.mpr
  intro U hu hv
  obtain ⟨V,_,rfl⟩ := mem_image.mp hv
  exact not_last_up S (mem_powerset.mp hu (mem_insert_self ..))

private lemma top_inj {k : ℕ} {S T : Finset (Fin k)} (h : topUp S = topUp T) : S = T := by
  simpa only [down_top] using congrArg down h

private lemma left_mul_k {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A (k+1)) :
    kLeft (koszulMul x y) = koszulMul (kLeft x) (kLeft y) := by
  funext U
  unfold kLeft koszulMul
  rw [powerset_up,sum_map]
  apply sum_congr rfl
  intro S _
  change sgn (koszulInv (up S) (up U \ up S)) • (x (up S) * y (up U \ up S)) = _
  rw [up_sdiff,inv_up]
  rfl

private def kSign {A : Type u} [CommRing A] {k : ℕ} (x : KoszulChain A k) : KoszulChain A k :=
  fun S => sgn S.card • x S

private lemma split_powerset_sum {k : ℕ} {G : Type*} [AddCommMonoid G] (U : Finset (Fin k))
    (f : Finset (Fin (k+1)) → G) :
    ∑ S ∈ (topUp U).powerset, f S =
      (∑ S ∈ U.powerset, f (up S)) + ∑ S ∈ U.powerset, f (topUp S) := by
  rw [topUp, powerset_insert, sum_union (power_disj U), sum_image]
  · rw [powerset_up, sum_map, sum_map]
    rfl
  · intro S hs T ht hh
    rw [powerset_up,mem_coe,mem_map] at hs ht
    obtain ⟨V,_,rfl⟩ := hs
    obtain ⟨W,_,rfl⟩ := ht
    exact congrArg up (top_inj hh)

private lemma sign_card_split {k : ℕ} {S U : Finset (Fin k)} (h : S ⊆ U) :
    sgn U.card = sgn S.card * sgn (U \ S).card := by
  rw [← sgn_add, card_sdiff_of_subset h, Nat.add_sub_of_le (card_le_card h)]

private lemma right_mul_k {A : Type u} [CommRing A] {k : ℕ} (x y : KoszulChain A (k+1)) :
    kRight (koszulMul x y) =
      koszulMul (kSign (kLeft x)) (kRight y) + koszulMul (kRight x) (kLeft y) := by
  funext U
  change sgn U.card • (∑ S ∈ (topUp U).powerset,
      sgn (koszulInv S (topUp U \ S)) • (x S * y (topUp U \ S))) = _
  rw [split_powerset_sum, smul_add]
  change _ =
    (∑ S ∈ U.powerset, sgn (koszulInv S (U \ S)) •
      ((sgn S.card • x (up S)) * (sgn (U \ S).card • y (topUp (U \ S))))) +
    (∑ S ∈ U.powerset, sgn (koszulInv S (U \ S)) •
      ((sgn S.card • x (topUp S)) * y (up (U \ S))))
  rw [Finset.smul_sum,Finset.smul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    rw [top_sdiff_up,inv_R,sign_card_split (mem_powerset.mp hS),
      smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  · apply sum_congr rfl
    intro S hS
    rw [top_sdiff_top,inv_L,sgn_add,sign_card_split (mem_powerset.mp hS),
      smul_mul_assoc,smul_smul,smul_smul]
    congr 1
    calc
      _ = sgn (koszulInv S (U \ S)) * sgn S.card *
          (sgn (U \ S).card * sgn (U \ S).card) := by ring
      _ = _ := by rw [sgn_sq,mul_one]
end SplitMul


section KoszulModel
variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

private def basePart (m : ℤ) (p : ℕ) : AddSubgroup A :=
  if p = 0 then 𝒜 m else ⊥
private def baseProj (m : ℤ) (p : ℕ) : A →+ A :=
  if p = 0 then GradedRing.proj 𝒜 m else 0

private def baseDGA : BigradedDGA A where
  part := basePart 𝒜
  proj := baseProj 𝒜
  proj_mem m p x := by
    cases p <;> simp [baseProj,basePart,coeff_mem]
  proj_of_mem := by
    intro m p n j x hx
    cases p <;> cases j
    · simpa [baseProj,basePart,coeff_of_mem] using coeff_of_mem 𝒜 (by simpa [basePart] using hx : x ∈ 𝒜 m) (n := n)
    · simp [baseProj]
    · have h0 : x = 0 := by simpa [basePart] using hx
      simp [baseProj,h0]
    · have h0 : x = 0 := by simpa [basePart] using hx
      simp [baseProj,h0]
  sum_proj x := by
    classical
    let e : ℤ ↪ ℤ × ℕ := ⟨fun m => (m,0), fun _ _ he => congrArg Prod.fst he⟩
    refine ⟨(DirectSum.decompose 𝒜 x).support.map e, ?_⟩
    rw [Finset.sum_map]
    change x = ∑ m ∈ (DirectSum.decompose 𝒜 x).support, baseProj 𝒜 m 0 x
    simpa [baseProj, GradedRing.proj_apply] using
      (DirectSum.sum_support_decompose 𝒜 x).symm
  one_mem := by simpa [basePart] using SetLike.one_mem_graded 𝒜
  mul_mem := by
    intro m p n j x y hx hy
    cases p <;> cases j
    · change x*y ∈ 𝒜 (m+n)
      exact SetLike.mul_mem_graded
        (by simpa [basePart] using hx : x ∈ 𝒜 m)
        (by simpa [basePart] using hy : y ∈ 𝒜 n)
    · have hh : y = 0 := by simpa [basePart] using hy
      simp [hh]
    · have hh : x = 0 := by simpa [basePart] using hx
      simp [hh]
    · have hh : x = 0 := by simpa [basePart] using hx
      simp [hh]
  mul_comm_graded := by
    intro m p n j x y hx hy
    cases p <;> cases j
    · simp [mul_comm]
    · have hh : y = 0 := by simpa [basePart] using hy
      simp [hh]
    · have hh : x = 0 := by simpa [basePart] using hx
      simp [hh]
    · have hh : x = 0 := by simpa [basePart] using hx
      simp [hh]
  mul_self_odd := by
    intro m p x hp hx
    cases p
    · simp at hp
    · have hh : x = 0 := by simpa [basePart] using hx
      simp [hh]
  d := 0
  d_d := by simp
  d_mem := by simp
  d_zero_deg := by simp
  d_mul := by simp

private def zeroEquiv : A ≃+ KoszulChain A 0 where
  toFun x _ := x
  invFun f := f ∅
  left_inv _ := rfl
  right_inv f := funext fun S => congrArg f (Subsingleton.elim ∅ S)
  map_add' _ _ := rfl

private def kConst {k : ℕ} (a : A) : KoszulChain A k :=
  fun S => if S = ∅ then a else 0

private lemma const_hom {k : ℕ} {a : A} {m : ℤ} (ha : a ∈ 𝒜 m) (deg : Fin k → ℤ) :
    IsKoszulHomog 𝒜 deg m 0 (kConst a) := by
  intro S
  by_cases h : S = ∅
  · subst S; simpa [kConst] using ha
  · simp [kConst,h]

private lemma const_mul {k : ℕ} (a : A) (x : KoszulChain A k) (S : Finset (Fin k)) :
    koszulMul (kConst a) x S = a * x S := by
  classical
  unfold koszulMul
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp [kConst,koszulInv]
  · intro U _ hn
    simp [kConst, hn]

private lemma parity_chain {K : Type u} [Ring K] (D : BigradedDGA K) {k : ℕ}
    (deg : Fin k → ℤ) (e : K ≃+ KoszulChain A k)
    (h : ∀ m p x, x ∈ D.part m p ↔ IsKoszulHomog 𝒜 deg m p (e x)) (x : K) :
    e (parityRing D x) = kSign (e x) := by
  apply hom_ind D (P := fun x => e (parityRing D x) = kSign (e x))
    (by ext; simp [kSign]) _ _ x
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add]
    ext S
    simp [kSign,smul_add]
  · intro m p y hy
    rw [parity_mul_hom D hy,map_zsmul]
    funext S
    change sgn p • e y S = sgn S.card • e y S
    by_cases hs : S.card = p
    · rw [hs]
    · rw [((h m p y).mp hy S).1 hs,smul_zero,smul_zero]

private def nextEquiv {K : Type u} [Ring K] {D : BigradedDGA K} {k : ℕ}
    (e : K ≃+ KoszulChain A k) (F : Attachment D) (hB : F.B = ⊤) :
    F.ring ≃+ KoszulChain A (k+1) where
  toFun x := kJoin (e (xl x)) (e (xr x))
  invFun y := F.mkPair (e.symm (kLeft y)) (e.symm (kRight y)) (by simp [hB])
  left_inv x := by
    apply att_eq
    · change e.symm (kLeft (kJoin _ _)) = _
      rw [kLeft_join,e.symm_apply_apply]
    · change e.symm (kRight (kJoin _ _)) = _
      rw [kRight_join,e.symm_apply_apply]
  right_inv x := by
    apply kExt
    · change kLeft (kJoin _ _) = _
      rw [kLeft_join]
      exact e.apply_symm_apply _
    · change kRight (kJoin _ _) = _
      rw [kRight_join]
      exact e.apply_symm_apply _
  map_add' x y := by
    apply kExt
    · change kLeft (kJoin (e (xl x + xl y)) _) = kLeft (kJoin _ _ + kJoin _ _)
      rw [kLeft_join]
      change e (xl x + xl y) = kLeft (kJoin _ _) + kLeft (kJoin _ _)
      rw [kLeft_join,kLeft_join,map_add]
    · change kRight (kJoin _ (e (xr x + xr y))) = _
      rw [kRight_join]
      funext S
      rw [map_add]
      change e (xr x) S + e (xr y) S = sgn S.card • (_ + _)
      rw [smul_add, ← kRight, ← kRight, kRight_join, kRight_join]

private lemma next_left {K : Type u} [Ring K] {D : BigradedDGA K} {k : ℕ}
    (e : K ≃+ KoszulChain A k) (F : Attachment D) (hB : F.B = ⊤) (x : F.ring) :
    kLeft (nextEquiv e F hB x) = e (xl x) := kLeft_join ..
private lemma next_right {K : Type u} [Ring K] {D : BigradedDGA K} {k : ℕ}
    (e : K ≃+ KoszulChain A k) (F : Attachment D) (hB : F.B = ⊤) (x : F.ring) :
    kRight (nextEquiv e F hB x) = e (xr x) := kRight_join ..

private lemma koszul_model {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ)
    (ha : ∀ i, a i ∈ 𝒜 (deg i)) :
    ∃ (K : Type u) (_ : Ring K) (D : BigradedDGA K) (e : K ≃+ KoszulChain A k),
      (∀ x y, e (x*y) = koszulMul (e x) (e y)) ∧
      (∀ x, e (D.d x) = koszulDiff a (e x)) ∧
      (∀ m p x, x ∈ D.part m p ↔ IsKoszulHomog 𝒜 deg m p (e x)) := by
  induction k with
  | zero =>
    refine ⟨A,inferInstance,baseDGA 𝒜,zeroEquiv,?_,?_,?_⟩
    · intro x y
      funext S
      have h : S = ∅ := Subsingleton.elim ..
      subst S
      simp [zeroEquiv,koszulMul,koszulInv]
    · intro x
      funext S
      simp [zeroEquiv,baseDGA,koszulDiff]
    · intro m p x
      cases p with
      | zero =>
        change x ∈ 𝒜 m ↔ _
        constructor
        · intro hx S
          have h : S = ∅ := Subsingleton.elim ..
          subst S
          simpa [zeroEquiv]
        · intro h
          simpa [zeroEquiv] using (h ∅).2
      | succ p =>
        change x ∈ (⊥ : AddSubgroup A) ↔ _
        constructor
        · intro hx
          have h0 : x = 0 := hx
          subst x
          intro S
          simp [zeroEquiv]
        · intro h
          exact (h ∅).1 (by simp)
  | succ k ih =>
    obtain ⟨K,inst,D,e,hm,hd,hg⟩ := ih (baseSeq a) (baseSeq deg) (fun i => ha i.castSucc)
    let c : K := e.symm (kConst (a (Fin.last k)))
    have ec : e c = kConst (a (Fin.last k)) := e.apply_symm_apply _
    have hc : c ∈ D.part (deg (Fin.last k)) 0 := (hg _ _ _).mpr (ec ▸ const_hom 𝒜 (ha _) _)
    let F := evenAttach D hc (D.d_zero_deg hc) (show Even 0 by decide)
    have hB : F.B = ⊤ := rfl
    let E := nextEquiv e F hB
    have eL := next_left e F hB
    have eR := next_right e F hB
    refine ⟨F.ring,inferInstance,F.dga,E,?_,?_,?_⟩
    · intro x y
      apply kExt
      · rw [eL,left_mul_k,eL,eL]
        exact hm _ _
      · rw [eR,right_mul_k,eL,eR,eR,eL]
        change e (parityRing D (xl x) * xr y + xr x * xl y) = _
        rw [map_add,hm,hm,parity_chain 𝒜 D _ e hg]
    · intro x
      apply kExt
      · rw [eL]
        funext S
        rw [diff_left,eL,eR]
        change e (D.d (xl x) + c * xr x) S = _
        rw [map_add,hd,hm,ec]
        exact congrArg (koszulDiff (baseSeq a) (e (xl x)) S + ·) (const_mul _ _ _)
      · rw [eR]
        funext S
        rw [diff_right,eR]
        change e (-D.d (xr x)) S = _
        rw [map_neg,hd]
        rfl
    · intro m p x
      rw [homog_split,eL,eR]
      change xl x ∈ D.part m p ∧ xr x ∈ shPart D (deg (Fin.last k)) 1 m p ↔ _
      rw [hg]
      by_cases hp : 1 ≤ p
      · rw [shPart,if_pos hp,hg,dif_pos hp]
      · rw [shPart,if_neg hp,dif_neg hp,AddSubgroup.mem_bot]
        simp
end KoszulModel


section Acyclic
open Finset
variable {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]

private def basisOne {k : ℕ} (f : Fin k → A) : KoszulChain A k :=
  fun S => ∑ i : Fin k, if S = {i} then f i else 0
private lemma basis_one_single {k : ℕ} (f : Fin k → A) (i : Fin k) :
    basisOne f {i} = f i := by
  classical
  simp [basisOne,Finset.singleton_inj,eq_comm (a := i)]
private lemma basis_one_zero {k : ℕ} (f : Fin k → A) {S : Finset (Fin k)} (h : S.card ≠ 1) :
    basisOne f S = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (by rintro rfl; simp at h)

private lemma homog_image_one {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ)
    (ha : ∀ i, a i ∈ 𝒜 (deg i)) {m : ℤ} {c : A}
    (hc : c ∈ 𝒜 m) (hi : c ∈ Ideal.span (Set.range a)) :
    ∃ w : KoszulChain A k, IsKoszulHomog 𝒜 deg m 1 w ∧ koszulDiff a w = kConst c := by
  classical
  obtain ⟨f,hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  let g (i : Fin k) := GradedRing.proj 𝒜 (m-deg i) (f i)
  have he : ∑ i, g i * a i = c := by
    have h := congrArg (GradedRing.proj 𝒜 m) hf
    rw [coeff_of_mem 𝒜 hc, if_pos rfl, map_sum] at h
    rw [← h]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (f i), mul_comm (g i)]
    have hh := coeff_mul_left 𝒜 (ha i) (m-deg i) (f i)
    rw [show deg i+(m-deg i)=m by omega] at hh
    exact hh.symm
  refine ⟨basisOne g, ?_, ?_⟩
  · intro S
    refine ⟨basis_one_zero g, ?_⟩
    apply (𝒜 _).sum_mem
    intro i _
    by_cases hs : S = {i}
    · simp only [hs, if_true, sum_singleton]
      exact coeff_mem 𝒜 _ _
    · simp [hs]
  · funext S
    by_cases hs : S = ∅
    · subst S
      rw [diff_empty]
      simpa [basis_one_single,kConst] using he
    · rw [kConst,if_neg hs]
      apply sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · exact if_pos hi
      · rw [if_neg hi, basis_one_zero g, mul_zero, smul_zero]
        have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        rw [card_insert_of_notMem hi]
        omega

private def kd {k : ℕ} (a : Fin k → A) : KoszulChain A k →+ KoszulChain A k :=
  AddMonoidHom.mk' (koszulDiff a) fun x y => by
    funext S
    simp only [koszulDiff,Pi.add_apply,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_add,smul_add]

private lemma diff_scale {k : ℕ} (a : Fin k → A) (c : A) (x : KoszulChain A k) :
    koszulDiff a (c • x) = c • koszulDiff a x := by
  funext S
  simp only [koszulDiff,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  split
  · simp
  · rw [mul_left_comm (a i) c, mul_smul_comm]

private lemma homog_add {k : ℕ} {deg : Fin k → ℤ} {m : ℤ} {p : ℕ} {x y : KoszulChain A k}
    (hx : IsKoszulHomog 𝒜 deg m p x) (hy : IsKoszulHomog 𝒜 deg m p y) :
    IsKoszulHomog 𝒜 deg m p (x+y) :=
  fun S => ⟨fun h => by simp [(hx S).1 h,(hy S).1 h], (𝒜 _).add_mem (hx S).2 (hy S).2⟩

private lemma homog_neg {k : ℕ} {deg : Fin k → ℤ} {m : ℤ} {p : ℕ} {x : KoszulChain A k}
    (hx : IsKoszulHomog 𝒜 deg m p x) :
    IsKoszulHomog 𝒜 deg m p (-x) :=
  fun S => ⟨fun h => by simp [(hx S).1 h], (𝒜 _).neg_mem (hx S).2⟩

private lemma homog_scale {k : ℕ} {deg : Fin k → ℤ} {m n : ℤ} {p : ℕ}
    {c : A} {x : KoszulChain A k} (hc : c ∈ 𝒜 n) (hx : IsKoszulHomog 𝒜 deg (m-n) p x) :
    IsKoszulHomog 𝒜 deg m p (c • x) := by
  intro S
  refine ⟨fun h => by simp [(hx S).1 h], ?_⟩
  change c * x S ∈ _
  have hh := SetLike.mul_mem_graded hc (hx S).2
  convert hh using 2 <;> omega

private lemma ofList_range {k : ℕ} (a : Fin k → A) :
    Ideal.ofList (List.ofFn a) = Ideal.span (Set.range a) := by
  change Ideal.span {x : A | x ∈ List.ofFn a} = Ideal.span (Set.range a)
  rw [show {x : A | x ∈ List.ofFn a} = Set.range a by ext x; exact List.mem_ofFn]

private lemma take_base {k : ℕ} (a : Fin (k+1) → A) {i : ℕ} (hi : i ≤ k) :
    (List.ofFn a).take i = (List.ofFn (baseSeq a)).take i := by
  rw [List.ofFn_succ',List.concat_eq_append,List.take_append_of_le_length (by simpa using hi)]

private lemma take_last {k : ℕ} (a : Fin (k+1) → A) :
    (List.ofFn a).take k = List.ofFn (baseSeq a) := by
  rw [take_base a (le_refl k)]
  exact List.take_of_length_le (by simp)

private lemma acyclic {k : ℕ} (a : Fin k → A) (deg : Fin k → ℤ)
    (ha : ∀ i, a i ∈ 𝒜 (deg i)) (hreg : IsGradedWeaklyRegular 𝒜 a)
    (m : ℤ) (p : ℕ) (hp : 1 ≤ p) (z : KoszulChain A k)
    (hh : IsKoszulHomog 𝒜 deg m p z) (hz : koszulDiff a z = 0) :
    ∃ w : KoszulChain A k, IsKoszulHomog 𝒜 deg m (p+1) w ∧ koszulDiff a w = z := by
  induction k generalizing m p with
  | zero =>
    have h0 : z = 0 := by
      funext S
      have h : S = ∅ := Subsingleton.elim ..
      subst S
      exact (hh ∅).1 (by simp; omega)
    subst z
    exact ⟨0, by intro S; simp, (kd a).map_zero⟩
  | succ k ih =>
    let a₀ := baseSeq a
    let deg₀ := baseSeq deg
    let c := a (Fin.last k)
    let n := deg (Fin.last k)
    let x := kLeft z
    let b := kRight z
    have ha₀ (i : Fin k) : a₀ i ∈ 𝒜 (deg₀ i) := ha i.castSucc
    have hreg₀ : IsGradedWeaklyRegular 𝒜 a₀ := by
      intro i l y hy h
      have he : (List.ofFn a).take i.castSucc.val = (List.ofFn a₀).take i.val :=
        take_base a i.isLt.le
      rw [← he] at h ⊢
      exact hreg i.castSucc l y hy h
    have hs := (homog_split 𝒜 deg m p z).mp hh
    rw [dif_pos hp] at hs
    have hx : IsKoszulHomog 𝒜 deg₀ m p x := hs.1
    have hb : IsKoszulHomog 𝒜 deg₀ (m-n) (p-1) b := hs.2
    have hd₀ : koszulDiff a₀ x + c • b = 0 := by
      funext S
      have h := diff_left a z S
      rw [hz] at h
      exact h.symm
    have hdb : koszulDiff a₀ b = 0 := by
      funext S
      have h := diff_right a z S
      rw [hz] at h
      have he : kRight (0 : KoszulChain A (k+1)) S = 0 := by simp [kRight]
      rw [he] at h
      exact neg_eq_zero.mp h.symm
    have hpre : ∃ v, IsKoszulHomog 𝒜 deg₀ (m-n) p v ∧ koszulDiff a₀ v = b := by
      by_cases hlarge : 1 ≤ p-1
      · obtain ⟨v,hv,hdv⟩ := ih a₀ deg₀ ha₀ hreg₀ (m-n) (p-1) hlarge b hb hdb
        rw [show p-1+1 = p by omega] at hv
        exact ⟨v,hv,hdv⟩
      · have hp₁ : p=1 := by omega
        have hconst : kConst (b ∅) = b := by
          funext S
          by_cases hS : S = ∅
          · subst S; simp [kConst]
          · rw [kConst,if_neg hS, (hb S).1]
            rw [hp₁]
            simpa using hS
        have hdeg : b ∅ ∈ 𝒜 (m-n) := by simpa using (hb ∅).2
        have hprod : c * b ∅ ∈ Ideal.span (Set.range a₀) := by
          have hmem := (image_degree_one a₀ (koszulDiff a₀ x ∅)).mp ⟨x, fun S hS => (hx S).1 (by rwa [hp₁]),rfl⟩
          have he : koszulDiff a₀ x ∅ + c*b ∅ = 0 := congrFun hd₀ ∅
          have ee : c*b ∅ = -koszulDiff a₀ x ∅ := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using he)
          rw [ee]
          exact (Ideal.span (Set.range a₀)).neg_mem hmem
        have hi : b ∅ ∈ Ideal.span (Set.range a₀) := by
          have he : Ideal.ofList ((List.ofFn a).take (Fin.last k).val) = Ideal.span (Set.range a₀) := by
            change Ideal.ofList ((List.ofFn a).take k) = _
            rw [take_last,ofList_range]
          rw [← he] at hprod ⊢
          exact hreg (Fin.last k) _ _ hdeg hprod
        obtain ⟨v,hv,hdv⟩ := homog_image_one 𝒜 a₀ deg₀ ha₀ hdeg hi
        exact ⟨v,hp₁.symm ▸ hv,hdv.trans hconst⟩
    obtain ⟨v,hv,hdv⟩ := hpre
    have hcycle : koszulDiff a₀ (x + c • v) = 0 := by
      change kd a₀ (x + c • v) = 0
      rw [map_add]
      change koszulDiff a₀ x + koszulDiff a₀ (c • v) = 0
      rw [diff_scale, hdv]
      exact hd₀
    obtain ⟨u,hu,hdu⟩ := ih a₀ deg₀ ha₀ hreg₀ m p hp _ (homog_add 𝒜 hx (homog_scale 𝒜 (ha _) hv)) hcycle
    refine ⟨kJoin u (-v), ?_, ?_⟩
    · rw [homog_split,kLeft_join,kRight_join,dif_pos (by omega : 1 ≤ p+1)]
      exact ⟨hu,homog_neg 𝒜 hv⟩
    · apply kExt
      · funext S
        rw [diff_left,kLeft_join,kRight_join,hdu]
        change (x S + c * v S) + c * (-v S) = x S
        rw [mul_neg,add_neg_cancel_right]
      · funext S
        rw [diff_right,kRight_join]
        change -(kd a₀ (-v) S) = b S
        rw [map_neg]
        change -(-koszulDiff a₀ v S) = _
        rw [neg_neg,hdv]
end Acyclic

theorem OMA.solution : type_of% @OMA.S_mo_127288.main := by
  constructor
  · intro A inst 𝒜 ι k a deg ha
    refine ⟨?_, regular_equiv 𝒜 a deg ha, image_degree_one a, ?_⟩
    · exact koszul_model 𝒜 a deg ha
    · exact acyclic 𝒜 a deg ha
  · intro R inst D m q z hz hc
    rcases Nat.even_or_odd q with hq|hq
    · let F := evenAttach D hz hc hq
      refine ⟨F.ring, inferInstance, F.dga, F.incl, F.solve (b := 1) (by trivial) ?_ ?_ ?_ (even_low D hz hc hq)⟩
      · change (1:R) ∈ shPart D m (q+1) m (q+1)
        simpa [shPart] using D.one_mem
      · exact D.d_zero_deg D.one_mem
      · change z * 1 = z
        simp
    · let F := oddAttach D hz hc hq
      refine ⟨F.ring, inferInstance, F.dga, F.incl, F.solve (b := z) ?_ ?_ hc rfl (odd_low D hz hc hq)⟩
      · exact ⟨1,mul_one z⟩
      · change z ∈ shPart D 0 1 m (q+1)
        simpa [shPart] using hz
