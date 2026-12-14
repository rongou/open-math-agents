import OMAReductions.R_arxiv_1906_02538_R1

-- Step arxiv-1906.02538.R1.H3: hypothesis H3 of reduction arxiv-1906.02538.R1
-- Credit: @mrcoven94

namespace Ternary

-- We minimize the trace among integral forms with specified determinant and
-- represented values. Shearing any basis vector can then only increase its norm.

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  deriving DecidableEq

namespace Form

def q (M : Form) (x y z : ℤ) :=
  M.a*x^2 + M.b*y^2 + M.c*z^2 + 2*(M.d*y*z + M.e*x*z + M.f*x*y)

def det (M : Form) :=
  M.a*M.b*M.c + 2*M.d*M.e*M.f - M.a*M.d^2 - M.b*M.e^2 - M.c*M.f^2

def adj (M : Form) : Form :=
  ⟨M.b*M.c-M.d^2, M.a*M.c-M.e^2, M.a*M.b-M.f^2, M.e*M.f-M.a*M.d,
    M.f*M.d-M.b*M.e, M.d*M.e-M.c*M.f⟩

def Pos (M : Form) := ∀ x y z, M.q x y z ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0

theorem sylvester {a b c d e f : ℤ} (ha : 0 < a) (hb : 0 < a*b-f^2)
    (hc : 0 < det ⟨a,b,c,d,e,f⟩) : Pos ⟨a,b,c,d,e,f⟩ := by
  let M : Form := ⟨a,b,c,d,e,f⟩
  intro x y z h
  have H : (a*b-f^2)*(a*x+f*y+e*z)^2 + ((a*b-f^2)*y+(a*d-e*f)*z)^2 +
      a*M.det*z^2 ≤ 0 := by
    convert mul_nonpos_of_nonneg_of_nonpos hb.le
      (mul_nonpos_of_nonneg_of_nonpos ha.le h) using 1
    · rfl
    simp only [M, det, q]
    ring
  have hz : z = 0 := by
    by_contra hne
    have hpos := mul_pos (mul_pos ha hc) (sq_pos_of_ne_zero hne)
    exact (not_lt_of_ge H) (add_pos_of_nonneg_of_pos
      (add_nonneg (by positivity) (sq_nonneg _)) hpos)
  subst z
  simp only [mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at H
  have hy : y = 0 := by
    by_contra hne
    exact (not_lt_of_ge H) (add_pos_of_nonneg_of_pos (by positivity)
      (sq_pos_of_ne_zero (mul_ne_zero hb.ne' hne)))
  subst y
  simp only [mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at H
  refine ⟨?_, rfl, rfl⟩
  by_contra hne
  exact (not_lt_of_ge H) (mul_pos hb (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hne)))

def tr (M : Form) := M.a + M.b + M.c

-- Track a represented value of the adjugate as well as the original form.
def Good (D m p r : ℤ) (M : Form) :=
  M.Pos ∧ M.det = D ∧ (∃ x y z, M.q x y z = m) ∧
  (∃ x y z, M.q x y z % 2 = 1) ∧ ∃ x y z, M.adj.q x y z % p = r

def xy (M : Form) : Form := ⟨M.b,M.a,M.c,M.e,M.d,M.f⟩
def yz (M : Form) : Form := ⟨M.a,M.c,M.b,M.d,M.f,M.e⟩
def shear (M : Form) (i j : ℤ) : Form :=
  ⟨M.a,M.b,M.q i j 1,M.d+M.f*i+M.b*j,M.e+M.a*i+M.f*j,M.f⟩

variable {D m p r : ℤ} {M : Form}

theorem Good.xy (h : Good D m p r M) : Good D m p r M.xy := by
  obtain ⟨hp, hd, ⟨x,y,z,hq⟩, ⟨u,v,w,ho⟩, s,t,l,hs⟩ := h
  have eq (i j k) : M.xy.q i j k = M.q j i k := by simp only [Form.xy,q]; ring
  refine ⟨?_, ?_, ⟨y,x,z,by rw [eq,hq]⟩, ⟨v,u,w,by rw [eq,ho]⟩, t,s,l,?_⟩
  · intro i j k hk
    rw [eq] at hk
    obtain ⟨hj,hi,hl⟩ := hp _ _ _ hk
    exact ⟨hi,hj,hl⟩
  · rw [← hd]; simp only [Form.xy,det]; ring
  · rw [← hs]; congr 1; simp only [Form.xy,adj,q]; ring

theorem Good.yz (h : Good D m p r M) : Good D m p r M.yz := by
  obtain ⟨hp, hd, ⟨x,y,z,hq⟩, ⟨u,v,w,ho⟩, s,t,l,hs⟩ := h
  have eq (i j k) : M.yz.q i j k = M.q i k j := by simp only [Form.yz,q]; ring
  refine ⟨?_, ?_, ⟨x,z,y,by rw [eq,hq]⟩, ⟨u,w,v,by rw [eq,ho]⟩, s,l,t,?_⟩
  · intro i j k hk
    rw [eq] at hk
    obtain ⟨hi,hl,hj⟩ := hp _ _ _ hk
    exact ⟨hi,hj,hl⟩
  · rw [← hd]; simp only [Form.yz,det]; ring
  · rw [← hs]; congr 1; simp only [Form.yz,adj,q]; ring

set_option maxHeartbeats 800000 in
theorem Good.shear (h : Good D m p r M) (i j : ℤ) : Good D m p r (M.shear i j) := by
  obtain ⟨hp, hd, ⟨x,y,z,hq⟩, ⟨u,v,w,ho⟩, s,t,l,hs⟩ := h
  have eq (X Y Z) : (M.shear i j).q X Y Z = M.q (X+i*Z) (Y+j*Z) Z := by
    simp only [Form.shear,q]; ring
  refine ⟨?_, ?_, ⟨x-i*z,y-j*z,z,by simp only [eq,sub_add_cancel,hq]⟩,
    ⟨u-i*w,v-j*w,w,by simp only [eq,sub_add_cancel,ho]⟩, s,t,l+i*s+j*t,?_⟩
  · intro X Y Z hk
    rw [eq] at hk
    obtain ⟨hx,hy,hz⟩ := hp _ _ _ hk
    subst Z
    simpa using And.intro hx hy
  · rw [← hd]; simp only [Form.shear,det,q]; ring
  · rw [← hs]; congr 1; simp only [Form.shear,adj,q]; ring

theorem Pos.diag (h : M.Pos) : 0 < M.a ∧ 0 < M.b ∧ 0 < M.c := by
  have h₁ := h 1 0 0
  have h₂ := h 0 1 0
  have h₃ := h 0 0 1
  simp [q] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem minimum (h : Good D m p r M) :
    ∃ N, Good D m p r N ∧ N.a ≤ N.b ∧ N.b ≤ N.c ∧
      ∀ L, Good D m p r L → N.tr ≤ L.tr := by
  obtain ⟨s, ⟨N,hN,rfl⟩, hs⟩ := Int.exists_least_of_bdd
    (P := fun i => ∃ L, Good D m p r L ∧ L.tr = i)
    ⟨0,by rintro _ ⟨L,hL,rfl⟩; have := hL.1.diag; unfold tr; omega⟩ ⟨_,M,h,rfl⟩
  have finish (L : Form) (hl : Good D m p r L) (he : L.tr = N.tr)
      (h₁ : L.a ≤ L.b) (h₂ : L.b ≤ L.c) :
      Good D m p r L ∧ L.a ≤ L.b ∧ L.b ≤ L.c ∧ ∀ K, Good D m p r K → L.tr ≤ K.tr :=
    ⟨hl,h₁,h₂,fun K hk => he.le.trans (hs _ ⟨K,hk,rfl⟩)⟩
  by_cases h₁ : N.a ≤ N.b
  · by_cases h₂ : N.b ≤ N.c
    · exact ⟨_,finish N hN rfl h₁ h₂⟩
    by_cases h₃ : N.a ≤ N.c
    · exact ⟨_,finish _ hN.yz (by simp only [tr,yz]; omega) h₃ (by change N.c ≤ N.b; omega)⟩
    exact ⟨_,finish _ hN.yz.xy (by simp only [tr,yz,xy]; omega) (by change N.c ≤ N.a; omega) h₁⟩
  by_cases h₂ : N.a ≤ N.c
  · exact ⟨_,finish _ hN.xy (by simp only [tr,xy]; omega) (by change N.b ≤ N.a; omega) h₂⟩
  by_cases h₃ : N.b ≤ N.c
  · exact ⟨_,finish _ hN.xy.yz (by simp only [tr,xy,yz]; omega) h₃ (by change N.c ≤ N.a; omega)⟩
  exact ⟨_,finish _ hN.xy.yz.xy (by simp only [tr,xy,yz]; omega)
    (by change N.c ≤ N.b; omega) (by change N.b ≤ N.a; omega)⟩

-- The determinant estimate with doubled absolute off-diagonal entries.
set_option maxHeartbeats 600000 in
theorem bound {a b x y z : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h₁ : x ≤ b) (h₂ : y ≤ a) (h₃ : z ≤ a) :
    a*x^2 + b*y^2 + b*z^2 - x*y*z ≤ 2*a*b^2 ∧
    (x+y+z ≤ a+b → a*x^2 + b*y^2 + b*z^2 + x*y*z ≤ 2*a*b^2) := by
  have hb := ha.trans_le hab
  have base := mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hab)
  constructor
  · have hx' : 0 ≤ a*b-y*z := sub_nonneg.mpr (mul_le_mul h₂ (h₃.trans hab) hz ha.le)
    linarith only [base, mul_nonneg hx' (sub_nonneg.mpr h₁),
      mul_nonneg (mul_nonneg ha.le hx) (sub_nonneg.mpr h₁),
      mul_nonneg (mul_nonneg hb.le hy) (sub_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg hb.le hz) (sub_nonneg.mpr h₃),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃))]
  intro hs
  have aux (u : ℤ) (hu : 0 ≤ u) (hux : x ≤ b-u) (huy : y+z ≤ a+u)
      (huz : u ≤ a) (hprod : a*u ≤ y*z) :
      a*x^2 + b*y^2 + b*z^2 + x*y*z ≤ 2*a*b^2 := by
    linarith only [base, mul_nonneg (mul_nonneg hb.le hu) (sub_nonneg.mpr huz),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hux 2) ha.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hy hz) huy 2) hb.le,
      mul_le_mul_of_nonneg_right hux (mul_nonneg hy hz),
      mul_le_mul_of_nonneg_left hprod (add_nonneg hb.le hu)]
  rcases le_total (y+z) a with h|h
  · exact aux 0 le_rfl (by omega) (by omega) ha.le (by simpa using mul_nonneg hy hz)
  exact aux (y+z-a) (by omega) (by omega) (by omega) (by omega)
    (by linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)])

set_option maxHeartbeats 800000 in
theorem reduced (h : Good D m p r M) (hab : M.a ≤ M.b) (hbc : M.b ≤ M.c)
    (hs : ∀ L, Good D m p r L → M.tr ≤ L.tr) :
    2*|M.d| ≤ M.b ∧ 2*|M.e| ≤ M.a ∧ 2*|M.f| ≤ M.a ∧ M.a*M.b*M.c ≤ 2*D := by
  obtain ⟨ha,hb,_⟩ := h.1.diag
  have H (i j : ℤ) : 0 ≤ M.a*i^2 + M.b*j^2 + 2*(M.d*j+M.e*i+M.f*i*j) := by
    have := hs _ (h.shear i j)
    simp only [tr,shear,q] at this
    linarith
  have hd : 2*|M.d| ≤ M.b := by
    rcases abs_choice M.d with he|he <;> rw [he] <;> linarith [H 0 1,H 0 (-1)]
  have he : 2*|M.e| ≤ M.a := by
    rcases abs_choice M.e with he|he <;> rw [he] <;> linarith [H 1 0,H (-1) 0]
  have hf : 2*|M.f| ≤ M.a := by
    have h₁ := hs _ (h.yz.shear 1 0)
    have h₂ := hs _ (h.yz.shear (-1) 0)
    simp only [tr,yz,shear,q] at h₁ h₂
    rcases abs_choice M.f with h'|h' <;> rw [h'] <;> linarith
  refine ⟨hd,he,hf,?_⟩
  have ⟨B,C⟩ := bound ha hab (by positivity) (by positivity) (by positivity) hd he hf
  have slope : 0 ≤ (2*M.a*M.b-(2*|M.f|)^2)*(M.c-M.b) := by
    apply mul_nonneg _ (sub_nonneg.mpr hbc)
    nlinarith [pow_le_pow_left₀ (by positivity) hf 2]
  have key : M.a*(2*|M.d|)^2 + M.b*(2*|M.e|)^2 + M.b*(2*|M.f|)^2 -
      8*(M.d*M.e*M.f) ≤ 2*M.a*M.b^2 := by
    by_cases hp : 0 ≤ M.d*M.e*M.f
    · have hh := abs_of_nonneg hp
      rw [abs_mul,abs_mul] at hh
      rw [← hh]
      linarith only [B]
    have hh := abs_of_neg (lt_of_not_ge hp)
    rw [abs_mul,abs_mul] at hh
    have sum : 2*|M.d| + 2*|M.e| + 2*|M.f| ≤ M.a+M.b := by
      have h₁ := H 1 1
      have h₂ := H (-1) 1
      have h₃ := H 1 (-1)
      have h₄ := H (-1) (-1)
      rcases le_total 0 M.d with d|d <;> rcases le_total 0 M.e with e|e <;>
        rcases le_total 0 M.f with f|f <;>
        simp only [abs_of_nonneg, abs_of_nonpos, d,e,f] at hh ⊢ <;>
        linarith only [h₁,h₂,h₃,h₄,hh,hp]
    linarith only [C sum,hh]
  simp only [mul_pow,sq_abs] at key slope
  rw [← h.2.1]
  unfold det
  linarith only [slope,key]

end Form

open Form

-- Each row specifies the determinant, modulus, adjugate residue and last two
-- coefficients of the diagonal form. Its first coefficient is always one.
def rows : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(2,2,1,1,2), (3,3,1,1,3), (6,3,1,1,6), (6,3,2,2,3),
   (10,5,2,2,5), (10,5,3,2,5)]

def box (l u : ℤ) := (List.range (u-l+1).toNat).map fun (i : ℕ) => l + (i : ℤ)

theorem inside {l u x : ℤ} (h : l ≤ x) (h' : x ≤ u) : x ∈ box l u :=
  by
    unfold box
    rw [List.mem_map]
    exact ⟨(x-l).toNat, (by rw [List.mem_range]; omega), by omega⟩

def checkForm (M : Form) : Bool :=
  rows.all fun (D,p,r,b,c) =>
    if M.det = D ∧ (M.a % 2 = 1 ∨ M.b % 2 = 1 ∨ M.c % 2 = 1) ∧
        M ≠ ⟨1,b,c,0,0,0⟩ then
      (box 0 (p-1)).all fun x => (box 0 (p-1)).all fun y =>
        (box 0 (p-1)).all fun z => decide (M.adj.q x y z % p ≠ r)
    else true

set_option maxHeartbeats 4000000 in
theorem census :
    ((box 1 2).all fun a => (box a 4).all fun b =>
      (box b (20/(a*b))).all fun c =>
        (box (-(b/2)) (b/2)).all fun d => (box (-(a/2)) (a/2)).all fun e =>
          (box (-(a/2)) (a/2)).all fun f => checkForm ⟨a,b,c,d,e,f⟩) = true := by
  decide +kernel

theorem modQ (M : Form) (x y z p : ℤ) :
    M.q (x%p) (y%p) (z%p) ≡ M.q x y z [ZMOD p] := by
  have X := Int.mod_modEq x p
  have Y := Int.mod_modEq y p
  have Z := Int.mod_modEq z p
  unfold q
  exact ((((X.pow 2).mul_left _).add ((Y.pow 2).mul_left _)).add
    ((Z.pow 2).mul_left _)).add (((((Y.mul_left _).mul Z).add
      ((X.mul_left _).mul Z)).add ((X.mul_left _).mul Y)).mul_left _)

def Rep (a b c n : ℤ) := ∃ x y z : ℤ, a*x^2+b*y^2+c*z^2 = n

theorem classify {D m p r B C : ℤ} {M : Form} (h : Good D m p r M)
    (hr : (D,p,r,B,C) ∈ rows) : Rep 1 B C m := by
  have hd : D ≤ 10 ∧ 0 < p := by
    simp [rows] at hr
    omega
  obtain ⟨N,hN,hab,hbc,hs⟩ := minimum h
  obtain ⟨hd',he,hf,hprod⟩ := reduced hN hab hbc hs
  obtain ⟨ha,hb,hc⟩ := hN.1.diag
  have ba : N.a ≤ 2 := by
    by_contra! hn
    have h1 : 9 ≤ N.a*N.b := by nlinarith
    nlinarith
  have bb : N.b ≤ 4 := by
    by_contra! hn
    have h1 : 5 ≤ N.a*N.b := by nlinarith
    nlinarith
  have bc : N.c ≤ 20 / (N.a*N.b) := by
    rw [Int.le_ediv_iff_mul_le (by positivity), mul_comm]
    omega
  obtain ⟨_,hdet,⟨x,y,z,hq⟩,⟨i,j,k,ho⟩,u,v,w,hm⟩ := hN
  have odd : N.a % 2 = 1 ∨ N.b % 2 = 1 ∨ N.c % 2 = 1 := by
    by_contra! hn
    have aux (a x : ℤ) (he : a%2 ≠ 1) : 2 ∣ a*x^2 :=
      dvd_mul_of_dvd_left (by omega) _
    have := dvd_add (dvd_add (dvd_add (aux _ i hn.1) (aux _ j hn.2.1)) (aux _ k hn.2.2))
      (dvd_mul_right (2 : ℤ) (N.d*j*k+N.e*i*k+N.f*i*j))
    unfold q at ho
    omega
  have eq : N = ⟨1,B,C,0,0,0⟩ := by
    by_contra hn
    have hh := List.all_eq_true.mp census N.a (inside ha ba)
    have h₂ := List.all_eq_true.mp hh N.b (inside hab bb)
    have h₃ := List.all_eq_true.mp h₂ N.c (inside hbc bc)
    have bd (a x : ℤ) (hh : 2*|x| ≤ a) : x ∈ box (-(a/2)) (a/2) := by
      have := le_abs_self x
      have := neg_le_abs x
      apply inside <;> omega
    have h₄ := List.all_eq_true.mp h₃ N.d (bd _ _ hd')
    have h₅ := List.all_eq_true.mp h₄ N.e (bd _ _ he)
    have h₆ : checkForm N = true :=
      List.all_eq_true.mp h₅ N.f (bd _ _ hf)
    have T := List.all_eq_true.mp h₆ _ hr
    dsimp only at T
    rw [if_pos ⟨hdet,odd,hn⟩] at T
    have H (a : ℤ) : a%p ∈ box 0 (p-1) := inside (Int.emod_nonneg _ hd.2.ne')
      (by have := Int.emod_lt_of_pos a hd.2; omega)
    have t₁ := List.all_eq_true.mp T _ (H u)
    have t₂ := List.all_eq_true.mp t₁ _ (H v)
    exact (of_decide_eq_true (List.all_eq_true.mp t₂ _ (H w))) ((modQ N.adj u v w p).eq.trans hm)
  subst N
  exact ⟨x,y,z,by simpa [q] using hq⟩

-- Complete a binary minor A*P to a ternary form of determinant A*H.
-- The congruence for R ensures that the last diagonal entry is integral.
theorem complete {A N P H R : ℤ} (hc : IsCoprime A N)
    (h₁ : N ∣ P + A) (h₂ : P ∣ R^2 + H*N) :
    ∃ b u v w : ℤ, N*u = P+A ∧ (N*u-A)*(N*v-A*b^2)-(N*w-A*b)^2 = H*N := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨Q,hQ⟩ := h₂
  obtain ⟨s,t,ht⟩ := hc
  let b := -s*R
  let w := t*R
  have hw : N*w-A*b = R := by unfold w b; linear_combination R*ht
  have hv : N ∣ Q+A*b^2 := by
    apply (show IsCoprime N A from (show IsCoprime A N from ⟨s,t,ht⟩).symm).dvd_of_dvd_mul_left
    refine ⟨u*Q-H-w*(R-A*b),?_⟩
    linear_combination Q*hu + hQ + (R-A*b)*hw
  obtain ⟨v,hv⟩ := hv
  refine ⟨b,u,v,w,hu.symm,?_⟩
  rw [← hu,← hv,hw,add_sub_cancel_right,add_sub_cancel_right,← hQ]
  ring

set_option maxHeartbeats 600000 in
theorem construct {A N H P p r B C : ℤ} (ha : 0 < A) (hn : 0 < N) (hh : 0 < H)
    (hp : 0 < P) (hc : IsCoprime A N) (h₁ : N ∣ P+A) (h₂ : ∃ R : ℤ, P ∣ R^2+H*N)
    (ho : A*N % 2 = 1 ∨ (N%2 = 1 ∧ (P+A)%2 = 1) ∨ (N%2 = 0 ∧ (P+A)%4 = 2))
    (hr : A*P % p = r ∨ (p ∣ A ∧ N*H % p = r))
    (ht : (A*H,p,r,B,C) ∈ rows) : Rep 1 B C (A*N) := by
  obtain ⟨R,hR⟩ := h₂
  obtain ⟨b,u,v,w,hu,he⟩ := complete hc h₁ hR
  let M : Form := ⟨A*N,u,v,w,A*b,A⟩
  have hd : M.det = A*H := by
    apply mul_left_cancel₀ hn.ne'
    simp only [M,det]
    linear_combination A*he
  have hminor : A*N*u-A^2 = A*P := by linear_combination A*hu
  apply classify (M := M) _ ht
  refine ⟨sylvester (by positivity) (hminor.symm ▸ mul_pos ha hp)
    (hd.symm ▸ mul_pos ha hh),hd,⟨1,0,0,by simp [M,q]⟩,?_,?_⟩
  · rcases ho with h | ⟨h,h'⟩ | ⟨h,h'⟩
    · exact ⟨1,0,0,by simpa [M,q]⟩
    · refine ⟨0,1,0,?_⟩
      rw [← hu,Int.mul_emod,h] at h'
      simpa [M,q] using h'
    · refine ⟨0,1,0,?_⟩
      rw [← hu,Int.mul_emod] at h'
      simp [M,q]
      have hN : N%4 = 0 ∨ N%4 = 2 := by omega
      rcases hN with hN|hN <;> rw [hN] at h' <;> omega
  · rcases hr with h | ⟨h,h'⟩
    · exact ⟨0,0,1,by simpa [M,adj,q,hminor] using h⟩
    refine ⟨N,0,0,?_⟩
    have heq : (u*v-w^2)*N^2 = N*H+A*(v+u*b^2-2*b*w)*N := by
      linear_combination he
    have hz : A*(v+u*b^2-2*b*w)*N ≡ 0 [ZMOD p] :=
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
        |>.trans (Int.zero_emod p).symm
    simpa [M,adj,q,heq] using ((hz.add_left (N*H)).eq.trans (by simpa using h' :
      (N*H+0)%p = r))

-- The two moduli may share factors, in particular 3 for the form with coefficients 1,2,3.
theorem primeCRT {N L R A : ℕ} (hn : 0 < N) (hl : 0 < L)
    (ha : A.Coprime N) (hr : R.Coprime L) (hg : N.gcd L ∣ R+A) :
    ∃ P : ℕ, P.Prime ∧ P ≡ R [MOD L] ∧ N ∣ P+A := by
  let b := A*(N-1)
  have hb : b.Coprime N :=
    ha.mul_left ((Nat.coprime_self_sub_left hn).mpr (Nat.coprime_one_left _))
  have h0 : b+A ≡ 0 [MOD N] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨A,by unfold b; rw [← Nat.mul_succ, show (N-1).succ = N by omega, mul_comm]⟩
  have h : b ≡ R [MOD N.gcd L] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl A)
      ((h0.of_dvd (Nat.gcd_dvd_left _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hg).symm)
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder' h
  have hcop : c.Coprime (N*L) :=
    Nat.coprime_mul_iff_right.mpr ⟨hc.gcd_eq.trans hb, hc'.gcd_eq.trans hr⟩
  obtain ⟨P,_,hp,hP⟩ := Nat.forall_exists_prime_gt_and_modEq 2 (by positivity) hcop
  exact ⟨P,hp,(hP.of_dvd (dvd_mul_left _ _)).trans hc',
    Nat.modEq_zero_iff_dvd.mp ((((hP.of_dvd (dvd_mul_right _ _)).trans hc).add_right A).trans h0)⟩

def signQR (s R : ℕ) : ℤ := if s%4 = 3 ∧ R%4 = 3 then -1 else 1

def chi (a n : ℕ) := jacobiSym (-(a : ℤ)) (n % (4*a))

theorem chi_eq {a n s L : ℕ} (hn : Odd n) (hd : 4*a ∣ L) (h : n ≡ s [MOD L]) :
    jacobiSym (-(a : ℤ)) n = chi a s := by
  rw [jacobiSym.mod_right _ hn, Int.natAbs_neg, Int.natAbs_natCast]
  exact congrArg _ (show n % (4*a) = s % (4*a) from h.of_dvd hd)

-- Reciprocity replaces the symbol of n modulo P by that of -A modulo n.
-- Both remaining symbols depend only on residues modulo L.
theorem getRoot {n s P R L A H E : ℕ} (hp : P.Prime) (ho : Odd P) (hn : Odd n)
    (hL : 4 ∣ L) (hs : n ≡ s [MOD L]) (hr : P ≡ R [MOD L]) (hd : n ∣ P+A)
    (ha : 4*A ∣ L) (hh : 4*(H*E) ∣ L)
    (hj : chi (H*E) R * (signQR s R * chi A s) = 1) :
    ∃ x : ℤ, (P : ℤ) ∣ x^2 + H*(↑(E*n) : ℤ) := by
  have hP : (P : ℤ) ≡ -(A : ℤ) [ZMOD n] := by
    rw [Int.modEq_iff_dvd, sub_eq_add_neg, ← neg_add, dvd_neg, add_comm, ← Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr hd
  have h₁ : jacobiSym n P = signQR s R * chi A s := by
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hn) (Nat.odd_iff.mp ho),
      jacobiSym.mod_left' hP.eq, chi_eq hn ha hs,
      show n%4 = s%4 from hs.of_dvd hL, show P%4 = R%4 from hr.of_dvd hL]
    unfold signQR
    split <;> ring
  have hj' : jacobiSym (-(H : ℤ)*↑(E*n)) P = 1 := by
    rw [show -(H : ℤ)*↑(E*n) = -(↑(H*E) : ℤ) * n by push_cast; ring,
      jacobiSym.mul_left,chi_eq ho hh hr,h₁,hj]
  let _ : Fact P.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj'
  refine ⟨x.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp ?_⟩
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hx]
  ring

-- Each entry gives A,H,E,R,r. We construct the form with first coefficient A*E*n.
-- When the target is twice an odd number we can move the factor two into A.
abbrev ChoiceData := ℕ × ℕ × ℕ × ℕ × ℕ

-- The fields are B,C,t,p,L and the list of choices. The target is t*h*n
-- for the form with coefficients 1,B,C, where n is odd and h is one or two.
def plans : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ChoiceData) :=
  [(1,2,1,2,8,[(1,2,1,3,1)]),
   (2,3,1,3,24,[(1,6,1,11,2)]),
   (1,3,1,3,24,[(1,3,1,7,1),(1,3,2,1,1),(1,3,2,13,1)]),
   (1,3,3,3,24,[(3,1,1,1,1),(3,1,2,7,1),(3,1,2,11,1)]),
   (1,6,1,3,48,[(1,6,1,7,1),(1,6,2,1,1),(2,3,1,5,1),(2,3,1,11,1)]),
   (1,6,3,3,48,[(3,2,1,5,1),(6,1,1,1,1),(3,2,2,7,1),(6,1,1,7,1)]),
   (2,5,1,5,80,[(1,10,1,7,2),(2,5,1,1,2),(1,10,2,13,3),(2,5,1,11,2)]),
   (2,5,5,5,80,[(5,2,1,3,2),(5,2,1,3,3),(5,2,2,1,2),(5,2,2,1,3),
     (10,1,1,1,2),(10,1,1,3,2),(10,1,1,1,3),(10,1,1,3,3)])]

def allowed (B C t m : ℕ) : Bool :=
  if C = 2 ∨ (B = 2 ∧ C = 3) then decide (m%2 = 1)
  else if C = 5 then
    if t = 1 then decide (m%5 ≠ 0) else decide (m%5 = 1 ∨ m%5 = 4)
  else if t = 1 then decide (m%3 ≠ 0)
  else if C = 3 then decide (m%3 = 1) else decide (m%3 = 2)

-- The residue s is n modulo L. The checks include CRT compatibility,
-- parity, the adjugate residue and the sign in quadratic reciprocity.
def fits (B C t p L h s : ℕ) (v : ChoiceData) : Bool :=
  let (A,H,E,R,r) := v
  decide (0 < A ∧ 0 < H ∧ 0 < E ∧ A*E = t*h ∧
    (↑A*↑H,↑p,↑r,↑B,↑C) ∈ rows ∧
    4 ∣ L ∧ p ∣ L ∧ 4*A ∣ L ∧ 4*(H*E) ∣ L ∧
    R%2 = 1 ∧ R.Coprime L ∧ (E*s).Coprime A ∧ (E*s).gcd L ∣ R+A ∧
    (A*(E*s) % 2 = 1 ∨ ((E*s)%2 = 1 ∧ (R+A)%2 = 1) ∨ ((E*s)%2 = 0 ∧ (R+A)%4 = 2)) ∧
    (A*R%p = r ∨ (p ∣ A ∧ E*s*H%p = r)) ∧
    chi (H*E) R * (signQR s R * chi A s) = 1)

set_option maxHeartbeats 8000000 in
theorem coverage :
    (plans.all fun (B,C,t,p,L,vs) => decide (0 < L) &&
      [1,2].all fun h => (List.range L).all fun s =>
        if s%2 = 1 ∧ allowed B C t (h*s) then vs.any (fits B C t p L h s)
        else true) = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem realize {B C t p L h n s : ℕ} {v : ChoiceData} (hl : 0 < L) (hn : Odd n)
    (hs : n ≡ s [MOD L]) (hf : fits B C t p L h s v = true) :
    Rep 1 B C (↑(t*(h*n))) := by
  obtain ⟨A,H,E,R,r⟩ := v
  unfold fits at hf
  obtain ⟨ha,hh,he,hat,ht,h₄,hpL,hA,hH,hr,hc,hg,hdiv,ho,hm,hj⟩ := of_decide_eq_true hf
  have hN := hs.mul_left E
  have hn' : 0 < n := by have := Nat.odd_iff.mp hn; omega
  have hpos := Nat.mul_pos he hn'
  have hcop : A.Coprime (E*n) := Nat.coprime_comm.mp
    ((hN.of_dvd (dvd_trans (dvd_mul_left A 4) hA)).gcd_eq.trans hg : (E*n).Coprime A)
  rw [← hN.gcd_eq] at hdiv
  obtain ⟨P,hpr,hR,hPA⟩ := primeCRT hpos hl hcop hc hdiv
  have h₂ : 2 ∣ L := dvd_trans (by decide : 2 ∣ 4) h₄
  have hpo : Odd P := Nat.odd_iff.mpr ((show P%2 = R%2 from hR.of_dvd h₂).trans hr)
  have root := getRoot hpr hpo hn h₄ hs hR (dvd_trans (dvd_mul_left _ _) hPA) hA hH hj
  have odd : A*(E*n) % 2 = 1 ∨ ((E*n)%2 = 1 ∧ (P+A)%2 = 1) ∨
      ((E*n)%2 = 0 ∧ (P+A)%4 = 2) := by
    rw [show A*(E*n)%2 = A*(E*s)%2 from (hN.mul_left A).of_dvd h₂,
      show E*n%2 = E*s%2 from hN.of_dvd h₂,
      show (P+A)%2 = (R+A)%2 from (hR.add_right A).of_dvd h₂,
      show (P+A)%4 = (R+A)%4 from (hR.add_right A).of_dvd h₄]
    exact ho
  have res : A*P%p = r ∨ (p ∣ A ∧ E*n*H%p = r) := by
    rw [show A*P%p = A*R%p from (hR.mul_left A).of_dvd hpL,
      show E*n*H%p = E*s*H%p from (hN.mul_right H).of_dvd hpL]
    exact hm
  rw [← mul_assoc,← hat,mul_assoc,Nat.cast_mul]
  exact construct (by exact_mod_cast ha) (by exact_mod_cast hpos) (by exact_mod_cast hh)
    (by exact_mod_cast hpr.pos : 0 < (P : ℤ))
    (by rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]; exact hcop)
    (by exact_mod_cast hPA) root (by exact_mod_cast odd) (by exact_mod_cast res) ht

theorem core {B C t p L h n : ℕ} {vs : List ChoiceData}
    (hv : (B,C,t,p,L,vs) ∈ plans) (hh : h = 1 ∨ h = 2) (hn : Odd n)
    (ha : allowed B C t (h*n) = true) : Rep 1 B C (↑(t*(h*n))) := by
  have cov := List.all_eq_true.mp coverage _ hv
  obtain ⟨hl,hcov⟩ := Bool.and_eq_true_iff.mp cov
  have hL : 0 < L := of_decide_eq_true hl
  have hm : 2 ∣ L ∧ (C ≠ 2 → C ≠ 5 → 3 ∣ L) ∧ (C = 5 → 5 ∣ L) := by
    have all : (plans.all fun (_,c,_,_,l,_) =>
        decide (2 ∣ l ∧ (c ≠ 2 → c ≠ 5 → 3 ∣ l) ∧ (c = 5 → 5 ∣ l))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all _ hv)
  have hs := (Nat.mod_modEq n L).symm
  have hodd : n%L%2 = 1 := (show n%L%2 = n%2 from hs.symm.of_dvd hm.1).trans
    (Nat.odd_iff.mp hn)
  have hallowed : allowed B C t (h*(n%L)) = true := by
    have he (a : ℕ) (d : a ∣ L) : h*(n%L)%a = h*n%a := (hs.symm.mul_left h).of_dvd d
    unfold allowed at ha ⊢
    split_ifs at ha ⊢ <;> first
      | rwa [he 2 hm.1]
      | rwa [he 3 (hm.2.1 (by tauto) (by assumption))]
      | rwa [he 5 (hm.2.2 (by assumption))]
  have hc := List.all_eq_true.mp hcov h (by simp [hh])
  have hcase := List.all_eq_true.mp hc _ (List.mem_range.mpr (Nat.mod_lt n hL))
  rw [if_pos ⟨hodd,hallowed⟩] at hcase
  obtain ⟨v,_,hf⟩ := List.any_eq_true.mp hcase
  exact realize hL hn hs hf

def triples := plans.map fun (B,C,t,_,_,_) => (B,C,t)

-- Only powers of four need to be removed. All odd factors can stay in the CRT modulus.
theorem basic (B C t m : ℕ) (hv : (B,C,t) ∈ triples)
    (hm : 0 < m) (ha : allowed B C t m = true) : Rep 1 B C (↑t * (m : ℤ)) := by
  obtain ⟨⟨b,c,u,p,L,vs⟩,hplan,he⟩ := List.mem_map.mp hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hd : 4 ∣ m
    · obtain ⟨k,rfl⟩ := hd
      have hak : allowed b c u k = true := by
        unfold allowed at ha ⊢
        split_ifs at ha ⊢ <;> simp only [decide_eq_true_eq] at ha ⊢ <;> omega
      obtain ⟨x,y,z,hq⟩ := ih k (by omega) (by omega) hak
      refine ⟨2*x,2*y,2*z,?_⟩
      push_cast
      linear_combination 4*hq
    have h : ∃ h n : ℕ, (h = 1 ∨ h = 2) ∧ Odd n ∧ m = h*n := by
      by_cases ho : m%2 = 1
      · exact ⟨1,m,Or.inl rfl,Nat.odd_iff.mpr ho,by omega⟩
      exact ⟨2,m/2,Or.inr rfl,Nat.odd_iff.mpr (by omega),by omega⟩
    obtain ⟨h,n,hh,hn,rfl⟩ := h
    rw [← Nat.cast_mul]
    exact core hplan hh hn ha

theorem binaryMod {p b c x y z m : ℤ} (h : 1*x^2 + b*y^2 + c*z^2 = m)
    (hd : p ∣ c) : ((x%p)^2 + b*(y%p)^2)%p = m%p := by
  have hx := (Int.mod_modEq x p).pow 2
  have hy := (Int.mod_modEq y p).pow 2
  have hz := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (z^2))
  rw [one_mul] at h
  simpa only [add_zero,h] using ((hx.add (hy.mul_left b)).add hz.symm).eq

theorem splitSquare {p c m : ℤ} (hp : 0 < p) (hd : p ∣ c) (hm : m%p = 1)
    (ht : ((box 0 (p-1)).all fun x => (box 0 (p-1)).all fun y =>
      decide ((x^2+1*y^2)%p = 1 → x = 0 ∨ y = 0)) = true)
    (hr : Rep 1 1 c m) : Rep 1 c (p^2) m := by
  obtain ⟨x,y,z,hq⟩ := hr
  have h (a : ℤ) : a%p ∈ box 0 (p-1) := inside (Int.emod_nonneg _ hp.ne')
    (by have := Int.emod_lt_of_pos a hp; omega)
  have hxy := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht _ (h x)) _ (h y))
  rcases hxy ((binaryMod hq hd).trans hm) with hx|hy
  · obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero hx
    exact ⟨y,z,u,by linear_combination hq⟩
  obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero hy
  exact ⟨x,z,u,by linear_combination hq⟩

theorem divideForm {p b c m : ℤ} (hp : 0 < p)
    (ht : ((box 0 (p-1)).all fun x => (box 0 (p-1)).all fun y =>
      decide ((x^2+b*y^2)%p = 0 → x = 0 ∧ y = 0)) = true)
    (hr : Rep 1 b (p*c) (p*m)) : Rep c p (p*b) m := by
  obtain ⟨x,y,z,hq⟩ := hr
  have h (a : ℤ) : a%p ∈ box 0 (p-1) := inside (Int.emod_nonneg _ hp.ne')
    (by have := Int.emod_lt_of_pos a hp; omega)
  have hxy := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht _ (h x)) _ (h y))
  obtain ⟨hx,hy⟩ := hxy ((binaryMod hq (dvd_mul_right p c)).trans (Int.mul_emod_right p m))
  obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero hx
  obtain ⟨v,rfl⟩ := Int.dvd_of_emod_eq_zero hy
  refine ⟨z,u,v,mul_left_cancel₀ hp.ne' ?_⟩
  linear_combination hq

open OMA.S_arxiv_1906_02538

set_option maxHeartbeats 1200000 in
theorem tableRep {p l a b c m : ℕ} (ht : (p,l,a,b,c) ∈ table) (hp : p ≤ 5)
    (hm : 0 < m) (hl : m%p = l) : Rep a b c m := by
  have r112 (h : m%2 = 1) : Rep 1 1 2 m := by
    simpa using basic 1 2 1 m (by decide) hm (by simp [allowed,h])
  have r123 (h : m%2 = 1) : Rep 1 2 3 m := by
    simpa using basic 2 3 1 m (by decide) hm (by simp [allowed,h])
  have r124 (h : m%2 = 1) : Rep 1 2 4 m :=
    splitSquare (p := 2) (by decide) (by decide) (by exact_mod_cast h) (by decide) (r112 h)
  have r113 (h : m%3 ≠ 0) : Rep 1 1 3 m := by
    simpa using basic 1 3 1 m (by decide) hm (by simp [allowed,h])
  have r116 (h : m%3 ≠ 0) : Rep 1 1 6 m := by
    simpa using basic 1 6 1 m (by decide) hm (by simp [allowed,h])
  have r133 (h : m%3 = 1) : Rep 1 3 3 m := by
    apply divideForm (p := 3) (b := 1) (c := 1) (by decide) (by decide)
    simpa using basic 1 3 3 m (by decide) hm (by simp [allowed,h])
  have r139 (h : m%3 = 1) : Rep 1 3 9 m :=
    splitSquare (p := 3) (by decide) (by decide) (by exact_mod_cast h) (by decide)
      (r113 (by omega))
  have r169 (h : m%3 = 1) : Rep 1 6 9 m :=
    splitSquare (p := 3) (by decide) (by decide) (by exact_mod_cast h) (by decide)
      (r116 (by omega))
  have r233 (h : m%3 = 2) : Rep 2 3 3 m := by
    apply divideForm (p := 3) (b := 1) (c := 2) (by decide) (by decide)
    simpa using basic 1 6 3 m (by decide) hm (by simp [allowed,h])
  have r125 (h : m%5 ≠ 0) : Rep 1 2 5 m := by
    simpa using basic 2 5 1 m (by decide) hm (by simp [allowed,h])
  have r1510 (h : m%5 = 1 ∨ m%5 = 4) : Rep 1 5 10 m := by
    apply divideForm (p := 5) (b := 2) (c := 1) (by decide) (by decide)
    simpa using basic 2 5 5 m (by decide) hm (by simp [allowed,h])
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> norm_num at hp <;> norm_num
  all_goals
    first | apply r112 | apply r123 | apply r124 | apply r113 | apply r116 | apply r133
          | apply r139 | apply r169 | apply r233 | apply r125 | apply r1510
  all_goals omega

end Ternary

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H3 := by
  intro p l a b c ht hp x
  have bounds : 0 < l ∧ l < p := by
    have all : (OMA.S_arxiv_1906_02538.table.all fun (q,r,_,_,_) =>
        decide (0 < r ∧ r < q)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all _ ht)
  have h := Ternary.tableRep (m := p*x+l) ht hp (by omega)
    (by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt bounds.2])
  push_cast at h
  exact h
