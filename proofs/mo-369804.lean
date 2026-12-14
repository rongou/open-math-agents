import OMAStatements.S_mo_369804
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_369804
open scoped BigOperators

noncomputable instance (priority := 2000) {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    [Quiver V] (J : TwoSidedIdeal (PathAlgebra K V)) : SMul K (QuotAlg J) :=
  (instAlgebraQuotAlg J).toSMul

namespace Mo369804

abbrev Paths (V : Type) [Quiver V] := Σ u v : V, Quiver.Path u v

abbrev len {V : Type} [Quiver V] (x : Paths V) : ℕ := x.2.2.length

abbrev start {V : Type} [Quiver V] (x : Paths V) : V := x.1

abbrev stop {V : Type} [Quiver V] (x : Paths V) : V := x.2.1

abbrev vp {V : Type} [Quiver V] (v : V) : Paths V := ⟨v, v, Quiver.Path.nil⟩

abbrev pi {V : Type} [Quiver V] {u v : V} (p : Quiver.Path u v) : Paths V := ⟨u,v,p⟩

@[local simp] theorem len_vp {V : Type} [Quiver V] (v : V) : len (vp v) = 0 := rfl

theorem len_zero {V : Type} [Quiver V] {x : Paths V} (h : len x = 0) :
    x = vp (start x) := by
  obtain ⟨u,v,p⟩ := x
  cases p with
  | nil => rfl
  | cons p a =>
    change p.length + 1 = 0 at h
    omega

section
variable {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]

noncomputable def b (x : Paths V) : PathAlgebra K V := Finsupp.single x 1

noncomputable def vertex (v : V) : PathAlgebra K V := b (vp v)

theorem single_mul_single (x y : Paths V) (a c : K) :
    Finsupp.single x a * Finsupp.single y c = (a*c) • pathConcat x y := by
  change pathMulLin (Finsupp.single x a) (Finsupp.single y c) = _
  simp [pathMulLin, Finsupp.lsum_single, smul_smul]

theorem single_comp {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) (a c : K) :
    Finsupp.single (pi p) a * Finsupp.single (pi q) c =
      Finsupp.single (pi (p.comp q)) (a*c) := by
  rw [single_mul_single]
  simp [pi, pathConcat, Finsupp.smul_single]

theorem single_mismatch (x y : Paths V) (a c : K) (h : stop x ≠ start y) :
    Finsupp.single x a * Finsupp.single y c = 0 := by
  rcases x with ⟨u,v,p⟩
  rcases y with ⟨v',w,q⟩
  rw [single_mul_single]
  simp [pathConcat, show v ≠ v' from h]

theorem b_comp {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    (b (pi p) : PathAlgebra K V) * b (pi q) = b (pi (p.comp q)) := by
  simp [b, single_comp]

theorem b_smul (x : Paths V) (a : K) : a • b x = Finsupp.single x a := by
  simp [b, Finsupp.smul_single]

theorem vertex_left_single (v : V) (x : Paths V) (a : K) :
    vertex v * Finsupp.single x a = if v = start x then Finsupp.single x a else 0 := by
  rcases x with ⟨u,w,p⟩
  change _ = if v = u then _ else _
  split_ifs with h
  · subst v
    change Finsupp.single (pi (Quiver.Path.nil : Quiver.Path u u)) 1 *
      Finsupp.single (pi p) a = _
    rw [single_comp]; simp
  · exact single_mismatch _ _ _ _ h

theorem vertex_right_single (v : V) (x : Paths V) (a : K) :
    Finsupp.single x a * vertex v = if stop x = v then Finsupp.single x a else 0 := by
  rcases x with ⟨u,w,p⟩
  change _ = if w = v then _ else _
  split_ifs with h
  · subst v
    change Finsupp.single (pi p) a *
      Finsupp.single (pi (Quiver.Path.nil : Quiver.Path w w)) 1 = _
    rw [single_comp]; simp
  · exact single_mismatch _ _ _ _ h

theorem vertex_product (u v : V) :
    (vertex u : PathAlgebra K V) * vertex v = if u = v then vertex v else 0 :=
  vertex_left_single u (vp v) 1

theorem vertex_sum : (∑ v : V, vertex v : PathAlgebra K V) = 1 := rfl

theorem support_induction (f : PathAlgebra K V) (P : PathAlgebra K V → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ x ∈ f.support, P (Finsupp.single x (f x))) : P f := by
  classical
  rw [← Finsupp.sum_single f]
  exact Finset.sum_induction _ _ ha h0 hs

-- The length filtration detects vertex and arrow coefficients in admissible quotients.
def Long (n : ℕ) (f : PathAlgebra K V) : Prop :=
  ∀ x, len x < n → f x = 0

theorem Long.ge_of_mem {n : ℕ} {f : PathAlgebra K V} (h : Long n f)
    {x : Paths V} (hx : x ∈ f.support) : n ≤ len x :=
  Nat.le_of_not_gt fun hlt => Finsupp.mem_support_iff.mp hx (h x hlt)

theorem long_single (x : Paths V) (a : K) {n : ℕ} (h : n ≤ len x) :
    Long n (Finsupp.single x a) := by
  classical
  intro y hy
  exact Finsupp.single_eq_of_ne (by rintro rfl; omega)

theorem long_mul {n m : ℕ} {f g : PathAlgebra K V} (hf : Long n f) (hg : Long m g) :
    Long (n+m) (f*g) := by
  classical
  intro x hx
  refine support_induction f (fun a => (a*g) x = 0) (by simp) ?_ ?_
  · intro a c ha hc
    simp [add_mul, ha, hc]
  intro y hy
  refine support_induction g (fun c => (Finsupp.single y (f y)*c) x = 0) (by simp) ?_ ?_
  · intro a c ha hc
    simp [mul_add, ha, hc]
  intro z hz
  have hn := hf.ge_of_mem hy
  have hm := hg.ge_of_mem hz
  rcases y with ⟨u,v,p⟩
  rcases z with ⟨v',w,q⟩
  by_cases h : v = v'
  · subst v'
    change n ≤ p.length at hn
    change m ≤ q.length at hm
    change (Finsupp.single (pi p) _ * Finsupp.single (pi q) _ : PathAlgebra K V) x = 0
    rw [single_comp]
    refine long_single (pi (p.comp q)) _ ?_ x hx
    change n+m ≤ (p.comp q).length
    rw [Quiver.Path.length_comp]
    omega
  · rw [single_mismatch (pi p) (pi q) _ _ h]
    rfl

noncomputable def longIdeal (n : ℕ) : TwoSidedIdeal (PathAlgebra K V) :=
  TwoSidedIdeal.mk' {f | Long n f}
    (by intro x hx; rfl)
    (by intro f g hf hg x hx; change f x + g x = 0; rw [hf x hx, hg x hx, add_zero])
    (by intro f hf x hx; exact neg_eq_zero.mpr (hf x hx))
    (by intro f g hg; change Long n (f * g); simpa only [zero_add] using long_mul (n := 0)
          (f := f) (by intro x hx; omega) (show Long n g from hg))
    (by intro f g hf; change Long n (f * g); simpa only [add_zero] using long_mul (m := 0)
          (g := g) (show Long n f from hf) (by intro x hx; omega))

theorem mem_longIdeal (n : ℕ) (f : PathAlgebra K V) : f ∈ longIdeal n ↔ Long n f := by
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

theorem arrow_long : arrowIdeal K V ≤ longIdeal 1 := by
  apply TwoSidedIdeal.span_le.mpr
  rintro _ ⟨u,v,a,rfl⟩
  apply (mem_longIdeal _ _).2
  exact long_single (pi a.toPath) 1 (by simp [len, pi])

theorem pow_long (n : ℕ) : idealPow (arrowIdeal K V) n ≤ longIdeal n := by
  induction n with
  | zero =>
    intro f hf x hx
    omega
  | succ n ih =>
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨f,hf,g,hg,rfl⟩
    apply (mem_longIdeal _ _).2
    simpa only [Nat.add_comm n 1] using long_mul ((mem_longIdeal _ _).1 (arrow_long hf)) ((mem_longIdeal _ _).1 (ih hg))

theorem path_split_first {u v : V} (p : Quiver.Path u v) (hp : 0 < p.length) :
    ∃ (w : V) (a : u ⟶ w) (q : Quiver.Path w v), p = a.toPath.comp q := by
  induction p with
  | nil => simp at hp
  | cons p a ih =>
    by_cases h : p.length = 0
    · cases p with
      | nil => exact ⟨_, a, Quiver.Path.nil, rfl⟩
      | cons q b => simp at h
    · obtain ⟨w,b,q,rfl⟩ := ih (Nat.pos_of_ne_zero h)
      exact ⟨w,b,q.cons a,rfl⟩

theorem cast_path_pow {u v : V} (p : Quiver.Path u v) {n : ℕ} (h : n ≤ p.length) :
    (b (pi p) : PathAlgebra K V) ∈ idealPow (arrowIdeal K V) n := by
  induction n generalizing u v with
  | zero => exact TwoSidedIdeal.mem_top _
  | succ n ih =>
    obtain ⟨w,a,q,rfl⟩ := path_split_first p (by omega)
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at h
    rw [← b_comp]
    exact TwoSidedIdeal.subset_span
      ⟨_, TwoSidedIdeal.subset_span ⟨_,_,a,rfl⟩, _, ih q (by omega), rfl⟩

theorem long_pow {n : ℕ} {f : PathAlgebra K V} (h : Long n f) :
    f ∈ idealPow (arrowIdeal K V) n := by
  refine support_induction f (fun g => g ∈ idealPow (arrowIdeal K V) n)
    (TwoSidedIdeal.zero_mem _) (fun _ _ => TwoSidedIdeal.add_mem _) ?_
  rintro ⟨u,v,p⟩ hx
  rw [← b_smul, Algebra.smul_def]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (cast_path_pow p (h.ge_of_mem hx))


theorem left_coord (v : V) (f : PathAlgebra K V) (x : Paths V) :
    (vertex v * f : PathAlgebra K V) x = if v = start x then f x else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [mul_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single y a =>
    rw [vertex_left_single]
    by_cases h : y = x
    · subst y
      split_ifs <;> rfl
    · split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm h)]

theorem right_coord (v : V) (f : PathAlgebra K V) (x : Paths V) :
    (f * vertex v : PathAlgebra K V) x = if stop x = v then f x else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [add_mul, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single y a =>
    rw [vertex_right_single]
    by_cases h : y = x
    · subst y
      split_ifs <;> rfl
    · split_ifs <;> simp [Finsupp.single_eq_of_ne (Ne.symm h)]

noncomputable def diag (f : PathAlgebra K V) : PathAlgebra K V :=
  ∑ v, f (vp v) • vertex v

theorem vp_inj {u v : V} (h : vp u = vp v) : u = v := congrArg start h

theorem diag_coord (f : PathAlgebra K V) (v : V) : diag f (vp v) = f (vp v) := by
  classical
  simp only [diag, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp [vertex, b]
  · intro w hw h
    simp [vertex, b, Finsupp.single_eq_of_ne (show vp v ≠ vp w from fun h' => h (vp_inj h').symm)]
  · simp

theorem sub_diag_long (f : PathAlgebra K V) : Long 1 (f - diag f) := by
  intro x hx
  rw [len_zero (by omega : len x = 0), Finsupp.sub_apply, diag_coord, sub_self]

theorem mul_coord_left {f g : PathAlgebra K V} (x : Paths V) (h : Long (len x) g) :
    (f*g) x = f (vp (start x)) * g x := by
  classical
  have hz := long_mul (sub_diag_long f) h x (by omega)
  rw [sub_mul, Finsupp.sub_apply, sub_eq_zero] at hz
  rw [hz]
  simp only [diag, Finset.sum_mul, Algebra.smul_mul_assoc, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, left_coord]
  rw [Finset.sum_eq_single (start x)]
  · simp
  · intro v hv hne
    simp [hne]
  · simp

theorem mul_coord_right {f g : PathAlgebra K V} (x : Paths V) (h : Long (len x) f) :
    (f*g) x = f x * g (vp (stop x)) := by
  classical
  have hz := long_mul h (sub_diag_long g) x (by omega)
  rw [mul_sub, Finsupp.sub_apply, sub_eq_zero] at hz
  rw [hz]
  simp only [diag, Finset.mul_sum, Algebra.mul_smul_comm, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, right_coord]
  rw [Finset.sum_eq_single (stop x)]
  · simp [mul_comm]
  · intro v hv hne
    simp [Ne.symm hne]
  · simp

noncomputable def quot (I : TwoSidedIdeal (PathAlgebra K V)) :
    PathAlgebra K V →ₐ[K] QuotAlg I :=
  { I.ringCon.mk' with commutes' := fun _ => rfl }

theorem quot_surj (I : TwoSidedIdeal (PathAlgebra K V)) : Function.Surjective (quot I) := by
  intro z
  induction z using Quotient.inductionOn' with
  | _ x => exact ⟨x, rfl⟩

theorem quot_zero (I : TwoSidedIdeal (PathAlgebra K V)) (x : PathAlgebra K V) :
    quot I x = 0 ↔ x ∈ I := (RingCon.eq I.ringCon).trans (I.mem_iff x).symm

noncomputable def bv (I : TwoSidedIdeal (PathAlgebra K V)) (v : V) := quot I (vertex v)

noncomputable def bp (I : TwoSidedIdeal (PathAlgebra K V)) (x : Paths V) := quot I (b x)

theorem bv_mul (I : TwoSidedIdeal (PathAlgebra K V)) (u v : V) :
    bv I u * bv I v = if u = v then bv I v else 0 := by
  rw [bv, bv, ← map_mul, vertex_product]
  split_ifs <;> simp [bv]

theorem bv_sum (I : TwoSidedIdeal (PathAlgebra K V)) : ∑ v, bv I v = 1 := by
  simp only [bv, ← map_sum, vertex_sum, map_one]

theorem aug_eq_aux (I : TwoSidedIdeal (PathAlgebra K V)) (hi : I ≤ longIdeal 1)
    (v : V) {f g : PathAlgebra K V} (h : quot I f = quot I g) : f (vp v) = g (vp v) := by
  have hz : quot I (f-g) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (((mem_longIdeal _ _).1 (hi ((quot_zero I _).1 hz))) (vp v) (by simp))

noncomputable def aug (I : TwoSidedIdeal (PathAlgebra K V)) (hi : I ≤ longIdeal 1)
    (v : V) : QuotAlg I →+* K where
  toFun := Quotient.lift (fun f => f (vp v)) (fun _ _ h =>
    aug_eq_aux I hi v ((RingCon.eq I.ringCon).2 h))
  map_zero' := rfl
  map_one' := by
    classical
    change (1 : PathAlgebra K V) (vp v) = 1
    rw [← vertex_sum]
    simp only [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single v]
    · simp [vertex, b]
    · intro w hw h
      exact Finsupp.single_eq_of_ne (fun he => h (vp_inj he).symm)
    · simp
  map_add' x y := by
    obtain ⟨f,rfl⟩ := quot_surj I x
    obtain ⟨g,rfl⟩ := quot_surj I y
    rw [← map_add]
    rfl
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := quot_surj I x
    obtain ⟨g,rfl⟩ := quot_surj I y
    rw [← map_mul]
    exact mul_coord_left (vp v) (by intro x hx; simp at hx)

theorem aug_quot (I : TwoSidedIdeal (PathAlgebra K V)) (hi : I ≤ longIdeal 1)
    (v : V) (f : PathAlgebra K V) : aug I hi v (quot I f) = f (vp v) := rfl

theorem aug_bv (I : TwoSidedIdeal (PathAlgebra K V)) (hi : I ≤ longIdeal 1)
    (u v : V) : aug I hi u (bv I v) = if u = v then 1 else 0 := by
  classical
  rw [bv, aug_quot]
  by_cases h : u = v
  · subst u
    simp [vertex, b]
  · simp [h, vertex, b, Finsupp.single_eq_of_ne (fun he => h (vp_inj he))]

theorem nil_of_aug (I : TwoSidedIdeal (PathAlgebra K V))
    {m : ℕ} (hm : idealPow (arrowIdeal K V) m ≤ I) (hi : I ≤ longIdeal 1)
    (x : QuotAlg I) (hx : ∀ v, aug I hi v x = 0) : IsNilpotent x := by
  obtain ⟨f,rfl⟩ := quot_surj I x
  have hf : Long 1 f := by
    intro p hp
    rw [len_zero (by omega : len p = 0)]
    exact hx (start p)
  have hpow (n : ℕ) : Long n (f ^ n) := by
    induction n with
    | zero => intro p hp; omega
    | succ n ih =>
      rw [pow_succ]
      exact long_mul ih hf
  exact ⟨m, by rw [← map_pow]; exact (quot_zero I _).2 (hm (long_pow (hpow m)))⟩

theorem adm_long2 {I : TwoSidedIdeal (PathAlgebra K V)} (hi : IsAdmissible I) :
    I ≤ longIdeal 2 := by
  obtain ⟨m, hm, hl, hu⟩ := hi
  exact hu.trans (pow_long 2)

theorem adm_long {I : TwoSidedIdeal (PathAlgebra K V)} (hi : IsAdmissible I) :
    I ≤ longIdeal 1 :=
  fun _ hf => (mem_longIdeal _ _).2 (fun p hp => (mem_longIdeal _ _).1 (adm_long2 hi hf) p (by omega))

theorem idempotent_detected {I : TwoSidedIdeal (PathAlgebra K V)} (hi : IsAdmissible I)
    {x : QuotAlg I} (hx : x*x = x) (h : ∀ v, aug I (adm_long hi) v x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hi
  obtain ⟨n, hn⟩ := nil_of_aug I hm.2.1 _ x h
  have hp (k : ℕ) : x^(k+1) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hx]
  rw [← hp n, pow_succ, hn, zero_mul]

theorem coeff_quot_eq {I : TwoSidedIdeal (PathAlgebra K V)} (hi : I ≤ longIdeal 2)
    {f g : PathAlgebra K V} (h : quot I f = quot I g)
    (p : Paths V) (hp : len p < 2) : f p = g p := by
  have hz : quot I (f-g) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (((mem_longIdeal _ _).1 (hi ((quot_zero I _).1 hz))) p hp)

theorem coeff_ideal {I : TwoSidedIdeal (PathAlgebra K V)}
    {S : Set (PathAlgebra K V)} (hS : TwoSidedIdeal.span S = I)
    (hi : I ≤ longIdeal 2) (p : Paths V) (hp : len p = 2)
    (hzero : ∀ f ∈ S, f p = 0) {f : PathAlgebra K V} (hf : f ∈ I) : f p = 0 := by
  subst I
  induction hf using TwoSidedIdeal.span_induction with
  | mem f hf => exact hzero f hf
  | zero => rfl
  | add f g hf hg ihf ihg => simp [ihf, ihg]
  | neg f hf ih => simp [ih]
  | left_absorb f g hg ih =>
    rw [mul_coord_left p (by simpa only [hp] using (mem_longIdeal _ _).1 (hi hg)), ih, mul_zero]
  | right_absorb g f hf ih =>
    rw [mul_coord_right p (by simpa only [hp] using (mem_longIdeal _ _).1 (hi hf)), ih, zero_mul]


end
section
variable {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]

theorem quot_b (J : TwoSidedIdeal (PathAlgebra K V)) (x : Paths V) :
    quot J (b x) = bp J x := rfl

theorem bp_comp (J : TwoSidedIdeal (PathAlgebra K V)) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    bp J (pi p) * bp J (pi q) = bp J (pi (p.comp q)) := by
  rw [bp, bp, bp, ← map_mul, b_comp]

theorem bp_between (J : TwoSidedIdeal (PathAlgebra K V)) (x : Paths V) :
    bv J (start x) * bp J x * bv J (stop x) = bp J x := by
  simp only [bv, bp, ← map_mul]
  have hl := vertex_left_single (start x) x (1 : K)
  have hr := vertex_right_single (stop x) x (1 : K)
  simp at hl hr
  rw [b, hl, hr]

theorem bp_length_ne_zero (J : TwoSidedIdeal (PathAlgebra K V)) (h : J ≤ longIdeal 2)
    (x : Paths V) (hx : len x < 2) : bp J x ≠ 0 := by
  intro hz
  have he := (mem_longIdeal _ _).1 (h ((quot_zero J _).1 hz)) x hx
  simpa [b] using he

theorem aug_bp_zero (J : TwoSidedIdeal (PathAlgebra K V)) (h : J ≤ longIdeal 1)
    (x : Paths V) (hx : 0 < len x) (v : V) : aug J h v (bp J x) = 0 := by
  rw [bp, aug_quot]
  change (Finsupp.single x (1 : K)) (vp v) = 0
  exact Finsupp.single_eq_of_ne (fun he => by
    have := congrArg len he
    simp at this
    omega)

theorem peirce_induction (J : TwoSidedIdeal (PathAlgebra K V))
    {u v : V} {z : QuotAlg J} (hz : bv J u * z * bv J v = z)
    (P : QuotAlg J → Prop) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ a : K, ∀ x, P x → P (a • x))
    (hb : ∀ (q : Quiver.Path u v), P (bp J (pi q))) : P z := by
  obtain ⟨f,rfl⟩ := quot_surj J z
  rw [← hz]
  clear hz
  induction f using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg =>
    simp only [map_add, mul_add, add_mul]
    exact ha _ _ hf hg
  | single x a =>
    rw [bv, bv, ← map_mul, ← map_mul, vertex_left_single]
    split_ifs with h
    · rw [vertex_right_single]
      split_ifs with h'
      · obtain ⟨s,t,q⟩ := x
        change u = s at h
        change t = v at h'
        subst s
        subst t
        rw [← b_smul, map_smul (quot J)]
        exact hs _ _ (hb q)
      · simpa using h0
    · simpa using h0

theorem primitive (J : TwoSidedIdeal (PathAlgebra K V)) (hJ : IsAdmissible J)
    (v : V) (x y : QuotAlg J) (hx : x*x=x) (hy : y*y=y) (hxy : x*y=0)
    (hpx : bv J v*x=x) (hpy : bv J v*y=y) : x = 0 ∨ y = 0 := by
  classical
  by_cases h : aug J (adm_long hJ) v x = 0
  · left
    apply idempotent_detected hJ hx
    intro w
    by_cases hw : w = v
    · simpa [hw] using h
    · rw [← hpx, map_mul, aug_bv, if_neg hw, zero_mul]
  · right
    apply idempotent_detected hJ hy
    intro w
    by_cases hw : w = v
    · subst w
      exact (mul_eq_zero.mp (by simpa only [map_mul, map_zero] using (congrArg (aug J (adm_long hJ) v) hxy))).resolve_left h
    · rw [← hpy, map_mul, aug_bv, if_neg hw, zero_mul]

theorem basic (J : TwoSidedIdeal (PathAlgebra K V)) (hJ : IsAdmissible J)
    (e : QuotAlg J) (he : e*e=e) (he0 : e ≠ 0) : IsBasicIdempotent (QuotAlg J) e := by
  refine ⟨he,he0,?_⟩
  rintro ⟨u,v,hu,hu0,hv,hv0,huv,hvu,heu,hev,f,hadd,hmul⟩
  let uu : {x : QuotAlg J // u*x=x} := ⟨u,hu⟩
  let vv : {x : QuotAlg J // v*x=x} := ⟨v,hv⟩
  let y := f uu
  let z := f.symm vv
  have hzy : z.1 * y.1 = u := by
    let x : {x : QuotAlg J // u*x=x} :=
      ⟨z.1 * y.1, by rw [← mul_assoc, z.2]⟩
    have hx : x = uu := by
      apply f.injective
      apply Subtype.ext
      change (f x).1 = y.1
      rw [show (f x).1 = (f z).1 * y.1 from hmul z y.1]
      change (f (f.symm vv)).1 * y.1 = y.1
      rw [Equiv.apply_symm_apply]
      exact y.2
    exact congrArg Subtype.val hx
  apply hu0
  apply idempotent_detected hJ hu
  intro w
  let a := aug J (adm_long hJ) w
  change a u = 0
  by_cases h : a u = 0
  · exact h
  · have hv' : a v = 0 := (mul_eq_zero.mp (by rw [← map_mul, huv, map_zero])).resolve_left h
    have hy : a y.1 = 0 := by rw [← y.2, map_mul, hv', zero_mul]
    rw [← hzy, map_mul, hy, mul_zero]

noncomputable def diagonal (J : TwoSidedIdeal (PathAlgebra K V)) (a : V → K) : QuotAlg J :=
  ∑ v, a v • bv J v

theorem aug_smul (J : TwoSidedIdeal (PathAlgebra K V)) (h : J ≤ longIdeal 1)
    (v : V) (k : K) (z : QuotAlg J) : aug J h v (k • z) = k * aug J h v z := by
  obtain ⟨f,rfl⟩ := quot_surj J z
  rw [← map_smul (quot J), aug_quot, aug_quot]
  rfl

theorem aug_diag (J : TwoSidedIdeal (PathAlgebra K V)) (h : J ≤ longIdeal 1)
    (v : V) (a : V → K) : aug J h v (diagonal J a) = a v := by
  classical
  simp only [diagonal, map_sum, aug_smul, aug_bv]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw h
    simp [Ne.symm h]
  · simp

theorem quotient_smul_mul (J : TwoSidedIdeal (PathAlgebra K V)) (a : K) (x y : QuotAlg J) :
    (a • x) * y = a • (x*y) := Algebra.smul_mul_assoc a x y

theorem quotient_mul_smul (J : TwoSidedIdeal (PathAlgebra K V)) (a : K) (x y : QuotAlg J) :
    x * (a • y) = a • (x*y) := Algebra.mul_smul_comm a x y

theorem quotient_smul_zero (J : TwoSidedIdeal (PathAlgebra K V)) (a : K) :
    a • (0 : QuotAlg J) = 0 := by
  rw [Algebra.smul_def, mul_zero]

theorem quotient_smul_smul (J : TwoSidedIdeal (PathAlgebra K V)) (a c : K) (x : QuotAlg J) :
    a • (c • x) = (a*c) • x := by
  simp only [Algebra.smul_def, map_mul, mul_assoc]

theorem diagonal_mul_vertex (J : TwoSidedIdeal (PathAlgebra K V)) (a : V → K) (v : V) :
    diagonal J a * bv J v = a v • bv J v := by
  classical
  simp only [diagonal, Finset.sum_mul, quotient_smul_mul, bv_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw h
    simp [h]
  · simp

theorem vertex_mul_diagonal (J : TwoSidedIdeal (PathAlgebra K V)) (a : V → K) (v : V) :
    bv J v * diagonal J a = a v • bv J v := by
  classical
  simp only [diagonal, Finset.mul_sum, quotient_mul_smul, bv_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw h
    simp [Ne.symm h]
  · simp

theorem diagonal_mul (J : TwoSidedIdeal (PathAlgebra K V)) (a c : V → K) :
    diagonal J a * diagonal J c = diagonal J (fun v => a v * c v) := by
  change (∑ v, a v • bv J v) * diagonal J c = ∑ v, (a v * c v) • bv J v
  simp only [Finset.sum_mul, quotient_smul_mul, vertex_mul_diagonal, quotient_smul_smul]

theorem diagonal_zero (J : TwoSidedIdeal (PathAlgebra K V)) :
    diagonal J (fun _ => 0) = 0 := by simp [diagonal]

end

namespace Example

-- A third parallel path through the extra vertex encodes the coefficient two.
inductive W
  | src (i : Fin 2)
  | mid (j : Fin 2)
  | dst (k : Fin 2)
  | extra
  deriving DecidableEq, Fintype

open W

inductive E : W → W → Type
  | left (i j : Fin 2) : E (src i) (mid j)
  | right (j k : Fin 2) : E (mid j) (dst k)
  | leftExtra : E (src 0) extra
  | rightExtra : E extra (dst 0)

instance : Quiver W := ⟨E⟩

instance (u v : W) : Subsingleton (u ⟶ v) := by
  change Subsingleton (E u v)
  constructor
  intro a b
  cases a <;> cases b <;> rfl

instance (u v : W) : Finite (u ⟶ v) := Finite.of_subsingleton

abbrev left (i j : Fin 2) : Quiver.Path (src i) (mid j) := (Quiver.Path.nil.cons (E.left i j))

abbrev right (j k : Fin 2) : Quiver.Path (mid j) (dst k) := (Quiver.Path.nil.cons (E.right j k))

abbrev leftExtra : Quiver.Path (src 0) extra := (Quiver.Path.nil.cons (E.leftExtra))

abbrev rightExtra : Quiver.Path extra (dst 0) := (Quiver.Path.nil.cons (E.rightExtra))

abbrev p (i j k : Fin 2) : Paths W := pi ((left i j).cons (E.right j k))

abbrev px : Paths W := pi (leftExtra.comp rightExtra)

inductive Shape : {u v : W} → Quiver.Path u v → Prop
  | nil (u) : Shape (Quiver.Path.nil : Quiver.Path u u)
  | left (i j) : Shape (Example.left i j)
  | right (j k) : Shape (Example.right j k)
  | leftExtra : Shape Example.leftExtra
  | rightExtra : Shape Example.rightExtra
  | through (i j k) : Shape ((Example.left i j).cons (E.right j k))
  | throughExtra : Shape (Example.leftExtra.comp Example.rightExtra)

theorem path_shape {u v : W} (q : Quiver.Path u v) : Shape q := by
  induction q with
  | nil => exact .nil _
  | cons q a ih =>
    cases ih <;> cases a <;> first | exact Shape.through _ _ _ | constructor

theorem short (q : Paths W) : len q ≤ 2 := by
  obtain ⟨u,v,q⟩ := q
  cases path_shape q <;> first | exact (by decide : 0 ≤ 2) | exact (by decide : 1 ≤ 2) | exact le_rfl

def lastStart {V : Type} [Quiver V] (x : Paths V) : V :=
  match x with
  | ⟨u, _, .nil⟩ => u
  | ⟨_, _, @Quiver.Path.cons _ _ _ a _ _ _⟩ => a

theorem p_inj {i j k i' j' k' : Fin 2} (h : p i j k = p i' j' k') :
    i = i' ∧ j = j' ∧ k = k' := by
  exact ⟨W.src.inj (congrArg start h), W.mid.inj (congrArg lastStart h),
    W.dst.inj (congrArg stop h)⟩

theorem px_ne (i j k : Fin 2) : px ≠ p i j k := by
  intro h
  have he : extra = mid j := congrArg lastStart h
  cases he

def weight (i k : Fin 2) : ℚ := if i = 0 ∧ k = 0 then 2 else 1

theorem weight_ne (i k : Fin 2) : weight i k ≠ 0 := by
  unfold weight
  split_ifs <;> norm_num

abbrev PA := PathAlgebra ℚ W

noncomputable def rel (i k : Fin 2) : PA :=
  b (p i 1 k) - b (p i 0 k) - if i = 0 ∧ k = 0 then b px else 0

noncomputable def relx : PA := b px - b (p 0 0 0)

noncomputable def S : Set PA := Set.range (fun ik : Fin 2 × Fin 2 => rel ik.1 ik.2) ∪ {relx}

noncomputable def I : TwoSidedIdeal PA := TwoSidedIdeal.span S

theorem b_long (q : Paths W) {n : ℕ} (h : n ≤ len q) : Long n (b q : PA) :=
  long_single q 1 h

theorem gen_long {f : PA} (hf : f ∈ S) : Long 2 f := by
  classical
  have sub (a c : PA) (ha : Long 2 a) (hc : Long 2 c) : Long 2 (a-c) := by
    intro x hx
    simp [ha x hx, hc x hx]
  rcases hf with ⟨⟨i,k⟩,rfl⟩ | h
  · unfold rel
    apply sub _ _ (sub _ _ (b_long (p i 1 k) le_rfl) (b_long (p i 0 k) le_rfl))
    split_ifs
    · exact b_long px (by exact le_rfl)
    · intro x hx; rfl
  · obtain rfl : f = relx := h
    exact sub _ _ (b_long px le_rfl) (b_long (p 0 0 0) le_rfl)

theorem I_long : I ≤ longIdeal 2 :=
  TwoSidedIdeal.span_le.mpr fun _ h => (mem_longIdeal _ _).2 (gen_long h)

theorem I_adm : IsAdmissible I := by
  refine ⟨3, by decide, ?_, fun _ hf => long_pow ((mem_longIdeal _ _).1 (I_long hf))⟩
  intro f hf
  have he : f = 0 := Finsupp.ext fun q => (mem_longIdeal _ _).1 (pow_long 3 hf) q
    (Nat.lt_succ_of_le (short q))
  rw [he]
  exact TwoSidedIdeal.zero_mem _

theorem sign_three (x a c d : Paths W) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ((b a - b c - b d : PA) x) ∈ ({-1,0,1} : Set ℚ) := by
  classical
  simp only [b, Finsupp.sub_apply, Finsupp.single_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> subst_vars <;> first | contradiction | norm_num

theorem sign_two (x a c : Paths W) (hac : a ≠ c) :
    ((b a - b c : PA) x) ∈ ({-1,0,1} : Set ℚ) := by
  classical
  simp only [b, Finsupp.sub_apply, Finsupp.single_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> subst_vars <;> first | contradiction | norm_num

theorem I_sign : HasCoeffIn01Neg1 I := by
  refine ⟨S, rfl, ?_⟩
  intro f hf x
  rcases hf with ⟨⟨i,k⟩,rfl⟩ | h
  · have hne : p i 1 k ≠ p i 0 k := fun he => (by decide : (1 : Fin 2) ≠ 0) (p_inj he).2.1
    by_cases h : i = 0 ∧ k = 0
    · change (rel i k) x ∈ ({-1,0,1} : Set ℚ)
      rw [rel, if_pos h]
      exact sign_three x _ _ px hne (Ne.symm (px_ne i 1 k)) (Ne.symm (px_ne i 0 k))
    · change (rel i k) x ∈ ({-1,0,1} : Set ℚ)
      rw [rel, if_neg h, sub_zero]
      exact sign_two x _ _ hne
  · obtain rfl : f = relx := h
    exact sign_two _ _ _ (px_ne 0 0 0)

noncomputable def value (i k : Fin 2) : PA →ₗ[ℚ] ℚ where
  toFun f := f (p i 0 k) + weight i k * f (p i 1 k) +
      (if i = 0 ∧ k = 0 then f px else 0)
  map_add' f g := by
    simp only [Finsupp.add_apply]
    split_ifs <;> ring
  map_smul' a f := by
    simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem value_coeff (i k : Fin 2) (f : PA) :
    value i k f = f (p i 0 k) + weight i k * f (p i 1 k) +
      (if i = 0 ∧ k = 0 then f px else 0) := rfl

theorem value_basis (i k : Fin 2) (x : Paths W) :
    value i k (b x) =
      if x = p i 0 k then 1 else if x = p i 1 k then weight i k else if x = px ∧ i = 0 ∧ k = 0 then 1 else 0 := by
  classical
  have he (y : Paths W) : (b x : PA) y = if x=y then 1 else 0 := by
    by_cases h : x=y
    · subst y
      simp [b]
    · rw [if_neg h]
      exact Finsupp.single_eq_of_ne (Ne.symm h)
  rw [value_coeff, he, he, he]
  have hn : p i 0 k ≠ p i 1 k := fun he => (by decide : (0 : Fin 2) ≠ 1) (p_inj he).2.1
  by_cases h0 : x = p i 0 k
  · subst x
    simp [hn, Ne.symm (px_ne i 0 k)]
  · by_cases h1 : x = p i 1 k
    · subst x
      simp [h0, Ne.symm (px_ne i 1 k)]
    · simp only [if_neg h0, if_neg h1, mul_zero, add_zero, zero_add]
      by_cases hx : x = px
      · subst x
        simp only [if_pos rfl, true_and, if_true]
      · have hh : ¬ (x = px ∧ i = 0 ∧ k = 0) := fun h => hx h.1
        simp only [if_neg hx, if_neg hh]
        split_ifs <;> rfl

theorem value_p (i k j : Fin 2) :
    value i k (b (p i j k)) = if j = 0 then 1 else weight i k := by
  rw [value_basis]
  have h (a : Fin 2) : p i j k = p i a k ↔ j = a :=
    ⟨fun h => (p_inj h).2.1, fun h => by rw [h]⟩
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · simp
  · simp [h]

theorem value_gen (i k : Fin 2) {f : PA} (hf : f ∈ S) : value i k f = 0 := by
  classical
  rcases hf with ⟨⟨i',k'⟩,rfl⟩ | h
  · by_cases hsame : i' = i ∧ k' = k
    · rcases hsame with ⟨hi,hk⟩
      subst i'
      subst k'
      change value i k (rel i k) = 0
      simp only [rel, map_sub, value_p]
      have hnv (j : Fin 2) : px ≠ p i j k := px_ne _ _ _
      by_cases hx : i = 0 ∧ k = 0
      · rw [if_pos hx, value_basis, if_neg (hnv 0), if_neg (hnv 1)]
        have hh : px = px ∧ i = 0 ∧ k = 0 := ⟨rfl,hx⟩
        rw [if_pos hh]
        norm_num [weight, hx]
      · rw [if_neg hx]
        norm_num [weight, hx]
    · have hne (j a : Fin 2) : p i' j k' ≠ p i a k :=
        fun he => hsame ⟨(p_inj he).1, (p_inj he).2.2⟩
      have hnv (j : Fin 2) : p i' j k' ≠ px := (px_ne _ _ _).symm
      have hnx (j : Fin 2) : px ≠ p i j k := px_ne _ _ _
      change value i k (rel i' k') = 0
      unfold rel
      split_ifs with hx
      · have hy : ¬ (i = 0 ∧ k = 0) := fun hc => hsame ⟨hx.1.trans hc.1.symm,hx.2.trans hc.2.symm⟩
        simp [value_basis, hne, hnv, hnx, hy]
      · simp [value_basis, hne, hnv]
  · obtain rfl : f = relx := h
    have hnv (j : Fin 2) : px ≠ p i j k := px_ne _ _ _
    by_cases hsame : i = 0 ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := hsame
      simp [relx, value_basis, hnv]
    · have hne (j : Fin 2) : p 0 0 0 ≠ p i j k :=
        fun he => hsame ⟨(p_inj he).1.symm, (p_inj he).2.2.symm⟩
      simp [relx, value_basis, hnv, hne, hsame]

theorem value_left (i k : Fin 2) (f g : PA) (hg : Long 2 g) :
    value i k (f*g) = f (vp (src i)) * value i k g := by
  simp only [value_coeff]
  have hl (j : Fin 2) := mul_coord_left (f := f) (p i j k) hg
  rw [hl, hl]
  split_ifs with hx
  · obtain ⟨rfl,rfl⟩ := hx
    rw [mul_coord_left px hg]
    change _ = _ * (_ + _ + _)
    ring
  · change _ = _ * (_ + _ + 0)
    ring

theorem value_right (i k : Fin 2) (f g : PA) (hf : Long 2 f) :
    value i k (f*g) = value i k f * g (vp (dst k)) := by
  simp only [value_coeff]
  have hr (j : Fin 2) := mul_coord_right (g := g) (p i j k) hf
  rw [hr, hr]
  split_ifs with hx
  · obtain ⟨rfl,rfl⟩ := hx
    rw [mul_coord_right px hf]
    change _ = (_ + _ + _) * _
    ring
  · change _ = (_ + _ + 0) * _
    ring

theorem value_mem (i k : Fin 2) {f : PA} (hf : f ∈ I) : value i k f = 0 := by
  induction hf using TwoSidedIdeal.span_induction with
  | mem f hf => exact value_gen i k hf
  | zero => simp
  | add f g hf hg ihf ihg => simp [ihf, ihg]
  | neg f hf ih => simp [ih]
  | left_absorb f g hg ih =>
    rw [value_left _ _ _ _ ((mem_longIdeal _ _).1 (I_long hg)), ih, mul_zero]
  | right_absorb g f hf ih =>
    rw [value_right _ _ _ _ ((mem_longIdeal _ _).1 (I_long hf)), ih, zero_mul]

abbrev A := QuotAlg I

noncomputable abbrev Q := quot I

noncomputable abbrev Vtx := bv I

noncomputable abbrev B := bp I

noncomputable abbrev Aug := aug I (adm_long I_adm)

theorem p_nonzero (i j k : Fin 2) : B (p i j k) ≠ 0 := by
  intro h
  have hz := value_mem i k ((quot_zero I _).1 h)
  rw [value_p] at hz
  split_ifs at hz
  · exact one_ne_zero hz
  · exact weight_ne i k hz

theorem px_eq : B px = B (p 0 0 0) := by
  have h : relx ∈ I := TwoSidedIdeal.subset_span (Or.inr rfl)
  change Q (b px) = Q (b (p 0 0 0))
  simpa only [relx, map_sub, sub_eq_zero] using (quot_zero I _).2 h

theorem p_eq (i j k : Fin 2) :
    B (p i j k) = (if j = 0 then 1 else weight i k) • B (p i 0 k) := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · simp
  · have h : rel i k ∈ I := TwoSidedIdeal.subset_span (Or.inl ⟨(i,k), rfl⟩)
    have hq := (quot_zero I _).2 h
    simp only [rel, map_sub, sub_eq_zero] at hq
    change B (p i 1 k) - B (p i 0 k) = Q (if i = 0 ∧ k = 0 then b px else 0) at hq
    by_cases hx : i = 0 ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := hx
      rw [if_pos ⟨rfl,rfl⟩] at hq
      change B (p 0 1 0) - B (p 0 0 0) = B px at hq
      rw [px_eq] at hq
      have hh := sub_eq_iff_eq_add.mp hq
      change B (p 0 1 0) = (2 : ℚ) • B (p 0 0 0)
      rw [two_smul]
      exact hh
    · simp only [if_neg hx,map_zero,sub_eq_zero] at hq
      simpa [weight,hx] using hq

end Example

namespace Example
open W

noncomputable def e : A := 1 - Vtx extra

theorem aug_e (w : W) : Aug w e = if w = extra then 0 else 1 := by
  classical
  by_cases h : w = extra <;> simp [e, aug_bv, h]

theorem e_mul (w : W) (hw : w ≠ extra) : e * Vtx w = Vtx w := by
  simp [e, sub_mul, bv_mul, Ne.symm hw]

theorem mul_e (w : W) (hw : w ≠ extra) : Vtx w * e = Vtx w := by
  simp [e, mul_sub, bv_mul, hw]

theorem e_idem : e*e=e := by
  have hx : Vtx extra * Vtx extra = Vtx extra := by simp [bv_mul]
  have hz : Vtx extra * e = 0 := by simp [e, mul_sub, hx]
  calc
    e*e = 1*e - Vtx extra*e := sub_mul _ _ _
    _ = e := by rw [one_mul, hz, sub_zero]

theorem e_basic : IsBasicIdempotent A e :=
  basic I I_adm e e_idem (fun h => by
    have hh := congrArg (Aug (src 0)) h
    rw [aug_e, if_neg (by simp), map_zero] at hh
    exact one_ne_zero hh)

def level : W → ℕ
  | src _ => 0
  | mid _ => 1
  | dst _ => 2
  | extra => 1

abbrev Kept := {w : W // w ≠ extra}

abbrev ks (i : Fin 2) : Kept := ⟨src i, by simp⟩
abbrev km (j : Fin 2) : Kept := ⟨mid j, by simp⟩
abbrev kd (k : Fin 2) : Kept := ⟨dst k, by simp⟩

noncomputable def repOff : W → W → A
  | src i, mid j => B (pi (left i j))
  | mid j, dst k => B (pi (right j k))
  | src i, dst k => B (p i 0 k)
  | _, _ => 0

noncomputable def rep (u v : W) : A := if u = v then Vtx u else repOff u v

theorem rep_zero {u v : W} (hne : u ≠ v) (h : ¬ level u < level v) : rep u v = 0 := by
  rw [rep, if_neg hne]
  cases u <;> cases v <;> simp [repOff, level] at h ⊢

theorem line (u v : W) (hu : u ≠ extra) (hv : v ≠ extra) (z : A)
    (hz : Vtx u*z*Vtx v=z) : ∃ c : ℚ, z = c • rep u v := by
  refine peirce_induction I hz (fun z => ∃ c : ℚ, z = c • rep u v)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
    exact ⟨a+c, add_smul a c _ |>.symm⟩
  · rintro a _ ⟨c,rfl⟩
    exact ⟨a*c, quotient_smul_smul I a c _⟩
  · intro q
    cases path_shape q with
    | nil u => exact ⟨1, by simp [rep, bv, bp, vertex] <;> rfl⟩
    | left i j => exact ⟨1, by simp [rep,repOff]⟩
    | right j k => exact ⟨1, by simp [rep,repOff]⟩
    | leftExtra => exact (hv rfl).elim
    | rightExtra => exact (hu rfl).elim
    | through i j k =>
      refine ⟨if j = 0 then 1 else weight i k, ?_⟩
      change B (p i j k) = _
      rw [show rep (src i) (dst k) = B (p i 0 k) by simp [rep,repOff]]
      exact p_eq i j k
    | throughExtra =>
      refine ⟨1, ?_⟩
      change B px = (1 : ℚ) • rep (src 0) (dst 0)
      rw [one_smul]
      change B px = B (p 0 0 0)
      exact px_eq

theorem left_nonzero (i j : Fin 2) : B (pi (left i j)) ≠ 0 :=
  bp_length_ne_zero I I_long _ (show 1 < 2 by decide)

theorem right_nonzero (j k : Fin 2) : B (pi (right j k)) ≠ 0 :=
  bp_length_ne_zero I I_long _ (show 1 < 2 by decide)

theorem witness_mul (i j k : Fin 2) :
    B (pi (left i j)) * B (pi (right j k)) =
    (if j = 0 then 1 else weight i k) • B (p i 0 k) := by
  rw [bp_comp]
  exact p_eq i j k

theorem isUnit_of_aug_one (a : A) (ha : ∀ w, Aug w a = 1) : IsUnit a := by
  let t := 1-a
  have ht : ∀ w, Aug w t = 0 := fun w => by simp [t, ha w]
  obtain ⟨f,hf⟩ := quot_surj I t
  have hl : Long 1 f := by
    intro x hx
    rw [len_zero (by omega : len x = 0)]
    simpa only [← aug_quot I (adm_long I_adm) (start x), hf] using ht (start x)
  have hl' : Long 3 (f*f*f) := long_mul (long_mul hl hl) hl
  have hn : t*t*t=0 := by
    rw [← hf, ← map_mul, ← map_mul]
    apply (quot_zero I _).2
    have hh : f*f*f = 0 := Finsupp.ext fun x => hl' x (Nat.lt_succ_of_le (short x))
    rw [hh]
    exact TwoSidedIdeal.zero_mem _
  have he : a = 1-t := by simp [t]
  have hl : a*(1+t+t*t)=1 := by
    calc
      a*(1+t+t*t) = 1-(t*t*t) := by rw [he]; noncomm_ring
      _ = 1 := by rw [hn, sub_zero]
  have hr : (1+t+t*t)*a=1 := by
    calc
      (1+t+t*t)*a = 1-(t*t*t) := by rw [he]; noncomm_ring
      _ = 1 := by rw [hn, sub_zero]
  exact ⟨⟨a,1+t+t*t,hl,hr⟩,rfl⟩

end Example

namespace Example
open W

noncomputable def cornerIncl : CornerAlg A e e_basic.1 →ₗ[ℚ] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def conj (u : Aˣ) : A →ₗ[ℚ] A where
  toFun x := (↑u⁻¹ : A)*x*(↑u : A)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by rw [RingHom.id_apply, quotient_mul_smul, quotient_smul_mul]

theorem conj_apply (u : Aˣ) (x : A) : conj u x = (↑u⁻¹ : A)*x*(↑u : A) := rfl

theorem conj_inv (u : Aˣ) (x : A) : conj u⁻¹ (conj u x) = x := by
  simp [conj_apply, mul_assoc]

theorem conj_mul (u : Aˣ) (x y : A) : conj u (x*y) = conj u x * conj u y := by
  simp [conj_apply, mul_assoc]

section
variable {V : Type} [Fintype V] [DecidableEq V] [Quiver V]
variable (J : TwoSidedIdeal (PathAlgebra ℚ V))

structure Aligned where
  vertices : V ≃ Kept
  lin : QuotAlg J →ₗ[ℚ] A
  inj : Function.Injective lin
  mul : ∀ x y, lin (x*y) = lin x * lin y
  one : lin 1 = e
  vtx : ∀ v, lin (bv J v) = Vtx (vertices v).val
  onto : ∀ x, e*x*e=x → ∃ z, lin z=x

-- Conjugate the image of the vertex idempotents to diagonal idempotents.
set_option maxHeartbeats 1000000 in
theorem align (hJ : IsAdmissible J) (f : QuotAlg J ≃ₐ[ℚ] CornerAlg A e e_basic.1) :
    Nonempty (Aligned J) := by
  classical
  let F : QuotAlg J →ₗ[ℚ] A := cornerIncl.comp f.toLinearMap
  have hFinj : Function.Injective F := fun _ _ h => f.injective (Subtype.ext h)
  have hFmul (x y : QuotAlg J) : F (x*y) = F x * F y := congrArg Subtype.val (f.map_mul x y)
  have hF1 : F 1 = e := congrArg Subtype.val f.map_one
  have hFleft (x : QuotAlg J) : e * F x = F x := by
    rw [← hF1, ← hFmul, one_mul]
  have hFright (x : QuotAlg J) : F x * e = F x := by
    rw [← hF1, ← hFmul, mul_one]
  let X (v : V) := F (bv J v)
  have hXmul (v w : V) : X v * X w = if v = w then X w else 0 := by
    rw [← hFmul, bv_mul]
    split_ifs <;> simp [X]
  have hXsum : ∑ v, X v = e := by
    simp only [X, ← map_sum, bv_sum, hF1]
  let a (v : V) (w : W) := Aug w (X v)
  have haMul (v v' : V) (w : W) : a v w * a v' w = if v = v' then a v' w else 0 := by
    rw [← map_mul, hXmul]
    split_ifs <;> simp [a]
  have haSum (w : W) : ∑ v, a v w = Aug w e := by simp only [a, ← map_sum, hXsum]
  have ha0 (v : V) : a v extra = 0 := by
    have hh := congrArg (Aug extra) (hFleft (bv J v))
    rw [map_mul, aug_e, if_pos rfl, zero_mul] at hh
    exact hh.symm
  have ha01 (v : V) (w : W) : a v w = 0 ∨ a v w = 1 := by
    have hh := haMul v v w
    rw [if_pos rfl] at hh
    exact (mul_eq_zero.mp (show a v w * (a v w - 1) = 0 by rw [mul_sub, mul_one, hh, sub_self])).imp
      id sub_eq_zero.mp
  let g (v : V) := diagonal I (a v)
  have hgMul (v v' : V) : g v * g v' = if v = v' then g v' else 0 := by
    change diagonal I (a v) * diagonal I (a v') = _
    rw [diagonal_mul]
    by_cases h : v = v'
    · subst v'
      simp [haMul, g]
    · simp only [h, if_false, haMul, diagonal_zero]
  have hge (v : V) : g v * e = g v := by
    simp only [g, diagonal, Finset.sum_mul, quotient_smul_mul]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h : w = extra
    · subst w
      simp [ha0]
    · rw [mul_e _ h]
  let z := (1-e) + ∑ v, X v * g v
  have hzAug (w : W) : Aug w z = 1 := by
    simp only [z, map_add, map_sub, map_one, map_sum, map_mul, g, aug_diag]
    change 1 - Aug w e + ∑ v, a v w * a v w = 1
    have hh (v : V) : a v w * a v w = a v w := by simpa using haMul v v w
    simp only [hh, haSum]
    ring
  have hzComm : e*z = z*e := by
    have hf (v : V) : e * (X v * g v) = (X v * g v) * e := by
      have hl : e * X v = X v := hFleft (bv J v)
      rw [← mul_assoc, hl, mul_assoc, hge]
    have h1 : e*(1-e)=0 := by rw [mul_sub, mul_one, e_idem, sub_self]
    have h2 : (1-e)*e=0 := by rw [sub_mul, one_mul, e_idem, sub_self]
    simp only [z, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, hf, h1, h2]
  have hinter (v : V) : X v * z = z * g v := by
    have h1 : X v * (1-e) = 0 := by
      change F (bv J v) * (1-e) = 0
      rw [mul_sub, mul_one, hFright, sub_self]
    have h2 : (1-e)*g v = 0 := by
      have hh : e*g v = g v := by
        simp only [g, diagonal, Finset.mul_sum, quotient_mul_smul]
        apply Finset.sum_congr rfl
        intro w hw
        by_cases h : w = extra
        · subst w
          simp [ha0]
        · rw [e_mul _ h]
      rw [sub_mul, one_mul, hh, sub_self]
    simp only [z, mul_add, add_mul, h1, h2, zero_add, Finset.mul_sum, Finset.sum_mul,
      ← mul_assoc (X v), mul_assoc _ (g _), hXmul, hgMul]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single v]
    · simp
    · intro w hw h
      simp [h]
    · simp
    · intro w hw h
      simp [Ne.symm h]
    · simp
  obtain ⟨U,hU⟩ := isUnit_of_aug_one z hzAug
  let T : QuotAlg J →ₗ[ℚ] A := (conj U).comp F
  have hTinj : Function.Injective T := fun _ _ ht => hFinj (by
    have he := congrArg (conj U⁻¹) ht
    simpa only [T, LinearMap.comp_apply, conj_inv] using he)
  have hTmul (x y : QuotAlg J) : T (x*y) = T x * T y := by
    simp only [T, LinearMap.comp_apply, hFmul, conj_mul]
  have hTe : conj U e = e := by
    rw [conj_apply, mul_assoc, hU, hzComm, ← hU, ← mul_assoc]
    simp
  have hT1 : T 1 = e := by simp [T, hF1, hTe]
  have hgX (v : V) : T (bv J v) = g v := by
    change conj U (X v) = _
    rw [conj_apply, mul_assoc, hU, hinter, ← hU, ← mul_assoc]
    simp
  have hTe' : conj U⁻¹ e = e := by rw [← hTe, conj_inv, hTe]
  have hTonto (x : A) (hx : e*x*e=x) : ∃ q, T q=x := by
    have hy : e * conj U⁻¹ x * e = conj U⁻¹ x := by
      rw [← hTe', ← conj_mul, ← conj_mul, hx]
    obtain ⟨q,hq⟩ := f.surjective ⟨conj U⁻¹ x,hy⟩
    refine ⟨q,?_⟩
    have hq' : F q = conj U⁻¹ x := congrArg Subtype.val hq
    change conj U (F q) = _
    rw [hq']
    simpa only [inv_inv] using conj_inv U⁻¹ x
  have hExist (v : V) : ∃ w : Kept, a v w.val = 1 := by
    by_contra! h
    have hzero : ∀ w, Aug w (X v) = 0 := by
      intro w
      by_cases hw : w = extra
      · subst w; exact ha0 v
      · exact (ha01 v w).resolve_right (h ⟨w,hw⟩)
    have hxx : X v*X v=X v := by rw [hXmul, if_pos rfl]
    have hz := idempotent_detected I_adm hxx hzero
    have := hFinj (hz.trans (F.map_zero).symm)
    exact bp_length_ne_zero J (adm_long2 hJ) (vp v) (by simp) this
  choose sel hsel using hExist
  have hUnique (v : V) (w w' : Kept) (hw : a v w.val = 1) (hw' : a v w'.val = 1) :
      w = w' := by
    by_contra hne
    obtain ⟨x,hx⟩ := hTonto (Vtx w.val) (by rw [e_mul _ w.prop, mul_e _ w.prop])
    obtain ⟨y,hy⟩ := hTonto (Vtx w'.val) (by rw [e_mul _ w'.prop, mul_e _ w'.prop])
    have hne' : w.val ≠ w'.val := fun h => hne (Subtype.ext h)
    have hxx : x*x=x := hTinj (by rw [hTmul,hx,bv_mul,if_pos rfl])
    have hyy : y*y=y := hTinj (by rw [hTmul,hy,bv_mul,if_pos rfl])
    have hxy : x*y=0 := hTinj (by rw [hTmul,hx,hy,bv_mul,if_neg hne',map_zero])
    have hxp : bv J v*x=x := hTinj (by rw [hTmul,hgX,hx,diagonal_mul_vertex,hw,one_smul])
    have hyp : bv J v*y=y := hTinj (by rw [hTmul,hgX,hy,diagonal_mul_vertex,hw',one_smul])
    rcases primitive J hJ v x y hxx hyy hxy hxp hyp with he | he
    · exact bp_length_ne_zero I I_long (vp w.val) (by simp) (by rw [he, map_zero] at hx; exact hx.symm)
    · exact bp_length_ne_zero I I_long (vp w'.val) (by simp) (by rw [he, map_zero] at hy; exact hy.symm)
  have hi : Function.Injective sel := by
    intro v v' hv
    by_contra hne
    have hh := haMul v v' (sel v).val
    rw [if_neg hne, hsel, hv, hsel, one_mul] at hh
    exact one_ne_zero hh
  have hs : Function.Surjective sel := by
    intro w
    have h : ∃ v, a v w.val = 1 := by
      by_contra! h
      have hh := haSum w.val
      have hzero (v : V) : a v w.val = 0 := (ha01 v w.val).resolve_right (h v)
      simp only [hzero, Finset.sum_const_zero, aug_e, if_neg w.prop] at hh
      exact zero_ne_one hh
    obtain ⟨v,hv⟩ := h
    exact ⟨v,hUnique v _ _ (hsel v) hv⟩
  refine ⟨⟨Equiv.ofBijective sel ⟨hi,hs⟩, T, hTinj, hTmul, hT1, ?_, hTonto⟩⟩
  intro v
  change T (bv J v) = Vtx (sel v).val
  rw [hgX]
  change (∑ w, a v w • Vtx w) = _
  rw [Finset.sum_eq_single (sel v).val]
  · rw [hsel, one_smul]
  · intro w hw hne
    have hn : a v w ≠ 1 := by
      intro he
      by_cases hw' : w = extra
      · rw [hw', ha0] at he; exact zero_ne_one he
      · exact hne (congrArg Subtype.val (hUnique v ⟨w,hw'⟩ (sel v) he (hsel v)))
    rw [(ha01 v w).resolve_right hn, zero_smul]
  · simp

end
end Example

end Mo369804
namespace Mo369804
namespace Example
open W

section
variable {V : Type} [Fintype V] [DecidableEq V] [Quiver V]
variable {J : TwoSidedIdeal (PathAlgebra ℚ V)}

abbrev sv (D : Aligned J) (i : Fin 2) := D.vertices.symm (ks i)
abbrev mv (D : Aligned J) (j : Fin 2) := D.vertices.symm (km j)
abbrev dv (D : Aligned J) (k : Fin 2) := D.vertices.symm (kd k)

def lev (D : Aligned J) (v : V) := level (D.vertices v).val

@[local simp] theorem lev_s (D : Aligned J) (i : Fin 2) : lev D (sv D i) = 0 := by
  simp [lev, level]
@[local simp] theorem lev_m (D : Aligned J) (j : Fin 2) : lev D (mv D j) = 1 := by
  simp [lev, level]
@[local simp] theorem lev_d (D : Aligned J) (k : Fin 2) : lev D (dv D k) = 2 := by
  simp [lev, level]

theorem lin_bp_between (D : Aligned J) (x : Paths V) :
    Vtx (D.vertices (start x)).val * D.lin (bp J x) *
      Vtx (D.vertices (stop x)).val = D.lin (bp J x) := by
  rw [← D.vtx, ← D.vtx, ← D.mul, ← D.mul, bp_between]

set_option maxHeartbeats 800000 in
theorem arrow_scale (D : Aligned J) (hJ : IsAdmissible J) {u v : V} (ar : u ⟶ v) :
    ∃ c : ℚ, c ≠ 0 ∧ D.lin (bp J (pi ar.toPath)) =
      c • rep (D.vertices u).val (D.vertices v).val := by
  have hh := lin_bp_between D (pi ar.toPath)
  obtain ⟨c,hc⟩ := line (D.vertices u).val (D.vertices v).val (D.vertices u).prop
    (D.vertices v).prop (D.lin (bp J (pi ar.toPath))) hh
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, zero_smul] at hc
  exact bp_length_ne_zero J (adm_long2 hJ) (pi ar.toPath) (show 1 < 2 by decide)
    (D.inj (hc.trans (D.lin.map_zero).symm))

theorem arrow_up (D : Aligned J) (hJ : IsAdmissible J) {u v : V} (ar : u ⟶ v) :
    lev D u < lev D v := by
  obtain ⟨c,hc,he⟩ := arrow_scale D hJ ar
  by_contra hn
  change ¬ level (D.vertices u).val < level (D.vertices v).val at hn
  by_cases hw : (D.vertices u).val = (D.vertices v).val
  · let w := (D.vertices u).val
    let ψ : QuotAlg J →+* ℚ :=
      { toFun := fun x => Aug w (D.lin x)
        map_zero' := by rw [map_zero,map_zero]
        map_one' := by rw [D.one,aug_e,if_neg (D.vertices u).prop]
        map_add' := by intro x y; rw [map_add,map_add]
        map_mul' := by intro x y; rw [D.mul,map_mul] }
    have hAd := adm_long hJ
    obtain ⟨m, hm, hlo, hhi⟩ := hJ
    obtain ⟨n, hn⟩ := nil_of_aug J hlo hAd (bp J (pi ar.toPath))
      (fun v => aug_bp_zero J hAd (pi ar.toPath) (show 0<1 by decide) v)
    have hpow : ψ (bp J (pi ar.toPath)) ^ n = 0 := by rw [← map_pow,hn,map_zero]
    have hzero : ψ (bp J (pi ar.toPath)) = 0 := by
      by_contra hc
      exact pow_ne_zero n hc hpow
    change Aug w (D.lin (bp J (pi ar.toPath))) = 0 at hzero
    rw [he, rep, if_pos hw, aug_smul, aug_bv, if_pos rfl, mul_one] at hzero
    exact hc hzero
  · rw [rep_zero hw hn, quotient_smul_zero] at he
    exact bp_length_ne_zero J (adm_long2 hJ) (pi ar.toPath) (show 1<2 by decide)
      (D.inj (he.trans (D.lin.map_zero).symm))

theorem len_le_level (D : Aligned J) (hJ : IsAdmissible J) {u v : V} (q : Quiver.Path u v) :
    lev D u + q.length ≤ lev D v := by
  induction q with
  | nil => simp
  | cons p a ih =>
    have hu := arrow_up D hJ a
    change lev D u + (p.length + 1) ≤ _
    omega

theorem arrow_of_nonzero (D : Aligned J) (hJ : IsAdmissible J) {u v : V}
    (hd : lev D u + 1 = lev D v) (x : A) (hx : x ≠ 0)
    (hb : Vtx (D.vertices u).val * x * Vtx (D.vertices v).val = x) :
    Nonempty (u ⟶ v) := by
  have he : e*x*e=x := by
    calc
      e*x*e = e*(Vtx (D.vertices u).val*x*Vtx (D.vertices v).val)*e := by rw [hb]
      _ = (e*Vtx (D.vertices u).val)*x*(Vtx (D.vertices v).val*e) := by simp only [mul_assoc]
      _ = x := by rw [e_mul _ (D.vertices u).prop, mul_e _ (D.vertices v).prop, hb]
  obtain ⟨z,hz⟩ := D.onto x he
  have hz0 : z ≠ 0 := fun h => hx (by rw [← hz,h,map_zero])
  have hzv : bv J u * z * bv J v = z := D.inj (by rw [D.mul,D.mul,D.vtx,D.vtx,hz,hb])
  by_contra h
  apply hz0
  refine peirce_induction J hzv (fun t => t = 0) rfl
    (by intro a b ha hb; rw [ha,hb,add_zero])
    (by intro a b hb; rw [hb,quotient_smul_zero]) ?_
  intro q
  exfalso
  have hp := len_le_level D hJ q
  cases q with
  | nil => omega
  | cons p a =>
    cases p with
    | nil => exact h ⟨a⟩
    | cons p a' => simp only [Quiver.Path.length_cons] at hp; omega

theorem path_arrow_inj {u v : V} {a b : u ⟶ v} (h : pi a.toPath = pi b.toPath) : a = b := by
  injection h with h₁ h₂
  have h₃ : (⟨v,a.toPath⟩ : Σ w, Quiver.Path u w) = ⟨v,b.toPath⟩ := h₂
  injection h₃ with h₄ h₅
  have h₆ : a.toPath = b.toPath := h₅
  change Quiver.Path.nil.cons a = Quiver.Path.nil.cons b at h₆
  injection h₆

theorem arrow_unique (D : Aligned J) (hJ : IsAdmissible J) {u v : V} (a b' : u ⟶ v) : a = b' := by
  classical
  obtain ⟨c,hc,hca⟩ := arrow_scale D hJ a
  obtain ⟨d,hd,hdb⟩ := arrow_scale D hJ b'
  have he : d • bp J (pi a.toPath) = c • bp J (pi b'.toPath) := D.inj (by
    simp only [map_smul,D.lin.map_smul,hca,hdb,quotient_smul_smul,mul_comm d c])
  have hQ : quot J (d • b (pi a.toPath)) = quot J (c • b (pi b'.toPath)) := by
    simpa only [map_smul (quot J),bp] using he
  by_contra hn
  have he' := coeff_quot_eq (adm_long2 hJ) hQ (pi a.toPath) (show 1<2 by decide)
  have hp : pi a.toPath ≠ pi b'.toPath := fun h => hn (path_arrow_inj h)
  simp [b, Finsupp.smul_apply, Finsupp.single_eq_of_ne hp] at he'
  exact hd he'

abbrev LEdges (D : Aligned J) := ∀ i j : Fin 2, sv D i ⟶ mv D j
abbrev REdges (D : Aligned J) := ∀ j k : Fin 2, mv D j ⟶ dv D k

abbrev tgt (D : Aligned J) (L : LEdges D) (R : REdges D) (i j k : Fin 2) : Paths V :=
  pi ((L i j).toPath.comp (R j k).toPath)

theorem tgt_ne (D : Aligned J) (L : LEdges D) (R : REdges D) (i k : Fin 2) :
    tgt D L R i 0 k ≠ tgt D L R i 1 k := by
  intro h
  have h' : mv D 0 = mv D 1 := congrArg lastStart h
  have hh : (0 : Fin 2) = 1 := W.mid.inj (congrArg Subtype.val (D.vertices.symm.injective h'))
  exact (by decide : (0 : Fin 2) ≠ 1) hh

theorem tgt_two (D : Aligned J) (hJ : IsAdmissible J) (L : LEdges D) (R : REdges D)
    (i k : Fin 2) {s t : V} (q : Quiver.Path s t)
    (hs : s = sv D i) (ht : t = dv D k) (hq : 2 ≤ q.length) :
    ∃ j, pi q = tgt D L R i j k := by
  have hl := len_le_level D hJ q
  have hls : lev D s = 0 := (congrArg (lev D) hs).trans (lev_s D i)
  have hlt : lev D t = 2 := (congrArg (lev D) ht).trans (lev_d D k)
  rw [hls,hlt,zero_add] at hl
  cases q with
  | nil => simp at hq
  | @cons v w p a =>
    cases p with
    | nil => simp at hq
    | @cons v' w' p' a' =>
      cases p' with
      | nil =>
        subst_vars
        have h1 := arrow_up D hJ a'
        have h2 := arrow_up D hJ a
        rw [lev_s] at h1
        rw [lev_d] at h2
        have hlev : lev D v = 1 := by omega
        have hm : ∃ j, D.vertices v = km j := by
          let x := D.vertices v
          have hx := x.prop
          have hℓ : level x.val = 1 := hlev
          change ∃ j, x = km j
          rcases x with ⟨u,hu⟩
          cases u with
          | src _ => simp [level] at hℓ
          | mid j => exact ⟨j,rfl⟩
          | dst _ => simp [level] at hℓ
          | extra => exact (hu rfl).elim
        obtain ⟨j,hj⟩ := hm
        have hv : v = mv D j := D.vertices.injective (by simpa using hj)
        subst v
        rw [arrow_unique D hJ a' (L i j), arrow_unique D hJ a (R j k)]
        exact ⟨j,rfl⟩
      | cons p'' a'' =>
        simp only [Quiver.Path.length_cons] at hl
        omega

theorem cut_relation (D : Aligned J) (hJ : IsAdmissible J) (L : LEdges D) (R : REdges D)
    (i k : Fin 2) {r : PathAlgebra ℚ V} (hr : Long 2 r) :
    vertex (sv D i)*r*vertex (dv D k) =
      r (tgt D L R i 0 k) • b (tgt D L R i 0 k) +
      r (tgt D L R i 1 k) • b (tgt D L R i 1 k) := by
  classical
  let t (j : Fin 2) := tgt D L R i j k
  have hne := tgt_ne D L R i k
  apply Finsupp.ext
  intro x
  rw [right_coord, left_coord]
  change _ = (r (t 0) • b (t 0) + r (t 1) • b (t 1) : PathAlgebra ℚ V) x
  by_cases h0 : x = t 0
  · subst x
    simp [b, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, t, start, stop]
  by_cases h1 : x = t 1
  · subst x
    simp [b, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hne), t, start, stop]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,b,Finsupp.single_eq_of_ne h0,
    Finsupp.single_eq_of_ne h1,smul_zero,add_zero]
  split_ifs with hstop hstart
  · rcases x with ⟨u,v,q⟩
    change sv D i = u at hstart
    change v = dv D k at hstop
    subst u
    subst v
    by_cases hlen : q.length < 2
    · exact hr _ hlen
    · obtain ⟨j,hj⟩ := tgt_two D hJ L R i k q rfl rfl (by omega)
      have hh : j = 0 ∨ j = 1 := by omega
      rcases hh with rfl | rfl
      · exact (h0 hj).elim
      · exact (h1 hj).elim
  all_goals rfl

-- A signed generator with a nonzero coefficient on either path fixes the squared ratio.
theorem signed_paths (D : Aligned J) (hJ : IsAdmissible J) (hS : HasCoeffIn01Neg1 J)
    (L : LEdges D) (R : REdges D) (i k : Fin 2) (d0 d1 : ℚ) (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0)
    (h0 : D.lin (bp J (tgt D L R i 0 k)) = d0 • B (p i 0 k))
    (h1 : D.lin (bp J (tgt D L R i 1 k)) = d1 • B (p i 0 k)) :
    d0^2 = d1^2 := by
  classical
  obtain ⟨S,hS,hsign⟩ := hS
  let t (j : Fin 2) := tgt D L R i j k
  have hne : t 0 ≠ t 1 := tgt_ne D L R i k
  have hm : d1 • b (t 0) - d0 • b (t 1) ∈ J := by
    apply (quot_zero J _).1
    apply D.inj
    simp only [map_sub,map_smul (quot J),quot_b,map_smul D.lin,h0,h1,quotient_smul_smul,mul_comm d1 d0,
      sub_self,map_zero,t]
  obtain ⟨r,hr,hcoef⟩ : ∃ r ∈ S, r (t 0) ≠ 0 := by
    by_contra! h
    have hh := coeff_ideal hS (adm_long2 hJ) (t 0) (show 2=2 from rfl) h hm
    simp [b,Finsupp.smul_apply,Finsupp.single_eq_of_ne hne] at hh
    exact hd1 hh
  have hrJ : r ∈ J := hS ▸ TwoSidedIdeal.subset_span hr
  have hh : quot J (vertex (sv D i)*r*vertex (dv D k)) = 0 := by
    simp [map_mul,(quot_zero J r).2 hrJ]
  rw [cut_relation D hJ L R i k ((mem_longIdeal _ _).1 (adm_long2 hJ hrJ))] at hh
  have hh' := congrArg D.lin hh
  simp only [map_add,map_smul (quot J),quot_b,map_smul D.lin,h0,h1,quotient_smul_smul,map_zero,← add_smul] at hh'
  have hz : r (t 0)*d0 + r (t 1)*d1 = 0 := by
    by_contra hn
    have hh'' := congrArg (fun x : A => (r (t 0)*d0 + r (t 1)*d1)⁻¹ • x) hh'
    change (r (t 0)*d0 + r (t 1)*d1)⁻¹ • ((r (t 0)*d0 + r (t 1)*d1) • B (p i 0 k)) =
      (r (t 0)*d0 + r (t 1)*d1)⁻¹ • (0 : A) at hh''
    rw [quotient_smul_smul,inv_mul_cancel₀ hn,one_smul,quotient_smul_zero] at hh''
    exact p_nonzero i 0 k hh'' 
  have ha := hsign r hr (t 0)
  have hb := hsign r hr (t 1)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  have he : d0 = d1 ∨ d0 = -d1 := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      rw [ha,hb] at hz <;>
      first
      | exact (hcoef ha).elim
      | exact (hd0 (by linarith)).elim
      | left; linarith
      | right; linarith
  rcases he with h | h <;> rw [h] <;> ring

set_option maxHeartbeats 1000000 in
theorem no_presentation (D : Aligned J) (hJ : IsAdmissible J) (hJs : HasCoeffIn01Neg1 J) : False := by
  classical
  let L : LEdges D := fun i j => Classical.choice
    (arrow_of_nonzero D hJ (u := sv D i) (v := mv D j) (by simp) _ (left_nonzero i j)
      (by simpa [start, stop] using bp_between I (pi (left i j))))
  let R : REdges D := fun j k => Classical.choice
    (arrow_of_nonzero D hJ (u := mv D j) (v := dv D k) (by simp) _ (right_nonzero j k)
      (by simpa [start, stop] using bp_between I (pi (right j k))))
  have hL (i j : Fin 2) : ∃ c : ℚ, c ≠ 0 ∧
      D.lin (bp J (pi (L i j).toPath)) = c • B (pi (left i j)) := by
    simpa [rep,repOff] using arrow_scale D hJ (L i j)
  have hR (j k : Fin 2) : ∃ c : ℚ, c ≠ 0 ∧
      D.lin (bp J (pi (R j k).toPath)) = c • B (pi (right j k)) := by
    simpa [rep,repOff] using arrow_scale D hJ (R j k)
  choose a ha hLa using hL
  choose c hc hRc using hR
  let d (i j k : Fin 2) := a i j * c j k * (if j = 0 then 1 else weight i k)
  have hd (i j k : Fin 2) : d i j k ≠ 0 := by
    unfold d
    exact mul_ne_zero (mul_ne_zero (ha _ _) (hc _ _)) (by split_ifs <;> simp [weight_ne])
  have ht (i j k : Fin 2) :
      D.lin (bp J (tgt D L R i j k)) = d i j k • B (p i 0 k) := by
    rw [← bp_comp, D.mul, hLa, hRc, quotient_smul_mul, quotient_mul_smul, witness_mul]
    simp only [d, quotient_smul_smul, mul_assoc]
  have hs (i k : Fin 2) : d i 0 k ^ 2 = d i 1 k ^ 2 :=
    signed_paths D hJ hJs L R i k _ _ (hd i 0 k) (hd i 1 k) (ht i 0 k) (ht i 1 k)
  -- Taking opposite pairs cancels the eight arrow rescalings.
  have hprod0 : d 0 0 0 ^ 2 * d 1 0 1 ^ 2 = d 0 0 1 ^ 2 * d 1 0 0 ^ 2 := by
    norm_num [d]
    ring
  have hprod1 : d 0 1 0 ^ 2 * d 1 1 1 ^ 2 = 4 * (d 0 1 1 ^ 2 * d 1 1 0 ^ 2) := by
    norm_num [d,weight]
    ring
  rw [← hs 0 0, ← hs 1 1, ← hs 0 1, ← hs 1 0, hprod0] at hprod1
  have hzero : 3 * (d 0 0 1 ^ 2 * d 1 0 0 ^ 2) = 0 := by linarith
  exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (hd 0 0 1)) (pow_ne_zero _ (hd 1 0 0))) hzero

end
end Example


end Mo369804

open Mo369804 Mo369804.Example

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369804.main) := by
  intro h
  obtain ⟨V, fv, dv, qv, av, J, hJ, hJs, ⟨f⟩⟩ :=
    h ℚ W I I_adm I_sign e e_basic
  obtain ⟨D⟩ := align J hJ f.symm
  exact no_presentation D hJ hJs


