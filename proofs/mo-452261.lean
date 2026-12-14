import OMAStatements.S_mo_452261

namespace OMA
open S_mo_452261

abbrev Wp {R : Type} [CommRing R] (t : R) := 1 + ∑ i ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ), t ^ i
abbrev Vp {R : Type} [CommRing R] (t : R) := 1 + ∑ i ∈ ({5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22} : Finset ℕ), t ^ i
abbrev Np {R : Type} [CommRing R] (t : R) := ∑ i ∈ Finset.range 23, t ^ i
abbrev Ip {R : Type} [CommRing R] (t : R) := ∑ i ∈ ({1,3,5,7,9,11,13,15,17,19,21} : Finset ℕ), t ^ i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma rels {R : Type} [CommRing R] (t : R) (ht : t^23=1) : let w := Wp t; let n := Np t; let u := -1-t; let v := Ip t
    w*w=w-6+6*n ∧ u*v=1-n ∧ n*n=23*n ∧ n*w=12*n ∧ n*u=(-2)*n ∧ n*v=11*n ∧ -Vp t = w-1-n := by
  have red (n : ℕ) (hn : 23 ≤ n) : t ^ n = t ^ (n-23) := by rw [← Nat.sub_add_cancel hn, pow_add, ht, mul_one, Nat.add_sub_cancel]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Wp,Vp,Np,Ip,Finset.sum_range_succ,Finset.sum_insert] <;> ring_nf <;> try simp (disch := decide) only [red] <;> ring

noncomputable abbrev t0 := AdjoinRoot.root (cyclicRelation 23)
lemma t0_rel : t0 ^ 23 = 1 := by
  let f := AdjoinRoot.mk (cyclicRelation 23)
  apply sub_eq_zero.mp
  calc
    t0 ^ 23 - 1 = f (Polynomial.X ^ 23 - 1) := by rw [map_sub, map_pow, map_one]; rfl
    _ = 0 := AdjoinRoot.mk_self

abbrev pMat {R : Type} [CommRing R] (w n : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i=0 then (if j=0 then 4 else 2*w-n) else (if j=0 then w-1-n else -3)
lemma gen_eq : generatorMatrix = pMat (Wp t0) (Np t0) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := rels t0 t0_rel
  ext i j
  change (if i=0 then (if j=0 then 4 else 2*Wp t0-Np t0) else (if j=0 then -Vp t0 else -3)) = _
  rw [h]; rfl

lemma factor_of_trivial {R : Type} [CommRing R] (aug : R →+* ℤ) (P : Matrix (Fin 2) (Fin 2) R) (ht : P.trace = 1) (h : SameReducedClass P (0 : Matrix (Fin 0) (Fin 0) R)) : ∃ a b : Fin 2 → R, ∀ i j, a i * b j = P i j := by
  classical
  rcases h with ⟨r,s,U,V,hu,hv,_,_⟩
  change U*V = Matrix.fromBlocks P 0 0 (1 : Matrix (Fin r) (Fin r) R) at hu
  change V*U = Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) R) 0 0 (1 : Matrix (Fin s) (Fin s) R) at hv
  have htrace := Matrix.trace_mul_comm U V
  rw [hu,hv] at htrace
  simp [Matrix.trace, Matrix.fromBlocks, Matrix.diag, Fintype.sum_sum_type] at htrace
  simp [Matrix.trace, Matrix.diag] at ht
  rw [ht] at htrace
  have hcard : 1+r=s := by exact_mod_cast (show (1:ℤ)+r=s by simpa using congrArg aug htrace)
  let e : (Fin 1 ⊕ Fin r) ≃ (Fin 0 ⊕ Fin s) := (Fintype.card_eq.mp (by simpa using hcard)).some
  let f (i : Fin 2) : Fin 1 ⊕ Fin r → Fin 2 ⊕ Fin r := Sum.map (fun _ => i) id
  refine ⟨fun i => (U.submatrix (f i) e).det, fun j => (V.submatrix e (f j)).det, fun i j => ?_⟩
  rw [←Matrix.det_mul,Matrix.submatrix_mul_equiv,hu]
  let A : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => P i j
  have eq : (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin r) (Fin r) R)).submatrix (f i) (f j) = Matrix.fromBlocks A 0 0 (1 : Matrix (Fin r) (Fin r) R) := by ext (k|k) (l|l) <;> rfl
  rw [eq,Matrix.det_fromBlocks_zero₂₁]; simp [A]

abbrev Oq := QuadraticAlgebra ℤ (-6) 1
abbrev wq : Oq := ⟨0,1⟩
lemma quad_rel : wq*wq = wq-6 := by decide
abbrev fH {R : Type} [CommRing R] (w x : R) := x^11+(1-w)*x^10+(-2-w)*x^9-4*x^8+(w-4)*x^7+(2*w-3)*x^6+(2*w+1)*x^5+(3+w)*x^4+4*x^3+(3-w)*x^2-w*x-1

open Polynomial
noncomputable abbrev hpoly : Polynomial Oq := fH (C wq) X
lemma hpoly_mon : hpoly.Monic := by unfold hpoly fH; monicity!
lemma hpoly_deg : hpoly.natDegree = 11 := by unfold hpoly fH; compute_degree!
abbrev Tq := AdjoinRoot hpoly
noncomputable abbrev xq : Tq := AdjoinRoot.root hpoly
noncomputable abbrev Wq : Tq := algebraMap Oq Tq wq

lemma qrels : Wq*Wq=Wq-6 ∧ fH Wq xq=0 := by
  constructor
  · simpa only [_root_.map_mul, _root_.map_sub, _root_.map_ofNat] using congrArg (algebraMap Oq Tq) quad_rel
  · have h : (aeval xq) hpoly = 0 := (AdjoinRoot.aeval_eq hpoly).trans AdjoinRoot.mk_self
    simpa only [hpoly,fH, _root_.map_add, _root_.map_sub, _root_.map_pow, _root_.map_mul, _root_.map_neg, _root_.map_one, _root_.map_ofNat, aeval_X, aeval_C, Wq] using h

lemma qnorm (a : Oq) : Algebra.norm Oq (algebraMap Oq Tq a) = a^11 := by
  have := hpoly_mon.free_adjoinRoot
  rw [Algebra.norm_algebraMap, (AdjoinRoot.powerBasis' hpoly_mon).finrank, AdjoinRoot.powerBasis'_dim,hpoly_deg]

set_option maxHeartbeats 2000000 in
lemma ext_rel {R : Type} [CommRing R] (x w : R) (hw : w*w=w-6) (h : fH w x = 0) : Np x=0 ∧ Wp x=w ∧ x^23=1 := by
  change x^11+(1-w)*x^10+(-2-w)*x^9-4*x^8+(w-4)*x^7+(2*w-3)*x^6+(2*w+1)*x^5+(3+w)*x^4+4*x^3+(3-w)*x^2-w*x-1=0 at h
  refine ⟨?_,?_,?_⟩ <;> norm_num [Wp,Np,Finset.sum_range_succ,Finset.sum_insert] <;> grind only

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma bounded_check (x y : ℤ) (h : x*x+x*y+6*y*y=2048) : 2 ∣ x := by
  have hx : x*x ≤ 2209 := by nlinarith [sq_nonneg (12*y+x)]
  have hy : y*y ≤ 361 := by nlinarith [sq_nonneg (2*x+y)]
  have lb : -47 ≤ x ∧ x ≤ 47 := by constructor <;> by_contra! hn <;> nlinarith
  have lc : -19 ≤ y ∧ y ≤ 19 := by constructor <;> by_contra! hn <;> nlinarith
  have check : ∀ i : Fin 95, ∀ j : Fin 39, let a : ℤ := (i:ℕ)-47; let b : ℤ := (j:ℕ)-19; a*a+a*b+6*b*b=2048 → a%2=0 := by decide
  let i : Fin 95 := ⟨(x+47).toNat,by omega⟩
  let j : Fin 39 := ⟨(y+19).toNat,by omega⟩
  have hh := check i j
  dsimp [i,j] at hh
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hh
  exact Int.dvd_of_emod_eq_zero (by simpa using hh (by simpa using h))

lemma gcd_step (a b c d : ℕ) (h0 : a*b=16^11) (h1 : a*d=24^11) (h2 : c*b=6^11) : b=2048 := by
  have hA := Nat.dvd_gcd (h0 ▸ dvd_mul_right a b) (h1 ▸ dvd_mul_right a d)
  have hB := Nat.dvd_gcd (h0 ▸ dvd_mul_left b a) (h2 ▸ dvd_mul_left b c)
  norm_num at hA hB h0
  have la := Nat.le_of_dvd (by decide) hA
  have lb := Nat.le_of_dvd (by decide) hB
  by_contra! hn
  nlinarith [Nat.mul_le_mul la (show b ≤ 2047 by omega)]

lemma no_quad (a b c d : Oq) (h0 : a*b = 4^11) (h1 : a*d = (2*wq)^11) (h2 : c*b = (wq-1)^11) : False := by
  let F (z : Oq) := z.norm.natAbs
  have fm (x y : Oq) : F (x*y)=F x * F y := by simp [F,Int.natAbs_mul]
  have hB := gcd_step (F a) (F b) (F c) (F d) ((fm _ _).symm.trans ((congrArg F h0).trans (by decide))) ((fm _ _).symm.trans ((congrArg F h1).trans (by decide))) ((fm _ _).symm.trans ((congrArg F h2).trans (by decide)))
  change b.norm.natAbs = 2048 at hB
  rw [QuadraticAlgebra.norm_def] at hB
  have pos : 0 ≤ b.re*b.re+1*b.re*b.im-(-6)*b.im*b.im := by nlinarith [sq_nonneg (2*b.re+b.im), sq_nonneg b.im]
  have hv := Int.natAbs_of_nonneg pos
  rw [hB] at hv
  have he : 2 ∣ b.re := bounded_check b.re b.im (by
    calc
      _ = b.re*b.re+1*b.re*b.im-(-6)*b.im*b.im := by ring
      _ = ((2048 : ℕ) : ℤ) := hv.symm
      _ = _ := by rfl)
  obtain ⟨k,hk⟩ := he
  have hz : 2 ∣ (c*b).re := by
    rw [QuadraticAlgebra.re_mul,hk]; exact ⟨c.re*k-3*c.im*b.im, by ring⟩
  rw [h2] at hz
  exact (by decide : ¬ (2 : ℤ) ∣ ((wq-1)^11).re) hz

lemma not_triv : ¬ SameReducedClass generatorMatrix (0 : Matrix (Fin 0) (Fin 0) (CyclicRing 23)) := by
  intro H
  let aug : CyclicRing 23 →+* ℤ := AdjoinRoot.lift (RingHom.id _) 1 (by simp [cyclicRelation])
  rw [gen_eq] at H
  obtain ⟨a,b,h⟩ := factor_of_trivial aug _ (by norm_num [pMat,Matrix.trace,Matrix.diag]) H
  obtain ⟨hn,hw,hx⟩ := ext_rel xq Wq qrels.1 qrels.2
  let f : CyclicRing 23 →+* Tq := AdjoinRoot.lift (Int.castRingHom Tq) xq (by simp [cyclicRelation,eval₂_sub,eval₂_pow,hx])
  have hfx : f t0 = xq := AdjoinRoot.lift_root _
  have hw' : f (Wp t0) = Wq := by simpa only [Wp,_root_.map_add,_root_.map_one,map_sum,_root_.map_pow,hfx] using (show Wp xq = Wq from hw)
  have hn' : f (Np t0) = 0 := by simpa only [Np,map_sum,_root_.map_pow,hfx] using hn
  let N := Algebra.norm Oq (S := Tq)
  have take (i j : Fin 2) (z : Oq) (he : f (pMat (Wp t0) (Np t0) i j) = algebraMap Oq Tq z) : N (f (a i)) * N (f (b j)) = z^11 := by
    rw [← _root_.map_mul, ← _root_.map_mul, h, he]; exact qnorm _
  apply no_quad (N (f (a 0))) (N (f (b 0))) (N (f (a 1))) (N (f (b 1)))
  · apply take; change f 4 = (algebraMap Oq Tq) 4; simp only [_root_.map_ofNat]
  · apply take; change f (2*Wp t0-Np t0) = (algebraMap Oq Tq) (2*wq); simp only [_root_.map_sub,_root_.map_mul,hw',hn',_root_.map_ofNat, sub_zero, Wq]
  · apply take; change f (Wp t0-1-Np t0) = (algebraMap Oq Tq) (wq-1); simp only [_root_.map_sub,hw',hn',_root_.map_one,sub_zero,Wq]

lemma same_zero {R : Type} [CommRing R] {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (P : Matrix I I R) (U : Matrix I (Fin n) R) (V : Matrix (Fin n) I R) (hu : U*V=P) (hv : V*U=1) : SameReducedClass P (0 : Matrix (Fin 0) (Fin 0) R) := by
  have hpu : P*U=U := by rw [←hu,Matrix.mul_assoc,hv,Matrix.mul_one]
  have hzero : (1 : Matrix (Fin 0) (Fin 0) R) = 0 := Subsingleton.elim _ _
  refine ⟨0,n,Matrix.fromBlocks 0 U 0 0, Matrix.fromBlocks 0 0 V 0, ?_⟩
  simp [Matrix.fromBlocks_multiply,hu,hv,hzero,hpu]

abbrev arr {R : Type} (a b c : R) (i : Fin 3) := if i=0 then a else if i=1 then b else c
abbrev upper {R : Type} [CommRing R] (w n u : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (arr (arr (2*w-n) 0 (8*u)) (arr 4 (2*w-n) (-4*u)) (arr 0 4 ((2*w+4)*u+15*n)))
abbrev lower {R : Type} [CommRing R] (w n u : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (arr (arr (-3) 0 (-2*(1-w)*u+4*n)) (arr (w-1-n) (-3) ((1-w)*u-2*n)) (arr 0 (w-1-n) ((w-4)*u-37*n)))
abbrev leftM {R : Type} [CommRing R] (w n v : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (arr (arr (5-w+45*n) (-2-2*w-10*n) (2*w-6+2*n)) (arr (2*w-2-202*n) (6+50*n) (1-3*w-11*n)) (arr ((-1-w)*v+9*n) ((w-3)*v-5*n) ((w+3)*v-7*n)))
abbrev rightM {R : Type} [CommRing R] (w n v : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of (arr (arr (2*w+3+10*n) (6-2*w-2*n) (-2*w-6+2*n)) (arr (-6-50*n) (3*w+11*n) (9-w-3*n)) (arr ((3-w)*v+5*n) ((-w-3)*v+7*n) ((2*w-3)*v-10*n)))
abbrev uMat {R : Type} [CommRing R] (w n u : R) : Matrix (Fin 2 × Fin 3) (Fin 3) R := Matrix.of fun (i,k) j => (if i=0 then upper w n u else lower w n u) k j
abbrev vMat {R : Type} [CommRing R] (w n v : R) : Matrix (Fin 3) (Fin 2 × Fin 3) R := Matrix.of fun k (j,l) => (if j=0 then leftM w n v else rightM w n v) k l

set_option maxHeartbeats 5000000 in
lemma triple_mat {R : Type} [CommRing R] (w n u v : R) (hw : w*w=w-6+6*n) (hu : u*v=1-n) (hn : n*n=23*n) (hnw : n*w=12*n) (hnu : n*u=(-2)*n) (hnv : n*v=11*n) : SameReducedClass (Matrix.blockDiagonal (fun _ : Fin 3 => pMat w n)) (0 : Matrix (Fin 0) (Fin 0) R) := by
  apply same_zero _ (uMat w n u) (vMat w n v)
  · ext ⟨i,k⟩ ⟨j,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [Matrix.blockDiagonal, Matrix.mul_apply,Fin.sum_univ_three,uMat,vMat,upper,lower,leftM,rightM,pMat,arr] <;> grind only
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,uMat,vMat,upper,lower,leftM,rightM,arr] <;> grind only

lemma basic_idem {R : Type} [CommRing R] (w n : R) (hw : w*w=w-6+6*n) (hn : n*n=23*n) (hnw : n*w=12*n) : pMat w n * pMat w n = pMat w n := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pMat,Matrix.mul_apply,Fin.sum_univ_two] <;> grind only

lemma dual_sum {R : Type} [CommRing R] {m : ℕ} (a : Fin m → R) (J : Ideal R) (z : R)
    (hz : z ∈ Ideal.span (Set.range a) * J) :
    ∃ b : Fin m → R, (∀ i, b i ∈ J) ∧ ∑ i, a i * b i = z := by
  classical
  let T : Ideal R := {
    carrier := {x | ∃ b : Fin m → R, (∀ i, b i ∈ J) ∧ ∑ i, a i * b i = x}
    zero_mem' := ⟨0, fun _ => J.zero_mem, by simp⟩
    add_mem' := by
      rintro x y ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨b+c, fun i => J.add_mem (hb i) (hc i), by simp [mul_add, Finset.sum_add_distrib]⟩
    smul_mem' := by
      rintro c x ⟨b, hb, rfl⟩
      exact ⟨fun i => c * b i, fun i => J.mul_mem_left _ (hb i), by simp [Finset.mul_sum, mul_left_comm]⟩ }
  suffices Ideal.span (Set.range a) * J ≤ T from this hz
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨fun k => if k = i then y else 0, fun k => by by_cases h : k = i <;> simp [h, hy], by simp⟩
  | zero => simpa using T.zero_mem
  | add x y _ _ hx hy => simpa [add_mul] using T.add_mem hx hy
  | smul c x hx ih => simpa [mul_assoc] using T.mul_mem_left c ih

def HasDual {R : Type} [CommRing R] {m : ℕ} (a : Fin m → R) : Prop :=
  ∃ (d : R) (b : Fin m → R) (Q : Matrix (Fin m) (Fin m) R), d ≠ 0 ∧ (∑ i, a i * b i) = d ∧
      (∀ i j, d * Q i j = b i * a j) ∧ Q * Q = Q

lemma dual_certificate {R : Type} [CommRing R] [IsDedekindDomain R] {m : ℕ} (a : Fin m → R)
    (ha : Ideal.span (Set.range a) ≠ ⊥) : HasDual a := by
  classical
  obtain ⟨d, hdI, hd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hdI)
  have hdJ : d ∈ Ideal.span (Set.range a) * J := hJ ▸ Ideal.subset_span (Set.mem_singleton d)
  obtain ⟨b, hb, hsum⟩ := dual_sum a J d hdJ
  have hprod (i j) : d ∣ b i * a j := by
    apply Ideal.mem_span_singleton.mp
    rw [hJ, mul_comm (b i)]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) (hb i)
  choose Q hQ using hprod
  refine ⟨d, b, Matrix.of Q, hd, hsum, fun i j => (hQ i j).symm, ?_⟩
  ext i j
  apply mul_left_cancel₀ hd
  apply mul_left_cancel₀ hd
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  calc
    _ = ∑ k, (b i * a k) * (b k * a j) := Finset.sum_congr rfl fun k _ => by rw [hQ i k, hQ k j]; ring
    _ = b i * (∑ k, a k * b k) * a j := by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hsum, ← hQ]; ring

lemma span_ne_of_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) {m : ℕ} (a : Fin m → R)
    (ha : Ideal.span (Set.range a) ≠ ⊥) : Ideal.span (Set.range (fun i => e (a i))) ≠ ⊥ := by
  contrapose! ha
  apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
  rintro _ ⟨i, rfl⟩
  change a i = 0
  apply e.injective
  rw [map_zero]
  have h : e (a i) ∈ Ideal.span (Set.range (fun i => e (a i))) := Ideal.subset_span ⟨i,rfl⟩
  rwa [ha] at h

lemma dual_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) {m : ℕ} (a : Fin m → R)
    (h : HasDual (fun i => e (a i))) : HasDual a := by
  rcases h with ⟨d, b, Q, hd, hsum, hq, hi⟩
  refine ⟨e.symm d, fun i => e.symm (b i), Q.map e.symm, by simpa, e.injective ?_, fun i j => e.injective ?_, ?_⟩
  · simpa using hsum
  · simpa using hq i j
  · simpa [RingHom.mapMatrix_apply] using congrArg e.symm.toRingHom.mapMatrix hi

lemma cyc_equiv (p : ℕ) (hp : p.Prime) : Nonempty (S_mo_452261.CyclotomicRing p ≃+* NumberField.RingOfIntegers (CyclotomicField p ℚ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
  have hz := IsCyclotomicExtension.zeta_spec p ℚ K
  let pb := hz.integralPowerBasis
  have hmin : minpoly ℤ pb.gen = Polynomial.cyclotomic p ℤ := by
    rw [show pb.gen = hz.toInteger from hz.integralPowerBasis_gen, ← NumberField.RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly hz hp.pos).symm
  let e := AdjoinRoot.equiv' (Polynomial.cyclotomic p ℤ) pb (by rw [hmin, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (by rw [← hmin]; exact minpoly.aeval _ _)
  exact ⟨e.toRingEquiv⟩

lemma cyclo_aug (p : ℕ) [Fact p.Prime] : (cyclotomic p ℤ).eval 1 = p := by rw [cyclotomic_prime]; simp

lemma cyclic_ext {p : ℕ} [hp : Fact p.Prime] (f g : Polynomial ℤ) (h : f.eval 1 = g.eval 1)
    (h' : AdjoinRoot.mk (cyclotomic p ℤ) f = AdjoinRoot.mk (cyclotomic p ℤ) g) :
    AdjoinRoot.mk (cyclicRelation p) f = AdjoinRoot.mk (cyclicRelation p) g := by
  obtain ⟨q,hq⟩ := AdjoinRoot.mk_eq_mk.mp h'
  have e := congrArg (eval 1) hq
  simp only [eval_sub, eval_mul, h, sub_self, cyclo_aug] at e
  have he : q.eval 1 = 0 := (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨r,hr⟩ := (dvd_iff_isRoot.mpr he : X - C 1 ∣ q)
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨r, ?_⟩
  rw [hq,hr,C_1,← mul_assoc,cyclotomic_prime,geom_sum_mul,cyclicRelation]

lemma reduce_eval (p : ℕ) (f : Polynomial ℤ) : f.eval₂ (Int.castRingHom (ZMod p)) 1 = (f.eval 1 : ℤ) := by
  simpa using (eval₂_at_apply (Int.castRingHom (ZMod p)) (1 : ℤ) f)

lemma patch_entry (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (x : ℤ) (h : (x : ZMod p) = (f.eval 1 : ℤ)) :
    ∃ g : Polynomial ℤ, g.eval 1 = x ∧ AdjoinRoot.mk (cyclotomic p ℤ) g = AdjoinRoot.mk (cyclotomic p ℤ) f := by
  have hz : ((x - f.eval 1 : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub,h,sub_self]
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨f + cyclotomic p ℤ * C l, ?_, ?_⟩
  · simp [← hl]
  · rw [_root_.map_add, _root_.map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

lemma patch_matrix {p : ℕ} [Fact p.Prime] {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℤ))
    (P : Matrix (Fin m) (Fin m) ℤ) (Q : Matrix (Fin m) (Fin m) (S_mo_452261.CyclotomicRing p))
    (he : M.map (evalRingHom 1) = P) (hc : M.map (AdjoinRoot.mk (cyclotomic p ℤ)) = Q)
    (hP : P*P=P) (hQ : Q*Q=Q) : M.map (AdjoinRoot.mk (cyclicRelation p)) * M.map (AdjoinRoot.mk (cyclicRelation p)) = M.map (AdjoinRoot.mk (cyclicRelation p)) := by
  have lift {R : Type} [CommRing R] (φ : Polynomial ℤ →+* R) (T : Matrix (Fin m) (Fin m) R) (hφ : M.map φ = T) (hT : T*T=T) : (M*M).map φ = M.map φ := by
    change φ.mapMatrix (M*M) = φ.mapMatrix M
    rw [_root_.map_mul]
    change M.map φ * M.map φ = M.map φ
    rw [hφ, hT]
  change (AdjoinRoot.mk _).mapMatrix M * (AdjoinRoot.mk _).mapMatrix M = (AdjoinRoot.mk _).mapMatrix M
  rw [← _root_.map_mul]
  ext i j
  apply cyclic_ext
  · exact congrFun (congrFun (lift _ _ he hP) i) j
  · exact congrFun (congrFun (lift _ _ hc hQ) i) j

lemma lift_entries {p : ℕ} [Fact p.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod p))
    (hm : ∀ i j k, A i j * A k k = A i k * A k j) (ht : ∑ i, A i i = 1) :
    ∃ P : Matrix (Fin m) (Fin m) ℤ, P.map (Int.castRingHom (ZMod p)) = A ∧ P*P = P := by
  classical
  have hk : ∃ k, A k k ≠ 0 := by by_contra! H; simp [H] at ht
  obtain ⟨k,hk⟩ := hk
  let u (i : Fin m) : ℤ := if i = k then 1 else ((A i k / A k k).val : ℤ)
  have hu i : (u i : ZMod p) = A i k / A k k := by by_cases h : i = k <;> simp [u,h,hk]
  let s := Finset.univ.erase k
  let v (i : Fin m) : ℤ := if i = k then 1 - ∑ l ∈ s, (A k l).val * u l else (A k i).val
  have hc i j : (A i k / A k k) * A k j = A i j := by field_simp; linear_combination -(hm i j k)
  have huv : ∑ i, v i * u i = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    trans (∑ i ∈ s, (A k i).val * u i) + (1 - ∑ i ∈ s, (A k i).val * u i) * 1
    · congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [v, Finset.ne_of_mem_erase hi]
      · simp [v,u]
    · ring
  have hv i : (v i : ZMod p) = A k i := by
    by_cases h : i = k
    · subst i
      have hdiag := Finset.sum_erase_add Finset.univ (fun i => A i i) (Finset.mem_univ k)
      rw [ht] at hdiag
      simp only [v, if_pos rfl, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hu]
      simp_rw [mul_comm (A k _), hc]
      linear_combination -hdiag
    · simp [v,h]
  refine ⟨Matrix.of fun i j => u i * v j, ?_, ?_⟩
  · ext i j; simpa [hu, hv] using hc i j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    calc
      _ = u i * (∑ l, v l * u l) * v j := by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = _ := by rw [huv,mul_one]

lemma same_self {R : Type} [CommRing R] {m : ℕ} (Q : Matrix (Fin m) (Fin m) R) (h : Q*Q=Q) : SameReducedClass Q Q := by
  let T := Matrix.fromBlocks Q (0 : Matrix (Fin m) (Fin 0) R) 0 (1 : Matrix (Fin 0) (Fin 0) R)
  have hT : T*T=T := by simp [T, Matrix.fromBlocks_multiply,h]
  exact ⟨0, 0, T, T, hT, hT, hT, hT⟩

lemma full_lift {p : ℕ} [Fact p.Prime] {m : ℕ} (Q : Matrix (Fin m) (Fin m) (S_mo_452261.CyclotomicRing p)) (hm : ∀ i j k, Q i j * Q k k = Q i k * Q k j) (ht : ∑ i, Q i i = 1) (hid : Q*Q=Q) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℤ), M.map (AdjoinRoot.mk (cyclicRelation p)) * M.map (AdjoinRoot.mk (cyclicRelation p)) = M.map (AdjoinRoot.mk (cyclicRelation p)) ∧ SameReducedClass (M.map (AdjoinRoot.mk (cyclotomic p ℤ))) Q := by
  classical
  let φ : S_mo_452261.CyclotomicRing p →+* ZMod p := AdjoinRoot.lift (Int.castRingHom _) 1 (by rw [reduce_eval,cyclo_aug]; simp)
  obtain ⟨P,hP,hidP⟩ := lift_entries (Q.map φ) (fun i j k => by simpa using congrArg φ (hm i j k)) (by simpa using congrArg φ ht)
  choose F hF using fun i j => AdjoinRoot.mk_surjective (Q i j)
  have hpq (i j) : (P i j : ZMod p) = ((F i j).eval 1 : ℤ) := by
    have h := congrFun (congrFun hP i) j
    change _ = φ (Q i j) at h
    rw [← hF i j] at h
    exact h.trans ((AdjoinRoot.lift_mk _ _).trans (reduce_eval _ _))
  choose M he hc using fun i j => patch_entry p (F i j) (P i j) (hpq i j)
  have hM : (Matrix.of M).map (AdjoinRoot.mk (cyclotomic p ℤ)) = Q := Matrix.ext fun i j => (hc i j).trans (hF i j)
  refine ⟨Matrix.of M, patch_matrix _ P Q (Matrix.ext he) hM hidP hid, ?_⟩
  rw [hM]; exact same_self Q hid

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_452261.main := by
  constructor
  · obtain ⟨hw,hu,hn,hnw,hnu,hnv,_⟩ := rels t0 t0_rel
    refine ⟨?_,not_triv,?_⟩ <;> rw [gen_eq]
    · exact basic_idem _ _ hw hn hnw
    · exact triple_mat _ _ _ _ hw hu hn hnw hnu hnv
  · intro p hp m a ha
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e⟩ := cyc_equiv p hp
    have : IsDomain (S_mo_452261.CyclotomicRing p) := e.toMulEquiv.isDomain_iff.mpr inferInstance
    obtain ⟨d,b,Q,hd,hs,hQ,hi⟩ := dual_equiv e a (dual_certificate _ (span_ne_of_equiv e a ha))
    have ht : ∑ i, Q i i = 1 := by
      apply mul_left_cancel₀ hd
      rw [Finset.mul_sum, mul_one]
      exact (Finset.sum_congr rfl fun i _ => (hQ i i).trans (mul_comm _ _)).trans hs
    have hm i j k : Q i j * Q k k = Q i k * Q k j := by
      apply mul_left_cancel₀ (mul_ne_zero hd hd)
      calc
        _ = (d * Q i j) * (d * Q k k) := by ring
        _ = (d * Q i k) * (d * Q k j) := by simp only [hQ]; ring
        _ = _ := by ring
    obtain ⟨M,hM,hC⟩ := full_lift Q hm ht hi
    exact ⟨d,b,Q,m,M,hd,hs,hQ,hi,hM,hC⟩