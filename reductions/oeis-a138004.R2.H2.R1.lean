import OMAReductions.R_oeis_a138004_R2

-- Credit: @Deldor14
namespace OMA.R_oeis_a138004_R2_H2_R1

-- Credit: @Deldor14
namespace DucciBitArithmetic
variable {K : Type*} [Field K]

private def value (z : K) (a : ℕ) : K := (a.bitIndices.map (fun i => z^i)).sum

@[simp] theorem value_zero (z : K) : value z 0 = 0 := by simp [value]
@[simp] theorem value_one (z : K) : value z 1 = 1 := by simp [value]

theorem value_shift (z : K) (k a : ℕ) : value z (2^k*a) = value z a*z^k := by
  simp [value,List.map_map,Function.comp_def,pow_add,List.sum_map_mul_right]

theorem value_bit (z : K) (b : Bool) (a : ℕ) :
    value z (Nat.bit b a) = (if b then 1 else 0)+value z a*z := by
  cases b <;> simp [value,List.map_map,
    Function.comp_def,pow_succ,List.sum_map_mul_right]

variable [CharP K 2]

theorem value_xor (z : K) (a b : ℕ) : value z (a ^^^ b)=value z a+value z b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit c a ih =>
    obtain ⟨e,t,rfl⟩ : ∃ (e : Bool) (t : ℕ), b=Nat.bit e t :=
      ⟨b.bodd,b.div2,b.bit_bodd_div2.symm⟩
    rw [Nat.xor_bit,value_bit,value_bit,value_bit,ih]
    cases c <;> cases e <;> simp [add_mul,add_assoc,add_left_comm,add_comm,CharTwo.add_self_eq_zero,CharTwo.add_cancel_left]

private def reduceBits (n a : ℕ) := (a % 2^n) ^^^ (a / 2^n)

theorem split_bits (a n : ℕ) : a = (a % 2^n) ^^^ ((a / 2^n) <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · simp [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,h,show ¬ (n ≤ i) by omega]
  · simp [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_div_two_pow,
      h,show n ≤ i by omega,Nat.sub_add_cancel (by omega : n ≤ i)]

theorem value_reduce (z : K) {n : ℕ} (h : z^n=1) (a : ℕ) :
    value z (reduceBits n a)=value z a := by
  conv_rhs => rw [split_bits a n]
  simp only [reduceBits,value_xor,Nat.shiftLeft_eq,Nat.mul_comm (a / 2^n),value_shift,h,mul_one]

private def rawMul : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,a,b => (if a.bodd then b else 0) ^^^ (2*rawMul k a.div2 b)

theorem value_rawMul (z : K) (k a b : ℕ) (ha : a<2^k) :
    value z (rawMul k a b) = value z a * value z b := by
  induction k generalizing a with
  | zero =>
    have eq : a=0 := by simpa using ha
    simp [rawMul,eq]
  | succ k ih =>
    have small : a.div2 < 2^k := by
      rw [pow_succ] at ha
      dsimp [Nat.div2]
      omega
    have repr := value_bit z a.bodd a.div2
    rw [Nat.bit_bodd_div2] at repr
    rw [rawMul,value_xor,show (2:ℕ)=2^1 by decide,value_shift,ih a.div2 small,pow_one,repr]
    cases a.bodd <;> simp [add_mul] <;> ring

private def mul (n a b : ℕ) := reduceBits n (rawMul n a b)

theorem value_mul (z : K) {n : ℕ} (h : z^n=1) (a b : ℕ) (ha : a<2^n) :
    value z (mul n a b) = value z a * value z b :=
  (value_reduce z h _).trans (value_rawMul z n a b ha)


omit [CharP K 2] in
theorem value_pow_two (z : K) (j : ℕ) : value z (2^j)=z^j := by simp [value]

omit [CharP K 2] in
private theorem pow_remainder (z : K) {n : ℕ} (h : z^n=1) (j : ℕ) :
    z^(j%n)=z^j := by
  conv_rhs => rw [← Nat.mod_add_div j n,pow_add,pow_mul,h,one_pow,mul_one]

private def rotate (n k a : ℕ) := reduceBits n (a <<< k)

theorem value_rotate (z : K) {n : ℕ} (h : z^n=1) (k a : ℕ) :
    value z (rotate n k a) = value z a*z^k := by
  rw [rotate,value_reduce z h,Nat.shiftLeft_eq,Nat.mul_comm,value_shift]

/-- Multiply by the selected Frobenius factors of (1+z^t)^e in the cyclic ring. -/
private def sparse : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,a => a
  | k+1,n,e,t,a =>
    sparse k n e.div2 ((2*t)%n) (if e.bodd then a ^^^ rotate n t a else a)

theorem value_sparse (z : K) {n : ℕ} (h : z^n=1) (k e t a : ℕ) (he : e<2^k) :
    value z (sparse k n e t a) = value z a * (1+z^t)^e := by
  induction k generalizing e t a with
  | zero =>
    have eq : e=0 := by simpa using he
    simp [sparse,eq]
  | succ k ih =>
    have small : e.div2 < 2^k := by
      rw [pow_succ] at he
      dsimp [Nat.div2]
      omega
    have square : (1+z^t)^2 = 1+z^(2*t) := by
      rw [add_pow_char _ _ 2,one_pow,← pow_mul,Nat.mul_comm]
    have repr := e.bit_bodd_div2
    rw [sparse,ih _ _ _ small,pow_remainder z h,← square,← pow_mul]
    cases hb : e.bodd
    · rw [hb,Nat.bit_false] at repr
      simp [repr]
    · rw [hb,Nat.bit_true] at repr
      simp only [if_true,value_xor,value_rotate z h]
      conv_rhs => rw [← repr,pow_succ]
      ring

/-- Horner evaluation of the Frobenius map in the cyclic binary polynomial ring. -/
private def frobBits : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | s+1,n,t,a => (if a.bodd then 1 else 0) ^^^ rotate n t (frobBits s n t a.div2)

theorem value_frobBits (z : K) {n : ℕ} (h : z^n=1) (k s a : ℕ) (ha : a<2^s) :
    value z (frobBits s n (2^k%n) a)=(value z a)^(2^k) := by
  induction s generalizing a with
  | zero =>
    have eq : a=0 := by simpa using ha
    simp [frobBits,eq]
  | succ s ih =>
    have small : a.div2 < 2^s := by
      rw [pow_succ] at ha
      dsimp [Nat.div2]
      omega
    have repr := value_bit z a.bodd a.div2
    rw [Nat.bit_bodd_div2] at repr
    rw [frobBits,value_xor,value_rotate z h,ih _ small,pow_remainder z h]
    conv_rhs => rw [repr,add_pow_char_pow,mul_pow]
    cases a.bodd <;> simp
open Polynomial

private noncomputable def maskPoly (K : Type*) [Field K] (a : ℕ) : K[X] :=
  (a.bitIndices.map (fun i => (X : K[X])^i)).sum

omit [CharP K 2] in
private theorem mask_eval (z : K) (a : ℕ) : (maskPoly K a).eval z = value z a := by
  simp [maskPoly,value,eval_listSum,List.map_map,Function.comp_def]

omit [CharP K 2] in
private theorem mask_degree {n a : ℕ} (hn : 0 < n) (ha : a < 2^n) :
    (maskPoly K a).natDegree < n := by
  have less (i : ℕ) (hi : i ∈ a.bitIndices) : i<n := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (n:=2) (by decide) h
    have hv := Nat.two_pow_le_of_mem_bitIndices hi
    omega
  suffices ∀ (l : List ℕ), (∀ i ∈ l, i<n) →
      ((l.map (fun i => (X : K[X])^i)).sum).natDegree < n from this _ less
  intro l
  induction l with
  | nil => simpa
  | cons i l ih =>
    intro bound
    simp only [List.map_cons,List.sum_cons]
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · simpa using bound i (by simp)
    · exact ih (fun j hj => bound j (by simp [hj]))

omit [CharP K 2] in
/-- A degree-bounded cyclic mask with constant coefficient one cannot vanish on
every n-th root. This allows certificates to exhibit a witness without building
a particular representation of the extension field. -/
theorem root_with_value {n a : ℕ} (hn : 0 < n) (ha : a < 2^n) (odd : a.bodd=true)
    {g : K} (hg : IsPrimitiveRoot g n) : ∃ z : K, z^n=1 ∧ value z a≠0 := by
  classical
  by_contra! h
  have dvd : (X^n-1 : K[X]) ∣ maskPoly K a := by
    rw [X_pow_sub_one_eq_prod hn hg]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) (fun i hi => ?_)
    · exact pairwise_coprime_X_sub_C (Function.injective_id : Function.Injective (id : K → K)) hij
    · apply dvd_iff_isRoot.mpr
      rw [IsRoot.def,mask_eval]
      exact h i ((mem_nthRootsFinset hn 1).mp hi)
  have nz : maskPoly K a ≠ 0 := by
    intro eq
    have he := mask_eval (0:K) a
    have val := value_bit (0:K) a.bodd a.div2
    rw [Nat.bit_bodd_div2,odd] at val
    simp [eq,val] at he
  have deg := natDegree_le_of_dvd dvd nz
  have high : (X^n-1 : K[X]).natDegree=n := by
    calc
      _ = (X^n-C (1:K)).natDegree := by rw [map_one]
      _ = n := natDegree_X_pow_sub_C
  rw [high] at deg
  exact (mask_degree (K:=K) hn ha).not_ge deg

theorem primitive_of_dvd {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : ∃ g : F, IsPrimitiveRoot g n := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hd : n ∣ orderOf u := by rwa [hu,Nat.card_units]
  let v := u^(orderOf u / n)
  have order : orderOf v = n := orderOf_pow_orderOf_div (orderOf_pos u).ne' hd
  exact ⟨(v:F),IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans order)⟩

end DucciBitArithmetic
namespace DucciPrimeFilter
variable {K : Type*} [Field K] [CharP K 2]
private def indicator (Q : ℕ) (y : K) := 1+(1+y)^Q

theorem indicator_value [DecidableEq K] {Q : ℕ} (hQ : 0<Q)
    (all : ∀ y : K, y≠0 → y^Q=1) (u : K) :
    indicator Q u = if u=1 then 1 else 0 := by
  by_cases eq : u=1
  · simp [eq,indicator,CharTwo.add_self_eq_zero,zero_pow hQ.ne']
  · have nz : 1+u≠0 := by
      intro hz
      apply eq
      rw [← CharTwo.add_cancel_left (1:K) u,hz,add_zero]
    simp [indicator,all _ nz,eq,CharTwo.add_self_eq_zero]

/-- Nonzero evaluations of both complementary filters force two distinct
translated orders at the same width. -/
theorem mixed {p e Q : ℕ} (hQ : 0<Q) (all : ∀ y : K, y≠0 → y^Q=1)
    (pass : ∃ u : K, u^p=1 ∧ (1+u)*indicator Q ((1+u)^e)≠0)
    (fail : ∃ v : K, v^p=1 ∧ (1+v)*(1+indicator Q ((1+v)^e))≠0) :
    ∃ a b : K, a≠1 ∧ a^p=1 ∧ b≠1 ∧ b^p=1 ∧ orderOf (1+a)≠orderOf (1+b) := by
  classical
  obtain ⟨a,ha,pa⟩ := pass
  obtain ⟨b,hb,pb⟩ := fail
  obtain ⟨az,af⟩ := mul_ne_zero_iff.mp pa
  obtain ⟨bz,bf⟩ := mul_ne_zero_iff.mp pb
  have neOne (u : K) (h : 1+u≠0) : u≠1 := by
    rintro rfl
    exact h (CharTwo.add_self_eq_zero (1:K))
  have good : (1+a)^e=1 := by
    by_contra ng
    exact af (by rw [indicator_value hQ all,if_neg ng])
  have bad : (1+b)^e≠1 := by
    intro eq
    exact bf (by rw [indicator_value hQ all,if_pos eq,CharTwo.add_self_eq_zero])
  refine ⟨a,b,neOne a az,ha,neOne b bz,hb,?_⟩
  intro same
  apply bad
  exact orderOf_dvd_iff_pow_eq_one.mp (same ▸ orderOf_dvd_of_pow_eq_one good)

/-- A pair of different translated orders at p excludes all positive multiples
of p from the singleton-period condition. -/
theorem excludes_multiples [Finite K] [Algebra (ZMod 2) K] {p k : ℕ}
    (hk : 0<k) (hd : p∣k)
    (mixedOrders : ∃ a b : K, a≠1 ∧ a^p=1 ∧ b≠1 ∧ b^p=1 ∧ orderOf (1+a)≠orderOf (1+b))
    (m : ℕ) : OMA.S_oeis_a138004.nontrivialCycleLengths k ≠ {m} := by
  intro uniform
  obtain ⟨a,b,na,pa,nb,pb,apart⟩ := mixedOrders
  obtain ⟨j,hj⟩ := hd
  have common (u : K) (nu : u≠1) (pu : u^p=1) : orderOf (1+u)=m := by
    apply OMA.R_oeis_a138004_R2.root_order hk uniform u (by rw [hj,pow_mul,pu,one_pow])
    apply IsOfFinOrder.orderOf_pos
    apply IsUnit.isOfFinOrder
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact nu (by rw [← CharTwo.add_cancel_left (1:K) u,hz,add_zero])
  exact apart ((common a na pa).trans (common b nb pb).symm)
/-- A single nonzero filter at a d-th root gives two different translated
orders at a multiple n of d. The second root is obtained by exponentiating
the first translate; the exponent relation puts it among the n-th roots. -/
theorem lifted {d n t e Q : ℕ} (hQ : 0<Q) (all : ∀ y : K, y≠0 → y^Q=1)
    (divides : d∣n) (liftExp : Q∣t*n) (z : K) (hz : z^d=1)
    (nonzero : ((1+z)*(1+(1+z)^e)) *
      ((1+(1+z)^t)*indicator Q ((1+(1+z)^t)^e))≠0) :
    ∃ a b : K, a≠1 ∧ a^n=1 ∧ b≠1 ∧ b^n=1 ∧ orderOf (1+a)≠orderOf (1+b) := by
  classical
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp nonzero
  obtain ⟨za,ze⟩ := mul_ne_zero_iff.mp hl
  obtain ⟨ba,be⟩ := mul_ne_zero_iff.mp hr
  have neOne (u : K) (h : 1+u≠0) : u≠1 := by
    rintro rfl
    exact h (CharTwo.add_self_eq_zero (1:K))
  have pass : (1+(1+z)^t)^e=1 := by
    by_contra hb
    exact be (by rw [indicator_value hQ all,if_neg hb])
  have zn : z^n=1 := by obtain ⟨j,hj⟩ := divides; rw [hj,pow_mul,hz,one_pow]
  have bn : ((1+z)^t)^n=1 := by
    obtain ⟨j,hj⟩ := liftExp
    rw [← pow_mul,hj,pow_mul,all _ za,one_pow]
  refine ⟨z,(1+z)^t,neOne _ za,zn,neOne _ ba,bn,?_⟩
  intro same
  apply neOne _ ze
  exact orderOf_dvd_iff_pow_eq_one.mp (same ▸ orderOf_dvd_of_pow_eq_one pass)

end DucciPrimeFilter


namespace DucciPrime1103
open DucciBitArithmetic DucciPrimeFilter
variable {K : Type*} [Field K]
private theorem one_more (x : K) (j : ℕ) : x*x^j=x^(1+j) := by rw [pow_add,pow_one]
private def test : ℕ := 0x433c3e3efcfc3fc00000000000000e0e03fc31ce0c0cc0c1f1f0ff01fe000ff0ff0030330cf738bd8df7077986000007f8003fc3fc07c7bc7c186601801f9e7e000000000000000000007e79f8018066183e3de3e03fc3fc001fe00000619ee0efb1bd1cef30cc0c00ff0ff0007f80ff0f8f83033030738c3fc0707000000000000003fc3f3f7c7c3cc2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_test : test=sparse 29 1103 2304167 1 1 := by decide +kernel
private def inputMask : ℕ := 0x433c3e3efcfc3fc00000000000000e0e03fc31ce0c0cc0c1f1f0ff01fe000ff0ff0030330cf738bd8df7077986000007f8003fc3fc07c7bc7c186601801f9e7e000000000000000000007e79f8018066183e3de3e03fc3fc001fe00000619ee0efb1bd1cef30cc0c00ff0ff0007f80ff0f8f83033030738c3fc0707000000000000003fc3f3f7c7c3cc3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_inputMask : inputMask=1 ^^^ test := by decide +kernel
private def frob2 : ℕ := 0x200a0aa00aa80aa8aaa0bff41febf54000014000141401400554055154ad54a8055ffaa55f52a0a801f554a0a000a002be03eb54feaa5457efa9455101fafe55afaa50500a500a0a55f5aa7f5f808aa295f7ea2a557f2ad7c07d40050005052aaf8015054afaa55ffaa0152ab52a8aa02aa0028028280002800002afd7f82ffd05551550155005505005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob2 : frob2=frobBits 1103 1103 (2^1%1103) inputMask := by decide +kernel
private def norm2 : ℕ := 0x4e278e65f92ec2d7425644d1a6f9e07b50bd7d54c64c9b7ad058f9a2279a9cc40ac6d6bab3927987df3f188779b392fb7b7fd49baac2bb57ba0cb3a8c3d567ac629b12766e48d94635e6abc315cd305deadd4355d92bfededf49cd9ee118fcfbe19e49cd5d6b6350233959e4459f1a0b5ed932632abebd0ade079f658b226a42eb43749fa671e47201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm2 : norm2=mul 1103 inputMask frob2 := by decide +kernel
private def frob3 : ℕ := 0x145430e8596b90bc2d33fe964cedf00da33b705927283171f646d979ba87b9117bcb2645dff67bf67375b06970f1c3de7e89a34077d0ffc7dc09497e92c9d2f1b17114cdb42db3288e8d8f4b93497e92903be3ff0bee02c5917e7bc38f0e960daece6fde6ffba264d3de889de15d9e9b626f8e8c14e49a0edcc5b00fb732697fccb43d09d69a170c2a29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob3 : frob3=frobBits 1103 1103 (2^1%1103) norm2 := by decide +kernel
private def norm3 : ℕ := 0x4a6d9c56c1b0b154a12b29fa35e39ab4d09f2d0a0816ca91dcf04213f969415dbacce4ba1b339fa5ddd789421d43d38a64edbcbced01518b22eb8c19b6017052d7593667799ee66c9aeb4a0e806d9831d744d18a80b73d3db72651cbc2b84291ebbba5f9ccd85d27335dba82969fc8420f3b8953681050b4f90b2d59c7ac5f94d4852a8d0d836a39b653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm3 : norm3=mul 1103 frob3 inputMask := by decide +kernel
private def frob6 : ℕ := 0xce7565ef84cbb326d9dee4681ce0da3a61f68b7ce9d23220e9173ad2e809825b9fd2b607b046dcf902ad6b17e255d27b37393a22e6b5cf10ee465e120935045e0589b201c3804d91a07a20ac90487a627708f3ad67445c9cecde4baa47e8d6b5409f3b620de06d4bf9da4190174b5ce897044c4b973ed16f865c5b073816277b9b64cdd321f7a6ae731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob6 : frob6=frobBits 1103 1103 (2^3%1103) norm3 := by decide +kernel
private def norm6 : ℕ := 0x2aea51c800539ff652870e73518dfd26b9fd5b06d8742682c2b55b4ee449030d9a336ababa612348bb48cd7a6a0bf4773686d3f25e1f00e068c60ffb53e1f902f192074a77ee52e0498f409f87cadff063160700f87a4fcb616cee2fd0565eb312dd12c4865d5d56cc59b0c0922772daad4341642e1b60dabf9d64bfb18ace70e14a6ff9ca00138a5755
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm6 : norm6=mul 1103 norm3 frob6 := by decide +kernel
private def frob7 : ℕ := 0x5cdcb98c7602b0c14055320ac3ffea3d724cd17f55a83e0f231680b7aaa25d689fc6baf772cf1429b6d07e740c7dd108b11c9b76678f21acf9712186501a40b693d91b5b399cdad89bc96d02580a61848e9f3584f1e66ed9388d108bbe302e7e0b6d9428f34eef5d63f916ba4555ed0168c4f07c15aafe8b324ebc57ffc3504caa02830d406e319d3b3b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob7 : frob7=frobBits 1103 1103 (2^1%1103) norm6 := by decide +kernel
private def norm7 : ℕ := 0x7eb15f6bcff16798f6905801e20a8b1f2269c6da05561d94aa45c27a427ec2aa6ee7b33260d739376d773cd3639515975c56c59bc538092ffab3d3e90cc99fabe0cefde603c067bf7307d5f9933097cbcd5ff4901ca3d9a36a3ae9a8a9c6cb3ceeb6ec9ceb064ccde77655437e425e43a25529b86aa05b639644f8d15047801a096f19e68ff3d6fa8d7f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm7 : norm7=mul 1103 frob7 inputMask := by decide +kernel
private def frob14 : ℕ := 0x559e9cf609f49434a02718d3da54e87080f840b53e79f98baa52fa22a0995bd1975ed7fae7b7c6bb5b75a432310f2bcbacfa4f38fb3ea06f4ed30182ea5f9fcefa1c18686a561618385f73f9fa574180cb72f6057cdf1cf25f35d3d4f08c4c25aedadd63ede75feb7ae98bda9905445f4a55d19f9e7cad021f010e172a5bcb18e4052c292f906f3979ab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob14 : frob14=frobBits 1103 1103 (2^7%1103) norm7 := by decide +kernel
private def norm14 : ℕ := 0x14488d7cba75e85459073be492dede0548e14a7d9a1ee07082a532fb1bac4f66574ce105c1178f859edfe5609e2ef7231e208c033b45b7f178041aafa0b1b1c19cc874b1e78d2e1339838d8d05f558201e8feda2dcc0310478c4ef747906a7fb79a1f1e883a08732ea66f235d8df4ca5410e077859be528712a07b7b4927dce09a2a17ae5d3eb112281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm14 : norm14=mul 1103 norm7 frob14 := by decide +kernel
private def frob28 : ℕ := 0x48d19c2f2816428de3f93c854b9d22d27b08f60ab9decbbdebfb88f87004258cd248d573ac70bb811bd3a61a0507ca4b5dce2e16b05201e19c3d44d843e99a8004deffeebd77ff7b20015997c21b22bc3987804a0d687473bad253e0a05865cbd881dd0e35ceab124b31a4200e1f11dfd7bdd37b9d506f10de4b44b9d2a13c9fc7b1426814f4398b121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob28 : frob28=frobBits 1103 1103 (2^14%1103) norm14 := by decide +kernel
private def norm28 : ℕ := 0x40f87a0200114ae3bfde43169ab9a06290166d1836d88fae7717caa10530afa9eda06327a91a116074aef359905b45340dab43ed3465e0d5ec20ad9223fec406f7794c5609906a329eef60237fc449b50437ab07a62cb7c2d5b02ca2da099acf752e06885895e4c605b795f50ca08553e8ee75f11b6c18b6680946059d5968c27bfdc7528800405e1f03
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm28 : norm28=mul 1103 norm14 frob28 := by decide +kernel
private def frob29 : ℕ := 0x6100bec42f8c415c54551602248dbd5fdabab2e9651b0238879dcec788156c1c8650473d78a653914f28a6d0c4aed9ec2a6b436ef0dd9d1304760a14c8ea99c2e9b3dc10781e083bcd974399571328506e20c8b9bb0f76c2d654379b75230b6514f289ca651ebce20a613836a811e373b9e11c40d8a6974d5d5bfabdb1244068aa2a3a8231f4237d0087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob29 : frob29=frobBits 1103 1103 (2^1%1103) norm28 := by decide +kernel
private def norm29 : ℕ := 0x4743e200fbc5c5400aadbf023f077350410cd89a3deef05591aaa147a6a4f6705614745f0a2d4c3d81af6f8e8ea1137239703dd9cdd13602bcd788d24ef383b00776c06742e6036ee00dc1cf724b11eb3d406c8bb39bbc0e9c4ec8857171f6f581bc32b450fa2e286a0e6f2565e2855589aa0f77bc591b30820acee0fc40fdb55002a3a3df0047c2e21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm29 : norm29=mul 1103 frob29 inputMask := by decide +kernel
private def passIndicator : ℕ := 0x4743e200fbc5c5400aadbf023f077350410cd89a3deef05591aaa147a6a4f6705614745f0a2d4c3d81af6f8e8ea1137239703dd9cdd13602bcd788d24ef383b00776c06742e6036ee00dc1cf724b11eb3d406c8bb39bbc0e9c4ec8857171f6f581bc32b450fa2e286a0e6f2565e2855589aa0f77bc591b30820acee0fc40fdb55002a3a3df0047c2e20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_passIndicator : passIndicator=1 ^^^ norm29 := by decide +kernel
private def failIndicator : ℕ := 0x4743e200fbc5c5400aadbf023f077350410cd89a3deef05591aaa147a6a4f6705614745f0a2d4c3d81af6f8e8ea1137239703dd9cdd13602bcd788d24ef383b00776c06742e6036ee00dc1cf724b11eb3d406c8bb39bbc0e9c4ec8857171f6f581bc32b450fa2e286a0e6f2565e2855589aa0f77bc591b30820acee0fc40fdb55002a3a3df0047c2e21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_failIndicator : failIndicator=1 ^^^ passIndicator := by decide +kernel
private def linear : ℕ := 0x3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_linear : linear=1 ^^^ 2^1 := by decide +kernel
private def maskPass : ℕ := 0xc9c426010c4e4fc01ff6c106410995f0c31569ae463310feb2ffe3c8ebed1a90fa3c9ce11e77d44682f1b09393e335964b90466a56735a07c5789976d31484d0099b40a9c72a05b32016425196dd323d47c0b59cd4acc413a4d3598f93921b1e82c457dcf10e7278be12b16fae278ffe9afe1198c4eb2d51861f532104c106dff007e4e46100c847260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_maskPass : maskPass=mul 1103 linear passIndicator := by decide +kernel
private def rotatedPass : ℕ := 0x64e21300862727e00ffb60832084caf8618ab4d72319887f597ff1e475f68d487d1e4e708f3bea234178d849c9f19acb25c823352b39ad03e2bc4cbb698a426804cda054e39502d9900b2128cb6e991ea3e05ace6a566209d269acc7c9c90d8f41622bee7887393c5f0958b7d713c7ff4d7f08cc627596a8c30fa9908260836ff803f2723080642393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_rotatedPass : rotatedPass=rotate 1103 1098 maskPass := by decide +kernel
private def maskFail : ℕ := 0xc9c426010c4e4fc01ff6c106410995f0c31569ae463310feb2ffe3c8ebed1a90fa3c9ce11e77d44682f1b09393e335964b90466a56735a07c5789976d31484d0099b40a9c72a05b32016425196dd323d47c0b59cd4acc413a4d3598f93921b1e82c457dcf10e7278be12b16fae278ffe9afe1198c4eb2d51861f532104c106dff007e4e46100c847263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_maskFail : maskFail=mul 1103 linear failIndicator := by decide +kernel
private def rotatedFail : ℕ := 0xc9c426010c4e4fc01ff6c106410995f0c31569ae463310feb2ffe3c8ebed1a90fa3c9ce11e77d44682f1b09393e335964b90466a56735a07c5789976d31484d0099b40a9c72a05b32016425196dd323d47c0b59cd4acc413a4d3598f93921b1e82c457dcf10e7278be12b16fae278ffe9afe1198c4eb2d51861f532104c106dff007e4e46100c847263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_rotatedFail : rotatedFail=rotate 1103 0 maskFail := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evaluated [CharP K 2] (z : K) (hz : z^1103=1) :
    value z rotatedPass=(((1:K)+z)*indicator 536870911 (((1:K)+z)^2304167))*z^1098 ∧
    value z rotatedFail=(((1:K)+z)*(1+indicator 536870911 (((1:K)+z)^2304167)))*z^0 := by
  have h_test : value z test = ((1:K)+z)^2304167 := by
    rw [cert_test,value_sparse z hz _ _ _ _ (by decide +kernel),value_one,pow_one,one_mul]
  have h_inputMask : value z inputMask = (1+((1:K)+z)^2304167) := by
    rw [cert_inputMask,value_xor,value_one,h_test]
  have h_frob2 : value z frob2 = (1+((1:K)+z)^2304167)^2 := by
    rw [cert_frob2,value_frobBits z hz 1 1103 _ (by decide +kernel),h_inputMask]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm2 : value z norm2 = (1+((1:K)+z)^2304167)^3 := by
    rw [cert_norm2,value_mul z hz _ _ (by decide +kernel),h_inputMask,h_frob2]
    exact one_more _ _
  have h_frob3 : value z frob3 = (1+((1:K)+z)^2304167)^6 := by
    rw [cert_frob3,value_frobBits z hz 1 1103 _ (by decide +kernel),h_norm2,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm3 : value z norm3 = (1+((1:K)+z)^2304167)^7 := by
    rw [cert_norm3,value_mul z hz _ _ (by decide +kernel),h_frob3,h_inputMask]
    exact (pow_succ _ _).symm
  have h_frob6 : value z frob6 = (1+((1:K)+z)^2304167)^56 := by
    rw [cert_frob6,value_frobBits z hz 3 1103 _ (by decide +kernel),h_norm3,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm6 : value z norm6 = (1+((1:K)+z)^2304167)^63 := by
    rw [cert_norm6,value_mul z hz _ _ (by decide +kernel),h_norm3,h_frob6,← pow_add]
  have h_frob7 : value z frob7 = (1+((1:K)+z)^2304167)^126 := by
    rw [cert_frob7,value_frobBits z hz 1 1103 _ (by decide +kernel),h_norm6,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm7 : value z norm7 = (1+((1:K)+z)^2304167)^127 := by
    rw [cert_norm7,value_mul z hz _ _ (by decide +kernel),h_frob7,h_inputMask]
    exact (pow_succ _ _).symm
  have h_frob14 : value z frob14 = (1+((1:K)+z)^2304167)^16256 := by
    rw [cert_frob14,value_frobBits z hz 7 1103 _ (by decide +kernel),h_norm7,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm14 : value z norm14 = (1+((1:K)+z)^2304167)^16383 := by
    rw [cert_norm14,value_mul z hz _ _ (by decide +kernel),h_norm7,h_frob14,← pow_add]
  have h_frob28 : value z frob28 = (1+((1:K)+z)^2304167)^268419072 := by
    rw [cert_frob28,value_frobBits z hz 14 1103 _ (by decide +kernel),h_norm14,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm28 : value z norm28 = (1+((1:K)+z)^2304167)^268435455 := by
    rw [cert_norm28,value_mul z hz _ _ (by decide +kernel),h_norm14,h_frob28,← pow_add]
  have h_frob29 : value z frob29 = (1+((1:K)+z)^2304167)^536870910 := by
    rw [cert_frob29,value_frobBits z hz 1 1103 _ (by decide +kernel),h_norm28,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm29 : value z norm29 = (1+((1:K)+z)^2304167)^536870911 := by
    rw [cert_norm29,value_mul z hz _ _ (by decide +kernel),h_frob29,h_inputMask]
    exact (pow_succ _ _).symm
  have h_passIndicator : value z passIndicator = indicator 536870911 (((1:K)+z)^2304167) := by
    rw [cert_passIndicator,value_xor,value_one,h_norm29]
    rfl
  have h_failIndicator : value z failIndicator = (1+indicator 536870911 (((1:K)+z)^2304167)) := by
    rw [cert_failIndicator,value_xor,value_one,h_passIndicator]
  have h_linear : value z linear = ((1:K)+z) := by
    rw [cert_linear,value_xor,value_one,value_pow_two,pow_one]
  have h_maskPass : value z maskPass = ((1:K)+z)*indicator 536870911 (((1:K)+z)^2304167) := by
    rw [cert_maskPass,value_mul z hz _ _ (by decide +kernel),h_linear,h_passIndicator]
  have h_rotatedPass : value z rotatedPass = (((1:K)+z)*indicator 536870911 (((1:K)+z)^2304167))*z^1098 := by
    rw [cert_rotatedPass,value_rotate z hz,h_maskPass]
  have h_maskFail : value z maskFail = ((1:K)+z)*(1+indicator 536870911 (((1:K)+z)^2304167)) := by
    rw [cert_maskFail,value_mul z hz _ _ (by decide +kernel),h_linear,h_failIndicator]
  have h_rotatedFail : value z rotatedFail = (((1:K)+z)*(1+indicator 536870911 (((1:K)+z)^2304167)))*z^0 := by
    rw [cert_rotatedFail,value_rotate z hz,h_maskFail]
  exact ⟨h_rotatedPass,h_rotatedFail⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinct : ∃ a b : GaloisField 2 29, a≠1 ∧ a^1103=1 ∧ b≠1 ∧ b^1103=1 ∧
    orderOf (1+a)≠orderOf (1+b) := by
  let K := GaloisField 2 29
  let _ : Fintype K := Fintype.ofFinite K
  have card : Nat.card K=2^29 := GaloisField.card 2 29 (by decide)
  have size : Fintype.card K-1=536870911 := by
    calc
      _ = 2^29-1 := by rw [← Nat.card_eq_fintype_card,card]
      _ = 536870911 := by decide +kernel
  have all (y : K) (hy : y≠0) : y^536870911=1 := by
    simpa only [size] using FiniteField.pow_card_sub_one_eq_one y hy
  obtain ⟨g,hg⟩ := primitive_of_dvd (F:=K) (n:=1103) (by rw [card]; decide +kernel)
  apply mixed (p:=1103) (e:=2304167) (Q:=536870911) (by decide +kernel) all
  · obtain ⟨z,hz,w⟩ := root_with_value (a:=rotatedPass) (by decide) (by decide +kernel) (by decide +kernel) hg
    rw [(evaluated z hz).1] at w
    exact ⟨z,hz,(mul_ne_zero_iff.mp w).1⟩
  · obtain ⟨z,hz,w⟩ := root_with_value (a:=rotatedFail) (by decide) (by decide +kernel) (by decide +kernel) hg
    rw [(evaluated z hz).2] at w
    exact ⟨z,hz,(mul_ne_zero_iff.mp w).1⟩

/-- No positive multiple of 1103 has just one nontrivial binary Ducci period. -/
theorem excluded (k m : ℕ) (hk : 0<k) (divides : 1103 ∣ k) :
    OMA.S_oeis_a138004.nontrivialCycleLengths k ≠ {m} :=
  excludes_multiples hk divides distinct m
end DucciPrime1103

namespace DucciPrime1801
open DucciBitArithmetic DucciPrimeFilter
variable {K : Type*} [Field K]
private theorem one_more (x : K) (j : ℕ) : x*x^j=x^(1+j) := by rw [pow_add,pow_one]
private def test : ℕ := 0x1000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000030000000300000000000000000000000000000000000000000000000000000000000003000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000300000002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_test : test=sparse 25 1801 1082401 1 1 := by decide +kernel
private def inputMask : ℕ := 0x1000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000030000000300000000000000000000000000000000000000000000000000000000000003000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000300000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_inputMask : inputMask=1 ^^^ test := by decide +kernel
private def frob2 : ℕ := 0x800000000000000280000000000000000000000000000000000000000000050000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000028000028000000000000002800000000000000000000005000000000000000500000500000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000280000000000000000000000000000000000000000000050000000000000005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob2 : frob2=frobBits 1801 1801 (2^1%1801) inputMask := by decide +kernel
private def norm2 : ℕ := 0xc08878085e880006de89e003de79e0001e01e00000f1e00000f00f0000f00d80f0f1e8bcf001eda2f3c1e7a1f221e02102101e1102179e0f01179e0000f79e0003c7800003c03c0003c02203c3c02202203c227a2f3c1e6e28bc0045e87c786c08406c3c0440440003c06c0000003c000000f0000000d80f0000880880f0d80840d878f85e8800f451d9e0f3d17910f01101100f0f01100f0000f00f0000078f0001e7bc0001e7a203c1e7a10221e02102101e113e179e0f3d16de003cf45e3c3c06c03c0003c03c00001e3c00001e01e0001e79ef001e45ed800045e84078440d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm2 : norm2=mul 1801 inputMask frob2 := by decide +kernel
private def frob3 : ℕ := 0x280020750aa0002008aa20714000550a28aa2060ea004042a8ff0af1ea00401000fb4015ea55401154406a80aa55101101516bd4007f855101156b81007da0012b802b81aa2077a87f800101aa28f7022a82a855aa0af700aa820200bf405700800201d415ef5080800201deb5ee042a855081deb5ee010004042bdea0ae01000403a80bf40101055403bd4156a855055103bc5156020007f857b81156075007520016f802075aa2022a87f800af5a2a022022a954055808aa200aa95ea00b7c002008015e3d43fc550808015c1811545142a8000a3811544010001542b8100051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob3 : frob3=frobBits 1801 1801 (2^1%1801) norm2 := by decide +kernel
private def norm3 : ℕ := 0x1217a03ee95ef0ebdc75b9a4db419ece2822744bcdaaf5fc5bcd85e49d9215aad9f514d1fafa88dcdbbee467ea8ad99cfb7b3e84211806b9a7393e65c9b2cdf2618b04f9d955d83f8dcf7dd10291229bce8d167acc40386c171223938a81a3d56dbf5dffe5b6204c269d09abf705d8a86fd8546e83bf5642e590c811b69ffeebf6daaf160547271123a0d87008cd79a2c5cf651225022efbcec7f06eaa6e7c8346193ecd364e99f273967580621085f37b7ce66d455f989df76cec457d7e2ca2be6d56a126e49e86cf68febd56cf48b91051cde60b6c9676b8ef5c3dea5df017a13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm3 : norm3=mul 1801 frob3 inputMask := by decide +kernel
private def frob6 : ℕ := 0x16e6ca916e4e9084c83c1ef43f21bb8ce480c61351c297532cee30f0b0dd6037f7473882c667d6fe5334f630fb843a2ef9b95b9480d9ecb2691baf1a70ecfb744b6a39f89a504478e86b97e00d6e34003dfd350d8ef1ec85ee5740a38fc46fb3cc7729c86bff1fff47c75edf82f373db90276f3b3d07edeb8f8bffe3ff584e53b8cf37d88fc7140ba9de84de3dc6c2b2fef000b1dac01fa7585c788829647e715b48bb7cdc3963d7625934de6c04a76a767dd170877c31bcb329fdaf998d04738bbfb01aec343c31dcd32ba50e2b218c049cc77613f0bde0f04c8425c9da254d9db
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob6 : frob6=frobBits 1801 1801 (2^3%1801) norm3 := by decide +kernel
private def norm6 : ℕ := 0x1000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000030000000300000000000000000000000000000000000000000000000000000000000003000000030000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000c00c0000000c000000000000000000000000000000000000000000000000000000000000000000000000000000300000003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm6 : norm6=mul 1801 norm3 frob6 := by decide +kernel
private def frob12 : ℕ := 0x800000000000000280000000000000000000000000000000000000000000050000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000028000028000000000000002800000000000000000000005000000000000000500000500000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000280000000000000000000000000000000000000000000050000000000000005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob12 : frob12=frobBits 1801 1801 (2^6%1801) norm6 := by decide +kernel
private def norm12 : ℕ := 0xc08878085e880006de89e003de79e0001e01e00000f1e00000f00f0000f00d80f0f1e8bcf001eda2f3c1e7a1f221e02102101e1102179e0f01179e0000f79e0003c7800003c03c0003c02203c3c02202203c227a2f3c1e6e28bc0045e87c786c08406c3c0440440003c06c0000003c000000f0000000d80f0000880880f0d80840d878f85e8800f451d9e0f3d17910f01101100f0f01100f0000f00f0000078f0001e7bc0001e7a203c1e7a10221e02102101e113e179e0f3d16de003cf45e3c3c06c03c0003c03c00001e3c00001e01e0001e79ef001e45ed800045e84078440d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm12 : norm12=mul 1801 norm6 frob12 := by decide +kernel
private def frob24 : ℕ := 0x1331004003515ecd91767600010002001020322647515ec488445400098880221220276642004f553a2201000900191332202fefd1322b91be6640111900119101002fe7d8110199be220c88880015d5c8991d454a23211136221d9980801591840088819e77e88804001fbbe44c8c808404c4c89f77e00080445fb9e60444008626a0040666e111b22213114a8ae2644eaea0004444c111f66602206f9fd0020226200262200999f62751322fdfd011332260024002011172abc801099b9011211004464000a888448dea2b89913010200100020001b9ba26cdea2b0008023321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob24 : frob24=frobBits 1801 1801 (2^12%1801) norm12 := by decide +kernel
private def norm24 : ℕ := 0x1c86dce9b8644a96207693d26f6475484d36943fca431938a238800e86a554799d2c2a09919d982fcc00702dfc8a1f37e1cc0d35cc9e7a0ef46bc9d5710d75ee893e7f44753fcc0ae024a3e9b66627e89c0feda0d58252d7e47760b3e737ee8ffaffc772d2225a90a05cda340dd1bb4a10214b762ec0b16ce8142569112d3b8ffd7fc5dfb39f341bb89fad2906ac16dfc0e45f9199b65f14901d40cff2b88bf9f245debac23aae4f58bdc179e4ceb2c0ce1fb3e144fed03800cfd066e6264150d2e678aa9585c00471147263094ff0a5b2c84ab89bd92f25b811a54898765ced84f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm24 : norm24=mul 1801 norm12 frob24 := by decide +kernel
private def frob25 : ℕ := 0xac211a6dbd3e24f6f00a4d093670de42011a8e3196e9830b2edb0d4fc8dd75593dd7da31d957efad635d0790a1c7e5624357e47104412a344e72099cd95ff0a0fc923957630161e1c5b4b9f5a1126ba82951100ad0577daeed606245ffc3dfae10b979546dc6d8ac2d64ee5eb2553b6acd5b72a935e9dc9ad0d46d8ed8aa7a7421d7ef0ffe89181addd6fba82d40222a5057592216be74b68e1e1a031baa7124fc143fea6ce64139c8b1520882389fab091a9f8e142782eb1ad7dfaa6e316faef26abaec4fcac36dd343065da631c5620109ec39b242c9403dbc91f2f6d96210d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_frob25 : frob25=frobBits 1801 1801 (2^1%1801) norm24 := by decide +kernel
private def norm25 : ℕ := 0x1ffffebbfbb63e6ffe2f79f17fe4f2eeaeb123fceb5ae958fbbaa5d7fd37e3f376b7795c216faad7f62dda67f60cce53ef7f3b33609fccbeffc97dafb43aa87dadb33dbdef09ded4345cf7ff76778deeacf026cf9f65e1aafdb547d3c7f0d87be7b9effc2b393978a4535fbbc7d66ba7ffff9759af8f77eb28947a727350ffde779f786c3f8f2f8ab6fd561e9be7cd903cd5dec7b9bbffbce8b0adee43def6f336d6f85570b7d6fa4ffdf4cfe41b3373fbdf29ccc1bf996ed1bfad57da10ea7bb5bb3f1fb2ffae95777c6a5d6b5cff1235d5dd3c9ffa3e7bd1ffd9f1b77f75fffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_norm25 : norm25=mul 1801 frob25 inputMask := by decide +kernel
private def passIndicator : ℕ := 0x1ffffebbfbb63e6ffe2f79f17fe4f2eeaeb123fceb5ae958fbbaa5d7fd37e3f376b7795c216faad7f62dda67f60cce53ef7f3b33609fccbeffc97dafb43aa87dadb33dbdef09ded4345cf7ff76778deeacf026cf9f65e1aafdb547d3c7f0d87be7b9effc2b393978a4535fbbc7d66ba7ffff9759af8f77eb28947a727350ffde779f786c3f8f2f8ab6fd561e9be7cd903cd5dec7b9bbffbce8b0adee43def6f336d6f85570b7d6fa4ffdf4cfe41b3373fbdf29ccc1bf996ed1bfad57da10ea7bb5bb3f1fb2ffae95777c6a5d6b5cff1235d5dd3c9ffa3e7bd1ffd9f1b77f75ffffe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_passIndicator : passIndicator=1 ^^^ norm25 := by decide +kernel
private def failIndicator : ℕ := 0x1ffffebbfbb63e6ffe2f79f17fe4f2eeaeb123fceb5ae958fbbaa5d7fd37e3f376b7795c216faad7f62dda67f60cce53ef7f3b33609fccbeffc97dafb43aa87dadb33dbdef09ded4345cf7ff76778deeacf026cf9f65e1aafdb547d3c7f0d87be7b9effc2b393978a4535fbbc7d66ba7ffff9759af8f77eb28947a727350ffde779f786c3f8f2f8ab6fd561e9be7cd903cd5dec7b9bbffbce8b0adee43def6f336d6f85570b7d6fa4ffdf4cfe41b3373fbdf29ccc1bf996ed1bfad57da10ea7bb5bb3f1fb2ffae95777c6a5d6b5cff1235d5dd3c9ffa3e7bd1ffd9f1b77f75fffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_failIndicator : failIndicator=1 ^^^ passIndicator := by decide +kernel
private def linear : ℕ := 0x3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_linear : linear=1 ^^^ 2^1 := by decide +kernel
private def maskPass : ℕ := 0x3cc0cda42b002718a13802d1733f3d364053def3be90ccfee78075824159bd98be463b0ff781a766ea81a1552f431814d55a1a055c3005b86f0dc4ff886f6d546c6311a637c5ce518019a989633f5106b50a1ae22ff06dfc8744811688c28ca30047d4b4b89ecf5e0cc487abce80000b9eaf091983d79bc8e9695f1006298a188b44091709fdb07fa23ac2856b0457e6348cacc00c539d1f632c4631b155b7b08ff91d87b0ed0061d502c2d55940c617a5542c0abb372c0f7f86e313e8cdecd4120d700f3bf9984bee7bde501365e7e6745a00e428c72006a12d9819e00003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_maskPass : maskPass=mul 1801 linear passIndicator := by decide +kernel
private def rotatedPass : ℕ := 0x3cc0cda42b002718a13802d1733f3d364053def3be90ccfee78075824159bd98be463b0ff781a766ea81a1552f431814d55a1a055c3005b86f0dc4ff886f6d546c6311a637c5ce518019a989633f5106b50a1ae22ff06dfc8744811688c28ca30047d4b4b89ecf5e0cc487abce80000b9eaf091983d79bc8e9695f1006298a188b44091709fdb07fa23ac2856b0457e6348cacc00c539d1f632c4631b155b7b08ff91d87b0ed0061d502c2d55940c617a5542c0abb372c0f7f86e313e8cdecd4120d700f3bf9984bee7bde501365e7e6745a00e428c72006a12d9819e00003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_rotatedPass : rotatedPass=rotate 1801 0 maskPass := by decide +kernel
private def maskFail : ℕ := 0x3cc0cda42b002718a13802d1733f3d364053def3be90ccfee78075824159bd98be463b0ff781a766ea81a1552f431814d55a1a055c3005b86f0dc4ff886f6d546c6311a637c5ce518019a989633f5106b50a1ae22ff06dfc8744811688c28ca30047d4b4b89ecf5e0cc487abce80000b9eaf091983d79bc8e9695f1006298a188b44091709fdb07fa23ac2856b0457e6348cacc00c539d1f632c4631b155b7b08ff91d87b0ed0061d502c2d55940c617a5542c0abb372c0f7f86e313e8cdecd4120d700f3bf9984bee7bde501365e7e6745a00e428c72006a12d9819e00000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_maskFail : maskFail=mul 1801 linear failIndicator := by decide +kernel
private def rotatedFail : ℕ := 0x1e6066d21580138c509c0168b99f9e9b2029ef79df48667f73c03ac120acdecc5f231d87fbc0d3b37540d0aa97a18c0a6aad0d02ae1802dc3786e27fc437b6aa363188d31be2e728c00cd4c4b19fa8835a850d7117f836fe43a2408b446146518023ea5a5c4f67af066243d5e7400005cf57848cc1ebcde474b4af880314c50c45a2048b84fed83fd11d6142b5822bf31a4656600629ce8fb1962318d8aadbd847fc8ec3d8768030ea81616aaca0630bd2aa16055d9b9607bfc37189f466f66a0906b8079dfccc25f73def2809b2f3f33a2d0072146390035096cc0cf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_rotatedFail : rotatedFail=rotate 1801 1780 maskFail := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evaluated [CharP K 2] (z : K) (hz : z^1801=1) :
    value z rotatedPass=(((1:K)+z)*indicator 33554431 (((1:K)+z)^1082401))*z^0 ∧
    value z rotatedFail=(((1:K)+z)*(1+indicator 33554431 (((1:K)+z)^1082401)))*z^1780 := by
  have h_test : value z test = ((1:K)+z)^1082401 := by
    rw [cert_test,value_sparse z hz _ _ _ _ (by decide +kernel),value_one,pow_one,one_mul]
  have h_inputMask : value z inputMask = (1+((1:K)+z)^1082401) := by
    rw [cert_inputMask,value_xor,value_one,h_test]
  have h_frob2 : value z frob2 = (1+((1:K)+z)^1082401)^2 := by
    rw [cert_frob2,value_frobBits z hz 1 1801 _ (by decide +kernel),h_inputMask]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm2 : value z norm2 = (1+((1:K)+z)^1082401)^3 := by
    rw [cert_norm2,value_mul z hz _ _ (by decide +kernel),h_inputMask,h_frob2]
    exact one_more _ _
  have h_frob3 : value z frob3 = (1+((1:K)+z)^1082401)^6 := by
    rw [cert_frob3,value_frobBits z hz 1 1801 _ (by decide +kernel),h_norm2,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm3 : value z norm3 = (1+((1:K)+z)^1082401)^7 := by
    rw [cert_norm3,value_mul z hz _ _ (by decide +kernel),h_frob3,h_inputMask]
    exact (pow_succ _ _).symm
  have h_frob6 : value z frob6 = (1+((1:K)+z)^1082401)^56 := by
    rw [cert_frob6,value_frobBits z hz 3 1801 _ (by decide +kernel),h_norm3,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm6 : value z norm6 = (1+((1:K)+z)^1082401)^63 := by
    rw [cert_norm6,value_mul z hz _ _ (by decide +kernel),h_norm3,h_frob6,← pow_add]
  have h_frob12 : value z frob12 = (1+((1:K)+z)^1082401)^4032 := by
    rw [cert_frob12,value_frobBits z hz 6 1801 _ (by decide +kernel),h_norm6,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm12 : value z norm12 = (1+((1:K)+z)^1082401)^4095 := by
    rw [cert_norm12,value_mul z hz _ _ (by decide +kernel),h_norm6,h_frob12,← pow_add]
  have h_frob24 : value z frob24 = (1+((1:K)+z)^1082401)^16773120 := by
    rw [cert_frob24,value_frobBits z hz 12 1801 _ (by decide +kernel),h_norm12,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm24 : value z norm24 = (1+((1:K)+z)^1082401)^16777215 := by
    rw [cert_norm24,value_mul z hz _ _ (by decide +kernel),h_norm12,h_frob24,← pow_add]
  have h_frob25 : value z frob25 = (1+((1:K)+z)^1082401)^33554430 := by
    rw [cert_frob25,value_frobBits z hz 1 1801 _ (by decide +kernel),h_norm24,← pow_mul]
    exact congrArg (fun m : ℕ => _^m) (by decide +kernel)
  have h_norm25 : value z norm25 = (1+((1:K)+z)^1082401)^33554431 := by
    rw [cert_norm25,value_mul z hz _ _ (by decide +kernel),h_frob25,h_inputMask]
    exact (pow_succ _ _).symm
  have h_passIndicator : value z passIndicator = indicator 33554431 (((1:K)+z)^1082401) := by
    rw [cert_passIndicator,value_xor,value_one,h_norm25]
    rfl
  have h_failIndicator : value z failIndicator = (1+indicator 33554431 (((1:K)+z)^1082401)) := by
    rw [cert_failIndicator,value_xor,value_one,h_passIndicator]
  have h_linear : value z linear = ((1:K)+z) := by
    rw [cert_linear,value_xor,value_one,value_pow_two,pow_one]
  have h_maskPass : value z maskPass = ((1:K)+z)*indicator 33554431 (((1:K)+z)^1082401) := by
    rw [cert_maskPass,value_mul z hz _ _ (by decide +kernel),h_linear,h_passIndicator]
  have h_rotatedPass : value z rotatedPass = (((1:K)+z)*indicator 33554431 (((1:K)+z)^1082401))*z^0 := by
    rw [cert_rotatedPass,value_rotate z hz,h_maskPass]
  have h_maskFail : value z maskFail = ((1:K)+z)*(1+indicator 33554431 (((1:K)+z)^1082401)) := by
    rw [cert_maskFail,value_mul z hz _ _ (by decide +kernel),h_linear,h_failIndicator]
  have h_rotatedFail : value z rotatedFail = (((1:K)+z)*(1+indicator 33554431 (((1:K)+z)^1082401)))*z^1780 := by
    rw [cert_rotatedFail,value_rotate z hz,h_maskFail]
  exact ⟨h_rotatedPass,h_rotatedFail⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinct : ∃ a b : GaloisField 2 25, a≠1 ∧ a^1801=1 ∧ b≠1 ∧ b^1801=1 ∧
    orderOf (1+a)≠orderOf (1+b) := by
  let K := GaloisField 2 25
  let _ : Fintype K := Fintype.ofFinite K
  have card : Nat.card K=2^25 := GaloisField.card 2 25 (by decide)
  have size : Fintype.card K-1=33554431 := by
    calc
      _ = 2^25-1 := by rw [← Nat.card_eq_fintype_card,card]
      _ = 33554431 := by decide +kernel
  have all (y : K) (hy : y≠0) : y^33554431=1 := by
    simpa only [size] using FiniteField.pow_card_sub_one_eq_one y hy
  obtain ⟨g,hg⟩ := primitive_of_dvd (F:=K) (n:=1801) (by rw [card]; decide +kernel)
  apply mixed (p:=1801) (e:=1082401) (Q:=33554431) (by decide +kernel) all
  · obtain ⟨z,hz,w⟩ := root_with_value (a:=rotatedPass) (by decide) (by decide +kernel) (by decide +kernel) hg
    rw [(evaluated z hz).1] at w
    exact ⟨z,hz,(mul_ne_zero_iff.mp w).1⟩
  · obtain ⟨z,hz,w⟩ := root_with_value (a:=rotatedFail) (by decide) (by decide +kernel) (by decide +kernel) hg
    rw [(evaluated z hz).2] at w
    exact ⟨z,hz,(mul_ne_zero_iff.mp w).1⟩

/-- No positive multiple of 1801 has just one nontrivial binary Ducci period. -/
theorem excluded (k m : ℕ) (hk : 0<k) (divides : 1801 ∣ k) :
    OMA.S_oeis_a138004.nontrivialCycleLengths k ≠ {m} :=
  excludes_multiples hk divides distinct m
end DucciPrime1801

namespace DucciPair486737
open DucciBitArithmetic DucciPrimeFilter
private def atRoot : ℕ := 0xf41d7dde5e782006e83b0583bdc1a0dc1760041e7a7bbeb82f5e680b3d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_atRoot : atRoot=sparse 29 233 2304167 1 1 := by decide +kernel
private def liftRoot : ℕ := 0x9b0f30f0003c33c364f39b0ff96bcc57ad0cb29a616bd467ad3fe1b39e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_liftRoot : liftRoot=sparse 29 233 38605 1 1 := by decide +kernel
private def nonunitAtRoot : ℕ := 0xf41d7dde5e782006e83b0583bdc1a0dc1760041e7a7bbeb82f5e680b3c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_nonunitAtRoot : nonunitAtRoot=1 ^^^ atRoot := by decide +kernel
private def translate : ℕ := 0x9b0f30f0003c33c364f39b0ff96bcc57ad0cb29a616bd467ad3fe1b39f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translate : translate=1 ^^^ liftRoot := by decide +kernel
private def translationPower2 : ℕ := 0x70b3956ed3807ac5044146bc0396ed539a1c3fc6f1a7d57eabe58f63fd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower2 : translationPower2=frobBits 233 233 (2^1%233) translate := by decide +kernel
private def translationPower4 : ℕ := 0x5b9127c3e489da2f7dd2b4550be63d59911d5c44cd5e33e85516a5df7b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower4 : translationPower4=frobBits 233 233 (2^1%233) translationPower2 := by decide +kernel
private def translationPower8 : ℕ := 0x159b3e1c1830bf913fa183070f9b3562f8ffce89333891ccc9173ff1f47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower8 : translationPower8=frobBits 233 233 (2^1%233) translationPower4 := by decide +kernel
private def translationPower16 : ℕ := 0x19ca4f7c2ff55f854e0438527afe0c183faf250e103950fd57fa1f7929d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower16 : translationPower16=frobBits 233 233 (2^1%233) translationPower8 := by decide +kernel
private def translationPower17 : ℕ := 0xffac3b3d0891d4678b4332e565b43d1963351e749635f771edad3aec30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower17 : translationPower17=mul 233 translationPower16 translate := by decide +kernel
private def translationPower34 : ℕ := 0x17babe33c07a793a9d43530c1bc8d1b5fb5378956d3c67b0dce5cf28d02
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower34 : translationPower34=frobBits 233 233 (2^1%233) translationPower17 := by decide +kernel
private def translationPower35 : ℕ := 0x1301edd6a216923cf445f659599ceac863658e533ba41557d01a053afda
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower35 : translationPower35=mul 233 translationPower34 translate := by decide +kernel
private def translationPower70 : ℕ := 0xd2c014af3cb9ca7613058f65c612a93b991d59aa8b4ca099a5e4fd7b66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower70 : translationPower70=frobBits 233 233 (2^1%233) translationPower35 := by decide +kernel
private def translationPower140 : ℕ := 0x69876d414189733bc3ec66e0ed325ace00c3c14cb17e9a5df91f459636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower140 : translationPower140=frobBits 233 233 (2^1%233) translationPower70 := by decide +kernel
private def translationPower280 : ℕ := 0x14e70f40a8a788d508910f0658b97d6e3ec13fb7d4b0b7f103b6996871c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower280 : translationPower280=frobBits 233 233 (2^1%233) translationPower140 := by decide +kernel
private def translationPower281 : ℕ := 0x2445c3ea4e220faa1731386d0e886d548311ff9c024ecf7cd44e69ef75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower281 : translationPower281=mul 233 translationPower280 translate := by decide +kernel
private def translationPower562 : ℕ := 0x53191848ad03ab775d6b5202043af672559fd2d192b05e3cc17e75351b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower562 : translationPower562=frobBits 233 233 (2^1%233) translationPower281 := by decide +kernel
private def translationPower1124 : ℕ := 0x11c9784b191e15d7126798143a6678a9bdcadda7289975417110d13a36f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower1124 : translationPower1124=frobBits 233 233 (2^1%233) translationPower562 := by decide +kernel
private def translationPower1125 : ℕ := 0x504b4d90fdbd242acb9f63d3f5c9ad973bd57d6772d6516056c98f0f91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower1125 : translationPower1125=mul 233 translationPower1124 translate := by decide +kernel
private def translationPower2250 : ℕ := 0x59c11d27cd79b1957bbcb7bd865916332936a0bb9e52e9c2ff88fd61a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower2250 : translationPower2250=frobBits 233 233 (2^1%233) translationPower1125 := by decide +kernel
private def translationPower4500 : ℕ := 0x11ca5ad04c1ad964ea86dcfe1f691a4dccbf2a6fd77cae2fdf11e09e485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower4500 : translationPower4500=frobBits 233 233 (2^1%233) translationPower2250 := by decide +kernel
private def translationPower9000 : ℕ := 0x90f97258e77d844c3c55f33db5da4c7e26755b7da92bfe00ebde30c0b3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower9000 : translationPower9000=frobBits 233 233 (2^1%233) translationPower4500 := by decide +kernel
private def translationPower18000 : ℕ := 0x70957ea49e9719b16f1fdbece10c4d7d56a808dcefd3d6ada2d8a8e70d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower18000 : translationPower18000=frobBits 233 233 (2^1%233) translationPower9000 := by decide +kernel
private def translationPower18001 : ℕ := 0x52c79a393de3c21989a8d36f5c97a5c265194ff674860b73421da953e9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower18001 : translationPower18001=mul 233 translationPower18000 translate := by decide +kernel
private def translationPower36002 : ℕ := 0x19d22c1eb1a343b0d7fdbe17b84214a0e535a7302c83db6ec9b925dee3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower36002 : translationPower36002=frobBits 233 233 (2^1%233) translationPower18001 := by decide +kernel
private def translationPower72004 : ℕ := 0x110e4a8d6132d11ee3785a206d842a7d16d9efef8e3ef418eb3f15c5605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower72004 : translationPower72004=frobBits 233 233 (2^1%233) translationPower36002 := by decide +kernel
private def translationPower72005 : ℕ := 0x13dbc172b185fd65366979f69ac38d8366ba13d738fb847e238bf3e27dc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower72005 : translationPower72005=mul 233 translationPower72004 translate := by decide +kernel
private def translationPower144010 : ℕ := 0x1c2adb6bc45ce8327d1b50deafdcf48929f5e248fe0efdf25f62c17f178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower144010 : translationPower144010=frobBits 233 233 (2^1%233) translationPower72005 := by decide +kernel
private def translationPower288020 : ℕ := 0xe8432669f79b76ac1848fd7e2056d75bfd84b3dd942cfa233ffda93fc8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower288020 : translationPower288020=frobBits 233 233 (2^1%233) translationPower144010 := by decide +kernel
private def translationPower576040 : ℕ := 0x13f314d57d34a1a65afdbf1e39a8e727d44a40d257ffddbee43055dda68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower576040 : translationPower576040=frobBits 233 233 (2^1%233) translationPower288020 := by decide +kernel
private def translationPower576041 : ℕ := 0x175b1a5409f011c40b230b3b9c9aeea4e447c7fa6cc74b634320f63a503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower576041 : translationPower576041=mul 233 translationPower576040 translate := by decide +kernel
private def translationPower1152082 : ℕ := 0xce98f690b21dd81575ee9450d0bd1845368712852682f7b4ad64b32a2f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower1152082 : translationPower1152082=frobBits 233 233 (2^1%233) translationPower576041 := by decide +kernel
private def translationPower1152083 : ℕ := 0x80256db6b7d44504fe572daf2ab588b3e3a86d8d448ac00a24d2816e58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower1152083 : translationPower1152083=mul 233 translationPower1152082 translate := by decide +kernel
private def translationPower2304166 : ℕ := 0x6045075c8f6ce29e73caf9981848c4582aaa4c8e9279a66a83367699e0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower2304166 : translationPower2304166=frobBits 233 233 (2^1%233) translationPower1152083 := by decide +kernel
private def translationPower2304167 : ℕ := 0x3fd41222ac3c0a71a07f7bd1e71b8d1520191a5fa1520585e199a17602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_translationPower2304167 : translationPower2304167=mul 233 translationPower2304166 translate := by decide +kernel
private def indicatorBase : ℕ := 0x3fd41222ac3c0a71a07f7bd1e71b8d1520191a5fa1520585e199a17603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_indicatorBase : indicatorBase=1 ^^^ translationPower2304167 := by decide +kernel
private def fieldPower2 : ℕ := 0x53abb98c00834303663957ec01330e80b3401bfe8be3e9c4ab1f94a2a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower2 : fieldPower2=frobBits 233 233 (2^1%233) indicatorBase := by decide +kernel
private def fieldPower3 : ℕ := 0x1126ae14ebbff69b9a75a1e4e4328995b5be3b75003de062ed4b0f8efee
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower3 : fieldPower3=mul 233 fieldPower2 indicatorBase := by decide +kernel
private def fieldPower6 : ℕ := 0x1c1934f336f548d6f37b3aaaa8f71f6a0b60edcf310ef087f4856d77474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower6 : fieldPower6=frobBits 233 233 (2^1%233) fieldPower3 := by decide +kernel
private def fieldPower7 : ℕ := 0xb32048cc3e9f2ebbe5e1af4cbba832ed9181052f59ed00d6546f1e4def
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower7 : fieldPower7=mul 233 fieldPower6 indicatorBase := by decide +kernel
private def fieldPower14 : ℕ := 0x126d6d3410960292813ae75bbc37e73a2aa59be11b23edd2976b2f37457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower14 : fieldPower14=frobBits 233 233 (2^1%233) fieldPower7 := by decide +kernel
private def fieldPower15 : ℕ := 0x1036800d2307f026ff105942b8737924ad9ecf162fa412dad62fe7f457b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower15 : fieldPower15=mul 233 fieldPower14 indicatorBase := by decide +kernel
private def fieldPower30 : ℕ := 0x18412ce71415478d703940effc4120b2efbc4d11ca4dd5637f51a939fe5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower30 : fieldPower30=frobBits 233 233 (2^1%233) fieldPower15 := by decide +kernel
private def fieldPower31 : ℕ := 0x177f8be65c17ccc966f51c6323c474cbd31d4fef01f0b9eafaebf410e10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower31 : fieldPower31=mul 233 fieldPower30 indicatorBase := by decide +kernel
private def fieldPower62 : ℕ := 0xdacffba523fb1a5dfc558aa97d2865cb5e6eddc4fc4f579203a85c0b88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower62 : fieldPower62=frobBits 233 233 (2^1%233) fieldPower31 := by decide +kernel
private def fieldPower63 : ℕ := 0x29cfe6e531946c7fba74fe70e4df360f13e24cc232614dcddcab6c4c15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower63 : fieldPower63=mul 233 fieldPower62 indicatorBase := by decide +kernel
private def fieldPower126 : ℕ := 0x11620fd2baf5e2e18d2d0a48d0e3c0bbaf3f25bd97aee4f947a1878ab93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower126 : fieldPower126=frobBits 233 233 (2^1%233) fieldPower63 := by decide +kernel
private def fieldPower127 : ℕ := 0xc6c2d4df7ed3a28857819ac417fa0d5a2a4d7d8f23e909c9d291c04fa4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower127 : fieldPower127=mul 233 fieldPower126 indicatorBase := by decide +kernel
private def fieldPower254 : ℕ := 0x791b6c066c9879bfdbea7d86a756612049dae151a4e32958009affe610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower254 : fieldPower254=frobBits 233 233 (2^1%233) fieldPower127 := by decide +kernel
private def fieldPower255 : ℕ := 0x4a63e416a8a3e8b42f169df8607838dbf1f798460b28607ed5fffc7f8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower255 : fieldPower255=mul 233 fieldPower254 indicatorBase := by decide +kernel
private def fieldPower510 : ℕ := 0x548734f57ab5d15cb62303602ef24629c023fd4db31fdfff55a155fe0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower510 : fieldPower510=frobBits 233 233 (2^1%233) fieldPower255 := by decide +kernel
private def fieldPower511 : ℕ := 0x13b98ba7834caa83c6d2e0453bb780aaee2bffb7ee1064887e371889695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower511 : fieldPower511=mul 233 fieldPower510 indicatorBase := by decide +kernel
private def fieldPower1022 : ℕ := 0xc6e6f4f426e75ff5479d7c76232016b84a68977e051d09c2e2e39ee111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower1022 : fieldPower1022=frobBits 233 233 (2^1%233) fieldPower511 := by decide +kernel
private def fieldPower1023 : ℕ := 0xfeb04bea41e463a71816f9700e15ee48887ca18b2e0f68eb2dc7bf34c5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower1023 : fieldPower1023=mul 233 fieldPower1022 indicatorBase := by decide +kernel
private def fieldPower2046 : ℕ := 0x7eba62c04837fa660940ef0c5e02f71ec0f4458e7bf09fc5552f10d8bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower2046 : fieldPower2046=frobBits 233 233 (2^1%233) fieldPower1023 := by decide +kernel
private def fieldPower2047 : ℕ := 0x1d624b01cab99c3db9db547d65a7a8c0b52d3fefddc30cf062c09dea689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower2047 : fieldPower2047=mul 233 fieldPower2046 indicatorBase := by decide +kernel
private def fieldPower4094 : ℕ := 0xf88a471926d105fd7677f1f1f807a8f2f5a8b68cd80ae9db5ce61ee261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower4094 : fieldPower4094=frobBits 233 233 (2^1%233) fieldPower2047 := by decide +kernel
private def fieldPower4095 : ℕ := 0xb341ec15864e48193165a18a56b6d9fc56fa3885d85275c1c3373c0af6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower4095 : fieldPower4095=mul 233 fieldPower4094 indicatorBase := by decide +kernel
private def fieldPower8190 : ℕ := 0x163d7d811be7d448de04a197b483104b593d08b58a705b527588a66df3c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower8190 : fieldPower8190=frobBits 233 233 (2^1%233) fieldPower4095 := by decide +kernel
private def fieldPower8191 : ℕ := 0xfa2eb5ff0fab9f6579291408f53853a59c96dec4fcae4961254fefa5ab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower8191 : fieldPower8191=mul 233 fieldPower8190 indicatorBase := by decide +kernel
private def fieldPower16382 : ℕ := 0x12fe6136b72c9befbd47ab277f0eede18cbb48324919855747fcc93e44d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower16382 : fieldPower16382=frobBits 233 233 (2^1%233) fieldPower8191 := by decide +kernel
private def fieldPower16383 : ℕ := 0x2f62ae173fa6510833708fb7da7ff6c2732dcfead38fb3957af7cac850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower16383 : fieldPower16383=mul 233 fieldPower16382 indicatorBase := by decide +kernel
private def fieldPower32766 : ℕ := 0x1167a8e17272e51dad7fee65b0dc0d56507c39b95647fb7daecf24abbaa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower32766 : fieldPower32766=frobBits 233 233 (2^1%233) fieldPower16383 := by decide +kernel
private def fieldPower32767 : ℕ := 0x1e3b8719390e5c0b04f0a704103ed8b5efeedf7ebf5bab4a24c71c4a4ff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower32767 : fieldPower32767=mul 233 fieldPower32766 indicatorBase := by decide +kernel
private def fieldPower65534 : ℕ := 0xef13f6f55ed4f1d7b5d46f5db94566c5186e84325a9509509046ba7df5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower65534 : fieldPower65534=frobBits 233 233 (2^1%233) fieldPower32767 := by decide +kernel
private def fieldPower65535 : ℕ := 0x75e73129dc8167c5916a47db6aab7b4952669b0e5842887c336e73abf5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower65535 : fieldPower65535=mul 233 fieldPower65534 indicatorBase := by decide +kernel
private def fieldPower131070 : ℕ := 0x14f98eb1b86949661eda87411ca1aac48e095da270d1efcb78f6667779b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower131070 : fieldPower131070=frobBits 233 233 (2^1%233) fieldPower65535 := by decide +kernel
private def fieldPower131071 : ℕ := 0xec927ab03aca32e7e2ae0b01909cedaedc2125e96899453bcf3765c6f9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower131071 : fieldPower131071=mul 233 fieldPower131070 indicatorBase := by decide +kernel
private def fieldPower262142 : ℕ := 0x7b6c74d35aa6238413f6693642c36b1abb07677a55279514b1d034fd6b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower262142 : fieldPower262142=frobBits 233 233 (2^1%233) fieldPower131071 := by decide +kernel
private def fieldPower262143 : ℕ := 0x152120c3a15e436e269298afd405a7d8d74cf3903e5b3f507a350cfb637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower262143 : fieldPower262143=mul 233 fieldPower262142 indicatorBase := by decide +kernel
private def fieldPower524286 : ℕ := 0x1d9c25197107857a74188af5c13cf2f571b209764a5332af8dd451ca71f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower524286 : fieldPower524286=frobBits 233 233 (2^1%233) fieldPower262143 := by decide +kernel
private def fieldPower524287 : ℕ := 0xbd9cec94cb5cb0088425469d65bcda931d2566c3467780a2bb8a39f155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower524287 : fieldPower524287=mul 233 fieldPower524286 indicatorBase := by decide +kernel
private def fieldPower1048574 : ℕ := 0x166e9a5a97b2c319c3c728db836951560204c064dcd4a64adcb5da3b939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower1048574 : fieldPower1048574=frobBits 233 233 (2^1%233) fieldPower524287 := by decide +kernel
private def fieldPower1048575 : ℕ := 0x1f48730f01e8747db2148f67f8fdf07dce68da804ea0ddf664fc4949fbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower1048575 : fieldPower1048575=mul 233 fieldPower1048574 indicatorBase := by decide +kernel
private def fieldPower2097150 : ℕ := 0xbfd9705e96c07bc440aa305ecc0af9f3d7149c307fda1aebb06bfdefc5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower2097150 : fieldPower2097150=frobBits 233 233 (2^1%233) fieldPower1048575 := by decide +kernel
private def fieldPower2097151 : ℕ := 0x7735bf4fba0805527072f8b93bfe983049ad09626dab75d32cb19fdd98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower2097151 : fieldPower2097151=mul 233 fieldPower2097150 indicatorBase := by decide +kernel
private def fieldPower4194302 : ℕ := 0x14a8f8298e3eed92ae3b60434514ccd971bd10f867ae523e1d7f3fbeb60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower4194302 : fieldPower4194302=frobBits 233 233 (2^1%233) fieldPower2097151 := by decide +kernel
private def fieldPower4194303 : ℕ := 0x1a18e88b18589d850f52c849ae05810e5347bb2e30c8fa03d85d70c2540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower4194303 : fieldPower4194303=mul 233 fieldPower4194302 indicatorBase := by decide +kernel
private def fieldPower8388606 : ℕ := 0x1a254b12f303567c5a45ca520f8e05dc42a8dd368315935a27a0419b000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower8388606 : fieldPower8388606=frobBits 233 233 (2^1%233) fieldPower4194303 := by decide +kernel
private def fieldPower8388607 : ℕ := 0x1934239c041a394dc52d2e69fcc625c306be90acbc1f074f0e888cd409f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower8388607 : fieldPower8388607=mul 233 fieldPower8388606 indicatorBase := by decide +kernel
private def fieldPower16777214 : ℕ := 0x1f087881647f4e9004c50e752a1dd28bd18d728d66a4a60faf9380a435d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower16777214 : fieldPower16777214=frobBits 233 233 (2^1%233) fieldPower8388607 := by decide +kernel
private def fieldPower16777215 : ℕ := 0x8ea7baea74da51d3fc5b98110bf8aa5a96344add661d365d595cf8451f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower16777215 : fieldPower16777215=mul 233 fieldPower16777214 indicatorBase := by decide +kernel
private def fieldPower33554430 : ℕ := 0x643b664bb6a73a324ed979b61c81f987beb959b3e1b150d5c032bba177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower33554430 : fieldPower33554430=frobBits 233 233 (2^1%233) fieldPower16777215 := by decide +kernel
private def fieldPower33554431 : ℕ := 0x1f765f0de5db42b58c41c94661f3da3a67a02bb7817df54b4c77f2ca565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower33554431 : fieldPower33554431=mul 233 fieldPower33554430 indicatorBase := by decide +kernel
private def fieldPower67108862 : ℕ := 0xafce9e1dee802cef4dbde2891773ddb1384d10f8359d5f0e50ee93bcb3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower67108862 : fieldPower67108862=frobBits 233 233 (2^1%233) fieldPower33554431 := by decide +kernel
private def fieldPower67108863 : ℕ := 0x11acf0495b3726de4949f3bdd1c9aa6b0f1c560e4da50e5ee0d6d259263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower67108863 : fieldPower67108863=mul 233 fieldPower67108862 indicatorBase := by decide +kernel
private def fieldPower134217726 : ℕ := 0x94e7287f8158319ca2d69ad34e39aa5c31dc74aad3b6f9ac91e924b627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower134217726 : fieldPower134217726=frobBits 233 233 (2^1%233) fieldPower67108863 := by decide +kernel
private def fieldPower134217727 : ℕ := 0x2b6332bb92d8b1becbacb4150b6b981193d0b67a99c1a5ea2bd666db1a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower134217727 : fieldPower134217727=mul 233 fieldPower134217726 indicatorBase := by decide +kernel
private def fieldPower268435454 : ℕ := 0x142238b4387d322e7b4976ce163d0a3ee3976e62c67d9149c9473cf23e4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower268435454 : fieldPower268435454=frobBits 233 233 (2^1%233) fieldPower134217727 := by decide +kernel
private def fieldPower268435455 : ℕ := 0xecd9f475faff2c20b3df53f91154856d122bc9032acb6a8ce4e6007f0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower268435455 : fieldPower268435455=mul 233 fieldPower268435454 indicatorBase := by decide +kernel
private def fieldPower536870910 : ℕ := 0x403b3c79a1ae8c4fd8eba22faec678471466c2f8fe98d6bea08095dd88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower536870910 : fieldPower536870910=frobBits 233 233 (2^1%233) fieldPower268435455 := by decide +kernel
private def fieldPower536870911 : ℕ := 0x4d3c83fd6047bfe9db51194bb3ffab61f8b79dd595f19c77f7d6ffefb7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_fieldPower536870911 : fieldPower536870911=mul 233 fieldPower536870910 indicatorBase := by decide +kernel
private def flag : ℕ := 0x4d3c83fd6047bfe9db51194bb3ffab61f8b79dd595f19c77f7d6ffefb6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_flag : flag=1 ^^^ fieldPower536870911 := by decide +kernel
private def linear : ℕ := 0x3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_linear : linear=1 ^^^ 2^1 := by decide +kernel
private def leftSide : ℕ := 0x11c278662e288600b384d0e84c642e16439a00c228e8cc3c871e2b81d44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_leftSide : leftSide=mul 233 linear nonunitAtRoot := by decide +kernel
private def rightSide : ℕ := 0xd0b1d72690414817f9e8aae77a5c71879deb385467fbc38e17518ea5be
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_rightSide : rightSide=mul 233 translate flag := by decide +kernel
private def whole : ℕ := 0x1f97444234c6bd47c98000dba60262a619a88909d4410418ec666549c8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_whole : whole=mul 233 leftSide rightSide := by decide +kernel
private def witness : ℕ := 0x1f97444234c6bd47c98000dba60262a619a88909d4410418ec666549c8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witness : witness=rotate 233 0 whole := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem evaluated {K : Type*} [Field K] [CharP K 2] (z : K) (hz : z^233=1) : value z witness = ((((1:K)+z)*(1+((1:K)+z)^2304167))*((1+((1:K)+z)^38605)*indicator 536870911 ((1+((1:K)+z)^38605)^2304167)))*z^0 := by
  have h_atRoot : value z atRoot=((1:K)+z)^2304167 := by
    rw [c_atRoot,value_sparse z hz _ _ _ _ (by decide +kernel),value_one,pow_one,one_mul]
  have h_liftRoot : value z liftRoot=((1:K)+z)^38605 := by
    rw [c_liftRoot,value_sparse z hz _ _ _ _ (by decide +kernel),value_one,pow_one,one_mul]
  have h_nonunitAtRoot : value z nonunitAtRoot=(1+((1:K)+z)^2304167) := by
    rw [c_nonunitAtRoot,value_xor,value_one,h_atRoot]
  have h_translate : value z translate=(1+((1:K)+z)^38605) := by
    rw [c_translate,value_xor,value_one,h_liftRoot]
  have h_translationPower2 : value z translationPower2=(1+((1:K)+z)^38605)^2 := by
    rw [c_translationPower2,value_frobBits z hz 1 233 _ (by decide +kernel),h_translate] <;> rfl
  have h_translationPower4 : value z translationPower4=(1+((1:K)+z)^38605)^4 := by
    rw [c_translationPower4,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower2,← pow_mul] <;> rfl
  have h_translationPower8 : value z translationPower8=(1+((1:K)+z)^38605)^8 := by
    rw [c_translationPower8,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower4,← pow_mul] <;> rfl
  have h_translationPower16 : value z translationPower16=(1+((1:K)+z)^38605)^16 := by
    rw [c_translationPower16,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower8,← pow_mul] <;> rfl
  have h_translationPower17 : value z translationPower17=(1+((1:K)+z)^38605)^17 := by
    rw [c_translationPower17,value_mul z hz _ _ (by decide +kernel),h_translationPower16,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower34 : value z translationPower34=(1+((1:K)+z)^38605)^34 := by
    rw [c_translationPower34,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower17,← pow_mul] <;> rfl
  have h_translationPower35 : value z translationPower35=(1+((1:K)+z)^38605)^35 := by
    rw [c_translationPower35,value_mul z hz _ _ (by decide +kernel),h_translationPower34,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower70 : value z translationPower70=(1+((1:K)+z)^38605)^70 := by
    rw [c_translationPower70,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower35,← pow_mul] <;> rfl
  have h_translationPower140 : value z translationPower140=(1+((1:K)+z)^38605)^140 := by
    rw [c_translationPower140,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower70,← pow_mul] <;> rfl
  have h_translationPower280 : value z translationPower280=(1+((1:K)+z)^38605)^280 := by
    rw [c_translationPower280,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower140,← pow_mul] <;> rfl
  have h_translationPower281 : value z translationPower281=(1+((1:K)+z)^38605)^281 := by
    rw [c_translationPower281,value_mul z hz _ _ (by decide +kernel),h_translationPower280,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower562 : value z translationPower562=(1+((1:K)+z)^38605)^562 := by
    rw [c_translationPower562,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower281,← pow_mul] <;> rfl
  have h_translationPower1124 : value z translationPower1124=(1+((1:K)+z)^38605)^1124 := by
    rw [c_translationPower1124,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower562,← pow_mul] <;> rfl
  have h_translationPower1125 : value z translationPower1125=(1+((1:K)+z)^38605)^1125 := by
    rw [c_translationPower1125,value_mul z hz _ _ (by decide +kernel),h_translationPower1124,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower2250 : value z translationPower2250=(1+((1:K)+z)^38605)^2250 := by
    rw [c_translationPower2250,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower1125,← pow_mul] <;> rfl
  have h_translationPower4500 : value z translationPower4500=(1+((1:K)+z)^38605)^4500 := by
    rw [c_translationPower4500,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower2250,← pow_mul] <;> rfl
  have h_translationPower9000 : value z translationPower9000=(1+((1:K)+z)^38605)^9000 := by
    rw [c_translationPower9000,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower4500,← pow_mul] <;> rfl
  have h_translationPower18000 : value z translationPower18000=(1+((1:K)+z)^38605)^18000 := by
    rw [c_translationPower18000,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower9000,← pow_mul] <;> rfl
  have h_translationPower18001 : value z translationPower18001=(1+((1:K)+z)^38605)^18001 := by
    rw [c_translationPower18001,value_mul z hz _ _ (by decide +kernel),h_translationPower18000,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower36002 : value z translationPower36002=(1+((1:K)+z)^38605)^36002 := by
    rw [c_translationPower36002,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower18001,← pow_mul] <;> rfl
  have h_translationPower72004 : value z translationPower72004=(1+((1:K)+z)^38605)^72004 := by
    rw [c_translationPower72004,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower36002,← pow_mul] <;> rfl
  have h_translationPower72005 : value z translationPower72005=(1+((1:K)+z)^38605)^72005 := by
    rw [c_translationPower72005,value_mul z hz _ _ (by decide +kernel),h_translationPower72004,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower144010 : value z translationPower144010=(1+((1:K)+z)^38605)^144010 := by
    rw [c_translationPower144010,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower72005,← pow_mul] <;> rfl
  have h_translationPower288020 : value z translationPower288020=(1+((1:K)+z)^38605)^288020 := by
    rw [c_translationPower288020,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower144010,← pow_mul] <;> rfl
  have h_translationPower576040 : value z translationPower576040=(1+((1:K)+z)^38605)^576040 := by
    rw [c_translationPower576040,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower288020,← pow_mul] <;> rfl
  have h_translationPower576041 : value z translationPower576041=(1+((1:K)+z)^38605)^576041 := by
    rw [c_translationPower576041,value_mul z hz _ _ (by decide +kernel),h_translationPower576040,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower1152082 : value z translationPower1152082=(1+((1:K)+z)^38605)^1152082 := by
    rw [c_translationPower1152082,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower576041,← pow_mul] <;> rfl
  have h_translationPower1152083 : value z translationPower1152083=(1+((1:K)+z)^38605)^1152083 := by
    rw [c_translationPower1152083,value_mul z hz _ _ (by decide +kernel),h_translationPower1152082,h_translate]
    exact (pow_succ _ _).symm
  have h_translationPower2304166 : value z translationPower2304166=(1+((1:K)+z)^38605)^2304166 := by
    rw [c_translationPower2304166,value_frobBits z hz 1 233 _ (by decide +kernel),h_translationPower1152083,← pow_mul] <;> rfl
  have h_translationPower2304167 : value z translationPower2304167=(1+((1:K)+z)^38605)^2304167 := by
    rw [c_translationPower2304167,value_mul z hz _ _ (by decide +kernel),h_translationPower2304166,h_translate]
    exact (pow_succ _ _).symm
  have h_indicatorBase : value z indicatorBase=(1+(1+((1:K)+z)^38605)^2304167) := by
    rw [c_indicatorBase,value_xor,value_one,h_translationPower2304167]
  have h_fieldPower2 : value z fieldPower2=(1+(1+((1:K)+z)^38605)^2304167)^2 := by
    rw [c_fieldPower2,value_frobBits z hz 1 233 _ (by decide +kernel),h_indicatorBase] <;> rfl
  have h_fieldPower3 : value z fieldPower3=(1+(1+((1:K)+z)^38605)^2304167)^3 := by
    rw [c_fieldPower3,value_mul z hz _ _ (by decide +kernel),h_fieldPower2,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower6 : value z fieldPower6=(1+(1+((1:K)+z)^38605)^2304167)^6 := by
    rw [c_fieldPower6,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower3,← pow_mul] <;> rfl
  have h_fieldPower7 : value z fieldPower7=(1+(1+((1:K)+z)^38605)^2304167)^7 := by
    rw [c_fieldPower7,value_mul z hz _ _ (by decide +kernel),h_fieldPower6,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower14 : value z fieldPower14=(1+(1+((1:K)+z)^38605)^2304167)^14 := by
    rw [c_fieldPower14,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower7,← pow_mul] <;> rfl
  have h_fieldPower15 : value z fieldPower15=(1+(1+((1:K)+z)^38605)^2304167)^15 := by
    rw [c_fieldPower15,value_mul z hz _ _ (by decide +kernel),h_fieldPower14,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower30 : value z fieldPower30=(1+(1+((1:K)+z)^38605)^2304167)^30 := by
    rw [c_fieldPower30,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower15,← pow_mul] <;> rfl
  have h_fieldPower31 : value z fieldPower31=(1+(1+((1:K)+z)^38605)^2304167)^31 := by
    rw [c_fieldPower31,value_mul z hz _ _ (by decide +kernel),h_fieldPower30,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower62 : value z fieldPower62=(1+(1+((1:K)+z)^38605)^2304167)^62 := by
    rw [c_fieldPower62,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower31,← pow_mul] <;> rfl
  have h_fieldPower63 : value z fieldPower63=(1+(1+((1:K)+z)^38605)^2304167)^63 := by
    rw [c_fieldPower63,value_mul z hz _ _ (by decide +kernel),h_fieldPower62,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower126 : value z fieldPower126=(1+(1+((1:K)+z)^38605)^2304167)^126 := by
    rw [c_fieldPower126,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower63,← pow_mul] <;> rfl
  have h_fieldPower127 : value z fieldPower127=(1+(1+((1:K)+z)^38605)^2304167)^127 := by
    rw [c_fieldPower127,value_mul z hz _ _ (by decide +kernel),h_fieldPower126,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower254 : value z fieldPower254=(1+(1+((1:K)+z)^38605)^2304167)^254 := by
    rw [c_fieldPower254,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower127,← pow_mul] <;> rfl
  have h_fieldPower255 : value z fieldPower255=(1+(1+((1:K)+z)^38605)^2304167)^255 := by
    rw [c_fieldPower255,value_mul z hz _ _ (by decide +kernel),h_fieldPower254,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower510 : value z fieldPower510=(1+(1+((1:K)+z)^38605)^2304167)^510 := by
    rw [c_fieldPower510,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower255,← pow_mul] <;> rfl
  have h_fieldPower511 : value z fieldPower511=(1+(1+((1:K)+z)^38605)^2304167)^511 := by
    rw [c_fieldPower511,value_mul z hz _ _ (by decide +kernel),h_fieldPower510,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower1022 : value z fieldPower1022=(1+(1+((1:K)+z)^38605)^2304167)^1022 := by
    rw [c_fieldPower1022,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower511,← pow_mul] <;> rfl
  have h_fieldPower1023 : value z fieldPower1023=(1+(1+((1:K)+z)^38605)^2304167)^1023 := by
    rw [c_fieldPower1023,value_mul z hz _ _ (by decide +kernel),h_fieldPower1022,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower2046 : value z fieldPower2046=(1+(1+((1:K)+z)^38605)^2304167)^2046 := by
    rw [c_fieldPower2046,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower1023,← pow_mul] <;> rfl
  have h_fieldPower2047 : value z fieldPower2047=(1+(1+((1:K)+z)^38605)^2304167)^2047 := by
    rw [c_fieldPower2047,value_mul z hz _ _ (by decide +kernel),h_fieldPower2046,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower4094 : value z fieldPower4094=(1+(1+((1:K)+z)^38605)^2304167)^4094 := by
    rw [c_fieldPower4094,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower2047,← pow_mul] <;> rfl
  have h_fieldPower4095 : value z fieldPower4095=(1+(1+((1:K)+z)^38605)^2304167)^4095 := by
    rw [c_fieldPower4095,value_mul z hz _ _ (by decide +kernel),h_fieldPower4094,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower8190 : value z fieldPower8190=(1+(1+((1:K)+z)^38605)^2304167)^8190 := by
    rw [c_fieldPower8190,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower4095,← pow_mul] <;> rfl
  have h_fieldPower8191 : value z fieldPower8191=(1+(1+((1:K)+z)^38605)^2304167)^8191 := by
    rw [c_fieldPower8191,value_mul z hz _ _ (by decide +kernel),h_fieldPower8190,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower16382 : value z fieldPower16382=(1+(1+((1:K)+z)^38605)^2304167)^16382 := by
    rw [c_fieldPower16382,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower8191,← pow_mul] <;> rfl
  have h_fieldPower16383 : value z fieldPower16383=(1+(1+((1:K)+z)^38605)^2304167)^16383 := by
    rw [c_fieldPower16383,value_mul z hz _ _ (by decide +kernel),h_fieldPower16382,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower32766 : value z fieldPower32766=(1+(1+((1:K)+z)^38605)^2304167)^32766 := by
    rw [c_fieldPower32766,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower16383,← pow_mul] <;> rfl
  have h_fieldPower32767 : value z fieldPower32767=(1+(1+((1:K)+z)^38605)^2304167)^32767 := by
    rw [c_fieldPower32767,value_mul z hz _ _ (by decide +kernel),h_fieldPower32766,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower65534 : value z fieldPower65534=(1+(1+((1:K)+z)^38605)^2304167)^65534 := by
    rw [c_fieldPower65534,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower32767,← pow_mul] <;> rfl
  have h_fieldPower65535 : value z fieldPower65535=(1+(1+((1:K)+z)^38605)^2304167)^65535 := by
    rw [c_fieldPower65535,value_mul z hz _ _ (by decide +kernel),h_fieldPower65534,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower131070 : value z fieldPower131070=(1+(1+((1:K)+z)^38605)^2304167)^131070 := by
    rw [c_fieldPower131070,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower65535,← pow_mul] <;> rfl
  have h_fieldPower131071 : value z fieldPower131071=(1+(1+((1:K)+z)^38605)^2304167)^131071 := by
    rw [c_fieldPower131071,value_mul z hz _ _ (by decide +kernel),h_fieldPower131070,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower262142 : value z fieldPower262142=(1+(1+((1:K)+z)^38605)^2304167)^262142 := by
    rw [c_fieldPower262142,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower131071,← pow_mul] <;> rfl
  have h_fieldPower262143 : value z fieldPower262143=(1+(1+((1:K)+z)^38605)^2304167)^262143 := by
    rw [c_fieldPower262143,value_mul z hz _ _ (by decide +kernel),h_fieldPower262142,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower524286 : value z fieldPower524286=(1+(1+((1:K)+z)^38605)^2304167)^524286 := by
    rw [c_fieldPower524286,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower262143,← pow_mul] <;> rfl
  have h_fieldPower524287 : value z fieldPower524287=(1+(1+((1:K)+z)^38605)^2304167)^524287 := by
    rw [c_fieldPower524287,value_mul z hz _ _ (by decide +kernel),h_fieldPower524286,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower1048574 : value z fieldPower1048574=(1+(1+((1:K)+z)^38605)^2304167)^1048574 := by
    rw [c_fieldPower1048574,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower524287,← pow_mul] <;> rfl
  have h_fieldPower1048575 : value z fieldPower1048575=(1+(1+((1:K)+z)^38605)^2304167)^1048575 := by
    rw [c_fieldPower1048575,value_mul z hz _ _ (by decide +kernel),h_fieldPower1048574,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower2097150 : value z fieldPower2097150=(1+(1+((1:K)+z)^38605)^2304167)^2097150 := by
    rw [c_fieldPower2097150,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower1048575,← pow_mul] <;> rfl
  have h_fieldPower2097151 : value z fieldPower2097151=(1+(1+((1:K)+z)^38605)^2304167)^2097151 := by
    rw [c_fieldPower2097151,value_mul z hz _ _ (by decide +kernel),h_fieldPower2097150,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower4194302 : value z fieldPower4194302=(1+(1+((1:K)+z)^38605)^2304167)^4194302 := by
    rw [c_fieldPower4194302,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower2097151,← pow_mul] <;> rfl
  have h_fieldPower4194303 : value z fieldPower4194303=(1+(1+((1:K)+z)^38605)^2304167)^4194303 := by
    rw [c_fieldPower4194303,value_mul z hz _ _ (by decide +kernel),h_fieldPower4194302,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower8388606 : value z fieldPower8388606=(1+(1+((1:K)+z)^38605)^2304167)^8388606 := by
    rw [c_fieldPower8388606,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower4194303,← pow_mul] <;> rfl
  have h_fieldPower8388607 : value z fieldPower8388607=(1+(1+((1:K)+z)^38605)^2304167)^8388607 := by
    rw [c_fieldPower8388607,value_mul z hz _ _ (by decide +kernel),h_fieldPower8388606,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower16777214 : value z fieldPower16777214=(1+(1+((1:K)+z)^38605)^2304167)^16777214 := by
    rw [c_fieldPower16777214,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower8388607,← pow_mul] <;> rfl
  have h_fieldPower16777215 : value z fieldPower16777215=(1+(1+((1:K)+z)^38605)^2304167)^16777215 := by
    rw [c_fieldPower16777215,value_mul z hz _ _ (by decide +kernel),h_fieldPower16777214,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower33554430 : value z fieldPower33554430=(1+(1+((1:K)+z)^38605)^2304167)^33554430 := by
    rw [c_fieldPower33554430,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower16777215,← pow_mul] <;> rfl
  have h_fieldPower33554431 : value z fieldPower33554431=(1+(1+((1:K)+z)^38605)^2304167)^33554431 := by
    rw [c_fieldPower33554431,value_mul z hz _ _ (by decide +kernel),h_fieldPower33554430,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower67108862 : value z fieldPower67108862=(1+(1+((1:K)+z)^38605)^2304167)^67108862 := by
    rw [c_fieldPower67108862,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower33554431,← pow_mul] <;> rfl
  have h_fieldPower67108863 : value z fieldPower67108863=(1+(1+((1:K)+z)^38605)^2304167)^67108863 := by
    rw [c_fieldPower67108863,value_mul z hz _ _ (by decide +kernel),h_fieldPower67108862,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower134217726 : value z fieldPower134217726=(1+(1+((1:K)+z)^38605)^2304167)^134217726 := by
    rw [c_fieldPower134217726,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower67108863,← pow_mul] <;> rfl
  have h_fieldPower134217727 : value z fieldPower134217727=(1+(1+((1:K)+z)^38605)^2304167)^134217727 := by
    rw [c_fieldPower134217727,value_mul z hz _ _ (by decide +kernel),h_fieldPower134217726,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower268435454 : value z fieldPower268435454=(1+(1+((1:K)+z)^38605)^2304167)^268435454 := by
    rw [c_fieldPower268435454,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower134217727,← pow_mul] <;> rfl
  have h_fieldPower268435455 : value z fieldPower268435455=(1+(1+((1:K)+z)^38605)^2304167)^268435455 := by
    rw [c_fieldPower268435455,value_mul z hz _ _ (by decide +kernel),h_fieldPower268435454,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_fieldPower536870910 : value z fieldPower536870910=(1+(1+((1:K)+z)^38605)^2304167)^536870910 := by
    rw [c_fieldPower536870910,value_frobBits z hz 1 233 _ (by decide +kernel),h_fieldPower268435455,← pow_mul] <;> rfl
  have h_fieldPower536870911 : value z fieldPower536870911=(1+(1+((1:K)+z)^38605)^2304167)^536870911 := by
    rw [c_fieldPower536870911,value_mul z hz _ _ (by decide +kernel),h_fieldPower536870910,h_indicatorBase]
    exact (pow_succ _ _).symm
  have h_flag : value z flag=indicator 536870911 ((1+((1:K)+z)^38605)^2304167) := by
    rw [c_flag,value_xor,value_one,h_fieldPower536870911]
    rfl
  have h_linear : value z linear=((1:K)+z) := by
    rw [c_linear,value_xor,value_one,value_pow_two,pow_one]
  have h_leftSide : value z leftSide=(((1:K)+z)*(1+((1:K)+z)^2304167)) := by
    rw [c_leftSide,value_mul z hz _ _ (by decide +kernel),h_linear,h_nonunitAtRoot]
  have h_rightSide : value z rightSide=((1+((1:K)+z)^38605)*indicator 536870911 ((1+((1:K)+z)^38605)^2304167)) := by
    rw [c_rightSide,value_mul z hz _ _ (by decide +kernel),h_translate,h_flag]
  have h_whole : value z whole=((((1:K)+z)*(1+((1:K)+z)^2304167))*((1+((1:K)+z)^38605)*indicator 536870911 ((1+((1:K)+z)^38605)^2304167))) := by
    rw [c_whole,value_mul z hz _ _ (by decide +kernel),h_leftSide,h_rightSide]
  have h_witness : value z witness=((((1:K)+z)*(1+((1:K)+z)^2304167))*((1+((1:K)+z)^38605)*indicator 536870911 ((1+((1:K)+z)^38605)^2304167)))*z^0 := by
    rw [c_witness,value_rotate z hz,h_whole]
  exact h_witness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinct : ∃ a b : GaloisField 2 29, a≠1 ∧ a^486737=1 ∧ b≠1 ∧ b^486737=1 ∧
    orderOf (1+a)≠orderOf (1+b) := by
  let K := GaloisField 2 29
  let _ : Fintype K := Fintype.ofFinite K
  have card : Nat.card K=2^29 := GaloisField.card 2 29 (by decide)
  have size : Fintype.card K-1=536870911 := by
    calc
      _ = 2^29-1 := by rw [← Nat.card_eq_fintype_card,card]
      _ = 536870911 := by decide +kernel
  have all (y : K) (hy : y≠0) : y^536870911=1 := by
    simpa only [size] using FiniteField.pow_card_sub_one_eq_one y hy
  obtain ⟨g,hg⟩ := primitive_of_dvd (F:=K) (n:=233) (by rw [card]; decide +kernel)
  obtain ⟨z,hz,w⟩ := root_with_value (a:=witness) (by decide) (by decide +kernel) (by decide +kernel) hg
  rw [evaluated z hz] at w
  exact lifted (d:=233) (n:=486737) (t:=38605) (e:=2304167) (Q:=536870911)
    (by decide +kernel) all (by decide +kernel) (by decide +kernel) z hz (mul_ne_zero_iff.mp w).1

theorem excluded (k m : ℕ) (hk : 0<k) (divides : 486737 ∣ k) :
    OMA.S_oeis_a138004.nontrivialCycleLengths k ≠ {m} :=
  excludes_multiples hk divides distinct m
end DucciPair486737


/-! # A finite classification of equal odd orders through 31 -/
namespace DucciPairedDegrees

private def smallOrder (r p : ℕ) : Bool :=
  (List.range r).any fun j => decide (0<j ∧ 2^j % p=1)

private def listed (r p q : ℕ) : Prop :=
  (r=25 ∧ p=601 ∧ q=1801) ∨ (r=29 ∧ p=233 ∧ q=1103) ∨
  (r=29 ∧ p=233 ∧ q=2089) ∨ (r=29 ∧ p=1103 ∧ q=2089)

private instance (r p q : ℕ) : Decidable (listed r p q) := by unfold listed; infer_instance

private def checkDegree (r : ℕ) : Bool :=
  let L := (2^r-1).primeFactorsList
  L.all fun p => L.all fun q => decide (q≤p) || smallOrder r p || smallOrder r q ||
    decide ((2^r-1) ∣ p*q) || decide (listed r p q)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table : (List.range 32).all (fun r => decide (Even r) || checkDegree r)=true := by
  decide +kernel

private theorem modular {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (2 : ZMod p)^j=1 ↔ 2^j%p=1 := by
  have eq := ZMod.natCast_eq_natCast_iff (2^j) 1 p
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using eq

private theorem member {p r : ℕ} (prime : p.Prime) (hr : 0<r)
    (ord : orderOf (2 : ZMod p)=r) : p ∈ (2^r-1).primeFactors := by
  have pow : (2 : ZMod p)^r=1 := ord ▸ pow_orderOf_eq_one _
  have mod := (modular prime r).mp pow
  have h : 1 ≡ 2^r [MOD p] := by
    change 1%p = 2^r%p
    rw [mod,Nat.mod_eq_of_lt prime.one_lt]
  exact Nat.mem_primeFactors.mpr ⟨prime,(Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h,
    Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hr.ne'))⟩

private theorem notEarly {r p : ℕ} (prime : p.Prime) (ord : orderOf (2 : ZMod p)=r) :
    smallOrder r p = false := by
  by_contra! h
  have yes : smallOrder r p=true := by cases h' : smallOrder r p <;> simp_all
  obtain ⟨j,hj,hpow⟩ := List.any_eq_true.mp yes
  have pair : 0<j ∧ 2^j%p=1 := of_decide_eq_true hpow
  have dvd := orderOf_dvd_of_pow_eq_one ((modular prime j).mpr pair.2)
  rw [ord] at dvd
  exact (List.mem_range.mp hj).not_ge (Nat.le_of_dvd pair.1 dvd)

theorem classified {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : orderOf (2 : ZMod p)=r) (oq : orderOf (2 : ZMod q)=r) (odd : Odd r) (cap : r≤31)
    (avoid : ∀ j : ℕ, 2≤j → ¬ (2^j-1)∣p*q) : listed r p q := by
  have mp := member hp odd.pos op
  have mq := member hq odd.pos oq
  have r2 : 2≤r := by
    by_contra! h
    have rr : r=1 := by have := odd.pos; omega
    rw [rr] at mp
    simp at mp
  have hit := List.all_eq_true.mp table r (List.mem_range.mpr (by omega))
  have tested : checkDegree r=true := by simpa [Nat.not_even_iff_odd.mpr odd] using hit
  unfold checkDegree at tested
  have row := List.all_eq_true.mp tested p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp mp)
  have entry := List.all_eq_true.mp row q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp mq)
  simpa only [decide_eq_false lt.not_ge,notEarly hp op,notEarly hq oq,avoid r r2,
    decide_false,Bool.false_or,decide_eq_true_eq] using entry
end DucciPairedDegrees


-- Credit: @Deldor14. The translated-root setting is from the merged A138004 reduction.
namespace DucciPolynomial
open Polynomial Finset

private noncomputable def allPowers (K : Type*) [CommRing K] (n m : ℕ) : K[X] :=
  (1 + X)^m - 1 - ∑ i ∈ range n, X^i

private theorem sum_at_root {K : Type*} [Field K] {b : K} {n : ℕ}
    (hn : b^n=1) (hne : b≠1) : ∑ i ∈ range n, b^i = 0 := by
  have h := geom_sum_mul b n
  rw [hn,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

private theorem cast_odd {K : Type*} [Field K] [CharP K 2] {n : ℕ} (h : Odd n) :
    (n:K)=1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  simp [CharTwo.two_eq_zero (R := K)]

private theorem dvd_roots_iff {K : Type*} [Field K] {z : K} {n : ℕ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (f : K[X]) :
    (X^n-1 : K[X]) ∣ f ↔ ∀ b : K, b^n=1 → f.eval b=0 := by
  classical
  rw [X_pow_sub_one_eq_prod hn hz]
  constructor
  · intro h b hb
    have mem := (mem_nthRootsFinset hn 1).mpr hb
    have lin := Finset.dvd_prod_of_mem (fun a : K => (X-C a : K[X])) mem
    exact dvd_iff_isRoot.mp (lin.trans h)
  · intro h
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a ha => ?_)
    · exact pairwise_coprime_X_sub_C (Function.injective_id : Function.Injective (id : K → K)) hab
    · exact dvd_iff_isRoot.mpr (h a ((mem_nthRootsFinset hn 1).mp ha))

/-- In characteristic two, the all-one geometric sum corrects precisely the trivial
root. The resulting single divisibility test detects failure of an exponent at
any of the nontrivial roots. -/
theorem full_power_test {K : Type*} [Field K] [CharP K 2] {n m : ℕ} {z : K}
    (hn : Odd n) (hm : 0 < m) (hz : IsPrimitiveRoot z n) :
    (∀ b : K, b≠1 → b^n=1 → (1+b)^m=1) ↔ (X^n-1 : K[X]) ∣ allPowers K n m := by
  rw [dvd_roots_iff hn.pos hz]
  have one : (1:K)+1=0 := CharTwo.add_self_eq_zero _
  constructor
  · intro h b hb
    by_cases h1 : b=1
    · subst b
      simp [allPowers,one,hm.ne',cast_odd hn,CharTwo.neg_eq]
    · simp [allPowers,h b h1 hb,sum_at_root hb h1]
  · intro h b h1 hb
    have eq := h b hb
    apply sub_eq_zero.mp
    simpa [allPowers,sum_at_root hb h1] using eq

/-- The divisibility is tested over the binary field, even when the roots lie in
a much larger extension field. -/
theorem binary_power_test {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {n m : ℕ} {z : K} (hn : Odd n) (hm : 0 < m) (hz : IsPrimitiveRoot z n) :
    (∀ b : K, b≠1 → b^n=1 → (1+b)^m=1) ↔
      (X^n-1 : (ZMod 2)[X]) ∣ allPowers (ZMod 2) n m := by
  rw [full_power_test hn hm hz]
  let f := algebraMap (ZMod 2) K
  have mon : (X^n-1 : (ZMod 2)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod 2) hn.pos.ne'
  simpa [f,allPowers,Polynomial.map_sum] using (map_dvd_map f f.injective (y:=allPowers (ZMod 2) n m) mon)


private noncomputable def translatedPower (K : Type*) [CommRing K] (e : ℕ) : K[X] := (1+X)^e-1

private theorem coprime_roots_iff {K : Type*} [Field K] {z : K} {n : ℕ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (f : K[X]) :
    IsCoprime (X^n-1 : K[X]) f ↔ ∀ b : K, b^n=1 → f.eval b ≠ 0 := by
  classical
  rw [X_pow_sub_one_eq_prod hn hz,IsCoprime.prod_left_iff]
  constructor
  · intro h b hb
    have hc := h b ((mem_nthRootsFinset hn 1).mpr hb)
    exact fun h0 => ((irreducible_X_sub_C b).coprime_iff_not_dvd.mp hc) (dvd_iff_isRoot.mpr h0)
  · intro h b hb
    exact (irreducible_X_sub_C b).coprime_iff_not_dvd.mpr (fun hd =>
      h b ((mem_nthRootsFinset hn 1).mp hb) (dvd_iff_isRoot.mp hd))

private theorem coprime_descent {k F : Type*} [Field k] [Field F] (f : k →+* F) (n e : ℕ) :
    IsCoprime (X^n-1 : F[X]) (translatedPower F e) ↔
      IsCoprime (X^n-1 : k[X]) (translatedPower k e) := by
  have t := Polynomial.isCoprime_map (p := (X^n-1 : k[X])) (q := translatedPower k e) f
  simp only [translatedPower,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_one,Polynomial.map_X] at t
  exact t

theorem binary_no_root_test {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {n e : ℕ} {z : K} (hn : Odd n) (he : 0 < e) (hz : IsPrimitiveRoot z n) :
    (∀ b : K, b≠1 → b^n=1 → (1+b)^e ≠ 1) ↔
      IsCoprime (X^n-1 : (ZMod 2)[X]) (translatedPower (ZMod 2) e) := by
  rw [← coprime_descent (algebraMap (ZMod 2) K) n e,
    coprime_roots_iff hn.pos hz (translatedPower K e)]
  constructor
  · intro h b hb
    by_cases h1 : b=1
    · subst b
      simp [translatedPower,CharTwo.add_self_eq_zero,he.ne']
    · simpa [translatedPower,sub_eq_zero] using h b h1 hb
  · intro h b _ hb
    simpa [translatedPower,sub_eq_zero] using h b hb

/-- Exact common order of translated roots is decided by one divisibility and
one coprimality comparison for each prime factor of m, all over F₂. -/
theorem binary_order_test {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    {n m : ℕ} {z : K} (hn : Odd n) (hm : 0 < m) (hz : IsPrimitiveRoot z n) :
    (∀ b : K, b≠1 → b^n=1 → orderOf (1+b)=m) ↔
      ((X^n-1 : (ZMod 2)[X]) ∣ allPowers (ZMod 2) n m) ∧
      ∀ q : ℕ, q.Prime → q ∣ m →
        IsCoprime (X^n-1 : (ZMod 2)[X]) (translatedPower (ZMod 2) (m/q)) := by
  rw [← binary_power_test hn hm hz]
  constructor
  · intro h
    refine ⟨fun b hb hr => h b hb hr ▸ pow_orderOf_eq_one _,?_⟩
    intro q hq hqm
    apply (binary_no_root_test hn (Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos) hz).mp
    intro b hb hr he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [h b hb hr] at hd
    have non := Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos
    have := Nat.le_of_dvd non hd
    have := Nat.div_lt_self hm hq.one_lt
    omega
  · rintro ⟨hpow,htest⟩ b hb hr
    refine orderOf_eq_of_pow_and_pow_div_prime hm (hpow b hb hr) (fun q hq hqm => ?_)
    exact (binary_no_root_test hn (Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos) hz).mpr (htest q hq hqm) b hb hr

end DucciPolynomial

open Polynomial DucciPolynomial

/-- The uniform translated-order test at width n, purely over the binary field. -/
private def common (n m : ℕ) : Prop :=
  (X^n-1 : (ZMod 2)[X]) ∣ allPowers (ZMod 2) n m ∧
  ∀ q : ℕ, q.Prime → q ∣ m →
    IsCoprime (X^n-1 : (ZMod 2)[X]) (translatedPower (ZMod 2) (m/q))

private noncomputable def groupSize (p : ℕ) := 2^orderOf (2 : ZMod p)-1

private def eligible (p q m : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ Odd p ∧ Odd q ∧
  orderOf (2 : ZMod q)=orderOf (2 : ZMod p) ∧ Odd (orderOf (2 : ZMod p)) ∧
  31 < orderOf (2 : ZMod p) ∧ (∀ j : ℕ, 2≤j → ¬ (2^j-1)∣p*q) ∧
  p*q∣m ∧ m∣groupSize p ∧ common p m ∧ common q m

/-- When m is the entire multiplicative group order, a prime quotient with a
nontrivial common factor distinguishes translated orders. -/
def H1 : Prop := ∀ p q : ℕ, eligible p q (groupSize p) →
  ∃ ell : ℕ, ell.Prime ∧ ell ∣ groupSize p ∧
    ¬ IsCoprime (X^(p*q)-1 : (ZMod 2)[X]) (translatedPower (ZMod 2) (groupSize p/ell))

/-- For a proper candidate period, rule out simultaneous passage of the power
and all of the prime-quotient coprimality tests at the product width. -/
def H2 : Prop := ∀ p q m : ℕ, eligible p q m → m < groupSize p → ¬ common (p*q) m

private theorem witness {K : Type*} [Field K] {d n : ℕ} (hd : d∣n)
    (mixed : ∃ a b : K, a≠1 ∧ a^d=1 ∧ b≠1 ∧ b^d=1 ∧ orderOf (1+a)≠orderOf (1+b))
    (m : ℕ) : ∃ b : K, b≠1 ∧ b^n=1 ∧ orderOf (1+b)≠m := by
  obtain ⟨a,b,na,pa,nb,pb,apart⟩ := mixed
  obtain ⟨j,hj⟩ := hd
  have lift (z : K) (h : z^d=1) : z^n=1 := by rw [hj,pow_mul,h,one_pow]
  by_cases ha : orderOf (1+a)=m
  · exact ⟨b,nb,lift _ pb,fun hb => apart (ha.trans hb.symm)⟩
  · exact ⟨a,na,lift _ pa,ha⟩

/-- All distinct-prime cases of equal odd multiplicative order at most 31. -/
theorem finite_degrees {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : orderOf (2 : ZMod p)=r) (oq : orderOf (2 : ZMod q)=r) (odd : Odd r) (cap : r≤31)
    (avoid : ∀ j : ℕ, 2≤j → ¬ (2^j-1)∣p*q) (m : ℕ) :
    ∃ b : GaloisField 2 r, b≠1 ∧ b^(p*q)=1 ∧ orderOf (1+b)≠m := by
  have cases := DucciPairedDegrees.classified hp hq lt op oq odd cap avoid
  rcases cases with ⟨rr,pp,qq⟩ | ⟨rr,pp,qq⟩ | ⟨rr,pp,qq⟩ | ⟨rr,pp,qq⟩
  · rw [rr,pp,qq]
    exact witness (d:=1801) (by decide +kernel) DucciPrime1801.distinct m
  · rw [rr,pp,qq]
    exact witness (d:=1103) (by decide +kernel) DucciPrime1103.distinct m
  · rw [rr,pp,qq]
    exact witness (d:=486737) (by decide +kernel) DucciPair486737.distinct m
  · rw [rr,pp,qq]
    exact witness (d:=1103) (by decide +kernel) DucciPrime1103.distinct m

theorem main : H1 → H2 → OMA.R_oeis_a138004_R2.H2 := by
  intro maximal proper p q primeP primeQ lt oddP oddQ
  dsimp only
  intro equal oddR noM m dm md small
  by_cases bounded : orderOf (2 : ZMod p)≤31
  · exact finite_degrees primeP primeQ lt rfl equal oddR bounded noM m
  let r := orderOf (2 : ZMod p)
  let K := GaloisField 2 r
  have hr : r≠0 := oddR.pos.ne'
  have card : Nat.card K=2^r := GaloisField.card 2 r hr
  have posG : 0 < groupSize p := by
    change 0<2^r-1
    have := Nat.one_lt_pow hr (by decide : 1<(2:ℕ))
    omega
  have hm : 0 < m := Nat.pos_of_dvd_of_pos md posG
  have hd : p*q ∣ Nat.card K-1 := by rw [card]; exact dm.trans md
  obtain ⟨g2,hg2⟩ := DucciBitArithmetic.primitive_of_dvd (F:=K) hd
  obtain ⟨gP,hgP⟩ := DucciBitArithmetic.primitive_of_dvd (F:=K) ((dvd_mul_right p q).trans hd)
  obtain ⟨gQ,hgQ⟩ := DucciBitArithmetic.primitive_of_dvd (F:=K) ((dvd_mul_left q p).trans hd)
  have atP : common p m := (binary_order_test oddP hm hgP).mp (fun x hx h => small x hx (Or.inl h))
  have atQ : common q m := (binary_order_test oddQ hm hgQ).mp (fun x hx h => small x hx (Or.inr h))
  have ready : eligible p q m := ⟨primeP,primeQ,lt,oddP,oddQ,equal,oddR,by omega,noM,dm,md,atP,atQ⟩
  by_contra! same
  have atProduct : common (p*q) m := (binary_order_test (oddP.mul oddQ) hm hg2).mp same
  have bound : m≤groupSize p := Nat.le_of_dvd posG md
  rcases bound.eq_or_lt with maxEq | less
  · subst m
    obtain ⟨ell,isPrime,dvd,bad⟩ := maximal p q ready
    exact bad (atProduct.2 ell isPrime dvd)
  · exact proper p q m ready less atProduct
end OMA.R_oeis_a138004_R2_H2_R1
