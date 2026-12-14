import FormalConjectures.Wikipedia.SerreMultiplicityConjectures
import Mathlib
-- Serre's positivity theorem in equal characteristic (Serre, Local Algebra [Se00], Ch. V; Cohen structure theorem, Stacks Tag 0C0S).
section
open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function
namespace SerrePositivity
lemma support_subset_closedPoint_of_isFiniteLength {R : Type*} [CommRing R] [IsLocalRing R]
    {X : Type*} [AddCommGroup X] [Module R X] (h : IsFiniteLength R X) :
    Module.support R X ⊆ {IsLocalRing.closedPoint R} := by
  induction h with
  | of_subsingleton =>
    simp [Module.support_eq_empty]
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hsupp := Module.support_of_exact (f := N.subtype) (g := N.mkQ)
      (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
      N.injective_subtype N.mkQ_surjective
    rw [hsupp]
    refine Set.union_subset ih ?_
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R (M ⧸ N)›
    rw [IsLocalRing.eq_maximalIdeal hm] at e
    rw [e.support_eq]
    intro p hp
    have hle := Module.annihilator_le_of_mem_support hp
    rw [Ideal.annihilator_quotient] at hle
    simp only [Set.mem_singleton_iff]
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) hle)
lemma mem_support_tensorProduct_of_mem {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    {p : PrimeSpectrum R} (hM : p ∈ Module.support R M) (hN : p ∈ Module.support R N) :
    p ∈ Module.support R (M ⊗[R] N) := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hM hN ⊢
  let K := p.asIdeal.ResidueField
  have : Nontrivial (K ⊗[R] M) := hM
  have : Nontrivial (K ⊗[R] N) := hN
  have e : K ⊗[R] (M ⊗[R] N) ≃ₗ[K] (K ⊗[R] M) ⊗[K] (K ⊗[R] N) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
  refine e.toEquiv.nontrivial_congr.mpr ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : K ⊗[R] M)
  obtain ⟨v, hv⟩ := exists_ne (0 : K ⊗[R] N)
  let bM := Module.Basis.ofVectorSpace K (K ⊗[R] M)
  let bN := Module.Basis.ofVectorSpace K (K ⊗[R] N)
  have hcoordM : ∃ i, bM.repr u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (bM.repr.injective (by ext i; simp [h i]))
  obtain ⟨i, hφ⟩ := hcoordM
  have hcoordN : ∃ j, bN.repr v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (bN.repr.injective (by ext j; simp [h j]))
  obtain ⟨j, hψ⟩ := hcoordN
  let φ : (K ⊗[R] M) →ₗ[K] K := bM.coord i
  let ψ : (K ⊗[R] N) →ₗ[K] K := bN.coord j
  let B : (K ⊗[R] M) ⊗[K] (K ⊗[R] N) →ₗ[K] K :=
    TensorProduct.lift (LinearMap.mk₂ K (fun x y => φ x * ψ y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm]))
  refine ⟨⟨u ⊗ₜ[K] v, 0, fun h => ?_⟩⟩
  have hB : B (u ⊗ₜ[K] v) = B 0 := congrArg B h
  simp only [B, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_zero, mul_eq_zero] at hB
  rcases hB with h1 | h2
  · exact hφ h1
  · exact hψ h2
lemma exists_ltSeries_of_krullDim_eq_natCast {α : Type*} [Preorder α] {n : ℕ}
    (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ c : LTSeries α, c.length = n := by
  have hne : Nonempty α := by
    rw [← Order.krullDim_ne_bot_iff, h]
    exact WithBot.coe_ne_bot
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact ⟨RelSeries.singleton _ a, rfl⟩
  | succ k =>
    by_contra hno
    push Not at hno
    have hle : Order.krullDim α ≤ (k : WithBot ℕ∞) := by
      rw [Order.krullDim_eq_iSup_length]
      apply WithBot.coe_le_coe.mpr
      refine iSup_le fun c => ?_
      have hc_le : (c.length : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun s : LTSeries α => (s.length : ℕ∞)) c)
      have hc_nat : c.length ≤ k + 1 := by exact_mod_cast hc_le
      have hc_lt : c.length < k + 1 := lt_of_le_of_ne hc_nat (hno c)
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hc_lt)
    rw [h] at hle
    have : k + 1 ≤ k := by exact_mod_cast hle
    omega
lemma ringKrullDim_quotient_eq_natCast {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ n : ℕ, ringKrullDim (R ⧸ I) = (n : WithBot ℕ∞) := by
  have hle : ringKrullDim (R ⧸ I) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_quotient_le I).trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hne_bot : ringKrullDim (R ⧸ I) ≠ ⊥ := by
    intro hbot
    have hnn := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ I)
    rw [hbot] at hnn
    exact absurd hnn (by decide)
  cases h : ringKrullDim (R ⧸ I) with
  | bot => exact absurd h hne_bot
  | coe e =>
    cases e with
    | top =>
      rw [h] at hle
      have htop : (⊤ : ℕ∞) ≤ ((maximalIdeal R).spanFinrank : ℕ∞) := WithBot.coe_le_coe.mp hle
      exact absurd (top_le_iff.mp htop) (ENat.natCast_ne_top _)
    | coe n =>
      exact ⟨n, rfl⟩
section BasicIterPowerSeries
abbrev z0 (C:Type) : ℕ → Type
 | 0=>C
 | n+1=>PowerSeries (z0 C n)
noncomputable instance instCommRingIterPowerSeries (C:Type) [CommRing C] :
  ∀ n : ℕ,CommRing (z0 C n)
 | 0=>inferInstanceAs (CommRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n
  inferInstanceAs (CommRing (PowerSeries (z0 C n)))
noncomputable instance instIsLocalRingIterPowerSeries (C:Type) [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,IsLocalRing (z0 C n)
 | 0=>inferInstanceAs (IsLocalRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsLocalRingIterPowerSeries C n
  inferInstanceAs (IsLocalRing (PowerSeries (z0 C n)))
instance instIsNoetherianRingIterPowerSeries (C:Type) [CommRing C] [IsNoetherianRing C] :
  ∀ n : ℕ,IsNoetherianRing (z0 C n)
 | 0=>inferInstanceAs (IsNoetherianRing C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsNoetherianRingIterPowerSeries C n
  inferInstanceAs (IsNoetherianRing (PowerSeries (z0 C n)))
instance instIsDomainIterPowerSeries (C:Type) [CommRing C] [IsDomain C] :
  ∀ n : ℕ,IsDomain (z0 C n)
 | 0=>inferInstanceAs (IsDomain C)
 | n+1 =>
  let _:=instCommRingIterPowerSeries C n;let _:=instIsDomainIterPowerSeries C n
  inferInstanceAs (IsDomain (PowerSeries (z0 C n)))
lemma z3 {A:Type*} [CommRing A] [IsLocalRing A]
  (f:PowerSeries A) :
  f∈maximalIdeal (PowerSeries A)↔PowerSeries.constantCoeff f∈maximalIdeal A:=by
 simp only [mem_maximalIdeal,mem_nonunits_iff,PowerSeries.isUnit_iff_constantCoeff]
lemma z4 {A:Type*} [CommRing A] [IsLocalRing A] :
  (PowerSeries.X:PowerSeries A)∈maximalIdeal (PowerSeries A):=by
 rw [z3,PowerSeries.constantCoeff_X];exact (maximalIdeal A).zero_mem
lemma z5 {A:Type*} [CommRing A] [IsLocalRing A] :
  (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff=maximalIdeal A:=by
 refine le_antisymm ?_ ?_
 ·
  rw [map_le_iff_le_comap];intro f hf;exact (z3 f).mp hf
 ·
  intro a ha
  have hCa:PowerSeries.C a∈maximalIdeal (PowerSeries A):=by
   rw [z3,PowerSeries.constantCoeff_C];exact ha
  have:=mem_map_of_mem PowerSeries.constantCoeff hCa;simpa using this
lemma z6 {A:Type*} [CommRing A] :
  ∀ (k : ℕ) (f:PowerSeries A),(∀ i < k,PowerSeries.coeff i f=0)→f∈span {(PowerSeries.X:PowerSeries A) ^ k}:=by
 intro k
 induction k with
 | zero =>
  intro f _;simp
 | succ k ih =>
  intro f hf
  have hf0:PowerSeries.constantCoeff f=0:=by
   have:=hf 0 (Nat.succ_pos k);simpa using this
  let g:PowerSeries A:=PowerSeries.mk fun i=>PowerSeries.coeff (i+1) f
  have hfg:f=PowerSeries.X*g:=by
   ext i
   cases i with
   | zero=>simpa using hf0
   | succ i =>
    rw [PowerSeries.coeff_succ_X_mul];simp [g]
  have hg:∀ i < k,PowerSeries.coeff i g=0:=fun i hi=>by
   simp only [g,PowerSeries.coeff_mk];exact hf (i+1) (Nat.succ_lt_succ hi)
  obtain ⟨q,hq⟩:=mem_span_singleton.mp (ih g hg);rw [mem_span_singleton]
  refine ⟨q,?_⟩
  rw [hfg,hq,pow_succ'];ring
lemma z7 {A:Type*} [CommRing A] {I J:Ideal A} (h:I ≤ J) (k : ℕ) :
  I ^ k ≤ J ^ k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h
lemma z8 {A:Type*} [CommRing A] [IsLocalRing A] :
  ∀ (k : ℕ) (f:PowerSeries A),
   f∈maximalIdeal (PowerSeries A) ^ k↔∀ i < k,PowerSeries.coeff i f∈maximalIdeal A ^ (k - i):=by
 intro k
 induction k with
 | zero =>
  intro f;simp
 | succ k ih =>
  intro f;constructor
  ·
   intro hf;rw [pow_succ] at hf
   refine Submodule.mul_induction_on hf ?_ ?_
   ·
    intro a ha b hb i hi;rw [PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2:p.2=0
    ·
     have hp1:p.1=i:=by omega
     rw [hp1,hp2]
     have hb0:PowerSeries.coeff 0 b∈maximalIdeal A:=by
      have:=(z3 b).mp hb;simpa using this
     by_cases hik:i < k
     ·
      have ha1:PowerSeries.coeff i a∈maximalIdeal A ^ (k - i):=(ih a).mp ha i hik;have q12:=mul_mem_mul ha1 hb0
      have q11:k+1 - i=(k - i)+1:=by omega
      rw [q11,pow_succ];exact q12
     ·
      have q7:i=k:=by omega
      rw [q7]
      have q11:k+1 - k=1:=by omega
      rw [q11,pow_one];exact (maximalIdeal A).mul_mem_left _ hb0
    ·
     have q5:p.1 < k:=by omega
     have ha1:PowerSeries.coeff p.1 a∈maximalIdeal A ^ (k - p.1):=(ih a).mp ha p.1 q5
     have hle:k+1 - i ≤ k - p.1:=by omega
     exact (maximalIdeal A ^ (k+1 - i)).mul_mem_right _ (pow_le_pow_right hle ha1)
   ·
    intro a b ha hb i hi;rw [map_add];exact Ideal.add_mem _ (ha i hi) (hb i hi)
  ·
   intro hf;let q10:PowerSeries A := ∑ i∈Finset.range (k+1),PowerSeries.C (PowerSeries.coeff i f)*PowerSeries.X ^ i
   have q0:q10∈maximalIdeal (PowerSeries A) ^ (k+1):=by
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [Finset.mem_range] at hi;have hci:PowerSeries.coeff i f∈maximalIdeal A ^ (k+1 - i):=hf i hi
    have q4:PowerSeries.C (PowerSeries.coeff i f) ∈
      maximalIdeal (PowerSeries A) ^ (k+1 - i):=by
     have hle:(maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A):=by
      rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,z3,PowerSeries.constantCoeff_C];exact ha
     have q3:((maximalIdeal A).map PowerSeries.C) ^ (k+1 - i) ≤ maximalIdeal (PowerSeries A) ^ (k+1 - i):=z7 hle _;rw [← Ideal.map_pow] at q3;exact q3 (mem_map_of_mem PowerSeries.C hci)
    have q6:(PowerSeries.X:PowerSeries A) ^ i∈maximalIdeal (PowerSeries A) ^ i:=Ideal.pow_mem_pow z4 i;have q12:=mul_mem_mul q4 q6;rw [← pow_add,Nat.sub_add_cancel (by omega)] at q12;exact q12
   have q1:∀ i < k+1,PowerSeries.coeff i (f - q10)=0:=fun i hi=>by
    rw [map_sub,map_sum]
    have q13 : ∑ j∈Finset.range (k+1),PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f)*PowerSeries.X ^ j)=PowerSeries.coeff i f:=by
     rw [Finset.sum_eq_single i]
     · rw [PowerSeries.coeff_C_mul_X_pow,if_pos rfl]
     ·
      intro j _ hji;rw [PowerSeries.coeff_C_mul_X_pow,if_neg (Ne.symm hji)]
     ·
      intro hni;exact absurd (Finset.mem_range.mpr hi) hni
    rw [q13,sub_self]
   have q2:f - q10∈maximalIdeal (PowerSeries A) ^ (k+1):=by
    have q8:=z6 (k+1) (f - q10) q1
    have hle:span {(PowerSeries.X:PowerSeries A) ^ (k+1)} ≤ maximalIdeal (PowerSeries A) ^ (k+1):=by
     rw [span_singleton_le_iff_mem];exact Ideal.pow_mem_pow z4 (k+1)
    exact hle q8
   have q9:f=q10+(f - q10):=by ring
   rw [q9];exact Ideal.add_mem _ q0 q2
lemma z9 {A:Type*} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] :
  IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A):=by
 refine { haus' := ?_,prec' := ?_ }
 ·
  intro f hf;ext i
  refine IsHausdorff.haus' (I:=maximalIdeal A) (M:=A) (PowerSeries.coeff i f) fun r => ?_
  rw [SModEq.zero,smul_eq_mul,mul_top];have hfi:=hf (i+r+1);rw [SModEq.zero,smul_eq_mul,mul_top] at hfi;have q4:=(z8 (i+r+1) f).mp hfi i (by omega)
  have hle:r ≤ i+r+1 - i:=by omega
  exact pow_le_pow_right hle q4
 ·
  intro seq hseq
  have q0:∀ (i : ℕ) {a b : ℕ},a ≤ b →
    PowerSeries.coeff i (seq (a+i+1)) ≡ PowerSeries.coeff i (seq (b+i+1))
     [SMOD (maximalIdeal A ^ a•(⊤ : Submodule A A))]:=by
   intro i a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top,← map_sub];have h1:=hseq (show a+i+1 ≤ b+i+1 by omega);rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h1;have h2:=(z8 (a+i+1) _).mp h1 i (by omega)
   have hle:a ≤ a+i+1 - i:=by omega
   exact pow_le_pow_right hle h2
  let q2 : ℕ → A:=fun i =>
   (IsPrecomplete.prec' (I:=maximalIdeal A) (M:=A)
    (fun a=>PowerSeries.coeff i (seq (a+i+1))) (q0 i)).choose
  have q1:∀ i a,PowerSeries.coeff i (seq (a+i+1)) - q2 i∈maximalIdeal A ^ a:=fun i a=>by
   have h:=(IsPrecomplete.prec' (I:=maximalIdeal A) (M:=A)
    (fun a=>PowerSeries.coeff i (seq (a+i+1))) (q0 i)).choose_spec a
   rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h;exact h
  let L:PowerSeries A:=PowerSeries.mk q2
  refine ⟨L,fun k => ?_⟩
  rw [SModEq.sub_mem,smul_eq_mul,mul_top,z8];intro i hi;rw [map_sub]
  have h1:PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k+i+1)) ∈
    maximalIdeal A ^ (k - i):=by
   rw [← map_sub];have hk:=hseq (show k ≤ k+i+1 by omega);rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hk;exact (z8 k _).mp hk i hi
  have h2:PowerSeries.coeff i (seq (k+i+1)) - PowerSeries.coeff i L ∈
    maximalIdeal A ^ (k - i):=by
   simp only [L,PowerSeries.coeff_mk];exact pow_le_pow_right (Nat.sub_le k i) (q1 i k)
  have q3:PowerSeries.coeff i (seq k) - PowerSeries.coeff i L=(PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k+i+1)))+(PowerSeries.coeff i (seq (k+i+1)) - PowerSeries.coeff i L):=by ring
  rw [q3];exact Ideal.add_mem _ h1 h2
lemma z10 {A:Type*} [CommRing A] [IsRegularLocalRing A] :
  IsRegularLocalRing (PowerSeries A) ∧
   ringKrullDim (PowerSeries A)=ringKrullDim A+1:=by
 have q5:ringKrullDim A=((maximalIdeal A).spanFinrank:WithBot ℕ∞):=((isRegularLocalRing_iff A).mp ‹IsRegularLocalRing A›).symm
 have q1:(maximalIdeal (PowerSeries A)).spanFinrank ≤ (maximalIdeal A).spanFinrank+1:=by
  have h1:=PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
   (I:=maximalIdeal (PowerSeries A)) z4
  rwa [z5] at h1
 have q4:((maximalIdeal A).spanFinrank+1 : ℕ) ≤ ringKrullDim (PowerSeries A):=by
  have h1:=ringKrullDim_succ_le_ringKrullDim_powerseries (R:=A);rw [q5] at h1;simpa [Nat.cast_add,Nat.cast_one] using h1
 have q0:((maximalIdeal (PowerSeries A)).spanFinrank:WithBot ℕ∞) ≤
   ringKrullDim (PowerSeries A) :=
  (Nat.cast_le.mpr q1).trans q4
 have q6:IsRegularLocalRing (PowerSeries A):=IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ q0
 refine ⟨q6,?_⟩
 have q2:ringKrullDim (PowerSeries A) ≤ ((maximalIdeal A).spanFinrank+1 : ℕ):=(ringKrullDim_le_spanFinrank_maximalIdeal (PowerSeries A)).trans (Nat.cast_le.mpr q1);have q3:ringKrullDim (PowerSeries A)=((maximalIdeal A).spanFinrank+1 : ℕ):=le_antisymm q2 q4;rw [q3,q5];push_cast;rfl
instance instIsAdicCompleteIterPowerSeries (C:Type) [CommRing C] [IsLocalRing C]
  [IsAdicComplete (maximalIdeal C) C] :
  ∀ n : ℕ,IsAdicComplete (maximalIdeal (z0 C n)) (z0 C n)
 | 0=>inferInstanceAs (IsAdicComplete (maximalIdeal C) C)
 | n+1 =>
  let _:=instIsAdicCompleteIterPowerSeries C n
  z9
instance instIsRegularLocalRingIterPowerSeries (C:Type) [CommRing C] [IsRegularLocalRing C] :
  ∀ n : ℕ,IsRegularLocalRing (z0 C n)
 | 0=>inferInstanceAs (IsRegularLocalRing C)
 | n+1 =>
  let _:=instIsRegularLocalRingIterPowerSeries C n
  (z10 (A:=z0 C n)).1
lemma z11 (C:Type) [CommRing C] [IsRegularLocalRing C] :
  ∀ n : ℕ,ringKrullDim (z0 C n)=ringKrullDim C+(n:WithBot ℕ∞)
 | 0=>by
  change ringKrullDim C=ringKrullDim C+(0:WithBot ℕ∞);simp
 | n+1=>by
  have h1:=(z10 (A:=z0 C n)).2;have h2:=z11 C n;change ringKrullDim (PowerSeries (z0 C n))=_;rw [h1,h2];push_cast;rw [add_assoc]
lemma z12 {A R:Type*} [CommRing A] [IsLocalRing A]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (f:A →+* R) (q9:∀ a∈maximalIdeal A,f a∈maximalIdeal R)
  {x:R} (hx:x∈maximalIdeal R) :
  ∃ f':PowerSeries A →+* R,(∀ a:A,f' (PowerSeries.C a)=f a)∧f' PowerSeries.X=x∧(∀ u∈maximalIdeal (PowerSeries A),f' u∈maximalIdeal R):=by
 let mk:(n : ℕ)→R →+* R⧸maximalIdeal R ^ n:=fun n=>Ideal.Quotient.mk _
 let q12:(n : ℕ)→PowerSeries A→R⧸maximalIdeal R ^ n:=fun n F =>
  ∑ i∈Finset.range n,mk n (f (PowerSeries.coeff i F)*x ^ i)
 have hxn:∀ n i,n ≤ i→mk n (x ^ i)=0:=fun n i hni=>by
  rw [Ideal.Quotient.eq_zero_iff_mem];exact pow_le_pow_right hni (Ideal.pow_mem_pow hx i)
 let g:(n : ℕ)→PowerSeries A →+* R⧸maximalIdeal R ^ n:=fun n =>
  {
   toFun:=q12 n
   map_zero':=by simp [q12]
   map_add':=fun F G=>by
    simp only [q12,map_add,add_mul,Finset.sum_add_distrib]
   map_one':=by
    cases n with
    | zero =>
     have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
      rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
     exact Subsingleton.elim _ _
    | succ n =>
     dsimp only [q12];rw [Finset.sum_eq_single 0]
     · simp
     ·
      intro i _ hi0;simp [PowerSeries.coeff_one,hi0]
     ·
      intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
   map_mul':=fun F G=>by
    dsimp only [q12]
    have q15 : ∑ i∈Finset.range n,mk n (f (PowerSeries.coeff i (F*G))*x ^ i) =
      ∑ i∈Finset.range n,∑ p∈Finset.HasAntidiagonal.antidiagonal i,mk n (f (PowerSeries.coeff p.1 F)*x ^ p.1)*mk n (f (PowerSeries.coeff p.2 G)*x ^ p.2):=by
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul,map_sum]
     refine Finset.sum_congr rfl fun p hp => ?_
     rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp;rw [← map_mul,← hp,pow_add];congr 1;rw [map_mul];ring
    rw [q15,Finset.sum_mul];simp_rw [Finset.mul_sum]
    have q6 : ∑ a∈Finset.range n,∑ b∈Finset.range n,mk n (f (PowerSeries.coeff a F)*x ^ a)*mk n (f (PowerSeries.coeff b G)*x ^ b) =
      ∑ p∈(Finset.range n ×ˢ Finset.range n).filter (fun p=>p.1+p.2 < n),mk n (f (PowerSeries.coeff p.1 F)*x ^ p.1)*mk n (f (PowerSeries.coeff p.2 G)*x ^ p.2):=by
     rw [← Finset.sum_product']
     symm
     refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
     have hge:n ≤ p.1+p.2:=by
      by_contra hlt
      push Not at hlt
      exact hpnot (Finset.mem_filter.mpr ⟨hp,hlt⟩)
     rw [← map_mul]
     have q5:(f (PowerSeries.coeff p.1 F)*x ^ p.1)*(f (PowerSeries.coeff p.2 G)*x ^ p.2)=(f (PowerSeries.coeff p.1 F)*f (PowerSeries.coeff p.2 G))*x ^ (p.1+p.2):=by
      rw [pow_add];ring
     rw [q5,map_mul,hxn n (p.1+p.2) hge,mul_zero]
    rw [q6];rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _=>q.2) ?_ ?_ ?_ ?_
    ·
     intro q hq;rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal] at hq;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range];exact ⟨⟨by omega,by omega⟩,by omega⟩
    ·
     intro q1 hq1 q2 hq2 heq;rw [Finset.mem_sigma,Finset.HasAntidiagonal.mem_antidiagonal] at hq1 hq2
     refine Sigma.ext ?_ (heq_of_eq heq)
     rw [← hq1.2,← hq2.2,heq]
    ·
     intro p hp;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hp
     refine ⟨⟨p.1+p.2,p⟩,?_,rfl⟩
     rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal];exact ⟨hp.2,rfl⟩
    · intro _ _;rfl }
 have q0:∀ n F,Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (g (n+1) F)=g n F:=by
  intro n F;change Ideal.Quotient.factor (pow_le_pow_right n.le_succ) (q12 (n+1) F)=q12 n F;dsimp only [q12];rw [Finset.sum_range_succ,map_add,map_sum]
  have q11:Ideal.Quotient.factor (pow_le_pow_right n.le_succ)
    (mk (n+1) (f (PowerSeries.coeff n F)*x ^ n))=0:=by
   change mk n (f (PowerSeries.coeff n F)*x ^ n)=0;rw [map_mul,hxn n n le_rfl,mul_zero]
  rw [q11,add_zero];rfl
 let q8:PowerSeries A → ℕ → R:=fun F n =>
  ∑ i∈Finset.range n,f (PowerSeries.coeff i F)*x ^ i
 have q4:∀ F n,mk n (q8 F n)=g n F:=fun F n=>by
  simp [q8,g,q12,mk]
 have q7:∀ F {a b : ℕ},a ≤ b→q8 F a ≡ q8 F b [SMOD (maximalIdeal R ^ a•(⊤ : Submodule R R))]:=by
  intro F a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero];change mk a (q8 F a)=mk a (q8 F b);rw [q4 F a]
  have q14:∀ {u v : ℕ} (huv:u ≤ v),Ideal.Quotient.factor (pow_le_pow_right huv) (g v F)=g u F:=by
   intro u v huv
   induction v,huv using Nat.le_induction with
   | base=>simp
   | succ v huv ih =>
    rw [← Ideal.Quotient.factor_comp_apply (pow_le_pow_right v.le_succ)
     (pow_le_pow_right huv),q0,ih]
  rw [← q14 hab,← q4 F b];rfl
 let toF:PowerSeries A→R:=fun F =>
  (IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q8 F) (q7 F)).choose
 have q3:∀ F n,mk n (toF F)=g n F:=fun F n=>by
  have hL:=(IsPrecomplete.prec' (I:=maximalIdeal R) (M:=R) (q8 F) (q7 F)).choose_spec n;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hL;have q13:mk n (q8 F n - toF F)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hL;rw [map_sub,sub_eq_zero,q4 F n] at q13;exact q13.symm
 let f':PowerSeries A →+* R :=
  {
   toFun:=toF
   map_one':=by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 1 - 1) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF 1) - mk n 1=0;rw [q3,map_one,map_one,sub_self]
   map_zero':=by
    refine IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (toF 0) fun n => ?_
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem];change mk n (toF 0)=0;rw [q3,map_zero]
   map_add':=fun F G=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R)
     (toF (F+G) - (toF F+toF G)) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_add];change mk n (toF (F+G)) - (mk n (toF F)+mk n (toF G))=0;rw [q3,q3,q3,map_add,sub_self]
   map_mul':=fun F G=>by
    refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R)
     (toF (F*G) - toF F*toF G) fun n => ?_)
    rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul];change mk n (toF (F*G)) - mk n (toF F)*mk n (toF G)=0
    rw [q3,q3,q3,map_mul,sub_self] }
 refine ⟨f',?_,?_,?_⟩
 ·
  intro a
  refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (f' (PowerSeries.C a) - f a) fun n => ?_)
  rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF (PowerSeries.C a)) - mk n (f a)=0;rw [q3]
  cases n with
  | zero =>
   have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
    rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
   exact Subsingleton.elim _ _
  | succ n =>
   change q12 (n+1) (PowerSeries.C a) - mk (n+1) (f a)=0;dsimp only [q12];rw [Finset.sum_eq_single 0]
   · simp
   ·
    intro i _ hi0;simp [PowerSeries.coeff_C,hi0]
   ·
    intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
 ·
  refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (f' PowerSeries.X - x) fun n => ?_)
  rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub];change mk n (toF PowerSeries.X) - mk n x=0;rw [q3]
  cases n with
  | zero =>
   have : Subsingleton (R⧸maximalIdeal R ^ 0):=by
    rw [pow_zero];exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
   exact Subsingleton.elim _ _
  | succ n =>
   cases n with
   | zero =>
    change q12 1 PowerSeries.X - mk 1 x=0
    have hmx:mk 1 x=0:=by
     rw [Ideal.Quotient.eq_zero_iff_mem,pow_one];exact hx
    simp [q12,hmx]
   | succ n =>
    change q12 (n+2) PowerSeries.X - mk (n+2) x=0;dsimp only [q12];rw [Finset.sum_eq_single 1]
    · simp
    ·
     intro i _ hi1;simp [PowerSeries.coeff_X,hi1]
    ·
     intro h1;exact absurd (Finset.mem_range.mpr (by omega)) h1
 ·
  intro u hu;have q10:mk 1 (toF u)=g 1 u:=q3 u 1
  have hg1:g 1 u=0:=by
   change q12 1 u=0;simp only [q12,Finset.sum_range_one,pow_zero,mul_one,PowerSeries.coeff_zero_eq_constantCoeff];rw [Ideal.Quotient.eq_zero_iff_mem,pow_one];exact q9 _ ((z3 u).mp hu)
  have h0:mk 1 (f' u)=0:=q10.trans hg1;rw [Ideal.Quotient.eq_zero_iff_mem,pow_one] at h0;exact h0
noncomputable def z13 (C:Type) [CommRing C] :
  ∀ n : ℕ,C →+* z0 C n
 | 0=>RingHom.id C
 | n+1=>(PowerSeries.C (R:=z0 C n)).comp (z13 C n)
noncomputable def z14 (C:Type) [CommRing C] :
  ∀ {n : ℕ},Fin n→z0 C n
 | 0,i=>Fin.elim0 i
 | n+1,i =>
  Fin.lastCases (PowerSeries.X:PowerSeries (z0 C n))
   (fun j=>PowerSeries.C (z14 C j)) i
noncomputable def z15 {C D:Type} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ n : ℕ,z0 C n →+* z0 D n
 | 0=>f
 | n+1=>PowerSeries.map (z15 f n)
lemma z16 (C:Type) [CommRing C] :
  ∀ n : ℕ,Injective (z13 C n)
 | 0=>Function.injective_id
 | n+1=>(PowerSeries.C_injective (R:=z0 C n)).comp (z16 C n)
lemma z17 {C:Type} [CommRing C] [IsLocalRing C] :
  ∀ (n : ℕ) {c:C},c∈maximalIdeal C→z13 C n c∈maximalIdeal (z0 C n)
 | 0,_,hc=>hc
 | n+1,_,hc=>by
  change PowerSeries.C (z13 C n _)∈maximalIdeal (PowerSeries (z0 C n));rw [z3,PowerSeries.constantCoeff_C];exact z17 n hc
lemma z18 {C:Type} [CommRing C] [IsLocalRing C] :
  ∀ {n : ℕ} (i:Fin n),z14 C i∈maximalIdeal (z0 C n)
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  ·
   simp only [z14,Fin.lastCases_last];exact z4
  ·
   intro j;simp only [z14,Fin.lastCases_castSucc];rw [z3,PowerSeries.constantCoeff_C];exact z18 j
lemma z19 {C D:Type} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ (n : ℕ) (c:C),z15 f n (z13 C n c)=z13 D n (f c)
 | 0,_=>rfl
 | n+1,c=>by
  change PowerSeries.map (z15 f n) (PowerSeries.C (z13 C n c))=PowerSeries.C (z13 D n (f c));rw [PowerSeries.map_C,z19 f n c]
lemma z20 {C D:Type} [CommRing C] [CommRing D] (f:C →+* D) :
  ∀ {n : ℕ} (i:Fin n),z15 f n (z14 C i)=z14 D i
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  ·
   simp only [z14,Fin.lastCases_last,z15];exact PowerSeries.map_X (z15 f n)
  ·
   intro j;simp only [z14,Fin.lastCases_castSucc,z15];rw [PowerSeries.map_C,z20 f j]
lemma z21 {C D:Type} [CommRing C] [CommRing D] {f:C →+* D}
  (hf:Injective f) :
  ∀ n : ℕ,Injective (z15 f n)
 | 0=>hf
 | n+1=>by
  intro a b hab;ext k;have hk:=congrArg (PowerSeries.coeff k) hab;change z15 f n (PowerSeries.coeff k a)=z15 f n (PowerSeries.coeff k b) at hk;exact z21 hf n hk
lemma z22 {C D:Type} [CommRing C] [CommRing D] {f:C →+* D}
  (hf:Surjective f) :
  ∀ n : ℕ,Surjective (z15 f n)
 | 0=>hf
 | n+1=>by
  intro b;have ih:=z22 hf n
  refine ⟨PowerSeries.mk fun k=>(ih (PowerSeries.coeff k b)).choose,?_⟩
  ext k;simp only [z15,PowerSeries.coeff_map,PowerSeries.coeff_mk];exact (ih (PowerSeries.coeff k b)).choose_spec
lemma z23 {C D:Type} [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
  {f:C →+* D} (hf:∀ c∈maximalIdeal C,f c∈maximalIdeal D) :
  ∀ (n : ℕ) {x:z0 C n},x∈maximalIdeal (z0 C n)→z15 f n x∈maximalIdeal (z0 D n)
 | 0,_,hx=>hf _ hx
 | n+1,x,hx=>by
  change PowerSeries.map (z15 f n) x∈maximalIdeal (PowerSeries (z0 D n));rw [z3];have hx0:PowerSeries.constantCoeff x∈maximalIdeal (z0 C n):=(z3 x).mp hx
  have q0:PowerSeries.constantCoeff (PowerSeries.map (z15 f n) x)=z15 f n (PowerSeries.constantCoeff x):=by
   rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
  rw [q0];exact z23 hf n hx0
lemma z24 {C R:Type} [CommRing C] [IsLocalRing C]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  (phi:C →+* R) (q0:∀ c∈maximalIdeal C,phi c∈maximalIdeal R) :
  ∀ (n : ℕ) (xs:Fin n→R),(∀ i,xs i∈maximalIdeal R) →
   ∃ f:z0 C n →+* R,(∀ c:C,f (z13 C n c)=phi c)∧(∀ i:Fin n,f (z14 C i)=xs i)∧(∀ u∈maximalIdeal (z0 C n),f u∈maximalIdeal R):=by
 intro n
 induction n with
 | zero =>
  intro xs _
  exact ⟨phi,fun _=>rfl,fun i=>Fin.elim0 i,q0⟩
 | succ n ih =>
  intro xs hxs
  obtain ⟨f0,hf0_C,hf0_var,hf0_loc⟩:=ih (fun j:Fin n=>xs j.castSucc) (fun j=>hxs j.castSucc)
  obtain ⟨f1,hf1_C,hf1_X,hf1_loc⟩:=z12 f0 hf0_loc (hxs (Fin.last n))
  refine ⟨f1,?_,?_,hf1_loc⟩
  ·
   intro c;change f1 (PowerSeries.C (z13 C n c))=phi c;rw [hf1_C,hf0_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [z14,Fin.lastCases_last];exact hf1_X
   ·
    intro j;simp only [z14,Fin.lastCases_castSucc];rw [hf1_C,hf0_var]
lemma z25 {S:Type*} [CommRing S] [IsNoetherianRing S] (I:Ideal S) :
  RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I))=I.map (PowerSeries.C (R:=S)):=by
 refine le_antisymm ?_ ?_
 ·
  intro f hf;rw [RingHom.mem_ker] at hf
  have q0:∀ k : ℕ,PowerSeries.coeff k f∈I:=fun k=>by
   have hk:=congrArg (PowerSeries.coeff k) hf;rw [PowerSeries.coeff_map,map_zero,Ideal.Quotient.eq_zero_iff_mem] at hk;exact hk
  obtain ⟨T,hT⟩:=IsNoetherian.noetherian I
  have q2:∀ k : ℕ,∃ c:T→S,∑ t:T,c t*(t:S)=PowerSeries.coeff k f:=fun k=>by
   have h1:PowerSeries.coeff k f∈Submodule.span S (T:Set S):=hT▸q0 k;rw [Submodule.mem_span_finset] at h1;obtain ⟨g,_,hg⟩:=h1
   refine ⟨fun t=>g t.1,?_⟩
   simpa [smul_eq_mul] using (Finset.sum_coe_sort T (fun x=>g x*x)).trans hg
  let ps:T→PowerSeries S:=fun t=>PowerSeries.mk fun k=>(q2 k).choose t
  have q1:f = ∑ t:T,ps t*PowerSeries.C (t:S):=by
   ext k;rw [map_sum]
   have q3 : ∑ t:T,PowerSeries.coeff k (ps t*PowerSeries.C (t:S)) = ∑ t:T,(q2 k).choose t*(t:S):=by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PowerSeries.coeff_mul_C];simp [ps]
   rw [q3,(q2 k).choose_spec]
  rw [q1]
  refine Ideal.sum_mem _ fun t _ => ?_
  refine Ideal.mul_mem_left _ _ ?_
  exact mem_map_of_mem PowerSeries.C (hT▸subset_span t.2)
 ·
  rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,RingHom.mem_ker,PowerSeries.map_C];have ha0:Ideal.Quotient.mk I a=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ha;rw [ha0,map_zero]
lemma z26 {S:Type} [CommRing S] [IsNoetherianRing S] (I:Ideal S) :
  ∀ n : ℕ,RingHom.ker (z15 (Ideal.Quotient.mk I) n)=I.map (z13 S n)
 | 0=>by
  change RingHom.ker (Ideal.Quotient.mk I)=I.map (RingHom.id S);rw [mk_ker,Ideal.map_id]
 | n+1=>by
  let _:=instIsNoetherianRingIterPowerSeries S n;let g:=z15 (Ideal.Quotient.mk I) n;have q0:Surjective g:=z22 Ideal.Quotient.mk_surjective n;have q3:RingHom.ker g=I.map (z13 S n):=z26 I n;let J:Ideal (z0 S n):=I.map (z13 S n);let eQ:(z0 S n⧸J) ≃+* z0 (S⧸I) n:=(Ideal.quotEquivOfEq q3.symm).trans (RingHom.quotientKerEquivOfSurjective q0)
  have q4:g=eQ.toRingHom.comp (Ideal.Quotient.mk J):=by
   ext x;rfl
  change RingHom.ker (PowerSeries.map g)=I.map ((PowerSeries.C).comp (z13 S n));rw [← Ideal.map_map,q4]
  have q1:PowerSeries.map (eQ.toRingHom.comp (Ideal.Quotient.mk J))=(PowerSeries.map eQ.toRingHom).comp (PowerSeries.map (Ideal.Quotient.mk J)):=by
   ext f k;simp [PowerSeries.coeff_map]
  rw [q1];ext f;rw [RingHom.mem_ker,RingHom.comp_apply]
  have q2:Injective (PowerSeries.map eQ.toRingHom):=by
   intro a b hab;ext k;have hk:=congrArg (PowerSeries.coeff k) hab;rw [PowerSeries.coeff_map,PowerSeries.coeff_map] at hk;exact eQ.injective hk
  rw [map_eq_zero_iff _ q2,← RingHom.mem_ker,z25 J]
noncomputable def z27 {S:Type} [CommRing S] [IsNoetherianRing S] (I:Ideal S) (n : ℕ) :
  (z0 S n⧸I.map (z13 S n)) ≃+* z0 (S⧸I) n :=
 (Ideal.quotEquivOfEq (z26 I n).symm).trans
  (RingHom.quotientKerEquivOfSurjective (z22 Ideal.Quotient.mk_surjective n))
noncomputable def z28 {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) :
  PowerSeries A →+* B where
 toFun F := ∑ i∈Finset.range k,f (PowerSeries.coeff i F)*c ^ i
 map_zero':=by simp
 map_add' F G:=by simp [map_add,add_mul,Finset.sum_add_distrib]
 map_one':=by
  cases k with
  | zero =>
   rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
  | succ k =>
   rw [Finset.sum_eq_single 0]
   · simp
   · intro i _ hi0;simp [PowerSeries.coeff_one,hi0]
   · intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
 map_mul' F G:=by
  have hcn:∀ m,k ≤ m→c ^ m=0:=fun m hm=>by
   rw [← Nat.add_sub_of_le hm,pow_add,hc,zero_mul]
  have q4 : ∑ i∈Finset.range k,f (PowerSeries.coeff i (F*G))*c ^ i =
    ∑ i∈Finset.range k,∑ p∈Finset.HasAntidiagonal.antidiagonal i,(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2):=by
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun p hp => ?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp;rw [← hp,pow_add,map_mul];ring
  rw [q4,Finset.sum_mul];simp_rw [Finset.mul_sum]
  have q0 : ∑ a∈Finset.range k,∑ b∈Finset.range k,(f (PowerSeries.coeff a F)*c ^ a)*(f (PowerSeries.coeff b G)*c ^ b) =
    ∑ p∈(Finset.range k ×ˢ Finset.range k).filter (fun p=>p.1+p.2 < k),(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2):=by
   rw [← Finset.sum_product']
   symm
   refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
   have hge:k ≤ p.1+p.2:=by
    by_contra hlt;push Not at hlt
    exact hpnot (Finset.mem_filter.mpr ⟨hp,hlt⟩)
   have q3:(f (PowerSeries.coeff p.1 F)*c ^ p.1)*(f (PowerSeries.coeff p.2 G)*c ^ p.2)=(f (PowerSeries.coeff p.1 F)*f (PowerSeries.coeff p.2 G))*c ^ (p.1+p.2):=by
    rw [pow_add];ring
   rw [q3,hcn _ hge,mul_zero]
  rw [q0,Finset.sum_sigma']
  refine Finset.sum_bij (fun q _=>q.2) ?_ ?_ ?_ ?_
  ·
   intro q hq;rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal] at hq;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range];exact ⟨⟨by omega,by omega⟩,by omega⟩
  ·
   intro q1 hq1 q2 hq2 heq;rw [Finset.mem_sigma,Finset.HasAntidiagonal.mem_antidiagonal] at hq1 hq2
   refine Sigma.ext ?_ (heq_of_eq heq)
   rw [← hq1.2,← hq2.2,heq]
  ·
   intro p hp;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range] at hp
   refine ⟨⟨p.1+p.2,p⟩,?_,rfl⟩
   rw [Finset.mem_sigma,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal];exact ⟨hp.2,rfl⟩
  · intro _ _;rfl
lemma z29 {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) (a:A) :
  z28 f c k hc (PowerSeries.C a)=f a:=by
 cases k with
 | zero =>
  rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
 | succ k =>
  change ∑ i∈Finset.range (k+1),f (PowerSeries.coeff i (PowerSeries.C a))*c ^ i=f a;rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0;simp [PowerSeries.coeff_C,hi0]
  · intro h0;exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
lemma z30 {A B:Type*} [CommRing A] [CommRing B]
  (f:A →+* B) (c:B) (k : ℕ) (hc:c ^ k=0) :
  z28 f c k hc PowerSeries.X=c:=by
 cases k with
 | zero =>
  rw [pow_zero] at hc;have : Subsingleton B:=subsingleton_of_zero_eq_one hc.symm;exact Subsingleton.elim _ _
 | succ k =>
  cases k with
  | zero =>
   rw [pow_one] at hc;change ∑ i∈Finset.range 1,f (PowerSeries.coeff i PowerSeries.X)*c ^ i=c;simp [hc]
  | succ k =>
   change ∑ i∈Finset.range (k+2),f (PowerSeries.coeff i PowerSeries.X)*c ^ i=c;rw [Finset.sum_eq_single 1]
   · simp
   · intro i _ hi1;simp [PowerSeries.coeff_X,hi1]
   · intro h1;exact absurd (Finset.mem_range.mpr (by omega)) h1
lemma z31 {A B:Type*} [CommRing A] [CommRing B]
    (g₁ g₂ : PowerSeries A →+* B)
    (hC:∀ a:A,g₁ (PowerSeries.C a)=g₂ (PowerSeries.C a))
    (hX:g₁ PowerSeries.X=g₂ PowerSeries.X)
    {k : ℕ} (q1:g₁ PowerSeries.X ^ k=0) :
    g₁ = g₂ := by
  ext F;let q2:PowerSeries A := ∑ i∈Finset.range k,PowerSeries.C (PowerSeries.coeff i F)*PowerSeries.X ^ i
  have q0:∀ i < k,PowerSeries.coeff i (F - q2)=0:=fun i hi=>by
    rw [map_sub,map_sum]
    have q3 : ∑ j∈Finset.range k,PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j F)*PowerSeries.X ^ j)=PowerSeries.coeff i F:=by
      rw [Finset.sum_eq_single i]
      · rw [PowerSeries.coeff_C_mul_X_pow,if_pos rfl]
      · intro j _ hji;rw [PowerSeries.coeff_C_mul_X_pow,if_neg (Ne.symm hji)]
      · intro hni;exact absurd (Finset.mem_range.mpr hi) hni
    rw [q3,sub_self]
  obtain ⟨q,hq⟩:=mem_span_singleton.mp
    (z6 k (F - q2) q0)
  have hF:F=q2+PowerSeries.X ^ k*q:=by
    calc F=q2+(F - q2):=by ring
      _=q2+PowerSeries.X ^ k*q:=by rw [hq]
  rw [hF,map_add,map_add,map_mul,map_mul,map_pow,map_pow,q1,← hX,q1,zero_mul,zero_mul,add_zero,add_zero];simp only [q2,map_sum,map_mul,map_pow,hC,hX]
lemma z32 {C B:Type} [CommRing C] [CommRing B] :
  ∀ {n : ℕ} (g₁ g₂ : z0 C n →+* B),(∀ c:C,g₁ (z13 C n c)=g₂ (z13 C n c))→(∀ i:Fin n,g₁ (z14 C i)=g₂ (z14 C i))→(∀ i:Fin n,∃ k : ℕ,g₁ (z14 C i) ^ k=0) → g₁ = g₂
 | 0,g₁,g₂,hC,_,_=>RingHom.ext hC
 | n+1,g₁,g₂,hC,hvar,hnilp=>by
  let g₁':z0 C n →+* B:=g₁.comp PowerSeries.C;let g₂':z0 C n →+* B:=g₂.comp PowerSeries.C
  have q2:g₁'=g₂':=z32 g₁' g₂'
   (fun c=>hC c)
   (fun j=>by simpa [g₁',g₂',z14] using hvar j.castSucc)
   (fun j=>by simpa [g₁',z14] using hnilp j.castSucc)
  obtain ⟨k,hk⟩:=hnilp (Fin.last n)
  have q1:g₁ (PowerSeries.X:PowerSeries (z0 C n))=g₂ (PowerSeries.X:PowerSeries (z0 C n)):=by
   simpa [z14] using hvar (Fin.last n)
  have q0:g₁ (PowerSeries.X:PowerSeries (z0 C n)) ^ k=0:=by
   simpa [z14] using hk
  exact z31 g₁ g₂ (fun a=>RingHom.congr_fun q2 a) q1 q0
lemma z33 {C B:Type} [CommRing C] [CommRing B]
  (f:C →+* B) :
  ∀ (n : ℕ) (cs:Fin n→B),(∀ i,∃ k : ℕ,cs i ^ k=0) →
   ∃ g:z0 C n →+* B,(∀ c:C,g (z13 C n c)=f c)∧(∀ i:Fin n,g (z14 C i)=cs i):=by
 intro n
 induction n with
 | zero =>
  intro cs _
  exact ⟨f,fun _=>rfl,fun i=>Fin.elim0 i⟩
 | succ n ih =>
  intro cs hcs
  obtain ⟨g0,hg0_C,hg0_var⟩:=ih (fun j=>cs j.castSucc) (fun j=>hcs j.castSucc)
  obtain ⟨k,hk⟩:=hcs (Fin.last n)
  refine ⟨z28 g0 (cs (Fin.last n)) k hk,?_,?_⟩
  ·
   intro c;change z28 g0 (cs (Fin.last n)) k hk (PowerSeries.C (z13 C n c))=f c;rw [z29,hg0_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [z14,Fin.lastCases_last];exact z30 g0 (cs (Fin.last n)) k hk
   ·
    intro j;simp only [z14,Fin.lastCases_castSucc];rw [z29,hg0_var]
lemma z34 {C:Type} [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,maximalIdeal (z0 C n)=(maximalIdeal C).map (z13 C n)⊔span (Set.range (z14 C (n:=n)))
 | 0=>by
  change maximalIdeal C=(maximalIdeal C).map (RingHom.id C)⊔span (Set.range _);rw [Ideal.map_id,Set.range_eq_empty,Ideal.span_empty,sup_bot_eq]
 | n+1=>by
  refine le_antisymm ?_ ?_
  ·
   intro f hf;have hf0:PowerSeries.constantCoeff f∈maximalIdeal (z0 C n):=(z3 f).mp hf
   have q1:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span {(PowerSeries.X:PowerSeries (z0 C n))}:=by
    have h1:=z6 1
     (f - PowerSeries.C (PowerSeries.constantCoeff f)) (fun i hi=>by
      have hi0:i=0:=by omega
      subst hi0
      simp)
    simpa using h1
   have q2:PowerSeries.C (PowerSeries.constantCoeff f) ∈
     (maximalIdeal C).map (z13 C (n+1))⊔span (Set.range (z14 C (n:=n+1))):=by
    rw [z34 n] at hf0
    have q3:PowerSeries.C (PowerSeries.constantCoeff f) ∈
      ((maximalIdeal C).map (z13 C n)⊔span (Set.range (z14 C (n:=n)))).map PowerSeries.C :=
     mem_map_of_mem PowerSeries.C hf0
    rw [Ideal.map_sup,Ideal.map_map] at q3
    have q6:(maximalIdeal C).map (PowerSeries.C.comp (z13 C n))⊔(span (Set.range (z14 C (n:=n)))).map PowerSeries.C ≤ (maximalIdeal C).map (z13 C (n+1))⊔span (Set.range (z14 C (n:=n+1))):=by
     refine sup_le_sup le_rfl ?_
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [z14]⟩
    exact q6 q3
   have q4:(PowerSeries.X:PowerSeries (z0 C n)) ∈
     (maximalIdeal C).map (z13 C (n+1))⊔span (Set.range (z14 C (n:=n+1))) :=
    mem_sup_right (subset_span ⟨Fin.last n,by simp [z14]⟩)
   have q0:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     (maximalIdeal C).map (z13 C (n+1))⊔span (Set.range (z14 C (n:=n+1))) :=
    (span_singleton_le_iff_mem _).mpr q4 q1
   have q5:=Ideal.add_mem _ q2 q0;simpa using q5
  ·
   refine sup_le ?_ ?_
   ·
    rw [map_le_iff_le_comap];intro c hc;exact z17 (n+1) hc
   ·
    rw [span_le];rintro _ ⟨i,rfl⟩;exact z18 i
lemma z35 {C:Type} [CommRing C] [IsLocalRing C] :
  ∀ n : ℕ,Surjective ((residue (z0 C n)).comp (z13 C n))
 | 0=>residue_surjective
 | n+1=>by
  intro y;obtain ⟨f,rfl⟩:=residue_surjective y
  have q2:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
    maximalIdeal (PowerSeries (z0 C n)):=by
   rw [z3,map_sub,PowerSeries.constantCoeff_C,sub_self];exact (maximalIdeal _).zero_mem
  obtain ⟨c,hc⟩:=z35 n (residue _ (PowerSeries.constantCoeff f))
  have q0:PowerSeries.constantCoeff f - z13 C n c∈maximalIdeal (z0 C n):=by
   rw [← residue_eq_zero_iff,map_sub]
   change residue _ (PowerSeries.constantCoeff f) -
    ((residue _).comp (z13 C n)) c=0
   rw [hc,sub_self]
  refine ⟨c,?_⟩
  change residue _ (PowerSeries.C (z13 C n c))=residue _ f
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  have q1:f - PowerSeries.C (z13 C n c)=(f - PowerSeries.C (PowerSeries.constantCoeff f))+PowerSeries.C (PowerSeries.constantCoeff f - z13 C n c):=by
   rw [map_sub];ring
  rw [q1]
  refine (maximalIdeal _).add_mem q2 ?_
  rw [z3,PowerSeries.constantCoeff_C];exact q0
end BasicIterPowerSeries
section DimensionInequality
lemma z36 {S:Type*} [CommRing S] [IsLocalRing S]
  (I:Ideal S) [Nontrivial (S⧸I)] : IsLocalRing (S⧸I) :=
 IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
lemma z37 {A B:Type*} [CommRing A] [CommRing B]
  [Algebra A B] [Algebra.IsIntegral A B] (q0:Injective (algebraMap A B)) :
  ringKrullDim B=ringKrullDim A:=by
 have q1:ringKrullDim B ≤ ringKrullDim A:=by
  rw [ringKrullDim,ringKrullDim,Order.krullDim,Order.krullDim]
  refine iSup_le fun c => ?_
  let c':LTSeries (PrimeSpectrum A) :=
   {
    length:=c.length
    toFun:=fun i=>PrimeSpectrum.comap (algebraMap A B) (c i)
    step:=fun i=>IsIntegral.comap_lt_comap (c.step i) }
  exact le_iSup (fun s:LTSeries (PrimeSpectrum A)=>(s.length:WithBot ℕ∞)) c'
 have q2:ringKrullDim A ≤ ringKrullDim B:=by
  rw [ringKrullDim,ringKrullDim,Order.krullDim,Order.krullDim]
  refine iSup_le fun c => ?_
  obtain ⟨Q₀,_,hQ₀_prime,hQ₀_over⟩ :=
   Ideal.exists_ideal_over_prime_of_isIntegral (c 0).asIdeal (⊥ : Ideal B)
    (by
     rw [← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp q0]
     exact bot_le)
  have : Q₀.IsPrime:=hQ₀_prime;have : Q₀.LiesOver (RelSeries.head c).asIdeal:=⟨hQ₀_over.symm⟩;obtain ⟨cB,hcB_len,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp (R:=A) (S:=B) c Q₀;rw [← hcB_len]
  exact le_iSup (fun s:LTSeries (PrimeSpectrum B)=>(s.length:WithBot ℕ∞)) cB
 exact le_antisymm q1 q2
lemma z38 {A:Type*} [CommRing A] [IsDomain A]
  [IsLocalRing A] [IsNoetherianRing A] {I:Ideal A} (q4:I ≠ ⊥) (q3:I ≠ ⊤) :
  ringKrullDim (A⧸I) < ringKrullDim A:=by
 obtain ⟨r,hr⟩ :=
  ringKrullDim_quotient_eq_natCast
   I q3
 obtain ⟨n,hn⟩ :=
  ringKrullDim_quotient_eq_natCast
   (⊥ : Ideal A) bot_ne_top
 have q5:ringKrullDim A=(n:WithBot ℕ∞):=by
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A),hn]
 have hkd:Order.krullDim (PrimeSpectrum.zeroLocus (I:Set A))=(r:WithBot ℕ∞):=by
  rw [← ringKrullDim_quotient,hr]
 obtain ⟨c,hc⟩ :=
  exists_ltSeries_of_krullDim_eq_natCast
   hkd
 have q0:(⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum A) < (c 0).1:=by
  refine lt_of_le_of_ne bot_le fun heq=>q4 ?_
  have hle:I ≤ (c 0).1.asIdeal:=(c 0).2;rw [← heq] at hle;exact le_bot_iff.mp hle
 let c':LTSeries (PrimeSpectrum A) :=
  {
   length:=c.length+1
   toFun:=Fin.cons ⟨⊥,Ideal.isPrime_bot⟩ (fun i=>(c i).1)
   step:=fun i=>by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using q0
    · simpa using c.step j }
 have q2:(c'.length:WithBot ℕ∞) ≤ ringKrullDim A:=by
  rw [ringKrullDim,Order.krullDim]
  exact le_iSup (fun s:LTSeries (PrimeSpectrum A)=>(s.length:WithBot ℕ∞)) c'
 rw [hr,q5]
 have q6:c'.length=r+1:=by simp [c',hc]
 rw [q6,q5] at q2
 have hnat:r+1 ≤ n:=by exact_mod_cast q2
 have q1:r < n:=by omega
 exact_mod_cast q1
lemma z39 :
  ∀ (r : ℕ) (D:Type) [CommRing D] [IsLocalRing D] [IsNoetherianRing D],
   ringKrullDim D=(r:WithBot ℕ∞) →
   ∃ us:Fin r→D,(∀ i,us i∈maximalIdeal D)∧(span (Set.range us)).radical=maximalIdeal D:=by
 intro r
 induction r with
 | zero =>
  intro D _ _ _ hdim
  refine ⟨Fin.elim0,fun i=>Fin.elim0 i,?_⟩
  rw [Set.range_eq_empty,Ideal.span_empty]
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal D).isPrime.radical];exact Ideal.radical_mono bot_le
  ·
   rw [Ideal.radical_eq_sInf,le_sInf_iff];intro P ⟨_,hP⟩;have hzero:Ring.KrullDimLE 0 D:=(Ring.krullDimLE_iff (n:=0) (R:=D)).mpr (by rw [hdim]);have q23:P.IsMaximal:=Ideal.isMaximal_iff_isPrime.mpr hP;rw [eq_maximalIdeal q23]
 | succ r ih =>
  intro D _ _ _ hdim;have q22:(minimalPrimes D).Finite:=Ideal.finite_minimalPrimes_of_isNoetherianRing D ⊥
  have q6 : ¬ ((maximalIdeal D:Set D) ⊆ ⋃ p∈minimalPrimes D,(p:Set D)):=by
   intro q19
   obtain ⟨p,hp_mem,hle⟩:=(Ideal.subset_union_prime_finite q22 ⊥ ⊥ fun q hq _ _=>hq.1.1).mp q19
   have q14:p=maximalIdeal D:=le_antisymm (le_maximalIdeal hp_mem.1.1.ne_top) hle
   have q15:ringKrullDim D ≤ 0:=by
    rw [ringKrullDim,Order.krullDim]
    refine iSup_le fun c => ?_
    by_cases hlen:c.length=0
    · simp [hlen]
    ·
     exfalso;have q13:(c 0).asIdeal < (c ⟨1,by omega⟩).asIdeal:=c.strictMono (by simp [Fin.lt_def]);obtain ⟨q,hq_min,hq_le⟩:=Ideal.exists_minimalPrimes_le (I := ⊥) (J:=(c 0).asIdeal) bot_le;have q3:q ≤ maximalIdeal D:=le_maximalIdeal hq_min.1.1.ne_top
     have q17:q=maximalIdeal D:=by
      have q18:q ≤ p:=q14.symm▸q3;have q7:p ≤ q:=hp_mem.2 ⟨hq_min.1.1,bot_le⟩ q18;exact q14▸le_antisymm q18 q7
     have q16:(c 0).asIdeal=maximalIdeal D:=le_antisymm (le_maximalIdeal (c 0).isPrime.ne_top) (q17▸hq_le);have q12:(c ⟨1,by omega⟩).asIdeal ≤ maximalIdeal D:=le_maximalIdeal (c ⟨1,by omega⟩).isPrime.ne_top;rw [q16] at q13;exact not_lt_of_ge q12 q13
   rw [hdim] at q15
   have : r+1 ≤ 0:=by exact_mod_cast q15
   omega
  obtain ⟨u0,hu0_mem,hu0_not⟩:=Set.not_subset.mp q6
  have q1:∀ p∈(annihilator D D).minimalPrimes,u0∉p:=by
   intro p hp hmem
   have q21:annihilator D D = ⊥ := by
    ext x;simp only [Module.mem_annihilator,Submodule.mem_bot]
    exact ⟨fun h=>by simpa using h 1,fun h y=>by simp [h]⟩
   rw [q21] at hp;exact hu0_not (Set.mem_biUnion hp hmem)
  have q10:span {u0} ≠ ⊤ :=
   ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top
    ((span_singleton_le_iff_mem _).mpr hu0_mem)
  have q4:ringKrullDim (D⧸span {u0})=(r:WithBot ℕ∞):=by
   have h1:=Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    (R:=D) (M:=D) q1 hu0_mem
   have hsp:span {u0} = (u0•(⊤ : Ideal D)):=by
    ext x;simp only [mem_span_singleton,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and,smul_eq_mul,dvd_def]
    exact ⟨fun ⟨a,ha⟩=>⟨a,ha.symm⟩,fun ⟨a,ha⟩=>⟨a,ha.symm⟩⟩
   rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq D hsp).toRingEquiv];rw [Module.supportDim_self_eq_ringKrullDim,hdim] at h1;have q11:(u0•(⊤ : Ideal D)) ≠ ⊤ := hsp▸q10
   obtain ⟨m,hm⟩ :=
    ringKrullDim_quotient_eq_natCast
     (u0•(⊤ : Ideal D)) q11
   have hsd:supportDim D (QuotSMulTop u0 D)=ringKrullDim (D⧸(u0•(⊤ : Ideal D))):=Module.supportDim_quotient_eq_ringKrullDim (R:=D) (I:=u0•(⊤ : Ideal D));rw [hsd,hm] at h1;rw [hm]
   have hnat:m+1=r+1:=by exact_mod_cast h1
   have : m=r:=by omega
   exact_mod_cast this
  let D':=D⧸span {u0};have : Nontrivial D':=Ideal.Quotient.nontrivial_iff.mpr q10;have : IsLocalRing D':=z36 (span {u0});obtain ⟨us',hus'_mem,hus'_rad⟩:=ih D' q4
  let q8:Fin r→D:=fun j=>(Ideal.Quotient.mk_surjective (us' j)).choose
  have q0:∀ j,Ideal.Quotient.mk (span {u0}) (q8 j)=us' j:=fun j=>(Ideal.Quotient.mk_surjective (us' j)).choose_spec
  have q2:(maximalIdeal D').comap (Ideal.Quotient.mk (span {u0}))=maximalIdeal D :=
   eq_maximalIdeal
    (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  let us:Fin (r+1)→D:=Fin.cons u0 q8
  refine ⟨us,?_,?_⟩
  ·
   intro i
   refine Fin.cases hu0_mem (fun j => ?_) i
   change q8 j∈maximalIdeal D;rw [← q2,mem_comap,q0 j];exact hus'_mem j
  ·
   refine le_antisymm ?_ ?_
   ·
    rw [← (maximalIdeal.isMaximal D).isPrime.radical]
    refine Ideal.radical_mono (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    refine Fin.cases hu0_mem (fun j => ?_) i
    change q8 j∈maximalIdeal D;rw [← q2,mem_comap,q0 j];exact hus'_mem j
   ·
    intro x hx
    have hx':Ideal.Quotient.mk (span {u0}) x∈maximalIdeal D':=by
     rw [← q2] at hx;exact hx
    rw [← hus'_rad] at hx';obtain ⟨k,hk⟩:=hx';rw [← map_pow] at hk
    have q5:span (Set.range us')=(span (Set.range us)).map (Ideal.Quotient.mk (span {u0})):=by
     rw [map_span]
     refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
     ·
      rintro _ ⟨j,rfl⟩;exact subset_span ⟨us j.succ,⟨j.succ,rfl⟩,q0 j⟩
     ·
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      ·
       change Ideal.Quotient.mk (span {u0}) u0∈span (Set.range us');have h0:Ideal.Quotient.mk (span {u0}) u0=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl);rw [h0];exact Ideal.zero_mem _
      ·
       change Ideal.Quotient.mk (span {u0}) (q8 j)∈span (Set.range us');rw [q0 j];exact subset_span ⟨j,rfl⟩
    rw [q5,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨y,hy_span,hy_eq⟩:=hk
    have q19:x ^ k - y∈span {u0}:=by
     rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy_eq,sub_self]
    have q9:span {u0} ≤ span (Set.range us):=(span_singleton_le_iff_mem _).mpr (subset_span ⟨0,rfl⟩)
    refine ⟨k,?_⟩
    have q20:=Ideal.add_mem _ hy_span (q9 q19);simpa using q20
lemma z40 {B D:Type*} [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
  [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
  [Algebra B D] (q22:∀ b∈maximalIdeal B,algebraMap B D b∈maximalIdeal D)
  (q17:Surjective ((residue D).comp (algebraMap B D)))
  (q20:((maximalIdeal B).map (algebraMap B D)).radical=maximalIdeal D) :
  Module.Finite B D:=by
 let I:Ideal D:=(maximalIdeal B).map (algebraMap B D)
 have q13:∃ N : ℕ,maximalIdeal D ^ N ≤ I:=by
  have hfg:(maximalIdeal D).FG:=IsNoetherian.noetherian _;have hle:maximalIdeal D ≤ I.radical:=q20.symm.le;exact Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
 obtain ⟨N,hN⟩:=q13
 have q3:∀ k : ℕ,∃ S:Finset D,
   ((maximalIdeal D ^ k:Ideal D).restrictScalars B) ≤ Submodule.span B (S:Set D)⊔((maximalIdeal D ^ (k+1) : Ideal D).restrictScalars B):=by
  intro k;obtain ⟨T,hT⟩:=IsNoetherian.noetherian (maximalIdeal D ^ k)
  refine ⟨T,?_⟩
  intro x hx;have hx':x∈Submodule.span D (T:Set D):=hT▸hx;rw [Submodule.mem_span_finset] at hx';obtain ⟨g,_,rfl⟩:=hx'
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨b,hb⟩:=q17 (residue D (g t))
  have q15:g t - algebraMap B D b∈maximalIdeal D:=by
   rw [← residue_eq_zero_iff,map_sub];change residue D (g t) - ((residue D).comp (algebraMap B D)) b=0;rw [hb,sub_self]
  have q8:g t•t=b•t+(g t - algebraMap B D b)*t:=by
   simp only [smul_eq_mul,Algebra.smul_def];ring
  rw [q8]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ b (Submodule.subset_span ht))
  ·
   refine Submodule.mem_sup_right ?_
   change (g t - algebraMap B D b)*t∈maximalIdeal D ^ (k+1);rw [pow_succ'];exact mul_mem_mul q15 (hT▸subset_span ht)
 have q2:∀ k : ℕ,∃ S:Finset D,
   (⊤ : Submodule B D) ≤ Submodule.span B (S:Set D)⊔((maximalIdeal D ^ k:Ideal D).restrictScalars B):=by
  intro k
  induction k with
  | zero =>
   refine ⟨∅,fun x _=>Submodule.mem_sup_right ?_⟩
   change x∈maximalIdeal D ^ 0;rw [pow_zero,Ideal.one_eq_top];exact Submodule.mem_top
  | succ k ih =>
   obtain ⟨S1,hS1⟩:=ih;obtain ⟨S2,hS2⟩:=q3 k
   classical
   refine ⟨S1 ∪ S2,fun x _ => ?_⟩
   obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (hS1 (Submodule.mem_top:x∈(⊤ : Submodule B D)));obtain ⟨b,hb,z,hz,hyz⟩:=Submodule.mem_sup.mp (hS2 hy)
   have q11:x=(a+b)+z:=by rw [← hxy,← hyz,add_assoc]
   rw [q11]
   refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right hz)
   exact Submodule.add_mem _
    (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
    (Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb)
 obtain ⟨S,hS⟩:=q2 N
 have q9:∀ x:D,x∈Submodule.span B (S:Set D)⊔(I.restrictScalars B):=fun x=>by
  obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (hS (Submodule.mem_top:x∈(⊤ : Submodule B D)));rw [← hxy];exact Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right (hN hy))
 obtain ⟨G,hG⟩:=IsNoetherian.noetherian (maximalIdeal B)
 have q7:∀ k : ℕ,∀ x∈I ^ k,
   ∃ c:S→B,(∀ s,c s∈maximalIdeal B ^ k)∧x - ∑ s:S,c s•(s:D)∈I ^ (k+1):=by
  intro k
  induction k with
  | zero =>
   intro x _;obtain ⟨a,ha,y,hy,hxy⟩:=Submodule.mem_sup.mp (q9 x);rw [Submodule.mem_span_finset] at ha;obtain ⟨f,_,rfl⟩:=ha
   refine ⟨fun s=>f s.1,fun _=>by simp,?_⟩
   have q19 : ∑ s:S,f s.1•(s:D) = ∑ s∈S,f s•s:=Finset.sum_coe_sort S (fun s=>f s•s)
   rw [q19,← hxy,add_sub_cancel_left,pow_one];exact hy
  | succ k ih =>
   intro x hx;rw [pow_succ] at hx
   refine Submodule.mul_induction_on hx ?_ ?_
   ·
    intro a ha b hb
    have hb':b∈Submodule.span D (Set.range (fun g:G=>algebraMap B D (g:B))):=by
     have q16:I=span (Set.range (fun g:G=>algebraMap B D (g:B))):=by
      dsimp only [I];rw [← hG,map_span];congr 1;ext y;simp
     rw [q16] at hb;exact hb
    rw [Submodule.mem_span_range_iff_exists_fun] at hb';obtain ⟨u,hu⟩:=hb'
    have q12:∀ g:G,∃ c:S→B,(∀ s,c s∈maximalIdeal B ^ k)∧a*u g - ∑ s:S,c s•(s:D)∈I ^ (k+1):=fun g =>
     ih (a*u g) ((I ^ k).mul_mem_right (u g) ha)
    let c:S→B:=fun s => ∑ g:G,(q12 g).choose s*(g:B)
    refine ⟨c,?_,?_⟩
    ·
     intro s
     refine Ideal.sum_mem _ fun g _ => ?_
     rw [pow_succ];exact mul_mem_mul ((q12 g).choose_spec.1 s) (hG▸subset_span g.2)
    ·
     have hab:a*b = ∑ g:G,(a*u g)*algebraMap B D (g:B):=by
      rw [← hu,Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [smul_eq_mul,mul_assoc]
     have q10 : ∑ s:S,c s•(s:D) = ∑ g:G,(∑ s:S,(q12 g).choose s•(s:D))*algebraMap B D (g:B):=by
      simp only [c,Finset.sum_smul];rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Algebra.smul_def,map_mul];ring
     rw [hab,q10,← Finset.sum_sub_distrib]
     refine Ideal.sum_mem _ fun g _ => ?_
     rw [← sub_mul,pow_succ]
     exact mul_mem_mul ((q12 g).choose_spec.2)
      (mem_map_of_mem (algebraMap B D) (hG▸subset_span g.2))
   ·
    intro a b ⟨ca,hca_mem,hca_diff⟩ ⟨cb,hcb_mem,hcb_diff⟩
    refine ⟨fun s=>ca s+cb s,fun s=>Ideal.add_mem _ (hca_mem s) (hcb_mem s),?_⟩
    simp only [add_smul,Finset.sum_add_distrib]
    have q8:a+b - (∑ s:S,ca s•(s:D) + ∑ s:S,cb s•(s:D))=(a - ∑ s:S,ca s•(s:D))+(b - ∑ s:S,cb s•(s:D)):=by ring
    rw [q8];exact Ideal.add_mem _ hca_diff hcb_diff
 have q1:I ≤ maximalIdeal D:=map_le_iff_le_comap.mpr q22
 refine ⟨⟨S,?_⟩⟩
 rw [eq_top_iff];intro x _
 let step:(k : ℕ)→{ p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ k } →
   { p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ (k+1) }:=fun k prev =>
  let c:=(q7 k (x - ∑ s:S,prev.1 s•(s:D)) prev.2).choose
  ⟨fun s=>prev.1 s+c s,by
   have q15:=(q7 k (x - ∑ s:S,prev.1 s•(s:D)) prev.2).choose_spec.2;simp only [add_smul,Finset.sum_add_distrib]
   have q8:x - (∑ s:S,prev.1 s•(s:D) + ∑ s:S,c s•(s:D))=(x - ∑ s:S,prev.1 s•(s:D)) - ∑ s:S,c s•(s:D):=by ring
   rw [q8]
   exact q15⟩
 let seq:(k : ℕ)→{ p:S→B // x - ∑ s:S,p s•(s:D)∈I ^ k }:=Nat.rec ⟨fun _=>0,by simp⟩ step
 have q0:∀ (k : ℕ) (s:S),(seq (k+1)).1 s - (seq k).1 s∈maximalIdeal B ^ k :=
  fun k s=>by
   change ((seq k).1 s+(q7 k _ (seq k).2).choose s) - (seq k).1 s∈maximalIdeal B ^ k;rw [add_sub_cancel_left];exact (q7 k _ (seq k).2).choose_spec.1 s
 have q6:∀ (s:S) {a b : ℕ},a ≤ b→(seq a).1 s ≡ (seq b).1 s [SMOD (maximalIdeal B ^ a•(⊤ : Submodule B B))]:=by
  intro s a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top]
  induction b,hab using Nat.le_induction with
  | base=>simp
  | succ b hab ih =>
   have h1:(seq a).1 s - (seq (b+1)).1 s=((seq a).1 s - (seq b).1 s) - ((seq (b+1)).1 s - (seq b).1 s):=by ring
   rw [h1];exact Ideal.sub_mem _ ih (pow_le_pow_right hab (q0 b s))
 let q21:S→B:=fun s =>
  (IsPrecomplete.prec' (I:=maximalIdeal B) (M:=B) (fun k=>(seq k).1 s) (q6 s)).choose
 have q14:∀ (s:S) (k : ℕ),(seq k).1 s - q21 s∈maximalIdeal B ^ k:=fun s k=>by
  have h:=(IsPrecomplete.prec' (I:=maximalIdeal B) (M:=B)
   (fun k=>(seq k).1 s) (q6 s)).choose_spec k
  rw [SModEq.sub_mem,smul_eq_mul,mul_top] at h;exact h
 have q11:x = ∑ s:S,q21 s•(s:D):=by
  refine sub_eq_zero.mp ?_
  have q5:x - ∑ s:S,q21 s•(s:D) ∈
    ⨅ k : ℕ,(maximalIdeal D ^ k•(⊤ : Submodule D D)):=by
   rw [Submodule.mem_iInf];intro k;rw [smul_eq_mul,mul_top]
   refine z7 q1 k ?_
   have q8:x - ∑ s:S,q21 s•(s:D)=(x - ∑ s:S,(seq k).1 s•(s:D)) + ∑ s:S,((seq k).1 s - q21 s)•(s:D):=by
    simp only [sub_smul,Finset.sum_sub_distrib];ring
   rw [q8]
   refine Ideal.add_mem _ (seq k).2 (Ideal.sum_mem _ fun s _ => ?_)
   rw [Algebra.smul_def]
   refine (I ^ k).mul_mem_right (s:D) ?_
   have q4:(algebraMap B D) ((seq k).1 s - q21 s) ∈
     (maximalIdeal B ^ k).map (algebraMap B D) :=
    mem_map_of_mem (algebraMap B D) (q14 s k)
   rwa [Ideal.map_pow] at q4
  have q18:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=D) (M:=D)
   (maximalIdeal D) (maximalIdeal.isMaximal D).ne_top
  rw [q18] at q5;exact q5
 rw [q11]
 exact Submodule.sum_mem _ fun s _=>Submodule.smul_mem _ (q21 s) (Submodule.subset_span s.2)
lemma z41 (K:Type*) [Field K]
  (V W:Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Nontrivial V] [Nontrivial W] :
  Nontrivial (V ⊗[K] W):=by
 obtain ⟨u,hu⟩:=exists_ne (0:V);obtain ⟨v,hv⟩:=exists_ne (0:W);let bV:=Module.Basis.ofVectorSpace K V;let bW:=Module.Basis.ofVectorSpace K W
 have q0:∃ i,bV.repr u i≠0:=by
  by_contra h;push Not at h
  exact hu (bV.repr.injective (by ext i;simp [h i]))
 obtain ⟨i,hi⟩:=q0
 have q1:∃ j,bW.repr v j≠0:=by
  by_contra h;push Not at h
  exact hv (bW.repr.injective (by ext j;simp [h j]))
 obtain ⟨j,hj⟩:=q1
 let B:V ⊗[K] W →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y=>bV.coord i x*bW.coord j y)
   (fun _ _ _=>by simp [add_mul])
   (fun _ _ _=>by simp [mul_assoc])
   (fun _ _ _=>by simp [mul_add])
   (fun _ _ _=>by simp [mul_left_comm]))
 refine ⟨⟨u ⊗ₜ[K] v,0,fun h => ?_⟩⟩
 have hB:B (u ⊗ₜ[K] v)=B 0:=congrArg B h;simp only [B,TensorProduct.lift.tmul,LinearMap.mk₂_apply,map_zero,mul_eq_zero] at hB
 rcases hB with h1 | h2
 · exact hi h1
 · exact hj h2
lemma z42 {B₁ D₁ K:Type*}
  [CommRing B₁] [IsDomain B₁] [CommRing D₁] [Field K]
  [Algebra B₁ D₁] [Algebra B₁ K]
  (hD:Injective (algebraMap B₁ D₁))
  (hK:Injective (algebraMap B₁ K)) :
  Nontrivial (K ⊗[B₁] D₁):=by
 let K₁ := FractionRing B₁
 let q1:K₁ →+* K:=IsLocalization.lift (M:=nonZeroDivisors B₁) (g:=algebraMap B₁ K)
  (fun y=>by
   have hy0:(y:B₁)≠0:=nonZeroDivisors.ne_zero y.2
   exact isUnit_iff_ne_zero.mpr fun h0=>hy0 (hK (by simpa using h0)))
 let _:Algebra K₁ K:=q1.toAlgebra
 have : IsScalarTower B₁ K₁ K:=IsScalarTower.of_algebraMap_eq fun b=>by
  change algebraMap B₁ K b=q1 (algebraMap B₁ K₁ b);exact (IsLocalization.lift_eq _ b).symm
 have q0:Injective ((Algebra.linearMap B₁ D₁).lTensor K₁):=Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap B₁ D₁) hD
 have hK₁D_nt:Nontrivial (K₁ ⊗[B₁] D₁):=by
  refine ⟨⟨1 ⊗ₜ[B₁] 1,0,fun h => ?_⟩⟩
  have h0:((Algebra.linearMap B₁ D₁).lTensor K₁) (1 ⊗ₜ[B₁] 1)=((Algebra.linearMap B₁ D₁).lTensor K₁) 0:=by
   simpa [LinearMap.lTensor_tmul] using h
  have h10:(1:K₁) ⊗ₜ[B₁] (1:B₁)=0:=q0 h0;let e:=TensorProduct.rid B₁ K₁;have h1:e (1 ⊗ₜ[B₁] 1)=e 0:=congrArg e h10;simp only [e,TensorProduct.rid_tmul,one_smul,map_zero] at h1;exact one_ne_zero h1
 let e:K ⊗[B₁] D₁ ≃ₗ[K₁] K ⊗[K₁] (K₁ ⊗[B₁] D₁):=(TensorProduct.AlgebraTensorModule.cancelBaseChange B₁ K₁ K₁ K D₁).symm;exact e.toEquiv.nontrivial_congr.mpr (z41 K₁ K (K₁ ⊗[B₁] D₁))
lemma z43 {S:Type*} [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] (I:Ideal S)
  [IsLocalRing (S⧸I)] :
  IsAdicComplete (maximalIdeal (S⧸I)) (S⧸I):=by
 have q1:maximalIdeal (S⧸I)=(maximalIdeal S).map (Ideal.Quotient.mk I):=by
  have q4:(maximalIdeal (S⧸I)).comap (Ideal.Quotient.mk I)=maximalIdeal S:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);rw [← q4,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
 refine { haus' := ?_,prec' := ?_ }
 ·
  intro x hx
  have q6:x ∈ ⨅ k : ℕ,(maximalIdeal (S⧸I) ^ k•(⊤ : Submodule (S⧸I) (S⧸I))):=by
   rw [Submodule.mem_iInf];intro k;simpa [SModEq.zero] using hx k
  have q7:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=S⧸I) (M:=S⧸I)
   (maximalIdeal (S⧸I)) (maximalIdeal.isMaximal (S⧸I)).ne_top
  rw [q7] at q6;exact q6
 ·
  intro seq hseq
  have q5:∀ k : ℕ,∃ d:S,d∈maximalIdeal S ^ k∧Ideal.Quotient.mk I d=seq (k+1) - seq k:=fun k=>by
   have hk:=hseq (Nat.le_succ k);rw [SModEq.sub_mem,smul_eq_mul,mul_top,q1,← Ideal.map_pow,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨d,hd,hdeq⟩:=hk
   refine ⟨-d,(maximalIdeal S ^ k).neg_mem hd,?_⟩
   rw [map_neg,hdeq,neg_sub]
  let a0:S:=(Ideal.Quotient.mk_surjective (seq 0)).choose;have ha0:Ideal.Quotient.mk I a0=seq 0:=(Ideal.Quotient.mk_surjective (seq 0)).choose_spec
  let q3 : ℕ → S:=fun k=>a0 + ∑ j∈Finset.range k,(q5 j).choose
  have q0:∀ k : ℕ,Ideal.Quotient.mk I (q3 k)=seq k:=fun k=>by
   induction k with
   | zero=>simp [q3,ha0]
   | succ k ih =>
    dsimp only [q3] at ih ⊢;rw [Finset.sum_range_succ,← add_assoc,map_add,ih,(q5 k).choose_spec.2];ring
  have q2:∀ {a b : ℕ},a ≤ b→q3 a ≡ q3 b [SMOD (maximalIdeal S ^ a•(⊤ : Submodule S S))]:=by
   intro a b hab;rw [SModEq.sub_mem,smul_eq_mul,mul_top]
   induction b,hab using Nat.le_induction with
   | base=>simp
   | succ b hab ih =>
    have h1:q3 a - q3 (b+1)=(q3 a - q3 b) - (q5 b).choose:=by
     dsimp only [q3];rw [Finset.sum_range_succ];ring
    rw [h1];exact Ideal.sub_mem _ ih (pow_le_pow_right hab (q5 b).choose_spec.1)
  obtain ⟨L,hL⟩:=IsPrecomplete.prec' (I:=maximalIdeal S) (M:=S) q3 q2
  refine ⟨Ideal.Quotient.mk I L,fun k => ?_⟩
  rw [SModEq.sub_mem,smul_eq_mul,mul_top,q1,← Ideal.map_pow,← q0 k,← map_sub];have hLk:=hL k;rw [SModEq.sub_mem,smul_eq_mul,mul_top] at hLk;exact mem_map_of_mem (Ideal.Quotient.mk I) hLk
set_option maxHeartbeats 800000 in
lemma z44 {Λ : Type} [CommRing Λ] [IsRegularLocalRing Λ] [IsDomain Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ]
  (n : ℕ) (P Q:Ideal (z0 Λ n)) [P.IsPrime] [Q.IsPrime]
  (r' s' : ℕ)
  (u:Fin r'→z0 Λ n) (q25:∀ i,u i∈maximalIdeal (z0 Λ n))
  (v:Fin s'→z0 Λ n) (q18:∀ j,v j∈maximalIdeal (z0 Λ n))
  (q21:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range u)⊔P).radical=maximalIdeal (z0 Λ n))
  (q24:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range v)⊔Q).radical=maximalIdeal (z0 Λ n))
  (q12:∀ f:z0 Λ r' →+* (z0 Λ n⧸P),(∀ c,f (z13 Λ r' c)=Ideal.Quotient.mk P (z13 Λ n c))→(∀ i,f (z14 Λ i)=Ideal.Quotient.mk P (u i))→Injective f)
  (q14:∀ f:z0 Λ s' →+* (z0 Λ n⧸Q),(∀ c,f (z13 Λ s' c)=Ideal.Quotient.mk Q (z13 Λ n c))→(∀ j,f (z14 Λ j)=Ideal.Quotient.mk Q (v j))→Injective f) :
  let R:=z0 Λ n;let T:=z0 R n;let i₁ : R →+* T:=z15 (z13 Λ n) n;let i₂ : R →+* T:=z13 R n
  ringKrullDim Λ + (s':WithBot ℕ∞)+(r':WithBot ℕ∞) ≤
   ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
 intro R T i₁ i₂;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂
 have q4:I ≤ maximalIdeal T:=by
  refine sup_le ?_ ?_
  ·
   rw [map_le_iff_le_comap];intro x hx
   exact z23 (fun c hc=>z17 n hc) n
    (le_maximalIdeal ‹P.IsPrime›.ne_top hx)
  ·
   rw [map_le_iff_le_comap];intro x hx;exact z17 n (le_maximalIdeal ‹Q.IsPrime›.ne_top hx)
 have q3:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q4;let A:=T⧸I;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q3;have : IsLocalRing A:=z36 I;have : IsLocalRing (R⧸P):=z36 P;have : IsLocalRing (R⧸Q):=z36 Q;have : IsAdicComplete (maximalIdeal A) A:=z43 I;have : IsAdicComplete (maximalIdeal (R⧸P)) (R⧸P):=z43 P
 have : IsAdicComplete (maximalIdeal (R⧸Q)) (R⧸Q):=z43 Q;have q1:(maximalIdeal (R⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);have q2:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
 have q0:(maximalIdeal A).comap (Ideal.Quotient.mk I)=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);let B₁ := z0 Λ r';let B₂ := z0 Λ s';let B:=z0 B₂ r'
 obtain ⟨f₁,hf₁_C,hf₁_var,hf₁_loc⟩ :=
  z24 (C := Λ) (R:=R⧸P)
   ((Ideal.Quotient.mk P).comp (z13 Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,← mem_comap,q1]
    exact z17 n hc)
   r' (fun i=>Ideal.Quotient.mk P (u i))
   (fun i=>by rw [← mem_comap,q1];exact q25 i)
 obtain ⟨f₂,hf₂_C,hf₂_var,hf₂_loc⟩ :=
  z24 (C := Λ) (R:=R⧸Q)
   ((Ideal.Quotient.mk Q).comp (z13 Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,← mem_comap,q2]
    exact z17 n hc)
   s' (fun j=>Ideal.Quotient.mk Q (v j))
   (fun j=>by rw [← mem_comap,q2];exact q18 j)
 have hf₁_inj:Injective f₁ := q12 f₁ hf₁_C hf₁_var;have hf₂_inj:Injective f₂ := q14 f₂ hf₂_C hf₂_var;let j₁ : B₁ →+* B:=z15 (z13 Λ s') r';let j₂ : B₂ →+* B:=z13 B₂ r';have hj₁_inj:Injective j₁ := z21 (z16 Λ s') r';have hj₂_inj:Injective j₂ := z16 B₂ r'
 obtain ⟨β₂,hβ₂_C,hβ₂_var,hβ₂_loc⟩ :=
  z24 (C := Λ) (R:=A)
   (((Ideal.Quotient.mk I).comp i₂).comp (z13 Λ n))
   (fun c hc=>by
    rw [RingHom.comp_apply,RingHom.comp_apply,← mem_comap,q0]
    exact z17 n (z17 n hc))
   s' (fun j=>Ideal.Quotient.mk I (i₂ (v j)))
   (fun j=>by
    rw [← mem_comap,q0]
    exact z17 n (q18 j))
 obtain ⟨β,hβ_C,hβ_var,hβ_loc⟩ :=
  z24 (C:=B₂) (R:=A) β₂ hβ₂_loc
   r' (fun i=>Ideal.Quotient.mk I (i₁ (u i)))
   (fun i=>by
    rw [← mem_comap,q0]
    exact z23 (fun c hc=>z17 n hc) n (q25 i))
 have hrad₁ : ((maximalIdeal B₁).map f₁).radical=maximalIdeal (R⧸P):=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal (R⧸P)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hf₁_loc)
  ·
   intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q1▸hx;rw [← q21] at hy;obtain ⟨k,hk⟩:=hy
   refine ⟨k,?_⟩
   rw [← map_pow]
   have q13:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range u)⊔P).map
     (Ideal.Quotient.mk P) ≤ (maximalIdeal B₁).map f₁ := by
    rw [Ideal.map_sup,Ideal.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    ·
     rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];have q35:Ideal.Quotient.mk P (z13 Λ n c)=f₁ (z13 Λ r' c):=(hf₁_C c).symm;rw [q35];exact mem_map_of_mem f₁ (z17 r' hc)
    ·
     rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;rw [← hf₁_var i];exact mem_map_of_mem f₁ (z18 i)
    ·
     rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hp];exact Ideal.zero_mem _
   exact q13 (mem_map_of_mem (Ideal.Quotient.mk P) hk)
 have hrad₂ : ((maximalIdeal B₂).map f₂).radical=maximalIdeal (R⧸Q):=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal (R⧸Q)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hf₂_loc)
  ·
   intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q2▸hx;rw [← q24] at hy;obtain ⟨k,hk⟩:=hy
   refine ⟨k,?_⟩
   rw [← map_pow]
   have q13:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range v)⊔Q).map
     (Ideal.Quotient.mk Q) ≤ (maximalIdeal B₂).map f₂ := by
    rw [Ideal.map_sup,Ideal.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    ·
     rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];have q35:Ideal.Quotient.mk Q (z13 Λ n c)=f₂ (z13 Λ s' c):=(hf₂_C c).symm;rw [q35];exact mem_map_of_mem f₂ (z17 s' hc)
    ·
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;rw [← hf₂_var j];exact mem_map_of_mem f₂ (z18 j)
    ·
     rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hq];exact Ideal.zero_mem _
   exact q13 (mem_map_of_mem (Ideal.Quotient.mk Q) hk)
 have q33:((maximalIdeal B).map β).radical=maximalIdeal A:=by
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal A).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr hβ_loc)
  ·
   have q9:maximalIdeal A=(maximalIdeal T).map (Ideal.Quotient.mk I):=by
    rw [← q0,Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
   rw [q9,z34 n,Ideal.map_sup]
   refine sup_le ?_ ?_
   ·
    rw [Ideal.map_map,map_le_iff_le_comap];intro y hy;rw [← q24] at hy;obtain ⟨k,hk⟩:=hy
    refine ⟨k,?_⟩
    rw [RingHom.comp_apply,← map_pow,← map_pow]
    have q13:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range v)⊔Q).map
      ((Ideal.Quotient.mk I).comp i₂) ≤ (maximalIdeal B).map β := by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap];change Ideal.Quotient.mk I (i₂ (z13 Λ n c))∈(maximalIdeal B).map β
      have q31:Ideal.Quotient.mk I (i₂ (z13 Λ n c)) = β (j₂ (z13 Λ s' c)):=by
       rw [hβ_C,hβ₂_C];rfl
      rw [q31];exact mem_map_of_mem β (z17 r' (z17 s' hc))
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;change Ideal.Quotient.mk I (i₂ (v j))∈(maximalIdeal B).map β;rw [← hβ₂_var j,← hβ_C];exact mem_map_of_mem β (z17 r' (z18 j))
     ·
      rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.comp_apply];have hqI:i₂ q∈I:=mem_sup_right (mem_map_of_mem i₂ hq);rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqI];exact Ideal.zero_mem _
    exact q13 (mem_map_of_mem ((Ideal.Quotient.mk I).comp i₂) hk)
   ·
    rw [map_span,span_le];rintro _ ⟨_,⟨k,rfl⟩,rfl⟩;have q16:z14 R k=i₁ (z14 Λ k):=(z20 (z13 Λ n) k).symm;rw [q16];have hy:z14 Λ k∈maximalIdeal R:=z18 k;rw [← q21] at hy;obtain ⟨m,hm⟩:=hy
    refine ⟨m,?_⟩
    rw [← map_pow,← map_pow]
    have q13:((maximalIdeal Λ).map (z13 Λ n)⊔span (Set.range u)⊔P).map
      ((Ideal.Quotient.mk I).comp i₁) ≤ (maximalIdeal B).map β := by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,RingHom.comp_apply];have h12:i₁ (z13 Λ n c)=i₂ (z13 Λ n c):=z19 (z13 Λ n) n c;rw [h12]
      have q31:Ideal.Quotient.mk I (i₂ (z13 Λ n c)) = β (j₂ (z13 Λ s' c)):=by
       rw [hβ_C,hβ₂_C];rfl
      rw [q31];exact mem_map_of_mem β (z17 r' (z17 s' hc))
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;change Ideal.Quotient.mk I (i₁ (u i))∈(maximalIdeal B).map β;rw [← hβ_var i];exact mem_map_of_mem β (z18 i)
     ·
      rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,RingHom.comp_apply];have hpI:i₁ p∈I:=mem_sup_left (mem_map_of_mem i₁ hp);rw [Ideal.Quotient.eq_zero_iff_mem.mpr hpI];exact Ideal.zero_mem _
    exact q13 (mem_map_of_mem ((Ideal.Quotient.mk I).comp i₁) hm)
 letI : Algebra B₁ (R⧸P):=f₁.toAlgebra
 letI : Algebra B₂ (R⧸Q):=f₂.toAlgebra
 letI : Algebra B₁ B:=j₁.toAlgebra
 letI : Algebra B₂ B:=j₂.toAlgebra
 letI : Algebra B A := β.toAlgebra
 have q29:Surjective ((residue (R⧸P)).comp f₁):=by
  intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=z35 n (residue R x)
  refine ⟨z13 Λ r' c,?_⟩
  rw [RingHom.comp_apply,hf₁_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,RingHom.comp_apply,← map_sub,← mem_comap,q1,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (z13 Λ n)) c=0;rw [hc,sub_self]
 have q32:Surjective ((residue (R⧸Q)).comp f₂):=by
  intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=z35 n (residue R x)
  refine ⟨z13 Λ s' c,?_⟩
  rw [RingHom.comp_apply,hf₂_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,RingHom.comp_apply,← map_sub,← mem_comap,q2,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (z13 Λ n)) c=0;rw [hc,sub_self]
 have q30:Surjective ((residue A).comp β):=by
  intro y;obtain ⟨a,rfl⟩:=residue_surjective y;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨x,hx⟩:=z35 n (residue T t);obtain ⟨c,hc⟩:=z35 n (residue R x)
  refine ⟨j₂ (z13 Λ s' c),?_⟩
  rw [RingHom.comp_apply,hβ_C,hβ₂_C]
  symm
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff];change Ideal.Quotient.mk I t - Ideal.Quotient.mk I (i₂ (z13 Λ n c))∈maximalIdeal A;rw [← map_sub,← mem_comap,q0]
  have ht1:t - i₂ x∈maximalIdeal T:=by
   rw [← residue_eq_zero_iff,map_sub];change residue T t - ((residue T).comp (z13 R n)) x=0;rw [hx,sub_self]
  have ht2:x - z13 Λ n c∈maximalIdeal R:=by
   rw [← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (z13 Λ n)) c=0;rw [hc,sub_self]
  have q19:t - i₂ (z13 Λ n c)=(t - i₂ x)+i₂ (x - z13 Λ n c):=by
   rw [map_sub];ring
  rw [q19];exact (maximalIdeal T).add_mem ht1 (z17 n ht2)
 have : Module.Finite B₁ (R⧸P):=z40 hf₁_loc q29 hrad₁;have : Module.Finite B₂ (R⧸Q):=z40 hf₂_loc q32 hrad₂;have : Module.Finite B A:=z40 hβ_loc q30 q33;let A₁ := B ⊗[B₁] (R⧸P);let A₂ := B ⊗[B₂] (R⧸Q)
 letI : Algebra B A₁ := Algebra.TensorProduct.leftAlgebra
 letI : Algebra B A₂ := Algebra.TensorProduct.leftAlgebra
 let M:=A₁ ⊗[B] A₂
 letI : CommRing M:=inferInstanceAs (CommRing (A₁ ⊗[B] A₂))
 letI : Algebra B M:=inferInstanceAs (Algebra B (A₁ ⊗[B] A₂))
 have : Module.Finite B A₁ := inferInstance;have : Module.Finite B A₂ := inferInstance;have : Module.Finite B M:=inferInstance
 have hβ_inj:Injective β := by
  rw [injective_iff_map_eq_zero];intro b hb
  have q7:(algebraMap B M) b ∈ ⨅ t : ℕ,(maximalIdeal B ^ t•(⊤ : Submodule B M)):=by
   rw [Submodule.mem_iInf];intro t;let Jt:Ideal M:=(maximalIdeal B ^ t).map (algebraMap B M);let Mt:=M⧸Jt;let q41:M →+* Mt:=Ideal.Quotient.mk Jt;let toA₁ : (R⧸P) →+* A₁ := Algebra.TensorProduct.includeRight.toRingHom;let toA₂ : (R⧸Q) →+* A₂ := Algebra.TensorProduct.includeRight.toRingHom;let q39:A₁ →+* M:=Algebra.TensorProduct.includeLeftRingHom
   let q34:A₂ →+* M:=Algebra.TensorProduct.includeRight.toRingHom;let φ₁ : R →+* Mt:=q41.comp (q39.comp (toA₁.comp (Ideal.Quotient.mk P)));let φ₂ : R →+* Mt:=q41.comp (q34.comp (toA₂.comp (Ideal.Quotient.mk Q)))
   have q10:∀ z∈maximalIdeal B,(q41 (algebraMap B M z)) ^ t=0:=fun z hz=>by
    rw [← map_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem];exact mem_map_of_mem (algebraMap B M) (Ideal.pow_mem_pow hz t)
   have q8:∀ z:B₁,toA₁ (f₁ z)=algebraMap B A₁ (j₁ z):=fun z=>by
    change (1:B) ⊗ₜ[B₁] (f₁ z)=(j₁ z) ⊗ₜ[B₁] (1:R⧸P)
    have hz1:f₁ z=z•(1:R⧸P):=by rw [Algebra.smul_def,mul_one];rfl
    have hz2:j₁ z=z•(1:B):=by rw [Algebra.smul_def,mul_one];rfl
    rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have q11:∀ z:B₂,toA₂ (f₂ z)=algebraMap B A₂ (j₂ z):=fun z=>by
    change (1:B) ⊗ₜ[B₂] (f₂ z)=(j₂ z) ⊗ₜ[B₂] (1:R⧸Q)
    have hz1:f₂ z=z•(1:R⧸Q):=by rw [Algebra.smul_def,mul_one];rfl
    have hz2:j₂ z=z•(1:B):=by rw [Algebra.smul_def,mul_one];rfl
    rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have q6:∀ z:B,q39 (algebraMap B A₁ z)=q34 (algebraMap B A₂ z):=fun z=>by
    change (algebraMap B A₁ z) ⊗ₜ[B] (1:A₂)=(1:A₁) ⊗ₜ[B] (algebraMap B A₂ z);have hz1:algebraMap B A₁ z=z•(1:A₁):=Algebra.algebraMap_eq_smul_one z;have hz2:algebraMap B A₂ z=z•(1:A₂):=Algebra.algebraMap_eq_smul_one z;rw [hz1,hz2,TensorProduct.tmul_smul,smul_tmul']
   have hφ₁_nilp:∀ x∈maximalIdeal R,∃ k : ℕ,φ₁ x ^ k=0:=fun x hx=>by
    have hx':Ideal.Quotient.mk P x∈((maximalIdeal B₁).map f₁).radical:=by
     rw [hrad₁,← mem_comap,q1];exact hx
    obtain ⟨k,hk⟩:=hx'
    refine ⟨k*t,?_⟩
    rw [pow_mul,← map_pow];have q5:(Ideal.Quotient.mk P x) ^ k∈(maximalIdeal B₁).map f₁ := hk
    have hJt:toA₁ ((Ideal.Quotient.mk P x) ^ k)∈(maximalIdeal B).map (algebraMap B A₁):=by
     have hle:((maximalIdeal B₁).map f₁).map toA₁ ≤ (maximalIdeal B).map (algebraMap B A₁):=by
      rw [Ideal.map_map,map_le_iff_le_comap];intro z hz;rw [mem_comap,RingHom.comp_apply,q8 z]
      exact mem_map_of_mem (algebraMap B A₁)
       (z23 (fun c hc=>z17 s' hc) r' hz)
     exact hle (mem_map_of_mem toA₁ q5)
    have q17:q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k)) ∈
      (maximalIdeal B).map (algebraMap B M):=by
     have hle:((maximalIdeal B).map (algebraMap B A₁)).map q39 ≤ (maximalIdeal B).map (algebraMap B M):=by
      rw [Ideal.map_map];exact le_of_eq rfl
     exact hle (mem_map_of_mem q39 hJt)
    have q37:(q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k))) ^ t∈Jt:=by
     have h1:(q39 (toA₁ ((Ideal.Quotient.mk P x) ^ k))) ^ t ∈
       ((maximalIdeal B).map (algebraMap B M)) ^ t:=Ideal.pow_mem_pow q17 t
     rwa [← Ideal.map_pow] at h1
    change (q41 (q39 (toA₁ (Ideal.Quotient.mk P (x ^ k))))) ^ t=0;rw [map_pow (Ideal.Quotient.mk P),← map_pow q41];exact Ideal.Quotient.eq_zero_iff_mem.mpr q37
   obtain ⟨Ψ,hΨ_C,hΨ_var⟩:=z33 φ₂ n
    (fun k => φ₁ (z14 Λ k))
    (fun k=>hφ₁_nilp (z14 Λ k) (z18 k))
   have hφ12_C:∀ c : Λ,φ₁ (z13 Λ n c) = φ₂ (z13 Λ n c):=fun c=>by
    have h1:toA₁ (Ideal.Quotient.mk P (z13 Λ n c))=algebraMap B A₁ (j₁ (z13 Λ r' c)):=by
     have hc:Ideal.Quotient.mk P (z13 Λ n c)=f₁ (z13 Λ r' c):=(hf₁_C c).symm;rw [hc,q8]
    have h2:toA₂ (Ideal.Quotient.mk Q (z13 Λ n c))=algebraMap B A₂ (j₂ (z13 Λ s' c)):=by
     have hc:Ideal.Quotient.mk Q (z13 Λ n c)=f₂ (z13 Λ s' c):=(hf₂_C c).symm;rw [hc,q11]
    have q42:j₁ (z13 Λ r' c)=j₂ (z13 Λ s' c):=z19 (z13 Λ s') r' c;dsimp only [φ₁,φ₂];simp only [RingHom.comp_apply,h1,h2,q42];rw [q6]
   have hΨ_i₁ : Ψ.comp i₁ = φ₁ := by
    refine z32 (Ψ.comp i₁) φ₁ ?_ ?_ ?_
    ·
     intro c;rw [RingHom.comp_apply,z19 (z13 Λ n) n c];change Ψ (z13 R n (z13 Λ n c)) = φ₁ (z13 Λ n c);rw [hΨ_C,hφ12_C]
    ·
     intro k;rw [RingHom.comp_apply,z20 (z13 Λ n) k];exact hΨ_var k
    ·
     intro k;rw [RingHom.comp_apply,z20 (z13 Λ n) k,hΨ_var k];exact hφ₁_nilp (z14 Λ k) (z18 k)
   have q28:I ≤ RingHom.ker Ψ := by
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro p hp;rw [mem_comap,RingHom.mem_ker];change (Ψ.comp i₁) p=0;rw [hΨ_i₁];dsimp only [φ₁];simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    ·
     rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.mem_ker];change Ψ (z13 R n q)=0;rw [hΨ_C];dsimp only [φ₂];simp [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
   let barΨ : A →+* Mt:=Ideal.Quotient.lift I Ψ q28
   have hbarΨ_mk:∀ x:T,barΨ (Ideal.Quotient.mk I x) = Ψ x:=fun x =>
    Ideal.Quotient.lift_mk I Ψ q28
   have hbarΨ_β : barΨ.comp β = q41.comp (algebraMap B M):=by
    have q20:(barΨ.comp β).comp j₂ = (q41.comp (algebraMap B M)).comp j₂ := by
     refine z32 _ _ ?_ ?_ ?_
     ·
      intro c;dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_C];change barΨ (Ideal.Quotient.mk I (i₂ (z13 Λ n c)))=q41 (algebraMap B M (j₂ (z13 Λ s' c)));rw [hbarΨ_mk];change Ψ (z13 R n (z13 Λ n c))=_;rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
      have h2:toA₂ (Ideal.Quotient.mk Q (z13 Λ n c))=algebraMap B A₂ (j₂ (z13 Λ s' c)):=by
       have hc:Ideal.Quotient.mk Q (z13 Λ n c)=f₂ (z13 Λ s' c):=(hf₂_C c).symm;rw [hc,q11]
      rw [h2,← q6];rfl
     ·
      intro j;dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_var];change barΨ (Ideal.Quotient.mk I (i₂ (v j)))=q41 (algebraMap B M (j₂ (z14 Λ j)));rw [hbarΨ_mk];change Ψ (z13 R n (v j))=q41 (algebraMap B M (j₂ (z14 Λ j)));rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
      have h2:toA₂ (Ideal.Quotient.mk Q (v j))=algebraMap B A₂ (j₂ (z14 Λ j)):=by
       rw [← hf₂_var j,q11]
      rw [h2,← q6];rfl
     ·
      intro j
      refine ⟨t,?_⟩
      have q40:((barΨ.comp β).comp j₂) (z14 Λ j)=q41 (algebraMap B M (j₂ (z14 Λ j))):=by
       dsimp only [j₂];simp only [RingHom.comp_apply,hβ_C,hβ₂_var];change barΨ (Ideal.Quotient.mk I (i₂ (v j)))=q41 (algebraMap B M (j₂ (z14 Λ j)));rw [hbarΨ_mk];change Ψ (z13 R n (v j))=q41 (algebraMap B M (j₂ (z14 Λ j)));rw [hΨ_C];dsimp only [φ₂];simp only [RingHom.comp_apply]
       have h2:toA₂ (Ideal.Quotient.mk Q (v j))=algebraMap B A₂ (j₂ (z14 Λ j)):=by
        rw [← hf₂_var j,q11]
       rw [h2,← q6];rfl
      rw [q40];exact q10 _ (z17 r' (z18 j))
    refine z32 (barΨ.comp β) (q41.comp (algebraMap B M))
     (fun c=>RingHom.congr_fun q20 c) ?_ ?_
    ·
     intro i;simp only [RingHom.comp_apply,hβ_var];change barΨ (Ideal.Quotient.mk I (i₁ (u i)))=q41 (algebraMap B M (z14 B₂ i));rw [hbarΨ_mk];change (Ψ.comp i₁) (u i)=q41 (algebraMap B M (z14 B₂ i));rw [hΨ_i₁];dsimp only [φ₁];simp only [RingHom.comp_apply]
     have h1:toA₁ (Ideal.Quotient.mk P (u i))=algebraMap B A₁ (z14 B₂ i):=by
      rw [← hf₁_var i,← z20 (z13 Λ s') i];exact q8 (z14 Λ i)
     rw [h1];rfl
    ·
     intro i
     refine ⟨t,?_⟩
     have q40:(barΨ.comp β) (z14 B₂ i)=q41 (algebraMap B M (z14 B₂ i)):=by
      simp only [RingHom.comp_apply,hβ_var];change barΨ (Ideal.Quotient.mk I (i₁ (u i)))=q41 (algebraMap B M (z14 B₂ i));rw [hbarΨ_mk];change (Ψ.comp i₁) (u i)=q41 (algebraMap B M (z14 B₂ i));rw [hΨ_i₁];dsimp only [φ₁];simp only [RingHom.comp_apply]
      have h1:toA₁ (Ideal.Quotient.mk P (u i))=algebraMap B A₁ (z14 B₂ i):=by
       rw [← hf₁_var i,← z20 (z13 Λ s') i];exact q8 (z14 Λ i)
      rw [h1];rfl
     rw [q40];exact q10 _ (z18 i)
   have h0:q41 (algebraMap B M b)=0:=by
    have:=RingHom.congr_fun hbarΨ_β b;simp only [RingHom.comp_apply,hb,map_zero] at this;exact this.symm
   rw [Ideal.Quotient.eq_zero_iff_mem] at h0
   have q22:(Jt:Set M)⊆(((maximalIdeal B ^ t•(⊤ : Submodule B M)) : Submodule B M) : Set M):=by
    intro m hm
    have hle:(Jt.restrictScalars B) ≤ maximalIdeal B ^ t•(⊤ : Submodule B M):=by
     intro x hx;have hx':x∈span (algebraMap B M '' ((maximalIdeal B ^ t:Ideal B) : Set B)):=hx
     refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _=>Submodule.add_mem _)
      (fun r y _ hy => ?_) hx'
     ·
      rintro _ ⟨a,ha,rfl⟩
      have : algebraMap B M a=a•(1:M):=by rw [Algebra.smul_def,mul_one]
      rw [this];exact Submodule.smul_mem_smul ha Submodule.mem_top
     ·
      refine Submodule.smul_induction_on hy ?_ ?_
      ·
       intro a ha z _
       have : r•(a•z)=a•(r*z):=by
        simp only [smul_eq_mul,Algebra.smul_def];ring
       rw [this];exact Submodule.smul_mem_smul ha Submodule.mem_top
      ·
       intro u v hu hv;rw [smul_add];exact Submodule.add_mem _ hu hv
    exact hle hm
   exact q22 h0
  have q38:=Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R:=B) (M:=M)
   (maximalIdeal B) (maximalIdeal.isMaximal B).ne_top
  rw [q38] at q7;have hbM:algebraMap B M b=0:=q7;let K:=FractionRing B;have q27:Injective (algebraMap B K):=IsFractionRing.injective B K
  have hKA₁_nt:Nontrivial (K ⊗[B] A₁):=by
   let e1:K ⊗[B] A₁ ≃ₗ[K] K ⊗[B₁] (R⧸P):=TensorProduct.AlgebraTensorModule.cancelBaseChange B₁ B K K (R⧸P)
   refine e1.toEquiv.nontrivial_congr.mpr ?_
   exact z42 hf₁_inj (q27.comp hj₁_inj)
  have hKA₂_nt:Nontrivial (K ⊗[B] A₂):=by
   let e2:K ⊗[B] A₂ ≃ₗ[K] K ⊗[B₂] (R⧸Q):=TensorProduct.AlgebraTensorModule.cancelBaseChange B₂ B K K (R⧸Q)
   refine e2.toEquiv.nontrivial_congr.mpr ?_
   exact z42 hf₂_inj (q27.comp hj₂_inj)
  have q26:Nontrivial (K ⊗[B] M):=by
   let eM:K ⊗[B] M ≃ₗ[K] (K ⊗[B] A₁) ⊗[K] (K ⊗[B] A₂):=TensorProduct.AlgebraTensorModule.distribBaseChange B K A₁ A₂
   exact eM.toEquiv.nontrivial_congr.mpr
    (z41 K (K ⊗[B] A₁) (K ⊗[B] A₂))
  by_contra hb0
  have q23:algebraMap B K b≠0:=fun h=>hb0 (q27 (by simpa using h))
  have h10:(1:K ⊗[B] M)=0:=by
   have q43:(algebraMap B K b)•(1:K ⊗[B] M)=0:=by
    change (algebraMap B K b)•((1:K) ⊗ₜ[B] (1:M))=0;rw [smul_tmul',smul_eq_mul,mul_one]
    have hbK:algebraMap B K b=b•(1:K):=by rw [Algebra.smul_def,mul_one]
    have hbM':b•(1:M)=0:=by rw [Algebra.smul_def,mul_one,hbM]
    rw [hbK,smul_tmul,hbM',tmul_zero]
   have q36:=congrArg (fun x=>(algebraMap B K b)⁻¹ • x) q43
   simp only [smul_smul,smul_zero,inv_mul_cancel₀ q23,one_smul] at q36;exact q36
  have : Subsingleton (K ⊗[B] M):=subsingleton_of_zero_eq_one h10.symm;exact not_subsingleton (K ⊗[B] M) this
 have : Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A;have q15:ringKrullDim A=ringKrullDim B:=z37 hβ_inj;rw [q15,z11 B₂ r',z11 Λ s']
lemma z45 {C R:Type} [CommRing C] [IsLocalRing C]
  [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] :
  ∀ {n : ℕ} (g₁ g₂ : z0 C n →+* R),(∀ c:C,g₁ (z13 C n c)=g₂ (z13 C n c))→(∀ i:Fin n,g₁ (z14 C i)=g₂ (z14 C i))→(∀ i:Fin n,g₁ (z14 C i)∈maximalIdeal R) → g₁ = g₂ := by
 intro n g₁ g₂ hC hvar hmem;ext x
 refine sub_eq_zero.mp (IsHausdorff.haus' (I:=maximalIdeal R) (M:=R) (g₁ x - g₂ x) fun t => ?_)
 rw [SModEq.zero,smul_eq_mul,mul_top,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero];let mk:R →+* R⧸maximalIdeal R ^ t:=Ideal.Quotient.mk _
 have heq:mk.comp g₁ = mk.comp g₂ := by
  refine z32 (mk.comp g₁) (mk.comp g₂)
   (fun c=>by simp [hC c])
   (fun i=>by simp [hvar i])
   (fun i=>⟨t,?_⟩)
  rw [RingHom.comp_apply,← map_pow,Ideal.Quotient.eq_zero_iff_mem];exact Ideal.pow_mem_pow (hmem i) t
 exact RingHom.congr_fun heq x
lemma z46 (D:Type) [CommRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D] (c:D) (hc:c∈maximalIdeal D) :
  ∃ e:PowerSeries D ≃+* PowerSeries D,(∀ d:D,e (PowerSeries.C d)=PowerSeries.C d)∧e PowerSeries.X=PowerSeries.X+PowerSeries.C c∧(∀ d:D,e.symm (PowerSeries.C d)=PowerSeries.C d)∧e.symm PowerSeries.X=PowerSeries.X - PowerSeries.C c:=by
 have q0:∀ d∈maximalIdeal D,(PowerSeries.C d:PowerSeries D)∈maximalIdeal (PowerSeries D):=by
  intro d hd;rw [z3,PowerSeries.constantCoeff_C];exact hd
 have hXc:(PowerSeries.X:PowerSeries D)+PowerSeries.C c∈maximalIdeal (PowerSeries D):=(maximalIdeal (PowerSeries D)).add_mem z4 (q0 c hc);have q1:(PowerSeries.X:PowerSeries D) - PowerSeries.C c∈maximalIdeal (PowerSeries D):=(maximalIdeal (PowerSeries D)).sub_mem z4 (q0 c hc);have : IsAdicComplete (maximalIdeal (PowerSeries D)) (PowerSeries D):=z9
 obtain ⟨φ,hφ_C,hφ_X,_⟩:=z12 PowerSeries.C q0 hXc;obtain ⟨ψ,hψ_C,hψ_X,_⟩:=z12 PowerSeries.C q0 q1
 have hψφ : ψ.comp φ = RingHom.id (PowerSeries D):=by
  refine z45 (C:=D) (n:=1) (ψ.comp φ) (RingHom.id _)
   (fun d=>by
    change ψ (φ (PowerSeries.C d))=PowerSeries.C d
    rw [hφ_C,hψ_C])
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change ψ (φ PowerSeries.X)=PowerSeries.X;rw [hφ_X,map_add,hψ_X,hψ_C]
    ring)
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change ψ (φ PowerSeries.X)∈maximalIdeal (PowerSeries D);rw [hφ_X,map_add,hψ_X,hψ_C]
    have : PowerSeries.X - PowerSeries.C c+PowerSeries.C c=(PowerSeries.X:PowerSeries D):=by
     ring
    rw [this]
    exact z4)
 have hφψ : φ.comp ψ = RingHom.id (PowerSeries D):=by
  refine z45 (C:=D) (n:=1) (φ.comp ψ) (RingHom.id _)
   (fun d=>by
    change φ (ψ (PowerSeries.C d))=PowerSeries.C d
    rw [hψ_C,hφ_C])
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change φ (ψ PowerSeries.X)=PowerSeries.X;rw [hψ_X,map_sub,hφ_X,hφ_C]
    ring)
   (fun i=>by
    have hi:i=Fin.last 0:=Subsingleton.elim _ _;subst hi;change φ (ψ PowerSeries.X)∈maximalIdeal (PowerSeries D);rw [hψ_X,map_sub,hφ_X,hφ_C]
    have : PowerSeries.X+PowerSeries.C c - PowerSeries.C c=(PowerSeries.X:PowerSeries D):=by
     ring
    rw [this]
    exact z4)
 let e:PowerSeries D ≃+* PowerSeries D :=
  {
   toFun := φ
   invFun := ψ
   left_inv:=RingHom.congr_fun hψφ
   right_inv:=RingHom.congr_fun hφψ
   map_mul' := φ.map_mul
   map_add' := φ.map_add }
 exact ⟨e,hφ_C,hφ_X,hψ_C,hψ_X⟩
lemma z47 (D:Type) [CommRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D] :
  ∀ (n : ℕ) (cs:Fin n→D),(∀ i,cs i∈maximalIdeal D) →
   ∃ e:z0 D n ≃+* z0 D n,(∀ d:D,e (z13 D n d)=z13 D n d)∧(∀ i:Fin n,e (z14 D i)=z14 D i+z13 D n (cs i))∧(∀ d:D,e.symm (z13 D n d)=z13 D n d)∧(∀ i:Fin n,e.symm (z14 D i)=z14 D i - z13 D n (cs i)):=by
 intro n
 induction n with
 | zero =>
  intro cs _
  exact ⟨RingEquiv.refl D,fun _=>rfl,fun i=>Fin.elim0 i,fun _=>rfl,fun i=>Fin.elim0 i⟩
 | succ n ih =>
  intro cs hcs
  obtain ⟨e0,he0_C,he0_var,he0_symm_C,he0_symm_var⟩:=ih (fun j=>cs j.castSucc) (fun j=>hcs j.castSucc)
  let q2:PowerSeries (z0 D n) ≃+* PowerSeries (z0 D n) :=
   {
    toFun:=PowerSeries.map e0.toRingHom
    invFun:=PowerSeries.map e0.symm.toRingHom
    left_inv:=fun f=>by ext k;simp [PowerSeries.coeff_map]
    right_inv:=fun f=>by ext k;simp [PowerSeries.coeff_map]
    map_mul':=(PowerSeries.map e0.toRingHom).map_mul
    map_add':=(PowerSeries.map e0.toRingHom).map_add }
  have q1:∀ f,q2 f=PowerSeries.map e0.toRingHom f:=fun _=>rfl
  have q0:∀ f,q2.symm f=PowerSeries.map e0.symm.toRingHom f:=fun _=>rfl
  obtain ⟨eShift,heS_C,heS_X,heS_symm_C,heS_symm_X⟩ :=
   z46 (z0 D n) (z13 D n (cs (Fin.last n)))
    (z17 n (hcs (Fin.last n)))
  let e:z0 D (n+1) ≃+* z0 D (n+1):=q2.trans eShift
  refine ⟨e,?_,?_,?_,?_⟩
  ·
   intro d;simp only [e,z13,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_C];change eShift (PowerSeries.C (e0 (z13 D n d)))=PowerSeries.C (z13 D n d);rw [he0_C,heS_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   · simp only [e,z14,z13,Fin.lastCases_last,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_X,heS_X]
   ·
    intro j;simp only [e,z14,z13,Fin.lastCases_castSucc,RingEquiv.trans_apply,RingHom.comp_apply,q1,PowerSeries.map_C];change eShift (PowerSeries.C (e0 (z14 D j)))=PowerSeries.C (z14 D j)+PowerSeries.C (z13 D n (cs j.castSucc));rw [he0_var,heS_C,map_add]
  ·
   intro d;simp only [e,z13,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_C,q0,PowerSeries.map_C];change PowerSeries.C (e0.symm (z13 D n d))=PowerSeries.C (z13 D n d);rw [he0_symm_C]
  ·
   intro i
   refine Fin.lastCases ?_ ?_ i
   ·
    simp only [e,z14,z13,Fin.lastCases_last,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_X,map_sub,q0,PowerSeries.map_X,PowerSeries.map_C];change PowerSeries.X - PowerSeries.C (e0.symm (z13 D n (cs (Fin.last n))))=PowerSeries.X - PowerSeries.C (z13 D n (cs (Fin.last n)));rw [he0_symm_C]
   ·
    intro j;simp only [e,z14,z13,Fin.lastCases_castSucc,RingEquiv.symm_trans_apply,RingHom.comp_apply,heS_symm_C,q0,PowerSeries.map_C];change PowerSeries.C (e0.symm (z14 D j))=PowerSeries.C (z14 D j) - PowerSeries.C (z13 D n (cs j.castSucc));rw [he0_symm_var,map_sub]
noncomputable def z48 (D:Type) [CommRing D] :
  ∀ n : ℕ,z0 D n →+* D
 | 0=>RingHom.id D
 | n+1=>(z48 D n).comp PowerSeries.constantCoeff
lemma z49 (D:Type) [CommRing D] :
  ∀ (n : ℕ) (d:D),z48 D n (z13 D n d)=d
 | 0,_=>rfl
 | n+1,d=>by
  change z48 D n (PowerSeries.constantCoeff (PowerSeries.C (z13 D n d)))=d;rw [PowerSeries.constantCoeff_C,z49 D n d]
lemma z50 (D:Type) [CommRing D] :
  ∀ {n : ℕ} (i:Fin n),z48 D n (z14 D i)=0
 | 0,i=>Fin.elim0 i
 | n+1,i=>by
  refine Fin.lastCases ?_ ?_ i
  · simp only [z48,z14,Fin.lastCases_last,RingHom.comp_apply,PowerSeries.constantCoeff_X,map_zero]
  ·
   intro j;simp only [z48,z14,Fin.lastCases_castSucc,RingHom.comp_apply,PowerSeries.constantCoeff_C,z50 D j]
lemma z51 (D:Type) [CommRing D] :
  ∀ n : ℕ,RingHom.ker (z48 D n)=span (Set.range (z14 D (n:=n)))
 | 0=>by
  ext x;simp [z48,RingHom.mem_ker,Set.range_eq_empty]
 | n+1=>by
  refine le_antisymm ?_ ?_
  ·
   intro f hf;rw [RingHom.mem_ker] at hf;have hf0:PowerSeries.constantCoeff f∈RingHom.ker (z48 D n):=hf;rw [z51 D n] at hf0
   have q0:PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span (Set.range (z14 D (n:=n+1))):=by
    have h1:=mem_map_of_mem PowerSeries.C hf0
    have hle:(span (Set.range (z14 D (n:=n)))).map PowerSeries.C ≤ span (Set.range (z14 D (n:=n+1))):=by
     rw [map_span,span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [z14]⟩
    exact hle h1
   have q2:f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
     span {(PowerSeries.X:PowerSeries (z0 D n))}:=by
    have h1:=z6 1
     (f - PowerSeries.C (PowerSeries.constantCoeff f)) (fun i hi=>by
      have hi0:i=0:=by omega
      subst hi0;simp)
    simpa using h1
   have q1:span {(PowerSeries.X:PowerSeries (z0 D n))} ≤ span (Set.range (z14 D (n:=n+1))):=(span_singleton_le_iff_mem _).mpr (subset_span ⟨Fin.last n,by simp [z14]⟩);have q3:=Ideal.add_mem _ q0 (q1 q2);simpa using q3
  ·
   rw [span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe,RingHom.mem_ker];exact z50 D i
lemma z52 {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) :
  let R:=z0 Λ n;let T:=z0 R n;let i₁ : R →+* T:=z15 (z13 Λ n) n;let i₂ : R →+* T:=z13 R n
  let Δ : Ideal T:=span (Set.range (fun k:Fin n=>z14 R k - i₂ (z14 Λ k)))
  ∃ μ : T →+* R,μ.comp i₁ = RingHom.id R ∧ μ.comp i₂ = RingHom.id R∧Surjective μ ∧ RingHom.ker μ = Δ := by
 intro R T i₁ i₂ Δ
 obtain ⟨eShift,heS_C,heS_var,heS_symm_C,heS_symm_var⟩:=z47 R n (z14 Λ) (fun k=>z18 k)
 let μ : T →+* R:=(z48 R n).comp eShift.toRingHom
 have hμ_i₂ : μ.comp i₂ = RingHom.id R:=by
  ext r;simp only [μ,i₂,RingHom.comp_apply,RingHom.id_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_C,z49]
 have hμ_var:∀ k:Fin n,μ (z14 R k)=z14 Λ k:=fun k=>by
  simp only [μ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_var,map_add,z50,z49,zero_add]
 have hμ_i₁ : μ.comp i₁ = RingHom.id R:=by
  refine z45 (C := Λ) (R:=R) (μ.comp i₁) (RingHom.id R) ?_ ?_ ?_
  ·
   intro c;rw [RingHom.comp_apply,RingHom.id_apply,z19 (z13 Λ n) n c];exact RingHom.congr_fun hμ_i₂ (z13 Λ n c)
  ·
   intro k;rw [RingHom.comp_apply,RingHom.id_apply,z20 (z13 Λ n) k];exact hμ_var k
  ·
   intro k;rw [RingHom.comp_apply,z20 (z13 Λ n) k,hμ_var k];exact z18 k
 have hμ_surj:Surjective μ := fun r=>⟨i₂ r,RingHom.congr_fun hμ_i₂ r⟩
 have hμ_ker:RingHom.ker μ = Δ := by
  refine le_antisymm ?_ ?_
  ·
   intro t ht;rw [RingHom.mem_ker] at ht;have h1:eShift t∈RingHom.ker (z48 R n):=ht;rw [z51 R n] at h1
   have h2:eShift.symm (eShift t) ∈
     (span (Set.range (z14 R (n:=n)))).map eShift.symm.toRingHom :=
    mem_map_of_mem eShift.symm.toRingHom h1
   rw [eShift.symm_apply_apply,map_span] at h2
   refine (span_le.mpr ?_) h2
   rintro _ ⟨_,⟨k,rfl⟩,rfl⟩;simp only [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,heS_symm_var];exact subset_span ⟨k,rfl⟩
  ·
   rw [span_le];rintro _ ⟨k,rfl⟩;rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,hμ_var k];have h2 : μ (i₂ (z14 Λ k))=z14 Λ k:=RingHom.congr_fun hμ_i₂ (z14 Λ k);rw [h2,sub_self]
 exact ⟨μ,hμ_i₁,hμ_i₂,hμ_surj,hμ_ker⟩
lemma z53 {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ]
    (n : ℕ) (P Q:Ideal (z0 Λ n)) [P.IsPrime] [Q.IsPrime]
    (hPQ:(P⊔Q).radical=maximalIdeal (z0 Λ n)) :
    let R:=z0 Λ n;let T:=z0 R n;let i₁ : R →+* T:=z15 (z13 Λ n) n;let i₂ : R →+* T:=z13 R n
    ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) ≤ (n:WithBot ℕ∞):=by
  intro R T i₁ i₂;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂
  have q3:I ≤ maximalIdeal T:=by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro x hx
      exact z23 (fun c hc=>z17 n hc) n
        (le_maximalIdeal ‹P.IsPrime›.ne_top hx)
    · rw [map_le_iff_le_comap]
      intro x hx;exact z17 n (le_maximalIdeal ‹Q.IsPrime›.ne_top hx)
  have q2:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q3;let A:=T⧸I;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q2;have : IsLocalRing A:=z36 I;obtain ⟨μ,hμ_i₁,hμ_i₂,hμ_surj,hμ_ker⟩:=z52 (Λ := Λ) n
  let Δ : Ideal T:=span (Set.range (fun k:Fin n=>z14 R k - i₂ (z14 Λ k)))
  let g:T →+* R⧸(P⊔Q):=(Ideal.Quotient.mk (P⊔Q)).comp μ;have q9:Surjective g:=Ideal.Quotient.mk_surjective.comp hμ_surj
  have q14:RingHom.ker g=I ⊔ Δ := by
    refine le_antisymm ?_ ?_
    · intro t ht
      rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem] at ht;obtain ⟨p,hp,q,hq,hpq⟩:=Submodule.mem_sup.mp ht
      have q19:t - (i₁ p+i₂ q)∈RingHom.ker μ := by
        rw [RingHom.mem_ker,map_sub,map_add];have hp' : μ (i₁ p)=p:=RingHom.congr_fun hμ_i₁ p;have hq' : μ (i₂ q)=q:=RingHom.congr_fun hμ_i₂ q;rw [hp',hq',hpq,sub_self]
      rw [hμ_ker] at q19
      have q12:i₁ p+i₂ q∈I :=
        Ideal.add_mem _ (mem_sup_left (mem_map_of_mem i₁ hp))
          (mem_sup_right (mem_map_of_mem i₂ hq))
      have q22:=Ideal.add_mem _ (mem_sup_left q12) (mem_sup_right q19);simpa using q22
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [map_le_iff_le_comap]
        intro p hp;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply];have hp' : μ (i₁ p)=p:=RingHom.congr_fun hμ_i₁ p;rw [hp',Ideal.Quotient.eq_zero_iff_mem];exact mem_sup_left hp
      · rw [map_le_iff_le_comap]
        intro q hq;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply];have hq' : μ (i₂ q)=q:=RingHom.congr_fun hμ_i₂ q;rw [hq',Ideal.Quotient.eq_zero_iff_mem];exact mem_sup_right hq
      · have hΔ_eq : Δ = RingHom.ker μ := hμ_ker.symm
        rw [hΔ_eq];intro t ht;rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
  classical
  let S:Finset A:=Finset.univ.image (fun k:Fin n =>
    Ideal.Quotient.mk I (z14 R k - i₂ (z14 Λ k)))
  have q13:(S:Set A)⊆Ring.jacobson A:=by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal];intro a ha;rw [Finset.mem_coe,Finset.mem_image] at ha;obtain ⟨k,_,rfl⟩:=ha;have q0:(maximalIdeal A).comap (Ideal.Quotient.mk I)=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);rw [SetLike.mem_coe,← mem_comap,q0]
    exact (maximalIdeal T).sub_mem (z18 k)
      (z17 n (z18 k))
  have q10:span (S:Set A) = Δ.map (Ideal.Quotient.mk I):=by
    rw [map_span];congr 1;ext a;simp [S]
  have q20:S.card ≤ n:=by
    calc S.card ≤ (Finset.univ:Finset (Fin n)).card:=Finset.card_image_le
      _=n:=Fintype.card_fin n
  have q1:(A⧸span (S:Set A)) ≃+* (R⧸(P⊔Q)):=by
    have q15:∀ a∈I,g a=0:=fun a ha =>
      RingHom.mem_ker.mp ((q14▸le_sup_left:I ≤ RingHom.ker g) ha)
    let gA:A →+* R⧸(P⊔Q):=Ideal.Quotient.lift I g q15
    have q6:Surjective gA:=fun y=>by
      obtain ⟨t,rfl⟩:=q9 y;exact ⟨Ideal.Quotient.mk I t,rfl⟩
    have q8:RingHom.ker gA=span (S:Set A):=by
      rw [q10];ext a;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;rw [RingHom.mem_ker];dsimp only [gA];rw [Ideal.Quotient.lift_mk,← RingHom.mem_ker,q14,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective];constructor
      · intro ht
        obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp ht
        refine ⟨v,hv,?_⟩
        symm
        rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
        have : t - v=u:=by rw [← huv];ring
        rw [this];exact hu
      · rintro ⟨v,hv,hvt⟩
        have q21:t - v∈I:=by
          rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hvt,sub_self]
        have q22:=Ideal.add_mem _ (mem_sup_left q21) (mem_sup_right hv);simpa using q22
    exact (Ideal.quotEquivOfEq q8.symm).trans (RingHom.quotientKerEquivOfSurjective q6)
  have q7:ringKrullDim (R⧸(P⊔Q))=0:=by
    have q11:P⊔Q ≠ ⊤ := by
      intro q23
      have h1:(P⊔Q).radical = ⊤ := by rw [q23,Ideal.radical_top]
      rw [hPQ] at h1;exact (maximalIdeal.isMaximal R).ne_top h1
    have : Nontrivial (R⧸(P⊔Q)):=Ideal.Quotient.nontrivial_iff.mpr q11
    have q24:ringKrullDim (R⧸(P⊔Q)) ≤ 0:=by
      rw [ringKrullDim_quotient,Order.krullDim]
      refine iSup_le fun c => ?_
      by_cases hlen:c.length=0
      · simp [hlen]
      · exfalso
        have q17:(c 0).1.asIdeal < (c ⟨1,by omega⟩).1.asIdeal:=c.strictMono (by simp [Fin.lt_def]);have q4:(c 0).1.asIdeal ≤ maximalIdeal R:=le_maximalIdeal (c 0).1.isPrime.ne_top
        have q5:maximalIdeal R ≤ (c 0).1.asIdeal:=by
          rw [← hPQ,← (c 0).1.isPrime.radical];exact Ideal.radical_mono (c 0).2
        have q18:(c 0).1.asIdeal=maximalIdeal R:=le_antisymm q4 q5;have q16:(c ⟨1,by omega⟩).1.asIdeal ≤ maximalIdeal R:=le_maximalIdeal (c ⟨1,by omega⟩).1.isPrime.ne_top;rw [q18] at q17;exact not_lt_of_ge q16 q17
    exact le_antisymm q24 (ringKrullDim_nonneg_of_nontrivial (R:=R⧸(P⊔Q)))
  have hle:=ringKrullDim_le_ringKrullDim_quotient_add_card S q13;rw [ringKrullDim_eq_of_ringEquiv q1,q7,zero_add] at hle;exact hle.trans (Nat.cast_le.mpr q20)
lemma z54 {k:Type} [Field k] (n : ℕ)
  (P Q:Ideal (z0 k n)) [P.IsPrime] [Q.IsPrime]
  (hPQ:(P⊔Q).radical=maximalIdeal (z0 k n)) :
  let R:=z0 k n;let T:=z0 R n;let i₁ : R →+* T:=z15 (z13 k n) n;let i₂ : R →+* T:=z13 R n
  ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤ ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)) ∧
  ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤ ringKrullDim R:=by
 intro R T i₁ i₂;have : IsLocalRing (R⧸P):=z36 P;have : IsLocalRing (R⧸Q):=z36 Q
 obtain ⟨r,hr⟩ :=
  ringKrullDim_quotient_eq_natCast
   P ‹P.IsPrime›.ne_top
 obtain ⟨s,hs⟩ :=
  ringKrullDim_quotient_eq_natCast
   Q ‹Q.IsPrime›.ne_top
 obtain ⟨u',hu'_mem,hu'_rad⟩:=z39 r (R⧸P) hr;obtain ⟨v',hv'_mem,hv'_rad⟩:=z39 s (R⧸Q) hs
 let u:Fin r→R:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose
 have q18:∀ i,Ideal.Quotient.mk P (u i)=u' i:=fun i=>(Ideal.Quotient.mk_surjective (u' i)).choose_spec
 let v:Fin s→R:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose
 have q17:∀ j,Ideal.Quotient.mk Q (v j)=v' j:=fun j=>(Ideal.Quotient.mk_surjective (v' j)).choose_spec
 have q0:(maximalIdeal (R⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective);have q1:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
 have q13:∀ i,u i∈maximalIdeal R:=fun i=>by
  rw [← q0,mem_comap,q18 i];exact hu'_mem i
 have q8:∀ j,v j∈maximalIdeal R:=fun j=>by
  rw [← q1,mem_comap,q17 j];exact hv'_mem j
 have q2:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R) (w':Fin m→R⧸J)
   (_:IsLocalRing (R⧸J)),
   (∀ i,Ideal.Quotient.mk J (w i)=w' i) →
   (∀ i,w i∈maximalIdeal R) →
   (span (Set.range w')).radical=maximalIdeal (R⧸J) →
   ((maximalIdeal k).map (z13 k n)⊔span (Set.range w)⊔J).radical=maximalIdeal R:=by
  intro J _ m w w' _ hw_eq hw_mem hw'_rad;have q15:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  refine le_antisymm ?_ ?_
  ·
   rw [← (maximalIdeal.isMaximal R).isPrime.radical]
   refine Ideal.radical_mono (sup_le (sup_le ?_ ?_) (le_maximalIdeal ‹J.IsPrime›.ne_top))
   · rw [map_le_iff_le_comap];intro c hc;exact z17 n hc
   · rw [span_le];rintro _ ⟨i,rfl⟩;exact hw_mem i
  ·
   intro x hx
   have hx':Ideal.Quotient.mk J x∈(span (Set.range w')).radical:=by
    rw [hw'_rad,← mem_comap,q15];exact hx
   obtain ⟨t,ht⟩:=hx';rw [← map_pow] at ht
   have q23:span (Set.range w')=(span (Set.range w)).map (Ideal.Quotient.mk J):=by
    rw [map_span];congr 1;ext y;simp [hw_eq]
   rw [q23,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at ht;obtain ⟨y,hy_span,hy_eq⟩:=ht
   have q20:x ^ t - y∈J:=by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,hy_eq,sub_self]
   refine ⟨t,?_⟩
   have q21:y+(x ^ t - y)∈(maximalIdeal k).map (z13 k n)⊔span (Set.range w)⊔J :=
    Ideal.add_mem _ (mem_sup_left (mem_sup_right hy_span))
     (mem_sup_right q20)
   simpa using q21
 have q9:=q2 u u' inferInstance q18 q13 hu'_rad;have q11:=q2 v v' inferInstance q17 q8 hv'_rad
 have q4:∀ {J:Ideal R} [J.IsPrime] {m : ℕ} (w:Fin m→R)
   (_:IsLocalRing (R⧸J)),
   ringKrullDim (R⧸J)=(m:WithBot ℕ∞) →
   ((maximalIdeal k).map (z13 k n)⊔span (Set.range w)⊔J).radical=maximalIdeal R →
   ∀ f:z0 k m →+* R⧸J,(∀ c,f (z13 k m c)=Ideal.Quotient.mk J (z13 k n c))→(∀ i,f (z14 k i)=Ideal.Quotient.mk J (w i))→Injective f:=by
  intro J _ m w _ hdimJ hw_rad f hfC hfvar;have q15:(maximalIdeal (R⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have q14:∀ x∈maximalIdeal (z0 k m),f x∈maximalIdeal (R⧸J):=by
   intro x hx;have q6:(maximalIdeal (R⧸J)).comap f ≠ ⊤ := (Ideal.comap_isPrime f (maximalIdeal (R⧸J))).ne_top;have hle:(maximalIdeal (R⧸J)).comap f ≤ maximalIdeal (z0 k m):=le_maximalIdeal q6;rw [z34 m] at hx
   have q16:(maximalIdeal k).map (z13 k m)⊔span (Set.range (z14 k (n:=m))) ≤ (maximalIdeal (R⧸J)).comap f:=by
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,hfC,← mem_comap,q15];exact z17 n hc
    ·
     rw [span_le];rintro _ ⟨i,rfl⟩;rw [SetLike.mem_coe,mem_comap,hfvar]
     have hwi:w i∈maximalIdeal R:=by
      rw [← hw_rad];exact Ideal.le_radical (mem_sup_left (mem_sup_right (subset_span ⟨i,rfl⟩)))
     rw [← mem_comap,q15];exact hwi
   exact q16 hx
  have q12:Surjective ((residue (R⧸J)).comp f):=by
   intro y;obtain ⟨r,rfl⟩:=residue_surjective y;obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective r;obtain ⟨c,hc⟩:=z35 n (residue R x)
   refine ⟨z13 k m c,?_⟩
   rw [RingHom.comp_apply,hfC]
   symm
   rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← map_sub,← mem_comap,q15,← residue_eq_zero_iff,map_sub];change residue R x - ((residue R).comp (z13 k n)) c=0;rw [hc,sub_self]
  have q10:((maximalIdeal (z0 k m)).map f).radical=maximalIdeal (R⧸J):=by
   refine le_antisymm ?_ ?_
   ·
    rw [← (maximalIdeal.isMaximal (R⧸J)).isPrime.radical];exact Ideal.radical_mono (map_le_iff_le_comap.mpr q14)
   ·
    intro x hx;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x;have hy:y∈maximalIdeal R:=q15▸hx;rw [← hw_rad] at hy;obtain ⟨t,ht⟩:=hy
    refine ⟨t,?_⟩
    rw [← map_pow]
    have hle:((maximalIdeal k).map (z13 k n)⊔span (Set.range w)⊔J).map
      (Ideal.Quotient.mk J) ≤ (maximalIdeal (z0 k m)).map f:=by
     rw [Ideal.map_sup,Ideal.map_sup]
     refine sup_le (sup_le ?_ ?_) ?_
     ·
      rw [map_le_iff_le_comap,map_le_iff_le_comap];intro c hc;rw [mem_comap,mem_comap,← hfC c];exact mem_map_of_mem f (z17 m hc)
     ·
      rw [map_span,span_le];rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;rw [← hfvar i];exact mem_map_of_mem f (z18 i)
     ·
      rw [map_le_iff_le_comap];intro a ha;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr ha];exact Ideal.zero_mem _
    exact hle (mem_map_of_mem (Ideal.Quotient.mk J) ht)
  let _:Algebra (z0 k m) (R⧸J):=f.toAlgebra;have : Module.Finite (z0 k m) (R⧸J):=z40 q14 q12 q10;rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hker_ne
  have q5:RingHom.ker f ≠ ⊤ := by
   intro q22;have h1:(1:z0 k m)∈RingHom.ker f:=q22▸Submodule.mem_top;rw [RingHom.mem_ker,map_one] at h1;exact one_ne_zero h1
  let q24:(z0 k m⧸RingHom.ker f) →+* R⧸J:=Ideal.Quotient.lift (RingHom.ker f) f (fun _ h=>h)
  have q3:Injective q24:=RingHom.kerLift_injective f;let _:Algebra (z0 k m⧸RingHom.ker f) (R⧸J):=q24.toAlgebra
  have : Module.Finite (z0 k m⧸RingHom.ker f) (R⧸J):=by
   obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=z0 k m) (M:=R⧸J)
   refine ⟨⟨S,eq_top_iff.mpr fun x _ => ?_⟩⟩
   have hx:x∈Submodule.span (z0 k m) (S:Set (R⧸J)):=hS▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hx ⊢;obtain ⟨c,hc,rfl⟩:=hx
   refine ⟨fun s=>Ideal.Quotient.mk (RingHom.ker f) (c s),fun s hs => ?_,?_⟩
   · exact hc (fun h0=>hs (by simp [h0]))
   ·
    refine Finset.sum_congr rfl fun s _ => ?_
    rfl
  have : Algebra.IsIntegral (z0 k m⧸RingHom.ker f) (R⧸J):=Algebra.IsIntegral.of_finite _ _;have q7:=z37 q3;have hlt:=z38 hker_ne q5;rw [← q7,hdimJ,z11 k m,ringKrullDim_eq_zero_of_field k,zero_add] at hlt;exact lt_irrefl _ hlt
 have hge:=z44 (Λ := k) n P Q r s u q13 v q8 q9 q11
  (q4 u inferInstance hr q9) (q4 v inferInstance hs q11)
 have hle:=z53 (Λ := k) n P Q hPQ;rw [ringKrullDim_eq_zero_of_field k,zero_add] at hge
 have hge':ringKrullDim (R⧸P)+ringKrullDim (R⧸Q) ≤
   ringKrullDim (T⧸(P.map i₁ ⊔ Q.map i₂)):=by
  rw [hr,hs,add_comm];exact hge
 have q19:ringKrullDim R=(n:WithBot ℕ∞):=by
  rw [z11 k n,ringKrullDim_eq_zero_of_field k,zero_add]
 exact ⟨hge',hge'.trans (hle.trans_eq q19.symm)⟩
end DimensionInequality
section TorAndFlatness
noncomputable abbrev z56 (R:Type) [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (i : ℕ) : ModuleCat.{0} R :=
 ((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).obj (ModuleCat.of R N)
noncomputable def z57 {R:Type} [CommRing R]
  (M:Type) [AddCommGroup M] [Module R M]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (i : ℕ) :
  z56 R M A i →ₗ[R] z56 R M B i :=
 (((Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).map (ModuleCat.ofHom f)).hom
noncomputable def z58 {R:Type} [CommRing R]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type) [AddCommGroup N] [Module R N] (i : ℕ) :
  z56 R A N i →ₗ[R] z56 R B N i :=
 (((Tor (ModuleCat.{0} R) i).map (ModuleCat.ofHom f)).app (ModuleCat.of R N)).hom
noncomputable def z59 (R:Type) [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
  z56 R M N 0 ≃ₗ[R] (M ⊗[R] N) :=
 (((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M)).leftDerivedZeroIsoSelf.app
  (ModuleCat.of R N)).toLinearEquiv
lemma z60 {R:Type} [CommRing R]
  (M:Type) [AddCommGroup M] [Module R M]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (x:z56 R M A 0) :
  z59 R M B (z57 M f 0 x)=LinearMap.lTensor M f (z59 R M A x):=by
 have q0:=(((tensoringLeft (ModuleCat.{0} R)).obj
  (ModuleCat.of R M)).leftDerivedZeroIsoSelf.hom.naturality (ModuleCat.ofHom f))
 exact congrArg (fun φ : z56 R M A 0 ⟶ ModuleCat.of R (M ⊗[R] B) => φ.hom x) q0
lemma z61 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Projective R N] (i : ℕ) :
  Subsingleton (z56 R M N (i+1)) :=
 ModuleCat.isZero_iff_subsingleton.mp
  (isZero_Tor_succ_of_projective (ModuleCat.{0} R) (ModuleCat.of R M) (ModuleCat.of R N) i)
noncomputable def z62 {R:Type} [CommRing R]
  (B:Type) [AddCommGroup B] [Module R B]
  (K:ChainComplex (ModuleCat.{0} R) ℕ)
  (q5:∀ n,Module.Projective R (K.X n))
  (ε : (K.X 0) →ₗ[R] B)
  (hε_surj:Surjective ε)
  (hε_comp:∀ x:K.X 1,ε ((K.d 1 0).hom x)=0)
  (hε_exact:∀ x:K.X 0,ε x=0→∃ y:K.X 1,(K.d 1 0).hom y=x)
  (q4:∀ n : ℕ,∀ x:K.X (n+1),(K.d (n+1) n).hom x=0→∃ y:K.X (n+2),(K.d (n+2) (n+1)).hom y=x) :
  ProjectiveResolution (ModuleCat.of R B):=by
 let π : K ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B) :=
  (ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
   ⟨ModuleCat.ofHom ε,by ext x;exact hε_comp x⟩
 have hπ0:(π.f 0).hom = ε := by
  change ((ChainComplex.toSingle₀Equiv K (ModuleCat.of R B)).symm
   ⟨ModuleCat.ofHom ε,_⟩ |>.f 0).hom = ε
  rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero];rfl
 have hq:QuasiIso π := by
  rw [quasiIso_iff];intro n
  cases n with
  | zero =>
   rw [quasiIsoAt_iff_isIso_homologyMap];have q8:(K.sc 0).g=0:=K.shape 0 _ (by simp);have q6:(((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).g=0:=((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).shape 0 _ (by simp);have _:IsIso (K.homologyι 0):=ShortComplex.isIso_homologyι (K.sc 0) q8
   have _:IsIso (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0):=ShortComplex.isIso_homologyι _ q6
   have q7:(HomologicalComplex.homologyMap π 0 ≫
     ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0) =
     (K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0) :=
    HomologicalComplex.homologyι_naturality π 0
   have q2:Bijective (HomologicalComplex.opcyclesMap π 0).hom:=by
    constructor
    ·
     intro u v huv;have q3:Surjective (K.pOpcycles 0):=(ModuleCat.epi_iff_surjective (K.pOpcycles 0)).mp inferInstance;obtain ⟨x,rfl⟩:=q3 u;obtain ⟨y,rfl⟩:=q3 v
     have q10:HomologicalComplex.opcyclesMap π 0 (K.pOpcycles 0 (x - y))=0:=by
      change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y))=0;rw [map_sub,map_sub,huv,sub_self]
     have q11:(HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom (x - y)) =
       (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
        ((π.f 0).hom (x - y)) :=
      congrArg (fun φ : K.X 0 ⟶
       ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
        φ.hom (x - y))
       (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
     rw [q11] at q10;have q13:=(ShortComplex.moduleCat_pOpcycles_eq_zero_iff _ _).mp q10
     have q9:(((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f=0:=by
      simp [HomologicalComplex.sc];rfl
     obtain ⟨w,hw⟩:=q13
     have hε0 : ε (x - y)=0:=by
      rw [← hπ0]
      have hw0:((((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).sc 0).f).hom w=0:=by
       rw [q9];rfl
      exact hw.symm.trans hw0
     obtain ⟨z,hz⟩:=hε_exact (x - y) hε0
     have h0:(K.pOpcycles 0).hom (x - y)=0:=by
      rw [← hz]
      exact congrArg (fun φ : K.X 1 ⟶ K.opcycles 0 => φ.hom z) (K.d_pOpcycles 1 0)
     rw [map_sub] at h0;exact sub_eq_zero.mp h0
    ·
     intro w
     have q0:Surjective
       (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0) :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
     obtain ⟨b,rfl⟩:=q0 w;obtain ⟨x,hx⟩:=hε_surj b
     refine ⟨K.pOpcycles 0 x,?_⟩
     have q11:(HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x) =
       (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom
        ((π.f 0).hom x) :=
      congrArg (fun φ : K.X 0 ⟶
       ((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).opcycles 0 =>
        φ.hom x)
       (ShortComplex.p_opcyclesMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map π))
     change (HomologicalComplex.opcyclesMap π 0).hom ((K.pOpcycles 0).hom x)=_;rw [q11]
     have hxb:(π.f 0).hom x=b:=by
      have h1:(π.f 0).hom x = ε x:=LinearMap.congr_fun hπ0 x;exact h1.trans hx
     exact congrArg
      (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).pOpcycles 0).hom hxb
   have q1:IsIso (HomologicalComplex.opcyclesMap π 0) :=
    ⟨ModuleCat.ofHom (LinearEquiv.ofBijective _ q2).symm.toLinearMap,by ext u;exact (LinearEquiv.ofBijective _ q2).left_inv u,by ext v;exact (LinearEquiv.ofBijective _ q2).right_inv v⟩
   have q12:HomologicalComplex.homologyMap π 0 =
     K.homologyι 0 ≫ HomologicalComplex.opcyclesMap π 0 ≫
      inv (((ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R B)).homologyι 0):=by
    rw [← Category.assoc,← q7,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
   rw [q12]
   infer_instance
  | succ m =>
   rw [quasiIsoAt_iff_exactAt' π (m+1) (ChainComplex.exactAt_succ_single_obj _ _)];rw [HomologicalComplex.exactAt_iff' K (m+2) (m+1) m (by simp) (by simp)];rw [ShortComplex.moduleCat_exact_iff];exact q4 m
 exact
  {
   complex:=K
   projective:=fun n=>by
    let _:=q5 n
    infer_instance
   π := π
   quasiIso:=hq }
lemma z63 {R:Type} [CommRing R]
  (M:Type) [AddCommGroup M] [Module R M]
  {A B C:Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p) :
  ∃ δ : ∀ n : ℕ,z56 R M C (n+1) →ₗ[R] z56 R M A n,(∀ n,Function.Exact (δ n) (z57 M i n))∧(∀ n,Function.Exact (z57 M i n) (z57 M p n))∧(∀ n,Function.Exact (z57 M p (n+1)) (δ n)):=by
 let PA:ProjectiveResolution (ModuleCat.of R A):=projectiveResolution (ModuleCat.of R A);let PC:ProjectiveResolution (ModuleCat.of R C):=projectiveResolution (ModuleCat.of R C);have hPA_proj (n : ℕ) : Module.Projective R (PA.complex.X n):=ModuleCat.projective_of_module_projective (P:=PA.complex.X n)
 have hPC_proj (n : ℕ) : Module.Projective R (PC.complex.X n):=ModuleCat.projective_of_module_projective (P:=PC.complex.X n);let εA:PA.complex.X 0 →ₗ[R] A:=(PA.π.f 0).hom;let εC:PC.complex.X 0 →ₗ[R] C:=(PC.π.f 0).hom;have hεA_surj:Surjective εA:=(ModuleCat.epi_iff_surjective (PA.π.f 0)).mp inferInstance
 have hεC_surj:Surjective εC:=(ModuleCat.epi_iff_surjective (PC.π.f 0)).mp inferInstance
 have hεA_comp (x:PA.complex.X 1) : εA ((PA.complex.d 1 0).hom x)=0 :=
  congrArg (fun φ : PA.complex.X 1 ⟶ ModuleCat.of R A => φ.hom x) PA.complex_d_comp_π_f_zero
 have hεC_comp (x:PC.complex.X 1) : εC ((PC.complex.d 1 0).hom x)=0 :=
  congrArg (fun φ : PC.complex.X 1 ⟶ ModuleCat.of R C => φ.hom x) PC.complex_d_comp_π_f_zero
 have hε_exact_of_res {X:Type} [AddCommGroup X] [Module R X]
   (PX:ProjectiveResolution (ModuleCat.of R X)) (x:PX.complex.X 0)
   (hx:(PX.π.f 0).hom x=0) :
   ∃ y:PX.complex.X 1,(PX.complex.d 1 0).hom y=x:=by
  let Q:=PX.complex.X 0⧸LinearMap.range (PX.complex.d 1 0).hom;let q:PX.complex.X 0 ⟶ ModuleCat.of R Q:=ModuleCat.ofHom (LinearMap.range (PX.complex.d 1 0).hom).mkQ
  have hqw:(PX.complex.d 1 0 ≫ q)=0:=by
   ext z;exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,rfl⟩
  let desc:ModuleCat.of R X ⟶ ModuleCat.of R Q:=PX.isColimitCokernelCofork.desc (CokernelCofork.ofπ q hqw);have q17:(PX.π.f 0 ≫ desc)=q:=PX.isColimitCokernelCofork.fac (CokernelCofork.ofπ q hqw) WalkingParallelPair.one
  have hqx:q.hom x=0:=by
   have h1:desc.hom ((PX.π.f 0).hom x)=q.hom x :=
    congrArg (fun φ : PX.complex.X 0 ⟶ ModuleCat.of R Q => φ.hom x) q17
   have hx0:(PX.π.f 0).hom x=(0:X):=hx;rw [← h1,hx0];exact map_zero desc.hom
  exact (Submodule.Quotient.mk_eq_zero _).mp hqx
 have hεA_exact:=hε_exact_of_res PA;have hεC_exact:=hε_exact_of_res PC
 have hPA_exact (n : ℕ) (x:PA.complex.X (n+1)) (hx:(PA.complex.d (n+1) n).hom x=0) :
   ∃ y:PA.complex.X (n+2),(PA.complex.d (n+2) (n+1)).hom y=x :=
  (ShortComplex.moduleCat_exact_iff _).mp (PA.exact_succ n) x hx
 have hPC_exact (n : ℕ) (x:PC.complex.X (n+1)) (hx:(PC.complex.d (n+1) n).hom x=0) :
   ∃ y:PC.complex.X (n+2),(PC.complex.d (n+2) (n+1)).hom y=x :=
  (ShortComplex.moduleCat_exact_iff _).mp (PC.exact_succ n) x hx
 have hPA_dd (n : ℕ) (x:PA.complex.X (n+2)) :
   (PA.complex.d (n+1) n).hom ((PA.complex.d (n+2) (n+1)).hom x)=0 :=
  congrArg (fun φ : PA.complex.X (n+2) ⟶ PA.complex.X n => φ.hom x)
   (PA.complex.d_comp_d (n+2) (n+1) n)
 have hPC_dd (n : ℕ) (x:PC.complex.X (n+2)) :
   (PC.complex.d (n+1) n).hom ((PC.complex.d (n+2) (n+1)).hom x)=0 :=
  congrArg (fun φ : PC.complex.X (n+2) ⟶ PC.complex.X n => φ.hom x)
   (PC.complex.d_comp_d (n+2) (n+1) n)
 let _:=hPC_proj 0;obtain ⟨s0,hs0⟩:=Module.projective_lifting_property p εC hp;let εB:(PA.complex.X 0×PC.complex.X 0) →ₗ[R] B:=(i.comp εA).coprod s0
 have q8:∃ h0:PC.complex.X 1 →ₗ[R] PA.complex.X 0,∀ c:PC.complex.X 1,i (εA (h0 c))+s0 ((PC.complex.d 1 0).hom c)=0:=by
  let _:=hPC_proj 1
  let q1:PC.complex.X 1 →ₗ[R] LinearMap.ker p :=
   LinearMap.codRestrict (LinearMap.ker p) (-(s0.comp (PC.complex.d 1 0).hom)) (fun c=>by
    rw [LinearMap.mem_ker,LinearMap.neg_apply,map_neg,LinearMap.comp_apply];have h1:p (s0 ((PC.complex.d 1 0).hom c)) = εC ((PC.complex.d 1 0).hom c):=LinearMap.congr_fun hs0 _
    rw [h1,hεC_comp,neg_zero])
  let q19:PA.complex.X 0 →ₗ[R] LinearMap.ker p :=
   LinearMap.codRestrict (LinearMap.ker p) (i.comp εA) (fun a=>by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,← LinearMap.mem_ker,← hip]
    exact ⟨εA a,rfl⟩)
  have q0:Surjective q19:=by
   rintro ⟨b,hb⟩;rw [← hip] at hb;obtain ⟨a,rfl⟩:=hb;obtain ⟨x,rfl⟩:=hεA_surj a;exact ⟨x,rfl⟩
  obtain ⟨h0,hh0⟩:=Module.projective_lifting_property q19 q1 q0
  refine ⟨h0,fun c => ?_⟩
  have hc:=congrArg Subtype.val (LinearMap.congr_fun hh0 c);change i (εA (h0 c)) = -(s0 ((PC.complex.d 1 0).hom c)) at hc;rw [hc,neg_add_cancel]
 have q9:∀ (n : ℕ) (q15:PC.complex.X (n+1) →ₗ[R] PA.complex.X n),
   (∀ c:PC.complex.X (n+2),∃ a:PA.complex.X (n+1),(PA.complex.d (n+1) n).hom a = -(q15 ((PC.complex.d (n+2) (n+1)).hom c))) →
   ∃ hnxt:PC.complex.X (n+2) →ₗ[R] PA.complex.X (n+1),
    ∀ c:PC.complex.X (n+2),(PA.complex.d (n+1) n).hom (hnxt c)+q15 ((PC.complex.d (n+2) (n+1)).hom c)=0:=by
  intro n q15 hpre;let _:=hPC_proj (n+2)
  let q18:PC.complex.X (n+2) →ₗ[R] LinearMap.range (PA.complex.d (n+1) n).hom:=LinearMap.codRestrict _ (-(q15.comp (PC.complex.d (n+2) (n+1)).hom)) (fun c=>hpre c)
  obtain ⟨hnxt,hhnxt⟩:=Module.projective_lifting_property
   (LinearMap.rangeRestrict (PA.complex.d (n+1) n).hom) q18
   (LinearMap.surjective_rangeRestrict _)
  refine ⟨hnxt,fun c => ?_⟩
  have hc:=congrArg Subtype.val (LinearMap.congr_fun hhnxt c);change (PA.complex.d (n+1) n).hom (hnxt c) = -(q15 ((PC.complex.d (n+2) (n+1)).hom c)) at hc;rw [hc,neg_add_cancel]
 let q3:∀ n : ℕ,
   Σ' (h:PC.complex.X (n+1) →ₗ[R] PA.complex.X n),
    ∀ c:PC.complex.X (n+2),∃ a:PA.complex.X (n+1),(PA.complex.d (n+1) n).hom a = -(h ((PC.complex.d (n+2) (n+1)).hom c)) :=
  Nat.rec
   ⟨Classical.choose q8,fun c=>by
    have h0:=Classical.choose_spec q8 ((PC.complex.d 2 1).hom c);rw [hPC_dd 0 c,map_zero,add_zero] at h0
    have he : εA (-(Classical.choose q8 ((PC.complex.d 2 1).hom c)))=0:=by
     rw [map_neg,hi (h0.trans (map_zero i).symm),neg_zero]
    exact hεA_exact _ he⟩
   (fun n prev =>
    let hex:=q9 n prev.1 prev.2
    ⟨Classical.choose hex,fun c=>by
     have h1:=Classical.choose_spec hex ((PC.complex.d (n+3) (n+2)).hom c);rw [hPC_dd (n+1) c,map_zero,add_zero] at h1
     have q14:(PA.complex.d (n+1) n).hom
       (-(Classical.choose hex ((PC.complex.d (n+3) (n+2)).hom c)))=0:=by
      rw [map_neg,h1,neg_zero]
     exact hPA_exact n _ q14⟩)
 let h (n : ℕ) : PC.complex.X (n+1) →ₗ[R] PA.complex.X n:=(q3 n).1
 have hh0 (c:PC.complex.X 1) :
   i (εA (h 0 c))+s0 ((PC.complex.d 1 0).hom c)=0 :=
  Classical.choose_spec q8 c
 have hh_succ (n : ℕ) (c:PC.complex.X (n+2)) :
   (PA.complex.d (n+1) n).hom (h (n+1) c)+h n ((PC.complex.d (n+2) (n+1)).hom c)=0 :=
  Classical.choose_spec (q9 n (q3 n).1 (q3 n).2) c
 let dB (n : ℕ) : ModuleCat.of R (PA.complex.X (n+1)×PC.complex.X (n+1)) ⟶
   ModuleCat.of R (PA.complex.X n×PC.complex.X n) :=
  ModuleCat.ofHom
   {
    toFun:=fun x=>((PA.complex.d (n+1) n).hom x.1+h n x.2,(PC.complex.d (n+1) n).hom x.2)
    map_add':=fun x y=>by
     ext
     ·
      change (PA.complex.d (n+1) n).hom (x.1+y.1)+h n (x.2+y.2)=((PA.complex.d (n+1) n).hom x.1+h n x.2)+((PA.complex.d (n+1) n).hom y.1+h n y.2);rw [map_add,map_add];abel
     · exact map_add (PC.complex.d (n+1) n).hom x.2 y.2
    map_smul':=fun r x=>by
     ext
     ·
      change (PA.complex.d (n+1) n).hom (r•x.1)+h n (r•x.2)=r•((PA.complex.d (n+1) n).hom x.1+h n x.2);rw [map_smul,map_smul,smul_add]
     · exact map_smul (PC.complex.d (n+1) n).hom r x.2 }
 have hdB_sq (n : ℕ) : (dB (n+1) ≫ dB n)=0:=by
  apply ModuleCat.hom_ext;apply LinearMap.ext;rintro ⟨a,c⟩;ext
  ·
   change (PA.complex.d (n+1) n).hom ((PA.complex.d (n+2) (n+1)).hom a+h (n+1) c)+h n ((PC.complex.d (n+2) (n+1)).hom c)=0;rw [map_add,hPA_dd n a,zero_add,hh_succ n c]
  ·
   change (PC.complex.d (n+1) n).hom ((PC.complex.d (n+2) (n+1)).hom c)=0;exact hPC_dd n c
 let KB:ChainComplex (ModuleCat.{0} R) ℕ := ChainComplex.of (fun n=>ModuleCat.of R (PA.complex.X n×PC.complex.X n)) dB hdB_sq
 let ιK:PA.complex ⟶ KB :=
  {
   f:=fun n=>ModuleCat.ofHom (LinearMap.inl R (PA.complex.X n) (PC.complex.X n))
   comm':=fun n m hnm=>by
    cases hnm
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro a;ext
    ·
     change ((KB.d (m+1) m).hom (a,0)).1=(PA.complex.d (m+1) m).hom a;simp [KB,ChainComplex.of_d,dB]
    ·
     change ((KB.d (m+1) m).hom (a,0)).2=0
     simp [KB,ChainComplex.of_d,dB] }
 let πK:KB ⟶ PC.complex :=
  {
   f:=fun n=>ModuleCat.ofHom (LinearMap.snd R (PA.complex.X n) (PC.complex.X n))
   comm':=fun n m hnm=>by
    cases hnm
    apply ModuleCat.hom_ext;apply LinearMap.ext;rintro ⟨a,c⟩;change (PC.complex.d (m+1) m).hom c=((KB.d (m+1) m).hom (a,c)).2
    simp [KB,ChainComplex.of_d,dB] }
 have q6:(ιK ≫ πK)=0:=by ext n a;rfl
 let SK:ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ):=ShortComplex.mk ιK πK q6
 have hKB_proj (n : ℕ) : Module.Projective R (KB.X n):=by
  let _:=hPA_proj n;let _:=hPC_proj n;change Module.Projective R (PA.complex.X n×PC.complex.X n)
  infer_instance
 have hps0 (c:PC.complex.X 0) : p (s0 c) = εC c:=LinearMap.congr_fun hs0 c
 have hεB_surj:Surjective εB:=fun b=>by
  obtain ⟨c,hc⟩:=hεC_surj (p b)
  have q16:b - s0 c∈LinearMap.ker p:=by
   rw [LinearMap.mem_ker,map_sub,hps0 c,hc,sub_self]
  rw [← hip] at q16;obtain ⟨a0,ha0⟩:=q16;obtain ⟨a,rfl⟩:=hεA_surj a0
  refine ⟨(a,c),?_⟩
  change i (εA a)+s0 c=b;rw [ha0,sub_add_cancel]
 have hεB_comp (x:KB.X 1) : εB ((KB.d 1 0).hom x)=0:=by
  rcases x with ⟨a,c⟩
  change i (εA ((PA.complex.d 1 0).hom a+h 0 c))+s0 ((PC.complex.d 1 0).hom c)=0;rw [map_add,map_add,hεA_comp a,map_zero,zero_add,hh0 c]
 have hεB_exact (x:KB.X 0) (hx : εB x=0) : ∃ y:KB.X 1,(KB.d 1 0).hom y=x:=by
  rcases x with ⟨a,c⟩
  change i (εA a)+s0 c=0 at hx
  have hpc : εC c=0:=by
   have hp0:=congrArg p hx;rw [map_add,map_zero,hps0 c] at hp0
   have hi0:p (i (εA a))=0:=by rw [← LinearMap.mem_ker,← hip];exact ⟨εA a,rfl⟩
   rw [hi0,zero_add] at hp0;exact hp0
  obtain ⟨c1,hc1⟩:=hεC_exact c hpc
  have q10 : εA (a - h 0 c1)=0:=by
   apply hi;rw [map_zero,map_sub,map_sub];have h1:=hh0 c1;rw [hc1] at h1;have hia:i (εA a) = - s0 c:=eq_neg_of_add_eq_zero_left hx;have hih:i (εA (h 0 c1)) = - s0 c:=eq_neg_of_add_eq_zero_left h1;rw [hia,hih,sub_self]
  obtain ⟨a1,ha1⟩:=hεA_exact _ q10
  refine ⟨(a1,c1),?_⟩
  change ((PA.complex.d 1 0).hom a1+h 0 c1,(PC.complex.d 1 0).hom c1)=(a,c);ext
  · rw [ha1,sub_add_cancel]
  · exact hc1
 have hKB_exact (n : ℕ) (x:KB.X (n+1)) (hx:(KB.d (n+1) n).hom x=0) :
   ∃ y:KB.X (n+2),(KB.d (n+2) (n+1)).hom y=x:=by
  rcases x with ⟨a,c⟩
  have hx':((PA.complex.d (n+1) n).hom a+h n c,(PC.complex.d (n+1) n).hom c)=(0,0):=by
   simpa [KB,ChainComplex.of_d,dB] using hx
  have hx1:(PA.complex.d (n+1) n).hom a+h n c=0:=congrArg Prod.fst hx';have hx2:(PC.complex.d (n+1) n).hom c=0:=congrArg Prod.snd hx';obtain ⟨c1,hc1⟩:=hPC_exact n c hx2
  have q10:(PA.complex.d (n+1) n).hom (a - h (n+1) c1)=0:=by
   rw [map_sub];have h1:=hh_succ n c1;rw [hc1] at h1;have h2:(PA.complex.d (n+1) n).hom a = - h n c:=eq_neg_of_add_eq_zero_left hx1;have h3:(PA.complex.d (n+1) n).hom (h (n+1) c1) = - h n c:=eq_neg_of_add_eq_zero_left h1;rw [h2,h3,sub_self]
  obtain ⟨a1,ha1⟩:=hPA_exact n _ q10
  refine ⟨(a1,c1),?_⟩
  have q11:(KB.d (n+2) (n+1)).hom (a1,c1) =
    ((PA.complex.d (n+2) (n+1)).hom a1+h (n+1) c1,(PC.complex.d (n+2) (n+1)).hom c1) :=
   congrArg (fun φ : KB.X (n+2) ⟶ KB.X (n+1) => φ.hom (a1,c1))
    (ChainComplex.of_d _ dB (n+1))
  rw [q11];ext
  · rw [ha1,sub_add_cancel]
  · exact hc1
 let PB:ProjectiveResolution (ModuleCat.of R B):=z62 B KB hKB_proj εB hεB_surj hεB_comp hεB_exact hKB_exact
 have q4:(ιK.f 0 ≫ PB.π.f 0)=(PA.π.f 0 ≫ ModuleCat.ofHom i):=by
  apply ModuleCat.hom_ext;apply LinearMap.ext;intro a;change εB (a,0)=i (εA a);simp [εB]
 have q5:(πK.f 0 ≫ PC.π.f 0)=(PB.π.f 0 ≫ ModuleCat.ofHom p):=by
  apply ModuleCat.hom_ext;apply LinearMap.ext;rintro ⟨a,c⟩;change εC c=p (εB (a,c));simp only [εB,LinearMap.coprod_apply,map_add,LinearMap.comp_apply]
  have hi0:p (i (εA a))=0:=by rw [← LinearMap.mem_ker,← hip];exact ⟨εA a,rfl⟩
  rw [hi0,zero_add,hps0 c]
 let F:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M);let SM:ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ):=SK.map (F.mapHomologicalComplex (ComplexShape.down ℕ))
 have q2:SM.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n
  let q7:(SK.map (HomologicalComplex.eval _ _ n)).Splitting :=
   {
    r:=ModuleCat.ofHom (LinearMap.fst R (PA.complex.X n) (PC.complex.X n))
    s:=ModuleCat.ofHom (LinearMap.inr R (PA.complex.X n) (PC.complex.X n))
    f_r:=by apply ModuleCat.hom_ext;apply LinearMap.ext;intro a;rfl
    s_g:=by apply ModuleCat.hom_ext;apply LinearMap.ext;intro c;rfl
    id:=by
     apply ModuleCat.hom_ext;apply LinearMap.ext;rintro ⟨a,c⟩
     change (a,0)+(0,c)=(a,c);ext <;> simp }
  exact (q7.map F).shortExact
 let eA (n : ℕ) : z56 R M A n ≅ SM.X₁.homology n:=PA.isoLeftDerivedObj F n;let eB (n : ℕ) : z56 R M B n ≅ SM.X₂.homology n:=PB.isoLeftDerivedObj F n;let eC (n : ℕ) : z56 R M C n ≅ SM.X₃.homology n:=PC.isoLeftDerivedObj F n;let δ (n : ℕ) : z56 R M C (n+1) →ₗ[R] z56 R M A n:=((eC (n+1)).hom ≫ q2.δ (n+1) n rfl ≫ (eA n).inv).hom
 have htor_i_hom (n : ℕ) (x:z56 R M A n) :
   (eB n).hom.hom (z57 M i n x)=(HomologicalComplex.homologyMap SM.f n).hom ((eA n).hom.hom x) :=
  congrArg (fun φ : z56 R M A n ⟶ SM.X₂.homology n => φ.hom x)
   (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (ModuleCat.ofHom i) PA PB ιK q4 F n)
 have htor_p_hom (n : ℕ) (x:z56 R M B n) :
   (eC n).hom.hom (z57 M p n x)=(HomologicalComplex.homologyMap SM.g n).hom ((eB n).hom.hom x) :=
  congrArg (fun φ : z56 R M B n ⟶ SM.X₃.homology n => φ.hom x)
   (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (ModuleCat.ofHom p) PB PC πK q5 F n)
 have iso_hom_inv {X Y:ModuleCat.{0} R} (e:X ≅ Y) (y:Y) : e.hom.hom (e.inv.hom y)=y :=
  congrArg (fun φ : Y ⟶ Y => φ.hom y) e.inv_hom_id
 have iso_inv_hom {X Y:ModuleCat.{0} R} (e:X ≅ Y) (x:X) : e.inv.hom (e.hom.hom x)=x :=
  congrArg (fun φ : X ⟶ X => φ.hom x) e.hom_inv_id
 refine ⟨δ,?_,?_,?_⟩
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q2.homology_exact₁ (n+1) n rfl)
  have h1:z57 M i n x=0↔(HomologicalComplex.homologyMap SM.f n).hom ((eA n).hom.hom x)=0:=by
   rw [← htor_i_hom n x];exact (eB n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eA n).hom.hom x) hx
   refine ⟨(eC (n+1)).inv.hom y,?_⟩
   change (eA n).inv.hom ((q2.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom ((eC (n+1)).inv.hom y)))=x;rw [iso_hom_inv (eC (n+1)) y,hy];exact iso_inv_hom (eA n) x
  ·
   rintro ⟨z,rfl⟩
   have q13:=congrArg (fun φ : SM.X₃.homology (n+1) ⟶ SM.X₂.homology n =>
    φ.hom ((eC (n+1)).hom.hom z)) (q2.δ_comp (n+1) n rfl)
   change (HomologicalComplex.homologyMap SM.f n).hom
    ((eA n).hom.hom ((eA n).inv.hom ((q2.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom z))))=0
   rw [iso_hom_inv (eA n)];exact q13
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q2.homology_exact₂ n)
  have h1:z57 M p n x=0↔(HomologicalComplex.homologyMap SM.g n).hom ((eB n).hom.hom x)=0:=by
   rw [← htor_p_hom n x];exact (eC n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eB n).hom.hom x) hx
   refine ⟨(eA n).inv.hom y,?_⟩
   apply (eB n).toLinearEquiv.injective;change (eB n).hom.hom (z57 M i n ((eA n).inv.hom y))=(eB n).hom.hom x;rw [htor_i_hom n,iso_hom_inv (eA n) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_i_hom n]
   have q12:(HomologicalComplex.homologyMap SM.f n ≫ HomologicalComplex.homologyMap SM.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,SM.zero,HomologicalComplex.homologyMap_zero]
   exact congrArg (fun φ : SM.X₁.homology n ⟶ SM.X₃.homology n => φ.hom ((eA n).hom.hom z)) q12
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q2.homology_exact₃ (n+1) n rfl)
  have h1 : δ n x=0↔(q2.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x)=0:=by
   change (eA n).inv.hom ((q2.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x))=0↔_;exact (eA n).toLinearEquiv.symm.map_eq_zero_iff
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eC (n+1)).hom.hom x) hx
   refine ⟨(eB (n+1)).inv.hom y,?_⟩
   apply (eC (n+1)).toLinearEquiv.injective;change (eC (n+1)).hom.hom (z57 M p (n+1) ((eB (n+1)).inv.hom y))=(eC (n+1)).hom.hom x;rw [htor_p_hom (n+1),iso_hom_inv (eB (n+1)) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_p_hom (n+1)]
   exact congrArg (fun φ : SM.X₂.homology (n+1) ⟶ SM.X₁.homology n =>
    φ.hom ((eB (n+1)).hom.hom z)) (q2.comp_δ (n+1) n rfl)
lemma z64 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (b:R) (i : ℕ) (x:z56 R M N i) :
  z57 M (b•LinearMap.id (R:=R) (M:=N)) i x=b•x:=by
 let PN:=projectiveResolution (ModuleCat.of R N);let F:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M);let e:z56 R M N i ≅ ((F.mapHomologicalComplex _).obj PN.complex).homology i:=PN.isoLeftDerivedObj F i;let q4:ModuleCat.of R N ⟶ ModuleCat.of R N:=ModuleCat.ofHom (b•LinearMap.id)
 let q2:PN.complex ⟶ PN.complex :=
  {
   f:=fun k=>ModuleCat.ofHom (b•LinearMap.id)
   comm':=fun k l _=>by
    apply ModuleCat.hom_ext;apply LinearMap.ext;intro y
    exact map_smul (PN.complex.d k l).hom b y }
 have q5:(q2.f 0 ≫ PN.π.f 0)=(PN.π.f 0 ≫ q4):=by
  apply ModuleCat.hom_ext;apply LinearMap.ext;intro y;exact map_smul (PN.π.f 0).hom b y
 have q6:=ProjectiveResolution.isoLeftDerivedObj_hom_naturality q4 PN PN q2 q5 F i
 have q1:((F.mapHomologicalComplex _).map q2) =
   {
    f:=fun k=>ModuleCat.ofHom (b•LinearMap.id)
    comm':=fun k l _=>by
     apply ModuleCat.hom_ext;apply LinearMap.ext;intro t
     exact map_smul (((F.mapHomologicalComplex _).obj PN.complex).d k l).hom b t }:=by
  apply HomologicalComplex.hom_ext;intro k;apply ModuleCat.hom_ext;apply TensorProduct.ext';intro m p;change m ⊗ₜ[R] (b•p)=b•(m ⊗ₜ[R] p);rw [TensorProduct.tmul_smul]
 have q0:∀ y:((F.mapHomologicalComplex _).obj PN.complex).homology i,(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom y=b•y:=by
  intro y;let K:=(F.mapHomologicalComplex _).obj PN.complex;have q3:Surjective (K.homologyπ i):=(ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance;obtain ⟨c,rfl⟩:=q3 y
  have h1:(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom
    ((K.homologyπ i).hom c) =
    (K.homologyπ i).hom ((HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map q2) i).hom c) :=
   congrArg (fun φ : K.cycles i ⟶ K.homology i => φ.hom c)
    (HomologicalComplex.homologyπ_naturality ((F.mapHomologicalComplex _).map q2) i)
  rw [h1,← map_smul];congr 1;apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  have h2:(K.iCycles i).hom
    ((HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map q2) i).hom c) =
    (((F.mapHomologicalComplex _).map q2).f i).hom ((K.iCycles i).hom c) :=
   congrArg (fun φ : K.cycles i ⟶ K.X i => φ.hom c)
    (HomologicalComplex.cyclesMap_i ((F.mapHomologicalComplex _).map q2) i)
  rw [h2,map_smul,q1];rfl
 apply e.toLinearEquiv.injective
 have h1:e.hom.hom (z57 M (b•LinearMap.id) i x)=(HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map q2) i).hom (e.hom.hom x) :=
  congrArg (fun φ : z56 R M N i ⟶ _ => φ.hom x) q6
 change e.hom.hom (z57 M (b•LinearMap.id) i x)=e.hom.hom (b•x);rw [h1,q0,map_smul]
lemma z65 {R:Type} [CommRing R]
  {A B C:Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p)
  (N:Type) [AddCommGroup N] [Module R N] :
  ∃ δ : ∀ n : ℕ,z56 R C N (n+1) →ₗ[R] z56 R A N n,(∀ n,Function.Exact (δ n) (z58 i N n))∧(∀ n,Function.Exact (z58 i N n) (z58 p N n))∧(∀ n,Function.Exact (z58 p N (n+1)) (δ n)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R B);let FC:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R C);let KA:=(FA.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let KB:=(FB.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex
 let KC:=(FC.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let ηi:FA ⟶ FB:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom i);let ηp:FB ⟶ FC:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom p);let fi:KA ⟶ KB:=(NatTrans.mapHomologicalComplex ηi (ComplexShape.down ℕ)).app PN.complex
 let fp:KB ⟶ KC:=(NatTrans.mapHomologicalComplex ηp (ComplexShape.down ℕ)).app PN.complex
 have q5:(fi ≫ fp)=0:=by
  apply HomologicalComplex.hom_ext;intro n
  have hpi:p.comp i=0:=by
   ext a;rw [LinearMap.comp_apply,LinearMap.zero_apply,← LinearMap.mem_ker,← hip];exact ⟨a,rfl⟩
  apply ModuleCat.hom_ext;apply TensorProduct.ext';intro a y;change p (i a) ⊗ₜ[R] y=0;have : p (i a)=0:=LinearMap.congr_fun hpi a;rw [this,zero_tmul]
 let S:ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ):=ShortComplex.mk fi fp q5
 have q3:S.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n;have q1:Module.Projective R (PN.complex.X n):=ModuleCat.projective_of_module_projective (P:=PN.complex.X n);have q2:Module.Flat R (PN.complex.X n):=inferInstance
  have q4:Mono (S.map (HomologicalComplex.eval _ _ n)).f:=by
   rw [ModuleCat.mono_iff_injective];exact Module.Flat.rTensor_preserves_injective_linearMap i hi
  have q7:Epi (S.map (HomologicalComplex.eval _ _ n)).g:=by
   rw [ModuleCat.epi_iff_surjective];exact LinearMap.rTensor_surjective (PN.complex.X n) hp
  have hex:(S.map (HomologicalComplex.eval _ _ n)).Exact:=by
   rw [ShortComplex.moduleCat_exact_iff];intro x hx;exact (rTensor_exact (PN.complex.X n) (LinearMap.exact_iff.mpr hip.symm) hp x).mp hx
  exact { exact:=hex,mono_f:=q4,epi_g:=q7 }
 let eA (n : ℕ) : z56 R A N n ≅ KA.homology n:=PN.isoLeftDerivedObj FA n;let eB (n : ℕ) : z56 R B N n ≅ KB.homology n:=PN.isoLeftDerivedObj FB n;let eC (n : ℕ) : z56 R C N n ≅ KC.homology n:=PN.isoLeftDerivedObj FC n;let δ (n : ℕ) : z56 R C N (n+1) →ₗ[R] z56 R A N n:=((eC (n+1)).hom ≫ q3.δ (n+1) n rfl ≫ (eA n).inv).hom
 have q0:∀ {X Y:Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
   (f:X →ₗ[R] Y) (n : ℕ) (x:z56 R X N n),
   let FX:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R X);let FY:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R Y);let η : FX ⟶ FY:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom f);let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
   (PN.isoLeftDerivedObj FY n).hom.hom (z58 f N n x)=(HomologicalComplex.homologyMap φ n).hom ((PN.isoLeftDerivedObj FX n).hom.hom x):=by
  intro X Y _ _ _ _ f n x FX FY η φ;have h0:=ProjectiveResolution.leftDerived_app_eq η PN n
  have h1:CategoryStruct.comp ((NatTrans.leftDerived η n).app (ModuleCat.of R N))
    (PN.isoLeftDerivedObj FY n).hom =
    CategoryStruct.comp (PN.isoLeftDerivedObj FX n).hom
     ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map φ):=by
   rw [h0,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg (fun ψ : z56 R X N n ⟶ ((FY.mapHomologicalComplex _).obj PN.complex).homology n =>
   ψ.hom x) h1
 have htor_i (n : ℕ) (x:z56 R A N n) :
   (eB n).hom.hom (z58 i N n x)=(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x) :=
  q0 i n x
 have htor_p (n : ℕ) (x:z56 R B N n) :
   (eC n).hom.hom (z58 p N n x)=(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x) :=
  q0 p n x
 have iso_hom_inv {X Y:ModuleCat.{0} R} (e:X ≅ Y) (y:Y) : e.hom.hom (e.inv.hom y)=y :=
  congrArg (fun φ : Y ⟶ Y => φ.hom y) e.inv_hom_id
 have iso_inv_hom {X Y:ModuleCat.{0} R} (e:X ≅ Y) (x:X) : e.inv.hom (e.hom.hom x)=x :=
  congrArg (fun φ : X ⟶ X => φ.hom x) e.hom_inv_id
 refine ⟨δ,?_,?_,?_⟩
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₁ (n+1) n rfl)
  have h1:z58 i N n x=0↔(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x)=0:=by
   rw [← htor_i n x];exact (eB n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eA n).hom.hom x) hx
   refine ⟨(eC (n+1)).inv.hom y,?_⟩
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom ((eC (n+1)).inv.hom y)))=x;rw [iso_hom_inv (eC (n+1)) y,hy];exact iso_inv_hom (eA n) x
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₃.homology (n+1) ⟶ S.X₂.homology n =>
    φ.hom ((eC (n+1)).hom.hom z)) (q3.δ_comp (n+1) n rfl)
   change (HomologicalComplex.homologyMap S.f n).hom
    ((eA n).hom.hom ((eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom z))))=0
   rw [iso_hom_inv (eA n)];exact q6
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₂ n)
  have h1:z58 p N n x=0↔(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x)=0:=by
   rw [← htor_p n x];exact (eC n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eB n).hom.hom x) hx
   refine ⟨(eA n).inv.hom y,?_⟩
   apply (eB n).toLinearEquiv.injective;change (eB n).hom.hom (z58 i N n ((eA n).inv.hom y))=(eB n).hom.hom x;rw [htor_i n,iso_hom_inv (eA n) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_i n]
   have hzero':(HomologicalComplex.homologyMap S.f n ≫ HomologicalComplex.homologyMap S.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero]
   exact congrArg (fun φ : S.X₁.homology n ⟶ S.X₃.homology n => φ.hom ((eA n).hom.hom z)) hzero'
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₃ (n+1) n rfl)
  have h1 : δ n x=0↔(q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x)=0:=by
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x))=0↔_;exact (eA n).toLinearEquiv.symm.map_eq_zero_iff
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eC (n+1)).hom.hom x) hx
   refine ⟨(eB (n+1)).inv.hom y,?_⟩
   apply (eC (n+1)).toLinearEquiv.injective;change (eC (n+1)).hom.hom (z58 p N (n+1) ((eB (n+1)).inv.hom y))=(eC (n+1)).hom.hom x;rw [htor_p (n+1),iso_hom_inv (eB (n+1)) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_p (n+1)]
   exact congrArg (fun φ : S.X₂.homology (n+1) ⟶ S.X₁.homology n =>
    φ.hom ((eB (n+1)).hom.hom z)) (q3.comp_δ (n+1) n rfl)
lemma z66 {R:Type} [CommRing R]
  {A B:Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type) [AddCommGroup N] [Module R N] (x:z56 R A N 0) :
  z59 R B N (z58 f N 0 x)=LinearMap.rTensor N f (z59 R A N x):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R B);let η : FA ⟶ FB:=(tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom f)
 have hop:CategoryStruct.comp
   (HomologicalComplex.opcyclesMap ((NatTrans.mapHomologicalComplex η _).app PN.complex) 0)
   (PN.fromLeftDerivedZero' FB) =
   CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)):=by
  simp only [← cancel_epi (HomologicalComplex.pOpcycles _ _),HomologicalComplex.p_opcyclesMap_assoc,ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc];exact (η.naturality (PN.π.f 0)).symm
 have h1:CategoryStruct.comp ((NatTrans.leftDerived η 0).app (ModuleCat.of R N))
   (FB.fromLeftDerivedZero.app (ModuleCat.of R N)) =
   CategoryStruct.comp (FA.fromLeftDerivedZero.app (ModuleCat.of R N))
    (η.app (ModuleCat.of R N)):=by
  rw [ProjectiveResolution.fromLeftDerivedZero_eq PN FA,ProjectiveResolution.fromLeftDerivedZero_eq PN FB,ProjectiveResolution.leftDerived_app_eq η PN 0];simp only [Category.assoc,Iso.inv_hom_id_assoc];congr 1;let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
  have hι : CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
    (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0) =
    CategoryStruct.comp
     (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
     (HomologicalComplex.opcyclesMap φ 0) :=
   HomologicalComplex.homologyι_naturality φ 0
  change CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
   (CategoryStruct.comp (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0)
    (PN.fromLeftDerivedZero' FB)) =
   CategoryStruct.comp
    (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
    (CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)))
  rw [← Category.assoc,hι,Category.assoc,hop]
 exact congrArg (fun φ : z56 R A N 0 ⟶ ModuleCat.of R (B ⊗[R] N) => φ.hom x) h1
lemma z67 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [Module.Flat R M]
  [AddCommGroup N] [Module R N] (i : ℕ) :
  Subsingleton (z56 R M N (i+1)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let F:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M);let e:z56 R M N (i+1) ≅ ((F.mapHomologicalComplex _).obj PN.complex).homology (i+1):=PN.isoLeftDerivedObj F (i+1)
 have hex:((F.mapHomologicalComplex _).obj PN.complex).ExactAt (i+1):=by
  rw [HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)];rw [ShortComplex.moduleCat_exact_iff]
  have q1:Function.Exact (PN.complex.d (i+2) (i+1)).hom (PN.complex.d (i+1) i).hom:=by
   intro x;constructor
   · exact (ShortComplex.moduleCat_exact_iff _).mp (PN.exact_succ i) x
   ·
    rintro ⟨y,rfl⟩
    exact congrArg (fun φ : PN.complex.X (i+2) ⟶ PN.complex.X i => φ.hom y)
     (PN.complex.d_comp_d (i+2) (i+1) i)
  intro t ht;exact (Module.Flat.lTensor_exact M q1 t).mp ht
 have q0:IsZero (((F.mapHomologicalComplex _).obj PN.complex).homology (i+1)):=hex.isZero_homology;exact ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso q0 e)
private lemma z68 {R:Type} [CommRing R]
  {A B C:ModuleCat.{0} R}
  (f:A →ₗ[R] B) (g:B →ₗ[R] C) (hf:Injective f) (hfg:Function.Exact f g) :
  Nonempty (A ≃ₗ[R] LinearMap.ker g):=by
 refine ⟨LinearEquiv.ofBijective
  {
   toFun:=fun a=>⟨f a,LinearMap.mem_ker.mpr ((hfg (f a)).mpr ⟨a,rfl⟩)⟩
   map_add':=fun x y=>Subtype.ext (map_add f x y)
   map_smul':=fun r x=>Subtype.ext (map_smul f r x) }
  ⟨fun x y h=>hf (congrArg Subtype.val h),fun ⟨b,hb⟩=>let ⟨a,ha⟩:=(hfg b).mp (LinearMap.mem_ker.mp hb);⟨a,Subtype.ext ha⟩⟩⟩
private lemma z69 {R:Type} [CommRing R]
    {A B A' B':ModuleCat.{0} R}
    (f:A →ₗ[R] B) (f':A' →ₗ[R] B')
    (eA:A ≃ₗ[R] A') (eB:B ≃ₗ[R] B')
    (hsq:∀ a,eB (f a)=f' (eA a)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') :=
  ⟨{ toFun:=fun x=>⟨eA x.1,by rw [LinearMap.mem_ker,← hsq x.1,LinearMap.mem_ker.mp x.2,map_zero]⟩
     invFun:=fun y=>⟨eA.symm y.1,by
       rw [LinearMap.mem_ker];apply eB.injective;rw [map_zero,hsq,eA.apply_symm_apply]
       exact LinearMap.mem_ker.mp y.2⟩
     map_add':=fun _ _=>Subtype.ext (map_add eA _ _)
     map_smul':=fun _ _=>Subtype.ext (map_smul eA _ _)
     left_inv:=fun _=>Subtype.ext (eA.symm_apply_apply _)
     right_inv:=fun _=>Subtype.ext (eA.apply_symm_apply _) }⟩
private lemma z70 {R M N F K:Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F] [Module.Projective R F] [Module.Flat R F]
  [AddCommGroup K] [Module R K]
  (incl:K →ₗ[R] F) (p:F →ₗ[R] M)
  (q1:Injective incl) (hp:Surjective p)
  (hex:LinearMap.range incl=LinearMap.ker p) :
  Nonempty (z56 R M N 1 ≃ₗ[R] z56 R N M 1) ∧
  (∀ k : ℕ,Nonempty (z56 R K N (k+1) ≃ₗ[R] z56 R N K (k+1))→Nonempty (z56 R M N (k+2) ≃ₗ[R] z56 R N M (k+2))):=by
 obtain ⟨δL,hL1,_,hL3⟩:=z65 incl p q1 hp hex N;obtain ⟨δR,hR1,_,hR3⟩:=z63 N incl p q1 hp hex;constructor
 ·
  have : Subsingleton (z56 R F N 1):=z67 F N 0;have : Subsingleton (z56 R N F 1):=z61 N F 0
  have hδL_inj:Injective (δL 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  have hδR_inj:Injective (δR 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  obtain ⟨eL1⟩:=z68 (δL 0) (z58 incl N 0) hδL_inj (hL1 0);obtain ⟨eR1⟩:=z68 (δR 0) (z57 N incl 0) hδR_inj (hR1 0);let q2:z56 R K N 0 ≃ₗ[R] z56 R N K 0:=(z59 R K N).trans ((TensorProduct.comm R K N).trans (z59 R N K).symm);let q0:z56 R F N 0 ≃ₗ[R] z56 R N F 0:=(z59 R F N).trans ((TensorProduct.comm R F N).trans (z59 R N F).symm)
  have hsq:∀ x:z56 R K N 0,q0 (z58 incl N 0 x)=z57 N incl 0 (q2 x):=fun x=>by
   apply (z59 R N F).injective;rw [z60];simp only [q0,q2,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,z66]
   generalize z59 R K N x=t
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul k n=>simp
   | add t₁ t₂ ih₁ ih₂=>simp [ih₁,ih₂]
  obtain ⟨eKer⟩:=z69 (z58 incl N 0) (z57 N incl 0) q2 q0 hsq;exact ⟨eL1.trans (eKer.trans eR1.symm)⟩
 ·
  intro k ⟨eIH⟩;have : Subsingleton (z56 R F N (k+2)):=z67 F N (k+1);have : Subsingleton (z56 R N F (k+2)):=z61 N F (k+1);have : Subsingleton (z56 R F N (k+1)):=z67 F N k;have : Subsingleton (z56 R N F (k+1)):=z61 N F k
  have hδL_bij:Bijective (δL (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hL1 (k+1) y).mp (Subsingleton.elim _ 0)
  have hδR_bij:Bijective (δR (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hR1 (k+1) y).mp (Subsingleton.elim _ 0)
  exact ⟨(LinearEquiv.ofBijective (δL (k+1)) hδL_bij).trans
   (eIH.trans (LinearEquiv.ofBijective (δR (k+1)) hδR_bij).symm)⟩
lemma z71 {R:Type} [CommRing R] :
  ∀ (i : ℕ) (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],Nonempty (z56 R M N i ≃ₗ[R] z56 R N M i):=by
 intro i
 induction i with
 | zero =>
  intro M N _ _ _ _;exact ⟨(z59 R M N).trans ((TensorProduct.comm R M N).trans (z59 R N M).symm)⟩
 | succ i ih =>
  intro M N _ _ _ _;let F:=M →₀ R;let p:F →ₗ[R] M:=Finsupp.linearCombination R id
  have hp:Surjective p:=fun m =>
   ⟨Finsupp.single m 1,by
    dsimp only [p]
    rw [Finsupp.linearCombination_single,one_smul,id_eq]⟩
  let K:=LinearMap.ker p
  have q0:=z70 (R:=R) (M:=M) (N:=N) (F:=F) (K := ↥K)
   K.subtype p Subtype.val_injective hp (Submodule.range_subtype K)
  cases i with
  | zero=>exact q0.1
  | succ k=>exact q0.2 k (ih (↥K) N)
lemma z72 {R:Type} [CommRing R]
  (M N:Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
  intersectionMultiplicity R M N=intersectionMultiplicity R N M:=by
 unfold intersectionMultiplicity
 refine finsum_congr fun i => ?_
 obtain ⟨e⟩:=z71 (R:=R) i M N;rw [e.length_eq]
set_option maxHeartbeats 800000 in
lemma z73 {R₁ S₁ : Type} [CommRing R₁] [IsNoetherianRing R₁]
  [CommRing S₁] [IsLocalRing S₁] [IsNoetherianRing S₁] [Algebra R₁ S₁]
  (x:R₁) (q24:algebraMap R₁ S₁ x∈maximalIdeal S₁)
  (q37:IsSMulRegular R₁ x) (q36:IsSMulRegular S₁ (algebraMap R₁ S₁ x))
  (q4 :
   let R₀ := R₁ ⧸ span {x};let S₀ := S₁ ⧸ span {algebraMap R₁ S₁ x}
   let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {x})
    ((Ideal.Quotient.mk (span {algebraMap R₁ S₁ x})).comp (algebraMap R₁ S₁))
    (fun a ha=>by
     obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
     exact Ideal.mul_mem_right _ _ (subset_span rfl))
   letI : Algebra R₀ S₀ := f₀.toAlgebra
   Module.Flat R₀ S₀) :
  Module.Flat R₁ S₁ := by
 let R₀ := R₁ ⧸ span {x};let S₀ := S₁ ⧸ span {algebraMap R₁ S₁ x}
 let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {x})
  ((Ideal.Quotient.mk (span {algebraMap R₁ S₁ x})).comp (algebraMap R₁ S₁))
  (fun a ha=>by
   obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
   exact Ideal.mul_mem_right _ _ (subset_span rfl))
 let : Algebra R₀ S₀ := f₀.toAlgebra;have : Module.Flat R₀ S₀ := q4
 have q10:Subsingleton (z56 R₁ S₁ R₀ 1):=by
  let q25:R₁ →ₗ[R₁] R₁ := x•LinearMap.id;have q5:Injective q25:=q37;have q11:Surjective (span {x}).mkQ:=Submodule.mkQ_surjective _
  have q34:LinearMap.range q25=LinearMap.ker (span {x}).mkQ:=by
   rw [Submodule.ker_mkQ];ext r;simp only [LinearMap.mem_range,q25,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,mem_span_singleton,dvd_def]
   exact ⟨fun ⟨a,ha⟩=>⟨a,ha.symm⟩,fun ⟨a,ha⟩=>⟨a,ha.symm⟩⟩
  obtain ⟨δ,h1,_,h3⟩:=z63 S₁ q25 (span {x}).mkQ q5 q11 q34;have : Subsingleton (z56 R₁ S₁ R₁ 1):=z61 S₁ R₁ 0
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hδ0 : δ 0 z=0:=by
   apply (z59 R₁ S₁ R₁).injective;rw [map_zero];apply (TensorProduct.rid R₁ S₁).injective;rw [map_zero];apply q36;dsimp only;rw [smul_eq_mul,smul_eq_mul,mul_zero];have q30:z57 S₁ q25 0 (δ 0 z)=0:=(h1 0 (δ 0 z)).mpr ⟨z,rfl⟩;have h2:=congrArg (TensorProduct.rid R₁ S₁ ∘ z59 R₁ S₁ R₁) q30;simp only [Function.comp_apply,map_zero,z60] at h2
   have h3':∀ t:S₁ ⊗[R₁] R₁,
     TensorProduct.rid R₁ S₁ (LinearMap.lTensor S₁ q25 t)=algebraMap R₁ S₁ x*TensorProduct.rid R₁ S₁ t:=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul s r =>
     rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,TensorProduct.rid_tmul];change (x*r)•s=algebraMap R₁ S₁ x*(r•s);rw [Algebra.smul_def,Algebra.smul_def,map_mul];ring
    | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂,mul_add]
   rw [← h3'];exact h2
  obtain ⟨w,hw⟩:=(h3 0 z).mp hδ0;rw [← hw,Subsingleton.elim w 0,map_zero]
 have q2:∀ m : ℕ,Subsingleton (z56 R₁ S₁ (Fin m→R₀) 1):=by
  intro m
  induction m with
  | zero =>
   have : Module.Projective R₁ (Fin 0→R₀) :=
    Module.Projective.of_split (0:(Fin 0→R₀) →ₗ[R₁] (Fin 0→R₁)) 0
     (by ext f i;exact Fin.elim0 i)
   exact z61 S₁ (Fin 0→R₀) 0
  | succ m ih =>
   let i0:R₀ →ₗ[R₁] (Fin (m+1)→R₀) :=
    {
     toFun:=fun a=>Fin.cons a 0
     map_add':=fun a b=>by ext i;refine Fin.cases rfl (fun _=>by simp) i
     map_smul':=fun r a=>by ext i;refine Fin.cases rfl (fun _=>by simp) i }
   let p0:(Fin (m+1)→R₀) →ₗ[R₁] (Fin m→R₀) :=
    {
     toFun:=fun f j=>f j.succ
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
   have hi0:Injective i0:=fun a b h=>congrFun h 0
   have hp0:Surjective p0:=fun f=>⟨Fin.cons 0 f,by ext j;rfl⟩
   have q34:LinearMap.range i0=LinearMap.ker p0:=by
    ext f;simp only [LinearMap.mem_range,LinearMap.mem_ker,i0,p0,LinearMap.coe_mk,AddHom.coe_mk];constructor
    · rintro ⟨a,rfl⟩;ext j;rfl
    ·
     intro hf;refine ⟨f 0,?_⟩;ext i
     refine Fin.cases rfl (fun j => ?_) i
     exact (congrFun hf j).symm
   obtain ⟨_,_,h2,_⟩:=z63 S₁ i0 p0 hi0 hp0 q34
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   have hpz:z57 S₁ p0 1 z=0:=Subsingleton.elim _ 0;obtain ⟨w,rfl⟩:=(h2 1 z).mp hpz;rw [Subsingleton.elim w 0,map_zero]
 have q3:∀ (M:Type) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],(∀ m:M,x•m=0)→Subsingleton (z56 R₁ S₁ M 1):=by
  intro M _ _ _ hMx
  let : Module R₀ M :=
   {
    smul:=fun r m=>Quotient.liftOn' r (fun a=>a•m) (fun a b hab=>by
     have q33:b - a∈span {x}:=by
      simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
     obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
     have hba:b=a+x*c:=by rw [← hc];ring
     rw [hba,add_smul,mul_comm,mul_smul,hMx,smul_zero,add_zero])
    one_smul:=fun m=>one_smul R₁ m
    mul_smul:=fun r s m=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b m
    smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
    smul_add:=fun r m₁ m₂=>Quotient.inductionOn' r fun a=>smul_add a m₁ m₂
    add_smul:=fun r s m=>Quotient.inductionOn₂' r s fun a b=>add_smul a b m
    zero_smul:=fun m=>zero_smul R₁ m }
  have : IsScalarTower R₁ R₀ M:=⟨fun a r m=>Quotient.inductionOn' r fun b=>mul_smul a b m⟩
  obtain ⟨T,hT⟩:=Module.Finite.fg_top (R:=R₁) (M:=M);let m:=T.card;let eT:Fin m ≃ T:=(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let pM:(Fin m→R₀) →ₗ[R₀] M :=
   {
    toFun:=fun g => ∑ i:Fin m,g i•(eT i:M)
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun r g=>by simp [Finset.smul_sum,mul_smul] }
  have q13:Surjective pM:=fun y=>by
   have hy:y∈Submodule.span R₁ (T:Set M):=hT▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hy;obtain ⟨c,_,rfl⟩:=hy
   refine ⟨fun i=>Ideal.Quotient.mk (span {x}) (c (eT i).1),?_⟩
   change ∑ i:Fin m,c (eT i).1•(eT i:M) = ∑ t∈T,c t•t
   rw [← Finset.sum_coe_sort T (fun t=>c t•t)]
   exact Fintype.sum_equiv eT _ _ fun _=>rfl
  let K:=LinearMap.ker pM;let iK:K →ₗ[R₀] (Fin m→R₀):=K.subtype;have q18:Injective iK:=Subtype.val_injective;let iK₁ : K →ₗ[R₁] (Fin m→R₀):=iK.restrictScalars R₁;let pM₁ : (Fin m→R₀) →ₗ[R₁] M:=pM.restrictScalars R₁
  have q34:LinearMap.range iK₁ = LinearMap.ker pM₁ := by
   ext g
   exact ⟨fun ⟨⟨y,hy⟩,h⟩=>h▸hy,fun hg=>⟨⟨g,hg⟩,rfl⟩⟩
  obtain ⟨δ,h1,_,h3⟩:=z63 S₁ iK₁ pM₁ q18 q13 q34;have : Subsingleton (z56 R₁ S₁ (Fin m→R₀) 1):=q2 m
  have q1:Injective (LinearMap.lTensor S₁ iK₁):=by
   have q8:∀ (N:Type) [AddCommGroup N] [Module R₁ N] [Module R₀ N] [IsScalarTower R₁ R₀ N],
     ∃ e:(S₁ ⊗[R₁] N) ≃ₗ[R₁] (S₀ ⊗[R₀] N),∀ (s:S₁) (n:N),e (s ⊗ₜ[R₁] n)=Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n:=by
    intro N _ _ _ _
    let fwd:(S₁ ⊗[R₁] N) →ₗ[R₁] (S₀ ⊗[R₀] N) :=
     TensorProduct.lift
      {
       toFun:=fun s =>
        {
         toFun:=fun n=>Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n
         map_add':=fun n₁ n₂=>tmul_add _ _ _
         map_smul':=fun r n=>by
          change Ideal.Quotient.mk _ s ⊗ₜ[R₀] (r•n)=r•(Ideal.Quotient.mk _ s ⊗ₜ[R₀] n);rw [← algebraMap_smul R₀ r n,TensorProduct.tmul_smul];have hL:(algebraMap R₁ R₀ r)•(Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n)=((algebraMap R₁ R₀ r)•Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s) ⊗ₜ[R₀] n:=(smul_tmul' _ _ _).symm
          have hR:r•(Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s ⊗ₜ[R₀] n)=(r•Ideal.Quotient.mk (span {algebraMap R₁ S₁ x}) s) ⊗ₜ[R₀] n:=(smul_tmul' _ _ _).symm;rw [hL,hR];congr 1;rw [Algebra.smul_def,Algebra.smul_def]
          rfl }
       map_add':=fun s₁ s₂=>by ext n;simp [add_tmul]
       map_smul':=fun r s=>by
        ext n;let mkS:S₁ →+* S₀ := Ideal.Quotient.mk (span {algebraMap R₁ S₁ x});change mkS (r•s) ⊗ₜ[R₀] n=r•(mkS s ⊗ₜ[R₀] n)
        have h1:mkS (r•s)=r•mkS s:=by
         rw [Algebra.smul_def,map_mul,Algebra.smul_def];rfl
        rw [h1,smul_tmul'] }
    have hxt:∀ t':S₁ ⊗[R₁] N,x•t'=0:=fun t'=>by
     induction t' using TensorProduct.induction_on with
     | zero=>simp
     | tmul s n =>
      rw [← TensorProduct.tmul_smul,← algebraMap_smul R₀ x n];have hx0:algebraMap R₁ R₀ x=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl);rw [hx0,zero_smul,tmul_zero]
     | add t₁ t₂ ih₁ ih₂=>rw [smul_add,ih₁,ih₂,add_zero]
    let : Module R₀ (S₁ ⊗[R₁] N) :=
     {
      smul:=fun r t=>Quotient.liftOn' r (fun a=>a•t) (fun a b hab=>by
       have q33:b - a∈span {x}:=by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
       obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
       have hba:b=a+x*c:=by rw [← hc];ring
       rw [hba,add_smul,mul_comm,mul_smul,hxt,smul_zero,add_zero])
      one_smul:=fun t=>one_smul R₁ t
      mul_smul:=fun r s t=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b t
      smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
      smul_add:=fun r t₁ t₂=>Quotient.inductionOn' r fun a=>smul_add a t₁ t₂
      add_smul:=fun r s t=>Quotient.inductionOn₂' r s fun a b=>add_smul a b t
      zero_smul:=fun t=>zero_smul R₁ t }
    have : IsScalarTower R₁ R₀ (S₁ ⊗[R₁] N):=⟨fun a r t=>Quotient.inductionOn' r fun b=>mul_smul a b t⟩
    let q31:S₁ →ₗ[R₁] (N →ₗ[R₀] (S₁ ⊗[R₁] N)) :=
     {
      toFun:=fun s =>
       {
        toFun:=fun n=>s ⊗ₜ[R₁] n
        map_add':=fun n₁ n₂=>tmul_add s n₁ n₂
        map_smul':=fun r n=>Quotient.inductionOn' r fun a=>by
         change s ⊗ₜ[R₁] (algebraMap R₁ R₀ a•n)=a•(s ⊗ₜ[R₁] n)
         rw [algebraMap_smul,TensorProduct.tmul_smul] }
      map_add':=fun s₁ s₂=>by ext n;exact add_tmul s₁ s₂ n
      map_smul':=fun a s=>by
       ext n;change (a•s) ⊗ₜ[R₁] n=a•(s ⊗ₜ[R₁] n)
       rw [smul_tmul'] }
    let q20:S₀ →ₗ[R₀] (N →ₗ[R₀] (S₁ ⊗[R₁] N)) :=
     {
      toFun:=fun s0=>Quotient.liftOn' s0 (fun s=>q31 s) (fun s₁ s₂ hs=>by
       have q33:s₂ - s₁ ∈ span {algebraMap R₁ S₁ x}:=by
        simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hs
       obtain ⟨c,hc⟩:=mem_span_singleton.mp q33
       have hs2:s₂ = s₁ + algebraMap R₁ S₁ x*c:=by rw [← hc];ring
       ext n;change s₁ ⊗ₜ[R₁] n=s₂ ⊗ₜ[R₁] n;rw [hs2,add_tmul,← Algebra.smul_def,smul_tmul,← algebraMap_smul R₀ x n];have hx0:algebraMap R₁ R₀ x=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
       rw [hx0,zero_smul,tmul_zero,add_zero])
      map_add':=fun s₁ s₂=>Quotient.inductionOn₂' s₁ s₂ fun a b=>by
       ext n;exact add_tmul a b n
      map_smul':=fun r s0=>Quotient.inductionOn₂' r s0 fun a s=>by
       ext n;change (algebraMap R₁ S₁ a*s) ⊗ₜ[R₁] n=a•(s ⊗ₜ[R₁] n)
       rw [← Algebra.smul_def,smul_tmul'] }
    let bwd:(S₀ ⊗[R₀] N) →ₗ[R₀] (S₁ ⊗[R₁] N):=TensorProduct.lift q20
    let bwd₁ : (S₀ ⊗[R₀] N) →ₗ[R₁] (S₁ ⊗[R₁] N) :=
     {
      toFun:=bwd
      map_add':=bwd.map_add
      map_smul':=fun a t=>by
       induction t using TensorProduct.induction_on with
       | zero=>simp
       | tmul s0 n =>
        refine Quotient.inductionOn' s0 fun s => ?_
        change bwd ((Ideal.Quotient.mk _ (a•s)) ⊗ₜ[R₀] n)=a•(s ⊗ₜ[R₁] n);exact smul_tmul' a s n
       | add t₁ t₂ ih₁ ih₂=>simp [map_add,smul_add,ih₁,ih₂] }
    refine ⟨LinearEquiv.ofLinearMap fwd bwd₁ ?_ ?_,fun s n=>rfl⟩
    ·
     ext t
     induction t using TensorProduct.induction_on with
     | zero=>simp
     | tmul s0 n=>refine Quotient.inductionOn' s0 fun s=>rfl
     | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
    ·
     apply TensorProduct.ext';intro s n;rfl
   obtain ⟨eK,heK⟩:=q8 K;obtain ⟨eF,heF⟩:=q8 (Fin m→R₀)
   have q32:∀ t:S₁ ⊗[R₁] K,eF (LinearMap.lTensor S₁ iK₁ t)=LinearMap.lTensor S₀ iK (eK t):=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>simp
    | tmul s k=>simp [heK,heF,iK₁]
    | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
   intro t₁ t₂ ht;apply eK.injective;apply Module.Flat.lTensor_preserves_injective_linearMap iK q18;rw [← q32,← q32,ht]
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hδ0 : δ 0 z=0:=by
   apply (z59 R₁ S₁ K).injective;rw [map_zero];apply q1;rw [map_zero,← z60];have q30:z57 S₁ iK₁ 0 (δ 0 z)=0:=(h1 0 (δ 0 z)).mpr ⟨z,rfl⟩;rw [q30,map_zero]
  obtain ⟨w,hw⟩:=(h3 0 z).mp hδ0;rw [← hw,Subsingleton.elim w 0,map_zero]
 have q0:∀ (k : ℕ) (M:Type) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],(∀ m:M,(x ^ k)•m=0)→Subsingleton (z56 R₁ S₁ M 1):=by
  intro k
  induction k with
  | zero =>
   intro M _ _ _ hM0
   have : Subsingleton M:=subsingleton_iff_forall_eq 0 |>.mpr fun m=>by
    simpa using hM0 m
   have : Module.Projective R₁ M:=Module.Projective.of_split (0:M →ₗ[R₁] (Fin 0→R₁)) 0 (by ext m;exact Subsingleton.elim _ _);exact z61 S₁ M 0
  | succ k ih =>
   intro M _ _ _ hMk;let N:Submodule R₁ M:=LinearMap.range (x•LinearMap.id (R:=R₁) (M:=M));have : Module.Finite R₁ N:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
   have hNk:∀ y:N,(x ^ k)•y=0:=fun ⟨y,hy⟩=>by
    apply Subtype.ext;obtain ⟨m,rfl⟩:=hy;change (x ^ k)•(x•m)=0;rw [← mul_smul,← pow_succ];exact hMk m
   have hQx:∀ q:M⧸N,x•q=0:=fun q=>by
    obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective N q
    change Submodule.Quotient.mk (p:=N) (x•m)=0
    rw [Submodule.Quotient.mk_eq_zero];exact ⟨m,rfl⟩
   have : Subsingleton (z56 R₁ S₁ N 1):=ih N hNk;have : Subsingleton (z56 R₁ S₁ (M⧸N) 1):=q3 (M⧸N) hQx
   obtain ⟨_,_,h2,_⟩:=z63 S₁ N.subtype N.mkQ
    Subtype.val_injective (Submodule.mkQ_surjective N)
    (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   obtain ⟨w,rfl⟩:=(h2 1 z).mp (Subsingleton.elim _ 0);rw [Subsingleton.elim w 0,map_zero]
 have q12:∀ (M:Type) [AddCommGroup M] [Module R₁ M] [Module.Finite R₁ M],Subsingleton (z56 R₁ S₁ M 1):=by
  intro M _ _ _
  let M0:Submodule R₁ M :=
   {
    carrier:={ m:M | ∃ k : ℕ,(x ^ k)•m=0 }
    add_mem':=fun {a b} ⟨ka,hka⟩ ⟨kb,hkb⟩=>⟨ka+kb,by
     rw [smul_add,pow_add,mul_smul,mul_smul,hkb,smul_zero,add_zero,smul_comm,hka,smul_zero]⟩
    zero_mem':=⟨0,by simp⟩
    smul_mem':=fun r {a} ⟨k,hk⟩=>⟨k,by rw [smul_comm,hk,smul_zero]⟩ }
  have : Module.Finite R₁ M0:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M0);obtain ⟨U,hU⟩:=Module.Finite.fg_top (R:=R₁) (M:=M0)
  let Nmax : ℕ := U.sup fun u=>u.2.choose
  have q9:∀ u:M0,(x ^ Nmax)•u=0:=fun u=>by
   have hu:u∈Submodule.span R₁ (U:Set M0):=hU▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hu;obtain ⟨c,_,rfl⟩:=hu;rw [Finset.smul_sum]
   refine Finset.sum_eq_zero fun v hv => ?_
   rw [smul_comm]
   have hle:v.2.choose ≤ Nmax:=Finset.le_sup (f:=fun w:M0=>w.2.choose) hv
   have h0:(x ^ Nmax)•v=0:=by
    apply Subtype.ext;change (x ^ Nmax)•(v:M)=0;rw [← Nat.sub_add_cancel hle,pow_add,mul_smul,v.2.choose_spec,smul_zero]
   rw [h0,smul_zero]
  have : Subsingleton (z56 R₁ S₁ M0 1):=q0 Nmax M0 q9;let Mbar:=M⧸M0
  have q15:Injective (x•LinearMap.id (R:=R₁) (M:=Mbar)):=by
   rw [injective_iff_map_eq_zero];intro q hq;obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective M0 q
   change Submodule.Quotient.mk (p:=M0) (x•m)=0 at hq
   rw [Submodule.Quotient.mk_eq_zero] at hq;obtain ⟨k,hk⟩:=hq;rw [Submodule.Quotient.mk_eq_zero]
   refine ⟨k+1,?_⟩
   rw [pow_succ,mul_smul];exact hk
  have q6:Subsingleton (z56 R₁ S₁ Mbar 1):=by
   let q29:Submodule R₁ Mbar:=LinearMap.range (x•LinearMap.id (R:=R₁) (M:=Mbar));let Qbar:=Mbar⧸q29
   have q16:∀ q:Qbar,x•q=0:=fun q=>by
    obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective q29 q
    change Submodule.Quotient.mk (p:=q29) (x•m)=0
    rw [Submodule.Quotient.mk_eq_zero];exact ⟨m,rfl⟩
   have : Subsingleton (z56 R₁ S₁ Qbar 1):=q3 Qbar q16;have q21:LinearMap.range (x•LinearMap.id (R:=R₁) (M:=Mbar))=LinearMap.ker q29.mkQ:=(Submodule.ker_mkQ q29).symm
   obtain ⟨_,_,h2_x,_⟩:=z63 S₁ (x•LinearMap.id (R:=R₁) (M:=Mbar))
    q29.mkQ q15 (Submodule.mkQ_surjective q29) q21
   have q17:Surjective (fun z:z56 R₁ S₁ Mbar 1=>x•z):=fun z=>by
    obtain ⟨w,hw⟩:=(h2_x 1 z).mp (Subsingleton.elim _ 0);exact ⟨w,(z64 S₁ Mbar x 1 w).symm.trans hw⟩
   obtain ⟨Tm,hTm⟩:=Module.Finite.fg_top (R:=R₁) (M:=Mbar);let r:=Tm.card;let eTm:Fin r ≃ Tm:=(Fintype.equivFinOfCardEq (Fintype.card_coe Tm)).symm
   let pF:(Fin r→R₁) →ₗ[R₁] Mbar :=
    {
     toFun:=fun g => ∑ i:Fin r,g i•(eTm i:Mbar)
     map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
     map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
   have q7:Surjective pF:=fun y=>by
    have hy:y∈Submodule.span R₁ (Tm:Set Mbar):=hTm▸Submodule.mem_top;rw [Submodule.mem_span_finset] at hy;obtain ⟨c,_,rfl⟩:=hy
    refine ⟨fun i=>c (eTm i).1,?_⟩
    change ∑ i:Fin r,c (eTm i).1•(eTm i:Mbar) = ∑ t∈Tm,c t•t
    rw [← Finset.sum_coe_sort Tm (fun t=>c t•t)]
    exact Fintype.sum_equiv eTm _ _ fun _=>rfl
   let L:=LinearMap.ker pF;have : Module.Finite R₁ L:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
   obtain ⟨δF,hF1,_,hF3⟩:=z63 S₁ L.subtype pF
    Subtype.val_injective q7 (Submodule.range_subtype L)
   have : Subsingleton (z56 R₁ S₁ (Fin r→R₁) 1):=z61 S₁ (Fin r→R₁) 0
   have hδF_inj:Injective (δF 0):=by
    rw [injective_iff_map_eq_zero];intro z hz;obtain ⟨w,rfl⟩:=(hF3 0 z).mp hz;rw [Subsingleton.elim w 0,map_zero]
   let q26:(S₁ ⊗[R₁] L) →ₗ[S₁] (S₁ ⊗[R₁] (Fin r→R₁)):=LinearMap.baseChange S₁ L.subtype;let K':Submodule S₁ (S₁ ⊗[R₁] L):=LinearMap.ker q26;have : Module.Finite S₁ (S₁ ⊗[R₁] L):=inferInstance;have q22:K'.FG:=IsNoetherian.noetherian K'
   have q23:K' ≤ maximalIdeal S₁ • K':=by
    intro t ht
    have q28:z57 S₁ L.subtype 0 ((z59 R₁ S₁ L).symm t)=0:=by
     apply (z59 R₁ S₁ (Fin r→R₁)).injective;rw [z60,LinearEquiv.apply_symm_apply,map_zero];exact ht
    obtain ⟨z,hz⟩:=(hF1 0 _).mp q28;obtain ⟨z',hz'⟩:=q17 z;dsimp only at hz';let t':S₁ ⊗[R₁] L:=z59 R₁ S₁ L (δF 0 z')
    have q14:t'∈K':=by
     change LinearMap.lTensor S₁ L.subtype (z59 R₁ S₁ L (δF 0 z'))=0;rw [← z60];have : z57 S₁ L.subtype 0 (δF 0 z')=0:=(hF1 0 (δF 0 z')).mpr ⟨z',rfl⟩;rw [this,map_zero]
    have q27:t=(algebraMap R₁ S₁ x)•t':=by
     rw [algebraMap_smul];change t=x•z59 R₁ S₁ L (δF 0 z');rw [← map_smul,← map_smul,hz',hz,LinearEquiv.apply_symm_apply]
    rw [q27];exact Submodule.smul_mem_smul q24 q14
   have q19:K' = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I:=maximalIdeal S₁) (N:=K') q22 q23
     (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
   refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
   apply hδF_inj;rw [map_zero];apply (z59 R₁ S₁ L).injective;rw [map_zero]
   have q35:z59 R₁ S₁ L (δF 0 z)∈K':=by
    change LinearMap.lTensor S₁ L.subtype (z59 R₁ S₁ L (δF 0 z))=0;rw [← z60];have : z57 S₁ L.subtype 0 (δF 0 z)=0:=(hF1 0 (δF 0 z)).mpr ⟨z,rfl⟩;rw [this,map_zero]
   rw [q19] at q35;exact q35
  obtain ⟨_,_,h2_M,_⟩:=z63 S₁ M0.subtype M0.mkQ
   Subtype.val_injective (Submodule.mkQ_surjective M0)
   (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  obtain ⟨w,rfl⟩:=(h2_M 1 z).mp (Subsingleton.elim _ 0);rw [Subsingleton.elim w 0,map_zero]
 rw [Module.Flat.iff_lTensor_injective'];intro I;have : Subsingleton (z56 R₁ S₁ (R₁ ⧸ I) 1):=q12 (R₁ ⧸ I)
 obtain ⟨δ,h1,_,_⟩:=z63 S₁ I.subtype I.mkQ
  Subtype.val_injective (Submodule.mkQ_surjective I)
  (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
 rw [injective_iff_map_eq_zero];intro t ht
 have h0:z57 S₁ I.subtype 0 ((z59 R₁ S₁ I).symm t)=0:=by
  apply (z59 R₁ S₁ R₁).injective;rw [z60,LinearEquiv.apply_symm_apply,map_zero];exact ht
 obtain ⟨w,hw⟩:=(h1 0 _).mp h0;rw [Subsingleton.elim w 0,map_zero] at hw;exact (z59 R₁ S₁ I).symm.injective (hw.symm.trans (map_zero _).symm)
private lemma z74 {R₀ S₀ A B:Type} [CommRing R₀] [CommRing S₀]
  [CommRing A] [CommRing B] [Algebra R₀ S₀] [Algebra A B] [Module.Flat A B]
  (eA:R₀ ≃+* A) (eB:S₀ ≃+* B)
  (q1:∀ r:R₀,eB (algebraMap R₀ S₀ r)=algebraMap A B (eA r)) :
  Module.Flat R₀ S₀ := by
 rw [Module.Flat.iff_lTensor_injective'];intro I;let IA:Ideal A:=I.map eA.toRingHom;have q0:Injective (LinearMap.lTensor B IA.subtype):=Module.Flat.lTensor_preserves_injective_linearMap IA.subtype Subtype.val_injective;let : Module R₀ IA:=Module.compHom IA eA.toRingHom;let : Module R₀ (B ⊗[A] IA):=Module.compHom (B ⊗[A] IA) eA.toRingHom
 let : Module A (S₀ ⊗[R₀] I):=Module.compHom (S₀ ⊗[R₀] I) eA.symm.toRingHom;let : Module R₀ (B ⊗[A] A):=Module.compHom (B ⊗[A] A) eA.toRingHom
 let eI:I ≃ₗ[R₀] IA :=
  {
   toFun:=fun x=>⟨eA x.1,mem_map_of_mem eA.toRingHom x.2⟩
   invFun:=fun y=>⟨eA.symm y.1,by
    obtain ⟨a,ha,hay⟩:=(mem_map_iff_of_surjective eA.toRingHom eA.surjective).mp y.2;have : eA.symm y.1=a:=eA.injective (by simpa using hay.symm)
    exact this▸ha⟩
   map_add':=fun _ _=>Subtype.ext (map_add eA _ _)
   map_smul':=fun r x=>Subtype.ext (map_mul eA r x.1)
   left_inv:=fun _=>Subtype.ext (eA.symm_apply_apply _)
   right_inv:=fun _=>Subtype.ext (eA.apply_symm_apply _) }
 let Φ₁ : (S₀ ⊗[R₀] I) →ₗ[R₀] (B ⊗[A] IA) :=
  TensorProduct.lift
   {
    toFun:=fun s0 =>
     {
      toFun:=fun x=>eB s0 ⊗ₜ[A] eI x
      map_add':=fun x₁ x₂=>by rw [map_add,tmul_add]
      map_smul':=fun r0 x=>by
       rw [RingHom.id_apply,map_smul eI]
       exact TensorProduct.tmul_smul (eA r0) (eB s0) (eI x) }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro x;exact (congrArg (· ⊗ₜ[A] eI x) (map_add eB s₁ s₂)).trans (add_tmul _ _ _)
    map_smul':=fun r0 s0=>by
     apply LinearMap.ext;intro x;change eB (r0•s0) ⊗ₜ[A] eI x=eA r0•(eB s0 ⊗ₜ[A] eI x);rw [Algebra.smul_def,map_mul,q1,← Algebra.smul_def]
     exact smul_tmul' (eA r0) (eB s0) (eI x) }
 let Ψ₁ : (B ⊗[A] IA) →ₗ[A] (S₀ ⊗[R₀] I) :=
  TensorProduct.lift
   {
    toFun:=fun b =>
     {
      toFun:=fun y=>eB.symm b ⊗ₜ[R₀] eI.symm y
      map_add':=fun y₁ y₂=>by rw [map_add,tmul_add]
      map_smul':=fun a y=>by
       have hsm:eI.symm (a•y)=eA.symm a•eI.symm y:=by
        apply Subtype.ext;exact map_mul eA.symm a y.1
       change eB.symm b ⊗ₜ[R₀] eI.symm (a•y)=eA.symm a•(eB.symm b ⊗ₜ[R₀] eI.symm y);rw [hsm]
       exact TensorProduct.tmul_smul (eA.symm a) (eB.symm b) (eI.symm y) }
    map_add':=fun b₁ b₂=>by
     apply LinearMap.ext;intro y;exact (congrArg (· ⊗ₜ[R₀] eI.symm y) (map_add eB.symm b₁ b₂)).trans (add_tmul _ _ _)
    map_smul':=fun a b=>by
     apply LinearMap.ext;intro y;change eB.symm (a•b) ⊗ₜ[R₀] eI.symm y=eA.symm a•(eB.symm b ⊗ₜ[R₀] eI.symm y)
     have hfa:eB.symm (algebraMap A B a)=algebraMap R₀ S₀ (eA.symm a):=by
      apply eB.injective;rw [eB.apply_symm_apply,q1,eA.apply_symm_apply]
     rw [Algebra.smul_def,map_mul,hfa,← Algebra.smul_def]
     exact smul_tmul' (eA.symm a) (eB.symm b) (eI.symm y) }
 have hΨΦ : ∀ t:S₀ ⊗[R₀] I,Ψ₁ (Φ₁ t)=t:=fun t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul s0 x =>
   change eB.symm (eB s0) ⊗ₜ[R₀] eI.symm (eI x)=s0 ⊗ₜ[R₀] x;rw [eB.symm_apply_apply,eI.symm_apply_apply]
  | add t₁ t₂ ih₁ ih₂=>rw [map_add,map_add,ih₁,ih₂]
 let Φ₂ : (S₀ ⊗[R₀] R₀) →ₗ[R₀] (B ⊗[A] A) :=
  TensorProduct.lift
   {
    toFun:=fun s0 =>
     {
      toFun:=fun r0=>eB s0 ⊗ₜ[A] eA r0
      map_add':=fun x₁ x₂=>by rw [map_add,tmul_add]
      map_smul':=fun r x=>by
       change eB s0 ⊗ₜ[A] eA (r*x)=eA r•(eB s0 ⊗ₜ[A] eA x);rw [map_mul,← smul_eq_mul]
       exact TensorProduct.tmul_smul (eA r) (eB s0) (eA x) }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro x;exact (congrArg (· ⊗ₜ[A] eA x) (map_add eB s₁ s₂)).trans (add_tmul _ _ _)
    map_smul':=fun r s0=>by
     apply LinearMap.ext;intro x;change eB (r•s0) ⊗ₜ[A] eA x=eA r•(eB s0 ⊗ₜ[A] eA x);rw [Algebra.smul_def,map_mul,q1,← Algebra.smul_def]
     exact smul_tmul' (eA r) (eB s0) (eA x) }
 have hsq:∀ t:S₀ ⊗[R₀] I,Φ₂ (LinearMap.lTensor S₀ I.subtype t)=LinearMap.lTensor B IA.subtype (Φ₁ t):=fun t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul s0 x=>rfl
  | add t₁ t₂ ih₁ ih₂=>rw [map_add,map_add,map_add,map_add,ih₁,ih₂]
 intro t₁ t₂ ht
 have h1:LinearMap.lTensor B IA.subtype (Φ₁ t₁)=LinearMap.lTensor B IA.subtype (Φ₁ t₂):=by
  rw [← hsq,← hsq,ht]
 have h2 : Φ₁ t₁ = Φ₁ t₂ := q0 h1;rw [← hΨΦ t₁,← hΨΦ t₂,h2]
lemma z76 {A B:Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
  (f:A →+* B) (q4:∀ a∈maximalIdeal A,f a∈maximalIdeal B)
  (q5:letI : Algebra A B:=f.toAlgebra;Module.Flat A B) :
  letI : Algebra (PowerSeries A) (PowerSeries B):=(PowerSeries.map f).toAlgebra
  Module.Flat (PowerSeries A) (PowerSeries B):=by
 let : Algebra A B:=f.toAlgebra;let : Algebra (PowerSeries A) (PowerSeries B):=(PowerSeries.map f).toAlgebra;have : Module.Flat A B:=q5
 have q3:algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X ∈
   maximalIdeal (PowerSeries B):=by
  change PowerSeries.map f PowerSeries.X∈maximalIdeal (PowerSeries B);rw [PowerSeries.map_X];exact z4
 have q1:∀ (C:Type) [CommRing C],IsSMulRegular (PowerSeries C) (PowerSeries.X:PowerSeries C):=by
  intro C _ a b hab;ext k;have hk:=congrArg (PowerSeries.coeff (k+1)) hab;simpa [smul_eq_mul,PowerSeries.coeff_succ_X_mul] using hk
 have q7:IsSMulRegular (PowerSeries B) (algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X):=by
  change IsSMulRegular (PowerSeries B) (PowerSeries.map f PowerSeries.X);rw [PowerSeries.map_X];exact q1 B
 refine z73 PowerSeries.X q3 (q1 A) q7 ?_
 have q0:∀ (C:Type) [CommRing C],RingHom.ker (PowerSeries.constantCoeff (R:=C))=span {(PowerSeries.X:PowerSeries C)}:=by
  intro C _
  refine le_antisymm ?_ ?_
  ·
   intro F hF;rw [RingHom.mem_ker] at hF
   have h1:=z6 1 F (fun i hi=>by
    have hi0:i=0:=by omega
    subst hi0;simpa using hF)
   simpa using h1
  · rw [span_singleton_le_iff_mem,RingHom.mem_ker,PowerSeries.constantCoeff_X]
 let eA:(PowerSeries A⧸span {(PowerSeries.X:PowerSeries A)}) ≃+* A :=
  (Ideal.quotEquivOfEq (q0 A).symm).trans
   (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
 have q2:span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X} = span {(PowerSeries.X:PowerSeries B)}:=by
  change span {PowerSeries.map f PowerSeries.X} = _;rw [PowerSeries.map_X]
 let eB:(PowerSeries B⧸span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X}) ≃+* B :=
  (Ideal.quotEquivOfEq q2).trans
   ((Ideal.quotEquivOfEq (q0 B).symm).trans
    (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj))
 let R₀ := PowerSeries A⧸span {(PowerSeries.X:PowerSeries A)};let S₀ := PowerSeries B⧸span {algebraMap (PowerSeries A) (PowerSeries B) PowerSeries.X}
 let f₀ : R₀ →+* S₀ := Ideal.Quotient.lift (span {PowerSeries.X})
  ((Ideal.Quotient.mk _).comp (algebraMap (PowerSeries A) (PowerSeries B)))
  (fun a ha=>by
   obtain ⟨r,rfl⟩:=mem_span_singleton.mp ha;rw [RingHom.comp_apply,map_mul,Ideal.Quotient.eq_zero_iff_mem]
   exact Ideal.mul_mem_right _ _ (subset_span rfl))
 let : Algebra R₀ S₀ := f₀.toAlgebra
 have q6:∀ r0:R₀,eB (algebraMap R₀ S₀ r0)=algebraMap A B (eA r0):=fun r0=>by
  obtain ⟨F,rfl⟩:=Ideal.Quotient.mk_surjective r0;change PowerSeries.constantCoeff (PowerSeries.map f F)=f (PowerSeries.constantCoeff F);rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff]
 exact z74 eA eB q6
lemma z77_field {K D : Type} [Field K]
    [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (f : K →+* D) :
    ∀ n : ℕ,
      letI : Algebra (z0 K n) (z0 D n) := (z15 f n).toAlgebra
      Module.Flat (z0 K n) (z0 D n) := by
  have q2 : ∀ c ∈ maximalIdeal K, f c ∈ maximalIdeal D := fun c hc => by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hc
    rw [hc, map_zero]
    exact zero_mem (maximalIdeal D)
  intro n
  induction n with
  | zero =>
    dsimp only [z0, z15]
    letI : Algebra K D := f.toAlgebra
    infer_instance
  | succ n ih =>
    exact z76 (z15 f n) (fun a ha => z23 q2 n ha) ih
end TorAndFlatness
section KoszulComplex
open CategoryTheory
lemma z78 {R:Type} [CommRing R]
  (K:ChainComplex (ModuleCat.{0} R) ℕ) :
  Nonempty (K.homology 0 ≃ₗ[R] (K.X 0⧸LinearMap.range (K.d 1 0).hom)):=by
 have hg0:(K.sc' 1 0 0).g=0:=K.shape 0 0 (by simp);have _:IsIso (K.sc' 1 0 0).homologyι := ShortComplex.isIso_homologyι (K.sc' 1 0 0) hg0;let e1:K.homology 0 ≅ (K.sc' 1 0 0).homology:=K.homologyIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero;let e2:(K.sc' 1 0 0).homology ≅ (K.sc' 1 0 0).opcycles:=asIso (K.sc' 1 0 0).homologyι
 let e3:(K.sc' 1 0 0).opcycles ≅ ModuleCat.of R (K.X 0⧸LinearMap.range (K.d 1 0).hom):=(K.sc' 1 0 0).moduleCatOpcyclesIso;exact ⟨(e1 ≪≫ e2 ≪≫ e3).toLinearEquiv⟩
lemma z79 {R:Type} [CommRing R]
  (K:ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) :
  Nonempty (K.homology (k+1) ≃ₗ[R]
   (LinearMap.ker (K.d (k+1) k).hom ⧸
    (LinearMap.range (K.d (k+2) (k+1)).hom).comap
     (LinearMap.ker (K.d (k+1) k).hom).subtype)):=by
 let eH:K.homology (k+1) ≅ (K.sc' (k+2) (k+1) k).moduleCatLeftHomologyData.H :=
  K.homologyIsoSc' (k+2) (k+1) k (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k) ≪≫
   (K.sc' (k+2) (k+1) k).moduleCatHomologyIso
 have q0:(LinearMap.range (K.d (k+2) (k+1)).hom).comap
   (LinearMap.ker (K.d (k+1) k).hom).subtype =
   LinearMap.range (K.sc' (k+2) (k+1) k).moduleCatToCycles:=by
  ext ⟨y,hy⟩;constructor
  ·
   rintro ⟨a,ha⟩;exact ⟨a,Subtype.ext ha⟩
  ·
   rintro ⟨a,ha⟩;exact ⟨a,congrArg Subtype.val ha⟩
 exact ⟨eH.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ q0.symm)⟩
abbrev z80 (R M:Type) : List R → ℕ → Type
 | [],0=>M
 | [],_+1=>PUnit
 | _ :: zs,0=>z80 R M zs 0
 | _ :: zs,i+1=>z80 R M zs (i+1)×z80 R M zs i
instance instAddCommGroupKoszulObj (R M:Type) [AddCommGroup M] :
  ∀ (zs:List R) (k : ℕ),AddCommGroup (z80 R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>instAddCommGroupKoszulObj R M zs 0
 | _ :: zs,i+1 =>
  letI:=instAddCommGroupKoszulObj R M zs (i+1)
  letI:=instAddCommGroupKoszulObj R M zs i
  inferInstance
instance instModuleKoszulObj (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),Module R (z80 R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>instModuleKoszulObj R M zs 0
 | _ :: zs,i+1 =>
  letI:=instModuleKoszulObj R M zs (i+1)
  letI:=instModuleKoszulObj R M zs i
  inferInstance
def z81 (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R),z80 R M zs 0 ≃ₗ[R] M
 | []=>LinearEquiv.refl R M
 | _ :: zs=>z81 R M zs
def z82 (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),z80 R M zs (k+1) →ₗ[R] z80 R M zs k
 | [],_=>0
 | z :: zs,0 =>
  {
   toFun:=fun p=>z82 R M zs 0 p.1+z•p.2
   map_add':=fun p q=>by
    change z82 R M zs 0 (p.1+q.1)+z•(p.2+q.2)=(z82 R M zs 0 p.1+z•p.2)+(z82 R M zs 0 q.1+z•q.2);rw [map_add,smul_add];abel
   map_smul':=fun r p=>by
    change z82 R M zs 0 (r•p.1)+z•(r•p.2)=r•(z82 R M zs 0 p.1+z•p.2)
    rw [map_smul,smul_add,smul_comm] }
 | z :: zs,i+1 =>
  {
   toFun:=fun p=>(z82 R M zs (i+1) p.1+z•p.2,-(z82 R M zs i p.2))
   map_add':=fun p q=>by
    apply Prod.ext
    ·
     change z82 R M zs (i+1) (p.1+q.1)+z•(p.2+q.2)=(z82 R M zs (i+1) p.1+z•p.2)+(z82 R M zs (i+1) q.1+z•q.2);rw [map_add,smul_add];abel
    ·
     change -(z82 R M zs i (p.2+q.2)) = -(z82 R M zs i p.2) + -(z82 R M zs i q.2);rw [map_add,neg_add]
   map_smul':=fun r p=>by
    apply Prod.ext
    ·
     change z82 R M zs (i+1) (r•p.1)+z•(r•p.2)=r•(z82 R M zs (i+1) p.1+z•p.2);rw [map_smul,smul_add,smul_comm]
    ·
     change -(z82 R M zs i (r•p.2))=r • -(z82 R M zs i p.2)
     rw [map_smul,smul_neg] }
lemma z83 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (x:z80 R M zs (k+2)),z82 R M zs k (z82 R M zs (k+1) x)=0
 | [],_,_=>rfl
 | z :: zs,0,(a,b)=>by
  change z82 R M zs 0 (z82 R M zs 1 a+z•b)+z•(-(z82 R M zs 0 b))=0;rw [map_add,map_smul,z83 zs 0 a,zero_add,smul_neg,add_neg_cancel]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change z82 R M zs (i+1) (z82 R M zs (i+2) a+z•b)+z•(-(z82 R M zs (i+1) b))=0;rw [map_add,map_smul,z83 zs (i+1) a,zero_add,smul_neg,add_neg_cancel]
  ·
   change -(z82 R M zs i (-(z82 R M zs (i+1) b)))=0;rw [map_neg,z83 zs i b,neg_zero,neg_zero]
def z84 {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f:M →ₗ[R] N) :
  ∀ (zs:List R) (k : ℕ),z80 R M zs k →ₗ[R] z80 R N zs k
 | [],0=>f
 | [],_+1=>0
 | _ :: zs,0=>z84 f zs 0
 | _ :: zs,i+1=>LinearMap.prodMap (z84 f zs (i+1)) (z84 f zs i)
lemma z85 {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f:M →ₗ[R] N) :
  ∀ (zs:List R) (k : ℕ) (x:z80 R M zs (k+1)),z84 f zs k (z82 R M zs k x)=z82 R N zs k (z84 f zs (k+1) x)
 | [],_,_=>by simp [z82,z84]
 | z :: zs,0,(a,b)=>by
  change z84 f zs 0 (z82 R M zs 0 a+z•b)=z82 R N zs 0 (z84 f zs 1 a)+z•z84 f zs 0 b;rw [map_add,map_smul,z85 f zs 0 a]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change z84 f zs (i+1) (z82 R M zs (i+1) a+z•b)=z82 R N zs (i+1) (z84 f zs (i+2) a)+z•z84 f zs (i+1) b;rw [map_add,map_smul,z85 f zs (i+1) a]
  ·
   change z84 f zs i (-(z82 R M zs i b)) = -(z82 R N zs i (z84 f zs (i+1) b));rw [map_neg,z85 f zs i b]
lemma z86 {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f:M →ₗ[R] N} (hf:Injective f) :
  ∀ (zs:List R) (k : ℕ),Injective (z84 f zs k)
 | [],0=>hf
 | [],_+1=>fun _ _ _=>rfl
 | _ :: zs,0=>z86 hf zs 0
 | _ :: zs,i+1=>Prod.map_injective.mpr
   ⟨z86 hf zs (i+1),z86 hf zs i⟩
lemma z87 {R M N:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {f:M →ₗ[R] N} (hf:Surjective f) :
  ∀ (zs:List R) (k : ℕ),Surjective (z84 f zs k)
 | [],0=>hf
 | [],_+1=>fun _=>⟨PUnit.unit,rfl⟩
 | _ :: zs,0=>z87 hf zs 0
 | _ :: zs,i+1=>Prod.map_surjective.mpr
   ⟨z87 hf zs (i+1),z87 hf zs i⟩
lemma z88 {R A B C:Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {i:A →ₗ[R] B} {p:B →ₗ[R] C} (hip:LinearMap.range i=LinearMap.ker p) :
  ∀ (zs:List R) (k : ℕ),LinearMap.range (z84 i zs k)=LinearMap.ker (z84 p zs k)
 | [],0=>hip
 | [],_+1=>by ext ⟨⟩;simp [z84]
 | _ :: zs,0=>z88 hip zs 0
 | _ :: zs,k+1=>by
  have h1:=z88 hip zs (k+1);have h2:=z88 hip zs k;ext ⟨b₁,b₂⟩;simp only [LinearMap.mem_range,LinearMap.mem_ker,z84,LinearMap.prodMap_apply,Prod.mk.injEq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero];constructor
  ·
   rintro ⟨⟨a₁,a₂⟩,ha₁,ha₂⟩;exact ⟨LinearMap.mem_ker.mp (h1▸⟨a₁,ha₁⟩),LinearMap.mem_ker.mp (h2▸⟨a₂,ha₂⟩)⟩
  ·
   rintro ⟨hb₁,hb₂⟩;obtain ⟨a₁,ha₁⟩:=(LinearMap.mem_range.mp (h1.symm▸LinearMap.mem_ker.mpr hb₁));obtain ⟨a₂,ha₂⟩:=(LinearMap.mem_range.mp (h2.symm▸LinearMap.mem_ker.mpr hb₂));exact ⟨(a₁,a₂),ha₁,ha₂⟩
lemma z89 {R M:Type} :
  ∀ (zs:List R) (k : ℕ),zs.length < k→Subsingleton (z80 R M zs k)
 | [],0,h=>by omega
 | [],_+1,_=>inferInstance
 | _ :: zs,0,h=>by omega
 | _ :: zs,i+1,h=>by
  simp only [List.length_cons] at h;have : Subsingleton (z80 R M zs (i+1)):=z89 zs (i+1) (by omega);have : Subsingleton (z80 R M zs i):=z89 zs i (by omega);exact inferInstance
lemma z90 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] :
  ∀ (zs:List R) (k : ℕ),Module.Finite R (z80 R M zs k)
 | [],0=>inferInstance
 | [],_+1=>inferInstance
 | _ :: zs,0=>z90 zs 0
 | _ :: zs,i+1=>by
  have : Module.Finite R (z80 R M zs (i+1)):=z90 zs (i+1);have : Module.Finite R (z80 R M zs i):=z90 zs i;exact inferInstance
lemma z91 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Projective R M] :
  ∀ (zs:List R) (k : ℕ),Module.Projective R (z80 R M zs k)
 | [],0=>inferInstance
 | [],_+1 =>
  Module.Projective.of_split (0:PUnit →ₗ[R] (Fin 0→R)) 0 (by ext ⟨⟩)
 | _ :: zs,0=>z91 zs 0
 | _ :: zs,i+1=>by
  have : Module.Projective R (z80 R M zs (i+1)):=z91 zs (i+1);have : Module.Projective R (z80 R M zs i):=z91 zs i;exact inferInstance
lemma z92 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  {z:R} (hz:IsSMulRegular M z) :
  ∀ (zs:List R) (k : ℕ),IsSMulRegular (z80 R M zs k) z
 | [],0=>hz
 | [],_+1=>fun _ _ _=>rfl
 | _ :: zs,0=>z92 hz zs 0
 | _ :: zs,i+1=>fun ⟨a₁,b₁⟩ ⟨a₂,b₂⟩ h=>Prod.ext
   (z92 hz zs (i+1) (congrArg Prod.fst h))
   (z92 hz zs i (congrArg Prod.snd h))
lemma z93 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  {a:R} (ha:∀ m:M,a•m=0) :
  ∀ (zs:List R) (k : ℕ) (x:z80 R M zs k),a•x=0
 | [],0,m=>ha m
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>z93 ha zs 0 x
 | _ :: zs,i+1,(x,y)=>Prod.ext
   (z93 ha zs (i+1) x)
   (z93 ha zs i y)
abbrev z94 (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) : ℕ → Type
 | 0=>z80 R M zs 0⧸LinearMap.range (z82 R M zs 0)
 | i+1 =>
  LinearMap.ker (z82 R M zs i) ⧸
   (LinearMap.range (z82 R M zs (i+1))).comap (LinearMap.ker (z82 R M zs i)).subtype
instance instAddCommGroupKoszulH (R M:Type) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ∀ k : ℕ,AddCommGroup (z94 R M zs k)
 | 0=>inferInstance
 | _+1=>inferInstance
instance instModuleKoszulH (R M:Type) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ∀ k : ℕ,Module R (z94 R M zs k)
 | 0=>inferInstance
 | _+1=>inferInstance
lemma z95 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) (h:zs.length < k) :
  Subsingleton (z94 R M zs k):=by
 cases k with
 | zero=>omega
 | succ i =>
  have : Subsingleton (z80 R M zs (i+1)):=z89 zs (i+1) h;have : Subsingleton (LinearMap.ker (z82 R M zs i)):=inferInstance;exact inferInstance
lemma z96 {R M:Type} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] (zs:List R) (k : ℕ) :
  Module.Finite R (z94 R M zs k):=by
 cases k with
 | zero =>
  have : Module.Finite R (z80 R M zs 0):=z90 zs 0;exact inferInstance
 | succ i =>
  have : Module.Finite R (z80 R M zs (i+1)):=z90 zs (i+1);have : Module.Finite R (LinearMap.ker (z82 R M zs i)):=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _);exact inferInstance
def z97 (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) :
  ChainComplex (ModuleCat.{0} R) ℕ :=
 ChainComplex.of
  (fun k=>ModuleCat.of R (z80 R M zs k))
  (fun k=>ModuleCat.ofHom (z82 R M zs k))
  (fun k=>by
   apply ModuleCat.hom_ext;apply LinearMap.ext;intro x
   exact z83 zs k x)
lemma z98 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) :
  ((z97 R M zs).d (k+1) k).hom=z82 R M zs k:=by
 simp [z97];rfl
lemma z99 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) :
  Nonempty ((z97 R M zs).homology k ≃ₗ[R] z94 R M zs k):=by
 cases k with
 | zero =>
  obtain ⟨e⟩:=z78 (z97 R M zs)
  have hr:LinearMap.range ((z97 R M zs).d 1 0).hom=LinearMap.range (z82 R M zs 0):=by
   rw [z98];rfl
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ hr)⟩
 | succ i =>
  obtain ⟨e⟩:=z79 (z97 R M zs) i;have hd0:=z98 (R:=R) (M:=M) zs i;have hd1:=z98 (R:=R) (M:=M) zs (i+1)
  have q1:LinearMap.ker ((z97 R M zs).d (i+1) i).hom=LinearMap.ker (z82 R M zs i):=by rw [hd0];rfl
  let q0:LinearMap.ker ((z97 R M zs).d (i+1) i).hom ≃ₗ[R]
    LinearMap.ker (z82 R M zs i):=LinearEquiv.ofEq _ _ q1
  have q2:Submodule.map q0.toLinearMap
    ((LinearMap.range ((z97 R M zs).d (i+2) (i+1)).hom).comap
     (LinearMap.ker ((z97 R M zs).d (i+1) i).hom).subtype) =
    (LinearMap.range (z82 R M zs (i+1))).comap (LinearMap.ker (z82 R M zs i)).subtype:=by
   ext ⟨y,hy⟩;simp only [Submodule.mem_map,Submodule.mem_comap,Submodule.coe_subtype,hd1]
   exact ⟨fun ⟨⟨x,hx⟩,hmem,hxy⟩=>by
     have hxy':x=y:=congrArg Subtype.val hxy
     exact hxy'▸hmem,
    fun hmem=>⟨⟨y,q1.symm▸hy⟩,hmem,rfl⟩⟩
  exact ⟨e.trans (Submodule.Quotient.equiv _ _ q0 q2)⟩
lemma z100 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R),
   Submodule.map (z81 R M zs).toLinearMap
    (LinearMap.range (z82 R M zs 0)) =
   ofList zs•(⊤ : Submodule R M)
 | []=>by
  rw [Ideal.ofList_nil,Submodule.bot_smul];ext m;simp [z82,z81]
 | z :: zs=>by
  have ih:=z100 (M:=M) zs;rw [Ideal.ofList_cons,Submodule.sup_smul]
  have q0:span {z}•(⊤ : Submodule R M)=LinearMap.range (z•LinearMap.id (R:=R) (M:=M)):=by
   refine le_antisymm ?_ ?_
   ·
    rw [Submodule.smul_le];intro r hr m _;obtain ⟨a,rfl⟩:=mem_span_singleton.mp hr;exact ⟨a•m,by change z•(a•m)=(z*a)•m;rw [mul_smul]⟩
   ·
    rintro _ ⟨m,rfl⟩;exact Submodule.smul_mem_smul (subset_span rfl) Submodule.mem_top
  rw [q0,← ih];ext m;constructor
  ·
   rintro ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩;rw [Submodule.mem_sup]
   refine ⟨z•(z81 R M zs b),⟨z81 R M zs b,rfl⟩,z81 R M zs (z82 R M zs 0 a),⟨z82 R M zs 0 a,⟨a,rfl⟩,rfl⟩,?_⟩
   change z•z81 R M zs b+z81 R M zs (z82 R M zs 0 a)=z81 R M zs (z82 R M zs 0 a+z•b);rw [map_add,map_smul,add_comm]
  ·
   intro hm;rw [Submodule.mem_sup] at hm;obtain ⟨_,⟨m₁,rfl⟩,_,⟨_,⟨a,rfl⟩,rfl⟩,rfl⟩:=hm
   refine ⟨z82 R M (z :: zs) 0 (a,(z81 R M zs).symm m₁),⟨_,rfl⟩,?_⟩
   change z81 R M zs (z82 R M zs 0 a+z•(z81 R M zs).symm m₁)=z•m₁ + z81 R M zs (z82 R M zs 0 a);rw [map_add,map_smul,LinearEquiv.apply_symm_apply,add_comm]
lemma z101 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] (zs:List R) :
  Nonempty (z94 R M zs 0 ≃ₗ[R] (M⧸(ofList zs•(⊤ : Submodule R M)))) :=
 ⟨Submodule.Quotient.equiv (LinearMap.range (z82 R M zs 0))
  (ofList zs•(⊤ : Submodule R M)) (z81 R M zs) (z100 zs)⟩
lemma z102 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) {a:R} (ha:∀ m:M,a•m=0) (x:z94 R M zs k) :
  a•x=0:=by
 cases k with
 | zero =>
  obtain ⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ x;change Submodule.Quotient.mk (a•u)=0;rw [z93 ha zs 0 u,Submodule.Quotient.mk_zero]
 | succ i =>
  obtain ⟨⟨u,hu⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;have hau:a•u∈LinearMap.ker (z82 R M zs i):=LinearMap.mem_ker.mpr (by rw [map_smul,LinearMap.mem_ker.mp hu,smul_zero]);change Submodule.Quotient.mk (⟨a•u,hau⟩ : LinearMap.ker (z82 R M zs i))=0;have h0:(⟨a•u,hau⟩ : LinearMap.ker (z82 R M zs i))=0:=Subtype.ext (z93 ha zs (i+1) u)
  rw [h0,Submodule.Quotient.mk_zero]
private noncomputable def z103 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R),w∈zs→∀ k : ℕ,z80 R M zs k →ₗ[R] z80 R M zs (k+1)
 | [],_,hw,_=>absurd hw (List.not_mem_nil)
 | z :: zs,w,hw,k =>
  letI:=Classical.dec (w=z)
  if h:w=z then
   match k with
   | 0=>{ toFun:=fun a=>(0,a),map_add':=fun _ _=>by simp,map_smul':=fun _ _=>by simp }
   | _+1=>{ toFun:=fun p=>(0,p.1),map_add':=fun _ _=>by simp,map_smul':=fun _ _=>by simp }
  else
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   match k with
   | 0 =>
    {
     toFun:=fun a=>(z103 (M:=M) zs w hw' 0 a,0)
     map_add':=fun _ _=>by simp [map_add]
     map_smul':=fun _ _=>by simp [map_smul] }
   | i+1 =>
    {
     toFun:=fun p=>(z103 (M:=M) zs w hw' (i+1) p.1,-(z103 (M:=M) zs w hw' i p.2))
     map_add':=fun _ _=>by simp [map_add];abel
     map_smul':=fun _ _=>by simp [map_smul,smul_neg] }
private lemma z104 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R) (hw:w∈zs) (x:z80 R M zs 0),z82 R M zs 0 (z103 (M:=M) zs w hw 0 x)=w•x
 | [],_,hw,_=>absurd hw List.not_mem_nil
 | z :: zs,w,hw,x=>by
  unfold z103
  split_ifs with h
  ·
   subst h;change z82 R M zs 0 0+w•x=w•x;rw [map_zero,zero_add]
  ·
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   change z82 R M zs 0 (z103 (M:=M) zs w hw' 0 x)+z•(0:z80 R M zs 0)=w•x
   rw [smul_zero,add_zero];exact z104 zs w hw' x
private lemma z105 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (w:R) (hw:w∈zs) (i : ℕ) (x:z80 R M zs (i+1)),
   z82 R M zs (i+1) (z103 (M:=M) zs w hw (i+1) x)+z103 (M:=M) zs w hw i (z82 R M zs i x)=w•x
 | [],_,hw,_,_=>absurd hw List.not_mem_nil
 | z :: zs,w,hw,i,(a,b)=>by
  unfold z103
  split_ifs with h
  ·
   subst h
   cases i with
   | zero =>
    apply Prod.ext
    ·
     change (z82 R M zs 1 0+w•a)+0=w•a;rw [map_zero,zero_add,add_zero]
    ·
     change (-(z82 R M zs 0 a))+(z82 R M zs 0 a+w•b)=w•b;abel
   | succ j =>
    apply Prod.ext
    ·
     change (z82 R M zs (j+2) 0+w•a)+0=w•a;rw [map_zero,zero_add,add_zero]
    ·
     change (-(z82 R M zs (j+1) a))+(z82 R M zs (j+1) a+w•b)=w•b;abel
  ·
   have hw':w∈zs:=(List.mem_cons.mp hw).resolve_left h
   cases i with
   | zero =>
    apply Prod.ext
    ·
     change (z82 R M zs 1 (z103 (M:=M) zs w hw' 1 a)+z•(-(z103 (M:=M) zs w hw' 0 b)))+z103 (M:=M) zs w hw' 0 (z82 R M zs 0 a+z•b)=w•a
     rw [map_add,map_smul,smul_neg];have h1:=z105 zs w hw' 0 a;rw [← h1];abel
    ·
     change (-(z82 R M zs 0 (-(z103 (M:=M) zs w hw' 0 b))))+0=w•b
     rw [map_neg,neg_neg,add_zero];exact z104 zs w hw' b
   | succ j =>
    apply Prod.ext
    ·
     change (z82 R M zs (j+2) (z103 (M:=M) zs w hw' (j+2) a)+z•(-(z103 (M:=M) zs w hw' (j+1) b)))+z103 (M:=M) zs w hw' (j+1) (z82 R M zs (j+1) a+z•b)=w•a
     rw [map_add,map_smul,smul_neg];have h1:=z105 zs w hw' (j+1) a;rw [← h1];abel
    ·
     change (-(z82 R M zs (j+1) (-(z103 (M:=M) zs w hw' (j+1) b))))+(-(z103 (M:=M) zs w hw' j (-(z82 R M zs j b))))=w•b
     rw [map_neg,neg_neg,map_neg,neg_neg];exact z105 zs w hw' j b
lemma z106 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) (k : ℕ) {w:R} (hw:w∈zs) (x:z94 R M zs k) :
  w•x=0:=by
 cases k with
 | zero =>
  obtain ⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ x;change Submodule.Quotient.mk (w•u)=0;rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨z103 (M:=M) zs w hw 0 u,z104 zs w hw u⟩
 | succ i =>
  obtain ⟨⟨u,hu⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;have hwu:w•u∈LinearMap.ker (z82 R M zs i):=LinearMap.mem_ker.mpr (by rw [map_smul,LinearMap.mem_ker.mp hu,smul_zero]);change Submodule.Quotient.mk (⟨w•u,hwu⟩ : LinearMap.ker (z82 R M zs i))=0;rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype]
  refine ⟨z103 (M:=M) zs w hw (i+1) u,?_⟩
  have h1:=z105 zs w hw i u;rw [LinearMap.mem_ker.mp hu,map_zero,add_zero] at h1;exact h1
lemma z107 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:∀ m:M,z•m=0) :
  Nonempty (z94 R M (z :: zs) 0 ≃ₗ[R] z94 R M zs 0):=by
 have q0:LinearMap.range (z82 R M (z :: zs) 0)=LinearMap.range (z82 R M zs 0):=by
  ext x;constructor
  ·
   rintro ⟨⟨a,b⟩,rfl⟩
   refine ⟨a,?_⟩
   change z82 R M zs 0 a=z82 R M zs 0 a+z•b;rw [z93 hz zs 0 b,add_zero]
  ·
   rintro ⟨a,rfl⟩
   refine ⟨(a,0),?_⟩
   change z82 R M zs 0 a+z•0=z82 R M zs 0 a;rw [smul_zero,add_zero]
 exact ⟨Submodule.quotEquivOfEq _ _ q0⟩
lemma z108 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:∀ m:M,z•m=0) (i : ℕ) :
  Nonempty (z94 R M (z :: zs) (i+1) ≃ₗ[R] (z94 R M zs (i+1)×z94 R M zs i)):=by
 have hd:∀ (k : ℕ) (a:z80 R M zs (k+2)) (b:z80 R M zs (k+1)),z82 R M (z :: zs) (k+1) (a,b)=(z82 R M zs (k+1) a,-(z82 R M zs k b)):=by
  intro k a b;apply Prod.ext
  ·
   change z82 R M zs (k+1) a+z•b=z82 R M zs (k+1) a;rw [z93 hz zs (k+1) b,add_zero]
  · rfl
 cases i with
 | zero =>
  have q0:∀ p:z80 R M zs 1×z80 R M zs 0,p∈LinearMap.ker (z82 R M (z :: zs) 0)↔p.1∈LinearMap.ker (z82 R M zs 0):=by
   intro ⟨a,b⟩;simp only [LinearMap.mem_ker];change z82 R M zs 0 a+z•b=0↔z82 R M zs 0 a=0;rw [z93 hz zs 0 b,add_zero]
  let Φ : LinearMap.ker (z82 R M (z :: zs) 0) →ₗ[R]
    (z94 R M zs 1×z94 R M zs 0) :=
   {
    toFun:=fun p =>
     (Submodule.Quotient.mk ⟨p.1.1,(q0 p.1).mp p.2⟩,Submodule.Quotient.mk p.1.2)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hΦ_surj:Surjective Φ := by
   rintro ⟨x,y⟩;obtain ⟨⟨a,ha⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ y;exact ⟨⟨(a,b),(q0 (a,b)).mpr ha⟩,rfl⟩
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (z82 R M (z :: zs) 1)).comap
     (LinearMap.ker (z82 R M (z :: zs) 0)).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker];change (Submodule.Quotient.mk _,Submodule.Quotient.mk _)=0↔_;rw [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero];simp only [Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨(u,-v),?_⟩
    rw [hd 0 u (-v),map_neg,neg_neg,hu,hv]
   ·
    rintro ⟨⟨u,v⟩,huv⟩;rw [hd 0 u v,Prod.mk.injEq] at huv;exact ⟨⟨u,huv.1⟩,⟨-v,by rw [map_neg,huv.2]⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
 | succ j =>
  have q0:∀ p:z80 R M zs (j+2)×z80 R M zs (j+1),
    p∈LinearMap.ker (z82 R M (z :: zs) (j+1))↔p.1∈LinearMap.ker (z82 R M zs (j+1))∧p.2∈LinearMap.ker (z82 R M zs j):=by
   intro ⟨a,b⟩;simp only [LinearMap.mem_ker,hd j a b,Prod.mk_eq_zero,neg_eq_zero]
  let Φ : LinearMap.ker (z82 R M (z :: zs) (j+1)) →ₗ[R]
    (z94 R M zs (j+2)×z94 R M zs (j+1)) :=
   {
    toFun:=fun p =>
     (Submodule.Quotient.mk ⟨p.1.1,((q0 p.1).mp p.2).1⟩,Submodule.Quotient.mk ⟨p.1.2,((q0 p.1).mp p.2).2⟩)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hΦ_surj:Surjective Φ := by
   rintro ⟨x,y⟩;obtain ⟨⟨a,ha⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨⟨b,hb⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ y;exact ⟨⟨(a,b),(q0 (a,b)).mpr ⟨ha,hb⟩⟩,rfl⟩
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (z82 R M (z :: zs) (j+2))).comap
     (LinearMap.ker (z82 R M (z :: zs) (j+1))).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker];change (Submodule.Quotient.mk _,Submodule.Quotient.mk _)=0↔_;rw [Prod.mk_eq_zero,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero];simp only [Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨(u,-v),?_⟩
    rw [hd (j+1) u (-v),map_neg,neg_neg,hu,hv]
   ·
    rintro ⟨⟨u,v⟩,huv⟩;rw [hd (j+1) u v,Prod.mk.injEq] at huv;exact ⟨⟨u,huv.1⟩,⟨-v,by rw [map_neg,huv.2]⟩⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
lemma z109 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M]
  (z:R) (zs:List R) (hz:IsSMulRegular M z) (k : ℕ) :
  Nonempty (z94 R M (z :: zs) k ≃ₗ[R]
   z94 R (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs k):=by
 let zM:Submodule R M:=LinearMap.range (z•LinearMap.id (R:=R) (M:=M));let Mbar:=M⧸zM;let π : M →ₗ[R] Mbar:=zM.mkQ;have hπ_surj:Surjective π := Submodule.mkQ_surjective zM
 have hπ_ker:∀ (k' : ℕ) (x:z80 R M zs k'),z84 π zs k' x=0↔∃ y:z80 R M zs k',z•y=x:=by
  intro k' x
  have h1:=z88 (R:=R) (i:=z•LinearMap.id (R:=R) (M:=M)) (p := π)
   (Submodule.ker_mkQ zM).symm zs k'
  have h2:z84 (z•LinearMap.id (R:=R) (M:=M)) zs k'=z•LinearMap.id:=by
   clear x h1
   induction zs generalizing k' with
   | nil =>
    cases k' with
    | zero=>rfl
    | succ _=>ext ⟨⟩
   | cons w ws ih =>
    cases k' with
    | zero=>exact ih 0
    | succ j =>
     apply LinearMap.ext;rintro ⟨a,b⟩
     exact Prod.ext (congrFun (congrArg DFunLike.coe (ih (j+1))) a)
      (congrFun (congrArg DFunLike.coe (ih j)) b)
  rw [← LinearMap.mem_ker,← h1,h2];simp [LinearMap.mem_range]
 cases k with
 | zero =>
  let Φ : z80 R M zs 0 →ₗ[R] z94 R Mbar zs 0:=(LinearMap.range (z82 R Mbar zs 0)).mkQ.comp (z84 π zs 0);have hΦ_surj:Surjective Φ := (Submodule.mkQ_surjective _).comp (z87 hπ_surj zs 0)
  have hΦ_ker:LinearMap.ker Φ = LinearMap.range (z82 R M (z :: zs) 0):=by
   ext a;simp only [LinearMap.mem_ker,Φ,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range];constructor
   ·
    rintro ⟨ubar,hubar⟩;obtain ⟨u,rfl⟩:=z87 hπ_surj zs 1 ubar;rw [← z85 π zs 0 u,← sub_eq_zero,← map_sub] at hubar;obtain ⟨b,hb⟩:=(hπ_ker 0 (a - z82 R M zs 0 u)).mp (by rw [← neg_eq_zero,← map_neg,neg_sub];exact hubar)
    refine ⟨(u,b),?_⟩
    change z82 R M zs 0 u+z•b=a;rw [hb];abel
   ·
    rintro ⟨⟨u,b⟩,rfl⟩
    refine ⟨z84 π zs 1 u,?_⟩
    change z82 R Mbar zs 0 (z84 π zs 1 u)=z84 π zs 0 (z82 R M zs 0 u+z•b);rw [map_add,z85 π zs 0 u];have hzb:z84 π zs 0 (z•b)=0:=(hπ_ker 0 (z•b)).mpr ⟨b,rfl⟩;rw [hzb,add_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
 | succ i =>
  have q0:∀ p:LinearMap.ker (z82 R M (z :: zs) i),z84 π zs (i+1) p.1.1∈LinearMap.ker (z82 R Mbar zs i):=by
   intro ⟨⟨a,b⟩,hab⟩;rw [LinearMap.mem_ker,← z85 π zs i a]
   have h1:z82 R M zs i a+z•b=0:=by
    cases i with
    | zero=>exact LinearMap.mem_ker.mp hab
    | succ j=>exact congrArg Prod.fst (LinearMap.mem_ker.mp hab)
   have ha:z82 R M zs i a = -(z•b):=eq_neg_of_add_eq_zero_left h1;rw [ha,map_neg,neg_eq_zero];exact (hπ_ker i (z•b)).mpr ⟨b,rfl⟩
  let Φ : LinearMap.ker (z82 R M (z :: zs) i) →ₗ[R] z94 R Mbar zs (i+1) :=
   {
    toFun:=fun p=>Submodule.Quotient.mk ⟨z84 π zs (i+1) p.1.1,q0 p⟩
    map_add':=fun _ _=>by simp [map_add];rfl
    map_smul':=fun _ _=>by simp [map_smul];rfl }
  have hΦ_surj:Surjective Φ := by
   intro x;obtain ⟨⟨abar,habar⟩,rfl⟩:=Submodule.Quotient.mk_surjective _ x;obtain ⟨a,ha⟩:=z87 hπ_surj zs (i+1) abar
   have q4:z84 π zs i (z82 R M zs i a)=0:=by
    rw [z85 π zs i a,ha];exact LinearMap.mem_ker.mp habar
   obtain ⟨b',hb'⟩:=(hπ_ker i (z82 R M zs i a)).mp q4
   have hab:(a,-b')∈LinearMap.ker (z82 R M (z :: zs) i):=by
    rw [LinearMap.mem_ker]
    cases i with
    | zero =>
     change z82 R M zs 0 a+z•(-b')=0;rw [smul_neg,hb',add_neg_cancel]
    | succ j =>
     apply Prod.ext
     ·
      change z82 R M zs (j+1) a+z•(-b')=0;rw [smul_neg,hb',add_neg_cancel]
     ·
      change -(z82 R M zs j (-b'))=0;rw [map_neg,neg_neg];apply z92 hz zs j;dsimp only;rw [smul_zero,← map_smul,hb',z83 zs j a]
   refine ⟨⟨(a,-b'),hab⟩,?_⟩
   change Submodule.Quotient.mk (⟨z84 π zs (i+1) a,q0 ⟨(a,-b'),hab⟩⟩ : LinearMap.ker (z82 R Mbar zs i))=Submodule.Quotient.mk (⟨abar,habar⟩ : LinearMap.ker (z82 R Mbar zs i));congr 1;exact Subtype.ext ha
  have hΦ_ker:LinearMap.ker Φ =
    (LinearMap.range (z82 R M (z :: zs) (i+1))).comap
     (LinearMap.ker (z82 R M (z :: zs) i)).subtype:=by
   ext ⟨⟨a,b⟩,hab⟩;simp only [LinearMap.mem_ker,Φ,LinearMap.coe_mk,AddHom.coe_mk,Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range];constructor
   ·
    rintro ⟨ubar,hubar⟩;obtain ⟨u,rfl⟩:=z87 hπ_surj zs (i+2) ubar;rw [← z85 π zs (i+1) u] at hubar
    have q3:z84 π zs (i+1) (a - z82 R M zs (i+1) u)=0:=by
     rw [map_sub,hubar,sub_self]
    obtain ⟨v,hv⟩:=(hπ_ker (i+1) (a - z82 R M zs (i+1) u)).mp q3
    have q1:a=z82 R M zs (i+1) u+z•v:=by rw [hv];abel
    have h1:z82 R M zs i a+z•b=0:=by
     cases i with
     | zero=>exact LinearMap.mem_ker.mp hab
     | succ j=>exact congrArg Prod.fst (LinearMap.mem_ker.mp hab)
    have q2 : -(z82 R M zs i v)=b:=by
     apply z92 hz zs i;dsimp only;rw [smul_neg,← map_smul]
     have h2:z82 R M zs i a=z82 R M zs i (z•v):=by
      rw [q1,map_add,z83 zs i u,zero_add]
     rw [← h2];exact (eq_neg_of_add_eq_zero_right h1).symm
    refine ⟨(u,v),?_⟩
    apply Prod.ext
    · exact q1.symm
    · exact q2
   ·
    rintro ⟨⟨u,v⟩,huv⟩;have h1:z82 R M zs (i+1) u+z•v=a:=congrArg Prod.fst huv
    refine ⟨z84 π zs (i+2) u,?_⟩
    rw [← z85 π zs (i+1) u,← h1,map_add];have hzv:z84 π zs (i+1) (z•v)=0:=(hπ_ker (i+1) (z•v)).mpr ⟨v,rfl⟩;rw [hzv,add_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
def z110 {R:Type} [CommRing R] :
  (M:Type) → [AddCommGroup M] → [Module R M]→List R→Prop
 | _,_,_,[]=>True
 | M,_,_,z :: zs =>
  IsSMulRegular M z∧z110 (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs
lemma z111 {R:Type} [CommRing R] :
  ∀ (zs:List R) (M:Type) [AddCommGroup M] [Module R M],z110 M zs→∀ i : ℕ,Subsingleton (z94 R M zs (i+1))
 | [],M,_,_,_,i=>z95 [] (i+1) (by simp)
 | z :: zs,M,_,_,⟨hz,hrest⟩,i=>by
  obtain ⟨e⟩:=z109 z zs hz (i+1);have : Subsingleton (z94 R (M⧸LinearMap.range (z•LinearMap.id (R:=R) (M:=M))) zs (i+1)):=z111 zs _ hrest i;exact e.toEquiv.subsingleton
private def z112 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ),(M ⊗[R] z80 R R zs k) ≃ₗ[R] z80 R M zs k
 | [],0=>TensorProduct.rid R M
 | [],_+1 =>
  {
   toFun:=fun _=>PUnit.unit
   invFun:=fun _=>0
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl
   left_inv:=fun t=>by
    induction t using TensorProduct.induction_on with
    | zero=>rfl
    | tmul m u =>
     have : u=0:=Subsingleton.elim u 0;rw [this,tmul_zero]
    | add t₁ t₂ ih₁ ih₂=>rw [← ih₁,← ih₂,add_zero]
   right_inv:=fun _=>rfl }
 | _ :: zs,0=>z112 zs 0
 | _ :: zs,i+1 =>
  (TensorProduct.prodRight R R M (z80 R R zs (i+1)) (z80 R R zs i)).trans
   (LinearEquiv.prodCongr (z112 zs (i+1)) (z112 zs i))
private lemma z113 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (t:M ⊗[R] z80 R R zs (k+1)),
   z112 (M:=M) zs k (LinearMap.lTensor M (z82 R R zs k) t)=z82 R M zs k (z112 (M:=M) zs (k+1) t)
 | [],0,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp [z82]
  | tmul m u=>simp [z82,z112]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
 | [],_+1,_=>rfl
 | z :: zs,0,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul m p =>
   rcases p with ⟨a,b⟩
   have ih0:=z113 (M:=M) zs 0 (m ⊗ₜ[R] a);simp only [LinearMap.lTensor_tmul] at ih0 ⊢
   change z112 (M:=M) zs 0 (m ⊗ₜ[R] (z82 R R zs 0 a+z•b)) =
    z82 R M zs 0 (z112 (M:=M) zs 1 (m ⊗ₜ[R] a))+z•z112 (M:=M) zs 0 (m ⊗ₜ[R] b)
   rw [tmul_add,map_add,TensorProduct.tmul_smul,map_smul,ih0]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
 | z :: zs,i+1,t=>by
  induction t using TensorProduct.induction_on with
  | zero=>simp
  | tmul m p =>
   rcases p with ⟨a,b⟩
   have ih1:=z113 (M:=M) zs (i+1) (m ⊗ₜ[R] a);have ih2:=z113 (M:=M) zs i (m ⊗ₜ[R] b);simp only [LinearMap.lTensor_tmul] at ih1 ih2 ⊢;apply Prod.ext
   ·
    change z112 (M:=M) zs (i+1) (m ⊗ₜ[R] (z82 R R zs (i+1) a+z•b)) =
     z82 R M zs (i+1) (z112 (M:=M) zs (i+2) (m ⊗ₜ[R] a))+z•z112 (M:=M) zs (i+1) (m ⊗ₜ[R] b)
    rw [tmul_add,map_add,TensorProduct.tmul_smul,map_smul,ih1]
   ·
    change z112 (M:=M) zs i (m ⊗ₜ[R] (-(z82 R R zs i b))) = -(z82 R M zs i (z112 (M:=M) zs (i+1) (m ⊗ₜ[R] b)))
    rw [tmul_neg,map_neg,ih2]
  | add t₁ t₂ ih₁ ih₂=>simp [map_add,ih₁,ih₂]
lemma z114 {R:Type} [CommRing R]
  (zs:List R) (q3:z110 R zs)
  (M:Type) [AddCommGroup M] [Module R M] (i : ℕ) :
  Nonempty (z56 R M (R⧸ofList zs) i ≃ₗ[R] z94 R M zs i):=by
 let KR:=z97 R R zs;let ε : z80 R R zs 0 →ₗ[R] (R⧸ofList zs):=(ofList zs).mkQ.comp (z81 R R zs).toLinearMap;have hε_surj:Surjective ε := (Submodule.mkQ_surjective _).comp (z81 R R zs).surjective
 have hε_ker:LinearMap.range (z82 R R zs 0)=LinearMap.ker ε := by
  have hr:=z100 (R:=R) (M:=R) zs;rw [smul_eq_mul,mul_top] at hr;ext x;rw [LinearMap.mem_ker];change x∈(z82 R R zs 0).range↔Submodule.Quotient.mk (z81 R R zs x)=0;rw [Submodule.Quotient.mk_eq_zero,← hr,Submodule.mem_map]
  exact ⟨fun hx=>⟨x,hx,rfl⟩,fun ⟨y,hy,hyx⟩=>((z81 R R zs).injective hyx)▸hy⟩
 have q1:∀ k : ℕ,Module.Projective R (KR.X k):=fun k=>z91 zs k
 have hε_comp:∀ x:KR.X 1,ε ((KR.d 1 0).hom x)=0:=fun x=>by
  let x':z80 R R zs 1:=x;change ε (z82 R R zs 0 x')=0;rw [← LinearMap.mem_ker,← hε_ker];exact ⟨x',rfl⟩
 have hε_exact:∀ x:KR.X 0,ε x=0→∃ y:KR.X 1,(KR.d 1 0).hom y=x:=fun x hx=>by
  let x':z80 R R zs 0:=x;have hx' : ε x'=0:=hx;obtain ⟨y,hy⟩:=LinearMap.mem_range.mp (hε_ker.symm▸LinearMap.mem_ker.mpr hx');exact ⟨y,by rw [z98];exact hy⟩
 have q0:∀ n : ℕ,∀ x:KR.X (n+1),(KR.d (n+1) n).hom x=0→∃ y:KR.X (n+2),(KR.d (n+2) (n+1)).hom y=x:=fun n x hx=>by
  let x':z80 R R zs (n+1):=x
  have hx':z82 R R zs n x'=0:=by rw [← z98];exact hx
  have hsub:Subsingleton (z94 R R zs (n+1)):=z111 zs R q3 n;have hq0:(Submodule.Quotient.mk ⟨x',LinearMap.mem_ker.mpr hx'⟩ : z94 R R zs (n+1))=0:=Subsingleton.elim _ 0;rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_comap,Submodule.coe_subtype,LinearMap.mem_range] at hq0;obtain ⟨y,hy⟩:=hq0;exact ⟨y,by rw [z98];exact hy⟩
 let P:ProjectiveResolution (ModuleCat.of R (R⧸ofList zs)):=z62 (R⧸ofList zs) KR q1 ε hε_surj hε_comp hε_exact q0;let F:=(tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R M);let e1:z56 R M (R⧸ofList zs) i ≅ ((F.mapHomologicalComplex _).obj P.complex).homology i:=P.isoLeftDerivedObj F i;have hPK:P.complex=KR:=rfl
 let q2:(F.mapHomologicalComplex _).obj KR ≅ z97 R M zs :=
  HomologicalComplex.Hom.isoOfComponents
   (fun k=>(z112 (R:=R) (M:=M) zs k).toModuleIso)
   (fun k l hkl=>by
    have hk:k=l+1:=by
     change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro t
    change ((z97 R M zs).d (l+1) l).hom (z112 (M:=M) zs (l+1) t)=z112 (M:=M) zs l (LinearMap.lTensor M ((KR.d (l+1) l).hom) t)
    rw [z98,z98]
    exact (z113 (M:=M) zs l t).symm)
 let e2:((F.mapHomologicalComplex _).obj P.complex).homology i ≅ (z97 R M zs).homology i:=(HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) i).mapIso q2;obtain ⟨e3⟩:=z99 (R:=R) (M:=M) zs i;exact ⟨(e1 ≪≫ e2).toLinearEquiv.trans e3⟩
noncomputable def z115 (R M:Type) [CommRing R] [AddCommGroup M] [Module R M]
  (zs:List R) : ℤ :=
 ∑ i∈Finset.range (zs.length+1),(-1 : ℤ) ^ i*(Module.length R (z94 R M zs i)).toNat
lemma z116 {R A B C:Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p) (zs:List R) :
  ∃ (f:∀ n,z94 R A zs n →ₗ[R] z94 R B zs n)
   (g:∀ n,z94 R B zs n →ₗ[R] z94 R C zs n)
   (δ : ∀ n,z94 R C zs (n+1) →ₗ[R] z94 R A zs n),
   (∀ n,Function.Exact (δ n) (f n)) ∧
   (∀ n,Function.Exact (f n) (g n)) ∧
   (∀ n,Function.Exact (g (n+1)) (δ n)) ∧
   Surjective (g 0):=by
 let KA:=z97 R A zs;let KB:=z97 R B zs;let KC:=z97 R C zs
 let fi:KA ⟶ KB :=
  {
   f:=fun n=>ModuleCat.ofHom (z84 i zs n)
   comm':=fun k l hkl=>by
    have hk:k=l+1:=by change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((KB.d (l+1) l).hom) (z84 i zs (l+1) x)=z84 i zs l (((KA.d (l+1) l).hom) x);rw [z98,z98]
    exact (z85 i zs l x).symm }
 let fp:KB ⟶ KC :=
  {
   f:=fun n=>ModuleCat.ofHom (z84 p zs n)
   comm':=fun k l hkl=>by
    have hk:k=l+1:=by change l+1=k at hkl;exact hkl.symm
    subst hk;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((KC.d (l+1) l).hom) (z84 p zs (l+1) x)=z84 p zs l (((KB.d (l+1) l).hom) x);rw [z98,z98]
    exact (z85 p zs l x).symm }
 have q4:CategoryStruct.comp fi fp=0:=by
  apply HomologicalComplex.hom_ext;intro n;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change z84 p zs n (z84 i zs n x)=0;rw [← LinearMap.mem_ker,← z88 hip zs n];exact ⟨x,rfl⟩
 let S:ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ):=ShortComplex.mk fi fp q4
 have hS:S.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n
  have q3:Mono (S.map (HomologicalComplex.eval _ _ n)).f:=by
   rw [ModuleCat.mono_iff_injective];exact z86 hi zs n
  have q7:Epi (S.map (HomologicalComplex.eval _ _ n)).g:=by
   rw [ModuleCat.epi_iff_surjective];exact z87 hp zs n
  have hex:(S.map (HomologicalComplex.eval _ _ n)).Exact:=by
   rw [ShortComplex.moduleCat_exact_iff];intro x hx;let x':z80 R B zs n:=x;have hx':z84 p zs n x'=0:=hx;obtain ⟨a,ha⟩:=LinearMap.mem_range.mp ((z88 hip zs n).symm▸LinearMap.mem_ker.mpr hx');exact ⟨a,ha⟩
  exact { exact:=hex,mono_f:=q3,epi_g:=q7 }
 let eA (n : ℕ) : KA.homology n ≃ₗ[R] z94 R A zs n:=(z99 (R:=R) (M:=A) zs n).some;let eB (n : ℕ) : KB.homology n ≃ₗ[R] z94 R B zs n:=(z99 (R:=R) (M:=B) zs n).some;let eC (n : ℕ) : KC.homology n ≃ₗ[R] z94 R C zs n:=(z99 (R:=R) (M:=C) zs n).some
 let f (n : ℕ) : z94 R A zs n →ₗ[R] z94 R B zs n:=(eB n).toLinearMap.comp ((HomologicalComplex.homologyMap S.f n).hom.comp (eA n).symm.toLinearMap);let g (n : ℕ) : z94 R B zs n →ₗ[R] z94 R C zs n:=(eC n).toLinearMap.comp ((HomologicalComplex.homologyMap S.g n).hom.comp (eB n).symm.toLinearMap)
 let δ (n : ℕ) : z94 R C zs (n+1) →ₗ[R] z94 R A zs n:=(eA n).toLinearMap.comp ((hS.δ (n+1) n rfl).hom.comp (eC (n+1)).symm.toLinearMap)
 refine ⟨f,g,δ,?_,?_,?_,?_⟩
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₁ (n+1) n rfl);constructor
  ·
   intro hx;have hx':(HomologicalComplex.homologyMap S.f n).hom ((eA n).symm x)=0:=(eB n).injective (by simpa [f] using hx);obtain ⟨y,hy⟩:=hex ((eA n).symm x) hx';exact ⟨eC (n+1) y,by simp [δ,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₃.homology (n+1) ⟶ S.X₂.homology n =>
    φ.hom ((eC (n+1)).symm z)) (hS.δ_comp (n+1) n rfl)
   simp only [f,δ,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (HomologicalComplex.homologyMap S.f n).hom ((hS.δ (n+1) n rfl).hom ((eC (n+1)).symm z))=0
    from q6,map_zero]
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₂ n);constructor
  ·
   intro hx;have hx':(HomologicalComplex.homologyMap S.g n).hom ((eB n).symm x)=0:=(eC n).injective (by simpa [g] using hx);obtain ⟨y,hy⟩:=hex ((eB n).symm x) hx';exact ⟨eA n y,by simp [f,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have h0:CategoryStruct.comp (HomologicalComplex.homologyMap S.f n)
     (HomologicalComplex.homologyMap S.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero]
   have q6:=congrArg (fun φ : S.X₁.homology n ⟶ S.X₃.homology n =>
    φ.hom ((eA n).symm z)) h0
   simp only [g,f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (HomologicalComplex.homologyMap S.g n).hom
     ((HomologicalComplex.homologyMap S.f n).hom ((eA n).symm z))=0 from q6,map_zero]
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₃ (n+1) n rfl);constructor
  ·
   intro hx;have hx':(hS.δ (n+1) n rfl).hom ((eC (n+1)).symm x)=0:=(eA n).injective (by simpa [δ] using hx);obtain ⟨y,hy⟩:=hex ((eC (n+1)).symm x) hx';exact ⟨eB (n+1) y,by simp [g,hy]⟩
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₂.homology (n+1) ⟶ S.X₁.homology n =>
    φ.hom ((eB (n+1)).symm z)) (hS.comp_δ (n+1) n rfl)
   simp only [δ,g,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
   rw [show (hS.δ (n+1) n rfl).hom
     ((HomologicalComplex.homologyMap S.g (n+1)).hom ((eB (n+1)).symm z))=0 from q6,map_zero]
 ·
  intro c
  have q0:Epi (S.g.f 0):=by
   rw [ModuleCat.epi_iff_surjective];exact z87 hp zs 0
  have q1:Epi (HomologicalComplex.opcyclesMap S.g 0):=epi_of_epi_fac (HomologicalComplex.p_opcyclesMap S.g 0)
  have q2:CategoryStruct.comp (HomologicalComplex.homologyMap S.g 0)
    (ChainComplex.isoHomologyι₀ KC).hom =
    CategoryStruct.comp (ChainComplex.isoHomologyι₀ KB).hom
     (HomologicalComplex.opcyclesMap S.g 0) :=
   HomologicalComplex.homologyι_naturality S.g 0
  have q5:Epi (HomologicalComplex.homologyMap S.g 0):=by
   have h1:=congrArg (fun φ=>CategoryStruct.comp φ (ChainComplex.isoHomologyι₀ KC).inv) q2
   simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at h1;rw [h1];exact epi_comp _ _
  obtain ⟨b,hb⟩:=(ModuleCat.epi_iff_surjective _).mp q5 ((eC 0).symm c);exact ⟨eB 0 b,by simp [g,hb]⟩
private lemma z117 {R M N:Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f:M →ₗ[R] N) (hM:IsFiniteLength R M) :
  (Module.length R M).toNat=(Module.length R (LinearMap.ker f)).toNat+(Module.length R (LinearMap.range f)).toNat:=by
 have h1:Module.length R M=Module.length R (LinearMap.ker f)+Module.length R (LinearMap.range f):=by
  have hq:=Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
   Subtype.val_injective (Submodule.mkQ_surjective _)
   (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ,Submodule.range_subtype]))
  rw [hq,(f.quotKerEquivRange).length_eq]
 have q2:Module.length R M ≠ ⊤ := Module.length_ne_top_iff.mpr hM;have q1:Module.length R (LinearMap.ker f) ≠ ⊤ := ne_top_of_le_ne_top q2 (Module.length_le_of_injective (LinearMap.ker f).subtype Subtype.val_injective);have q0:Module.length R (LinearMap.range f) ≠ ⊤ := ne_top_of_le_ne_top q2 (Module.length_le_of_surjective f.rangeRestrict (LinearMap.surjective_rangeRestrict f))
 rw [h1,ENat.toNat_add q1 q0]
lemma z118 {R A B C:Type} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p) (zs:List R)
  (hA:∀ k,IsFiniteLength R (z94 R A zs k))
  (hB:∀ k,IsFiniteLength R (z94 R B zs k))
  (hC:∀ k,IsFiniteLength R (z94 R C zs k)) :
  z115 R B zs=z115 R A zs+z115 R C zs:=by
 obtain ⟨f,g,δ,h1,h2,h3,hg0⟩:=z116 i p hi hp hip zs;let r (n : ℕ) : ℤ := (Module.length R (LinearMap.range (δ n))).toNat
 have q4:((Module.length R (z94 R B zs 0)).toNat : ℤ) -
   ((Module.length R (z94 R A zs 0)).toNat : ℤ) -
   ((Module.length R (z94 R C zs 0)).toNat : ℤ) = - r 0:=by
  have hA0:=z117 (f 0) (hA 0);have hB0:=z117 (g 0) (hB 0);have hkA:LinearMap.ker (f 0)=LinearMap.range (δ 0):=LinearMap.exact_iff.mp (h1 0);have hkB:LinearMap.ker (g 0)=LinearMap.range (f 0):=LinearMap.exact_iff.mp (h2 0);have hrC:LinearMap.range (g 0) = ⊤ := LinearMap.range_eq_top.mpr hg0;rw [hkA] at hA0;rw [hkB,hrC,Module.length_top] at hB0;dsimp only [r];omega
 have q3:∀ n : ℕ,
   ((Module.length R (z94 R B zs (n+1))).toNat : ℤ) -
    ((Module.length R (z94 R A zs (n+1))).toNat : ℤ) -
    ((Module.length R (z94 R C zs (n+1))).toNat : ℤ) =
   - r (n+1) - r n:=by
  intro n;have hAn:=z117 (f (n+1)) (hA (n+1));have hBn:=z117 (g (n+1)) (hB (n+1));have hCn:=z117 (δ n) (hC (n+1));have hkA:LinearMap.ker (f (n+1))=LinearMap.range (δ (n+1)):=LinearMap.exact_iff.mp (h1 (n+1));have hkB:LinearMap.ker (g (n+1))=LinearMap.range (f (n+1)):=LinearMap.exact_iff.mp (h2 (n+1))
  have hkC:LinearMap.ker (δ n)=LinearMap.range (g (n+1)):=LinearMap.exact_iff.mp (h3 n);rw [hkA] at hAn;rw [hkB] at hBn;rw [hkC] at hCn;dsimp only [r];omega
 have q2:∀ m : ℕ,
   ∑ k∈Finset.range (m+1),
    (-1 : ℤ) ^ k *
     (((Module.length R (z94 R B zs k)).toNat : ℤ) -
      ((Module.length R (z94 R A zs k)).toNat : ℤ) -
      ((Module.length R (z94 R C zs k)).toNat : ℤ)) =
   (-1 : ℤ) ^ (m+1)*r m:=by
  intro m
  induction m with
  | zero =>
   rw [Finset.sum_range_one,pow_zero,one_mul,pow_one,q4];ring
  | succ m ih =>
   rw [Finset.sum_range_succ,ih,q3 m];ring
 have q0:r zs.length=0:=by
  have : Subsingleton (z94 R C zs (zs.length+1)):=z95 zs (zs.length+1) (Nat.lt_succ_self _)
  have : Subsingleton (LinearMap.range (δ zs.length)) :=
   subsingleton_iff_forall_eq 0 |>.mpr fun z=>by
    rcases z with ⟨y,⟨x,rfl⟩⟩
    apply Subtype.ext;change δ zs.length x=0;rw [Subsingleton.elim x 0,map_zero]
  dsimp only [r];rw [Module.length_eq_zero];rfl
 have q5:=q2 zs.length;rw [q0,mul_zero] at q5;unfold z115
 have q1 :
   ∑ k∈Finset.range (zs.length+1),
    (-1 : ℤ) ^ k *
     (((Module.length R (z94 R B zs k)).toNat : ℤ) -
      ((Module.length R (z94 R A zs k)).toNat : ℤ) -
      ((Module.length R (z94 R C zs k)).toNat : ℤ)) =
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (z94 R B zs k)).toNat) -
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (z94 R A zs k)).toNat) -
   (∑ k∈Finset.range (zs.length+1),(-1 : ℤ) ^ k*(Module.length R (z94 R C zs k)).toNat):=by
  simp only [mul_sub,Finset.sum_sub_distrib]
 linarith
end KoszulComplex
section KoszulPositivity
open IsLocalRing
lemma z119 {A M:Type} [CommRing A]
  [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
  (h:(annihilator A M).radical=maximalIdeal A∨Subsingleton M) :
  IsFiniteLength A M:=by
 rcases h with hrad | q4
 ·
  have hfg:(maximalIdeal A).FG:=IsNoetherian.noetherian (maximalIdeal A)
  have q5:∃ k : ℕ,maximalIdeal A ^ k ≤ annihilator A M:=by
   have hle:maximalIdeal A ≤ (annihilator A M).radical:=hrad.symm.le;exact Ideal.exists_pow_le_of_le_radical_of_fg hle hfg
  obtain ⟨k,hk⟩:=q5
  suffices ∀ (k : ℕ) (N:Type) [AddCommGroup N] [Module A N] [Module.Finite A N],maximalIdeal A ^ k ≤ annihilator A N→IsFiniteLength A N from
   this k M hk
  intro k
  induction k with
  | zero =>
   intro N _ _ _ hN;have h1:(1:A)∈annihilator A N:=hN (by simp)
   have : Subsingleton N:=subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
    have:=Module.mem_annihilator.mp h1 x;simpa using this
   rw [← Module.length_ne_top_iff,Module.length_eq_zero];exact ENat.zero_ne_top
  | succ k ih =>
   intro N _ _ _ hN;let J:Submodule A N:=maximalIdeal A•(⊤ : Submodule A N);have : Module.Finite A J:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
   have q1:IsFiniteLength A J:=ih J (fun a ha=>by
    rw [Module.mem_annihilator];intro ⟨y,hy⟩;apply Subtype.ext;change a•y=0
    refine Submodule.smul_induction_on hy ?_ ?_
    ·
     intro r hr z _;rw [smul_smul]
     have q6:a*r∈maximalIdeal A ^ (k+1):=by
      rw [pow_succ];exact mul_mem_mul ha hr
     exact Module.mem_annihilator.mp (hN q6) z
    ·
     intro u v hu hv
     rw [smul_add,hu,hv,add_zero])
   let kA:=A⧸maximalIdeal A
   letI : Field kA:=Ideal.Quotient.field (maximalIdeal A)
   have q0:∀ a∈maximalIdeal A,∀ q:N⧸J,a•q=0:=fun a ha q=>by
    obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective J q
    change Submodule.Quotient.mk (p:=J) (a•x)=0
    rw [Submodule.Quotient.mk_eq_zero];exact Submodule.smul_mem_smul ha Submodule.mem_top
   letI : Module kA (N⧸J) :=
    {
     smul:=fun r q=>Quotient.liftOn' r (fun a=>a•q) (fun a b hab=>by
      have q4:b - a∈maximalIdeal A:=by
       simpa [sub_eq_neg_add] using QuotientAddGroup.leftRel_apply.mp hab
      have hba:b=a+(b - a):=by ring
      rw [hba,add_smul,q0 _ q4 q,add_zero])
     one_smul:=fun q=>one_smul A q
     mul_smul:=fun r s q=>Quotient.inductionOn₂' r s fun a b=>mul_smul a b q
     smul_zero:=fun r=>Quotient.inductionOn' r fun a=>smul_zero a
     smul_add:=fun r q₁ q₂=>Quotient.inductionOn' r fun a=>smul_add a q₁ q₂
     add_smul:=fun r s q=>Quotient.inductionOn₂' r s fun a b=>add_smul a b q
     zero_smul:=fun q=>zero_smul A q }
   haveI : IsScalarTower A kA (N⧸J):=⟨fun a r q=>Quotient.inductionOn' r fun b=>mul_smul a b q⟩
   have : Module.Finite kA (N⧸J):=Module.Finite.of_restrictScalars_finite A kA (N⧸J);have q2:Module.length A (N⧸J)=Module.length kA (N⧸J):=Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
   have q3:IsFiniteLength A (N⧸J):=by
    rw [← Module.length_ne_top_iff,q2,Module.length_eq_finrank];exact ENat.coe_ne_top _
   rw [← Module.length_ne_top_iff]
   rw [Module.length_eq_add_of_exact J.subtype J.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective J) (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ,Submodule.range_subtype]))]
   exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr q1,Module.length_ne_top_iff.mpr q3⟩
 ·
  rw [← Module.length_ne_top_iff,Module.length_eq_zero];exact ENat.zero_ne_top
lemma z120 {A M:Type} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]
  (Pred:∀ (N:Type) [AddCommGroup N] [Module A N],Prop)
  (q8:∀ (N₁ N₂ : Type) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂],(N₁ ≃ₗ[A] N₂)→Pred N₁ → Pred N₂)
  (q11:∀ (N:Type) [AddCommGroup N] [Module A N],Subsingleton N→Pred N)
  (q7:∀ (P:Ideal A),P.IsPrime→annihilator A M ≤ P→Pred (A⧸P))
  (q12:∀ (N₁ N₂ N₃ : Type) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
   [AddCommGroup N₃] [Module A N₃] (i:N₁ →ₗ[A] N₂) (p:N₂ →ₗ[A] N₃),
   Injective i→Surjective p→LinearMap.range i=LinearMap.ker p →
   Module.Finite A N₁ → Module.Finite A N₂ → Module.Finite A N₃ →
   annihilator A M ≤ annihilator A N₁ →
   annihilator A M ≤ annihilator A N₂ →
   annihilator A M ≤ annihilator A N₃ →
   Pred N₁ → Pred N₃ → Pred N₂) :
  Pred M:=by
 let S:Set (Submodule A M):={ N:Submodule A M | Pred N };have q14:(⊥ : Submodule A M)∈S:=q11 (⊥ : Submodule A M) inferInstance;obtain ⟨N₀,hN₀_mem,hN₀_max⟩:=set_has_maximal_iff_noetherian.mpr (inferInstance:IsNoetherian A M) S ⟨⊥,q14⟩
 by_cases htop:N₀ = ⊤
 ·
  subst htop;exact q8 (⊤ : Submodule A M) M Submodule.topEquiv hN₀_mem
 ·
  have hnt:∃ x:M⧸N₀,x≠0:=by
   by_contra h;push Not at h
   apply htop;rw [eq_top_iff];intro m _;exact (Submodule.Quotient.mk_eq_zero N₀).mp (h (Submodule.Quotient.mk m))
  let elAnn (x:M⧸N₀) : Ideal A :=
   {
    carrier:={ a:A | a•x=0 }
    add_mem':=fun {a b} ha hb=>by simp only [Set.mem_setOf_eq] at ha hb ⊢;rw [add_smul,ha,hb,add_zero]
    zero_mem':=by simp
    smul_mem':=fun r {a} ha=>by simp only [Set.mem_setOf_eq] at ha ⊢;rw [smul_eq_mul,mul_smul,ha,smul_zero] }
  let T:Set (Ideal A):={ I:Ideal A | ∃ x:M⧸N₀,x≠0∧I=elAnn x };obtain ⟨x_init,hx_init⟩:=hnt
  obtain ⟨P,⟨x₀,hx₀_ne,rfl⟩,hP_max⟩ :=
   set_has_maximal_iff_noetherian.mpr (inferInstance:IsNoetherian A A) T
    ⟨elAnn x_init,x_init,hx_init,rfl⟩
  have q1:(elAnn x₀).IsPrime:=by
   refine ⟨?_,?_⟩
   ·
    intro h1;have q13:(1:A)∈elAnn x₀ := h1.symm▸Submodule.mem_top;exact hx₀_ne (by simpa [elAnn] using q13)
   ·
    intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha,hb⟩
    have hbx:b•x₀ ≠ 0:=hb
    have hle:elAnn x₀ ≤ elAnn (b•x₀):=fun r hr=>by
     change r•(b•x₀)=0;rw [smul_comm,hr,smul_zero]
    have heq:elAnn x₀ = elAnn (b•x₀):=eq_of_le_of_not_lt hle (hP_max (elAnn (b•x₀)) ⟨b•x₀,hbx,rfl⟩)
    have q5:a∈elAnn (b•x₀):=by
     change a•(b•x₀)=0;rw [← mul_smul];exact hab
    exact ha (heq▸q5)
  have q2:annihilator A M ≤ elAnn x₀ := fun a ha=>by
   obtain ⟨m,rfl⟩:=Submodule.Quotient.mk_surjective N₀ x₀
   change Submodule.Quotient.mk (p:=N₀) (a•m)=0
   rw [Module.mem_annihilator.mp ha m,Submodule.Quotient.mk_zero]
  have q3:Pred (A⧸elAnn x₀):=q7 (elAnn x₀) q1 q2;obtain ⟨m₀,hm₀⟩:=Submodule.Quotient.mk_surjective N₀ x₀;let N₁ : Submodule A M:=N₀ ⊔ Submodule.span A {m₀}
  have hN₀_lt:N₀ < N₁ := by
   refine lt_of_le_of_ne le_sup_left fun heq=>hx₀_ne ?_
   rw [← hm₀,Submodule.Quotient.mk_eq_zero,heq];exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  let q10:N₀ →ₗ[A] N₁ := Submodule.inclusion le_sup_left;let K:Submodule A N₁ := N₀.comap N₁.subtype
  let ψ : A →ₗ[A] (N₁ ⧸ K) :=
   {
    toFun:=fun a=>Submodule.Quotient.mk
     ⟨a•m₀,Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl))⟩
    map_add':=fun a b=>by
     change Submodule.Quotient.mk _=Submodule.Quotient.mk _+Submodule.Quotient.mk _;rw [← Submodule.Quotient.mk_add];congr 1;apply Subtype.ext;exact add_smul a b m₀
    map_smul':=fun r a=>by
     change Submodule.Quotient.mk _=r•Submodule.Quotient.mk _;rw [← Submodule.Quotient.mk_smul]
     congr 1;apply Subtype.ext;exact mul_smul r a m₀ }
  have hψ_surj:Surjective ψ := fun q=>by
   obtain ⟨⟨y,hy⟩,rfl⟩:=Submodule.Quotient.mk_surjective K q;rw [Submodule.mem_sup] at hy;obtain ⟨n,hn,z,hz,rfl⟩:=hy;rw [Submodule.mem_span_singleton] at hz;obtain ⟨a,rfl⟩:=hz
   refine ⟨a,?_⟩
   change Submodule.Quotient.mk (p:=K) ⟨a•m₀,_⟩=Submodule.Quotient.mk (p:=K) ⟨n+a•m₀,_⟩
   rw [Submodule.Quotient.eq];change a•m₀ - (n+a•m₀)∈N₀
   have : a•m₀ - (n+a•m₀) = -n:=by abel
   rw [this];exact N₀.neg_mem hn
  have hψ_ker:LinearMap.ker ψ = elAnn x₀ := by
   ext a;simp only [LinearMap.mem_ker,ψ,LinearMap.coe_mk,AddHom.coe_mk,Submodule.Quotient.mk_eq_zero,K,Submodule.mem_comap,Submodule.coe_subtype];change a•m₀ ∈ N₀ ↔ a•x₀ = 0;rw [← hm₀]
   change a•m₀ ∈ N₀ ↔ Submodule.Quotient.mk (p:=N₀) (a•m₀)=0
   rw [Submodule.Quotient.mk_eq_zero]
  let eQ:(A⧸elAnn x₀) ≃ₗ[A] (N₁ ⧸ K):=(Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (ψ.quotKerEquivOfSurjective hψ_surj);have q4:Pred (N₁ ⧸ K):=q8 (A⧸elAnn x₀) (N₁ ⧸ K) eQ q3;have : Module.Finite A N₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N₀);have : Module.Finite A N₁ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N₁)
  have : Module.Finite A (N₁ ⧸ K):=inferInstance
  have hAnn_N₀ : annihilator A M ≤ annihilator A N₀ := fun a ha =>
   Module.mem_annihilator.mpr fun ⟨y,_⟩=>Subtype.ext (Module.mem_annihilator.mp ha y)
  have hAnn_N₁ : annihilator A M ≤ annihilator A N₁ := fun a ha =>
   Module.mem_annihilator.mpr fun ⟨y,_⟩=>Subtype.ext (Module.mem_annihilator.mp ha y)
  have q9:annihilator A M ≤ annihilator A (N₁ ⧸ K):=fun a ha =>
   Module.mem_annihilator.mpr fun q=>by
    obtain ⟨⟨y,hy⟩,rfl⟩:=Submodule.Quotient.mk_surjective K q;have h0:(⟨a•y,N₁.smul_mem a hy⟩ : N₁)=0:=Subtype.ext (Module.mem_annihilator.mp ha y)
    change Submodule.Quotient.mk (p:=K) (⟨a•y,N₁.smul_mem a hy⟩ : N₁)=0
    rw [h0,Submodule.Quotient.mk_zero]
  have q0:Injective q10:=Submodule.inclusion_injective le_sup_left
  have q6:LinearMap.range q10=LinearMap.ker K.mkQ:=by
   rw [Submodule.ker_mkQ];ext ⟨y,hy⟩
   exact ⟨fun ⟨⟨z,hz⟩,h⟩=>by
     have hzy:z=y:=congrArg (fun u:N₁=>(u:M)) h
     exact hzy▸hz,
    fun h=>⟨⟨y,h⟩,rfl⟩⟩
  have hPred_N₁ : Pred N₁ :=
   q12 N₀ N₁ (N₁ ⧸ K) q10 K.mkQ q0 (Submodule.mkQ_surjective K) q6
    inferInstance inferInstance inferInstance hAnn_N₀ hAnn_N₁ q9 hN₀_mem q4
  exact absurd hN₀_lt (hN₀_max N₁ hPred_N₁)
private lemma z121 {R M₁ M₂ M₃ : Type} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  (f:M₁ →ₗ[R] M₂) (g:M₂ →ₗ[R] M₃) :
  ∀ (zs:List R) (k : ℕ) (x:z80 R M₁ zs k),z84 g zs k (z84 f zs k x)=z84 (g.comp f) zs k x
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>z121 f g zs 0 x
 | _ :: zs,i+1,(a,b)=>Prod.ext (z121 f g zs (i+1) a) (z121 f g zs i b)
private lemma z122 {R M:Type} [CommRing R] [AddCommGroup M] [Module R M] :
  ∀ (zs:List R) (k : ℕ) (x:z80 R M zs k),z84 (LinearMap.id:M →ₗ[R] M) zs k x=x
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | _ :: zs,0,x=>z122 zs 0 x
 | _ :: zs,i+1,(a,b)=>Prod.ext (z122 zs (i+1) a) (z122 zs i b)
lemma z123 {A:Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
  ∀ (zs:List A),(∀ z∈zs,z∈maximalIdeal A) →
  ∀ (M:Type) [AddCommGroup M] [Module A M] [Module.Finite A M],((annihilator A M⊔ofList zs).radical=maximalIdeal A∨Subsingleton M)→(∀ k,IsFiniteLength A (z94 A M zs k))∧(supportDim A M < (zs.length:WithBot ℕ∞)→z115 A M zs=0)∧(supportDim A M=(zs.length:WithBot ℕ∞)→0 < z115 A M zs):=by
 intro zs hzs
 induction zs with
 | nil =>
  intro M _ _ _ hM
  have q59:∀ k,IsFiniteLength A (z94 A M [] k):=fun k=>by
   have : Module.Finite A (z94 A M [] k):=z96 [] k
   refine z119 ?_
   rcases hM with hrad | hsub
   ·
    simp only [Ideal.ofList_nil,sup_bot_eq] at hrad
    by_cases hnt:Subsingleton (z94 A M [] k)
    · exact Or.inr hnt
    ·
     left
     refine le_antisymm ?_ ?_
     ·
      rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
      have hne:annihilator A (z94 A M [] k) ≠ ⊤ := fun h1=>hnt <|
       subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) x
      exact le_maximalIdeal hne
     ·
      rw [← hrad]
      exact Ideal.radical_mono fun a ha =>
       Module.mem_annihilator.mpr (z102 [] k (Module.mem_annihilator.mp ha))
   ·
    right
    cases k with
    | zero=>exact inferInstance
    | succ i=>exact z95 [] (i+1) (by simp)
  refine ⟨q59,?_,?_⟩
  ·
   intro hlt
   have q58:supportDim A M = ⊥ := by
    cases hd:supportDim A M with
    | bot=>rfl
    | coe d =>
     rw [hd] at hlt;simp only [List.length_nil,Nat.cast_zero] at hlt;exact absurd hlt (not_lt.mpr (WithBot.coe_le_coe.mpr (OrderBot.bot_le d)))
   have : Subsingleton M:=(Module.supportDim_eq_bot_iff_subsingleton A M).mp q58;have : Subsingleton (z94 A M [] 0):=inferInstance;unfold z115;simp [Module.length_eq_zero]
  ·
   intro heq;have hnt:Nontrivial M:=(Module.supportDim_ne_bot_iff_nontrivial A M).mp (by rw [heq];simp);obtain ⟨e0⟩:=z101 (R:=A) (M:=M) []
   have q6:ofList ([] : List A)•(⊤ : Submodule A M) = ⊥ := by simp
   let eM:z94 A M [] 0 ≃ₗ[A] M:=e0.trans ((Submodule.quotEquivOfEq _ _ q6).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
   have q17:0 < Module.length A (z94 A M [] 0):=by
    rw [eM.length_eq];exact Module.length_pos
   have q0:Module.length A (z94 A M [] 0) ≠ ⊤ := Module.length_ne_top_iff.mpr (q59 0)
   have q5:0 < (Module.length A (z94 A M [] 0)).toNat:=by
    cases hL:Module.length A (z94 A M [] 0) with
    | top=>exact absurd hL q0
    | coe n =>
     rw [hL] at q17;simpa using q17
   unfold z115;simp only [List.length_nil,zero_add,Finset.sum_range_one,pow_zero,one_mul];exact Int.natCast_pos.mpr q5
 | cons z zs ih =>
  have q34:z∈maximalIdeal A:=hzs z List.mem_cons_self
  have hzs':∀ w∈zs,w∈maximalIdeal A:=fun w hw=>hzs w (List.mem_cons_of_mem z hw)
  intro M _ _ _ hM
  have q24:∀ (N:Type) [AddCommGroup N] [Module A N] [Module.Finite A N],annihilator A M ≤ annihilator A N→∀ k,IsFiniteLength A (z94 A N (z :: zs) k):=fun N _ _ _ hAnn k=>by
   have : Module.Finite A (z94 A N (z :: zs) k):=z96 (z :: zs) k
   refine z119 ?_
   by_cases hsub:Subsingleton (z94 A N (z :: zs) k)
   · exact Or.inr hsub
   ·
    rcases hM with hrad | hMsub
    ·
     left
     refine le_antisymm ?_ ?_
     ·
      rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
      have hne:annihilator A (z94 A N (z :: zs) k) ≠ ⊤ := fun h1=>hsub <|
       subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) x
      exact le_maximalIdeal hne
     ·
      rw [← hrad]
      refine Ideal.radical_mono (sup_le ?_ ?_)
      ·
       intro a ha
       exact Module.mem_annihilator.mpr
        (z102 (z :: zs) k (Module.mem_annihilator.mp (hAnn ha)))
      ·
       rw [ofList,span_le];intro w hw;exact Module.mem_annihilator.mpr (z106 (z :: zs) k hw)
    ·
     right
     have h1:(1:A)∈annihilator A M:=Module.mem_annihilator.mpr fun m=>Subsingleton.elim _ _
     have : Subsingleton N:=subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
      simpa using Module.mem_annihilator.mp (hAnn h1) x
     have h0:∀ x:z94 A N (z :: zs) k,(1:A)•x=0:=z102 (z :: zs) k fun n=>Subsingleton.elim _ _
     exact subsingleton_iff_forall_eq 0 |>.mpr fun x=>by simpa using h0 x
  let Pred (N:Type) [AddCommGroup N] [Module A N] : Prop:=(supportDim A N < ((z :: zs).length:WithBot ℕ∞)→z115 A N (z :: zs)=0)∧(supportDim A N=((z :: zs).length:WithBot ℕ∞)→0 < z115 A N (z :: zs))
  have q46:Pred M:=by
   refine z120 (A:=A) (M:=M) Pred ?_ ?_ ?_ ?_
   ·
    intro N₁ N₂ _ _ _ _ e ⟨h1,h2⟩;have q50:supportDim A N₁ = supportDim A N₂ := Module.supportDim_eq_of_equiv e
    have q54:z115 A N₁ (z :: zs)=z115 A N₂ (z :: zs):=by
     unfold z115
     refine Finset.sum_congr rfl fun k _ => ?_
     congr 2
     let q52:z97 A N₁ (z :: zs) ≅ z97 A N₂ (z :: zs) :=
      HomologicalComplex.Hom.isoOfComponents
       (fun j =>
        {
         hom:=ModuleCat.ofHom (z84 e.toLinearMap (z :: zs) j)
         inv:=ModuleCat.ofHom (z84 e.symm.toLinearMap (z :: zs) j)
         hom_inv_id:=by
          apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;let x':z80 A N₁ (z :: zs) j:=x;change z84 e.symm.toLinearMap (z :: zs) j (z84 e.toLinearMap (z :: zs) j x')=x';rw [z121,LinearEquiv.symm_comp,z122]
         inv_hom_id:=by
          apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;let x':z80 A N₂ (z :: zs) j:=x;change z84 e.toLinearMap (z :: zs) j (z84 e.symm.toLinearMap (z :: zs) j x')=x'
          rw [z121,LinearEquiv.comp_symm,z122] })
       (fun j l hjl=>by
        have hj:j=l+1:=by change l+1=j at hjl;exact hjl.symm
        subst hj;apply ModuleCat.hom_ext;apply LinearMap.ext;intro x;change ((z97 A N₂ (z :: zs)).d (l+1) l).hom (z84 e.toLinearMap (z :: zs) (l+1) x)=z84 e.toLinearMap (z :: zs) l (((z97 A N₁ (z :: zs)).d (l+1) l).hom x);rw [z98,z98]
        exact (z85 e.toLinearMap (z :: zs) l x).symm)
     obtain ⟨eH1⟩:=z99 (R:=A) (M:=N₁) (z :: zs) k;obtain ⟨eH2⟩:=z99 (R:=A) (M:=N₂) (z :: zs) k
     let eH:=eH1.symm.trans (((HomologicalComplex.homologyFunctor (ModuleCat.{0} A)
      (ComplexShape.down ℕ) k).mapIso q52).toLinearEquiv.trans eH2)
     exact congrArg ENat.toNat eH.length_eq
    exact ⟨fun hlt=>q54▸h1 (q50▸hlt),fun heq=>q54▸h2 (q50▸heq)⟩
   ·
    intro N _ _ hsub
    have q45:z115 A N (z :: zs)=0:=by
     unfold z115
     refine Finset.sum_eq_zero fun k _ => ?_
     have : Subsingleton (z94 A N (z :: zs) k) :=
      subsingleton_iff_forall_eq 0 |>.mpr fun x=>by
       have:=z102 (z :: zs) k (a:=(1:A)) (fun n=>Subsingleton.elim _ _) x
       simpa using this
     simp [Module.length_eq_zero]
    exact ⟨fun _=>q45,fun heq=>by
     rw [Module.supportDim_eq_bot_of_subsingleton] at heq
     exact absurd heq WithBot.bot_ne_coe⟩
   ·
    intro P hP hAnnP
    have q38:(P⊔ofList (z :: zs)).radical=maximalIdeal A:=by
     rcases hM with hrad | hMsub
     ·
      refine le_antisymm ?_ ?_
      ·
       rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff]
       refine sup_le (le_maximalIdeal hP.ne_top) ?_
       rw [ofList,span_le]
       exact fun w hw=>hzs w hw
      ·
       rw [← hrad];exact Ideal.radical_mono (sup_le_sup_right hAnnP _)
     ·
      exfalso
      have h1:(1:A)∈annihilator A M:=Module.mem_annihilator.mpr fun m=>Subsingleton.elim _ _
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (hAnnP h1) isUnit_one)
    have q16:supportDim A (A⧸P)=ringKrullDim (A⧸P):=Module.supportDim_quotient_eq_ringKrullDim P
    by_cases hzP:z∈P
    ·
     have q31:∀ x:A⧸P,z•x=0:=fun x=>by
      obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x;change Ideal.Quotient.mk P (z*a)=0;rw [Ideal.Quotient.eq_zero_iff_mem];exact P.mul_mem_right a hzP
     have hradP':(P⊔ofList zs).radical=maximalIdeal A:=by
      have q57:P⊔ofList (z :: zs)=P⊔ofList zs:=by
       rw [Ideal.ofList_cons,← sup_assoc,sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hzP))]
      rwa [← q57]
     have q23:∀ k,IsFiniteLength A (z94 A (A⧸P) zs k):=(ih hzs' (A⧸P) (Or.inl (by rwa [Ideal.annihilator_quotient]))).1
     have q43:z115 A (A⧸P) (z :: zs)=0:=by
      unfold z115;simp only [List.length_cons];rw [Finset.sum_range_succ'];obtain ⟨e0⟩:=z107 (R:=A) (M:=A⧸P) z zs q31
      have q42:∀ i : ℕ,
        (Module.length A (z94 A (A⧸P) (z :: zs) (i+1))).toNat =
         (Module.length A (z94 A (A⧸P) zs (i+1))).toNat+(Module.length A (z94 A (A⧸P) zs i)).toNat:=fun i=>by
       obtain ⟨ei⟩:=z108 (R:=A) (M:=A⧸P) z zs q31 i
       rw [ei.length_eq,Module.length_prod,
        ENat.toNat_add (Module.length_ne_top_iff.mpr (q23 (i+1)))
         (Module.length_ne_top_iff.mpr (q23 i))]
      have q2:∀ m : ℕ,
        (∑ i∈Finset.range (m+1),
         (-1 : ℤ) ^ (i+1) *
          (((Module.length A (z94 A (A⧸P) zs (i+1))).toNat : ℤ)+((Module.length A (z94 A (A⧸P) zs i)).toNat : ℤ))) +
         (-1 : ℤ) ^ 0*((Module.length A (z94 A (A⧸P) zs 0)).toNat : ℤ) =
        (-1 : ℤ) ^ (m+1)*((Module.length A (z94 A (A⧸P) zs (m+1))).toNat : ℤ):=by
       intro m
       induction m with
       | zero=>simp
       | succ m ihm =>
        rw [Finset.sum_range_succ];push_cast at ihm ⊢;ring_nf at ihm ⊢
        linarith
      have q47:(Module.length A (z94 A (A⧸P) (z :: zs) 0)).toNat=(Module.length A (z94 A (A⧸P) zs 0)).toNat:=by rw [e0.length_eq]
      have q30 : ∑ i∈Finset.range (zs.length+1),(-1 : ℤ) ^ (i+1)*(Module.length A (z94 A (A⧸P) (z :: zs) (i+1))).toNat =
        ∑ i∈Finset.range (zs.length+1),
         (-1 : ℤ) ^ (i+1) *
          (((Module.length A (z94 A (A⧸P) zs (i+1))).toNat : ℤ)+((Module.length A (z94 A (A⧸P) zs i)).toNat : ℤ)):=by
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [q42 i,Nat.cast_add]
      rw [q30,q47,q2 zs.length];have : Subsingleton (z94 A (A⧸P) zs (zs.length+1)):=z95 zs (zs.length+1) (Nat.lt_succ_self _);rw [Module.length_eq_zero];simp
     have q20:ringKrullDim (A⧸P) ≤ (zs.length:WithBot ℕ∞):=by
      classical
      let : IsLocalRing (A⧸P):=z36 P;let s:Finset (A⧸P):=(zs.map (Ideal.Quotient.mk P)).toFinset;have q22:s.card ≤ zs.length:=(List.toFinset_card_le _).trans (by rw [List.length_map]);let J:Ideal (A⧸P):=span (s:Set (A⧸P))
      have q39:J=(ofList zs).map (Ideal.Quotient.mk P):=by
       change span (s:Set (A⧸P))=_;rw [ofList,map_span];congr 1;ext y;change y∈(s:Set (A⧸P))↔_;rw [Finset.mem_coe,List.mem_toFinset,List.mem_map,Set.mem_image];rfl
      have q35:(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal A:=by
       have : (maximalIdeal (A⧸P)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)).IsMaximal:=comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective;exact eq_maximalIdeal ‹_›
      have q32:J.radical=maximalIdeal (A⧸P):=by
       rw [q39];ext x;obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x;change (Ideal.Quotient.mk P a∈((ofList zs).map (Ideal.Quotient.mk P)).radical)↔a∈(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P);rw [q35,← hradP'];constructor
       ·
        rintro ⟨k,hk⟩;rw [← map_pow,mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hk;obtain ⟨b,hb,hab⟩:=hk;have q48:a ^ k - b∈P:=Ideal.Quotient.eq.mp hab.symm
        refine ⟨k,?_⟩
        have : a ^ k=(a ^ k - b)+b:=by ring
        rw [this];exact Ideal.add_mem _ (mem_sup_left q48) (mem_sup_right hb)
       ·
        rintro ⟨k,hk⟩;rw [Submodule.mem_sup] at hk;obtain ⟨p,hp,q,hq,ha⟩:=hk
        refine ⟨k,?_⟩
        rw [← map_pow,← ha,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hp,zero_add];exact mem_map_of_mem _ hq
      have q9:J ≠ ⊤ := fun h=>(maximalIdeal.isMaximal (A⧸P)).ne_top
       (by rw [← q32,h,Ideal.radical_top])
      have q41:ringKrullDim ((A⧸P)⧸J)=0:=by
       have : Nontrivial ((A⧸P)⧸J):=Ideal.Quotient.nontrivial_iff.mpr q9;let : IsLocalRing ((A⧸P)⧸J):=z36 J
       refine le_antisymm ?_ (ringKrullDim_nonneg_of_nontrivial)
       have q33:∀ (q:Ideal ((A⧸P)⧸J)),q.IsPrime→q=maximalIdeal ((A⧸P)⧸J):=fun q hq=>by
        have hle:J ≤ q.comap (Ideal.Quotient.mk J):=by
         intro x hx;rw [mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx];exact q.zero_mem
        have q21:maximalIdeal (A⧸P) ≤ q.comap (Ideal.Quotient.mk J):=by
         rw [← q32];exact (Ideal.IsPrime.radical_le_iff (Ideal.comap_isPrime _ q)).mpr hle
        have q4:q.comap (Ideal.Quotient.mk J)=maximalIdeal (A⧸P):=le_antisymm (le_maximalIdeal (Ideal.comap_isPrime _ q).ne_top) q21;have q44:=Ideal.Quotient.mk_surjective (I:=J)
        have q3:(maximalIdeal ((A⧸P)⧸J)).comap (Ideal.Quotient.mk J)=maximalIdeal (A⧸P):=by
         have : (maximalIdeal ((A⧸P)⧸J)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal ((A⧸P)⧸J)).comap (Ideal.Quotient.mk J)).IsMaximal:=comap_isMaximal_of_surjective _ q44;exact eq_maximalIdeal ‹_›
        exact Ideal.comap_injective_of_surjective _ q44 (q4.trans q3.symm)
       rw [ringKrullDim,Order.krullDim_eq_iSup_length];simp only [WithBot.coe_iSup (OrderTop.bddAbove _),iSup_le_iff];intro c
       have q53:c.length=0:=by
        by_contra hne
        have hlt:c ⟨0,by omega⟩ < c ⟨1,by omega⟩:=c.strictMono (Fin.mk_lt_mk.mpr (by omega));have h0:=q33 (c ⟨0,by omega⟩).asIdeal (c ⟨0,by omega⟩).isPrime;have h1:=q33 (c ⟨1,by omega⟩).asIdeal (c ⟨1,by omega⟩).isPrime;exact hlt.ne (PrimeSpectrum.ext (h0.trans h1.symm))
       simp [q53]
      have hkr:=ringKrullDim_le_ringKrullDim_quotient_add_card (R:=A⧸P) s
       (fun y hy=>by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal];simp only [s,Finset.mem_coe,List.mem_toFinset,List.mem_map] at hy;obtain ⟨w,hw,rfl⟩:=hy;change w∈(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P);rw [q35]
        exact hzs' w hw)
      rw [q41,zero_add] at hkr;exact hkr.trans (WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr q22))
     refine ⟨fun _=>q43,fun heq => ?_⟩
     exfalso;rw [q16] at heq
     have hlt:ringKrullDim (A⧸P) < ((z :: zs).length:WithBot ℕ∞):=by
      refine lt_of_le_of_lt q20 ?_
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one];exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
     exact hlt.ne heq
    ·
     have q28:IsSMulRegular (A⧸P) z:=fun a b hab=>by
      obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective b;change Ideal.Quotient.mk P (z*x)=Ideal.Quotient.mk P (z*y) at hab;rw [Ideal.Quotient.eq] at hab ⊢
      have q61:z*(x - y)∈P:=by simpa [mul_sub] using hab
      exact (hP.mem_or_mem q61).resolve_left hzP
     let zAP:Submodule A (A⧸P):=LinearMap.range (z•LinearMap.id (R:=A) (M:=A⧸P));let Qz:=(A⧸P)⧸zAP;let q56:A →ₗ[A] Qz:=zAP.mkQ.comp P.mkQ;have q1:Surjective q56:=(Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
     have q7:LinearMap.ker q56=P⊔span {z}:=by
      ext a;rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p:=zAP) (Ideal.Quotient.mk P a)=0↔a∈P⊔span {z}
      rw [Submodule.Quotient.mk_eq_zero];constructor
      ·
       rintro ⟨q,hq⟩;obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective q;have hq':Ideal.Quotient.mk P (z*b)=Ideal.Quotient.mk P a:=hq;have q48:a - z*b∈P:=Ideal.Quotient.eq.mp hq'.symm
       have : a=(a - z*b)+z*b:=by ring
       rw [this]
       exact Ideal.add_mem _ (mem_sup_left q48)
        (mem_sup_right (Ideal.mul_mem_right b _ (subset_span rfl)))
      ·
       intro ha;rw [Submodule.mem_sup] at ha;obtain ⟨p,hp,r,hr,rfl⟩:=ha;obtain ⟨b,rfl⟩:=mem_span_singleton.mp hr
       refine ⟨Ideal.Quotient.mk P b,?_⟩
       change Ideal.Quotient.mk P (z*b)=Ideal.Quotient.mk P (p+z*b);rw [Ideal.Quotient.eq]
       have : z*b - (p+z*b) = -p:=by ring
       rw [this];exact P.neg_mem hp
     let eQz:(A⧸(P⊔span {z})) ≃ₗ[A] Qz:=(Submodule.quotEquivOfEq _ _ q7.symm).trans (q56.quotKerEquivOfSurjective q1)
     have q36:(annihilator A Qz⊔ofList zs).radical=maximalIdeal A:=by
      have q27:annihilator A Qz=P⊔span {z}:=by
       rw [← Ideal.annihilator_quotient (I:=P⊔span {z})]
       ext a;simp only [Module.mem_annihilator]
       exact ⟨fun h x=>eQz.injective (by rw [map_smul,map_zero];exact h (eQz x)),
        fun h y=>by
         have:=h (eQz.symm y);rw [← map_smul,map_eq_zero_iff eQz.symm eQz.symm.injective] at this
         exact this⟩
      rw [q27,sup_assoc,← Ideal.ofList_cons];exact q38
     have q18:z115 A (A⧸P) (z :: zs)=z115 A Qz zs:=by
      unfold z115;simp only [List.length_cons];rw [Finset.sum_range_succ]
      have q55:(Module.length A (z94 A (A⧸P) (z :: zs) (zs.length+1))).toNat=0:=by
       obtain ⟨e⟩:=z109 z zs q28 (zs.length+1);have : Subsingleton (z94 A Qz zs (zs.length+1)):=z95 zs (zs.length+1) (Nat.lt_succ_self _);rw [e.length_eq,Module.length_eq_zero];rfl
      rw [q55,Nat.cast_zero,mul_zero,add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨ek⟩:=z109 z zs q28 k;rw [ek.length_eq]
     have q25:supportDim A Qz+1=supportDim A (A⧸P):=by
      rw [← Module.supportDim_eq_of_equiv eQz,Module.supportDim_quotient_eq_ringKrullDim,q16];let : IsLocalRing (A⧸P):=z36 P;have q10:IsSMulRegular (A⧸P) (Ideal.Quotient.mk P z):=q28
      have q11:Ideal.Quotient.mk P z∈maximalIdeal (A⧸P):=by
       have q35:(maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)=maximalIdeal A:=by
        have : (maximalIdeal (A⧸P)).IsMaximal:=maximalIdeal.isMaximal _;have : ((maximalIdeal (A⧸P)).comap (Ideal.Quotient.mk P)).IsMaximal:=comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective;exact eq_maximalIdeal ‹_›
       rw [← mem_comap,q35];exact q34
      have q14:ringKrullDim ((A⧸P)⧸span {Ideal.Quotient.mk P z})+1 =
        ringKrullDim (A⧸P) :=
       ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim q10 q11
      let mkD:A →+* ((A⧸P)⧸span {Ideal.Quotient.mk P z}):=(Ideal.Quotient.mk _).comp (Ideal.Quotient.mk P);have q8:Surjective mkD:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      have q12:RingHom.ker mkD=P⊔span {z}:=by
       ext a;simp only [mkD,RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,mem_span_singleton];constructor
       ·
        rintro ⟨q,hq⟩;obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective q;have q48:a - z*b∈P:=Ideal.Quotient.eq.mp hq
        have : a=(a - z*b)+z*b:=by ring
        rw [this]
        exact Ideal.add_mem _ (mem_sup_left q48)
         (mem_sup_right (Ideal.mul_mem_right b _ (subset_span rfl)))
       ·
        intro ha;rw [Submodule.mem_sup] at ha;obtain ⟨p,hp,r,hr,rfl⟩:=ha;obtain ⟨b,rfl⟩:=mem_span_singleton.mp hr
        refine ⟨Ideal.Quotient.mk P b,?_⟩
        change Ideal.Quotient.mk P (p+z*b)=Ideal.Quotient.mk P (z*b);rw [Ideal.Quotient.eq]
        have : p+z*b - z*b=p:=by ring
        rw [this];exact hp
      let q37:(A⧸(P⊔span {z})) ≃+* ((A⧸P)⧸span {Ideal.Quotient.mk P z}):=(Ideal.quotEquivOfEq q12.symm).trans (RingHom.quotientKerEquivOfSurjective q8);rw [RingEquiv.ringKrullDim q37,q14]
     obtain ⟨_,ih_lt,ih_eq⟩:=ih hzs' Qz (Or.inl q36);dsimp only [Pred];rw [q18]
     refine ⟨fun hlt=>ih_lt ?_,fun heq=>ih_eq ?_⟩
     ·
      rw [← q25,List.length_cons,Nat.cast_add,Nat.cast_one] at hlt
      cases hd:supportDim A Qz with
      | bot=>simp
      | coe d =>
       rw [hd] at hlt
       cases d with
       | top =>
        exfalso
        have q55:(↑(⊤ : ℕ∞) : WithBot ℕ∞)+1=(⊤ : WithBot ℕ∞):=by
         change (↑((⊤ : ℕ∞)+1) : WithBot ℕ∞)=↑(⊤ : ℕ∞);simp
        rw [q55] at hlt;exact not_lt.mpr le_top hlt
       | coe m =>
        have hm:(↑(m : ℕ∞) : WithBot ℕ∞)+1=((m+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        rw [hm,hz] at hlt
        have hlt':m+1 < zs.length+1:=by exact_mod_cast hlt
        have hlt'':m < zs.length:=by omega
        exact_mod_cast hlt''
     ·
      rw [← q25,List.length_cons,Nat.cast_add,Nat.cast_one] at heq
      cases hd:supportDim A Qz with
      | bot =>
       exfalso
       have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
       rw [hd,WithBot.bot_add,hz] at heq;exact WithBot.bot_ne_coe heq
      | coe d =>
       rw [hd] at heq
       cases d with
       | top =>
        exfalso
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have q55:(↑(⊤ : ℕ∞) : WithBot ℕ∞)+1=(↑(⊤ : ℕ∞) : WithBot ℕ∞):=by
         change (↑((⊤ : ℕ∞)+1) : WithBot ℕ∞)=↑(⊤ : ℕ∞);simp
        rw [q55,hz] at heq;exact ENat.natCast_ne_top _ (WithBot.coe_inj.mp heq).symm
       | coe m =>
        have hm:(↑(m : ℕ∞) : WithBot ℕ∞)+1=((m+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        have hz:((zs.length : ℕ) : WithBot ℕ∞)+1=((zs.length+1 : ℕ) : WithBot ℕ∞):=by push_cast;rfl
        rw [hm,hz] at heq
        have heq':m+1=zs.length+1:=by exact_mod_cast heq
        have heq'':m=zs.length:=by omega
        exact_mod_cast heq''
   ·
    intro N₁ N₂ N₃ _ _ _ _ _ _ fi fp hfi hfp hker _ _ _ hAnn1 hAnn2 hAnn3 ⟨h1_lt,h1_eq⟩ ⟨h3_lt,h3_eq⟩;have q54:z115 A N₂ (z :: zs)=z115 A N₁ (z :: zs)+z115 A N₃ (z :: zs):=z118 fi fp hfi hfp hker (z :: zs) (q24 N₁ hAnn1) (q24 N₂ hAnn2) (q24 N₃ hAnn3);have q40:supportDim A N₁ ≤ supportDim A N₂ := Module.supportDim_le_of_injective fi hfi
    have q49:supportDim A N₃ ≤ supportDim A N₂ := Module.supportDim_le_of_surjective fp hfp
    have q13:supportDim A N₂ ≤ max (supportDim A N₁) (supportDim A N₃):=by
     by_cases hsub2:Subsingleton N₂
     · rw [Module.supportDim_eq_bot_of_subsingleton];exact bot_le
     ·
      have hnt2:Nontrivial N₂ := not_subsingleton_iff_nontrivial.mp hsub2
      have q15:annihilator A N₂ ≠ ⊤ := fun h1=>hsub2 <|
       subsingleton_iff_forall_eq 0 |>.mpr fun y=>by
        simpa using Module.mem_annihilator.mp (h1▸Submodule.mem_top:(1:A)∈_) y
      haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₂ : Set A)) :=
       ⟨⟨⟨maximalIdeal A,(maximalIdeal.isMaximal A).isPrime⟩,by
        rw [PrimeSpectrum.mem_zeroLocus]
        exact le_maximalIdeal q15⟩⟩
      have q26:annihilator A N₁ * annihilator A N₃ ≤ annihilator A N₂ := by
       rw [Ideal.mul_le];intro a ha b hb;rw [Module.mem_annihilator];intro y
       have hpy:fp (b•y)=0:=by
        rw [map_smul];exact Module.mem_annihilator.mp hb (fp y)
       obtain ⟨x,hx⟩:=LinearMap.mem_range.mp (hker.symm▸LinearMap.mem_ker.mpr hpy);rw [mul_smul,← hx,← map_smul,Module.mem_annihilator.mp ha x,map_zero]
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,Module.supportDim_eq_ringKrullDim_quotient_annihilator,Module.supportDim_eq_ringKrullDim_quotient_annihilator,
       ringKrullDim_quotient,ringKrullDim_quotient,ringKrullDim_quotient]
      rw [Order.krullDim_eq_iSup_length];simp only [WithBot.coe_iSup (OrderTop.bddAbove _),iSup_le_iff];intro c
      have q29:annihilator A N₂ ≤ (c 0).1.asIdeal:=by
       have:=(c 0).2;rwa [PrimeSpectrum.mem_zeroLocus] at this
      have hor:annihilator A N₁ ≤ (c 0).1.asIdeal∨annihilator A N₃ ≤ (c 0).1.asIdeal:=(c 0).1.isPrime.mul_le.mp (q26.trans q29)
      rcases hor with h1 | h3
      ·
       refine le_trans ?_ (le_max_left _ _)
       let c1:LTSeries (PrimeSpectrum.zeroLocus (annihilator A N₁ : Set A)) :=
        {
         length:=c.length
         toFun:=fun j=>⟨(c j).1,by
          rw [PrimeSpectrum.mem_zeroLocus]
          exact h1.trans (c.monotone (Fin.zero_le j))⟩
         step:=fun j=>c.step j }
       haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₁ : Set A)):=⟨c1 0⟩
       rw [Order.krullDim_eq_iSup_length]
       exact WithBot.coe_le_coe.mpr (le_iSup (fun s:LTSeries _=>(s.length : ℕ∞)) c1)
      ·
       refine le_trans ?_ (le_max_right _ _)
       let c3:LTSeries (PrimeSpectrum.zeroLocus (annihilator A N₃ : Set A)) :=
        {
         length:=c.length
         toFun:=fun j=>⟨(c j).1,by
          rw [PrimeSpectrum.mem_zeroLocus]
          exact h3.trans (c.monotone (Fin.zero_le j))⟩
         step:=fun j=>c.step j }
       haveI : Nonempty (PrimeSpectrum.zeroLocus (annihilator A N₃ : Set A)):=⟨c3 0⟩
       rw [Order.krullDim_eq_iSup_length]
       exact WithBot.coe_le_coe.mpr (le_iSup (fun s:LTSeries _=>(s.length : ℕ∞)) c3)
    refine ⟨fun hlt => ?_,fun heq => ?_⟩
    · rw [q54,h1_lt (lt_of_le_of_lt q40 hlt),h3_lt (lt_of_le_of_lt q49 hlt),add_zero]
    ·
     rw [q54];have q60:supportDim A N₁ ≤ ((z :: zs).length:WithBot ℕ∞):=heq▸q40;have q51:supportDim A N₃ ≤ ((z :: zs).length:WithBot ℕ∞):=heq▸q49
     rcases q60.eq_or_lt with h1e | h1l
     ·
      rcases q51.eq_or_lt with h3e | h3l
      · linarith [h1_eq h1e,h3_eq h3e]
      · rw [h3_lt h3l,add_zero];exact h1_eq h1e
     ·
      rcases q51.eq_or_lt with h3e | h3l
      · rw [h1_lt h1l,zero_add];exact h3_eq h3e
      ·
       exfalso;have q19:max (supportDim A N₁) (supportDim A N₃) < ((z :: zs).length:WithBot ℕ∞):=max_lt h1l h3l;exact (lt_of_le_of_lt q13 q19).ne heq
  exact ⟨q24 M le_rfl,q46.1,q46.2⟩
end KoszulPositivity
section DiagonalTorAndPositivity
noncomputable def z124 (D:Type) [CommRing D] : (n : ℕ)→List (z0 D n)
 | 0=>[]
 | n+1=>PowerSeries.X :: (z124 D n).map PowerSeries.C
lemma z125 (D:Type) [CommRing D] :
  ∀ n : ℕ,(z124 D n).length=n
 | 0=>rfl
 | n+1=>by simp [z124,z125 D n]
lemma z126 (D:Type) [CommRing D] :
  ∀ n : ℕ,ofList (z124 D n)=span (Set.range (z14 D (n:=n)))
 | 0=>by
  simp [z124,ofList,Set.range_eq_empty]
 | n+1=>by
  rw [z124,Ideal.ofList_cons]
  have q0:ofList ((z124 D n).map PowerSeries.C)=(ofList (z124 D n)).map PowerSeries.C:=by
   rw [ofList,ofList,map_span];congr 1;ext y;simp
  rw [q0,z126 D n,map_span]
  refine le_antisymm (sup_le ?_ ?_) ?_
  ·
   rw [span_singleton_le_iff_mem];exact subset_span ⟨Fin.last n,by simp [z14]⟩
  ·
   rw [span_le];rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;exact subset_span ⟨j.castSucc,by simp [z14]⟩
  ·
   rw [span_le];rintro _ ⟨i,rfl⟩
   refine Fin.lastCases ?_ ?_ i
   · exact mem_sup_left (by simp [z14])
   ·
    intro j;exact mem_sup_right (subset_span ⟨z14 D j,⟨j,rfl⟩,by simp [z14]⟩)
lemma z127 (D:Type) [CommRing D] [IsLocalRing D] :
  ∀ (n : ℕ) (z:z0 D n),z∈z124 D n→z∈maximalIdeal (z0 D n)
 | 0,_,hz=>absurd hz List.not_mem_nil
 | n+1,z,hz=>by
  rw [z124,List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact z4
  ·
   rw [List.mem_map] at hz';obtain ⟨w,hw,rfl⟩:=hz';rw [z3,PowerSeries.constantCoeff_C];exact z127 D n w hw
lemma z128 {R S:Type} [CommRing R] [CommRing S] (eR:R ≃+* S) :
  ∀ (zs:List R) {M' N':Type} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module S N']
   (eM:M' ≃+ N'),(∀ (r:R) (x:M'),eM (r•x)=eR r•eM x) →
   z110 M' zs→z110 N' (zs.map eR)
 | [],_,_,_,_,_,_,_,_,_=>trivial
 | z :: zs,M',N',_,_,_,_,eM,hsmul,⟨hz,hrest⟩=>by
  have q0:∀ (s:S) (y:N'),eM.symm (s•y)=eR.symm s•eM.symm y:=fun s y=>by
   apply eM.injective;rw [eM.apply_symm_apply,hsmul,eR.apply_symm_apply,eM.apply_symm_apply]
  have hzN:IsSMulRegular N' (eR z):=fun y₁ y₂ hy=>by
   apply eM.symm.injective;apply hz;have h1:eM.symm (eR z•y₁)=eM.symm (eR z•y₂):=congrArg eM.symm hy;rw [q0,q0,eR.symm_apply_apply] at h1;exact h1
  refine ⟨hzN,?_⟩
  let zM:Submodule R M':=LinearMap.range (z•LinearMap.id (R:=R) (M:=M'));let zN:Submodule S N':=LinearMap.range (eR z•LinearMap.id (R:=S) (M:=N'))
  have q2:∀ x:M',x∈zM↔eM x∈zN:=fun x=>by
   simp only [zM,zN,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply];constructor
   ·
    rintro ⟨a,rfl⟩;exact ⟨eM a,(hsmul z a).symm⟩
   ·
    rintro ⟨b,hb⟩
    refine ⟨eM.symm b,eM.injective ?_⟩
    rw [hsmul z (eM.symm b),eM.apply_symm_apply,hb]
  let eQ:(M'⧸zM) ≃+ (N'⧸zN) :=
   {
    toFun:=QuotientAddGroup.lift zM.toAddSubgroup
     ((QuotientAddGroup.mk' zN.toAddSubgroup).comp eM.toAddMonoidHom) (fun x hx=>by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
      exact (q2 x).mp hx)
    invFun:=QuotientAddGroup.lift zN.toAddSubgroup
     ((QuotientAddGroup.mk' zM.toAddSubgroup).comp eM.symm.toAddMonoidHom) (fun y hy=>by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change eM.symm y∈zM;rw [q2,eM.apply_symm_apply]
      exact hy)
    map_add':=fun a b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zM b;change Submodule.Quotient.mk (eM (x+y))=Submodule.Quotient.mk (eM x)+Submodule.Quotient.mk (eM y);rw [map_add,Submodule.Quotient.mk_add]
    left_inv:=fun a=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;change Submodule.Quotient.mk (eM.symm (eM x))=Submodule.Quotient.mk x;rw [eM.symm_apply_apply]
    right_inv:=fun b=>by
     obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zN b;change Submodule.Quotient.mk (eM (eM.symm y))=Submodule.Quotient.mk y
     rw [eM.apply_symm_apply] }
  have q1:∀ (r:R) (a:M'⧸zM),eQ (r•a)=eR r•eQ a:=fun r a=>by
   obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zM a;change Submodule.Quotient.mk (eM (r•x))=eR r•Submodule.Quotient.mk (eM x);rw [hsmul,Submodule.Quotient.mk_smul]
  exact z128 eR zs eQ q1 hrest
lemma z129 {A B:Type} [CommRing A] [CommRing B]
  (e:A ≃+* B) (zs:List A) (h:z110 A zs) :
  z110 B (zs.map e) :=
 z128 e zs e.toAddEquiv (fun r x=>e.map_mul r x) h
lemma z130 {T S:Type} [CommRing T] [CommRing S] [Algebra T S] :
  ∀ (zs:List T) (M:Type) [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M],z110 (R:=S) M (zs.map (algebraMap T S))→z110 (R:=T) M zs
 | [],_,_,_,_,_,_=>trivial
 | z :: zs,M,_,_,_,_,⟨hz,hrest⟩=>by
  have hzT:IsSMulRegular M z:=fun x y hxy =>
   hz (by simpa [algebraMap_smul] using hxy)
  refine ⟨hzT,?_⟩
  let zMT:Submodule T M:=LinearMap.range (z•LinearMap.id (R:=T) (M:=M));let zMS:Submodule S M:=LinearMap.range ((algebraMap T S z)•LinearMap.id (R:=S) (M:=M))
  have q0:(zMT:Set M)=(zMS:Set M):=by
   ext m;simp only [SetLike.mem_coe,zMT,zMS,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply,algebraMap_smul]
  let eQ:(M⧸zMS) ≃+ (M⧸zMT) :=
   {
    toFun:=QuotientAddGroup.lift zMS.toAddSubgroup (QuotientAddGroup.mk' zMT.toAddSubgroup) (fun x hx=>by
     rw [AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
     change x∈(zMT:Set M);rw [q0];exact hx)
    invFun:=QuotientAddGroup.lift zMT.toAddSubgroup (QuotientAddGroup.mk' zMS.toAddSubgroup) (fun x hx=>by
     rw [AddMonoidHom.mem_ker,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
     change x∈(zMS:Set M);rw [← q0];exact hx)
    map_add':=fun a b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a;obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective zMS b;rfl
    left_inv:=fun a=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a;rfl
    right_inv:=fun b=>by
     obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMT b;rfl }
  have q1:∀ (t:T) (a:M⧸zMS),eQ (t•a)=t•eQ a:=fun t a=>by
   obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective zMS a
   change Submodule.Quotient.mk (p:=zMT) (t•x)=t•Submodule.Quotient.mk (p:=zMT) x
   rfl
  have q2:z110 (R:=T) (M⧸zMS) zs:=z130 zs (M⧸zMS) hrest;simpa [List.map_id] using z128 (RingEquiv.refl T) zs eQ q1 q2
lemma z131 (D:Type) [CommRing D] :
  ∀ n : ℕ,z110 (z0 D n) (z124 D n)
 | 0=>trivial
 | n+1=>by
  let S:=z0 D n;let PS:=PowerSeries S
  have q3:IsSMulRegular PS (PowerSeries.X:PS):=fun a b hab=>by
   ext k;have hk:=congrArg (PowerSeries.coeff (k+1)) hab;simpa [smul_eq_mul,PowerSeries.coeff_succ_X_mul] using hk
  refine ⟨q3,?_⟩
  let : Algebra PS S:=PowerSeries.constantCoeff.toAlgebra
  let cc:PS →ₗ[PS] S :=
   {
    toFun:=PowerSeries.constantCoeff
    map_add':=map_add _
    map_smul':=fun f g=>map_mul PowerSeries.constantCoeff f g }
  have q0:Surjective cc:=PowerSeries.constantCoeff_surj
  have q1:LinearMap.ker cc=LinearMap.range ((PowerSeries.X:PS)•LinearMap.id):=by
   ext f;simp only [LinearMap.mem_ker,cc,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.mem_range,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul];constructor
   ·
    intro hf
    have h1:=z6 1 f fun i hi=>by
     have hi0:i=0:=by omega
     subst hi0;simpa using hf
    obtain ⟨q,hq⟩:=mem_span_singleton.mp (by simpa using h1);exact ⟨q,hq.symm⟩
   ·
    rintro ⟨q,rfl⟩;rw [map_mul,PowerSeries.constantCoeff_X,zero_mul]
  let eQ:(PS⧸LinearMap.range ((PowerSeries.X:PS)•LinearMap.id)) ≃ₗ[PS] S:=(Submodule.quotEquivOfEq _ _ q1.symm).trans (cc.quotKerEquivOfSurjective q0)
  have q2:((z124 D n).map PowerSeries.C).map (algebraMap PS S)=z124 D n:=by
   rw [List.map_map]
   have q5:(algebraMap PS S)∘PowerSeries.C=id:=by
    ext a;exact PowerSeries.constantCoeff_C a
   rw [q5,List.map_id]
  have : IsScalarTower PS S S:=IsScalarTower.right
  have q4:z110 (R:=PS) S ((z124 D n).map PowerSeries.C) :=
   z130 ((z124 D n).map PowerSeries.C) S
    (q2.symm▸z131 D n)
  simpa [List.map_id] using z128 (RingEquiv.refl PS)
   ((z124 D n).map PowerSeries.C) eQ.symm.toAddEquiv (fun r x=>eQ.symm.map_smul r x) q4
private def z132 {T S M:Type} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ),z80 T M zs k ≃+ z80 S M (zs.map (algebraMap T S)) k
 | [],0=>AddEquiv.refl M
 | [],_+1=>AddEquiv.refl PUnit
 | _ :: zs,0=>z132 (T:=T) (S:=S) (M:=M) zs 0
 | _ :: zs,i+1 =>
  AddEquiv.prodCongr
   (z132 (T:=T) (S:=S) (M:=M) zs (i+1))
   (z132 (T:=T) (S:=S) (M:=M) zs i)
private lemma z133 {T S M:Type} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ) (t:T) (x:z80 T M zs k),
   z132 (T:=T) (S:=S) (M:=M) zs k (t•x)=algebraMap T S t•z132 (T:=T) (S:=S) (M:=M) zs k x
 | [],0,t,m=>(algebraMap_smul S t m).symm
 | [],_+1,_,_=>rfl
 | _ :: zs,0,t,x=>z133 (T:=T) (S:=S) (M:=M) zs 0 t x
 | _ :: zs,i+1,t,(a,b) =>
  Prod.ext (z133 (T:=T) (S:=S) (M:=M) zs (i+1) t a)
   (z133 (T:=T) (S:=S) (M:=M) zs i t b)
private lemma z134 {T S M:Type} [CommRing T] [CommRing S] [Algebra T S]
  [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M] :
  ∀ (zs:List T) (k : ℕ) (x:z80 T M zs (k+1)),
   z132 (T:=T) (S:=S) (M:=M) zs k (z82 T M zs k x) =
    z82 S M (zs.map (algebraMap T S)) k
     (z132 (T:=T) (S:=S) (M:=M) zs (k+1) x)
 | [],0,_=>rfl
 | [],_+1,_=>rfl
 | z :: zs,0,(a,b)=>by
  change z132 (T:=T) (S:=S) (M:=M) zs 0 (z82 T M zs 0 a+z•b) =
   z82 S M (zs.map (algebraMap T S)) 0 (z132 (T:=T) (S:=S) (M:=M) zs 1 a)+algebraMap T S z•z132 (T:=T) (S:=S) (M:=M) zs 0 b
  rw [map_add,z133,z134 (T:=T) (S:=S) (M:=M) zs 0 a]
 | z :: zs,i+1,(a,b)=>by
  apply Prod.ext
  ·
   change z132 (T:=T) (S:=S) (M:=M) zs (i+1) (z82 T M zs (i+1) a+z•b) =
    z82 S M (zs.map (algebraMap T S)) (i+1)
     (z132 (T:=T) (S:=S) (M:=M) zs (i+2) a) +
     algebraMap T S z•z132 (T:=T) (S:=S) (M:=M) zs (i+1) b
   rw [map_add,z133,z134 (T:=T) (S:=S) (M:=M) zs (i+1) a]
  ·
   change z132 (T:=T) (S:=S) (M:=M) zs i (-(z82 T M zs i b)) =
    -(z82 S M (zs.map (algebraMap T S)) i
     (z132 (T:=T) (S:=S) (M:=M) zs (i+1) b))
   rw [map_neg,z134 (T:=T) (S:=S) (M:=M) zs i b]
lemma z135 {T S M:Type} [CommRing T] [CommRing S] [Algebra T S]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M]
    (zs:List T) (k : ℕ) :
    Nonempty (z94 T M zs k ≃ₗ[T] RestrictScalars T S (z94 S M (zs.map (algebraMap T S)) k)):=by
  let zS:=zs.map (algebraMap T S)
  cases k with
  | zero =>
    let e0:=z132 (T:=T) (S:=S) (M:=M) zs 0;let e1:=z132 (T:=T) (S:=S) (M:=M) zs 1
    have q0:∀ x:z80 T M zs 0,x∈LinearMap.range (z82 T M zs 0)↔e0 x∈LinearMap.range (z82 S M zS 0):=fun x=>by
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e1 a,(z134 (T:=T) (S:=S) (M:=M) zs 0 a).symm⟩
      · rintro ⟨b,hb⟩
        refine ⟨e1.symm b,e0.injective ?_⟩
        rw [z134 (T:=T) (S:=S) (M:=M) zs 0 (e1.symm b)]
        change z82 S M zS 0 (e1 (e1.symm b))=e0 x;rw [e1.apply_symm_apply,hb]
    let dT:=LinearMap.range (z82 T M zs 0);let dS:=LinearMap.range (z82 S M zS 0)
    let f0 :=
      QuotientAddGroup.lift dT.toAddSubgroup
        ((QuotientAddGroup.mk' dS.toAddSubgroup).comp e0.toAddMonoidHom)
        (fun x hx=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
          exact (q0 x).mp hx)
    let g0 :=
      QuotientAddGroup.lift dS.toAddSubgroup
        ((QuotientAddGroup.mk' dT.toAddSubgroup).comp e0.symm.toAddMonoidHom)
        (fun y hy=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change e0.symm y∈LinearMap.range (z82 T M zs 0);rw [q0,e0.apply_symm_apply]
          exact hy)
    exact ⟨{
      toFun:=fun a=>(RestrictScalars.addEquiv T S _).symm (f0 a)
      invFun:=fun b=>g0 (RestrictScalars.addEquiv T S _ b)
      map_add':=fun a b=>f0.map_add a b
      map_smul':=fun t a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective dT a;apply (RestrictScalars.addEquiv T S _).injective
        change Submodule.Quotient.mk (p:=dS) (e0 (t•x))=Submodule.Quotient.mk (p:=dS) (algebraMap T S t•e0 x)
        rw [z133]
      left_inv:=fun a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective dT a
        change Submodule.Quotient.mk (p:=dT) (e0.symm (e0 x))=Submodule.Quotient.mk (p:=dT) x
        rw [e0.symm_apply_apply]
      right_inv:=fun b=>by
        apply (RestrictScalars.addEquiv T S _).injective;let b':z94 S M zS 0:=RestrictScalars.addEquiv T S _ b;obtain ⟨y,hy⟩:=Submodule.Quotient.mk_surjective dS b';change f0 (g0 b')=b';rw [← hy]
        change Submodule.Quotient.mk (p:=dS) (e0 (e0.symm y))=Submodule.Quotient.mk (p:=dS) y
        rw [e0.apply_symm_apply] }⟩
  | succ i =>
    let e0:=z132 (T:=T) (S:=S) (M:=M) zs i;let e1:=z132 (T:=T) (S:=S) (M:=M) zs (i+1);let e2:=z132 (T:=T) (S:=S) (M:=M) zs (i+2)
    have q4:∀ x:z80 T M zs (i+1),x∈LinearMap.ker (z82 T M zs i)↔e1 x∈LinearMap.ker (z82 S M zS i):=fun x=>by
      simp only [LinearMap.mem_ker];have hc:=z134 (T:=T) (S:=S) (M:=M) zs i x;change e0 (z82 T M zs i x)=z82 S M zS i (e1 x) at hc;rw [← hc];exact (e0.map_eq_zero_iff).symm
    have q0:∀ x:z80 T M zs (i+1),
        x∈LinearMap.range (z82 T M zs (i+1))↔e1 x∈LinearMap.range (z82 S M zS (i+1)):=fun x=>by
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨e2 a,(z134 (T:=T) (S:=S) (M:=M) zs (i+1) a).symm⟩
      · rintro ⟨b,hb⟩
        refine ⟨e2.symm b,e1.injective ?_⟩
        rw [z134 (T:=T) (S:=S) (M:=M) zs (i+1) (e2.symm b)]
        change z82 S M zS (i+1) (e2 (e2.symm b))=e1 x;rw [e2.apply_symm_apply,hb]
    let q3:LinearMap.ker (z82 T M zs i) ≃+ LinearMap.ker (z82 S M zS i) :=
      { toFun:=fun p=>⟨e1 p.1,(q4 p.1).mp p.2⟩
        invFun:=fun q=>⟨e1.symm q.1,(q4 (e1.symm q.1)).mpr (by rw [e1.apply_symm_apply];exact q.2)⟩
        map_add':=fun p₁ p₂=>Subtype.ext (e1.map_add p₁.1 p₂.1)
        left_inv:=fun p=>Subtype.ext (e1.symm_apply_apply p.1)
        right_inv:=fun q=>Subtype.ext (e1.apply_symm_apply q.1) }
    let q2:=(LinearMap.range (z82 T M zs (i+1))).comap (LinearMap.ker (z82 T M zs i)).subtype;let q1:=(LinearMap.range (z82 S M zS (i+1))).comap (LinearMap.ker (z82 S M zS i)).subtype
    let fS0 :=
      QuotientAddGroup.lift q2.toAddSubgroup
        ((QuotientAddGroup.mk' q1.toAddSubgroup).comp q3.toAddMonoidHom)
        (fun p hp=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
          exact (q0 p.1).mp hp)
    let gS0 :=
      QuotientAddGroup.lift q1.toAddSubgroup
        ((QuotientAddGroup.mk' q2.toAddSubgroup).comp q3.symm.toAddMonoidHom)
        (fun q hq=>by
          rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff];change e1.symm q.1∈LinearMap.range (z82 T M zs (i+1))
          rw [q0,e1.apply_symm_apply];exact hq)
    let fS:z94 T M zs (i+1)→z94 S M zS (i+1):=fun a=>fS0 a
    let gS:z94 S M zS (i+1)→z94 T M zs (i+1):=fun b=>gS0 b
    exact ⟨{
      toFun:=fun a=>(RestrictScalars.addEquiv T S _).symm (fS a)
      invFun:=fun b=>gS (RestrictScalars.addEquiv T S _ b)
      map_add':=fun a b=>fS0.map_add a b
      map_smul':=fun t a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective q2 a;apply (RestrictScalars.addEquiv T S _).injective
        change Submodule.Quotient.mk (p:=q1) (q3 (t•x))=Submodule.Quotient.mk (p:=q1) (algebraMap T S t•q3 x)
        have hsm:q3 (t•x)=algebraMap T S t•q3 x:=Subtype.ext (z133 (T:=T) (S:=S) (M:=M) zs (i+1) t x.1);rw [hsm]
      left_inv:=fun a=>by
        obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective q2 a
        change Submodule.Quotient.mk (p:=q2) (q3.symm (q3 x))=Submodule.Quotient.mk (p:=q2) x
        rw [q3.symm_apply_apply]
      right_inv:=fun b=>by
        apply (RestrictScalars.addEquiv T S _).injective;let b':z94 S M zS (i+1):=RestrictScalars.addEquiv T S _ b;obtain ⟨y,hy⟩:=Submodule.Quotient.mk_surjective q1 b';change fS (gS b')=b';rw [← hy]
        change Submodule.Quotient.mk (p:=q1) (q3 (q3.symm y))=Submodule.Quotient.mk (p:=q1) y
        rw [q3.apply_symm_apply] }⟩
private def z136 (R T:Type) [CommRing R] [CommRing T] [Algebra R T]
  {X Y:Type} [AddCommMonoid X] [Module T X] [AddCommMonoid Y] [Module T Y]
  (e:X ≃ₗ[T] Y) : RestrictScalars R T X ≃ₗ[R] RestrictScalars R T Y :=
 { e.toAddEquiv with map_smul':=fun r x=>e.map_smul (algebraMap R T r) x }
private lemma z137 {T S N:Type} [CommRing T] [AddCommGroup S] [Module T S]
  [AddCommGroup N] [Module T N]
  (hS:∀ q : ℕ,Subsingleton (z56 T S N (q+1))) :
  ∀ (r q : ℕ),Subsingleton (z56 T (Fin r→S) N (q+1))
 | 0,q=>by
  have : Module.Projective T (Fin 0→S) :=
   Module.Projective.of_split (0:(Fin 0→S) →ₗ[T] (Fin 0→T)) 0
    (LinearMap.ext fun _=>funext fun i=>Fin.elim0 i)
  exact z67 (Fin 0→S) N q
 | r+1,q=>by
  let i0:S →ₗ[T] (Fin (r+1)→S) :=
   {
    toFun:=fun a=>Fin.cons a 0
    map_add':=fun a b=>by ext i;refine Fin.cases rfl (fun _=>by simp) i
    map_smul':=fun t a=>by ext i;refine Fin.cases rfl (fun _=>by simp) i }
  let p0:(Fin (r+1)→S) →ₗ[T] (Fin r→S) :=
   {
    toFun:=fun f j=>f j.succ
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  have hi0:Injective i0:=fun a b h=>congrFun h 0
  have hp0:Surjective p0:=fun f=>⟨Fin.cons 0 f,by ext j;rfl⟩
  have q0:LinearMap.range i0=LinearMap.ker p0:=by
   ext f;simp only [LinearMap.mem_range,LinearMap.mem_ker,i0,p0,LinearMap.coe_mk,AddHom.coe_mk];constructor
   · rintro ⟨a,rfl⟩;ext j;rfl
   ·
    intro hf;refine ⟨f 0,?_⟩;ext i
    refine Fin.cases rfl (fun j=>(congrFun hf j).symm) i
  obtain ⟨_,_,h2,_⟩:=z65 i0 p0 hi0 hp0 q0 N;have : Subsingleton (z56 T S N (q+1)):=hS q;have : Subsingleton (z56 T (Fin r→S) N (q+1)):=z137 hS r q
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z => ?_
  have hpz:z58 p0 N (q+1) z=0:=Subsingleton.elim _ 0;obtain ⟨w,rfl⟩:=(h2 (q+1) z).mp hpz;rw [Subsingleton.elim w 0,map_zero]
private noncomputable def z138 {R T S M₁ M₂ : Type} [CommRing R] [CommRing T] [CommRing S]
  [Algebra R S] [Algebra T S] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (f:M₁ →ₗ[R] M₂) : (S ⊗[R] M₁) →ₗ[T] (S ⊗[R] M₂) :=
 {
  toFun:=LinearMap.lTensor S f
  map_add':=map_add _
  map_smul':=fun t x=>by
   induction x using TensorProduct.induction_on with
   | zero=>simp
   | tmul s m =>
    change LinearMap.lTensor S f ((t•s) ⊗ₜ[R] m)=t•(LinearMap.lTensor S f (s ⊗ₜ[R] m));simp [LinearMap.lTensor_tmul,smul_tmul']
   | add x₁ x₂ ih₁ ih₂=>simp [map_add,smul_add,ih₁,ih₂] }
private noncomputable def z139 {R T S N B:Type}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B)
  (M:Type) [AddCommGroup M] [Module R M] :
  (M ⊗[R] B) ≃ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N):=by
 let toF0 (m:M) : (S ⊗[T] N) →ₗ[T] ((S ⊗[R] M) ⊗[T] N) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun n=>(s ⊗ₜ[R] m) ⊗ₜ[T] n
      map_add':=fun n₁ n₂=>tmul_add _ _ _
      map_smul':=fun t n=>by
       change (s ⊗ₜ[R] m) ⊗ₜ[T] (t•n)=t•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
       rw [TensorProduct.tmul_smul] }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro n;simp [add_tmul]
    map_smul':=fun t s=>by
     apply LinearMap.ext;intro n;change ((t•s) ⊗ₜ[R] m) ⊗ₜ[T] n=t•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
     rw [smul_tmul',smul_tmul'] }
 let q3:M →ₗ[R] (RestrictScalars R T (S ⊗[T] N)) →ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) :=
  {
   toFun:=fun m =>
    {
     toFun:=fun u=>toF0 m u
     map_add':=fun u₁ u₂=>(toF0 m).map_add u₁ u₂
     map_smul':=fun r u=>(toF0 m).map_smul (algebraMap R T r) u }
   map_add':=fun m₁ m₂=>by
    apply LinearMap.ext;intro u;change toF0 (m₁ + m₂) u=toF0 m₁ u+toF0 m₂ u
    induction u using TensorProduct.induction_on with
    | zero=>simp
    | tmul s n =>
     change (s ⊗ₜ[R] (m₁ + m₂)) ⊗ₜ[T] n=(s ⊗ₜ[R] m₁) ⊗ₜ[T] n+(s ⊗ₜ[R] m₂) ⊗ₜ[T] n;rw [tmul_add,add_tmul]
    | add u₁ u₂ ih₁ ih₂=>simp only [map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂];abel
   map_smul':=fun r m=>by
    apply LinearMap.ext;intro u;change toF0 (r•m) u=algebraMap R T r•toF0 m u
    induction u using TensorProduct.induction_on with
    | zero=>simp
    | tmul s n =>
     change (s ⊗ₜ[R] (r•m)) ⊗ₜ[T] n=algebraMap R T r•((s ⊗ₜ[R] m) ⊗ₜ[T] n)
     have q1:r•s=algebraMap R T r•s:=by
      rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R T S]
     have h1:s ⊗ₜ[R] (r•m)=algebraMap R T r•(s ⊗ₜ[R] m):=by
      rw [← smul_tmul,q1];rfl
     rw [h1];exact smul_tmul' (algebraMap R T r) (s ⊗ₜ[R] m) n
    | add u₁ u₂ ih₁ ih₂ =>
     simp only [map_add,smul_add] at ih₁ ih₂ ⊢
     rw [ih₁,ih₂] }
 let fwd:(M ⊗[R] B) →ₗ[R] RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) :=
  TensorProduct.lift
   {
    toFun:=fun m=>(q3 m).comp e₀.symm.toLinearMap
    map_add':=fun m₁ m₂=>by
     apply LinearMap.ext;intro b;change q3 (m₁ + m₂) (e₀.symm b)=q3 m₁ (e₀.symm b)+q3 m₂ (e₀.symm b);rw [map_add];rfl
    map_smul':=fun r m=>by
     apply LinearMap.ext;intro b;change q3 (r•m) (e₀.symm b)=r•q3 m (e₀.symm b)
     rw [map_smul];rfl }
 letI : SMulCommClass R T (S ⊗[T] N) :=
  ⟨fun r t u=>by
   induction u using TensorProduct.induction_on with
   | zero=>simp
   | tmul s n =>
    change (r•(t•s)) ⊗ₜ[T] n=(t•(r•s)) ⊗ₜ[T] n;rw [smul_comm]
   | add u₁ u₂ ih₁ ih₂=>simp [smul_add,ih₁,ih₂]⟩
 let bwd_atom (n:N) : (S ⊗[R] M) →ₗ[R] ((S ⊗[T] N) ⊗[R] M) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun m=>(s ⊗ₜ[T] n) ⊗ₜ[R] m
      map_add':=fun m₁ m₂=>tmul_add _ _ _
      map_smul':=fun r m=>by
       change (s ⊗ₜ[T] n) ⊗ₜ[R] (r•m)=r•((s ⊗ₜ[T] n) ⊗ₜ[R] m)
       rw [TensorProduct.tmul_smul] }
    map_add':=fun s₁ s₂=>by
     apply LinearMap.ext;intro m;simp [add_tmul]
    map_smul':=fun r s=>by
     apply LinearMap.ext;intro m;change ((r•s) ⊗ₜ[T] n) ⊗ₜ[R] m=r•((s ⊗ₜ[T] n) ⊗ₜ[R] m);have h1:(r•s) ⊗ₜ[T] n=r•(s ⊗ₜ[T] n):=rfl;rw [h1]
     exact smul_tmul' r (s ⊗ₜ[T] n) m }
 let q0:((S ⊗[R] M) ⊗[T] N) →ₗ[T] ((S ⊗[T] N) ⊗[R] M) :=
  TensorProduct.lift
   {
    toFun:=fun sm =>
     {
      toFun:=fun n=>bwd_atom n sm
      map_add':=fun n₁ n₂=>by
       induction sm using TensorProduct.induction_on with
       | zero=>simp
       | tmul s m =>
        change (s ⊗ₜ[T] (n₁ + n₂)) ⊗ₜ[R] m=(s ⊗ₜ[T] n₁) ⊗ₜ[R] m+(s ⊗ₜ[T] n₂) ⊗ₜ[R] m;rw [tmul_add,add_tmul]
       | add u₁ u₂ ih₁ ih₂=>simp only [map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂];abel
      map_smul':=fun t n=>by
       induction sm using TensorProduct.induction_on with
       | zero=>simp
       | tmul s m =>
        change (s ⊗ₜ[T] (t•n)) ⊗ₜ[R] m=(t•(s ⊗ₜ[T] n)) ⊗ₜ[R] m;rw [TensorProduct.tmul_smul]
       | add u₁ u₂ ih₁ ih₂=>simp only [map_add,smul_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
    map_add':=fun sm₁ sm₂=>by
     apply LinearMap.ext;intro n;change bwd_atom n (sm₁ + sm₂)=bwd_atom n sm₁ + bwd_atom n sm₂;rw [map_add]
    map_smul':=fun t sm=>by
     apply LinearMap.ext;intro n;change bwd_atom n (t•sm)=t•bwd_atom n sm
     induction sm using TensorProduct.induction_on with
     | zero=>simp
     | tmul s m =>
      change ((t•s) ⊗ₜ[T] n) ⊗ₜ[R] m=(t•(s ⊗ₜ[T] n)) ⊗ₜ[R] m;rw [smul_tmul']
     | add u₁ u₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let e₀':(S ⊗[T] N) →ₗ[R] B :=
  {
   toFun:=fun u=>e₀ ((RestrictScalars.addEquiv R T _).symm u)
   map_add':=fun u₁ u₂=>e₀.map_add _ _
   map_smul':=fun r u=>by
    have hsm:r•u=algebraMap R T r•u:=by
     induction u using TensorProduct.induction_on with
     | zero=>simp
     | tmul s n =>
      change (r•s) ⊗ₜ[T] n=(algebraMap R T r•s) ⊗ₜ[T] n;congr 1;rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R T S]
     | add u₁ u₂ ih₁ ih₂=>rw [smul_add,smul_add,ih₁,ih₂]
    change e₀ ((RestrictScalars.addEquiv R T _).symm (r•u))=r•e₀ ((RestrictScalars.addEquiv R T _).symm u);rw [hsm]
    exact e₀.map_smul r ((RestrictScalars.addEquiv R T _).symm u) }
 let q2:((S ⊗[T] N) ⊗[R] M) →ₗ[R] (M ⊗[R] B):=(LinearMap.lTensor M e₀').comp (TensorProduct.comm R (S ⊗[T] N) M).toLinearMap
 let bwd:RestrictScalars R T ((S ⊗[R] M) ⊗[T] N) →ₗ[R] (M ⊗[R] B) :=
  {
   toFun:=fun x=>q2 (q0 (RestrictScalars.addEquiv R T _ x))
   map_add':=fun x₁ x₂=>by rw [map_add,map_add,map_add]
   map_smul':=fun r x=>by
    change q2 (q0 (algebraMap R T r•RestrictScalars.addEquiv R T _ x))=r•q2 (q0 (RestrictScalars.addEquiv R T _ x));rw [map_smul]
    have h:∀ y:(S ⊗[T] N) ⊗[R] M,q2 (algebraMap R T r•y)=r•q2 y:=fun y=>by
     induction y using TensorProduct.induction_on with
     | zero=>simp
     | tmul u m =>
      change m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (algebraMap R T r•u))=r•(m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u));rw [← TensorProduct.tmul_smul];congr 1;exact e₀.map_smul r ((RestrictScalars.addEquiv R T _).symm u)
     | add y₁ y₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂]
    exact h (q0 (RestrictScalars.addEquiv R T _ x)) }
 refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
 ·
  apply LinearMap.ext;intro x;apply (RestrictScalars.addEquiv R T _).injective;let x':(S ⊗[R] M) ⊗[T] N:=RestrictScalars.addEquiv R T _ x;change (RestrictScalars.addEquiv R T _) (fwd (q2 (q0 x')))=x'
  induction x' using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero,map_zero,map_zero]
  | tmul sm n =>
   induction sm using TensorProduct.induction_on with
   | zero=>rw [zero_tmul,map_zero,map_zero,map_zero,map_zero]
   | tmul s m =>
    change (RestrictScalars.addEquiv R T _) (fwd (m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] m) ⊗ₜ[T] n;change toF0 m (RestrictScalars.addEquiv R T _ (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n)))))=(s ⊗ₜ[R] m) ⊗ₜ[T] n;rw [e₀.symm_apply_apply];rfl
   | add u₁ u₂ ih₁ ih₂ =>
    rw [add_tmul,map_add,map_add,map_add,map_add,ih₁,ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
   rw [map_add,map_add,map_add,map_add,ih₁,ih₂]
 ·
  apply LinearMap.ext;intro y;change bwd (fwd y)=y
  induction y using TensorProduct.induction_on with
  | zero=>rw [map_zero,map_zero]
  | tmul m b =>
   obtain ⟨u,rfl⟩:=e₀.surjective b;let u':S ⊗[T] N:=RestrictScalars.addEquiv R T _ u;change bwd (fwd (m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u')))=m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm u')
   induction u' using TensorProduct.induction_on with
   | zero =>
    have h0:e₀ ((RestrictScalars.addEquiv R T _).symm 0)=0:=by rw [map_zero,map_zero]
    rw [h0,tmul_zero,map_zero,map_zero]
   | tmul s n =>
    change q2 (q0 (toF0 m (RestrictScalars.addEquiv R T _
     (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))))) =
     m ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))
    rw [e₀.symm_apply_apply];rfl
   | add u₁ u₂ ih₁ ih₂ =>
    have he:e₀ ((RestrictScalars.addEquiv R T _).symm (u₁ + u₂))=e₀ ((RestrictScalars.addEquiv R T _).symm u₁)+e₀ ((RestrictScalars.addEquiv R T _).symm u₂):=by
     rw [map_add,map_add]
    rw [he,tmul_add,map_add,map_add,ih₁,ih₂]
  | add y₁ y₂ ih₁ ih₂ =>
   rw [map_add,map_add,ih₁,ih₂]
private lemma z140 {R T S N B M₁ M₂ : Type}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B) (f:M₁ →ₗ[R] M₂) (t:M₁ ⊗[R] B) :
  (RestrictScalars.addEquiv R T _) (z139 e₀ M₂ (LinearMap.rTensor B f t))=LinearMap.rTensor N (z138 f) ((RestrictScalars.addEquiv R T _) (z139 e₀ M₁ t)):=by
 induction t using TensorProduct.induction_on with
 | zero=>simp
 | tmul m b =>
  obtain ⟨u,rfl⟩:=e₀.surjective b
  induction u using TensorProduct.induction_on with
  | zero =>
   have h0:e₀ 0=0:=map_zero e₀;change (RestrictScalars.addEquiv R T _) (z139 e₀ M₂ (LinearMap.rTensor B f (m ⊗ₜ[R] e₀ 0)))=LinearMap.rTensor N (z138 f) ((RestrictScalars.addEquiv R T _) (z139 e₀ M₁ (m ⊗ₜ[R] e₀ 0)));rw [h0,tmul_zero,map_zero,map_zero,map_zero,map_zero,map_zero,map_zero]
  | tmul s n =>
   simp only [LinearMap.rTensor_tmul]
   have h1:∀ {X:Type} [AddCommGroup X] [Module R X] (x:X),
     (RestrictScalars.addEquiv R T _) (z139 e₀ X (x ⊗ₜ[R] e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] x) ⊗ₜ[T] n:=fun {X} _ _ x=>by
    unfold z139;rw [LinearEquiv.coe_ofLinearMap]
    change (TensorProduct.lift _:S ⊗[T] N →ₗ[T] (S ⊗[R] X) ⊗[T] N)
     (e₀.symm (e₀ ((RestrictScalars.addEquiv R T _).symm (s ⊗ₜ[T] n))))=(s ⊗ₜ[R] x) ⊗ₜ[T] n
    rw [e₀.symm_apply_apply];rfl
   have hfm:=h1 (f m);have hm:=h1 m;exact (hfm.trans (by rw [LinearMap.rTensor_tmul];rfl)).trans (congrArg (LinearMap.rTensor N (z138 f)) hm.symm)
  | add u₁ u₂ ih₁ ih₂ =>
   have he:e₀ (u₁ + u₂)=e₀ u₁ + e₀ u₂ := e₀.map_add u₁ u₂;change (RestrictScalars.addEquiv R T _) (z139 e₀ M₂ (LinearMap.rTensor B f (m ⊗ₜ[R] e₀ (u₁ + u₂))))=LinearMap.rTensor N (z138 f) ((RestrictScalars.addEquiv R T _) (z139 e₀ M₁ (m ⊗ₜ[R] e₀ (u₁ + u₂))));rw [he,tmul_add,map_add,map_add,map_add,map_add,map_add,map_add,ih₁,ih₂]
 | add t₁ t₂ ih₁ ih₂ =>
  rw [map_add,map_add,map_add,map_add,map_add,map_add,ih₁,ih₂]
private lemma z141 {R T S N B K F M:Type}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  [AddCommGroup M] [Module R M]
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B)
  (i:K →ₗ[R] F) (p:F →ₗ[R] M)
  (hi:Injective i) (hp:Surjective p)
  (q2:LinearMap.range i=LinearMap.ker p)
  (hSF:Subsingleton (z56 T (S ⊗[R] F) N 1)) :
  Nonempty (z56 R M B 1 ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] M) N 1)):=by
 have : Subsingleton (z56 R F B 1):=z67 F B 0;obtain ⟨δR,hR1,_,hR3⟩:=z65 i p hi hp q2 B
 have hδR_inj:Injective (δR 0) :=
  (injective_iff_map_eq_zero _).mpr fun x hx=>by
   obtain ⟨y,rfl⟩:=(hR3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
 have hδR_rng:LinearMap.range (δR 0)=LinearMap.ker (z58 i B 0):=LinearMap.exact_iff.mp (hR1 0) |>.symm;let e1R:z56 R M B 1 ≃ₗ[R] LinearMap.ker (z58 i B 0):=(LinearEquiv.ofInjective (δR 0) hδR_inj).trans (LinearEquiv.ofEq _ _ hδR_rng);have hiS:Injective (z138 (T:=T) (S:=S) i):=Module.Flat.lTensor_preserves_injective_linearMap i hi
 have hpS:Surjective (z138 (T:=T) (S:=S) p):=LinearMap.lTensor_surjective S hp
 have q0:LinearMap.range (z138 (T:=T) (S:=S) i)=LinearMap.ker (z138 (T:=T) (S:=S) p):=by
  ext x;exact (lTensor_exact S (LinearMap.exact_iff.mpr q2.symm) hp x).symm
 obtain ⟨δT,hT1,_,hT3⟩:=z65 (z138 (T:=T) (S:=S) i) (z138 (T:=T) (S:=S) p)
  hiS hpS q0 N
 have hδT_inj:Injective (δT 0) :=
  (injective_iff_map_eq_zero _).mpr fun x hx=>by
   obtain ⟨y,rfl⟩:=(hT3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
 have hδT_rng:LinearMap.range (δT 0)=LinearMap.ker (z58 (z138 (T:=T) (S:=S) i) N 0):=LinearMap.exact_iff.mp (hT1 0) |>.symm
 let e1T:z56 T (S ⊗[R] M) N 1 ≃ₗ[T]
   LinearMap.ker (z58 (z138 (T:=T) (S:=S) i) N 0) :=
  (LinearEquiv.ofInjective (δT 0) hδT_inj).trans (LinearEquiv.ofEq _ _ hδT_rng)
 let eK:z56 R K B 0 ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] K) N 0) :=
  ((z59 R K B).trans (z139 e₀ K)).trans
   (z136 R T (z59 T (S ⊗[R] K) N).symm)
 let eF:z56 R F B 0 ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] F) N 0) :=
  ((z59 R F B).trans (z139 e₀ F)).trans
   (z136 R T (z59 T (S ⊗[R] F) N).symm)
 have hsq:∀ x:z56 R K B 0,
   (RestrictScalars.addEquiv R T _) (eF (z58 i B 0 x))=z58 (z138 (T:=T) (S:=S) i) N 0 ((RestrictScalars.addEquiv R T _) (eK x)):=fun x=>by
  apply (z59 T (S ⊗[R] F) N).injective;rw [z66]
  change (z59 T (S ⊗[R] F) N) ((z59 T (S ⊗[R] F) N).symm
   ((RestrictScalars.addEquiv R T _) (z139 e₀ F (z59 R F B (z58 i B 0 x))))) =
   LinearMap.rTensor N (z138 (T:=T) (S:=S) i)
    ((z59 T (S ⊗[R] K) N) ((z59 T (S ⊗[R] K) N).symm
     ((RestrictScalars.addEquiv R T _) (z139 e₀ K (z59 R K B x)))))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,z66];exact z140 e₀ i (z59 R K B x)
 let q1:LinearMap.ker (z58 i B 0) ≃ₗ[R]
   RestrictScalars R T (LinearMap.ker (z58 (z138 (T:=T) (S:=S) i) N 0)) :=
  {
   toFun:=fun p=>⟨(RestrictScalars.addEquiv R T _) (eK p.1),by
    rw [LinearMap.mem_ker,← hsq p.1,LinearMap.mem_ker.mp p.2,map_zero,map_zero]⟩
   invFun:=fun q=>⟨eK.symm ((RestrictScalars.addEquiv R T _).symm q.1),by
    rw [LinearMap.mem_ker];apply eF.injective;apply (RestrictScalars.addEquiv R T _).injective;rw [map_zero,map_zero,hsq]
    have hq':(RestrictScalars.addEquiv R T _) (eK (eK.symm ((RestrictScalars.addEquiv R T _).symm q.1)))=q.1:=by
     rw [eK.apply_symm_apply];rfl
    rw [hq']
    exact LinearMap.mem_ker.mp q.2⟩
   map_add':=fun p₁ p₂=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (p₁.1+p₂.1))=(RestrictScalars.addEquiv R T _) (eK p₁.1)+(RestrictScalars.addEquiv R T _) (eK p₂.1)
    rw [map_add,map_add])
   map_smul':=fun r p=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (r•p.1))=algebraMap R T r•(RestrictScalars.addEquiv R T _) (eK p.1)
    rw [eK.map_smul];rfl)
   left_inv:=fun p=>Subtype.ext (eK.symm_apply_apply p.1)
   right_inv:=fun q=>Subtype.ext (by
    change (RestrictScalars.addEquiv R T _) (eK (eK.symm ((RestrictScalars.addEquiv R T _).symm q.1)))=q.1
    rw [eK.apply_symm_apply];rfl) }
 exact ⟨(e1R.trans q1).trans (z136 R T e1T.symm)⟩
private lemma z142 {R T S N B K F M:Type}
  [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  [AddCommGroup M] [Module R M]
  (i:K →ₗ[R] F) (p:F →ₗ[R] M)
  (hi:Injective i) (hp:Surjective p)
  (q1:LinearMap.range i=LinearMap.ker p) (j : ℕ)
  (hSF1:Subsingleton (z56 T (S ⊗[R] F) N (j+1)))
  (hSF2:Subsingleton (z56 T (S ⊗[R] F) N (j+2)))
  (eIH:z56 R K B (j+1) ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] K) N (j+1))) :
  Nonempty (z56 R M B (j+2) ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] M) N (j+2))):=by
 have : Subsingleton (z56 R F B (j+1)):=z67 F B j;have : Subsingleton (z56 R F B (j+2)):=z67 F B (j+1);obtain ⟨δR,hR1,_,hR3⟩:=z65 i p hi hp q1 B
 have hδR_bij:Bijective (δR (j+1)):=by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,fun y => ?_⟩
  ·
   obtain ⟨z,rfl⟩:=(hR3 (j+1) x).mp hx;rw [Subsingleton.elim z 0,map_zero]
  · exact (hR1 (j+1) y).mp (Subsingleton.elim _ 0)
 have hiS:Injective (z138 (T:=T) (S:=S) i):=Module.Flat.lTensor_preserves_injective_linearMap i hi;have hpS:Surjective (z138 (T:=T) (S:=S) p):=LinearMap.lTensor_surjective S hp
 have q0:LinearMap.range (z138 (T:=T) (S:=S) i)=LinearMap.ker (z138 (T:=T) (S:=S) p):=by
  ext x;exact (lTensor_exact S (LinearMap.exact_iff.mpr q1.symm) hp x).symm
 obtain ⟨δT,hT1,_,hT3⟩:=z65 (z138 (T:=T) (S:=S) i) (z138 (T:=T) (S:=S) p)
  hiS hpS q0 N
 have hδT_bij:Bijective (δT (j+1)):=by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,fun y => ?_⟩
  ·
   obtain ⟨z,rfl⟩:=(hT3 (j+1) x).mp hx;rw [Subsingleton.elim z 0,map_zero]
  · exact (hT1 (j+1) y).mp (Subsingleton.elim _ 0)
 let eR:z56 R M B (j+2) ≃ₗ[R] z56 R K B (j+1):=LinearEquiv.ofBijective (δR (j+1)) hδR_bij;let eT:z56 T (S ⊗[R] M) N (j+2) ≃ₗ[T] z56 T (S ⊗[R] K) N (j+1):=LinearEquiv.ofBijective (δT (j+1)) hδT_bij;exact ⟨(eR.trans eIH).trans (z136 R T eT.symm)⟩
private noncomputable def z143 {R T S:Type} [CommRing R] [CommRing T] [CommRing S]
  [Algebra R S] [Algebra T S] (r : ℕ) :
  (S ⊗[R] (Fin r→R)) ≃ₗ[T] (Fin r→S):=by
 let q0:(S ⊗[R] (Fin r→R)) →ₗ[R] (Fin r→S) :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun g i=>g i•s
      map_add':=fun g₁ g₂=>by ext i;simp [add_smul]
      map_smul':=fun a g=>by ext i;simp [mul_smul] }
    map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro g;ext i;simp [smul_add]
    map_smul':=fun a s=>by apply LinearMap.ext;intro g;ext i;exact (smul_comm a (g i) s).symm }
 let fwd:(S ⊗[R] (Fin r→R)) →ₗ[T] (Fin r→S) :=
  {
   toFun:=q0
   map_add':=q0.map_add
   map_smul':=fun t x=>by
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s g =>
     ext i;change g i•(t•s)=t•(g i•s);rw [smul_comm]
    | add x₁ x₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let bwd:(Fin r→S) →ₗ[T] (S ⊗[R] (Fin r→R)) :=
  {
   toFun:=fun f => ∑ i:Fin r,f i ⊗ₜ[R] Pi.single i (1:R)
   map_add':=fun f₁ f₂=>by simp [add_tmul,Finset.sum_add_distrib]
   map_smul':=fun t f=>by simp [smul_tmul',Finset.smul_sum] }
 refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
 ·
  apply LinearMap.ext;intro f;ext j
  simp only [LinearMap.comp_apply,LinearMap.id_apply,bwd,fwd,q0,LinearMap.coe_mk,AddHom.coe_mk,
   map_sum,TensorProduct.lift.tmul,Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij;simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj;exact absurd (Finset.mem_univ j) hj
 ·
  apply LinearMap.ext;intro x
  induction x using TensorProduct.induction_on with
  | zero=>simp
  | tmul s g =>
   simp only [LinearMap.comp_apply,LinearMap.id_apply,bwd,fwd,q0,LinearMap.coe_mk,AddHom.coe_mk,TensorProduct.lift.tmul]
   have hg:g = ∑ i:Fin r,g i•Pi.single i (1:R):=by
    ext j;rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hij;simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj;exact absurd (Finset.mem_univ j) hj
   conv_rhs=>rw [hg]
   rw [TensorProduct.tmul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [smul_tmul]
  | add x₁ x₂ ih₁ ih₂ =>
   simp only [LinearMap.comp_apply,LinearMap.id_apply,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂]
private lemma z144 {T A B N:Type} [CommRing T]
  [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] [AddCommGroup N] [Module T N]
  (e:A ≃ₗ[T] B) (k : ℕ) :
  Nonempty (z56 T A N k ≃ₗ[T] z56 T B N k):=by
 let iso:ModuleCat.of T A ≅ ModuleCat.of T B:=e.toModuleIso;exact ⟨(((Tor (ModuleCat.{0} T) k).mapIso iso).app (ModuleCat.of T N)).toLinearEquiv⟩
lemma z145 {R T S N B:Type}
  [CommRing R] [IsNoetherianRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Flat R S]
  [AddCommGroup N] [Module T N] [AddCommGroup B] [Module R B]
  (q0:∀ q : ℕ,Subsingleton (z56 T S N (q+1)))
  (e₀ : RestrictScalars R T (S ⊗[T] N) ≃ₗ[R] B) :
  ∀ (i : ℕ) (M:Type) [AddCommGroup M] [Module R M] [Module.Finite R M],Nonempty (z56 R M B i ≃ₗ[R] RestrictScalars R T (z56 T (S ⊗[R] M) N i))
 | 0,M,_,_,_ =>
  ⟨((z59 R M B).trans (z139 e₀ M)).trans
   (z136 R T (z59 T (S ⊗[R] M) N).symm)⟩
 | 1,M,_,_,_=>by
  obtain ⟨r,f,hf⟩:=Module.Finite.exists_fin (R:=R) (M:=M)
  let p:(Fin r→R) →ₗ[R] M :=
   {
    toFun:=fun g => ∑ i:Fin r,g i•f i
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
  have hp:Surjective p:=fun m=>by
   have hm:m∈Submodule.span R (Set.range f):=hf▸Submodule.mem_top;rw [Submodule.mem_span_range_iff_exists_fun] at hm;obtain ⟨c,rfl⟩:=hm;exact ⟨c,rfl⟩
  let K:=LinearMap.ker p;have : Module.Finite R K:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K);have q1:LinearMap.range K.subtype=LinearMap.ker p:=Submodule.range_subtype K;obtain ⟨eT⟩:=z144 (T:=T) (N:=N) (z143 (R:=R) (T:=T) (S:=S) r) 1
  have q3:Subsingleton (z56 T (S ⊗[R] (Fin r→R)) N 1):=by
   have : Subsingleton (z56 T (Fin r→S) N 1):=z137 q0 r 0;exact eT.toEquiv.subsingleton
  exact z141 e₀ K.subtype p Subtype.val_injective hp q1 q3
 | j+2,M,_,_,_=>by
  obtain ⟨r,f,hf⟩:=Module.Finite.exists_fin (R:=R) (M:=M)
  let p:(Fin r→R) →ₗ[R] M :=
   {
    toFun:=fun g => ∑ i:Fin r,g i•f i
    map_add':=fun g₁ g₂=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul':=fun a g=>by simp [Finset.smul_sum,mul_smul] }
  have hp:Surjective p:=fun m=>by
   have hm:m∈Submodule.span R (Set.range f):=hf▸Submodule.mem_top;rw [Submodule.mem_span_range_iff_exists_fun] at hm;obtain ⟨c,rfl⟩:=hm;exact ⟨c,rfl⟩
  let K:=LinearMap.ker p;have : Module.Finite R K:=Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K);have q1:LinearMap.range K.subtype=LinearMap.ker p:=Submodule.range_subtype K;obtain ⟨eT1⟩:=z144 (T:=T) (N:=N) (z143 (R:=R) (T:=T) (S:=S) r) (j+1);obtain ⟨eT2⟩:=z144 (T:=T) (N:=N) (z143 (R:=R) (T:=T) (S:=S) r) (j+2)
  have q3:Subsingleton (z56 T (S ⊗[R] (Fin r→R)) N (j+1)):=by
   have : Subsingleton (z56 T (Fin r→S) N (j+1)):=z137 q0 r j;exact eT1.toEquiv.subsingleton
  have q2:Subsingleton (z56 T (S ⊗[R] (Fin r→R)) N (j+2)):=by
   have : Subsingleton (z56 T (Fin r→S) N (j+2)):=z137 q0 r (j+1);exact eT2.toEquiv.subsingleton
  obtain ⟨eIH⟩:=z145 q0 e₀ (j+1) K;exact z142 K.subtype p Subtype.val_injective hp q1 j q3 q2 eIH
private lemma z146 {R A E M:Type}
  [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
  [Algebra R A] [IsLocalHom (algebraMap R A)]
  [AddCommGroup E] [Module A E] [AddCommGroup M] [Module R M]
  (e:M ≃+ E) (q1:∀ (r:R) (x:M),e (r•x)=algebraMap R A r•e x)
  (q0:Module.length (ResidueField R) (ResidueField A)=1) :
  Module.length R M=Module.length A E:=by
 letI : Module R E:=Module.restrictScalars R A E
 haveI : IsScalarTower R A E:=IsScalarTower.restrictScalars R A E
 let q2:M ≃ₗ[R] E:={ e with map_smul':=q1 };rw [q2.length_eq];have h1:=IsLocalRing.length_restrictScalars R A E;rw [q0,mul_one] at h1;exact h1
private lemma z147 {R T:Type}
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
  [Algebra R T]
  (P Q:Ideal R) (Q₂ I:Ideal T) (hI:I=P.map (algebraMap R T)⊔Q₂)
  [IsLocalRing (T⧸I)]
  (Δ_list:List T)
  (π : T →+* R) (hπ_alg:∀ r:R,π (algebraMap R T r)=r)
  (hker_π : RingHom.ker π = ofList Δ_list)
  (hQ₂_le:Q₂ ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp π))
  (q6:∀ q∈Q,∃ d∈ofList Δ_list,Ideal.Quotient.mk Q₂ (algebraMap R T q)=Ideal.Quotient.mk Q₂ d)
  (hΔ_reg:z110 T Δ_list)
  (q7:Module.Flat R (T⧸Q₂))
  (q8:∀ q : ℕ,Subsingleton (z56 T (T⧸Q₂) (T⧸ofList Δ_list) (q+1)))
  (q3:∀ r∈maximalIdeal R,algebraMap R T r∈maximalIdeal T)
  (q2:Surjective
   ((residue (T⧸I)).comp ((Ideal.Quotient.mk I).comp (algebraMap R T)))) :
  ∀ i : ℕ,Module.length R (z56 R (R⧸P) (R⧸Q) i)=Module.length (T⧸I) (z94 (T⧸I) (T⧸I) (Δ_list.map (Ideal.Quotient.mk I)) i):=by
 intro i;let A:=T⧸I;let Δ : Ideal T:=ofList Δ_list;let S:=T⧸Q₂;let qS:T →+* S:=Ideal.Quotient.mk Q₂;let qA:T →+* A:=Ideal.Quotient.mk I;let fRS:R →+* S:=algebraMap R S
 let ψ : S →+* R⧸Q:=Ideal.Quotient.lift Q₂ ((Ideal.Quotient.mk Q).comp π) (fun t ht=>hQ₂_le ht)
 let πQ:(T ⧸ Δ) →+* R⧸Q:=Ideal.Quotient.lift Δ ((Ideal.Quotient.mk Q).comp π) (fun t ht=>by
  have ht0 : π t=0:=RingHom.mem_ker.mp (hker_π.symm▸ht)
  rw [RingHom.comp_apply,ht0,map_zero])
 have hψ_fRS:∀ r:R,ψ (fRS r)=Ideal.Quotient.mk Q r:=fun r=>by
  change Ideal.Quotient.mk Q (π (algebraMap R T r))=Ideal.Quotient.mk Q r;rw [hπ_alg]
 have hψ_qS:∀ t:T,ψ (qS t)=Ideal.Quotient.mk Q (π t):=fun _=>rfl
 let e₀ : RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) ≃ₗ[R] (R⧸Q):=by
  letI : Algebra T (R⧸Q):=((Ideal.Quotient.mk Q).comp π).toAlgebra
  let e₀_fwdT:(S ⊗[T] (T ⧸ Δ)) →ₗ[T] (R⧸Q) :=
   TensorProduct.lift
    {
     toFun:=fun s =>
      {
       toFun:=fun u => ψ s * πQ u
       map_add':=fun u₁ u₂=>by rw [map_add,mul_add]
       map_smul':=fun t u=>by
        change ψ s * πQ (Ideal.Quotient.mk Δ t*u)=Ideal.Quotient.mk Q (π t)*(ψ s * πQ u);rw [map_mul];change ψ s*(Ideal.Quotient.mk Q (π t) * πQ u)=_
        ring }
     map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro u;simp [map_add,add_mul]
     map_smul':=fun t s=>by
      apply LinearMap.ext;intro u;change ψ (qS t*s) * πQ u=Ideal.Quotient.mk Q (π t)*(ψ s * πQ u)
      rw [map_mul,hψ_qS];ring }
  let e₀_fwd:RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) →ₗ[R] (R⧸Q) :=
   {
    toFun:=fun x=>e₀_fwdT (RestrictScalars.addEquiv R T _ x)
    map_add':=fun x₁ x₂=>e₀_fwdT.map_add _ _
    map_smul':=fun r x=>by
     change e₀_fwdT (algebraMap R T r•RestrictScalars.addEquiv R T _ x)=r•e₀_fwdT (RestrictScalars.addEquiv R T _ x);rw [e₀_fwdT.map_smul];change Ideal.Quotient.mk Q (π (algebraMap R T r))*e₀_fwdT _=Ideal.Quotient.mk Q r*e₀_fwdT _
     rw [hπ_alg] }
  let e₀_bwd0:(R⧸Q) →+ (S ⊗[T] (T ⧸ Δ)) :=
   QuotientAddGroup.lift Q.toAddSubgroup
    {
     toFun:=fun r=>fRS r ⊗ₜ[T] (1:T ⧸ Δ)
     map_zero':=by rw [map_zero,zero_tmul]
     map_add':=fun r₁ r₂=>by rw [map_add,add_tmul] }
    (fun q hq=>by
     rw [AddMonoidHom.mem_ker];change qS (algebraMap R T q) ⊗ₜ[T] (1:T ⧸ Δ)=0;obtain ⟨d,hd,hqd⟩:=q6 q hq;rw [hqd]
     have h2:qS d ⊗ₜ[T] (1:T ⧸ Δ)=(1:S) ⊗ₜ[T] (d•(1:T ⧸ Δ)):=by
      have : qS d=d•(1:S):=by change qS d=qS d*1;rw [mul_one]
      rw [this,smul_tmul]
     rw [h2]
     have h3:d•(1:T ⧸ Δ)=0:=by
      change Ideal.Quotient.mk Δ d*1=0;rw [mul_one,Ideal.Quotient.eq_zero_iff_mem];exact hd
     rw [h3,tmul_zero])
  let e₀_bwd:(R⧸Q) →ₗ[R] RestrictScalars R T (S ⊗[T] (T ⧸ Δ)) :=
   {
    toFun:=fun y=>(RestrictScalars.addEquiv R T _).symm (e₀_bwd0 y)
    map_add':=fun y₁ y₂=>e₀_bwd0.map_add y₁ y₂
    map_smul':=fun a y=>by
     obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y;apply (RestrictScalars.addEquiv R T _).injective;change fRS (a*r) ⊗ₜ[T] (1:T ⧸ Δ)=algebraMap R T a•(fRS r ⊗ₜ[T] (1:T ⧸ Δ))
     rw [smul_tmul',map_mul];rfl }
  refine LinearEquiv.ofLinearMap e₀_fwd e₀_bwd ?_ ?_
  ·
   apply LinearMap.ext;intro y;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective y;change ψ (fRS r) * πQ 1=Ideal.Quotient.mk Q r;rw [hψ_fRS,map_one,mul_one]
  ·
   apply LinearMap.ext;intro x;apply (RestrictScalars.addEquiv R T _).injective;let x':S ⊗[T] (T ⧸ Δ):=RestrictScalars.addEquiv R T _ x;change e₀_bwd0 (e₀_fwdT x')=x'
   induction x' using TensorProduct.induction_on with
   | zero=>rw [map_zero,map_zero]
   | tmul s u =>
    obtain ⟨t₁,rfl⟩:=Ideal.Quotient.mk_surjective s;obtain ⟨t₂,rfl⟩:=Ideal.Quotient.mk_surjective u;change e₀_bwd0 (Ideal.Quotient.mk Q (π t₁)*Ideal.Quotient.mk Q (π t₂))=qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂;rw [← map_mul (Ideal.Quotient.mk Q)];change fRS (π t₁ * π t₂) ⊗ₜ[T] (1:T ⧸ Δ)=qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂
    have q15:algebraMap R T (π (t₁ * t₂)) - t₁ * t₂ ∈ Δ := by
     change _∈ofList Δ_list;rw [← hker_π,RingHom.mem_ker,map_sub,hπ_alg,sub_self]
    have q11:Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂)))=Ideal.Quotient.mk Δ (t₁ * t₂):=Ideal.Quotient.eq.mpr q15
    have hL:fRS (π t₁ * π t₂) ⊗ₜ[T] (1:T ⧸ Δ)=(1:S) ⊗ₜ[T] Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂))):=by
     rw [← map_mul π]
     have : fRS (π (t₁ * t₂))=algebraMap R T (π (t₁ * t₂))•(1:S):=by
      change qS (algebraMap R T (π (t₁ * t₂)))=qS (algebraMap R T (π (t₁ * t₂)))*1;rw [mul_one]
     rw [this,smul_tmul];congr 1;change Ideal.Quotient.mk Δ (algebraMap R T (π (t₁ * t₂)))*1=_;rw [mul_one]
    have hR:qS t₁ ⊗ₜ[T] Ideal.Quotient.mk Δ t₂ = (1:S) ⊗ₜ[T] Ideal.Quotient.mk Δ (t₁ * t₂):=by
     have : qS t₁ = t₁ • (1:S):=by change qS t₁ = qS t₁ * 1;rw [mul_one]
     rw [this,smul_tmul];congr 1
    rw [hL,hR,q11]
   | add x₁ x₂ ih₁ ih₂=>rw [map_add,map_add,ih₁,ih₂]
 let qSA:S →+* A:=Ideal.Quotient.lift Q₂ qA (fun t ht =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm▸mem_sup_right ht))
 let qPA:(R⧸P) →+* A:=Ideal.Quotient.lift P (algebraMap R A) (fun r hr =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm▸mem_sup_left (mem_map_of_mem (algebraMap R T) hr)))
 let q5:(S ⊗[R] (R⧸P)) →ₗ[R] A :=
  TensorProduct.lift
   {
    toFun:=fun s =>
     {
      toFun:=fun u=>qSA s*qPA u
      map_add':=fun u₁ u₂=>by rw [map_add,mul_add]
      map_smul':=fun r u=>by
       rw [Algebra.smul_def,RingHom.id_apply,Algebra.smul_def,map_mul];change qSA s*(algebraMap R A r*qPA u)=algebraMap R A r*(qSA s*qPA u)
       ring }
    map_add':=fun s₁ s₂=>by apply LinearMap.ext;intro u;simp [map_add,add_mul]
    map_smul':=fun r s=>by
     apply LinearMap.ext;intro u;simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,Algebra.smul_def,map_mul];change (algebraMap R A r*qSA s)*qPA u=algebraMap R A r*(qSA s*qPA u)
     ring }
 let q12:(S ⊗[R] (R⧸P)) →ₗ[T] A :=
  {
   toFun:=q5
   map_add':=q5.map_add
   map_smul':=fun t x=>by
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s u =>
     change qSA (qS t*s)*qPA u=qA t*(qSA s*qPA u);rw [map_mul];change (qA t*qSA s)*qPA u=_;ring
    | add x₁ x₂ ih₁ ih₂=>simp only [smul_add,map_add] at ih₁ ih₂ ⊢;rw [ih₁,ih₂] }
 let q10:A →ₗ[T] (S ⊗[R] (R⧸P)) :=
  Submodule.liftQ I
   {
    toFun:=fun t=>qS t ⊗ₜ[R] (1:R⧸P)
    map_add':=fun t₁ t₂=>by rw [map_add,add_tmul]
    map_smul':=fun t₁ t₂=>by
     change (t₁ • qS t₂) ⊗ₜ[R] (1:R⧸P)=t₁ • (qS t₂ ⊗ₜ[R] (1:R⧸P))
     rw [smul_tmul'] }
   (by
    rw [hI]
    refine sup_le ?_ ?_
    ·
     rw [map_le_iff_le_comap];intro r hr;rw [mem_comap,LinearMap.mem_ker];change qS (algebraMap R T r) ⊗ₜ[R] (1:R⧸P)=0
     have : qS (algebraMap R T r)=r•(1:S):=by rw [Algebra.smul_def,mul_one];rfl
     rw [this,smul_tmul]
     have h0:r•(1:R⧸P)=0:=by
      rw [Algebra.smul_def,mul_one];exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
     rw [h0,tmul_zero]
    ·
     intro x hx;rw [LinearMap.mem_ker];change qS x ⊗ₜ[R] (1:R⧸P)=0
     rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_tmul])
 let eA:(S ⊗[R] (R⧸P)) ≃ₗ[T] A :=
  LinearEquiv.ofLinearMap q12 q10
   (by
    apply LinearMap.ext;intro a;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;change qSA (qS t)*qPA 1=qA t
    rw [map_one,mul_one];rfl)
   (by
    apply LinearMap.ext;intro x
    induction x using TensorProduct.induction_on with
    | zero=>simp
    | tmul s u =>
     obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective s;obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective u;change q10 (qA t*qA (algebraMap R T r))=qS t ⊗ₜ[R] Ideal.Quotient.mk P r;rw [← map_mul];change qS (t*algebraMap R T r) ⊗ₜ[R] (1:R⧸P)=qS t ⊗ₜ[R] Ideal.Quotient.mk P r;rw [map_mul]
     have : qS t*qS (algebraMap R T r)=r•qS t:=by rw [Algebra.smul_def,mul_comm];rfl
     rw [this,smul_tmul];congr 1;rw [Algebra.smul_def,mul_one];rfl
    | add x₁ x₂ ih₁ ih₂ =>
     simp only [LinearMap.comp_apply,LinearMap.id_apply,map_add] at ih₁ ih₂ ⊢
     rw [ih₁,ih₂])
 have q1:(maximalIdeal A).comap qA=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
 haveI : IsLocalHom (algebraMap R A):=by
  refine ⟨fun r hr => ?_⟩
  by_contra hnu
  have hrm:r∈maximalIdeal R:=(mem_maximalIdeal r).mpr hnu
  have ham:algebraMap R A r∈maximalIdeal A:=by
   change algebraMap R T r∈(maximalIdeal A).comap qA;rw [q1];exact q3 r hrm
  exact (mem_maximalIdeal (algebraMap R A r)).mp ham hr
 have hres_surj':Surjective (algebraMap (ResidueField R) (ResidueField A)):=fun y=>by
  obtain ⟨r,hr⟩:=q2 y;exact ⟨residue R r,hr⟩
 have q4:Module.length (ResidueField R) (ResidueField A)=1:=by
  let q14:ResidueField R ≃ₗ[ResidueField R] ResidueField A :=
   LinearEquiv.ofBijective (Algebra.linearMap (ResidueField R) (ResidueField A))
    ⟨(algebraMap (ResidueField R) (ResidueField A)).injective,hres_surj'⟩
  rw [← q14.length_eq,Module.length_eq_one]
 obtain ⟨e1⟩:=z145 (R:=R) (T:=T) (S:=S) (N:=T ⧸ Δ) (B:=R⧸Q)
  q8 e₀ i (R⧸P)
 obtain ⟨e2⟩:=z144 (T:=T) (N:=T ⧸ Δ) eA i;obtain ⟨e3⟩:=z114 Δ_list hΔ_reg A i;obtain ⟨e4⟩:=z135 (T:=T) (S:=A) (M:=A) Δ_list i
 let q13:z56 T (S ⊗[R] (R⧸P)) (T ⧸ Δ) i ≃ₗ[T]
   RestrictScalars T A (z94 A A (Δ_list.map qA) i) :=
  (e2.trans e3).trans e4
 let q9:z56 R (R⧸P) (R⧸Q) i ≃+ z94 A A (Δ_list.map qA) i :=
  (e1.toAddEquiv.trans (RestrictScalars.addEquiv R T _)).trans
   (q13.toAddEquiv.trans (RestrictScalars.addEquiv T A _))
 have q0:∀ (r:R) (x:z56 R (R⧸P) (R⧸Q) i),q9 (r•x)=algebraMap R A r•q9 x:=fun r x=>by
  change (RestrictScalars.addEquiv T A _) (q13 ((RestrictScalars.addEquiv R T _) (e1 (r•x))))=algebraMap R A r•(RestrictScalars.addEquiv T A _) (q13 ((RestrictScalars.addEquiv R T _) (e1 x)));rw [e1.map_smul];change (RestrictScalars.addEquiv T A _) (q13 (algebraMap R T r•(RestrictScalars.addEquiv R T _) (e1 x)))=_;rw [q13.map_smul];rfl
 exact z146 q9 q0 q4
private lemma z148_field
    {K : Type} [Field K]
    (n : ℕ) (P Q : Ideal (z0 K n)) [P.IsPrime] [Q.IsPrime]
    (hPQ : (P ⊔ Q).radical = maximalIdeal (z0 K n)) :
    0 ≤ intersectionMultiplicity (z0 K n) (z0 K n ⧸ P) (z0 K n ⧸ Q) ∧
    (ringKrullDim (z0 (z0 K n) n ⧸
      (P.map (z15 (z13 K n) n) ⊔ Q.map (z13 (z0 K n) n))) =
      (n : WithBot ℕ∞) →
      0 < intersectionMultiplicity (z0 K n) (z0 K n ⧸ P) (z0 K n ⧸ Q)) := by
  haveI : IsAdicComplete (maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  let R:=z0 K n;let T:=z0 R n;let i₁ : R →+* T:=z15 (z13 K n) n;let i₂ : R →+* T:=z13 R n;let I:Ideal T:=P.map i₁ ⊔ Q.map i₂;let A:=T⧸I;let qA:T →+* A:=Ideal.Quotient.mk I;let S:=T⧸Q.map i₂;let qS:T →+* S:=Ideal.Quotient.mk (Q.map i₂);have : IsLocalRing (R⧸Q):=z36 Q;have : IsAdicComplete (maximalIdeal (R⧸Q)) (R⧸Q):=z43 Q
  obtain ⟨eT,heT_C,heT_var,heT_symm_C,heT_symm_var⟩:=z47 R n (fun j=>z14 K j) (fun j=>z18 j)
  let Δ_list:List T:=(z124 R n).map eT.symm;let Δ : Ideal T:=ofList Δ_list
  have hΔ_reg:z110 T Δ_list:=z129 eT.symm (z124 R n)
    (z131 R n)
  let π : T →+* R:=(z48 R n).comp eT.toRingHom
  have hπ_i₂ : ∀ r:R,π (i₂ r)=r:=fun r=>by
    change z48 R n (eT (z13 R n r))=r;rw [heT_C,z49]
  have hπ_var:∀ j:Fin n,π (z14 R j)=z14 K j:=fun j=>by
    change z48 R n (eT (z14 R j))=z14 K j;rw [heT_var,map_add,z50,zero_add,z49]
  have hπ_i₁ : ∀ r:R,π (i₁ r)=r:=by
    have q29 : π.comp i₁ = RingHom.id R:=by
      refine z45 (C:=K) (n:=n) (π.comp i₁) (RingHom.id R)
        (fun c=>by
          change π (z15 (z13 K n) n (z13 K n c))=z13 K n c
          rw [z19];exact hπ_i₂ (z13 K n c))
        (fun j=>by
          change π (z15 (z13 K n) n (z14 K j))=z14 K j
          rw [z20];exact hπ_var j)
        (fun j=>by
          change π (z15 (z13 K n) n (z14 K j))∈maximalIdeal R
          rw [z20,hπ_var j];exact z18 j)
    exact fun r=>RingHom.congr_fun q29 r
  have hker_π : RingHom.ker π = Δ := by
    ext t;rw [RingHom.mem_ker];change eT t∈RingHom.ker (z48 R n)↔t∈ofList ((z124 R n).map eT.symm);rw [z51 R n,← z126 R n]
    have q32:ofList ((z124 R n).map eT.symm)=(ofList (z124 R n)).map eT.symm.toRingHom:=by
      rw [ofList,ofList,map_span];congr 1;ext y;simp
    rw [q32,mem_map_iff_of_surjective eT.symm.toRingHom eT.symm.surjective]
    exact ⟨fun ht=>⟨eT t,ht,eT.symm_apply_apply t⟩,fun ⟨u,hu,hut⟩=>by
      have hu':eT.symm u=t:=hut
      rw [← hu',eT.apply_symm_apply];exact hu⟩
  let eS:S ≃+* z0 (R⧸Q) n:=z27 Q n;let fRS:R →+* S:=qS.comp i₁
  have q5 : letI : Algebra R S := fRS.toAlgebra; Module.Flat R S := by
    letI : Algebra R S := fRS.toAlgebra
    let gV : K →+* R ⧸ Q := (Ideal.Quotient.mk Q).comp (z13 K n)
    letI : Algebra R (z0 (R ⧸ Q) n) := (z15 gV n).toAlgebra
    have : Module.Flat R (z0 (R ⧸ Q) n) := z77_field gV n
    have q30:∀ r:R,eS (algebraMap R S r)=algebraMap R (z0 (R⧸Q) n) r:=by
      have heq:(eS.toRingHom.comp fRS)=z15 gV n:=by
        refine z45 (C:=K) (n:=n) (eS.toRingHom.comp fRS) (z15 gV n)
          (fun c=>by
            change eS (qS (i₁ (z13 K n c)))=z15 gV n (z13 K n c);rw [z19,z19];change z15 (Ideal.Quotient.mk Q) n (z13 R n (z13 K n c))=_
            rw [z19];rfl)
          (fun j=>by
            change eS (qS (i₁ (z14 K j)))=z15 gV n (z14 K j);rw [z20,z20];change z15 (Ideal.Quotient.mk Q) n (z14 R j)=_
            rw [z20])
          (fun j=>by
            change eS (qS (i₁ (z14 K j)))∈maximalIdeal (z0 (R⧸Q) n)
            rw [show eS (qS (i₁ (z14 K j)))=z14 (R⧸Q) j from by
              change z15 (Ideal.Quotient.mk Q) n (i₁ (z14 K j))=_
              rw [z20,z20]]
            exact z18 j)
      exact fun r=>RingHom.congr_fun heq r
    exact z74 (RingEquiv.refl R) eS q30
  have q23:∀ q : ℕ,Subsingleton (z56 T S (T ⧸ Δ) (q+1)):=by
    have q27:(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q)=maximalIdeal R:=eq_maximalIdeal (comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have q7:∀ j:Fin n,Ideal.Quotient.mk Q (z14 K j)∈maximalIdeal (R⧸Q):=fun j=>by
      change z14 K j∈(maximalIdeal (R⧸Q)).comap (Ideal.Quotient.mk Q);rw [q27];exact z18 j
    obtain ⟨eS_shift,heSs_C,_,heSs_symm_C,heSs_symm_var⟩:=z47 (R⧸Q) n (fun j=>Ideal.Quotient.mk Q (z14 K j)) q7
    have q6:∀ t:T,eS (qS (eT.symm t))=eS_shift.symm (eS (qS t)):=by
      have heq:(eS.toRingHom.comp qS).comp eT.symm.toRingHom=eS_shift.symm.toRingHom.comp (eS.toRingHom.comp qS):=by
        refine z45 (C:=R) (n:=n) _ _
          (fun r=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_C];change z15 (Ideal.Quotient.mk Q) n (z13 R n r)=eS_shift.symm (z15 (Ideal.Quotient.mk Q) n (z13 R n r))
            rw [z19,heSs_symm_C])
          (fun j=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_var,
              map_sub]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) -
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 K j)) =
              eS_shift.symm (z15 (Ideal.Quotient.mk Q) n (z14 R j))
            rw [z20,z19,heSs_symm_var])
          (fun j=>by
            simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,heT_symm_var,
              map_sub]
            change z15 (Ideal.Quotient.mk Q) n (z14 R j) -
                z15 (Ideal.Quotient.mk Q) n (z13 R n (z14 K j)) ∈
              maximalIdeal (z0 (R⧸Q) n)
            rw [z20,z19]
            exact (maximalIdeal (z0 (R⧸Q) n)).sub_mem (z18 j)
              (z17 n (q7 j)))
      exact fun t=>RingHom.congr_fun heq t
    have q0:∀ m : ℕ,(z124 R m).map (z15 (Ideal.Quotient.mk Q) m)=z124 (R⧸Q) m:=by
      intro m
      induction m with
      | zero=>rfl
      | succ m ihm =>
        simp only [z124,List.map_cons,List.map_map];congr 1
        · exact PowerSeries.map_X _
        · rw [← ihm,List.map_map]
          congr 1;funext x;change PowerSeries.map (z15 (Ideal.Quotient.mk Q) m) (PowerSeries.C x)=PowerSeries.C (z15 (Ideal.Quotient.mk Q) m x);exact PowerSeries.map_C (z15 (Ideal.Quotient.mk Q) m) x
    have hΔS_eq : Δ_list.map qS=(z124 (R⧸Q) n).map (eS_shift.symm.trans eS.symm):=by
      have h1:(z124 R n).map (fun t=>eS (qS (eT.symm t)))=(z124 (R⧸Q) n).map eS_shift.symm:=by
        rw [← q0 n,List.map_map]
        refine List.map_congr_left fun t _ => ?_
        exact q6 t
      calc Δ_list.map qS=(z124 R n).map (fun t=>eS.symm (eS (qS (eT.symm t)))):=by
            simp only [Δ_list,List.map_map];refine List.map_congr_left fun t _ => ?_;simp
        _=((z124 R n).map (fun t=>eS (qS (eT.symm t)))).map eS.symm:=by rw [List.map_map];rfl
        _=((z124 (R⧸Q) n).map eS_shift.symm).map eS.symm:=by rw [h1]
        _=(z124 (R⧸Q) n).map (eS_shift.symm.trans eS.symm):=by rw [List.map_map];rfl
    have q14:z110 S (Δ_list.map qS):=by
      rw [hΔS_eq]
      exact z129 (eS_shift.symm.trans eS.symm) (z124 (R⧸Q) n)
        (z131 (R⧸Q) n)
    have q13:z110 (R:=T) S Δ_list:=z130 Δ_list S q14;intro q;obtain ⟨e⟩:=z114 Δ_list hΔ_reg S (q+1);have : Subsingleton (z94 T S Δ_list (q+1)):=z111 Δ_list S q13 q;exact e.toEquiv.subsingleton
  have hi₁_loc:∀ r∈maximalIdeal R,i₁ r∈maximalIdeal T:=fun r hr =>
    z23 (fun c hc=>z17 n hc) n hr
  have q3:I ≤ maximalIdeal T:=by
    refine sup_le ?_ ?_
    · rw [map_le_iff_le_comap]
      intro r hr;exact hi₁_loc r (le_maximalIdeal ‹P.IsPrime›.ne_top hr)
    · rw [map_le_iff_le_comap]
      intro r hr;exact z17 n (le_maximalIdeal ‹Q.IsPrime›.ne_top hr)
  have q2:I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top q3;have : Nontrivial A:=Ideal.Quotient.nontrivial_iff.mpr q2;have : IsLocalRing A:=z36 I;have q1:(maximalIdeal A).comap qA=maximalIdeal T:=eq_maximalIdeal (comap_isMaximal_of_surjective qA Ideal.Quotient.mk_surjective)
  have q4:Surjective ((residue A).comp (qA.comp i₁)):=by
    intro y;obtain ⟨a,rfl⟩:=residue_surjective y;obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;obtain ⟨r,hr⟩:=z35 (C:=R) n (residue T t)
    refine ⟨r,?_⟩
    change residue A (qA (i₁ r))=residue A (qA t);rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← map_sub,← mem_comap,q1]
    have q18:i₁ r - i₂ r∈maximalIdeal T:=by
      have hΔ_le : Δ ≤ maximalIdeal T:=by
        change ofList Δ_list ≤ maximalIdeal T;rw [ofList,span_le];intro w hw;rw [Set.mem_setOf_eq,List.mem_map] at hw;obtain ⟨v,hv,rfl⟩:=hw;have q22:v∈maximalIdeal T:=z127 R n v hv
        by_contra hnu
        have hu:IsUnit (eT.symm v):=by
          by_contra h;exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
        have q33:IsUnit v:=by
          have:=hu.map eT.toRingHom;simpa using this
        exact (mem_maximalIdeal v).mp q22 q33
      exact hΔ_le (by rw [← hker_π,RingHom.mem_ker,map_sub,hπ_i₁,hπ_i₂,sub_self])
    have q24:i₂ r - t∈maximalIdeal T:=by
      rw [← residue_eq_zero_iff,map_sub];change ((residue T).comp (z13 R n)) r - residue T t=0;rw [hr,sub_self]
    have : i₁ r - t=(i₁ r - i₂ r)+(i₂ r - t):=by ring
    rw [this];exact (maximalIdeal T).add_mem q18 q24
  let Δ_A:List A := Δ_list.map qA
  have hΔ_A_len : Δ_A.length=n:=by simp [Δ_A,Δ_list,z125]
  have hΔ_A_max:∀ z ∈ Δ_A,z∈maximalIdeal A:=fun z hz=>by
    rw [List.mem_map] at hz;obtain ⟨w,hw,rfl⟩:=hz;rw [List.mem_map] at hw;obtain ⟨v,hv,rfl⟩:=hw;have q22:v∈maximalIdeal T:=z127 R n v hv
    have q21:eT.symm v∈maximalIdeal T:=by
      by_contra hnu
      have hu:IsUnit (eT.symm v):=by
        by_contra h;exact hnu ((mem_maximalIdeal (eT.symm v)).mpr h)
      have q33:IsUnit v:=by
        have:=hu.map eT.toRingHom;simpa using this
      exact (mem_maximalIdeal v).mp q22 q33
    change eT.symm v∈(maximalIdeal A).comap qA;rw [q1];exact q21
  have hΔ_A_rad:(annihilator A A⊔ofList Δ_A).radical=maximalIdeal A:=by
    have q26:annihilator A A = ⊥ := by
      ext a;simp only [Module.mem_annihilator,Ideal.mem_bot]
      exact ⟨fun h=>by simpa using h 1,fun h x=>by rw [h,zero_smul]⟩
    rw [q26,bot_sup_eq]
    refine le_antisymm ?_ ?_
    · rw [(maximalIdeal.isMaximal A).isPrime.radical_le_iff,ofList,span_le]
      exact fun z hz=>hΔ_A_max z hz
    · intro a ha
      obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective a;have q20:t∈maximalIdeal T:=q1▸ha
      have hπt_max : π t∈maximalIdeal R:=by
        have q17:eT t∈maximalIdeal T:=by
          by_contra hnu
          have hu:IsUnit (eT t):=by
            by_contra h;exact hnu ((mem_maximalIdeal (eT t)).mpr h)
          have q31:IsUnit t:=by
            have:=hu.map eT.symm.toRingHom;simpa using this
          exact (mem_maximalIdeal t).mp q20 q31
        have q15:∀ m : ℕ,∀ f∈maximalIdeal (z0 R m),z48 R m f∈maximalIdeal R:=by
          intro m
          induction m with
          | zero=>exact fun f hf=>hf
          | succ m ihm =>
            intro f hf;exact ihm (PowerSeries.constantCoeff f) ((z3 f).mp hf)
        exact q15 n (eT t) q17
      rw [← hPQ] at hπt_max;obtain ⟨k,hk⟩:=hπt_max;rw [Submodule.mem_sup] at hk;obtain ⟨p',hp',q',hq',hpq⟩:=hk;let d:T:=t ^ k - (i₁ p'+i₂ q')
      have q19:d ∈ Δ := by
        rw [← hker_π,RingHom.mem_ker];dsimp only [d];rw [map_sub,map_add,map_pow,hπ_i₁,hπ_i₂,← hpq,sub_self]
      have hmap_Δ : ofList Δ_A = Δ.map qA:=by
        change ofList Δ_A=(ofList Δ_list).map qA;rw [ofList,ofList,map_span];congr 1;ext y;simp [Δ_A]
      refine ⟨k,?_⟩
      rw [hmap_Δ,← map_pow]
      have q35:qA (t ^ k)=qA d:=by
        dsimp only [d];rw [map_sub,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left (mem_map_of_mem i₁ hp')),Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_right (mem_map_of_mem i₂ hq')),add_zero,sub_zero]
      rw [q35];exact mem_map_of_mem qA q19
  have hQ₂_le:Q.map i₂ ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp π):=by
    rw [map_le_iff_le_comap];intro q hq;rw [mem_comap,RingHom.mem_ker,RingHom.comp_apply,hπ_i₂];exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have q11:∀ q∈Q,∃ d∈ofList Δ_list,qS (i₁ q)=qS d:=fun q hq =>
    ⟨i₁ q - i₂ q,by change i₁ q - i₂ q ∈ Δ;rw [← hker_π,RingHom.mem_ker,map_sub,hπ_i₁,hπ_i₂,sub_self],by
      rw [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr (mem_map_of_mem i₂ hq),sub_zero]⟩
  have q16:∀ i : ℕ,Module.length R (z56 R (R⧸P) (R⧸Q) i)=Module.length A (z94 A A Δ_A i) :=
    @z147 R T _ _ _ _ _ _ i₁.toAlgebra P Q (Q.map i₂) I rfl ‹IsLocalRing A›
      Δ_list π hπ_i₁ hker_π hQ₂_le q11 hΔ_reg q5 q23 hi₁_loc q4
  obtain ⟨_,hchi_zero,hchi_pos⟩:=z123 Δ_A hΔ_A_max A (Or.inl hΔ_A_rad)
  have q10:intersectionMultiplicity R (R⧸P) (R⧸Q)=z115 A A Δ_A:=by
    unfold intersectionMultiplicity z115;rw [hΔ_A_len]
    rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (n+1))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [q16 i]
    · intro i hi
      simp only [Function.mem_support,ne_eq] at hi;rw [Finset.coe_range,Set.mem_Iio]
      by_contra hge
      push Not at hge
      have hgt : Δ_A.length < i:=by omega
      have : Subsingleton (z94 A A Δ_A i):=z95 Δ_A i hgt
      have h0:Module.length R (z56 R (R⧸P) (R⧸Q) i)=0:=by
        rw [q16 i,Module.length_eq_zero]
      exact hi (by rw [h0];simp)
  rw [q10]
  refine ⟨?_, fun q28 => hchi_pos (by rw [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim, q28])⟩
  have hleA : supportDim A A ≤ (Δ_A.length : WithBot ℕ∞) := by
    rw [hΔ_A_len, Module.supportDim_self_eq_ringKrullDim]
    exact z53 (Λ := K) n P Q hPQ
  rcases hleA.lt_or_eq with hlt | heq
  · rw [hchi_zero hlt]
  · exact (hchi_pos heq).le
end DiagonalTorAndPositivity
noncomputable def powerSeriesMapEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    PowerSeries A ≃+* PowerSeries B where
  toFun := PowerSeries.map e.toRingHom
  invFun := PowerSeries.map e.symm.toRingHom
  left_inv f := by ext k; simp
  right_inv g := by ext k; simp
  map_mul' := map_mul _
  map_add' := map_add _
noncomputable def mvPowerSeriesIterEquiv (V : Type) [CommRing V] :
    ∀ n : ℕ, MvPowerSeries (Fin n) V ≃+* z0 V n
  | 0 => (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
  | n + 1 =>
    (MvPowerSeries.finSuccEquiv V n).toRingEquiv.trans
      (powerSeriesMapEquiv (mvPowerSeriesIterEquiv V n))
theorem iterPowerSeries_prime_quotients
    (K : Type) [Field K] (n : ℕ)
    (P Q : Ideal (z0 K n)) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength (z0 K n) ((z0 K n ⧸ P) ⊗[z0 K n] (z0 K n ⧸ Q))) :
    0 ≤ Module.intersectionMultiplicity (z0 K n) (z0 K n ⧸ P) (z0 K n ⧸ Q) ∧
    (ringKrullDim (z0 K n ⧸ P) + ringKrullDim (z0 K n ⧸ Q) = ringKrullDim (z0 K n) →
      0 < Module.intersectionMultiplicity (z0 K n) (z0 K n ⧸ P) (z0 K n ⧸ Q)) := by
  let T := z0 K n
  haveI : IsAdicComplete (maximalIdeal K) K := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have hPQ : (P ⊔ Q).radical = maximalIdeal T := by
    refine le_antisymm ?_ ?_
    · rw [← Ideal.IsPrime.radical (IsLocalRing.maximalIdeal.isMaximal T).isPrime]
      exact Ideal.radical_mono (sup_le (IsLocalRing.le_maximalIdeal ‹P.IsPrime›.ne_top)
        (IsLocalRing.le_maximalIdeal ‹Q.IsPrime›.ne_top))
    · rw [Ideal.radical_eq_sInf, le_sInf_iff]
      intro r ⟨hPQr, hrPrime⟩
      let rp : PrimeSpectrum T := ⟨r, hrPrime⟩
      have _ : Module.Finite T (T ⧸ P) :=
        Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
      have _ : Module.Finite T (T ⧸ Q) :=
        Module.Finite.of_surjective (Submodule.mkQ Q) (Submodule.mkQ_surjective Q)
      have hrP : rp ∈ Module.support T (T ⧸ P) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_left.trans hPQr
      have hrQ : rp ∈ Module.support T (T ⧸ Q) := by
        rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
        exact le_sup_right.trans hPQr
      have hrPQ : rp ∈ Module.support T ((T ⧸ P) ⊗[T] (T ⧸ Q)) :=
        mem_support_tensorProduct_of_mem hrP hrQ
      have hr_eq : rp = IsLocalRing.closedPoint T :=
        support_subset_closedPoint_of_isFiniteLength hfin hrPQ
      exact (congrArg PrimeSpectrum.asIdeal hr_eq).ge
  obtain ⟨hnn, hpos⟩ := z148_field n P Q hPQ
  refine ⟨hnn, fun hdim => hpos ?_⟩
  have h1 := (z54 n P Q hPQ).1
  have h2 := z53 (Λ := K) n P Q hPQ
  have hR : ringKrullDim T = (n : WithBot ℕ∞) := by
    rw [z11 K n, ringKrullDim_eq_zero_of_field K, zero_add]
  rw [hdim, hR] at h1
  exact le_antisymm h2 h1
end SerrePositivity
end
namespace OMA_SerreEqChar
section
open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing
universe u
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
    ∀ (I : Ideal A),
      ringKrullDim (AdicCompletion (maximalIdeal A) A ⧸
        I.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) =
      ringKrullDim (A ⧸ I)
def H2 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ)
    (M₁ M₂ M₃ N : Type) [AddCommGroup M₁] [Module (SerrePositivity.z0 K n) M₁] [Module.Finite (SerrePositivity.z0 K n) M₁]
    [AddCommGroup M₂] [Module (SerrePositivity.z0 K n) M₂] [Module.Finite (SerrePositivity.z0 K n) M₂]
    [AddCommGroup M₃] [Module (SerrePositivity.z0 K n) M₃] [Module.Finite (SerrePositivity.z0 K n) M₃]
    [AddCommGroup N] [Module (SerrePositivity.z0 K n) N] [Module.Finite (SerrePositivity.z0 K n) N]
    (f : M₁ →ₗ[SerrePositivity.z0 K n] M₂) (g : M₂ →ₗ[SerrePositivity.z0 K n] M₃),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    IsFiniteLength (SerrePositivity.z0 K n) (M₂ ⊗[SerrePositivity.z0 K n] N) →
    Module.intersectionMultiplicity (SerrePositivity.z0 K n) M₂ N =
      Module.intersectionMultiplicity (SerrePositivity.z0 K n) M₁ N +
        Module.intersectionMultiplicity (SerrePositivity.z0 K n) M₃ N ∧
    Module.intersectionMultiplicity (SerrePositivity.z0 K n) N M₂ =
      Module.intersectionMultiplicity (SerrePositivity.z0 K n) N M₁ +
        Module.intersectionMultiplicity (SerrePositivity.z0 K n) N M₃
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [Algebra k S],
    ∃ (K : Type) (_ : Field K) (n : ℕ),
      Nonempty (MvPowerSeries (Fin n) K ≃+* S)
end
end OMA_SerreEqChar
section
namespace SerreCompletionDim
open Ideal IsLocalRing Module TensorProduct
section Helpers
private def quotMap {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) : A ⧸ I →+* B ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)
private lemma quotMap_mk {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) (a : A) :
    quotMap I J f h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) :=
  rfl
end Helpers
section NoetherianCompletion
private lemma trunc_aeval_compat {A : Type*} [CommRing A] {s : Finset A}
    {m n : ℕ} (hle : m ≤ n)
    (hpow : ∀ k, MvPolynomial.idealOfVars (↥s) A ^ k ≤
      ((Ideal.span (s : Set A)) ^ k).comap
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom) :
    (Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle).comp
      ((quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) ((Ideal.span (s : Set A)) ^ n)
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow n)).comp
        (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom) =
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ m) ((Ideal.span (s : Set A)) ^ m)
      (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow m)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A m).toRingHom := by
  ext p
  change Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle
      (Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ n)
        ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal n p))) =
    Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ m)
      ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal m p))
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact hpow m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl p)
theorem adicCompletion_isNoetherianRing (A : Type*) [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) : IsNoetherianRing (AdicCompletion J A) := by
  classical
  have hJfg : J.FG := Ideal.fg_of_isNoetherianRing J
  obtain ⟨s, hs⟩ := hJfg
  subst hs
  let J0 : Ideal A := Ideal.span (s : Set A)
  let φ : MvPolynomial (↥s) A →ₐ[A] A := MvPolynomial.aeval (Subtype.val : ↥s → A)
  have hmapV : (MvPolynomial.idealOfVars (↥s) A).map φ.toRingHom = J0 := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span]
    congr 1
    ext x
    simp [φ]
  have hpow : ∀ k : ℕ, MvPolynomial.idealOfVars (↥s) A ^ k ≤ (J0 ^ k).comap φ.toRingHom := by
    intro k
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hmapV]
  let f : (n : ℕ) → MvPowerSeries (↥s) A →+* A ⧸ J0 ^ n := fun n =>
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) (J0 ^ n) φ.toRingHom (hpow n)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom
  let Ψ : MvPowerSeries (↥s) A →+* AdicCompletion J0 A :=
    AdicCompletion.liftRingHom J0 f (fun {m n} hle => trunc_aeval_compat hle hpow)
  have hΨ_C : ∀ a : A, Ψ (MvPowerSeries.C a) = algebraMap A (AdicCompletion J0 A) a := by
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hC : MvPowerSeries.C (σ := ↥s) a =
        ((MvPolynomial.C a : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_C a).symm
    have hcommC : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a) =
        Ideal.Quotient.mk _ (MvPolynomial.C a) := by
      rw [hC]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.C a)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a)) = _
    rw [hcommC, quotMap_mk]
    simp [φ]
  have hΨ_X : ∀ i : ↥s, Ψ (MvPowerSeries.X i) = algebraMap A (AdicCompletion J0 A) i.val := by
    intro i
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hX : MvPowerSeries.X i =
        ((MvPolynomial.X i : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_X i).symm
    have hcommX : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i) =
        Ideal.Quotient.mk _ (MvPolynomial.X i) := by
      rw [hX]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.X i)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i)) = _
    rw [hcommX, quotMap_mk]
    simp [φ]
  let K : Ideal (MvPowerSeries (↥s) A) := Ideal.span (Set.range (MvPowerSeries.X : ↥s → _))
  have hKmap : K.map Ψ = J0.map (algebraMap A (AdicCompletion J0 A)) := by
    dsimp only [K, J0]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.property, (hΨ_X i).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨MvPowerSeries.X ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hΨ_X ⟨a, ha⟩⟩
  have hJ0_complete : IsAdicComplete (J0.map (algebraMap A (AdicCompletion J0 A)))
      (AdicCompletion J0 A) := AdicCompletion.isAdicComplete_self J0 ⟨s, rfl⟩
  have hHaus : IsHausdorff (K.map Ψ) (AdicCompletion J0 A) := by
    rw [hKmap]
    exact hJ0_complete.toIsHausdorff
  have hModSurj : Function.Surjective ((Ideal.Quotient.mk (K.map Ψ)).comp Ψ) := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ J0 y)
    refine ⟨MvPowerSeries.C a, ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, hΨ_C]
    rw [Ideal.Quotient.eq, hKmap, ← AdicCompletion.ker_evalOneₐ_eq_map J0 ⟨s, rfl⟩,
      RingHom.mem_ker, map_sub]
    change AdicCompletion.evalOneₐ J0 (algebraMap A (AdicCompletion J0 A) a) -
      AdicCompletion.evalOneₐ J0 y = 0
    simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of, ha]
  have hSurj : Function.Surjective Ψ :=
    surjective_of_mk_map_comp_surjective Ψ hModSurj
  exact isNoetherianRing_of_surjective (MvPowerSeries (↥s) A) (AdicCompletion J0 A) Ψ hSurj
end NoetherianCompletion
section QuotientAndKrull
theorem adicCompletion_quotient_equiv (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) [IsLocalRing (R ⧸ I)] :
    Nonempty ((AdicCompletion (maximalIdeal R) R ⧸
      I.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) ≃+*
      AdicCompletion (maximalIdeal (R ⧸ I)) (R ⧸ I)) := by
  have hIle : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have hMaxMap : ((maximalIdeal R).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa using hIle)
  have hMaxEq : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.eq_maximalIdeal hMaxMap).symm
  have hpow : ∀ n : ℕ, maximalIdeal R ^ n ≤
      (maximalIdeal (R ⧸ I) ^ n).comap (Ideal.Quotient.mk I) := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hMaxEq]
  let g : (n : ℕ) → AdicCompletion (maximalIdeal R) R →+*
      (R ⧸ I) ⧸ maximalIdeal (R ⧸ I) ^ n := fun n =>
    (quotMap (maximalIdeal R ^ n) (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I) (hpow n)).comp
      (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom
  have hg_compat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal (R ⧸ I)) hle).comp (g n) = g m := by
    intro m n hle
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
    have hev : ∀ k, g k (AdicCompletion.mk (maximalIdeal R) R c) =
        Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ k) (Ideal.Quotient.mk I (c.val k)) := by
      intro k
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow k)
        (AdicCompletion.evalₐ (maximalIdeal R) k (AdicCompletion.mk (maximalIdeal R) R c)) = _
      rw [AdicCompletion.evalₐ_mk, quotMap_mk]
    simp only [RingHom.coe_comp, Function.comp_apply, hev, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk]
    have hcm : Ideal.Quotient.mk (maximalIdeal R ^ m) (c.val n) =
        Ideal.Quotient.mk (maximalIdeal R ^ m) (c.val m) :=
      AdicCompletion.Ideal.mk_eq_mk (maximalIdeal R) hle c
    rw [Ideal.Quotient.eq] at hcm ⊢
    rw [← map_sub]
    exact hpow m hcm
  let πHat : AdicCompletion (maximalIdeal R) R →+*
      AdicCompletion (maximalIdeal (R ⧸ I)) (R ⧸ I) :=
    AdicCompletion.liftRingHom (maximalIdeal (R ⧸ I)) g hg_compat
  have hsmul_eq : ∀ n : ℕ,
      (maximalIdeal R ^ n • (⊤ : Submodule R (R ⧸ I))).restrictScalars R =
      ((maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))).restrictScalars R) := by
    intro n
    ext q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [Submodule.restrictScalars_mem, Ideal.smul_top_eq_map]
    have hL : Ideal.map (algebraMap R (R ⧸ I)) (maximalIdeal R ^ n) = maximalIdeal (R ⧸ I) ^ n := by
      change Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R ^ n) = _
      rw [Ideal.map_pow, hMaxEq]
    have hR : Ideal.map (algebraMap (R ⧸ I) (R ⧸ I)) (maximalIdeal (R ⧸ I) ^ n) =
        maximalIdeal (R ⧸ I) ^ n := Ideal.map_id _
    rw [hL, hR]
  have hSurj : Function.Surjective πHat := by
    intro y
    obtain ⟨b', rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal (R ⧸ I)) (R ⧸ I) y
    let b : AdicCompletion.AdicCauchySequence (maximalIdeal R) (R ⧸ I) :=
      ⟨b'.val, fun {m n} hle => by
        have hp := b'.property hle
        rw [SModEq.sub_mem] at hp ⊢
        exact (congrArg (fun S : Submodule R (R ⧸ I) => b'.val m - b'.val n ∈ S)
          (hsmul_eq m)).mpr hp⟩
    obtain ⟨x, hx⟩ := AdicCompletion.map_surjective (maximalIdeal R) I.mkQ_surjective
      (AdicCompletion.mk (maximalIdeal R) (R ⧸ I) b)
    refine ⟨x, ?_⟩
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_mk]
    have hcn : Submodule.Quotient.mk (p := (maximalIdeal R ^ n • ⊤ : Submodule R (R ⧸ I)))
        (I.mkQ (c n)) =
        Submodule.Quotient.mk (p := (maximalIdeal R ^ n • ⊤ : Submodule R (R ⧸ I))) (b n) := by
      have hcn0 := congrArg (fun u => u.val n) hx
      simpa [AdicCompletion.map_val_apply] using hcn0
    rw [Submodule.Quotient.eq] at hcn
    have hmemA : I.mkQ (c.val n) - b'.val n ∈
        (maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))) :=
      (congrArg (fun S : Submodule R (R ⧸ I) => I.mkQ (c.val n) - b'.val n ∈ S) (hsmul_eq n)).mp hcn
    have hgk : g n (AdicCompletion.mk (maximalIdeal R) R c) =
        Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I (c.val n)) := by
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
        (AdicCompletion.evalₐ (maximalIdeal R) n (AdicCompletion.mk (maximalIdeal R) R c)) = _
      rw [AdicCompletion.evalₐ_mk, quotMap_mk]
    rw [hgk, Ideal.Quotient.eq]
    simpa using hmemA
  have hKer : RingHom.ker πHat = I.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hmap0 : AdicCompletion.map (maximalIdeal R) I.mkQ x = 0 := by
        obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
        ext n
        have hgn : g n (AdicCompletion.mk (maximalIdeal R) R c) = 0 := by
          have := congrArg (AdicCompletion.evalₐ (maximalIdeal (R ⧸ I)) n) hx
          simpa [πHat] using this
        have hgk : g n (AdicCompletion.mk (maximalIdeal R) R c) =
            Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I (c.val n)) := by
          change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
            (AdicCompletion.evalₐ (maximalIdeal R) n (AdicCompletion.mk (maximalIdeal R) R c)) = _
          rw [AdicCompletion.evalₐ_mk, quotMap_mk]
        rw [hgk, Ideal.Quotient.eq_zero_iff_mem] at hgn
        have hmemA : I.mkQ (c.val n) ∈
            (maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))) := by
          simpa using hgn
        have hmemR : I.mkQ (c.val n) ∈ (maximalIdeal R ^ n • (⊤ : Submodule R (R ⧸ I))) :=
          (congrArg (fun S : Submodule R (R ⧸ I) => I.mkQ (c.val n) ∈ S) (hsmul_eq n)).mpr hmemA
        simpa [AdicCompletion.map_val_apply, Submodule.Quotient.mk_eq_zero] using hmemR
      obtain ⟨w, rfl⟩ := (AdicCompletion.map_exact I.injective_subtype
        (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective x).mp hmap0
      let eI := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) I
      let eR := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) R
      obtain ⟨t, rfl⟩ : ∃ t, eI t = w := ⟨eI.symm w, eI.apply_symm_apply w⟩
      have hcompat := congrArg (fun L => eR (L t))
        (AdicCompletion.tensor_map_id_left_eq_map (maximalIdeal R) I.subtype)
      simp only [eR, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at hcompat
      let idHat : AdicCompletion (maximalIdeal R) R →ₗ[AdicCompletion (maximalIdeal R) R]
          AdicCompletion (maximalIdeal R) R := LinearMap.id
      change eR (AlgebraTensorModule.map idHat I.subtype t) =
        AdicCompletion.map (maximalIdeal R) I.subtype (eI t) at hcompat
      rw [← hcompat]
      have hmem_t : ∀ s : AdicCompletion (maximalIdeal R) R ⊗[R] I,
          eR (AlgebraTensorModule.map idHat I.subtype s) ∈
            I.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          have hval : eR (AlgebraTensorModule.map idHat I.subtype (u ⊗ₜ[R] v)) =
              u * algebraMap R (AdicCompletion (maximalIdeal R) R) v.val := by
            have h1 : eR (AlgebraTensorModule.map idHat I.subtype (u ⊗ₜ[R] v)) =
                u • AdicCompletion.of (maximalIdeal R) R v.val :=
              AdicCompletion.ofTensorProduct_tmul (maximalIdeal R) R u v.val
            rw [h1, AdicCompletion.algebraMap_apply]
            exact Subtype.ext (funext fun n => smul_eq_mul (u.val n) _)
          rw [hval]
          exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ v.property)
        | add t1 t2 ih1 ih2 =>
          rw [map_add, map_add]
          exact Ideal.add_mem _ ih1 ih2
      exact hmem_t t
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [AdicCompletion.evalₐ_liftRingHom, map_zero]
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
        (AdicCompletion.evalₐ (maximalIdeal R) n (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) = 0
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, quotMap_mk]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact ⟨(Ideal.quotEquivOfEq hKer.symm).trans (RingHom.quotientKerEquivOfSurjective hSurj)⟩
private lemma bot_height_eq_zero_of_isMaximal {B : Type*} [CommRing B]
    (m : Ideal B) [hm : m.IsMaximal] :
    ((m.map (Ideal.Quotient.mk m)).height) = 0 := by
  have hbot : m.map (Ideal.Quotient.mk m) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  rw [hbot]
  have hDom : IsDomain (B ⧸ m) := Ideal.Quotient.isDomain m
  have hPrimeBot : (⊥ : Ideal (B ⧸ m)).IsPrime := Ideal.isPrime_bot
  rw [(⟨⊥, hPrimeBot⟩ : PrimeSpectrum (B ⧸ m)).height_eq_orderHeight]
  rw [Order.height_eq_zero]
  intro q _
  exact bot_le
theorem ringKrullDim_adicCompletion_eq (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A := by
  let B := AdicCompletion (maximalIdeal A) A
  have hNoethB : IsNoetherianRing B := adicCompletion_isNoetherianRing A (maximalIdeal A)
  have hOver : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have hHeight := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal A) (maximalIdeal B)
  have hMapEq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
    (AdicCompletion.maximalIdeal_eq_map (R := A)).symm
  rw [hMapEq, bot_height_eq_zero_of_isMaximal (maximalIdeal B), add_zero] at hHeight
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A), hHeight]
end QuotientAndKrull
end SerreCompletionDim
theorem OMA_SerreEqChar.h1_proof : OMA_SerreEqChar.H1 := by
  intro R _ _ _
  refine ⟨SerreCompletionDim.adicCompletion_isNoetherianRing R (IsLocalRing.maximalIdeal R), ?_⟩
  intro I
  by_cases hI : I = ⊤
  · subst hI
    rw [Ideal.map_top]
    have hSub1 : Subsingleton (AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
        (⊤ : Ideal (AdicCompletion (IsLocalRing.maximalIdeal R) R))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have hSub2 : Subsingleton (R ⧸ (⊤ : Ideal R)) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · have hNontriv : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    have hLocalQ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨e⟩ := SerreCompletionDim.adicCompletion_quotient_equiv R I hI
    rw [ringKrullDim_eq_of_ringEquiv e, SerreCompletionDim.ringKrullDim_adicCompletion_eq (R ⧸ I)]
end
section
namespace CohenDimension
open IsLocalRing
theorem one_variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  let P := PowerSeries R
  let c : P →+* R := PowerSeries.constantCoeff
  have ker : Ideal.span ({PowerSeries.X} : Set P) = RingHom.ker c := by
    ext f
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,RingHom.mem_ker]
  have onto : Function.Surjective c := fun z => ⟨PowerSeries.C z,rfl⟩
  have eq : (P ⧸ Ideal.span ({PowerSeries.X} : Set P)) ≃+* R :=
    (Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto)
  have hx : PowerSeries.X ∈ maximalIdeal P := by
    change ¬ IsUnit (PowerSeries.X : PowerSeries R)
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (R := P) (x := PowerSeries.X) MvPowerSeries.X_mem_nonzeroDivisors hx
  rw [ringKrullDim_eq_of_ringEquiv eq] at h
  exact h.symm
theorem power_series_dimension (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv,one_variable,ih]
    simp
theorem bijective_of_dim {K S : Type*} [Field K] [CommRing S] (n : ℕ)
    (f : MvPowerSeries (Fin n) K →+* S) (hf : Function.Surjective f)
    (dimS : ringKrullDim S=n) : Function.Bijective f := by
  refine ⟨?_,hf⟩
  apply (RingHom.injective_iff_ker_eq_bot f).2
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  by_contra ne
  have a := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero ne) hx
  rw [dimS,power_series_dimension] at a
  exact (show ¬ ((n:WithBot ℕ∞)+1 ≤ n) by exact_mod_cast (Nat.not_succ_le_self n)) a
end CohenDimension
namespace CohenExtend
theorem transition {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m≤n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have cast (j : ℕ) : I^j • (⊤ : Ideal R) ≤ I^j := by simp [smul_eq_mul]
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (cast n),← AdicCompletion.factor_eval_eq_evalₐ I x (cast m)]
  have pr : AdicCompletion.transitionMap I R h ((AdicCompletion.eval I R n) x)=(AdicCompletion.eval I R m) x :=
    AdicCompletion.transitionMap_comp_eval_apply I R h x
  rw [← pr]
  generalize AdicCompletion.eval I R n x = z
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl
theorem extend {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    [IsAdicComplete J S] (f : R →+* S) (incl : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* S, ∀ r, g (AdicCompletion.of I R r)=f r := by
  have inclP (n : ℕ) : I^n ≤ (J^n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    gcongr
  let q n := Ideal.quotientMap (J^n) f (inclP n)
  let stage n := (q n).comp (AdicCompletion.evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m≤n) : (Ideal.Quotient.factorPow J h).comp (stage n)=stage m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J h (q n (AdicCompletion.evalₐ I n x))=q m (AdicCompletion.evalₐ I m x)
    rw [← transition I h x]
    generalize AdicCompletion.evalₐ I n x = z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let g := IsAdicComplete.liftRingHom J stage @compat
  have eq : (fun r => g (AdicCompletion.of I R r))=fun r => f r := by
    apply IsHausdorff.funext' J
    intro n r
    rw [IsAdicComplete.mk_liftRingHom J stage @compat]
    change q n (AdicCompletion.evalₐ I n (AdicCompletion.of I R r))=_
    rw [AdicCompletion.evalₐ_of]
    rfl
  exact ⟨g,congrFun eq⟩
end CohenExtend
namespace CohenPresentation
theorem series_map {K S : Type*} [Field K] [CommRing S] (J : Ideal S) [IsAdicComplete J S]
    (s : K →+* S) (res : Function.Surjective ((Ideal.Quotient.mk J).comp s))
    {n : ℕ} (x : Fin n → S) (span : Ideal.span (Set.range x)=J) :
    ∃ F : MvPowerSeries (Fin n) K →+* S, Function.Surjective F := by
  classical
  let P := MvPolynomial (Fin n) K
  let I : Ideal P := MvPolynomial.idealOfVars (Fin n) K
  let f : P →+* S := MvPolynomial.eval₂Hom s x
  have px (i:Fin n) : f (MvPolynomial.X i)=x i := MvPolynomial.eval₂Hom_X' s x i
  have pc (a:K) : f (MvPolynomial.C a)=s a := MvPolynomial.eval₂Hom_C s x a
  have sub : I.map f = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map f=J
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,px] using span
  obtain ⟨g,hg⟩ := CohenExtend.extend I J f sub.le
  let F : MvPowerSeries (Fin n) K →+* S := g.comp (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) K).toRingHom
  have pol (p:P) : F (p : MvPowerSeries (Fin n) K)=f p := by
    change g (MvPowerSeries.toAdicCompletion _ _ (p : MvPowerSeries (Fin n) K))=f p
    rw [MvPowerSeries.toAdicCompletion_coe]
    exact hg p
  have vars (i:Fin n) : F (MvPowerSeries.X i)=x i := by simpa only [MvPolynomial.coe_X,px] using pol (MvPolynomial.X i)
  have coeff (a:K) : F (MvPowerSeries.C a)=s a := by simpa only [MvPolynomial.coe_C,pc] using pol (MvPolynomial.C a)
  let V := Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K))
  have image : V.map F=J := by
    dsimp only [V]
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,vars] using span
  have : IsHausdorff (V.map F) S := image ▸ (inferInstance : IsHausdorff J S)
  refine ⟨F,surjective_of_mk_map_comp_surjective (I:=V) F ?_⟩
  rw [image]
  intro y
  obtain ⟨a,ha⟩ := res y
  exact ⟨MvPowerSeries.C a, by simpa only [RingHom.comp_apply,coeff] using ha⟩
theorem from_coefficients (S : Type) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (K : Type) [Field K]
    (s : K →+* S) (surj : Function.Surjective ((IsLocalRing.residue S).comp s)) :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) K ≃+* S) := by
  classical
  let m := IsLocalRing.maximalIdeal S
  obtain ⟨b,hcard,hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (p:=m) m.fg_of_isNoetherianRing
  let e : b ≃ Fin b.card := b.equivFin
  let x (i : Fin b.card) : S := (e.symm i).val
  have range_eq : Set.range x = (b:Set S) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hy
      exact ⟨e ⟨y,hy⟩, by simp [x]⟩
  have gen : Ideal.span (Set.range x)=m := range_eq ▸ hgen
  have dim : ringKrullDim S = b.card := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R:=S) |>.symm]
    exact_mod_cast hcard.symm
  obtain ⟨F,onto⟩ := series_map m s surj x gen
  exact ⟨b.card,⟨RingEquiv.ofBijective F (CohenDimension.bijective_of_dim b.card F onto dim)⟩⟩
end CohenPresentation
namespace CohenFields
open IsLocalRing
theorem characteristic_zero_smooth (k L : Type*) [Field k] [Field L] [Algebra k L] [CharZero k] :
    Algebra.FormallySmooth k L := by
  obtain ⟨t,basis⟩ := exists_isTranscendenceBasis k L
  let E := IntermediateField.adjoin k (Set.range ((↑) : t → L))
  have : Algebra.IsAlgebraic E L := basis.isAlgebraic_field
  have : Algebra.IsSeparable E L := inferInstance
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable basis.1
theorem section_of_smooth (S : Type) [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ s : ResidueField S →+* S, Function.Surjective ((residue S).comp s) := by
  let m := maximalIdeal S
  let f : ResidueField S →ₐ[k] S ⧸ m := AlgHom.id k _
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom,fun x => ⟨x,?_⟩⟩
  exact DFunLike.congr_fun hg x
end CohenFields
namespace CohenSmoothCases
open IsLocalRing
theorem smooth_case (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  obtain ⟨s,hs⟩ := CohenFields.section_of_smooth S k
  exact CohenPresentation.from_coefficients S (ResidueField S) s hs
theorem characteristic_zero (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [CharZero k] [Algebra k S] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  have := CohenFields.characteristic_zero_smooth k (ResidueField S)
  exact smooth_case S k
end CohenSmoothCases
namespace CohenFrobenius
variable {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K] [CharP B p] [CharP K p]
theorem base_lift (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ σ : K →+* B, (∀ b, σ (π b)=b^p) ∧ ∀ k, π (σ k)=k^p := by
  have hk : RingHom.ker π ≤ RingHom.ker (frobenius B p) := fun b hb => kill b hb
  let a := Ideal.Quotient.lift (RingHom.ker π) (frobenius B p) hk
  let σ := a.comp (RingHom.quotientKerEquivOfSurjective onto).symm.toRingHom
  have power (b:B) : σ (π b)=b^p := by
    change a ((RingHom.quotientKerEquivOfSurjective onto).symm (π b)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨σ,power,?_⟩
  intro k
  obtain ⟨b,rfl⟩ := onto k
  rw [power,map_pow]
theorem maximum_range (π : B →+* K) (σ : K →+* B) (back : ∀ k, π (σ k)=k^p) :
    ∃ E : Subring B, σ.range ≤ E ∧ Set.InjOn π E ∧
      ∀ D : Subring B, E ≤ D → Set.InjOn π D → D ≤ E := by
  classical
  let family := {D : Subring B | Set.InjOn π D}
  have good : σ.range ∈ family := by
    rintro u ⟨a,rfl⟩ v ⟨b,rfl⟩ eq
    rw [back,back] at eq
    exact congrArg σ ((frobenius_inj K p) eq)
  have chain_bound (c : Set (Subring B)) (hc : c ⊆ family) (chain : IsChain (· ≤ ·) c)
      (y : Subring B) (hy : y ∈ c) : ∃ U ∈ family, ∀ z ∈ c, z ≤ U := by
    refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
    intro u hu v hv eq
    obtain ⟨D,hD,huD⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hu
    obtain ⟨F,hF,hvF⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hv
    obtain ⟨G,hG,DG,FG⟩ := chain.directedOn D hD F hF
    exact (hc hG) (DG huD) (FG hvF) eq
  obtain ⟨E,hbase,maximal⟩ := zorn_le_nonempty₀ family chain_bound σ.range good
  exact ⟨E,hbase,maximal.1,fun D hD hi => maximal.2 hi hD⟩
theorem subring_field (π : B →+* K) (σ : K →+* B) (power : ∀ b, σ (π b)=b^p)
    (E : Subring B) (base : σ.range ≤ E) (inj : Set.InjOn π E) : IsField E := by
  have : Nontrivial B := π.domain_nontrivial
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  have nonzero : π a.val ≠ 0 := by
    intro h
    apply ha
    exact Subtype.ext (inj a.property E.zero_mem (h.trans π.map_zero.symm))
  let inv : E := ⟨σ (π a.val)⁻¹,base ⟨_,rfl⟩⟩
  refine ⟨a^(p-1)*inv,?_⟩
  apply Subtype.ext
  change a.val*(a.val^(p-1)*σ (π a.val)⁻¹) = 1
  have hp := (Fact.out : p.Prime).one_le
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hp,← power,← map_mul,mul_inv_cancel₀ nonzero,map_one]
end CohenFrobenius
namespace CohenAdjoin
open Polynomial
theorem section_char_p {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K]
    [CharP B p] [CharP K p] (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ s : K →+* B, ∀ x, π (s x)=x := by
  classical
  obtain ⟨σ,power,back⟩ := CohenFrobenius.base_lift π onto kill
  obtain ⟨E,base,inj,maximal⟩ := CohenFrobenius.maximum_range π σ back
  letI := (CohenFrobenius.subring_field π σ power E base inj).toField
  let h : E →+* K := π.comp E.subtype
  have ontoE : Function.Surjective h := by
    intro x
    by_contra! missing
    obtain ⟨b,hb⟩ := onto x
    let c : E := ⟨σ x, base ⟨_,rfl⟩⟩
    let P : E[X] := X^p - C c
    have irreducible : Irreducible P := by
      apply (X_pow_sub_C_irreducible_iff_of_prime (Fact.out : p.Prime)).2
      intro y hy
      have he := congrArg h hy
      rw [map_pow] at he
      have hc : h c=x^p := back x
      rw [hc] at he
      exact missing y ((frobenius_inj K p) he)
    have : Fact (Irreducible P) := ⟨irreducible⟩
    have rootValue : P.eval₂ E.subtype b = 0 := by
      change (X^p-C c).eval₂ E.subtype b=0
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      change b^p=σ x
      rw [← hb,power]
    let e : AdjoinRoot P →+* B := AdjoinRoot.lift E.subtype b rootValue
    have contains : E ≤ e.range := by
      intro a ha
      refine ⟨AdjoinRoot.of P ⟨a,ha⟩,?_⟩
      exact AdjoinRoot.lift_of (i:=E.subtype) (x:=⟨a,ha⟩) rootValue
    have faithful : Set.InjOn π e.range := by
      rintro a ⟨u,rfl⟩ d ⟨v,rfl⟩ eq
      exact congrArg e ((π.comp e).injective eq)
    have belongs : b ∈ E := maximal e.range contains faithful ⟨AdjoinRoot.root P,AdjoinRoot.lift_root rootValue⟩
    exact missing ⟨b,belongs⟩ hb
  let iso := RingEquiv.ofBijective h ⟨h.injective,ontoE⟩
  exact ⟨E.subtype.comp iso.symm.toRingHom,fun x => iso.apply_symm_apply x⟩
end CohenAdjoin
namespace CohenPositive
theorem formally_smooth (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :
    Algebra.FormallySmooth (ZMod p) K := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I square f
  rcases subsingleton_or_nontrivial B with trivial | nontrivial
  · let g : K →ₐ[ZMod p] B :=
      { toFun := fun _ => 0
        map_zero' := rfl
        map_one' := Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨g,AlgHom.ext fun _ => ?_⟩
    exact Subsingleton.elim _ _
  have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
  let left := (Ideal.Quotient.mk I).comp (RingHom.fst B K)
  let right := f.toRingHom.comp (RingHom.snd B K)
  let A := left.eqLocus right
  have : CharP (B × K) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (B × K)).injective p
  have : CharP A p := A.subtype.charP Subtype.val_injective p
  let π : A →+* K := (RingHom.snd B K).comp A.subtype
  have relation (v:A) : Ideal.Quotient.mk I v.val.1=f v.val.2 := v.property
  have onto : Function.Surjective π := by
    intro k
    obtain ⟨b,h⟩ := Ideal.Quotient.mk_surjective (f k)
    exact ⟨⟨(b,k),h⟩,rfl⟩
  have kill (v:A) (hv : π v=0) : v^p=0 := by
    have second : v.val.2=0 := hv
    have ideal : v.val.1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [relation,second,map_zero]
    have powered : v.val.1^p ∈ I^p := Ideal.pow_mem_pow ideal p
    have reduced := (Ideal.pow_le_pow_right (I:=I) (Fact.out : p.Prime).two_le) powered
    rw [square] at reduced
    apply Subtype.ext
    apply Prod.ext
    · exact reduced
    · change v.val.2^p=0
      rw [second,zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨s,section_eq⟩ := CohenAdjoin.section_char_p π onto kill
  let gR : K →+* B := (RingHom.fst B K).comp (A.subtype.comp s)
  have coefficients : gR.comp (algebraMap (ZMod p) K)=algebraMap (ZMod p) B := Subsingleton.elim _ _
  let g : K →ₐ[ZMod p] B := { gR with commutes' := DFunLike.congr_fun coefficients }
  refine ⟨g,AlgHom.ext fun z => ?_⟩
  change Ideal.Quotient.mk I (s z).val.1=f z
  rw [relation]
  exact congrArg f (section_eq z)
end CohenPositive
open IsLocalRing
theorem OMA_SerreEqChar.h3_proof : OMA_SerreEqChar.H3 := by
  intro S _ _ _ k _ _
  obtain ⟨p,char_k⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    letI : Algebra (ZMod p) S := ((algebraMap k S).comp (ZMod.castHom (dvd_refl p) k)).toAlgebra
    have := CohenPositive.formally_smooth p (ResidueField S)
    obtain ⟨n,e⟩ := CohenSmoothCases.smooth_case S (ZMod p)
    exact ⟨ResidueField S,inferInstance,n,e⟩
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨n,e⟩ := CohenSmoothCases.characteristic_zero S k
    exact ⟨ResidueField S,inferInstance,n,e⟩
end
namespace OMA_SerreEqChar
section
open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing
section
private lemma flat_baseChange_tor_iso
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (i : ℕ) :
    Nonempty
      ((R ⊗[A] (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀))) ≃ₗ[R]
        (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
          (ModuleCat.of R (R ⊗[A] N₀)))) := by
  let F : ModuleCat.{0} A ⥤ ModuleCat.{u} R := {
    obj := fun M => ModuleCat.of R (R ⊗[A] M)
    map := fun g => ModuleCat.ofHom (LinearMap.baseChange R g.hom)
    map_id := fun _ => by ext x; simp
    map_comp := fun _ _ => by ext x; simp
  }
  have hFAdd : F.Additive := {
    map_add := fun {X Y g₁ g₂} => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g₁.hom g₂.hom) x
  }
  have hFExact : ∀ (S : ShortComplex (ModuleCat.{0} A)), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact (R := A) (M := R) hS
  have hFLim : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  have hFColim : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.lTensor_surjective R ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  have hFHom : F.PreservesHomology := inferInstance
  have hFProj : F.PreservesProjectiveObjects := {
    projective_obj := fun {X} hX => by
      have : Module.Projective A X := (IsProjective.iff_projective (R := A) X).mpr hX
      have : Module.Projective R (R ⊗[A] X) := Module.Projective.tensorProduct
      exact (IsProjective.iff_projective (R := R) (F.obj X)).mp this
  }
  let L_A := (tensoringLeft (ModuleCat.{0} A)).obj (ModuleCat.of A M₀)
  let L_R := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⊗[A] M₀))
  let compEquiv : ∀ (Q : ModuleCat.{0} A),
      (L_A ⋙ F).obj Q ≃ₗ[R] (F ⋙ L_R).obj Q := fun Q =>
    ((AlgebraTensorModule.assoc A A R R M₀ Q).symm).trans
      ((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) Q).symm)
  let compIso : ∀ (Q : ModuleCat.{0} A), (L_A ⋙ F).obj Q ≅ (F ⋙ L_R).obj Q := fun Q =>
    { hom := ModuleCat.ofHom (X := (L_A ⋙ F).obj Q) (Y := (F ⋙ L_R).obj Q)
        (compEquiv Q).toLinearMap
      inv := ModuleCat.ofHom (X := (F ⋙ L_R).obj Q) (Y := (L_A ⋙ F).obj Q)
        (compEquiv Q).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).symm_apply_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).apply_symm_apply x }
  have hnat : ∀ {Q₁ Q₂ : ModuleCat.{0} A} (g : Q₁ ⟶ Q₂),
      CategoryStruct.comp ((L_A ⋙ F).map g) (compIso Q₂).hom =
        CategoryStruct.comp (compIso Q₁).hom ((F ⋙ L_R).map g) := by
    intro Q₁ Q₂ g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul r z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]
      | tmul m q =>
        change compEquiv Q₂ (r ⊗ₜ[A] (m ⊗ₜ[A] g q)) =
          (LinearMap.lTensor (R ⊗[A] M₀) (LinearMap.baseChange R g.hom))
            (compEquiv Q₁ (r ⊗ₜ[A] (m ⊗ₜ[A] q)))
        rfl
  let P : ProjectiveResolution (ModuleCat.of A N₀) := projectiveResolution (ModuleCat.of A N₀)
  let FP : ProjectiveResolution (F.obj (ModuleCat.of A N₀)) := F.mapProjectiveResolution P
  let iso1 : F.obj (((Tor (ModuleCat.{0} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀)) ≅
      F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj
        ((L_A.mapHomologicalComplex _).obj P.complex)) :=
    F.mapIso (P.isoLeftDerivedObj L_A i)
  let K := (L_A.mapHomologicalComplex _).obj P.complex
  let iso2 : F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{0} A) _ i).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) :=
    ((K.sc i).mapHomologyIso F).symm
  let cpxIso : (F.mapHomologicalComplex _).obj K ≅
      (L_R.mapHomologicalComplex _).obj FP.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => compIso (P.complex.X n))
      (fun i j _ => (hnat (P.complex.d i j)).symm)
  let iso3 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).mapIso cpxIso
  let iso4 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
        (ModuleCat.of R (R ⊗[A] N₀)) :=
    (FP.isoLeftDerivedObj L_R i).symm
  exact ⟨(iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4).toLinearEquiv⟩
private lemma interMult_congr
    {R : Type u} [CommRing R]
    {M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (eM : M₁ ≃ₗ[R] M₂) (eN : N₁ ≃ₗ[R] N₂) :
    Module.intersectionMultiplicity R M₁ N₁ = Module.intersectionMultiplicity R M₂ N₂ := by
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  let iso : ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₁)).obj (ModuleCat.of R N₁) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).obj (ModuleCat.of R N₂) :=
    (((Tor (ModuleCat.{u} R) i).mapIso eM.toModuleIso).app _) ≪≫
      (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M₂)).mapIso eN.toModuleIso)
  exact congrArg ENat.toNat iso.toLinearEquiv.length_eq
private lemma flat_baseChange_interMult
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  rw [← interMult_congr eM eN]
  unfold Module.intersectionMultiplicity
  congr 1
  ext i
  congr 2
  obtain ⟨eTor⟩ := flat_baseChange_tor_iso A R M₀ N₀ i
  rw [← eTor.length_eq, IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]
private lemma flat_baseChange_isFiniteLength_tensor_iff
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    IsFiniteLength R (M ⊗[R] N) ↔ IsFiniteLength A (M₀ ⊗[A] N₀) := by
  let e : R ⊗[A] (M₀ ⊗[A] N₀) ≃ₗ[R] M ⊗[R] N :=
    ((AlgebraTensorModule.assoc A A R R M₀ N₀).symm).trans
      (((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) N₀).symm).trans
        (AlgebraTensorModule.congr eM eN))
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← e.length_eq,
    IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]
private lemma annihilator_baseChange
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ : Type) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀] :
    Module.annihilator R (R ⊗[A] M₀) = (Module.annihilator A M₀).map (algebraMap A R) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := ‹Module.Finite A M₀›
    let φ : A →ₗ[A] (s → M₀) := {
      toFun := fun a i => a • (i : M₀)
      map_add' := fun a b => by ext i; exact add_smul a b (i : M₀)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : M₀)
    }
    have hker : LinearMap.ker φ = Module.annihilator A M₀ := by
      ext a
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h m
        have hm : m ∈ Submodule.span A (s : Set M₀) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx; exact h ⟨x, hx⟩
        · exact smul_zero a
        · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
        · intro c x _ hx; rw [smul_comm, hx, smul_zero]
      · intro h i; exact h (i : M₀)
    have hexact : Function.Exact (Module.annihilator A M₀).subtype φ := by
      rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
    have hflat := Module.Flat.lTensor_exact (R := A) (M := R) hexact
    intro r hr
    rw [Module.mem_annihilator] at hr
    have hzero : (LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)) = 0 := by
      have hdecomp : ∀ w : R ⊗[A] (s → M₀),
          w = ∑ i : s, (LinearMap.lTensor R (LinearMap.single A (fun _ : s => M₀) i))
            ((LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i)) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ =>
          conv_lhs => rw [hw₁, hw₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp
        | tmul r' v =>
          have hv : v = ∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i) := by
            ext j; simp [LinearMap.single_apply, Finset.sum_apply]
          calc r' ⊗ₜ[A] v = r' ⊗ₜ[A] (∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [← hv]
            _ = ∑ i : s, r' ⊗ₜ[A] (LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [TensorProduct.tmul_sum]
            _ = _ := by rfl
      rw [hdecomp ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)))]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcomp : (LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i))
          ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A))) = r ⊗ₜ[A] (i : M₀) := by
        simp [φ]
      rw [hcomp]
      have h2 := hr (1 ⊗ₜ[A] (i : M₀))
      have h3 : r ⊗ₜ[A] (i : M₀) = 0 := by
        simpa [TensorProduct.smul_tmul', mul_one] using h2
      rw [h3, map_zero]
    obtain ⟨z, hz⟩ := (hflat (r ⊗ₜ[A] (1 : A))).mp hzero
    have hrid := congrArg (Algebra.TensorProduct.rid A R R) hz
    have hlhs : Algebra.TensorProduct.rid A R R (r ⊗ₜ[A] (1 : A)) = r := by simp
    rw [hlhs] at hrid
    rw [← hrid]
    clear hz hzero hrid hr
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hz₁ hz₂
    | tmul r' a =>
      have hval : Algebra.TensorProduct.rid A R R
          ((LinearMap.lTensor R (Module.annihilator A M₀).subtype) (r' ⊗ₜ[A] a)) =
          r' * algebraMap A R a.1 := by
        simp [Algebra.smul_def, mul_comm]
      rw [hval]
      exact Ideal.mul_mem_left _ r' (Ideal.mem_map_of_mem _ a.2)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul r m =>
      change (algebraMap A R a * r) ⊗ₜ[A] m = 0
      rw [← Algebra.smul_def, TensorProduct.smul_tmul,
        Module.mem_annihilator.mp ha m, TensorProduct.tmul_zero]
private lemma supportDim_le_of_flat_local
    (A : Type) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (M₀ : Type) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) :
    Module.supportDim A M₀ ≤ Module.supportDim R M := by
  by_cases hsub : Subsingleton M₀
  · rw [Module.supportDim_eq_bot_of_subsingleton]
    exact bot_le
  have hnt₀ : Nontrivial M₀ := not_subsingleton_iff_nontrivial.mp hsub
  have hff : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (TensorProduct.mk A R M₀ 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective M₀
  have hntM : Nontrivial M := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M₀
    exact ⟨⟨eM (1 ⊗ₜ[A] x), eM (1 ⊗ₜ[A] y), fun h => hxy (hinj (eM.injective h))⟩⟩
  have _ : Nonempty (Module.support A M₀) := (Module.nonempty_support_of_nontrivial (R := A) (M := M₀)).to_subtype
  have _ : Nonempty (Module.support R M) := (Module.nonempty_support_of_nontrivial (R := R) (M := M)).to_subtype
  simp only [Module.supportDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  apply iSup_le
  intro l
  let l' : LTSeries (PrimeSpectrum A) := l.map Subtype.val (fun _ _ h => h)
  obtain ⟨Q, hQp, hQlo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := R) l'.last.asIdeal
  obtain ⟨L, hLlen, _, hLmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l' Q
  have hLmem : ∀ k : Fin (L.length + 1), L k ∈ Module.support R M := by
    intro k
    rw [Module.mem_support_iff_of_finite]
    have hannM : Module.annihilator R M = (Module.annihilator A M₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R M₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    rw [hannM, Ideal.map_le_iff_le_comap]
    have hl'len : l'.length = l.length := rfl
    have hk_lt : k.1 < l'.length + 1 := by omega
    have hk_l : k.1 < l.length + 1 := by omega
    have hidx : k.1 < L.toList.length := by rw [RelSeries.length_toList]; exact k.2
    have hidx' : k.1 < l'.toList.length := by rw [RelSeries.length_toList]; exact hk_lt
    have hcomap : PrimeSpectrum.comap (algebraMap A R) (L k) = l' ⟨k.1, hk_lt⟩ := by
      have h1 : (List.map (PrimeSpectrum.comap (algebraMap A R)) L.toList)[k.1]'(by simpa using hidx) =
          l'.toList[k.1]'hidx' := by simp [hLmap]
      rw [List.getElem_map] at h1
      simpa [RelSeries.toList_getElem] using h1
    have hsupp := (l ⟨k.1, hk_l⟩).2
    rw [Module.mem_support_iff_of_finite] at hsupp
    have heq : (L k).asIdeal.comap (algebraMap A R) = (l ⟨k.1, hk_l⟩).1.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hcomap
    rw [heq]
    exact hsupp
  let L' : LTSeries (Module.support R M) := {
    length := L.length
    toFun := fun k => ⟨L k, hLmem k⟩
    step := fun i => L.step i
  }
  have hlen : L'.length = l.length := hLlen
  calc (l.length : ℕ∞) = (L'.length : ℕ∞) := by rw [hlen]
    _ ≤ ⨆ p : LTSeries (Module.support R M), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (Module.support R M) => (p.length : ℕ∞)) L'
private lemma exists_ltSeries_of_krullDim_eq_nat
    {α : Type*} [Preorder α] {n : ℕ} (h : Order.krullDim α = n) :
    ∃ p : LTSeries α, p.length = n :=
  SerrePositivity.exists_ltSeries_of_krullDim_eq_natCast h
private lemma countable_subring_closure {R : Type u} [CommRing R] {s : Set R} (hs : s.Countable) :
    (Subring.closure s : Set R).Countable := by
  let step : Set R → Set R := fun t =>
    t ∪ ((fun p : R × R => p.1 + p.2) '' (t ×ˢ t)) ∪
      ((fun p : R × R => p.1 * p.2) '' (t ×ˢ t)) ∪
      ((fun x : R => -x) '' t)
  let L : ℕ → Set R := Nat.rec (s ∪ {0, 1}) (fun _ t => step t)
  have hL_count : ∀ n, (L n).Countable := by
    intro n
    induction n with
    | zero => exact hs.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih =>
      exact ((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union (ih.image _)
  have hL_step : ∀ n, L n ⊆ L (n + 1) := fun n x hx => Or.inl (Or.inl (Or.inl hx))
  have hL_mono : Monotone L := monotone_nat_of_le_succ hL_step
  let U : Set R := ⋃ n : ℕ, L n
  let B : Subring R := {
    carrier := U
    zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
    one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
    add_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    mul_mem' := fun {a b} ha hb => by
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
      exact ⟨(a, b), ⟨hL_mono (le_max_left m n) hm, hL_mono (le_max_right m n) hn⟩, rfl⟩
    neg_mem' := fun {a} ha => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩
  }
  have hsub : (Subring.closure s : Set R) ⊆ U := by
    change Subring.closure s ≤ B
    rw [Subring.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  exact (Set.countable_iUnion hL_count).mono hsub
private lemma baseChange_quotient_span_equiv
    (A : Type) [CommRing A] (R : Type u) [CommRing R] [Algebra A R]
    (a b : ℕ) (rows₀ : Fin b → (Fin a → A)) :
    Nonempty
      ((R ⊗[A] ((Fin a → A) ⧸ Submodule.span A (Set.range rows₀))) ≃ₗ[R]
        ((Fin a → R) ⧸ Submodule.span R
          (Set.range (fun i : Fin b => fun j : Fin a => algebraMap A R (rows₀ i j))))) := by
  let K₀ : Submodule A (Fin a → A) := Submodule.span A (Set.range rows₀)
  let rowsR : Fin b → (Fin a → R) := fun i j => algebraMap A R (rows₀ i j)
  let KR : Submodule R (Fin a → R) := Submodule.span R (Set.range rowsR)
  let eFin : R ⊗[A] (Fin a → A) ≃ₗ[R] (Fin a → R) :=
    TensorProduct.piScalarRight A R R (Fin a)
  have heFin_tmul : ∀ (r : R) (v : Fin a → A) (j : Fin a),
      eFin (r ⊗ₜ[A] v) j = r * algebraMap A R (v j) := by
    intro r v j
    simp [eFin, Algebra.smul_def, mul_comm]
  let fwdBilin : R →ₗ[R] ((Fin a → A) ⧸ K₀) →ₗ[A] ((Fin a → R) ⧸ KR) := {
    toFun := fun r =>
      K₀.liftQ
        { toFun := fun v => Submodule.Quotient.mk (fun j => r * algebraMap A R (v j))
          map_add' := fun v w => by
            rw [← Submodule.Quotient.mk_add]
            congr 1; ext j; simp [mul_add]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            conv_rhs => rw [← algebraMap_smul R c, ← Submodule.Quotient.mk_smul]
            congr 1; ext j
            simp only [Pi.smul_apply, smul_eq_mul, map_mul]
            ring }
        (by
          intro v hv
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨i, rfl⟩
            have h1 : (fun j => r * algebraMap A R (rows₀ i j)) = r • rowsR i := by
              ext j; rfl
            rw [h1]
            exact Submodule.smul_mem KR r (Submodule.subset_span ⟨i, rfl⟩)
          · have h0 : (fun j : Fin a => r * algebraMap A R ((0 : Fin a → A) j)) = 0 := by
              ext j; simp
            rw [h0]; exact KR.zero_mem
          · intro x y _ _ hx hy
            have hadd : (fun j => r * algebraMap A R ((x + y) j)) =
                (fun j => r * algebraMap A R (x j)) + (fun j => r * algebraMap A R (y j)) := by
              ext j; simp [mul_add]
            rw [hadd]; exact KR.add_mem hx hy
          · intro c x _ hx
            have hsm : (fun j => r * algebraMap A R ((c • x) j)) =
                (algebraMap A R c) • (fun j => r * algebraMap A R (x j)) := by
              ext j; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
            rw [hsm]; exact KR.smul_mem _ hx)
    map_add' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ + r₂) * algebraMap A R (v j)) =
          Submodule.Quotient.mk (p := KR) (fun j => r₁ * algebraMap A R (v j)) +
            Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext j; simp only [Pi.add_apply]; ring
    map_smul' := fun r₁ r₂ => by
      apply LinearMap.ext
      intro v
      induction v using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [RingHom.id_apply, smul_eq_mul]
        change Submodule.Quotient.mk (p := KR) (fun j => (r₁ * r₂) * algebraMap A R (v j)) =
          r₁ • Submodule.Quotient.mk (p := KR) (fun j => r₂ * algebraMap A R (v j))
        rw [← Submodule.Quotient.mk_smul]
        congr 1; ext j; simp [mul_assoc]
  }
  let fwd : R ⊗[A] ((Fin a → A) ⧸ K₀) →ₗ[R] ((Fin a → R) ⧸ KR) :=
    AlgebraTensorModule.lift fwdBilin
  let bwd0 : (Fin a → R) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) :=
    (LinearMap.baseChange R K₀.mkQ).comp eFin.symm.toLinearMap
  have hbwd_ker : KR ≤ LinearMap.ker bwd0 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hpre : eFin (1 ⊗ₜ[A] rows₀ i) = rowsR i := by
      ext j; rw [heFin_tmul, one_mul]
    rw [← hpre]
    change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (1 ⊗ₜ[A] rows₀ i))) = 0
    rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
    have hzero : K₀.mkQ (rows₀ i) = 0 :=
      (Submodule.Quotient.mk_eq_zero K₀).mpr (Submodule.subset_span ⟨i, rfl⟩)
    rw [hzero, TensorProduct.tmul_zero]
  let bwd : ((Fin a → R) ⧸ KR) →ₗ[R] R ⊗[A] ((Fin a → A) ⧸ K₀) := KR.liftQ bwd0 hbwd_ker
  have hleft : ∀ x, bwd (fwd x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    | tmul r u =>
      induction u using Submodule.Quotient.induction_on with
      | _ v =>
        change bwd0 (fun j => r * algebraMap A R (v j)) = r ⊗ₜ[A] Submodule.Quotient.mk v
        have hpre : eFin (r ⊗ₜ[A] v) = fun j => r * algebraMap A R (v j) := by
          ext j; exact heFin_tmul r v j
        rw [← hpre]
        change (LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        rfl
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ w =>
      have hw : w = eFin (eFin.symm w) := (eFin.apply_symm_apply w).symm
      rw [hw]
      generalize eFin.symm w = z
      induction z using TensorProduct.induction_on with
      | zero => simp [bwd, bwd0]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, Submodule.Quotient.mk_add, map_add, map_add, hz₁, hz₂]
      | tmul r v =>
        change fwd (bwd0 (eFin (r ⊗ₜ[A] v))) = Submodule.Quotient.mk (eFin (r ⊗ₜ[A] v))
        change fwd ((LinearMap.baseChange R K₀.mkQ) (eFin.symm (eFin (r ⊗ₜ[A] v)))) = _
        rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
        have h1 : fwd (r ⊗ₜ[A] K₀.mkQ v) =
            Submodule.Quotient.mk (fun j => r * algebraMap A R (v j)) := rfl
        rw [h1]
        congr 1; ext j; exact (heFin_tmul r v j).symm
  exact ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)⟩
private lemma exists_countable_flat_subring
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (S₀ : Set R) (hS₀_count : S₀.Countable) :
    ∃ (R₀ : Subring R), Countable R₀ ∧ S₀ ⊆ (R₀ : Set R) ∧
      IsLocalHom (algebraMap R₀ R) ∧ IsLocalRing R₀ ∧
      Module.Flat R₀ R ∧ IsNoetherianRing R₀ := by
  classical
  let syzGen : ∀ (n : ℕ) (f : Fin n → R), Finset (Fin n → R) := fun n f =>
    let φ : (Fin n → R) →ₗ[R] R := {
      toFun := fun v => ∑ i : Fin n, f i * v i
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    }
    (IsNoetherian.noetherian (LinearMap.ker φ)).choose
  have hsyzGen : ∀ (n : ℕ) (f : Fin n → R),
      Submodule.span R (syzGen n f : Set (Fin n → R)) =
      LinearMap.ker ({
        toFun := fun v : Fin n → R => ∑ i : Fin n, f i * v i
        map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      } : (Fin n → R) →ₗ[R] R) := fun n f =>
    (IsNoetherian.noetherian _).choose_spec
  let stepSet : Subring R → Set R := fun B =>
    (B : Set R) ∪
    Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R)) ∪
    ⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
      Set.range (v.1 : Fin q.1 → R)
  have hstep_count : ∀ B : Subring R, (B : Set R).Countable → (stepSet B).Countable := by
    intro B hB
    have _ : Countable B := hB.to_subtype
    have h1 : (Set.range (fun u : { b : B // IsUnit (b : R) } => ((u.2.unit⁻¹ : Rˣ) : R))).Countable :=
      Set.countable_range _
    have h2 : (⋃ (q : Σ n : ℕ, Fin n → B), ⋃ (v : syzGen q.1 (fun i => (q.2 i : R))),
        Set.range (v.1 : Fin q.1 → R)).Countable := by
      refine Set.countable_iUnion fun q => ?_
      refine Set.countable_iUnion fun v => ?_
      exact Set.countable_range _
    exact (hB.union h1).union h2
  let T : ℕ → Subring R := Nat.rec (Subring.closure S₀) (fun _ B => Subring.closure (stepSet B))
  have hT_count : ∀ k, (SetLike.coe (T k)).Countable := by
    intro k
    induction k with
    | zero => exact countable_subring_closure hS₀_count
    | succ k ih => exact countable_subring_closure (hstep_count (T k) ih)
  have hT_step : ∀ k, T k ≤ T (k + 1) := by
    intro k x hx
    exact Subring.subset_closure (Or.inl (Or.inl (show x ∈ SetLike.coe (T k) from hx)))
  have hT_mono : Monotone T := monotone_nat_of_le_succ hT_step
  let R₀ : Subring R := ⨆ k : ℕ, T k
  have hR₀_mem : ∀ x : R, x ∈ R₀ ↔ ∃ k : ℕ, x ∈ T k := fun x =>
    Subring.mem_iSup_of_directed hT_mono.directed_le
  have hR₀_count : (R₀ : Set R).Countable := by
    have heq : (R₀ : Set R) = ⋃ k : ℕ, SetLike.coe (T k) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, hR₀_mem]
    rw [heq]
    exact Set.countable_iUnion hT_count
  have hcnt : Countable R₀ := hR₀_count.to_subtype
  have hS₀_sub : S₀ ⊆ (R₀ : Set R) := fun x hx =>
    (hR₀_mem x).mpr ⟨0, Subring.subset_closure hx⟩
  have hlocalHom₀ : IsLocalHom (algebraMap R₀ R) := by
    constructor
    intro b hb
    obtain ⟨k, hk⟩ := (hR₀_mem b.1).mp b.2
    have hinv_mem : ((hb.unit⁻¹ : Rˣ) : R) ∈ T (k + 1) :=
      Subring.subset_closure (Or.inl (Or.inr ⟨⟨⟨b.1, hk⟩, hb⟩, rfl⟩))
    have hinvR₀ : ((hb.unit⁻¹ : Rˣ) : R) ∈ R₀ := (hR₀_mem _).mpr ⟨k + 1, hinv_mem⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨((hb.unit⁻¹ : Rˣ) : R), hinvR₀⟩, ?_⟩
    ext
    exact hb.unit.mul_inv
  have hloc₀ : IsLocalRing R₀ := (algebraMap R₀ R).domain_isLocalRing
  have hflat₀ : Module.Flat R₀ R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hex_k : ∃ k : ℕ, ∀ i : Fin l, (f i : R) ∈ T k := by
      have : ∀ i : Fin l, ∃ k : ℕ, (f i : R) ∈ T k := fun i => (hR₀_mem _).mp (f i).2
      choose fk hfk using this
      refine ⟨Finset.univ.sup fk, fun i => hT_mono (Finset.le_sup (Finset.mem_univ i)) (hfk i)⟩
    obtain ⟨k, hk⟩ := hex_k
    let f_k : Fin l → T k := fun i => ⟨(f i : R), hk i⟩
    let G := syzGen l (fun i => (f_k i : R))
    have hx_mem : x ∈ Submodule.span R (G : Set (Fin l → R)) := by
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker]
      exact hrel
    rw [Finsupp.mem_span_iff_linearCombination] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    let m : ℕ := G.card
    let eG : Fin m ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    have hmem_coord : ∀ (j : Fin m) (i : Fin l), (eG j).1 i ∈ R₀ := fun j i => by
      have h1 : (eG j).1 i ∈ T (k + 1) := by
        apply Subring.subset_closure
        right
        refine Set.mem_iUnion.mpr ⟨⟨l, f_k⟩, ?_⟩
        refine Set.mem_iUnion.mpr ⟨eG j, ?_⟩
        exact ⟨i, rfl⟩
      exact (hR₀_mem _).mpr ⟨k + 1, h1⟩
    refine ⟨m, fun i j => ⟨(eG j).1 i, hmem_coord j i⟩, fun j => c (eG j), ?_, ?_⟩
    · intro i
      have hci := congrFun hc.symm i
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hci
      · rw [hci]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ g : G, c g * g.1 i
            = ∑ j : Fin m, c (eG j) * (eG j).1 i := (Equiv.sum_comp eG (fun g : G => c g * g.1 i)).symm
          _ = ∑ j : Fin m, (⟨(eG j).1 i, hmem_coord j i⟩ : R₀) • c (eG j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              change c (eG j) * (eG j).1 i = (eG j).1 i * c (eG j)
              ring
      · intro _; exact zero_smul R _
    · intro j
      apply Subtype.ext
      have hkerj : (eG j).1 ∈ Submodule.span R (G : Set (Fin l → R)) :=
        Submodule.subset_span (eG j).2
      rw [hsyzGen l (fun i => (f_k i : R)), LinearMap.mem_ker] at hkerj
      simpa [f_k] using hkerj
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hnoeth₀ : IsNoetherianRing R₀ := by
    rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
    intro f
    let g : ℕ →o Submodule R R := {
      toFun := fun n => Ideal.map (algebraMap R₀ R) (f n)
      monotone' := fun _ _ h => Ideal.map_mono (f.monotone h)
    }
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) g
    refine ⟨N, fun n hn => ?_⟩
    exact Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R) (hN n hn)
  exact ⟨R₀, hcnt, hS₀_sub, hlocalHom₀, hloc₀, hflat₀, hnoeth₀⟩
private lemma descent_via_opaque_ring
    (A : Type) [CommRing A] [IsRegularLocalRing A]
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (hdimA_eq : ringKrullDim A = ringKrullDim R)
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hinjA : Function.Injective (algebraMap A R))
    (heqChar : ((ringChar (ResidueField R) : ℕ) : R) = 0)
    (hfin : IsFiniteLength R (M ⊗[R] N))
    (hdim : Module.supportDim R M + Module.supportDim R N = ringKrullDim R)
    (aM bM aN bN dM dN : ℕ)
    (rowsM₀ : Fin bM → (Fin aM → A)) (rowsN₀ : Fin bN → (Fin aN → A))
    (eM_pres : ((Fin aM → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)))) ≃ₗ[R] M)
    (eN_pres : ((Fin aN → R) ⧸ Submodule.span R
      (Set.range (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)))) ≃ₗ[R] N)
    (hdimM : Module.supportDim R M = (dM : WithBot ℕ∞))
    (hdimN : Module.supportDim R N = (dN : WithBot ℕ∞))
    (cM : LTSeries (Module.support R M)) (hcM_len : cM.length = dM)
    (cN : LTSeries (Module.support R N)) (hcN_len : cN.length = dN)
    (wM₀ : Fin dM → A)
    (hwM_mem : ∀ i : Fin dM, algebraMap A R (wM₀ i) ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal)
    (hwM_nmem : ∀ i : Fin dM, algebraMap A R (wM₀ i) ∉ (cM ⟨i.1, by omega⟩).1.asIdeal)
    (wN₀ : Fin dN → A)
    (hwN_mem : ∀ i : Fin dN, algebraMap A R (wN₀ i) ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal)
    (hwN_nmem : ∀ i : Fin dN, algebraMap A R (wN₀ i) ∉ (cN ⟨i.1, by omega⟩).1.asIdeal) :
    ∃ (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      ((ringChar (ResidueField A) : ℕ) : A) = 0 ∧
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  have hcharA : CharP (ResidueField A) (ringChar (ResidueField R)) :=
    (RingHom.charP_iff_charP (IsLocalRing.ResidueField.map (algebraMap A R))
      (ringChar (ResidueField R))).mpr inferInstance
  have hrcA : ringChar (ResidueField A) = ringChar (ResidueField R) :=
    ringChar.eq (ResidueField A) (ringChar (ResidueField R))
  have heqCharA : ((ringChar (ResidueField A) : ℕ) : A) = 0 := by
    apply hinjA
    rw [map_natCast, hrcA, heqChar, map_zero]
  let M₀ : Type := (Fin aM → A) ⧸ Submodule.span A (Set.range rowsM₀)
  let N₀ : Type := (Fin aN → A) ⧸ Submodule.span A (Set.range rowsN₀)
  obtain ⟨eM₀⟩ := baseChange_quotient_span_equiv A R aM bM rowsM₀
  obtain ⟨eN₀⟩ := baseChange_quotient_span_equiv A R aN bN rowsN₀
  let eM : R ⊗[A] M₀ ≃ₗ[R] M := eM₀.trans eM_pres
  let eN : R ⊗[A] N₀ ≃ₗ[R] N := eN₀.trans eN_pres
  have hdimM₀_ge : (dM : WithBot ℕ∞) ≤ Module.supportDim A M₀ := by
    have hannM : Module.annihilator R M = (Module.annihilator A M₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R M₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    have hmem : ∀ i : Fin (dM + 1),
        PrimeSpectrum.comap (algebraMap A R) (cM ⟨i.1, by omega⟩).1 ∈ Module.support A M₀ := by
      intro i
      rw [Module.mem_support_iff_of_finite]
      have hsup := (cM ⟨i.1, by omega⟩).2
      rw [Module.mem_support_iff_of_finite, hannM, Ideal.map_le_iff_le_comap] at hsup
      exact hsup
    let cM₀ : LTSeries (Module.support A M₀) := {
      length := dM
      toFun := fun i => ⟨PrimeSpectrum.comap (algebraMap A R) (cM ⟨i.1, by omega⟩).1, hmem i⟩
      step := fun i => by
        change (cM ⟨i.1, by omega⟩).1.asIdeal.comap (algebraMap A R) <
          (cM ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cM.monotone (by
          show (⟨i.1, _⟩ : Fin (cM.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have h1 : wM₀ i ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R) :=
          hwM_mem i
        rw [← heq] at h1
        exact hwM_nmem i h1
    }
    have _ : Nonempty (Module.support A M₀) := ⟨cM₀ 0⟩
    rw [Module.supportDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (Module.support A M₀) => (l.length : ℕ∞)) cM₀)
  have hdimN₀_ge : (dN : WithBot ℕ∞) ≤ Module.supportDim A N₀ := by
    have hannN : Module.annihilator R N = (Module.annihilator A N₀).map (algebraMap A R) := by
      rw [← annihilator_baseChange A R N₀]
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eN.injective; rw [map_smul, map_zero]; exact h (eN x)
      · intro h y; obtain ⟨x, rfl⟩ := eN.surjective y; rw [← map_smul, h x, map_zero]
    have hmem : ∀ i : Fin (dN + 1),
        PrimeSpectrum.comap (algebraMap A R) (cN ⟨i.1, by omega⟩).1 ∈ Module.support A N₀ := by
      intro i
      rw [Module.mem_support_iff_of_finite]
      have hsup := (cN ⟨i.1, by omega⟩).2
      rw [Module.mem_support_iff_of_finite, hannN, Ideal.map_le_iff_le_comap] at hsup
      exact hsup
    let cN₀ : LTSeries (Module.support A N₀) := {
      length := dN
      toFun := fun i => ⟨PrimeSpectrum.comap (algebraMap A R) (cN ⟨i.1, by omega⟩).1, hmem i⟩
      step := fun i => by
        change (cN ⟨i.1, by omega⟩).1.asIdeal.comap (algebraMap A R) <
          (cN ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cN.monotone (by
          show (⟨i.1, _⟩ : Fin (cN.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have h1 : wN₀ i ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal.comap (algebraMap A R) :=
          hwN_mem i
        rw [← heq] at h1
        exact hwN_nmem i h1
    }
    have _ : Nonempty (Module.support A N₀) := ⟨cN₀ 0⟩
    rw [Module.supportDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (Module.support A N₀) => (l.length : ℕ∞)) cN₀)
  have hdimM₀_eq : Module.supportDim A M₀ = Module.supportDim R M :=
    le_antisymm (supportDim_le_of_flat_local A R M₀ M eM) (hdimM ▸ hdimM₀_ge)
  have hdimN₀_eq : Module.supportDim A N₀ = Module.supportDim R N :=
    le_antisymm (supportDim_le_of_flat_local A R N₀ N eN) (hdimN ▸ hdimN₀_ge)
  have hfinA : IsFiniteLength A (M₀ ⊗[A] N₀) :=
    (flat_baseChange_isFiniteLength_tensor_iff A R hmax_mapA M₀ N₀ M N eM eN).mp hfin
  have hdimA_sum : Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A := by
    rw [hdimM₀_eq, hdimN₀_eq, hdim, hdimA_eq]
  have hinterA : Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ :=
    flat_baseChange_interMult A R hmax_mapA M₀ N₀ M N eM eN
  exact ⟨M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, heqCharA, hfinA, hdimA_sum, hinterA⟩
private lemma exists_countable_flat_descent
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (heqChar : ((ringChar (ResidueField R) : ℕ) : R) = 0)
    (hfin : IsFiniteLength R (M ⊗[R] N))
    (hdim : Module.supportDim R M + Module.supportDim R N = ringKrullDim R) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsRegularLocalRing A)
      (M₀ N₀ : Type) (_ : AddCommGroup M₀) (_ : Module A M₀) (_ : Module.Finite A M₀)
      (_ : AddCommGroup N₀) (_ : Module A N₀) (_ : Module.Finite A N₀),
      ((ringChar (ResidueField A) : ℕ) : A) = 0 ∧
      IsFiniteLength A (M₀ ⊗[A] N₀) ∧
      Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A ∧
      Module.intersectionMultiplicity R M N = Module.intersectionMultiplicity A M₀ N₀ := by
  classical
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hdimR : ringKrullDim R = (d : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨gMax, hgMax_card, hgMax_span⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨cR, hcR_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimR
  have hwR_ex : ∀ i : Fin d, ∃ w : R,
      w ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal ∧ w ∉ (cR ⟨i.1, by omega⟩).asIdeal := fun i => by
    have hlt : (cR ⟨i.1, by omega⟩).asIdeal < (cR ⟨i.1 + 1, by omega⟩).asIdeal :=
      cR.strictMono (by show (⟨i.1, _⟩ : Fin (cR.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wR hwR_mem hwR_nmem using hwR_ex
  obtain ⟨aM, πM, hπM⟩ := Module.Finite.exists_fin' R M
  obtain ⟨sKM, hsKM⟩ := IsNoetherian.noetherian (LinearMap.ker πM)
  let bM : ℕ := sKM.card
  let eKM : Fin bM ≃ sKM := (Fintype.equivFinOfCardEq (Fintype.card_coe sKM)).symm
  let rowsM : Fin bM → (Fin aM → R) := fun i => (eKM i).1
  have hrowsM_span : Submodule.span R (Set.range rowsM) = LinearMap.ker πM := by
    rw [← hsKM]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsM]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKM i).2
    · intro hx; exact ⟨eKM.symm ⟨x, hx⟩, by simp⟩
  let eM_pres : ((Fin aM → R) ⧸ Submodule.span R (Set.range rowsM)) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEq _ _ hrowsM_span).trans (LinearMap.quotKerEquivOfSurjective πM hπM)
  obtain ⟨aN, πN, hπN⟩ := Module.Finite.exists_fin' R N
  obtain ⟨sKN, hsKN⟩ := IsNoetherian.noetherian (LinearMap.ker πN)
  let bN : ℕ := sKN.card
  let eKN : Fin bN ≃ sKN := (Fintype.equivFinOfCardEq (Fintype.card_coe sKN)).symm
  let rowsN : Fin bN → (Fin aN → R) := fun i => (eKN i).1
  have hrowsN_span : Submodule.span R (Set.range rowsN) = LinearMap.ker πN := by
    rw [← hsKN]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, rowsN]
    constructor
    · rintro ⟨i, rfl⟩; exact (eKN i).2
    · intro hx; exact ⟨eKN.symm ⟨x, hx⟩, by simp⟩
  let eN_pres : ((Fin aN → R) ⧸ Submodule.span R (Set.range rowsN)) ≃ₗ[R] N :=
    (Submodule.quotEquivOfEq _ _ hrowsN_span).trans (LinearMap.quotKerEquivOfSurjective πN hπN)
  have hdM_ne_bot : Module.supportDim R M ≠ ⊥ := by
    intro h
    rw [h, WithBot.bot_add, hdimR] at hdim
    exact WithBot.bot_ne_coe hdim
  have hdN_ne_bot : Module.supportDim R N ≠ ⊥ := by
    intro h
    rw [h, WithBot.add_bot, hdimR] at hdim
    exact WithBot.bot_ne_coe hdim
  have hdM_le : Module.supportDim R M ≤ (d : WithBot ℕ∞) := by
    rw [← hdimR]; exact Module.supportDim_le_ringKrullDim R M
  have hdN_le : Module.supportDim R N ≤ (d : WithBot ℕ∞) := by
    rw [← hdimR]; exact Module.supportDim_le_ringKrullDim R N
  obtain ⟨eMdim, heMdim⟩ := WithBot.ne_bot_iff_exists.mp hdM_ne_bot
  obtain ⟨eNdim, heNdim⟩ := WithBot.ne_bot_iff_exists.mp hdN_ne_bot
  have heM_lt_top : eMdim ≠ ⊤ := by
    intro htop
    rw [← heMdim, htop] at hdM_le
    exact ENat.natCast_ne_top d (top_unique (WithBot.coe_le_coe.mp hdM_le))
  have heN_lt_top : eNdim ≠ ⊤ := by
    intro htop
    rw [← heNdim, htop] at hdN_le
    exact ENat.natCast_ne_top d (top_unique (WithBot.coe_le_coe.mp hdN_le))
  obtain ⟨dM, hdM_eq⟩ := Option.ne_none_iff_exists'.mp heM_lt_top
  obtain ⟨dN, hdN_eq⟩ := Option.ne_none_iff_exists'.mp heN_lt_top
  have hdimM : Module.supportDim R M = (dM : WithBot ℕ∞) := by
    rw [← heMdim]; exact congrArg WithBot.some hdM_eq
  have hdimN : Module.supportDim R N = (dN : WithBot ℕ∞) := by
    rw [← heNdim]; exact congrArg WithBot.some hdN_eq
  obtain ⟨cM, hcM_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimM
  obtain ⟨cN, hcN_len⟩ := exists_ltSeries_of_krullDim_eq_nat hdimN
  have hwM_ex : ∀ i : Fin dM, ∃ w : R,
      w ∈ (cM ⟨i.1 + 1, by omega⟩).1.asIdeal ∧ w ∉ (cM ⟨i.1, by omega⟩).1.asIdeal := fun i => by
    have hlt : (cM ⟨i.1, by omega⟩).1.asIdeal < (cM ⟨i.1 + 1, by omega⟩).1.asIdeal :=
      cM.strictMono (by show (⟨i.1, _⟩ : Fin (cM.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wM hwM_mem hwM_nmem using hwM_ex
  have hwN_ex : ∀ i : Fin dN, ∃ w : R,
      w ∈ (cN ⟨i.1 + 1, by omega⟩).1.asIdeal ∧ w ∉ (cN ⟨i.1, by omega⟩).1.asIdeal := fun i => by
    have hlt : (cN ⟨i.1, by omega⟩).1.asIdeal < (cN ⟨i.1 + 1, by omega⟩).1.asIdeal :=
      cN.strictMono (by show (⟨i.1, _⟩ : Fin (cN.length + 1)) < ⟨i.1 + 1, _⟩; exact Nat.lt_succ_self _)
    exact SetLike.exists_of_lt hlt
  choose wN hwN_mem hwN_nmem using hwN_ex
  let S₀ : Set R :=
    (gMax : Set R) ∪ Set.range wR ∪ Set.range wM ∪ Set.range wN ∪
    Set.range (fun p : Fin bM × Fin aM => rowsM p.1 p.2) ∪
    Set.range (fun p : Fin bN × Fin aN => rowsN p.1 p.2)
  have hS₀_count : S₀.Countable :=
    (((((gMax.countable_toSet.union (Set.countable_range wR)).union
      (Set.countable_range wM)).union (Set.countable_range wN)).union
      (Set.countable_range _)).union (Set.countable_range _))
  obtain ⟨R₀, _, hS₀_sub, hlocalHom₀, _, hflat₀, hnoeth₀⟩ :=
    exists_countable_flat_subring R S₀ hS₀_count
  have hff₀ : Module.FaithfullyFlat R₀ R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hgMax_in_R₀ : ∀ x ∈ gMax, x ∈ R₀ := fun x hx =>
    hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  let gMax₀ : Finset R₀ := gMax.attach.image (fun x => ⟨x.1, hgMax_in_R₀ x.1 x.2⟩)
  have hgMax₀_card : gMax₀.card ≤ d := by
    change gMax₀.card ≤ (maximalIdeal R).spanFinrank
    rw [← hgMax_card]
    exact Finset.card_image_le.trans (by simp)
  have hgMax₀_sub : (gMax₀ : Set R₀) ⊆ (maximalIdeal R₀ : Set R₀) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    have hym : y ∈ maximalIdeal R := by rw [← hgMax_span]; exact Ideal.subset_span hy
    show (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀
    rw [← IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)]
    exact hym
  have hmax_map : (maximalIdeal R₀).map (algebraMap R₀ R) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq (IsLocalRing.maximalIdeal_comap (algebraMap R₀ R)).symm
    · rw [← hgMax_span, Ideal.span_le]
      intro y hy
      have hy0 : (⟨y, hgMax_in_R₀ y hy⟩ : R₀) ∈ maximalIdeal R₀ :=
        hgMax₀_sub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
      exact Ideal.mem_map_of_mem (algebraMap R₀ R) hy0
  have hmax₀_span : Ideal.span (gMax₀ : Set R₀) = maximalIdeal R₀ := by
    apply Ideal.map_injective_of_faithfullyFlat (A := R₀) (B := R)
    rw [hmax_map, Ideal.map_span, ← hgMax_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨z, hz⟩, _, rfl⟩ := hx
      exact hz
    · intro hy
      exact ⟨⟨y, hgMax_in_R₀ y hy⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hspan_le : (maximalIdeal R₀).spanFinrank ≤ d := by
    rw [← hmax₀_span]
    calc (Ideal.span (gMax₀ : Set R₀)).spanFinrank ≤ (gMax₀ : Set R₀).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite gMax₀.finite_toSet
      _ = gMax₀.card := Set.ncard_coe_finset gMax₀
      _ ≤ d := hgMax₀_card
  have hdim₀_ge : (d : WithBot ℕ∞) ≤ ringKrullDim R₀ := by
    let cR₀ : LTSeries (PrimeSpectrum R₀) := {
      length := d
      toFun := fun i => PrimeSpectrum.comap (algebraMap R₀ R) (cR ⟨i.1, by omega⟩)
      step := fun i => by
        change (cR ⟨i.1, by omega⟩).asIdeal.comap (algebraMap R₀ R) <
          (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R)
        refine lt_of_le_of_ne (Ideal.comap_mono (cR.monotone (by
          show (⟨i.1, _⟩ : Fin (cR.length + 1)) ≤ ⟨i.1 + 1, _⟩; exact Nat.le_succ _))) ?_
        intro heq
        have hw_in : wR i ∈ R₀ :=
          hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
        have h1 : (⟨wR i, hw_in⟩ : R₀) ∈ (cR ⟨i.1 + 1, by omega⟩).asIdeal.comap (algebraMap R₀ R) :=
          hwR_mem i
        rw [← heq] at h1
        exact hwR_nmem i h1
    }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun l : LTSeries (PrimeSpectrum R₀) => (l.length : ℕ∞)) cR₀)
  have hdim₀_le : ringKrullDim R₀ ≤ ((maximalIdeal R₀).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal R₀
  have hreg₀ : IsRegularLocalRing R₀ :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := R₀)
      ((WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspan_le)).trans hdim₀_ge)
  have hdim₀_eq : ringKrullDim R₀ = (d : WithBot ℕ∞) :=
    le_antisymm (hdim₀_le.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspan_le))) hdim₀_ge
  let A : Type := Shrink.{0} R₀
  let eA : A ≃+* R₀ := Shrink.ringEquiv.{0} R₀
  let _ : Algebra A R := (R₀.subtype.comp eA.toRingHom).toAlgebra
  have hregA : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv eA.symm
  have hlocalA : IsLocalHom (algebraMap A R) := by
    constructor
    intro a ha
    have h1 : IsUnit (eA a) := hlocalHom₀.map_nonunit (eA a) ha
    have h2 : IsUnit (eA.symm (eA a)) := h1.map eA.symm.toRingHom
    rwa [eA.symm_apply_apply] at h2
  have hflatA : Module.Flat A R := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x hrel
    have hrel₀ : ∑ i : Fin l, (eA (f i)) • x i = 0 := hrel
    obtain ⟨k, a, y, hxy, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel₀
    refine ⟨k, fun i j => eA.symm (a i j), y, fun i => ?_, fun j => ?_⟩
    · have h1 : ∀ j, algebraMap A R (eA.symm (a i j)) = algebraMap R₀ R (a i j) := fun j => by
        change (eA (eA.symm (a i j)) : R) = (a i j : R); simp
      simpa [Algebra.smul_def, h1] using hxy i
    · apply eA.injective
      simpa [map_sum, map_mul] using hfa j
  have hmax_mapA : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R := by
    have heq : (maximalIdeal A).map eA.toRingHom = maximalIdeal R₀ :=
      IsLocalRing.map_ringEquiv_maximalIdeal eA
    change (maximalIdeal A).map (R₀.subtype.comp eA.toRingHom) = maximalIdeal R
    rw [← Ideal.map_map, heq]
    exact hmax_map
  have hdimA_eq : ringKrullDim A = ringKrullDim R := by
    rw [ringKrullDim_eq_of_ringEquiv eA, hdim₀_eq, hdimR]
  have hrowsM_in : ∀ (i : Fin bM) (j : Fin aM), rowsM i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hrowsN_in : ∀ (i : Fin bN) (j : Fin aN), rowsN i j ∈ R₀ := fun i j =>
    hS₀_sub (Or.inr ⟨(i, j), rfl⟩)
  let rowsM₀ : Fin bM → (Fin aM → A) := fun i j => eA.symm ⟨rowsM i j, hrowsM_in i j⟩
  let rowsN₀ : Fin bN → (Fin aN → A) := fun i j => eA.symm ⟨rowsN i j, hrowsN_in i j⟩
  have hrowsM_eq : (fun i : Fin bM => fun j : Fin aM => algebraMap A R (rowsM₀ i j)) = rowsM := by
    ext i j; change (eA (eA.symm ⟨rowsM i j, hrowsM_in i j⟩) : R) = rowsM i j; simp
  have hrowsN_eq : (fun i : Fin bN => fun j : Fin aN => algebraMap A R (rowsN₀ i j)) = rowsN := by
    ext i j; change (eA (eA.symm ⟨rowsN i j, hrowsN_in i j⟩) : R) = rowsN i j; simp
  let wM₀ : Fin dM → A := fun i =>
    eA.symm ⟨wM i, hS₀_sub (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))⟩
  let wN₀ : Fin dN → A := fun i =>
    eA.symm ⟨wN i, hS₀_sub (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
  have hwM_eq : ∀ i, algebraMap A R (wM₀ i) = wM i := fun i => by
    change (eA (eA.symm ⟨wM i, _⟩) : R) = wM i; simp
  have hwN_eq : ∀ i, algebraMap A R (wN₀ i) = wN i := fun i => by
    change (eA (eA.symm ⟨wN i, _⟩) : R) = wN i; simp
  have hinjA : Function.Injective (algebraMap A R) :=
    R₀.subtype_injective.comp eA.injective
  obtain ⟨M₀, N₀, _, _, _, _, _, _, heqCharA, hfinA, hdimA_sum, hinterA⟩ :=
    descent_via_opaque_ring A R hmax_mapA hdimA_eq M N hinjA heqChar hfin hdim aM bM aN bN dM dN
      rowsM₀ rowsN₀
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsM_eq])).trans eM_pres)
      ((Submodule.quotEquivOfEq _ _ (by rw [hrowsN_eq])).trans eN_pres)
      hdimM hdimN cM hcM_len cN hcN_len
      wM₀ (fun i => by rw [hwM_eq]; exact hwM_mem i) (fun i => by rw [hwM_eq]; exact hwM_nmem i)
      wN₀ (fun i => by rw [hwN_eq]; exact hwN_mem i) (fun i => by rw [hwN_eq]; exact hwN_nmem i)
  exact ⟨A, inferInstance, hregA, M₀, N₀, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, heqCharA, hfinA, hdimA_sum, hinterA⟩
private lemma completion_reduction (h1 : H1)
    (A : Type) [CommRing A] [IsRegularLocalRing A]
    (M₀ N₀ : Type) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    [AddCommGroup N₀] [Module A N₀] [Module.Finite A N₀]
    (heqCharA : ((ringChar (ResidueField A) : ℕ) : A) = 0)
    (hfin : IsFiniteLength A (M₀ ⊗[A] N₀))
    (hdim : Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (_ : IsAdicComplete (maximalIdeal S) S)
      (M₁ N₁ : Type) (_ : AddCommGroup M₁) (_ : Module S M₁) (_ : Module.Finite S M₁)
      (_ : AddCommGroup N₁) (_ : Module S N₁) (_ : Module.Finite S N₁),
      ((ringChar (ResidueField S) : ℕ) : S) = 0 ∧
      IsFiniteLength S (M₁ ⊗[S] N₁) ∧
      Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S ∧
      Module.intersectionMultiplicity A M₀ N₀ = Module.intersectionMultiplicity S M₁ N₁ := by
  let S : Type := AdicCompletion (maximalIdeal A) A
  obtain ⟨hNoethS, hDimQuot⟩ := h1 A
  have hmaxS : (maximalIdeal A).map (algebraMap A S) = maximalIdeal S :=
    (AdicCompletion.maximalIdeal_eq_map (R := A)).symm
  have hffS : Module.FaithfullyFlat A S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdimS : ringKrullDim S = ringKrullDim A := by
    have hbot := hDimQuot ⊥
    rw [Ideal.map_bot] at hbot
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S), hbot,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
  have hregS : IsRegularLocalRing S := by
    rw [isRegularLocalRing_iff, hdimS, AdicCompletion.spanFinrank_maximalIdeal_eq]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have hcharS : CharP (ResidueField S) (ringChar (ResidueField A)) :=
    (RingHom.charP_iff_charP (IsLocalRing.ResidueField.map (algebraMap A S))
      (ringChar (ResidueField A))).mp inferInstance
  have hrcS : ringChar (ResidueField S) = ringChar (ResidueField A) :=
    ringChar.eq (ResidueField S) (ringChar (ResidueField A))
  have heqCharS : ((ringChar (ResidueField S) : ℕ) : S) = 0 := by
    rw [hrcS, ← map_natCast (algebraMap A S), heqCharA, map_zero]
  let M₁ : Type := S ⊗[A] M₀
  let N₁ : Type := S ⊗[A] N₀
  have hfinS : IsFiniteLength S (M₁ ⊗[S] N₁) :=
    (flat_baseChange_isFiniteLength_tensor_iff A S hmaxS M₀ N₀ M₁ N₁
      (LinearEquiv.refl S _) (LinearEquiv.refl S _)).mpr hfin
  have hdimM₁ : Module.supportDim S M₁ = Module.supportDim A M₀ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      annihilator_baseChange A S M₀, hDimQuot]
  have hdimN₁ : Module.supportDim S N₁ = Module.supportDim A N₀ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      annihilator_baseChange A S N₀, hDimQuot]
  have hdimS_sum : Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S := by
    rw [hdimM₁, hdimN₁, hdim, hdimS]
  have hinterS : Module.intersectionMultiplicity A M₀ N₀ = Module.intersectionMultiplicity S M₁ N₁ :=
    (flat_baseChange_interMult A S hmaxS M₀ N₀ M₁ N₁
      (LinearEquiv.refl S _) (LinearEquiv.refl S _)).symm
  exact ⟨S, inferInstance, hregS, inferInstance, M₁, N₁, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, heqCharS, hfinS, hdimS_sum, hinterS⟩
private lemma exists_field_algebra_of_eqChar
    (S : Type) [CommRing S] [IsLocalRing S]
    (heq : ((ringChar (ResidueField S) : ℕ) : S) = 0) :
    ∃ (k : Type) (_ : Field k), Nonempty (Algebra k S) := by
  let p : ℕ := ringChar (ResidueField S)
  rcases CharP.char_is_prime_or_zero (ResidueField S) p with hp | hp0
  · have : Fact p.Prime := ⟨hp⟩
    have hcharS : CharP S p := by
      refine ⟨fun n => ?_⟩
      constructor
      · intro hn
        have hres : (n : ResidueField S) = 0 := by
          rw [← map_natCast (IsLocalRing.residue S), hn, map_zero]
        exact (CharP.cast_eq_zero_iff (ResidueField S) p n).mp hres
      · rintro ⟨m, rfl⟩
        rw [Nat.cast_mul, heq, zero_mul]
    exact ⟨ZMod p, inferInstance, ⟨(ZMod.castHom (dvd_refl p) S).toAlgebra⟩⟩
  · have hchar0 : CharP (ResidueField S) 0 := by
      simpa [p, hp0] using (inferInstance : CharP (ResidueField S) (ringChar (ResidueField S)))
    have : CharZero (ResidueField S) := CharP.charP_to_charZero (ResidueField S)
    have hunit_int : ∀ z : nonZeroDivisors ℤ, IsUnit (Int.castRingHom S (z : ℤ)) := by
      rintro ⟨z, hz⟩
      have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
      have hna0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
      have hres_ne : ((z.natAbs : ℕ) : ResidueField S) ≠ 0 := Nat.cast_ne_zero.mpr hna0
      have hnmem : ((z.natAbs : ℕ) : S) ∉ maximalIdeal S := by
        intro hmem
        apply hres_ne
        rw [← map_natCast (IsLocalRing.residue S)]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have hu_nat : IsUnit ((z.natAbs : ℕ) : S) := IsLocalRing.notMem_maximalIdeal.mp hnmem
      rcases Int.natAbs_eq z with hpos | hneg
      · change IsUnit (z : S)
        rw [hpos, Int.cast_natCast]
        exact hu_nat
      · change IsUnit (z : S)
        have hzeq : z = -((z.natAbs : ℕ) : ℤ) := by omega
        rw [hzeq, Int.cast_neg, Int.cast_natCast]
        exact hu_nat.neg
    let φ : ℚ →+* S := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom S) hunit_int
    exact ⟨ℚ, inferInstance, ⟨φ.toAlgebra⟩⟩
private lemma ringEquiv_transport
    (T S : Type) [CommRing T] [IsRegularLocalRing T] [CommRing S] [IsRegularLocalRing S]
    (e : T ≃+* S)
    (M₁ N₁ : Type) [AddCommGroup M₁] [Module S M₁] [Module.Finite S M₁]
    [AddCommGroup N₁] [Module S N₁] [Module.Finite S N₁]
    (hfin : IsFiniteLength S (M₁ ⊗[S] N₁))
    (hdim : Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S) :
    ∃ (M₂ N₂ : Type) (_ : AddCommGroup M₂) (_ : Module T M₂) (_ : Module.Finite T M₂)
      (_ : AddCommGroup N₂) (_ : Module T N₂) (_ : Module.Finite T N₂),
      IsFiniteLength T (M₂ ⊗[T] N₂) ∧
      Module.supportDim T M₂ + Module.supportDim T N₂ = ringKrullDim T ∧
      Module.intersectionMultiplicity S M₁ N₁ = Module.intersectionMultiplicity T M₂ N₂ := by
  let _ : Algebra T S := e.toRingHom.toAlgebra
  have hlocal : IsLocalHom (algebraMap T S) := by
    constructor
    intro x hx
    have hinv : IsUnit (e.symm (e x)) := hx.map e.symm.toRingHom
    rwa [e.symm_apply_apply] at hinv
  have hmax : (maximalIdeal T).map (algebraMap T S) = maximalIdeal S :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  have hflat : Module.Flat T S := by
    have eTS : T ≃ₗ[T] S := {
      toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := e.map_add
      map_smul' := fun t x => by change e (t * x) = e t * e x; exact e.map_mul t x
    }
    exact Module.Flat.of_linearEquiv eTS.symm
  let M₂ : Type := M₁
  let N₂ : Type := N₁
  let _ : AddCommGroup M₂ := inferInstanceAs (AddCommGroup M₁)
  let _ : AddCommGroup N₂ := inferInstanceAs (AddCommGroup N₁)
  let _ : Module T M₂ := Module.compHom M₁ e.toRingHom
  let _ : Module T N₂ := Module.compHom N₁ e.toRingHom
  have hfinM₂ : Module.Finite T M₂ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite S M₁›
    refine ⟨s, ?_⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span S (s : Set M₁) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsm : r • x = (e.symm r) • (x : M₂) := by
        change r • x = e (e.symm r) • x; rw [e.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  have hfinN₂ : Module.Finite T N₂ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite S N₁›
    refine ⟨s, ?_⟩
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span S (s : Set N₁) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx; exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsm : r • x = (e.symm r) • (x : N₂) := by
        change r • x = e (e.symm r) • x; rw [e.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  let mkEquiv : ∀ (X : Type) [AddCommGroup X] [Module S X],
      let _ : Module T X := Module.compHom X e.toRingHom
      S ⊗[T] X ≃ₗ[S] X := fun X _ _ => by
    let _ : Module T X := Module.compHom X e.toRingHom
    let _ : IsScalarTower T S X := {
      smul_assoc := fun t s x => by
        change (e t * s) • x = e t • s • x
        exact mul_smul (e t) s x
    }
    let fwd : S ⊗[T] X →ₗ[S] X :=
      AlgebraTensorModule.lift
        { toFun := fun s =>
            { toFun := fun x => s • x
              map_add' := smul_add s
              map_smul' := fun t x => by
                change s • (e t • x) = e t • (s • x)
                rw [smul_comm] }
          map_add' := fun s₁ s₂ => LinearMap.ext fun x => add_smul s₁ s₂ x
          map_smul' := fun s₁ s₂ => LinearMap.ext fun x => mul_smul s₁ s₂ x }
    let bwd : X →ₗ[S] S ⊗[T] X :=
      { toFun := fun x => (1 : S) ⊗ₜ[T] x
        map_add' := fun x y => TensorProduct.tmul_add 1 x y
        map_smul' := fun s x => by
          have h1 : (1 : S) ⊗ₜ[T] (s • x) = (1 : S) ⊗ₜ[T] ((e.symm s) • x) := by
            congr 1; change s • x = e (e.symm s) • x; rw [e.apply_symm_apply]
          rw [h1, ← TensorProduct.smul_tmul]
          change (e (e.symm s) * 1) ⊗ₜ[T] x = (s * 1) ⊗ₜ[T] x
          rw [e.apply_symm_apply] }
    refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun x => ?_) (LinearMap.ext fun z => ?_)
    · change (1 : S) • x = x; exact one_smul S x
    · induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
      | tmul s x =>
        change (1 : S) ⊗ₜ[T] (s • x) = s ⊗ₜ[T] x
        have h1 : (1 : S) ⊗ₜ[T] (s • x) = (1 : S) ⊗ₜ[T] ((e.symm s) • x) := by
          congr 1; change s • x = e (e.symm s) • x; rw [e.apply_symm_apply]
        rw [h1, ← TensorProduct.smul_tmul]
        change (e (e.symm s) * 1) ⊗ₜ[T] x = s ⊗ₜ[T] x
        rw [e.apply_symm_apply, mul_one]
  let eM : S ⊗[T] M₂ ≃ₗ[S] M₁ := mkEquiv M₁
  let eN : S ⊗[T] N₂ ≃ₗ[S] N₁ := mkEquiv N₁
  have hfinT : IsFiniteLength T (M₂ ⊗[T] N₂) :=
    (flat_baseChange_isFiniteLength_tensor_iff T S hmax M₂ N₂ M₁ N₁ eM eN).mp hfin
  have hinterT : Module.intersectionMultiplicity S M₁ N₁ = Module.intersectionMultiplicity T M₂ N₂ :=
    flat_baseChange_interMult T S hmax M₂ N₂ M₁ N₁ eM eN
  have hdimM : Module.supportDim T M₂ = Module.supportDim S M₁ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have hann : Module.annihilator S M₁ = (Module.annihilator T M₂).map e.toRingHom := by
      change Module.annihilator S M₁ = (Module.annihilator T M₂).map (algebraMap T S)
      rw [← annihilator_baseChange T S M₂]
      ext s
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eM.injective; rw [map_smul, map_zero]; exact h (eM x)
      · intro h y; obtain ⟨x, rfl⟩ := eM.surjective y; rw [← map_smul, h x, map_zero]
    exact ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (Module.annihilator T M₂) (Module.annihilator S M₁) e hann)
  have hdimN : Module.supportDim T N₂ = Module.supportDim S N₁ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have hann : Module.annihilator S N₁ = (Module.annihilator T N₂).map e.toRingHom := by
      change Module.annihilator S N₁ = (Module.annihilator T N₂).map (algebraMap T S)
      rw [← annihilator_baseChange T S N₂]
      ext s
      simp only [Module.mem_annihilator]
      constructor
      · intro h x; apply eN.injective; rw [map_smul, map_zero]; exact h (eN x)
      · intro h y; obtain ⟨x, rfl⟩ := eN.surjective y; rw [← map_smul, h x, map_zero]
    exact ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv (Module.annihilator T N₂) (Module.annihilator S N₁) e hann)
  have hdimT : Module.supportDim T M₂ + Module.supportDim T N₂ = ringKrullDim T := by
    rw [hdimM, hdimN, hdim, ringKrullDim_eq_of_ringEquiv e]
  exact ⟨M₂, N₂, inferInstance, inferInstance, hfinM₂, inferInstance, inferInstance, hfinN₂,
    hfinT, hdimT, hinterT⟩
private lemma support_tensor_subset_inter
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    [AddCommGroup N] [Module T N] [Module.Finite T N] :
    Module.support T (M ⊗[T] N) ⊆ Module.support T M ∩ Module.support T N := by
  intro q hq
  rw [Module.mem_support_iff_of_finite] at hq
  refine ⟨?_, ?_⟩
  · rw [Module.mem_support_iff_of_finite]
    intro r hr
    apply hq
    rw [Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', Module.mem_annihilator.mp hr m, TensorProduct.zero_tmul]
  · rw [Module.mem_support_iff_of_finite]
    intro r hr
    apply hq
    rw [Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Module.mem_annihilator.mp hr n, TensorProduct.tmul_zero]
private lemma inter_subset_support_tensor
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    [AddCommGroup N] [Module T N] [Module.Finite T N] :
    Module.support T M ∩ Module.support T N ⊆ Module.support T (M ⊗[T] N) := by
  rintro q ⟨hqM, hqN⟩
  let Rq := Localization.AtPrime q.asIdeal
  let k := IsLocalRing.ResidueField Rq
  have nt_of_equiv : ∀ {α β : Type} (e : α ≃ β), Nontrivial α → Nontrivial β := fun e h =>
    ⟨let ⟨a, b, hab⟩ := h.exists_pair_ne; ⟨e a, e b, fun h' => hab (e.injective h')⟩⟩
  have hntM : Nontrivial (LocalizedModule q.asIdeal.primeCompl M) :=
    (Module.mem_support_iff (R := T) (M := M)).mp hqM
  have hntN : Nontrivial (LocalizedModule q.asIdeal.primeCompl N) :=
    (Module.mem_support_iff (R := T) (M := N)).mp hqN
  let Mq := Rq ⊗[T] M
  let Nq := Rq ⊗[T] N
  have _ : Nontrivial Mq :=
    nt_of_equiv (IsLocalizedModule.iso q.asIdeal.primeCompl (TensorProduct.mk T Rq M 1)).toEquiv hntM
  have _ : Nontrivial Nq :=
    nt_of_equiv (IsLocalizedModule.iso q.asIdeal.primeCompl (TensorProduct.mk T Rq N 1)).toEquiv hntN
  have _ : Nontrivial (k ⊗[Rq] Mq) := by
    let eMk : k ⊗[Rq] Mq ≃ₗ[Rq] Mq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Mq)) :=
      TensorProduct.quotTensorEquivQuotSMul Mq (maximalIdeal Rq)
    have hqnt : Nontrivial (Mq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Mq))) := by
      rw [Submodule.Quotient.nontrivial_iff, ne_comm]
      exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (IsLocalRing.maximalIdeal_le_jacobson _)
    exact nt_of_equiv eMk.symm.toEquiv hqnt
  have _ : Nontrivial (k ⊗[Rq] Nq) := by
    let eNk : k ⊗[Rq] Nq ≃ₗ[Rq] Nq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Nq)) :=
      TensorProduct.quotTensorEquivQuotSMul Nq (maximalIdeal Rq)
    have hqnt : Nontrivial (Nq ⧸ (maximalIdeal Rq • (⊤ : Submodule Rq Nq))) := by
      rw [Submodule.Quotient.nontrivial_iff, ne_comm]
      exact Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (IsLocalRing.maximalIdeal_le_jacobson _)
    exact nt_of_equiv eNk.symm.toEquiv hqnt
  have hntMNk : Nontrivial ((k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : k ⊗[Rq] Mq)
    obtain ⟨y, hy⟩ := exists_ne (0 : k ⊗[Rq] Nq)
    let bM := Module.Basis.ofVectorSpace k (k ⊗[Rq] Mq)
    let bN := Module.Basis.ofVectorSpace k (k ⊗[Rq] Nq)
    have hneM : Nonempty (Module.Basis.ofVectorSpaceIndex k (k ⊗[Rq] Mq)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hx (bM.repr.injective (Subsingleton.elim _ _))
    have hneN : Nonempty (Module.Basis.ofVectorSpaceIndex k (k ⊗[Rq] Nq)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hy (bN.repr.injective (Subsingleton.elim _ _))
    obtain ⟨i⟩ := hneM
    obtain ⟨j⟩ := hneN
    exact ⟨⟨(bM.tensorProduct bN) (i, j), 0, (bM.tensorProduct bN).ne_zero (i, j)⟩⟩
  let e1 : k ⊗[Rq] (Mq ⊗[Rq] Nq) ≃ₗ[k] (k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq) :=
    ((AlgebraTensorModule.assoc Rq Rq k k Mq Nq).symm).trans
      ((AlgebraTensorModule.cancelBaseChange Rq k k (k ⊗[Rq] Mq) Nq).symm)
  let e2 : Rq ⊗[T] (M ⊗[T] N) ≃ₗ[Rq] Mq ⊗[Rq] Nq :=
    ((AlgebraTensorModule.assoc T T Rq Rq M N).symm).trans
      ((AlgebraTensorModule.cancelBaseChange T Rq Rq Mq N).symm)
  let e3 : k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N)) ≃ₗ[k] (k ⊗[Rq] Mq) ⊗[k] (k ⊗[Rq] Nq) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl k k) e2).trans e1
  have _ : Nontrivial (k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N))) := nt_of_equiv e3.symm.toEquiv hntMNk
  rw [Module.mem_support_iff_of_finite]
  intro r hr
  by_contra hrq
  have hunit : IsUnit (algebraMap T Rq r) :=
    IsLocalization.map_units Rq (⟨r, hrq⟩ : q.asIdeal.primeCompl)
  have hunitk : IsUnit (algebraMap Rq k (algebraMap T Rq r)) :=
    hunit.map (algebraMap Rq k)
  obtain ⟨z, hz⟩ := exists_ne (0 : k ⊗[Rq] (Rq ⊗[T] (M ⊗[T] N)))
  have hkill : (algebraMap Rq k (algebraMap T Rq r)) • z = 0 := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add z₁ z₂ hz₁ hz₂ => rw [smul_add, hz₁, hz₂, add_zero]
    | tmul c w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => rw [TensorProduct.tmul_add, smul_add, hw₁, hw₂, add_zero]
      | tmul s u =>
        calc (algebraMap Rq k (algebraMap T Rq r)) • (c ⊗ₜ[Rq] (s ⊗ₜ[T] u))
            = (algebraMap Rq k (algebraMap T Rq r) * c) ⊗ₜ[Rq] (s ⊗ₜ[T] u) := rfl
          _ = ((algebraMap T Rq r) • c) ⊗ₜ[Rq] (s ⊗ₜ[T] u) := by rw [Algebra.smul_def]
          _ = c ⊗ₜ[Rq] ((algebraMap T Rq r) • (s ⊗ₜ[T] u)) := TensorProduct.smul_tmul _ c _
          _ = c ⊗ₜ[Rq] ((algebraMap T Rq r * s) ⊗ₜ[T] u) := rfl
          _ = c ⊗ₜ[Rq] ((r • s) ⊗ₜ[T] u) := by rw [Algebra.smul_def]
          _ = c ⊗ₜ[Rq] (s ⊗ₜ[T] (r • u)) := by rw [TensorProduct.smul_tmul]
          _ = 0 := by rw [Module.mem_annihilator.mp hr u, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  exact hz (by
    have hinv := congrArg (fun v => ((hunitk.unit⁻¹ : kˣ) : k) • v) hkill
    rw [smul_zero, smul_smul] at hinv
    have hmul1 : ((hunitk.unit⁻¹ : kˣ) : k) * algebraMap Rq k (algebraMap T Rq r) = 1 := by
      have hu : (hunitk.unit : k) = algebraMap Rq k (algebraMap T Rq r) := hunitk.unit_spec
      calc ((hunitk.unit⁻¹ : kˣ) : k) * algebraMap Rq k (algebraMap T Rq r)
          = ((hunitk.unit⁻¹ : kˣ) : k) * (hunitk.unit : k) := by rw [hu]
        _ = 1 := Units.inv_mul hunitk.unit
    rw [hmul1, one_smul] at hinv
    exact hinv)
private lemma isFiniteLength_iff_supportDim_le_zero
    {T : Type} [CommRing T] [IsNoetherianRing T]
    {X : Type} [AddCommGroup X] [Module T X] [Module.Finite T X] :
    IsFiniteLength T X ↔ Module.supportDim T X ≤ 0 := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  constructor
  · intro hfin
    have hArtX : IsArtinian T X := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    obtain ⟨s, hs⟩ := ‹Module.Finite T X›
    let φ : T →ₗ[T] (s → X) := {
      toFun := fun t i => t • (i : X)
      map_add' := fun a b => by ext i; exact add_smul a b (i : X)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : X)
    }
    have hker : LinearMap.ker φ = Module.annihilator T X := by
      ext t
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h x
        have hx : x ∈ Submodule.span T (s : Set X) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; exact h ⟨y, hy⟩
        · exact smul_zero t
        · intro y z _ _ hy hz; rw [smul_add, hy, hz, add_zero]
        · intro c y _ hy; rw [smul_comm, hy, smul_zero]
      · intro h i; exact h (i : X)
    let emb : (T ⧸ Module.annihilator T X) →ₗ[T] (s → X) :=
      (Module.annihilator T X).liftQ φ (le_of_eq hker.symm)
    have hemb_inj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
    have hArtQ_T : IsArtinian T (T ⧸ Module.annihilator T X) :=
      isArtinian_of_injective emb hemb_inj
    have hArtQ : IsArtinianRing (T ⧸ Module.annihilator T X) := by
      rw [IsArtinianRing]
      exact isArtinian_of_tower T hArtQ_T
    have hdimLE : Ring.KrullDimLE 0 (T ⧸ Module.annihilator T X) :=
      (isArtinianRing_iff_krullDimLE_zero (R := T ⧸ Module.annihilator T X)).mp hArtQ
    exact (Ring.krullDimLE_iff (R := T ⧸ Module.annihilator T X) (n := 0)).mp hdimLE
  · intro hdim0
    have hdimLE : Ring.KrullDimLE 0 (T ⧸ Module.annihilator T X) :=
      (Ring.krullDimLE_iff (R := T ⧸ Module.annihilator T X) (n := 0)).mpr hdim0
    have hArtQ : IsArtinianRing (T ⧸ Module.annihilator T X) :=
      (isArtinianRing_iff_krullDimLE_zero (R := T ⧸ Module.annihilator T X)).mpr hdimLE
    let actHom : (T ⧸ Module.annihilator T X) →+* AddMonoid.End X :=
      Ideal.Quotient.lift (Module.annihilator T X) (Module.toAddMonoidEnd T X) (by
        intro t ht
        ext x
        exact Module.mem_annihilator.mp ht x)
    let _ : Module (T ⧸ Module.annihilator T X) X := {
      smul := fun r x => actHom r x
      one_smul := fun x => by change actHom 1 x = x; rw [map_one]; rfl
      mul_smul := fun r s x => by change actHom (r * s) x = actHom r (actHom s x); rw [map_mul]; rfl
      smul_zero := fun r => (actHom r).map_zero
      smul_add := fun r x y => (actHom r).map_add x y
      add_smul := fun r s x => by change actHom (r + s) x = actHom r x + actHom s x; rw [map_add]; rfl
      zero_smul := fun x => by change actHom 0 x = 0; rw [map_zero]; rfl
    }
    have hsmul_mk : ∀ (t : T) (x : X),
        (Ideal.Quotient.mk (Module.annihilator T X) t) • x = t • x := fun _ _ => rfl
    have hfinQ : Module.Finite (T ⧸ Module.annihilator T X) X := by
      obtain ⟨s, hs⟩ := ‹Module.Finite T X›
      refine ⟨s, ?_⟩
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span T (s : Set X) := by rw [hs]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
      · intro t y _ hy
        rw [← hsmul_mk t y]
        exact Submodule.smul_mem _ _ hy
    have hArtQX : IsArtinian (T ⧸ Module.annihilator T X) X := inferInstance
    have hArtX : IsArtinian T X := by
      let e : Submodule T X ≃o Submodule (T ⧸ Module.annihilator T X) X := {
        toFun := fun N => {
          carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun r x hx => by
            obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
            rw [hsmul_mk t x]
            exact N.smul_mem t hx
        }
        invFun := fun N => {
          carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun t x hx => by
            rw [← hsmul_mk t x]
            exact N.smul_mem (Ideal.Quotient.mk (Module.annihilator T X) t) hx
        }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl
      }
      let embLT : ((· < ·) : Submodule T X → Submodule T X → Prop) ↪r
          ((· < ·) : Submodule (T ⧸ Module.annihilator T X) X →
            Submodule (T ⧸ Module.annihilator T X) X → Prop) := {
        toFun := e
        inj' := e.injective
        map_rel_iff' := e.lt_iff_lt
      }
      exact (isArtinian_iff T X).mpr (RelEmbedding.wellFounded embLT ((isArtinian_iff _ X).mp hArtQX))
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hArtX⟩
private lemma isFiniteLength_tensor_of_injective
    {T : Type} [CommRing T] [IsNoetherianRing T]
    {L₁ L₂ N : Type} [AddCommGroup L₁] [Module T L₁] [Module.Finite T L₁]
    [AddCommGroup L₂] [Module T L₂] [Module.Finite T L₂]
    [AddCommGroup N] [Module T N] [Module.Finite T N]
    (f : L₁ →ₗ[T] L₂) (hf : Function.Injective f)
    (hfin : IsFiniteLength T (L₂ ⊗[T] N)) :
    IsFiniteLength T (L₁ ⊗[T] N) := by
  rw [isFiniteLength_iff_supportDim_le_zero] at hfin ⊢
  have hsub : Module.support T (L₁ ⊗[T] N) ⊆ Module.support T (L₂ ⊗[T] N) :=
    support_tensor_subset_inter.trans
      ((Set.inter_subset_inter_left _ (Module.support_subset_of_injective f hf)).trans
        inter_subset_support_tensor)
  exact (Order.krullDim_le_of_strictMono (fun a => ⟨a.1, hsub a.2⟩) (fun _ _ h => h)).trans hfin
private lemma isFiniteLength_tensor_of_surjective
    {T : Type} [CommRing T]
    {L₂ L₃ N : Type} [AddCommGroup L₂] [Module T L₂] [AddCommGroup L₃] [Module T L₃]
    [AddCommGroup N] [Module T N]
    (g : L₂ →ₗ[T] L₃) (hg : Function.Surjective g)
    (hfin : IsFiniteLength T (L₂ ⊗[T] N)) :
    IsFiniteLength T (L₃ ⊗[T] N) :=
  hfin.of_surjective (LinearMap.rTensor_surjective N hg)
end
section
open IsLocalRing Module Ideal CategoryTheory Limits MonoidalCategory TensorProduct Function
namespace SerreTorSESAdditivity
section FiniteProjRes
def zq0 (R : Type) [CommRing R] :
    ℕ → ∀ (N : Type) [AddCommGroup N] [Module R N], Prop
  | 0, N, _, _ => Module.Finite R N ∧ Projective R N
  | n + 1, N, _, _ =>
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P),
        Module.Finite R P ∧ Projective R P ∧
        ∃ (f : P →ₗ[R] N), Surjective f ∧ zq0 R n (LinearMap.ker f)
lemma zq8 {R : Type} [CommRing R] {n : ℕ}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : zq0 R n M) : zq0 R n N := by
  cases n with
  | zero =>
    obtain ⟨hfin, hproj⟩ := hM
    exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩
  | succ m =>
    obtain ⟨P, _, _, hfin, hproj, f, hf, hK⟩ := hM
    have hf' : Surjective (e.toLinearMap.comp f) := e.surjective.comp hf
    have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
      ext x; simp [LinearMap.mem_ker]
    refine ⟨P, inferInstance, inferInstance, hfin, hproj, e.toLinearMap.comp f, hf', ?_⟩
    exact zq8 (LinearEquiv.ofEq _ _ hker.symm) hK
lemma hasFiniteProjRes_prod_right {R : Type} [CommRing R] {n : ℕ}
    {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Projective R P]
    (hM : zq0 R n M) : zq0 R n (M × P) := by
  cases n with
  | zero =>
    obtain ⟨hfin, hproj⟩ := hM
    exact ⟨inferInstance, inferInstance⟩
  | succ m =>
    obtain ⟨Q, _, _, hfinQ, hprojQ, f, hf, hK⟩ := hM
    let g : Q × P →ₗ[R] M × P := f.prodMap LinearMap.id
    have hg : Surjective g := fun ⟨a, b⟩ => by
      obtain ⟨q, hq⟩ := hf a
      exact ⟨(q, b), by simp [g, hq]⟩
    let ek : LinearMap.ker f ≃ₗ[R] LinearMap.ker g :=
      { toFun := fun ⟨q, hq⟩ => ⟨(q, 0), by simp [g, LinearMap.mem_ker.mp hq]⟩
        invFun := fun ⟨⟨q, p⟩, hqp⟩ => ⟨q, by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [g, Prod.ext_iff] at h1
          exact h1.1⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨q, p⟩, hqp⟩ => by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [g, Prod.ext_iff] at h1
          ext
          · rfl
          · exact h1.2.symm }
    exact ⟨Q × P, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
      zq8 ek hK⟩
lemma zq22 {R : Type} [CommRing R]
    {N P₁ P₂ : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup P₁] [Module R P₁] [Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Projective R P₂]
    (f₁ : P₁ →ₗ[R] N) (hf₁ : Surjective f₁)
    (f₂ : P₂ →ₗ[R] N) (hf₂ : Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) := by
  let Q : Submodule R (P₁ × P₂) :=
    LinearMap.ker (f₁.comp (LinearMap.fst R P₁ P₂) - f₂.comp (LinearMap.snd R P₁ P₂))
  have hmemQ (p : P₁ × P₂) : p ∈ Q ↔ f₁ p.1 = f₂ p.2 := by
    simp [Q, LinearMap.mem_ker, sub_eq_zero]
  obtain ⟨s₂, hs₂⟩ := projective_lifting_property f₁ f₂ hf₁
  obtain ⟨s₁, hs₁⟩ := projective_lifting_property f₂ f₁ hf₂
  let e₂ : (LinearMap.ker f₁ × P₂) ≃ₗ[R] Q :=
    { toFun := fun ⟨⟨k, hk⟩, p₂⟩ => ⟨(k + s₂ p₂, p₂), by
        rw [hmemQ]
        simp [LinearMap.mem_ker.mp hk]
        exact LinearMap.congr_fun hs₂ p₂⟩
      invFun := fun ⟨⟨p₁, p₂⟩, hq⟩ => ⟨⟨p₁ - s₂ p₂, by
        rw [LinearMap.mem_ker, map_sub, (hmemQ _).mp hq]
        have h2 : f₁ (s₂ p₂) = f₂ p₂ := LinearMap.congr_fun hs₂ p₂
        rw [h2, sub_self]⟩, p₂⟩
      map_add' := fun _ _ => by ext <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_add]
      left_inv := fun ⟨⟨k, hk⟩, p₂⟩ => by ext <;> simp
      right_inv := fun ⟨⟨p₁, p₂⟩, hq⟩ => by ext <;> simp }
  let e₁ : (LinearMap.ker f₂ × P₁) ≃ₗ[R] Q :=
    { toFun := fun ⟨⟨k, hk⟩, p₁⟩ => ⟨(p₁, k + s₁ p₁), by
        rw [hmemQ]
        simp [LinearMap.mem_ker.mp hk]
        exact (LinearMap.congr_fun hs₁ p₁).symm⟩
      invFun := fun ⟨⟨p₁, p₂⟩, hq⟩ => ⟨⟨p₂ - s₁ p₁, by
        rw [LinearMap.mem_ker, map_sub, ← (hmemQ _).mp hq]
        have h1 : f₂ (s₁ p₁) = f₁ p₁ := LinearMap.congr_fun hs₁ p₁
        rw [h1, sub_self]⟩, p₁⟩
      map_add' := fun _ _ => by ext <;> simp [add_assoc, add_left_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_add]
      left_inv := fun ⟨⟨k, hk⟩, p₁⟩ => by ext <;> simp
      right_inv := fun ⟨⟨p₁, p₂⟩, hq⟩ => by ext <;> simp }
  exact ⟨e₂.trans e₁.symm⟩
lemma zq5 {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (r : ℕ) (f : (Fin r → R) →ₗ[R] M), Surjective f := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e := s.equivFin
  let g : (Fin s.card → R) →ₗ[R] M :=
    Fintype.linearCombination R (fun i : Fin s.card => (e.symm i : M))
  refine ⟨s.card, g, fun m => ?_⟩
  have hm : m ∈ Submodule.span R (Set.range fun i : Fin s.card => (e.symm i : M)) := by
    have hr : Set.range (fun i : Fin s.card => (e.symm i : M)) = (s : Set M) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).property
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    rw [hr, hs]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by simpa [g, Fintype.linearCombination_apply] using hc⟩
lemma hasFiniteProjRes_ker_of_succ {R : Type} [CommRing R] [IsNoetherianRing R] :
    ∀ (n : ℕ) (N : Type) [AddCommGroup N] [Module R N]
      (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Projective R P]
      (f : P →ₗ[R] N) (_hf : Surjective f),
      zq0 R (n + 1) N → zq0 R n (LinearMap.ker f) := by
  intro n
  induction n with
  | zero =>
    intro N _ _ P _ _ _ _ f hf hres
    obtain ⟨P', _, _, hfinP', hprojP', f', hf', hfinK', hprojK'⟩ := hres
    obtain ⟨e⟩ := zq22 f hf f' hf'
    let i : LinearMap.ker f →ₗ[R] LinearMap.ker f' × P :=
      e.toLinearMap.comp (LinearMap.inl R (LinearMap.ker f) P')
    let p : LinearMap.ker f' × P →ₗ[R] LinearMap.ker f :=
      (LinearMap.fst R (LinearMap.ker f) P').comp e.symm.toLinearMap
    have hpi : p.comp i = LinearMap.id := by
      ext x; simp [p, i]
    have hprojK : Projective R (LinearMap.ker f) :=
      Projective.of_split i p hpi
    have hfinK : Module.Finite R (LinearMap.ker f) :=
      Module.Finite.of_surjective p (RightInverse.surjective (LinearMap.congr_fun hpi))
    exact ⟨hfinK, hprojK⟩
  | succ m ih =>
    intro N _ _ P _ _ _ _ f hf hres
    obtain ⟨P', _, _, hfinP', hprojP', f', hf', hK'⟩ := hres
    obtain ⟨e⟩ := zq22 f hf f' hf'
    let _ : IsNoetherian R P := isNoetherian_of_isNoetherianRing_of_finite R P
    let _ : Module.Finite R (LinearMap.ker f) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    obtain ⟨r, g, hg⟩ := zq5 (R := R) (LinearMap.ker f)
    let Q := Fin r → R
    let h : Q × P' →ₗ[R] LinearMap.ker f' × P :=
      e.toLinearMap.comp (g.prodMap LinearMap.id)
    have hh : Surjective h :=
      e.surjective.comp (fun ⟨a, b⟩ => by
        obtain ⟨q, hq⟩ := hg a
        exact ⟨(q, b), by simp [hq]⟩)
    have hres_prod : zq0 R (m + 1) (LinearMap.ker f' × P) :=
      hasFiniteProjRes_prod_right hK'
    have hker_h : zq0 R m (LinearMap.ker h) :=
      ih (LinearMap.ker f' × P) (Q × P') h hh hres_prod
    let ek : LinearMap.ker h ≃ₗ[R] LinearMap.ker g :=
      { toFun := fun ⟨⟨q, p'⟩, hqp⟩ => ⟨q, by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [h] at h1
          exact h1.1⟩
        invFun := fun ⟨q, hq⟩ => ⟨(q, 0), by
          simp [h, LinearMap.mem_ker.mp hq]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨⟨q, p'⟩, hqp⟩ => by
          have h1 := LinearMap.mem_ker.mp hqp
          simp [h] at h1
          ext
          · rfl
          · exact h1.2.symm
        right_inv := fun ⟨_, _⟩ => rfl }
    exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
      zq8 ek hker_h⟩
noncomputable def zq3 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (r : ℕ) :
    (S ⊗[R] (Fin r → R)) ≃ₗ[S] (Fin r → S) := by
  let toF : S ⊗[R] (Fin r → R) →ₗ[S] (Fin r → S) :=
    AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun v i => s * algebraMap R S (v i)
            map_add' := fun v₁ v₂ => by ext i; simp [mul_add]
            map_smul' := fun a v => by
              ext i
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
              ring }
        map_add' := fun s₁ s₂ => by apply LinearMap.ext; intro v; ext i; simp [add_mul]
        map_smul' := fun s₁ s₂ => by apply LinearMap.ext; intro v; ext i; simp [mul_assoc] }
  let invF : (Fin r → S) →ₗ[S] S ⊗[R] (Fin r → R) :=
    { toFun := fun u => ∑ i : Fin r, u i ⊗ₜ[R] Pi.single i (1 : R)
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s u => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_tmul', smul_eq_mul] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro u; ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, AlgebraTensorModule.lift_apply, lift.tmul,
      Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro s v
    change invF (toF (s ⊗ₜ[R] v)) = s ⊗ₜ[R] v
    simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk,
      AlgebraTensorModule.lift_apply, lift.tmul]
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (s * algebraMap R S (v i)) ⊗ₜ[R] Pi.single i (1 : R) = s ⊗ₜ[R] (v i • Pi.single i 1)
    rw [← smul_tmul, Algebra.smul_def, mul_comm]
lemma zq9 {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] {m : M}
    (h0 : (1 : R ⧸ I) ⊗ₜ[R] m = 0) : m ∈ I • (⊤ : Submodule R M) := by
  let f₀ : R →ₗ[R] M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
    { toFun := fun a =>
        { toFun := fun z => Submodule.Quotient.mk (a • z)
          map_add' := fun z₁ z₂ => by simp [smul_add]
          map_smul' := fun s z => by simp only [RingHom.id_apply, smul_comm a s z]; rfl }
      map_add' := fun a₁ a₂ => by ext z; simp [add_smul]
      map_smul' := fun s a => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          mul_smul, RingHom.id_apply]
        rfl }
  let f : (R ⧸ I) →ₗ[R] M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
    Submodule.liftQ I f₀ (fun a ha => by
      rw [LinearMap.mem_ker]
      ext z
      simp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top))
  have hf0 := congrArg (lift f) h0
  simp only [lift.tmul, map_zero] at hf0
  have h1 : f (1 : R ⧸ I) m = Submodule.Quotient.mk m := by
    change f (Submodule.Quotient.mk (1 : R)) m = _
    rw [Submodule.liftQ_apply]
    simp [f₀]
  rw [h1] at hf0
  exact (Submodule.Quotient.mk_eq_zero _).mp hf0
lemma zq13 {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] (w : (R ⧸ I) ⊗[R] M) :
    ∃ z : M, (1 : R ⧸ I) ⊗ₜ[R] z = w := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c z =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a • z, ?_⟩
    rw [← smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨z₁, hz₁⟩ := ih₁
    obtain ⟨z₂, hz₂⟩ := ih₂
    exact ⟨z₁ + z₂, by rw [tmul_add, hz₁, hz₂]⟩
lemma zq16 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite S (S ⊗[R] M) := by
  obtain ⟨m, g, hg⟩ := zq5 (R := R) M
  exact Module.Finite.of_surjective
    ((LinearMap.baseChange S g).comp (zq3 R S m).symm.toLinearMap)
    ((LinearMap.lTensor_surjective S hg).comp (zq3 R S m).symm.surjective)
lemma zq12
    {R : Type} [CommRing R] [IsLocalRing R]
    {L : Type} [AddCommGroup L] [Module R L] [Module.Finite R L]
    (hsub : Subsingleton (ResidueField R ⊗[R] L)) : Subsingleton L := by
  have htop : (⊤ : Submodule R L) ≤ maximalIdeal R • (⊤ : Submodule R L) := by
    intro x _
    have h0 : (1 : ResidueField R) ⊗ₜ[R] x = 0 := Subsingleton.elim _ _
    exact zq9 (maximalIdeal R) h0
  have hbot : (⊤ : Submodule R L) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (⊤ : Submodule R L)
      (Module.Finite.fg_top) htop
      (jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
  exact ⟨fun x y => by
    have hx : x ∈ (⊥ : Submodule R L) := hbot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule R L) := hbot ▸ Submodule.mem_top
    simp only [Submodule.mem_bot] at hx hy
    rw [hx, hy]⟩
lemma exists_fin_equiv_of_projective_local {R : Type} [CommRing R] [IsLocalRing R]
    {Z : Type} [AddCommGroup Z] [Module R Z] [Module.Finite R Z] [Projective R Z] :
    ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] Z) := by
  let k := ResidueField R
  let _ : Module.Finite k (k ⊗[R] Z) := zq16 (R := R) (S := k) Z
  let r := finrank k (k ⊗[R] Z)
  let b := finBasisOfFinrankEq k (k ⊗[R] Z) rfl
  choose z hz using fun i : Fin r => zq13 (maximalIdeal R) (b i)
  let φ : (Fin r → R) →ₗ[R] Z := Fintype.linearCombination R z
  have hφ_surj : Surjective φ := by
    let C := Z ⧸ LinearMap.range φ
    have hC_sub : Subsingleton (k ⊗[R] C) := by
      refine ⟨fun u v => ?_⟩
      have hzero (w : k ⊗[R] C) : w = 0 := by
        induction w using TensorProduct.induction_on with
        | zero => rfl
        | tmul c q =>
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
          have hby : c ⊗ₜ[R] y ∈ Submodule.span k (Set.range b) := by
            rw [b.span_eq]; exact Submodule.mem_top
          rw [Submodule.mem_span_range_iff_exists_fun] at hby
          obtain ⟨coeff, hcoeff⟩ := hby
          let π : k ⊗[R] Z →ₗ[k] k ⊗[R] C :=
            LinearMap.baseChange k (LinearMap.range φ).mkQ
          have hπ : π (c ⊗ₜ[R] y) = c ⊗ₜ[R] (LinearMap.range φ).mkQ y := rfl
          rw [← hπ, ← hcoeff, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, ← hz i]
          change coeff i • ((1 : k) ⊗ₜ[R] (LinearMap.range φ).mkQ (z i)) = 0
          have hmem : z i ∈ LinearMap.range φ :=
            ⟨Pi.single i 1, by simp [φ, Fintype.linearCombination_apply]⟩
          have hq0 : (LinearMap.range φ).mkQ (z i) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr hmem
          rw [hq0, tmul_zero, smul_zero]
        | add w₁ w₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
      rw [hzero u, hzero v]
    have hC_sub' : Subsingleton C := zq12 hC_sub
    intro y
    have h0 : (LinearMap.range φ).mkQ y = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  obtain ⟨s, hs⟩ := projective_lifting_property φ LinearMap.id hφ_surj
  have hφs (y : Z) : φ (s y) = y := LinearMap.congr_fun hs y
  let e_split : (Fin r → R) ≃ₗ[R] (Z × LinearMap.ker φ) :=
    { toFun := fun v => (φ v, ⟨v - s (φ v), by
        rw [LinearMap.mem_ker, map_sub, hφs (φ v), sub_self]⟩)
      invFun := fun ⟨y, ⟨w, _⟩⟩ => s y + w
      map_add' := fun _ _ => by ext <;> simp; ring
      map_smul' := fun _ _ => by ext <;> simp [smul_sub]
      left_inv := fun v => by simp
      right_inv := fun ⟨y, ⟨w, hw⟩⟩ => by
        have hfw : φ w = 0 := LinearMap.mem_ker.mp hw
        ext
        · simp [hfw, hφs]
        · simp [hfw, hφs] }
  let _ : Module.Finite R (LinearMap.ker φ) :=
    Module.Finite.of_surjective ((LinearMap.snd R Z (LinearMap.ker φ)).comp e_split.toLinearMap)
      (Prod.snd_surjective.comp e_split.surjective)
  have hker_sub : Subsingleton (k ⊗[R] LinearMap.ker φ) := by
    let e_base : (k ⊗[R] (Fin r → R)) ≃ₗ[k] (k ⊗[R] Z) × (k ⊗[R] LinearMap.ker φ) :=
      (LinearEquiv.baseChange R k _ _ e_split).trans
        (prodRight R k k Z (LinearMap.ker φ))
    have hfr1 : finrank k (k ⊗[R] (Fin r → R)) = r := by
      rw [(zq3 R k r).finrank_eq, finrank_pi]
      simp
    have hfr2 : finrank k ((k ⊗[R] Z) × (k ⊗[R] LinearMap.ker φ)) =
        r + finrank k (k ⊗[R] LinearMap.ker φ) := by
      rw [finrank_prod]
    have hfr_eq : finrank k (k ⊗[R] LinearMap.ker φ) = 0 := by
      have h3 := e_base.finrank_eq
      rw [hfr1, hfr2] at h3
      omega
    exact finrank_zero_iff.mp hfr_eq
  have hker_sub' : Subsingleton (LinearMap.ker φ) :=
    zq12 hker_sub
  have hφ_inj : Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : (⟨v, hv⟩ : LinearMap.ker φ) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val h0
  exact ⟨r, ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩⟩
lemma zq0_of_ringEquiv {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] (e : A ≃+* B) :
    ∀ {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] {N : Type} [AddCommGroup N] [Module B N]
      (φ : M →+ N) (hbij : Bijective φ) (hsmul : ∀ (a : A) (m : M), φ (a • m) = e a • φ m),
      zq0 A n M → zq0 B n N
  | 0, M, _, _, N, _, _, φ, hbij, hsmul, ⟨_, _⟩ => by
    obtain ⟨r, ⟨eM⟩⟩ := exists_fin_equiv_of_projective_local (R := A) (Z := M)
    let ψ : (Fin r → B) ≃ₗ[B] N :=
      LinearEquiv.ofBijective
        { toFun := fun v => φ (eM (fun i => e.symm (v i)))
          map_add' := fun u v => by
            have h1 : (fun i => e.symm ((u + v) i)) = (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by
              ext i; simp
            rw [h1, map_add, map_add]
          map_smul' := fun b v => by
            have h1 : (fun i => e.symm ((b • v) i)) = e.symm b • (fun i => e.symm (v i)) := by
              ext i; simp
            rw [h1, map_smul, hsmul, e.apply_symm_apply, RingHom.id_apply] }
        ⟨fun u v huv => by
          have h1 := eM.injective (hbij.1 huv)
          ext i
          exact e.symm.injective (congrFun h1 i),
         fun y => by
          obtain ⟨m, rfl⟩ := hbij.2 y
          refine ⟨fun i => e (eM.symm m i), ?_⟩
          simp⟩
    exact zq8 ψ ⟨inferInstance, inferInstance⟩
  | m + 1, M, _, _, N, _, _, φ, hbij, hsmul, ⟨P, _, _, _, _, f, hf, hK⟩ => by
    obtain ⟨r, ⟨eP⟩⟩ := exists_fin_equiv_of_projective_local (R := A) (Z := P)
    let φP : P →+ (Fin r → B) :=
      { toFun := fun p i => e (eP.symm p i)
        map_zero' := by ext i; simp
        map_add' := fun x y => by ext i; simp }
    have hφP_bij : Bijective φP :=
      ⟨fun x y h => eP.symm.injective (by ext i; exact e.injective (congrFun h i)),
       fun q => ⟨eP (fun i => e.symm (q i)), by ext i; simp [φP]⟩⟩
    let g : (Fin r → B) →ₗ[B] N := Fintype.linearCombination B (fun i => φ (f (eP (Pi.single i 1))))
    have hgf (p : P) : g (φP p) = φ (f p) := by
      have hp : eP.symm p = ∑ i : Fin r, (eP.symm p i) • Pi.single i (1 : A) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hp' : p = ∑ i : Fin r, (eP.symm p i) • eP (Pi.single i 1) := by
        conv_lhs => rw [← eP.apply_symm_apply p, hp, map_sum]
        refine Finset.sum_congr rfl fun i _ => map_smul eP _ _
      conv_rhs => rw [hp', map_sum, map_sum]
      change (∑ i : Fin r, e (eP.symm p i) • φ (f (eP (Pi.single i 1)))) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul f, hsmul]
    have hg : Surjective g := fun y => by
      obtain ⟨m, rfl⟩ := hbij.2 y
      obtain ⟨p, rfl⟩ := hf m
      exact ⟨φP p, hgf p⟩
    let φK : LinearMap.ker f →+ LinearMap.ker g :=
      { toFun := fun ⟨p, hp⟩ => ⟨φP p, by rw [LinearMap.mem_ker, hgf p, LinearMap.mem_ker.mp hp, map_zero]⟩
        map_zero' := Subtype.ext φP.map_zero
        map_add' := fun x y => Subtype.ext (φP.map_add x.1 y.1) }
    have hφK_bij : Bijective φK :=
      ⟨fun x y h => Subtype.ext (hφP_bij.1 (congrArg Subtype.val h)),
       fun ⟨q, hq⟩ => by
        obtain ⟨p, rfl⟩ := hφP_bij.2 q
        have hp : p ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker]
          apply hbij.1
          rw [← hgf p, LinearMap.mem_ker.mp hq, map_zero]
        exact ⟨⟨p, hp⟩, rfl⟩⟩
    have hφK_smul (a : A) (x : LinearMap.ker f) : φK (a • x) = e a • φK x := by
      ext i
      change e ((eP.symm (a • x.1)) i) = (e a • φP x.1) i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rfl
    exact ⟨Fin r → B, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
      zq0_of_ringEquiv e φK hφK_bij hφK_smul hK⟩
lemma zq10_step {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx_ne : x ≠ 0) {n : ℕ}
    (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hquot : ∀ (W : Type) [AddCommGroup W] [Module (R ⧸ span ({x} : Set R)) W]
      [Module.Finite (R ⧸ span ({x} : Set R)) W], zq0 (R ⧸ span ({x} : Set R)) n W) :
    zq0 R (n + 1) N := by
  let I := span ({x} : Set R)
  have hI_le : I ≤ maximalIdeal R := span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hI_ne : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hI_le))
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let _ : IsLocalRing (R ⧸ I) :=
    of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨r₀, f₀, hf₀⟩ := zq5 (R := R) N
  let F₀ := Fin r₀ → R
  let K := LinearMap.ker f₀
  let _ : IsNoetherian R F₀ := isNoetherian_of_isNoetherianRing_of_finite R F₀
  let _ : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hK_reg : ∀ y : K, x • y = 0 → y = 0 := fun y hy => by
    ext i
    have hi : x * y.val i = 0 := congrFun (congrArg Subtype.val hy) i
    exact (mul_eq_zero.mp hi).resolve_left hx_ne
  have hdescent : ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (∀ y : M, x • y = 0 → y = 0) →
      zq0 (R ⧸ I) m ((R ⧸ I) ⊗[R] M) →
      zq0 R m M := by
    intro m
    induction m with
    | zero =>
      intro M _ _ _ hregM hresM
      obtain ⟨hfin_q, hproj_q⟩ := hresM
      obtain ⟨r, ⟨e_q⟩⟩ := exists_fin_equiv_of_projective_local (R := R ⧸ I) (Z := (R ⧸ I) ⊗[R] M)
      choose z hz using fun i : Fin r => zq13 I (e_q (Pi.single i 1))
      let φ : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R z
      have hbase_eq : LinearMap.baseChange (R ⧸ I) φ =
          e_q.toLinearMap.comp (zq3 R (R ⧸ I) r).toLinearMap := by
        apply LinearMap.restrictScalars_injective R
        apply TensorProduct.ext'
        intro c v
        change LinearMap.baseChange (R ⧸ I) φ (c ⊗ₜ[R] v) =
          e_q (zq3 R (R ⧸ I) r (c ⊗ₜ[R] v))
        rw [LinearMap.baseChange_tmul]
        have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv, map_sum]
        rw [tmul_sum]
        have h1 : ∀ i : Fin r, c ⊗ₜ[R] φ (v i • Pi.single i 1) =
            (c * Ideal.Quotient.mk I (v i)) • e_q (Pi.single i 1) := by
          intro i
          rw [map_smul, tmul_smul]
          have hφi : φ (Pi.single i 1) = z i := by
            simp [φ, Fintype.linearCombination_apply]
          rw [hφi]
          have hc : c ⊗ₜ[R] z i = c • ((1 : R ⧸ I) ⊗ₜ[R] z i) := by
            rw [smul_tmul', smul_eq_mul, mul_one]
          rw [hc, hz i, ← smul_assoc]
          congr 1
          rw [Algebra.smul_def, mul_comm]
          rfl
        simp_rw [h1, ← map_smul]
        rw [← map_sum]
        congr 1
        ext j
        simp [zq3, Finset.sum_apply, Pi.single_apply]
      have hbase_bij : Bijective (LinearMap.baseChange (R ⧸ I) φ) := by
        rw [hbase_eq]
        exact e_q.bijective.comp (zq3 R (R ⧸ I) r).bijective
      have hφ_surj : Surjective φ := by
        let C := M ⧸ LinearMap.range φ
        have htop : (⊤ : Submodule R C) ≤ maximalIdeal R • (⊤ : Submodule R C) := by
          intro u _
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ u
          obtain ⟨t, ht⟩ := hbase_bij.2 ((1 : R ⧸ I) ⊗ₜ[R] y)
          obtain ⟨v, rfl⟩ := zq13 I t
          have h0 : (1 : R ⧸ I) ⊗ₜ[R] (y - φ v) = 0 := by
            rw [tmul_sub, ← ht]; simp
          have hmemI : y - φ v ∈ I • (⊤ : Submodule R M) :=
            zq9 I h0
          have hmem_m : y - φ v ∈ maximalIdeal R • (⊤ : Submodule R M) :=
            Submodule.smul_mono_left hI_le hmemI
          have hmk0 : (LinearMap.range φ).mkQ (φ v) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
          have hmk : (LinearMap.range φ).mkQ y = (LinearMap.range φ).mkQ (y - φ v) := by
            rw [map_sub, hmk0, sub_zero]
          rw [hmk]
          refine Submodule.smul_induction_on hmem_m ?_ ?_
          · intro a ha m _
            rw [map_smul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          · intro m₁ m₂ hm₁ hm₂
            rw [map_add]
            exact Submodule.add_mem _ hm₁ hm₂
        have hbot : (⊤ : Submodule R C) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (⊤ : Submodule R C)
            (Module.Finite.fg_top) htop
            (jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
        intro y
        have h0 : (LinearMap.range φ).mkQ y = 0 := by
          have hmem : (LinearMap.range φ).mkQ y ∈ (⊥ : Submodule R C) := hbot ▸ Submodule.mem_top
          simpa using hmem
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      have hker_le : LinearMap.ker φ ≤ maximalIdeal R • LinearMap.ker φ := by
        intro v hv
        have h0 : LinearMap.baseChange (R ⧸ I) φ ((1 : R ⧸ I) ⊗ₜ[R] v) = 0 := by
          rw [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hv, tmul_zero]
        have h1 : (1 : R ⧸ I) ⊗ₜ[R] v = 0 := hbase_bij.1 (h0.trans (map_zero _).symm)
        have hcoord (i : Fin r) : v i ∈ I := by
          have hev := congrFun (congrArg (zq3 R (R ⧸ I) r) h1) i
          simp only [zq3, map_zero, Pi.zero_apply] at hev
          change (1 : R ⧸ I) * Ideal.Quotient.mk I (v i) = 0 at hev
          rw [one_mul] at hev
          exact Ideal.Quotient.eq_zero_iff_mem.mp hev
        choose w hw using fun i : Fin r => mem_span_singleton.mp (hcoord i)
        have hv_eq : v = x • w := by ext i; exact hw i
        have hw_ker : w ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker]
          apply hregM (φ w)
          rw [← map_smul, ← hv_eq]
          exact LinearMap.mem_ker.mp hv
        rw [hv_eq]
        exact Submodule.smul_mem_smul hx hw_ker
      have hker_bot : LinearMap.ker φ = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (LinearMap.ker φ)
          (IsNoetherian.noetherian _) hker_le
          (jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).ge
      have hφ_inj : Injective φ := LinearMap.ker_eq_bot.mp hker_bot
      exact zq8 (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
        ⟨inferInstance, inferInstance⟩
    | succ k ihk =>
      intro M _ _ _ hregM hresM
      obtain ⟨r, g, hg⟩ := zq5 (R := R) M
      let G := Fin r → R
      let L := LinearMap.ker g
      let _ : IsNoetherian R G := isNoetherian_of_isNoetherianRing_of_finite R G
      let _ : Module.Finite R L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      have hL_reg : ∀ y : L, x • y = 0 → y = 0 := fun y hy => by
        ext i
        have hi : x * y.val i = 0 := congrFun (congrArg Subtype.val hy) i
        exact (mul_eq_zero.mp hi).resolve_left hx_ne
      let gq : ((R ⧸ I) ⊗[R] G) →ₗ[R ⧸ I] ((R ⧸ I) ⊗[R] M) := LinearMap.baseChange (R ⧸ I) g
      have hgq_surj : Surjective gq := LinearMap.lTensor_surjective (R ⧸ I) hg
      let _ : Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] G) :=
        Module.Finite.equiv (zq3 R (R ⧸ I) r).symm
      let _ : Projective (R ⧸ I) ((R ⧸ I) ⊗[R] G) :=
        Projective.of_equiv (zq3 R (R ⧸ I) r).symm
      have hker_gq : zq0 (R ⧸ I) k (LinearMap.ker gq) :=
        hasFiniteProjRes_ker_of_succ k ((R ⧸ I) ⊗[R] M) ((R ⧸ I) ⊗[R] G) gq hgq_surj hresM
      let ιq : ((R ⧸ I) ⊗[R] L) →ₗ[R ⧸ I] LinearMap.ker gq :=
        LinearMap.codRestrict (LinearMap.ker gq) (LinearMap.baseChange (R ⧸ I) L.subtype) (fun t => by
          rw [LinearMap.mem_ker]
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul c y =>
            simp only [LinearMap.baseChange_tmul, Submodule.coe_subtype, gq]
            rw [LinearMap.mem_ker.mp y.property, tmul_zero]
          | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂])
      have hιq_bij : Bijective ιq := by
        constructor
        · rw [injective_iff_map_eq_zero]
          intro t ht
          obtain ⟨y, rfl⟩ := zq13 I t
          have h0 : (1 : R ⧸ I) ⊗ₜ[R] y.val = 0 := congrArg Subtype.val ht
          have hcoord (i : Fin r) : y.val i ∈ I := by
            have hev := congrFun (congrArg (zq3 R (R ⧸ I) r) h0) i
            simp only [zq3, map_zero, Pi.zero_apply] at hev
            change (1 : R ⧸ I) * Ideal.Quotient.mk I (y.val i) = 0 at hev
            rw [one_mul] at hev
            exact Ideal.Quotient.eq_zero_iff_mem.mp hev
          choose w hw using fun i : Fin r => mem_span_singleton.mp (hcoord i)
          have hy_eq : y.val = x • w := by ext i; exact hw i
          have hw_L : w ∈ L := by
            rw [LinearMap.mem_ker]
            apply hregM (g w)
            rw [← map_smul, ← hy_eq]
            exact LinearMap.mem_ker.mp y.property
          have hy' : y = x • ⟨w, hw_L⟩ := Subtype.ext hy_eq
          rw [hy', ← smul_tmul]
          have hx0 : x • (1 : R ⧸ I) = 0 := by
            rw [Algebra.smul_def, mul_one]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
          rw [hx0, zero_tmul]
        · rintro ⟨u, hu⟩
          obtain ⟨v, rfl⟩ := zq13 I u
          have h0 : (1 : R ⧸ I) ⊗ₜ[R] g v = 0 := LinearMap.mem_ker.mp hu
          have hmemI : g v ∈ I • (⊤ : Submodule R M) :=
            zq9 I h0
          have hex_m : ∃ m : M, x • m = g v := by
            refine Submodule.smul_induction_on hmemI ?_ ?_
            · intro a ha m _
              obtain ⟨c, rfl⟩ := mem_span_singleton.mp ha
              exact ⟨c • m, by rw [smul_smul]⟩
            · rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
              exact ⟨m₁ + m₂, by rw [smul_add]⟩
          obtain ⟨m, hm⟩ := hex_m
          obtain ⟨w, rfl⟩ := hg m
          have hv_mem : v - x • w ∈ L := by
            rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
          refine ⟨(1 : R ⧸ I) ⊗ₜ[R] ⟨v - x • w, hv_mem⟩, Subtype.ext ?_⟩
          change (1 : R ⧸ I) ⊗ₜ[R] (v - x • w) = (1 : R ⧸ I) ⊗ₜ[R] v
          rw [tmul_sub, ← smul_tmul]
          have hx0 : x • (1 : R ⧸ I) = 0 := by
            rw [Algebra.smul_def, mul_one]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span rfl)
          rw [hx0, zero_tmul, sub_zero]
      have hresL : zq0 (R ⧸ I) k ((R ⧸ I) ⊗[R] L) :=
        zq8 (LinearEquiv.ofBijective ιq hιq_bij).symm hker_gq
      exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, g, hg,
        ihk L hL_reg hresL⟩
  let _ : Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] K) :=
    zq16 (R := R) (S := R ⧸ I) K
  have hK_q : zq0 (R ⧸ I) n ((R ⧸ I) ⊗[R] K) := hquot ((R ⧸ I) ⊗[R] K)
  have hK_res : zq0 R n K := hdescent n K hK_reg hK_q
  exact ⟨F₀, inferInstance, inferInstance, inferInstance, inferInstance, f₀, hf₀, hK_res⟩
theorem zq10 (K₀ : Type) [Field K₀] :
    ∀ (d : ℕ) (N : Type) [AddCommGroup N] [Module (SerrePositivity.z0 K₀ d) N]
      [Module.Finite (SerrePositivity.z0 K₀ d) N],
      zq0 (SerrePositivity.z0 K₀ d) d N := by
  intro d
  induction d with
  | zero =>
    intro N _ _ _
    change zq0 K₀ 0 N
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    intro N _ _ _
    let B := SerrePositivity.z0 K₀ n
    refine zq10_step (R := SerrePositivity.z0 K₀ (n + 1)) (x := (PowerSeries.X : PowerSeries B))
      SerrePositivity.z4 PowerSeries.X_ne_zero N ?_
    intro W _ _ _
    let I : Ideal (PowerSeries B) := span ({(PowerSeries.X : PowerSeries B)} : Set (PowerSeries B))
    have hker_cc : RingHom.ker (PowerSeries.constantCoeff (R := B)) = I := by
      ext f
      rw [RingHom.mem_ker]
      constructor
      · intro hf
        simpa [I] using SerrePositivity.z6 1 f (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; simpa using hf)
      · intro hf
        obtain ⟨q, rfl⟩ := mem_span_singleton.mp hf
        change PowerSeries.constantCoeff (PowerSeries.X * q) = 0
        simp
    let eB : B ≃+* (PowerSeries B ⧸ I) :=
      ((Ideal.quotEquivOfEq hker_cc.symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := PowerSeries.constantCoeff (R := B))
          (fun b => ⟨PowerSeries.C b, PowerSeries.constantCoeff_C b⟩))).symm
    let W_B : Type := W
    let _ : AddCommGroup W_B := inferInstanceAs (AddCommGroup W)
    let _ : Module B W_B := Module.compHom W eB.toRingHom
    have hfinWB : Module.Finite B W_B := by
      obtain ⟨s, hs⟩ := ‹Module.Finite (PowerSeries B ⧸ I) W›
      refine ⟨s, eq_top_iff.mpr fun w _ => ?_⟩
      have hw : w ∈ Submodule.span (PowerSeries B ⧸ I) (s : Set W) := by rw [hs]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro y hy; exact Submodule.subset_span hy
      · exact Submodule.zero_mem _
      · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
      · intro c y _ hy
        obtain ⟨b, rfl⟩ := eB.surjective c
        exact Submodule.smul_mem (Submodule.span B (s : Set W_B)) b hy
    exact zq0_of_ringEquiv eB (AddMonoidHom.id W) bijective_id (fun _ _ => rfl) (ih W_B)
end FiniteProjRes
section TorLES
lemma zq15 {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    ∀ (d : ℕ) (N : Type) [AddCommGroup N] [Module R N],
      zq0 R d N → ∀ i : ℕ, d < i → Subsingleton (SerrePositivity.z56 R M N i) := by
  intro d
  induction d with
  | zero =>
    intro N _ _ hres i hi
    obtain ⟨_, hproj⟩ := hres
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact SerrePositivity.z61 M N k
  | succ m ih =>
    intro N _ _ hres i hi
    obtain ⟨P, _, _, _, hprojP, f, hf, hK⟩ := hres
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨δ, hδ_ex, _, hp_ex⟩ := SerrePositivity.z63 M (LinearMap.ker f).subtype f
      (LinearMap.ker f).injective_subtype hf (by simp)
    have hK_sub : Subsingleton (SerrePositivity.z56 R M (LinearMap.ker f) k) := ih _ hK k (by omega)
    have hP_sub : Subsingleton (SerrePositivity.z56 R M P (k + 1)) := SerrePositivity.z61 M P k
    refine ⟨fun x y => ?_⟩
    have h0 : δ k (x - y) = 0 := Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := (hp_ex k (x - y)).mp h0
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
lemma tor_finite_of_hasFiniteProjRes {R : Type} [CommRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∀ (d : ℕ) (N : Type) [AddCommGroup N] [Module R N],
      zq0 R d N → ∀ i : ℕ, Module.Finite R (SerrePositivity.z56 R M N i) := by
  intro d
  induction d with
  | zero =>
    intro N _ _ hres i
    obtain ⟨hfin, hproj⟩ := hres
    cases i with
    | zero =>
      let _ : Module.Finite R (M ⊗[R] N) := inferInstance
      exact Module.Finite.equiv (SerrePositivity.z59 R M N).symm
    | succ k =>
      have _ : Subsingleton (SerrePositivity.z56 R M N (k + 1)) := SerrePositivity.z61 M N k
      exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun (x : SerrePositivity.z56 R M N (k + 1)) => by
        rw [Subsingleton.elim x 0]; exact zero_mem _⟩⟩
  | succ m ih =>
    intro N _ _ hres i
    obtain ⟨P, _, _, hfinP, hprojP, f, hf, hK⟩ := hres
    cases i with
    | zero =>
      let _ : Module.Finite R N := Module.Finite.of_surjective f hf
      let _ : Module.Finite R (M ⊗[R] N) := inferInstance
      exact Module.Finite.equiv (SerrePositivity.z59 R M N).symm
    | succ k =>
      obtain ⟨δ, _, _, hp_ex⟩ := SerrePositivity.z63 M (LinearMap.ker f).subtype f
        (LinearMap.ker f).injective_subtype hf (by simp)
      have _ : Subsingleton (SerrePositivity.z56 R M P (k + 1)) := SerrePositivity.z61 M P k
      have hδ_inj : Injective (δ k) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨z, hz⟩ := (hp_ex k x).mp hx
        rw [Subsingleton.elim z 0, map_zero] at hz
        exact hz.symm
      have _ : Module.Finite R (SerrePositivity.z56 R M (LinearMap.ker f) k) := ih _ hK k
      let _ : IsNoetherian R (SerrePositivity.z56 R M (LinearMap.ker f) k) :=
        isNoetherian_of_isNoetherianRing_of_finite R _
      let e : SerrePositivity.z56 R M N (k + 1) ≃ₗ[R] LinearMap.range (δ k) :=
        LinearEquiv.ofInjective (δ k) hδ_inj
      let _ : Module.Finite R (LinearMap.range (δ k)) :=
        Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
      exact Module.Finite.equiv e.symm
lemma tor_smul_eq_zero_right {R : Type} [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {b : R} (hb : ∀ n : N, b • n = 0) (i : ℕ) (x : SerrePositivity.z56 R M N i) : b • x = 0 := by
  rw [← SerrePositivity.z64 M N b i x]
  have h0 : (b • LinearMap.id : N →ₗ[R] N) = (0 : R) • LinearMap.id := by ext n; simp [hb n]
  rw [h0, SerrePositivity.z64 M N 0 i x, zero_smul]
lemma tor_smul_eq_zero_left {R : Type} [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {a : R} (ha : ∀ m : M, a • m = 0) (i : ℕ) (x : SerrePositivity.z56 R M N i) : a • x = 0 := by
  obtain ⟨e⟩ := SerrePositivity.z71 (R := R) i M N
  apply e.injective
  rw [map_smul, map_zero]
  exact tor_smul_eq_zero_right N M ha i (e x)
lemma length_ne_top_of_annihilated_radical_eq_maximalIdeal
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {I : Ideal S} (hI : I.radical = maximalIdeal S)
    {X : Type} [AddCommGroup X] [Module S X] [Module.Finite S X]
    (hann : ∀ a ∈ I, ∀ x : X, a • x = 0) :
    length S X ≠ ⊤ := by
  rw [Module.length_ne_top_iff]
  refine SerrePositivity.z119 ?_
  by_cases htop : Module.annihilator S X = ⊤
  · right
    have h1 : (1 : S) ∈ Module.annihilator S X := htop ▸ Submodule.mem_top
    exact ⟨fun x y => by
      have hx := Module.mem_annihilator.mp h1 x
      have hy := Module.mem_annihilator.mp h1 y
      simpa using hx.trans hy.symm⟩
  · left
    refine le_antisymm ?_ ?_
    · exact (IsLocalRing.maximalIdeal.isMaximal S).isPrime.radical_le_iff.mpr
        (IsLocalRing.le_maximalIdeal htop)
    · rw [← hI]
      exact Ideal.radical_mono fun a ha => Module.mem_annihilator.mpr (hann a ha)
end TorLES
section ChangeOfRings
lemma length_nat_add_of_exact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Injective f) (hg : Surjective g) (hex : Exact f g)
    (hA : length R A ≠ ⊤) (hC : length R C ≠ ⊤) :
    length R B ≠ ⊤ ∧
      (length R B).toNat = (length R A).toNat + (length R C).toNat := by
  have heq := length_eq_add_of_exact f g hf hg hex
  rw [← ENat.natCast_toNat hA, ← ENat.natCast_toNat hC, ← Nat.cast_add] at heq
  rw [heq]
  exact ⟨ENat.natCast_ne_top _, ENat.toNat_natCast _⟩
lemma zq7 {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Exact f g)
    (hA : length R A ≠ ⊤) (hC : length R C ≠ ⊤) :
    length R B ≠ ⊤ ∧
      length R (LinearMap.range f) ≠ ⊤ ∧
      length R (LinearMap.range g) ≠ ⊤ ∧
      (length R B).toNat =
        (length R (LinearMap.range f)).toNat +
          (length R (LinearMap.range g)).toNat := by
  have hrf_le : length R (LinearMap.range f) ≤ length R A :=
    length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hrf_fin : length R (LinearMap.range f) ≠ ⊤ :=
    ne_top_of_le_ne_top hA hrf_le
  have hrg_le : length R (LinearMap.range g) ≤ length R C :=
    length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hrg_fin : length R (LinearMap.range g) ≠ ⊤ :=
    ne_top_of_le_ne_top hC hrg_le
  have hker_eq : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
  have hkeq : length R (LinearMap.ker g) = length R (LinearMap.range f) :=
    (LinearEquiv.ofEq _ _ hker_eq).length_eq
  have hker_fin : length R (LinearMap.ker g) ≠ ⊤ := hkeq ▸ hrf_fin
  have hB := length_nat_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    (Submodule.subtype_injective _) g.surjective_rangeRestrict
    (fun b => by
      constructor
      · intro hb
        have hb0 : g b = 0 := congrArg Subtype.val hb
        exact ⟨⟨b, hb0⟩, rfl⟩
      · rintro ⟨⟨b, hb⟩, rfl⟩
        exact Subtype.ext hb)
    hker_fin hrg_fin
  refine ⟨hB.1, hrf_fin, hrg_fin, ?_⟩
  rw [hB.2, hkeq]
end ChangeOfRings
section SESAdditivity
private lemma zq6
    (K : Type) [Field K] (d : ℕ)
    (N A : Type) [AddCommGroup N] [Module (SerrePositivity.z0 K d) N] [Module.Finite (SerrePositivity.z0 K d) N]
    [AddCommGroup A] [Module (SerrePositivity.z0 K d) A] [Module.Finite (SerrePositivity.z0 K d) A]
    (hfin : IsFiniteLength (SerrePositivity.z0 K d) (N ⊗[SerrePositivity.z0 K d] A)) (i : ℕ) :
    length (SerrePositivity.z0 K d) (SerrePositivity.z56 (SerrePositivity.z0 K d) N A i) ≠ ⊤ := by
  let R := SerrePositivity.z0 K d
  have hresA : zq0 R d A := zq10 K d A
  let _ : Module.Finite R (SerrePositivity.z56 R N A i) :=
    tor_finite_of_hasFiniteProjRes N d A hresA i
  let J : Ideal R := annihilator R N ⊔ annihilator R A
  have hann : ∀ r ∈ J, ∀ x : SerrePositivity.z56 R N A i, r • x = 0 := by
    intro r hr x
    rw [Submodule.mem_sup] at hr
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    rw [add_smul,
      tor_smul_eq_zero_left N A (mem_annihilator.mp hu) i x,
      tor_smul_eq_zero_right N A (mem_annihilator.mp hv) i x,
      add_zero]
  by_cases hJtop : J = ⊤
  · have h1 : (1 : R) ∈ J := hJtop ▸ Submodule.mem_top
    have _ : Subsingleton (SerrePositivity.z56 R N A i) :=
      ⟨fun x y => by
        have hx := hann 1 h1 x
        have hy := hann 1 h1 y
        rw [one_smul] at hx hy
        exact hx.trans hy.symm⟩
    simp
  · have hJrad : J.radical = maximalIdeal R := by
      refine le_antisymm ?_ ?_
      · exact (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
          (le_maximalIdeal hJtop)
      · rw [radical_eq_sInf]
        refine le_sInf ?_
        rintro p ⟨hJp, hp⟩
        let q : PrimeSpectrum R := ⟨p, hp⟩
        have hqN : q ∈ support R N :=
          (mem_support_iff_of_finite (R := R) (M := N) (p := q)).mpr
            (le_sup_left.trans hJp)
        have hqA : q ∈ support R A :=
          (mem_support_iff_of_finite (R := R) (M := A) (p := q)).mpr
            (le_sup_right.trans hJp)
        have hqNA : q ∈ support R (N ⊗[R] A) :=
          SerrePositivity.mem_support_tensorProduct_of_mem hqN hqA
        have hqc : q = closedPoint R :=
          Set.mem_singleton_iff.mp (SerrePositivity.support_subset_closedPoint_of_isFiniteLength hfin hqNA)
        have hp_eq : p = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hqc
        exact hp_eq.symm.le
    exact length_ne_top_of_annihilated_radical_eq_maximalIdeal hJrad hann
private lemma zq17
    (K : Type) [Field K] (d : ℕ)
    (N A : Type) [AddCommGroup N] [Module (SerrePositivity.z0 K d) N]
    [AddCommGroup A] [Module (SerrePositivity.z0 K d) A] [Module.Finite (SerrePositivity.z0 K d) A] :
    intersectionMultiplicity (SerrePositivity.z0 K d) N A =
      ∑ n ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ n * ((length (SerrePositivity.z0 K d) (SerrePositivity.z56 (SerrePositivity.z0 K d) N A n)).toNat : ℤ) := by
  let R := SerrePositivity.z0 K d
  have hres : zq0 R d A := zq10 K d A
  unfold intersectionMultiplicity
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  intro i hi
  simp only [mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
  by_contra hle
  have hlt : d < i := by omega
  have _ : Subsingleton (SerrePositivity.z56 R N A i) :=
    zq15 N d A hres i hlt
  exact hi (by simp)
theorem serre_h2_right
    (K : Type) [Field K] (d : ℕ)
    (M₁ M₂ M₃ N : Type)
    [AddCommGroup M₁] [Module (SerrePositivity.z0 K d) M₁] [Module.Finite (SerrePositivity.z0 K d) M₁]
    [AddCommGroup M₂] [Module (SerrePositivity.z0 K d) M₂] [Module.Finite (SerrePositivity.z0 K d) M₂]
    [AddCommGroup M₃] [Module (SerrePositivity.z0 K d) M₃] [Module.Finite (SerrePositivity.z0 K d) M₃]
    [AddCommGroup N] [Module (SerrePositivity.z0 K d) N] [Module.Finite (SerrePositivity.z0 K d) N]
    (f : M₁ →ₗ[SerrePositivity.z0 K d] M₂) (g : M₂ →ₗ[SerrePositivity.z0 K d] M₃)
    (hf : Injective f) (hfg : Exact f g) (hg : Surjective g)
    (hfin : IsFiniteLength (SerrePositivity.z0 K d) (M₂ ⊗[SerrePositivity.z0 K d] N)) :
    intersectionMultiplicity (SerrePositivity.z0 K d) N M₂ =
      intersectionMultiplicity (SerrePositivity.z0 K d) N M₁ +
        intersectionMultiplicity (SerrePositivity.z0 K d) N M₃ := by
  let R := SerrePositivity.z0 K d
  have hfin1 : IsFiniteLength R (M₁ ⊗[R] N) := OMA_SerreEqChar.isFiniteLength_tensor_of_injective f hf hfin
  have hfin3 : IsFiniteLength R (M₃ ⊗[R] N) := OMA_SerreEqChar.isFiniteLength_tensor_of_surjective g hg hfin
  have hfinN1 : IsFiniteLength R (N ⊗[R] M₁) := (TensorProduct.comm R M₁ N).isFiniteLength hfin1
  have hfinN2 : IsFiniteLength R (N ⊗[R] M₂) := (TensorProduct.comm R M₂ N).isFiniteLength hfin
  have hfinN3 : IsFiniteLength R (N ⊗[R] M₃) := (TensorProduct.comm R M₃ N).isFiniteLength hfin3
  have hL1 : ∀ i, length R (SerrePositivity.z56 R N M₁ i) ≠ ⊤ := zq6 K d N M₁ hfinN1
  have hL2 : ∀ i, length R (SerrePositivity.z56 R N M₂ i) ≠ ⊤ := zq6 K d N M₂ hfinN2
  have hL3 : ∀ i, length R (SerrePositivity.z56 R N M₃ i) ≠ ⊤ := zq6 K d N M₃ hfinN3
  have hip : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hfg).symm
  obtain ⟨δ, hδ_f, hf_g, hg_δ⟩ := SerrePositivity.z63 N f g hf hg hip
  have hg0_surj : Surjective (SerrePositivity.z57 N g 0) := by
    intro y
    obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective N hg (SerrePositivity.z59 R N M₃ y)
    refine ⟨(SerrePositivity.z59 R N M₂).symm t, ?_⟩
    apply (SerrePositivity.z59 R N M₃).injective
    rw [SerrePositivity.z60, LinearEquiv.apply_symm_apply, ht]
  let a (i : ℕ) : ℤ := ((length R (SerrePositivity.z56 R N M₁ i)).toNat : ℤ)
  let b (i : ℕ) : ℤ := ((length R (SerrePositivity.z56 R N M₂ i)).toNat : ℤ)
  let c (i : ℕ) : ℤ := ((length R (SerrePositivity.z56 R N M₃ i)).toNat : ℤ)
  let r (k : ℕ) : ℤ := ((length R (LinearMap.range (δ k))).toNat : ℤ)
  have h0 : b 0 - (a 0 + c 0) = - r 0 := by
    have hA0 := zq7 (δ 0) (SerrePositivity.z57 N f 0) (hδ_f 0) (hL3 1) (hL2 0)
    have hB0 := zq7 (SerrePositivity.z57 N f 0) (SerrePositivity.z57 N g 0) (hf_g 0) (hL1 0) (hL3 0)
    have hrg0 : length R (LinearMap.range (SerrePositivity.z57 N g 0)) =
        length R (SerrePositivity.z56 R N M₃ 0) :=
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg0_surj)).length_eq
    have hrg0_nat : (length R (LinearMap.range (SerrePositivity.z57 N g 0))).toNat =
        (length R (SerrePositivity.z56 R N M₃ 0)).toNat := congrArg ENat.toNat hrg0
    dsimp only [a, b, c, r, R] at *
    omega
  have hstep (m : ℕ) : b (m + 1) - (a (m + 1) + c (m + 1)) = - r (m + 1) - r m := by
    have hCm := zq7 (SerrePositivity.z57 N g (m + 1)) (δ m) (hg_δ m) (hL2 (m + 1)) (hL1 m)
    have hBm := zq7 (SerrePositivity.z57 N f (m + 1)) (SerrePositivity.z57 N g (m + 1))
      (hf_g (m + 1)) (hL1 (m + 1)) (hL3 (m + 1))
    have hAm := zq7 (δ (m + 1)) (SerrePositivity.z57 N f (m + 1))
      (hδ_f (m + 1)) (hL3 (m + 2)) (hL2 (m + 1))
    dsimp only [a, b, c, r, R] at *
    omega
  have htele (k : ℕ) :
      ∑ n ∈ Finset.range (k + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) =
        (-1 : ℤ) ^ (k + 1) * r k := by
    induction k with
    | zero =>
      rw [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
      exact h0
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hstep m]
      have hp : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [hp]
      ring
  have hrd : r d = 0 := by
    have hres3 : zq0 R d M₃ := zq10 K d M₃
    have _ : Subsingleton (SerrePositivity.z56 R N M₃ (d + 1)) :=
      zq15 N d M₃ hres3 (d + 1) (Nat.lt_succ_self d)
    have _ : Subsingleton (LinearMap.range (δ d)) :=
      ⟨fun ⟨_, ⟨u, hu⟩⟩ ⟨_, ⟨v, hv⟩⟩ =>
        Subtype.ext (hu.symm.trans ((congrArg (δ d) (Subsingleton.elim u v)).trans hv))⟩
    simp [r]
  have hsum0 : ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) = 0 := by
    rw [htele d, hrd, mul_zero]
  rw [zq17 K d N M₂, zq17 K d N M₁, zq17 K d N M₃]
  change ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * b n =
    (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * a n) +
    (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * c n)
  have hlin :
      (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * b n) -
      ((∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * a n) +
       (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * c n)) =
      ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  linarith
theorem serre_h2_main : OMA_SerreEqChar.H2 := by
  intro K _ d M₁ M₂ M₃ N _ _ _ _ _ _ _ _ _ _ _ _ f g hf hfg hg hfin
  have hright := serre_h2_right K d M₁ M₂ M₃ N f g hf hfg hg hfin
  refine ⟨?_, hright⟩
  rw [SerrePositivity.z72 M₂ N, SerrePositivity.z72 M₁ N, SerrePositivity.z72 M₃ N]
  exact hright
end SESAdditivity
end SerreTorSESAdditivity
end
section
open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing
private lemma supportDim_eq_max_of_exact
    {T : Type} [CommRing T]
    {L₁ L₂ L₃ : Type} [AddCommGroup L₁] [Module T L₁] [AddCommGroup L₂] [Module T L₂]
    [AddCommGroup L₃] [Module T L₃]
    (f : L₁ →ₗ[T] L₂) (g : L₂ →ₗ[T] L₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.supportDim T L₂ = max (Module.supportDim T L₁) (Module.supportDim T L₃) := by
  apply le_antisymm
  · by_cases hsub : Subsingleton L₂
    · rw [Module.supportDim_eq_bot_of_subsingleton]; exact bot_le
    have hnt : Nontrivial L₂ := not_subsingleton_iff_nontrivial.mp hsub
    have _ : Nonempty (Module.support T L₂) :=
      (Module.nonempty_support_of_nontrivial (R := T) (M := L₂)).to_subtype
    have hsupp := Module.support_of_exact hfg hf hg
    rw [Module.supportDim, Order.krullDim_eq_iSup_length]
    have hle : ∀ l : LTSeries (Module.support T L₂),
        (l.length : WithBot ℕ∞) ≤ max (Module.supportDim T L₁) (Module.supportDim T L₃) := by
      intro l
      have h0 : (l 0).1 ∈ Module.support T L₁ ∪ Module.support T L₃ := by
        rw [← hsupp]; exact (l 0).2
      rcases h0 with h1 | h3
      · have hall : ∀ k : Fin (l.length + 1), (l k).1 ∈ Module.support T L₁ := fun k =>
          Module.mem_support_mono (l.monotone (Fin.zero_le k)) h1
        let l₁ : LTSeries (Module.support T L₁) := {
          length := l.length
          toFun := fun k => ⟨(l k).1, hall k⟩
          step := fun i => l.step i
        }
        have _ : Nonempty (Module.support T L₁) := ⟨l₁ 0⟩
        refine le_trans ?_ (le_max_left _ _)
        rw [Module.supportDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun p : LTSeries (Module.support T L₁) => (p.length : ℕ∞)) l₁)
      · have hall : ∀ k : Fin (l.length + 1), (l k).1 ∈ Module.support T L₃ := fun k =>
          Module.mem_support_mono (l.monotone (Fin.zero_le k)) h3
        let l₃ : LTSeries (Module.support T L₃) := {
          length := l.length
          toFun := fun k => ⟨(l k).1, hall k⟩
          step := fun i => l.step i
        }
        have _ : Nonempty (Module.support T L₃) := ⟨l₃ 0⟩
        refine le_trans ?_ (le_max_right _ _)
        rw [Module.supportDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun p : LTSeries (Module.support T L₃) => (p.length : ℕ∞)) l₃)
    cases hm : max (Module.supportDim T L₁) (Module.supportDim T L₃) with
    | bot =>
      obtain ⟨x⟩ := (inferInstance : Nonempty (Module.support T L₂))
      have := hle (RelSeries.singleton _ x)
      rw [hm] at this
      exact absurd (le_bot_iff.mp this) (WithBot.coe_ne_bot)
    | coe c =>
      apply WithBot.coe_le_coe.mpr
      apply iSup_le
      intro l
      have := hle l
      rw [hm] at this
      exact WithBot.coe_le_coe.mp this
  · exact max_le (Module.supportDim_le_of_injective f hf) (Module.supportDim_le_of_surjective g hg)
private lemma prime_filtration_ind
    (T : Type) [CommRing T] [IsNoetherianRing T]
    (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (P_pred : ∀ (L : Type) [AddCommGroup L] [Module T L] [Module.Finite T L], Prop)
    (h_subsingleton : ∀ (L : Type) [AddCommGroup L] [Module T L] [Module.Finite T L],
      Subsingleton L → P_pred L)
    (h_iso : ∀ (L₁ L₂ : Type) [AddCommGroup L₁] [Module T L₁] [Module.Finite T L₁]
      [AddCommGroup L₂] [Module T L₂] [Module.Finite T L₂],
      (L₁ ≃ₗ[T] L₂) → P_pred L₁ → P_pred L₂)
    (h_ext : ∀ (L₁ L₂ L₃ : Type) [AddCommGroup L₁] [Module T L₁] [Module.Finite T L₁]
      [AddCommGroup L₂] [Module T L₂] [Module.Finite T L₂]
      [AddCommGroup L₃] [Module T L₃] [Module.Finite T L₃]
      (f : L₁ →ₗ[T] L₂) (g : L₂ →ₗ[T] L₃),
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      P_pred L₁ → P_pred L₃ → P_pred L₂)
    (h_prime : ∀ (Q : Ideal T) [Q.IsPrime], P_pred (T ⧸ Q)) :
    P_pred M := by
  let S : Set (Submodule T M) := { L | P_pred L }
  have hbot : (⊥ : Submodule T M) ∈ S := h_subsingleton _ inferInstance
  obtain ⟨L₀, hL₀_mem, hL₀_max⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian T M) S ⟨⊥, hbot⟩
  have htop : L₀ = ⊤ := by
    by_contra hne
    have hnt : Nontrivial (M ⧸ L₀) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ L₀)
    obtain ⟨Q, hQass, _⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing T x hx
    obtain ⟨hQp, y, hQy⟩ := (isAssociatedPrime_iff (R := T) (I := Q) (M := M ⧸ L₀)).mp hQass
    let _ : Q.IsPrime := hQp
    have hy0 : y ≠ 0 := by
      intro h0
      apply hQp.ne_top
      rw [hQy, h0]
      ext r; simp
    let smulMap : T →ₗ[T] (M ⧸ L₀) := LinearMap.toSpanSingleton T (M ⧸ L₀) y
    have hker : LinearMap.ker smulMap = Q := by
      rw [hQy]
      ext r
      simp [smulMap, Submodule.mem_colon_singleton]
    let eQ : (T ⧸ Q) ≃ₗ[T] Submodule.span T {y} :=
      (Submodule.quotEquivOfEq Q (LinearMap.ker smulMap) hker.symm).trans
        ((smulMap.quotKerEquivRange).trans
          (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range T (M ⧸ L₀) y).symm))
    let L₁ : Submodule T M := (Submodule.span T {y}).comap L₀.mkQ
    have hL₀_le : L₀ ≤ L₁ := by
      intro m hm
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L₀).mpr hm]
      exact Submodule.zero_mem _
    have hL₀_lt : L₀ < L₁ := by
      refine lt_of_le_of_ne hL₀_le ?_
      intro heq
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective L₀ y
      have hm1 : m ∈ L₁ := by rw [Submodule.mem_comap, hm]; exact Submodule.subset_span rfl
      rw [← heq] at hm1
      exact hy0 (hm.symm.trans ((Submodule.Quotient.mk_eq_zero L₀).mpr hm1))
    let f : L₀ →ₗ[T] L₁ := Submodule.inclusion hL₀_le
    let g0 : L₁ →ₗ[T] Submodule.span T {y} := {
      toFun := fun m => ⟨L₀.mkQ m.1, m.2⟩
      map_add' := fun a b => by ext; exact map_add L₀.mkQ a.1 b.1
      map_smul' := fun r a => by ext; exact map_smul L₀.mkQ r a.1
    }
    let g : L₁ →ₗ[T] (T ⧸ Q) := eQ.symm.toLinearMap.comp g0
    have hf : Function.Injective f := Submodule.inclusion_injective hL₀_le
    have hg0_surj : Function.Surjective g0 := by
      rintro ⟨z, hz⟩
      obtain ⟨m, hm⟩ := Submodule.mkQ_surjective L₀ z
      exact ⟨⟨m, by rw [Submodule.mem_comap, hm]; exact hz⟩, by ext; exact hm⟩
    have hg : Function.Surjective g := eQ.symm.surjective.comp hg0_surj
    have hfg : Function.Exact f g := by
      intro m
      constructor
      · intro hm
        have hg0 : g0 m = 0 := eQ.symm.injective (by simpa [g] using hm)
        have hmk : L₀.mkQ m.1 = 0 := congrArg Subtype.val hg0
        have hmL₀ : m.1 ∈ L₀ := (Submodule.Quotient.mk_eq_zero L₀).mp hmk
        exact ⟨⟨m.1, hmL₀⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        change eQ.symm (g0 (f a)) = 0
        have hg0 : g0 (f a) = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero L₀).mpr a.2)
        rw [hg0, map_zero]
    have hL₁_mem : L₁ ∈ S := h_ext L₀ L₁ (T ⧸ Q) f g hf hfg hg hL₀_mem (h_prime Q)
    exact hL₀_max L₁ hL₁_mem hL₀_lt
  have htop_mem : (⊤ : Submodule T M) ∈ S := htop ▸ hL₀_mem
  exact h_iso (⊤ : Submodule T M) M Submodule.topEquiv htop_mem
private lemma interMult_eq_zero_of_subsingleton_left
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    [Subsingleton M] :
    Module.intersectionMultiplicity T M N = 0 := by
  have hM := ModuleCat.isZero_of_subsingleton (ModuleCat.of T M)
  have hTor : ∀ i : ℕ, IsZero (((Tor (ModuleCat.{0} T) i).obj (ModuleCat.of T M)).obj
      (ModuleCat.of T N)) := fun i => by
    refine IsZero.of_iso ?_ ((projectiveResolution (ModuleCat.of T N)).isoLeftDerivedObj _ i)
    exact ShortComplex.isZero_homology_of_isZero_X₂ _
      (((tensoringRight (ModuleCat.{0} T)).obj _).map_isZero hM)
  unfold Module.intersectionMultiplicity
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  have := ModuleCat.isZero_iff_subsingleton.mp (hTor i)
  simp
private lemma interMult_eq_zero_of_subsingleton_right
    {T : Type} [CommRing T]
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    [Subsingleton N] :
    Module.intersectionMultiplicity T M N = 0 := by
  have hN := ModuleCat.isZero_of_subsingleton (ModuleCat.of T N)
  have hProj : Projective (ModuleCat.of T N) := hN.projective
  have hTor : ∀ i : ℕ, IsZero (((Tor (ModuleCat.{0} T) i).obj (ModuleCat.of T M)).obj
      (ModuleCat.of T N)) := fun i => by
    refine IsZero.of_iso ?_
      ((ProjectiveResolution.self (ModuleCat.of T N)).isoLeftDerivedObj _ i)
    have hX : IsZero (((ProjectiveResolution.self (ModuleCat.of T N)).complex).X i) := by
      cases i with
      | zero => exact hN
      | succ n => exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)
    exact ShortComplex.isZero_homology_of_isZero_X₂ _
      (((tensoringLeft (ModuleCat.{0} T)).obj (ModuleCat.of T M)).map_isZero hX)
  unfold Module.intersectionMultiplicity
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  have := ModuleCat.isZero_iff_subsingleton.mp (hTor i)
  simp
private lemma pos_of_iterPowerSeries_field (h2 : H2)
    (K : Type) [Field K]
    (n : ℕ)
    (M N : Type) [AddCommGroup M] [Module (SerrePositivity.z0 K n) M]
    [Module.Finite (SerrePositivity.z0 K n) M]
    [AddCommGroup N] [Module (SerrePositivity.z0 K n) N]
    [Module.Finite (SerrePositivity.z0 K n) N]
    (hfin : IsFiniteLength (SerrePositivity.z0 K n) (M ⊗[SerrePositivity.z0 K n] N))
    (hdim : Module.supportDim (SerrePositivity.z0 K n) M +
      Module.supportDim (SerrePositivity.z0 K n) N =
      ringKrullDim (SerrePositivity.z0 K n)) :
    0 < Module.intersectionMultiplicity (SerrePositivity.z0 K n) M N := by
  let T := SerrePositivity.z0 K n
  have hPrimeLeft : ∀ (P : Ideal T) [P.IsPrime]
      (L : Type) [AddCommGroup L] [Module T L] [Module.Finite T L],
      IsFiniteLength T ((T ⧸ P) ⊗[T] L) →
      0 ≤ Module.intersectionMultiplicity T (T ⧸ P) L ∧
      (ringKrullDim (T ⧸ P) + Module.supportDim T L = ringKrullDim T →
        0 < Module.intersectionMultiplicity T (T ⧸ P) L) := by
    intro P _ L _ _ _
    refine prime_filtration_ind T L
      (fun X _ _ _ =>
        IsFiniteLength T ((T ⧸ P) ⊗[T] X) →
        0 ≤ Module.intersectionMultiplicity T (T ⧸ P) X ∧
        (ringKrullDim (T ⧸ P) + Module.supportDim T X = ringKrullDim T →
          0 < Module.intersectionMultiplicity T (T ⧸ P) X))
      ?_ ?_ ?_ ?_
    · intro X _ _ _ hsub _
      refine ⟨?_, ?_⟩
      · rw [interMult_eq_zero_of_subsingleton_right]
      · intro hsum
        rw [Module.supportDim_eq_bot_of_subsingleton, WithBot.add_bot] at hsum
        have hne : ringKrullDim T ≠ ⊥ := by
          rw [← Module.supportDim_self_eq_ringKrullDim]
          exact Module.supportDim_ne_bot_of_nontrivial T T
        exact absurd hsum.symm hne
    · intro X₁ X₂ _ _ _ _ _ _ e hX₁ hfin₂
      have hfin₁ : IsFiniteLength T ((T ⧸ P) ⊗[T] X₁) :=
        (AlgebraTensorModule.congr (LinearEquiv.refl T _) e.symm).isFiniteLength hfin₂
      obtain ⟨hnn, hpos⟩ := hX₁ hfin₁
      rw [← interMult_congr (LinearEquiv.refl T (T ⧸ P)) e]
      refine ⟨hnn, fun hsum => hpos ?_⟩
      rwa [Module.supportDim_eq_of_equiv e]
    · intro X₁ X₂ X₃ _ _ _ _ _ _ _ _ _ f g hf hfg hg hX₁ hX₃ hfin₂
      have hfin₂' : IsFiniteLength T (X₂ ⊗[T] (T ⧸ P)) :=
        (TensorProduct.comm T (T ⧸ P) X₂).isFiniteLength hfin₂
      have hfin₁ : IsFiniteLength T ((T ⧸ P) ⊗[T] X₁) :=
        (TensorProduct.comm T X₁ (T ⧸ P)).isFiniteLength
          (isFiniteLength_tensor_of_injective f hf hfin₂')
      have hfin₃ : IsFiniteLength T ((T ⧸ P) ⊗[T] X₃) :=
        (TensorProduct.comm T X₃ (T ⧸ P)).isFiniteLength
          (isFiniteLength_tensor_of_surjective g hg hfin₂')
      obtain ⟨hnn₁, hpos₁⟩ := hX₁ hfin₁
      obtain ⟨hnn₃, hpos₃⟩ := hX₃ hfin₃
      have hadd := (h2 K n X₁ X₂ X₃ (T ⧸ P) f g hf hfg hg hfin₂').2
      rw [hadd]
      refine ⟨add_nonneg hnn₁ hnn₃, fun hsum => ?_⟩
      have hmax := supportDim_eq_max_of_exact f g hf hfg hg
      rcases le_total (Module.supportDim T X₁) (Module.supportDim T X₃) with hle | hle
      · rw [max_eq_right hle] at hmax
        rw [hmax] at hsum
        exact add_pos_of_nonneg_of_pos hnn₁ (hpos₃ hsum)
      · rw [max_eq_left hle] at hmax
        rw [hmax] at hsum
        exact add_pos_of_pos_of_nonneg (hpos₁ hsum) hnn₃
    · intro Q _
      rw [Module.supportDim_quotient_eq_ringKrullDim Q]
      exact SerrePositivity.iterPowerSeries_prime_quotients K n P Q
  have hGen : ∀ (L : Type) [AddCommGroup L] [Module T L] [Module.Finite T L],
      IsFiniteLength T (L ⊗[T] N) →
      0 ≤ Module.intersectionMultiplicity T L N ∧
      (Module.supportDim T L + Module.supportDim T N = ringKrullDim T →
        0 < Module.intersectionMultiplicity T L N) := by
    intro L _ _ _
    refine prime_filtration_ind T L
      (fun X _ _ _ =>
        IsFiniteLength T (X ⊗[T] N) →
        0 ≤ Module.intersectionMultiplicity T X N ∧
        (Module.supportDim T X + Module.supportDim T N = ringKrullDim T →
          0 < Module.intersectionMultiplicity T X N))
      ?_ ?_ ?_ ?_
    · intro X _ _ _ hsub _
      refine ⟨?_, ?_⟩
      · rw [interMult_eq_zero_of_subsingleton_left]
      · intro hsum
        rw [Module.supportDim_eq_bot_of_subsingleton, WithBot.bot_add] at hsum
        have hne : ringKrullDim T ≠ ⊥ := by
          rw [← Module.supportDim_self_eq_ringKrullDim]
          exact Module.supportDim_ne_bot_of_nontrivial T T
        exact absurd hsum.symm hne
    · intro X₁ X₂ _ _ _ _ _ _ e hX₁ hfin₂
      have hfin₁ : IsFiniteLength T (X₁ ⊗[T] N) :=
        (AlgebraTensorModule.congr e.symm (LinearEquiv.refl T _)).isFiniteLength hfin₂
      obtain ⟨hnn, hpos⟩ := hX₁ hfin₁
      rw [← interMult_congr e (LinearEquiv.refl T N)]
      refine ⟨hnn, fun hsum => hpos ?_⟩
      rwa [Module.supportDim_eq_of_equiv e]
    · intro X₁ X₂ X₃ _ _ _ _ _ _ _ _ _ f g hf hfg hg hX₁ hX₃ hfin₂
      have hfin₁ : IsFiniteLength T (X₁ ⊗[T] N) :=
        isFiniteLength_tensor_of_injective f hf hfin₂
      have hfin₃ : IsFiniteLength T (X₃ ⊗[T] N) :=
        isFiniteLength_tensor_of_surjective g hg hfin₂
      obtain ⟨hnn₁, hpos₁⟩ := hX₁ hfin₁
      obtain ⟨hnn₃, hpos₃⟩ := hX₃ hfin₃
      have hadd := (h2 K n X₁ X₂ X₃ N f g hf hfg hg hfin₂).1
      rw [hadd]
      refine ⟨add_nonneg hnn₁ hnn₃, fun hsum => ?_⟩
      have hmax := supportDim_eq_max_of_exact f g hf hfg hg
      rcases le_total (Module.supportDim T X₁) (Module.supportDim T X₃) with hle | hle
      · rw [max_eq_right hle] at hmax
        rw [hmax] at hsum
        exact add_pos_of_nonneg_of_pos hnn₁ (hpos₃ hsum)
      · rw [max_eq_left hle] at hmax
        rw [hmax] at hsum
        exact add_pos_of_pos_of_nonneg (hpos₁ hsum) hnn₃
    · intro P _ hfinP
      have hP := hPrimeLeft P N hfinP
      rw [Module.supportDim_quotient_eq_ringKrullDim P]
      exact hP
  exact (hGen M hfin).2 hdim
end
end
end OMA_SerreEqChar
theorem OMA.solution :
    type_of% @SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_equalCharacteristic := by
  intro R _ _ M N _ _ _ _ _ _ k _ _ h hdim
  have heqR : ((ringChar (IsLocalRing.ResidueField R) : ℕ) : R) = 0 := by
    let φ : k →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp (algebraMap k R)
    have hφ0 : φ ((ringChar (IsLocalRing.ResidueField R) : ℕ) : k) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero (IsLocalRing.ResidueField R) (ringChar (IsLocalRing.ResidueField R))
    have hk0 : ((ringChar (IsLocalRing.ResidueField R) : ℕ) : k) = 0 :=
      φ.injective (hφ0.trans (map_zero φ).symm)
    rw [← map_natCast (algebraMap k R), hk0, map_zero]
  obtain ⟨A, _, _, M₀, N₀, _, _, _, _, _, _, heqA, hfinA, hdimA, hinterA⟩ :=
    OMA_SerreEqChar.exists_countable_flat_descent R M N heqR h hdim
  obtain ⟨S, _, _, _, M₁, N₁, _, _, _, _, _, _, heqS, hfinS, hdimS, hinterS⟩ :=
    OMA_SerreEqChar.completion_reduction OMA_SerreEqChar.h1_proof A M₀ N₀ heqA hfinA hdimA
  obtain ⟨k₀, _, ⟨_⟩⟩ := OMA_SerreEqChar.exists_field_algebra_of_eqChar S heqS
  obtain ⟨K, _, n, ⟨e⟩⟩ := OMA_SerreEqChar.h3_proof S k₀
  let e' : SerrePositivity.z0 K n ≃+* S := (SerrePositivity.mvPowerSeriesIterEquiv K n).symm.trans e
  have hregT : IsRegularLocalRing (SerrePositivity.z0 K n) :=
    IsRegularLocalRing.of_ringEquiv e'.symm
  obtain ⟨M₂, N₂, _, _, _, _, _, _, hfinT, hdimT, hinterT⟩ :=
    OMA_SerreEqChar.ringEquiv_transport (SerrePositivity.z0 K n) S e' M₁ N₁ hfinS hdimS
  rw [hinterA, hinterS, hinterT]
  exact OMA_SerreEqChar.pos_of_iterPowerSeries_field
    OMA_SerreEqChar.SerreTorSESAdditivity.serre_h2_main K n M₂ N₂ hfinT hdimT
