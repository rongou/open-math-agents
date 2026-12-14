import FormalConjectures.ErdosProblems.«1109»
import Mathlib
/-!
Konyagin's upper bound for squarefree sumsets. Adapted from open-math-agents,
main at 2e79c4719b, under Apache-2.0:
  reductions/Erdos1109.erdos_1109.variants.konyagin_upper.R2.lean
  proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R2.H1.lean
  proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R2.H2.lean
The spacing argument is due to Konyagin, formalized by @yuka30240, with
the prime-counting estimate adapted from OrangeHeadz. The prime quadruple bound
follows Bombieri–Zannier, Petsche and Naccarato on curves with full rational
2-torsion. The analytic input is the large sieve for separated frequencies.
Retargeted to the problem's own id from the merged assembly
  proofs/Erdos1109.erdos_1109.R3.H1.lean (whose H1 is this statement by Iff.rfl).
-/


private theorem maxLeft {α : Type*} [LinearOrder α] {a b : α} : a ≤ max a b := le_max_left a b
private theorem maxRight {α : Type*} [LinearOrder α] {a b : α} : b ≤ max a b := le_max_right a b
private theorem minLeft {α : Type*} [LinearOrder α] {a b : α} : min a b ≤ a := min_le_left a b
private theorem minRight {α : Type*} [LinearOrder α] {a b : α} : min a b ≤ b := min_le_right a b

section
open _root_ renaming mul_le_mul_of_nonneg_right → mul_le_r, mul_le_mul_of_nonneg_left → mul_le_l
open Real (log log_pos rpow_add rpow_le_rpow rpow_nonneg)
open Nat (floor_le le_floor primeCounting)
open Complex (exp)
open Function (Injective)
namespace OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2

open Filter Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ D : Fin 4 → Fin 4 → ℤ,
    (∀ i j, D i j = -D j i ∧ (D i j).natAbs ≤ X^4) →
    (∀ i j, i ≠ j → D i j ≠ 0) → ∀ U : Finset (Fin 4 → ℕ),
    (∀ p ∈ U, Injective p ∧ (∀ i, (p i).Prime ∧ p i ≤ X) ∧
      ∀ i j k, (p i : ℤ)^2 * D j k - (p j : ℤ)^2 * D i k + (p k : ℤ)^2 * D i j = 0) →
    (U.card : ℝ) ≤ (X : ℝ)^η

def H2 : Prop :=
  ∀ (J : Finset (ℕ × ℕ)) (M : ℕ), 0 < M → ∀ A ⊆ Icc 1 M, ∀ α : ℕ × ℕ → ℝ,
    (∀ x ∈ J, 0 < α x ∧ α x < 1) →
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      1 / (M : ℝ) ≤ |α x - α y| ∧ 1 / (M : ℝ) ≤ 1 - |α x - α y|) →
    ∑ x ∈ J, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α x * a))‖ ^ 2 ≤
      8 * (M : ℝ) * A.card

lemma pack_bins {ι : Type*} [DecidableEq ι] (J : Finset ι) (bin : ι → ℕ) :
    ∃ (B : Finset ι) (color : ι → ℕ) (T : Finset (Fin 4 → ι)),
      B ⊆ J ∧ B.card ≤ T.card ∧
      (∀ t ∈ T, Injective t ∧ ∀ i, t i ∈ J ∧ bin (t i) = bin (t 0)) ∧
      (∀ u ∈ J \ B, color u < 3) ∧
      ∀ u ∈ J \ B, ∀ v ∈ J \ B, bin u = bin v → color u = color v → u = v := by
  classical
  let fiber (k : ℕ) := J.filter (fun u => bin u = k)
  let rank (k : ℕ) := Fintype.equivFin ↥(fiber k)
  let number (k : ℕ) (u : ι) := if h : u ∈ fiber k then (rank k ⟨u,h⟩).val else 0
  let color (u : ι) := number (bin u) u
  have own {u : ι} (hu : u ∈ J) : u ∈ fiber (bin u) := mem_filter.mpr ⟨hu,rfl⟩
  let B := J.filter (fun u => 3 ≤ color u)
  have witness (u : ι) (hu : u ∈ B) :
      ∃ t : Fin 4 → ι, t 3 = u ∧ Injective t ∧
        ∀ i, t i ∈ J ∧ bin (t i) = bin (t 0) := by
    obtain ⟨huJ, hu3⟩ := mem_filter.mp hu
    let k := bin u
    let r := rank k ⟨u,own huJ⟩
    have hr : 3 ≤ r.val := by simpa [color,number,own huJ,r,k] using hu3
    let ix (i : Fin 4) : Fin (Fintype.card ↥(fiber k)) :=
      if i.val < 3 then ⟨i.val, by omega⟩ else r
    have hix : Injective ix := by
      intro i j hij
      have he := congrArg Fin.val hij
      dsimp [ix] at he
      split_ifs at he <;> apply Fin.ext <;> simp_all <;> omega
    let t (i : Fin 4) : ι := ((rank k).symm (ix i)).val
    have ht (i : Fin 4) := mem_filter.mp ((rank k).symm (ix i)).property
    refine ⟨t, ?_, ?_, fun i => ⟨(ht i).1, (ht i).2.trans (ht 0).2.symm⟩⟩
    · simp [t,ix,r]
    · intro i j he
      exact hix ((rank k).symm.injective (Subtype.ext he))
  choose w hw using witness
  let T := B.attach.image (fun u => w u.val u.property)
  refine ⟨B,color,T, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · have hi : Injective (fun u : ↥B => w u.val u.property) := by
      intro u v he
      apply Subtype.ext
      exact (hw u.val u.property).1.symm.trans
        ((congrFun he 3).trans (hw v.val v.property).1)
    simp [T,card_image_of_injective _ hi]
  · intro t ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp ht
    exact (hw u.val u.property).2
  · intro u hu
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hu
    exact lt_of_not_ge (fun h => hout (mem_filter.mpr ⟨hin,h⟩))
  · intro u hu v hv hb hc
    have hu' := own (mem_sdiff.mp hu).1
    have hv' : v ∈ fiber (bin u) := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hb.symm⟩
    change number (bin u) u = number (bin v) v at hc
    rw [← hb] at hc
    simp only [number,dif_pos hu',dif_pos hv'] at hc
    exact congrArg Subtype.val ((rank _).injective (Fin.ext hc))

private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_l
        (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_r hconstant (by positivity)

lemma count_fibers {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (f : ι → κ) (B : ℝ)
    (h : ∀ k ∈ S.image f, ((S.filter (fun u => f u = k)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) * B := by
  have eq := sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
    (fun i hi => mem_image_of_mem _ hi) (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [← eq]
  simpa using sum_le_sum h

lemma count_patterns (η : ℝ) (hη : 0 < η) : ∀ᶠ X : ℕ in atTop,
    ∀ L : ℕ, 0 < L → L ≤ X^4 → ∀ S : Finset (Fin 4 → Fin 4 → ℤ),
    (∀ d ∈ S, (∀ i j, d i j = -d j i ∧ (d i j).natAbs ≤ L) ∧
      (∀ i j, i ≠ j → d i j ≠ 0) ∧
      d 0 1 * d 2 3 - d 0 2 * d 1 3 + d 0 3 * d 1 2 = 0) →
    (S.card : ℝ) ≤ (X : ℝ)^η * L^4 := by
  classical
  let δ := η / 48
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,τ⟩ := divisors_card_le_rpow δ hδ
  have grow := ((tendsto_rpow_atTop (half_pos hη)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (72*C^3)
  filter_upwards [grow,eventually_ge_atTop (1 : ℕ)] with X hlarge hX
  intro L hL hLX S spec
  let factors (n : ℤ) := n.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
    n.natAbs.divisors.image (fun d : ℕ => -(d : ℤ))
  have mem_factors {a b n : ℤ} (hn : n ≠ 0) (he : a*b = n) : a ∈ factors n := by
    have ha : a.natAbs ∈ n.natAbs.divisors := Nat.mem_divisors.mpr
      ⟨⟨b.natAbs,by rw [← he, Int.natAbs_mul]⟩, Int.natAbs_ne_zero.mpr hn⟩
    by_cases h : 0 ≤ a
    · exact mem_union_left _ (mem_image.mpr ⟨_,ha,Int.natAbs_of_nonneg h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,ha,by rw [Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0)]; simp⟩)
  let B := 2 * C * ((X : ℝ)^8)^δ
  have factor_bound (n : ℤ) (hn : n.natAbs ≤ L^2) : ((factors n).card : ℝ) ≤ B := by
    have hc : (factors n).card ≤ 2 * n.natAbs.divisors.card :=
      (card_union_le _ _).trans (by have h1 := card_image_le (f := fun d : ℕ => (d : ℤ)) (s := n.natAbs.divisors)
                                    have h2 := card_image_le (f := fun d : ℕ => -(d : ℤ)) (s := n.natAbs.divisors)
                                    omega)
    have hnX : n.natAbs ≤ X^8 := hn.trans (by calc
      L^2 ≤ (X^4)^2 := Nat.pow_le_pow_left hLX 2
      _ = _ := by ring)
    have hr := rpow_le_rpow (Nat.cast_nonneg n.natAbs) (by exact_mod_cast hnX : (n.natAbs : ℝ) ≤ (X : ℝ)^8) hδ.le
    calc
      _ ≤ 2*(n.natAbs.divisors.card : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by dsimp [B]; nlinarith only [τ n.natAbs,mul_le_l hr hC.le]
  let key (d : Fin 4 → Fin 4 → ℤ) := (d 0 1*d 2 3, d 0 2*d 1 3)
  let small := Icc (-(L^2 : ℕ) : ℤ) ((L^2 : ℕ) : ℤ)
  have prod_size {d} (hd : d ∈ S) (i j k l : Fin 4) :
      (d i j * d k l).natAbs ≤ L^2 := by
    rw [Int.natAbs_mul,pow_two]
    exact Nat.mul_le_mul ((spec d hd).1 i j).2 ((spec d hd).1 k l).2
  have in_small {z : ℤ} (hz : z.natAbs ≤ L^2) : z ∈ small := by
    apply mem_Icc.mpr
    omega
  have hkey : (S.image key).card ≤ (2*L^2+1)^2 := by
    have sub : S.image key ⊆ small ×ˢ small := by
      intro k hk
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
      exact mem_product.mpr ⟨in_small (prod_size hd 0 1 2 3),in_small (prod_size hd 0 2 1 3)⟩
    apply (card_le_card sub).trans_eq
    have size : small.card = 2*L^2+1 := by
      rw [show small = Icc (-(L^2 : ℕ) : ℤ) ((L^2 : ℕ) : ℤ) by rfl, Int.card_Icc]
      omega
    rw [card_product,size]; ring
  have each (k : ℤ × ℤ) (hk : k ∈ S.image key) :
      ((S.filter (fun d => key d = k)).card : ℝ) ≤ B^3 := by
    obtain ⟨base,hbase,rfl⟩ := mem_image.mp hk
    let a := (key base).1
    let b := (key base).2
    let c := b-a
    have basec : base 0 3 * base 1 2 = c := by
      dsimp [c,b,a,key]
      linarith [(spec base hbase).2.2]
    let encode (d : Fin 4 → Fin 4 → ℤ) := (d 0 1,d 0 2,d 0 3)
    let V := S.filter (fun d => key d = key base)
    have prods {d} (hd : d ∈ V) : d 0 1*d 2 3 = a ∧ d 0 2*d 1 3 = b ∧ d 0 3*d 1 2 = c := by
      obtain ⟨hs,he⟩ := mem_filter.mp hd
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change d 0 1*d 2 3 = a at ha
      change d 0 2*d 1 3 = b at hb
      exact ⟨ha,hb,by dsimp [c]; linarith [(spec d hs).2.2]⟩
    have nz := (spec base hbase).2.1
    have hzA : a ≠ 0 := mul_ne_zero (nz 0 1 (by decide)) (nz 2 3 (by decide))
    have hzB : b ≠ 0 := mul_ne_zero (nz 0 2 (by decide)) (nz 1 3 (by decide))
    have hzC : c ≠ 0 := basec ▸ mul_ne_zero (nz 0 3 (by decide)) (nz 1 2 (by decide))
    have maps : Set.MapsTo encode V (↑(factors a ×ˢ (factors b ×ˢ factors c)) : Set (ℤ × ℤ × ℤ)) := by
      intro d hd
      obtain ⟨ha,hb,hc⟩ := prods hd
      change (d 0 1,d 0 2,d 0 3) ∈ factors a ×ˢ (factors b ×ˢ factors c)
      exact mem_product.mpr ⟨mem_factors hzA ha,mem_product.mpr ⟨mem_factors hzB hb,mem_factors hzC hc⟩⟩
    have inj : Set.InjOn encode V := by
      intro d hd e he hh
      obtain ⟨ha,hb,hc⟩ := prods hd
      obtain ⟨ha',hb',hc'⟩ := prods he
      obtain ⟨h01,h02,h03⟩ : d 0 1 = e 0 1 ∧ d 0 2 = e 0 2 ∧ d 0 3 = e 0 3 := by
        simpa [encode] using hh
      have nd := (spec e (mem_filter.mp he).1).2.1
      rw [h01] at ha
      rw [h02] at hb
      rw [h03] at hc
      have h23 := mul_left_cancel₀ (nd 0 1 (by decide)) (ha.trans ha'.symm)
      have h13 := mul_left_cancel₀ (nd 0 2 (by decide)) (hb.trans hb'.symm)
      have h12 := mul_left_cancel₀ (nd 0 3 (by decide)) (hc.trans hc'.symm)
      have skew (i j) := ((spec d (mem_filter.mp hd).1).1 i j).1
      have skew' (i j) := ((spec e (mem_filter.mp he).1).1 i j).1
      have upper (i j : Fin 4) (h : i < j) : d i j = e i j := by
        fin_cases i <;> fin_cases j <;> first | assumption | exfalso; revert h; decide
      funext i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact upper i j h
      · linarith only [skew i i,skew' i i]
      · rw [skew i j,skew' i j,upper j i h]
    have bound := card_le_card_of_injOn encode maps inj
    simp only [card_product] at bound
    have b0 : 0 ≤ B := by dsimp [B]; positivity
    have ab := factor_bound a (prod_size hbase 0 1 2 3)
    have bb := factor_bound b (prod_size hbase 0 2 1 3)
    have cb := factor_bound c (basec ▸ prod_size hbase 0 3 1 2)
    calc
      _ ≤ ((factors a).card : ℝ) * ((factors b).card * ((factors c).card : ℝ)) := by exact_mod_cast bound
      _ ≤ B*(B*B) := mul_le_mul ab (mul_le_mul bb cb (Nat.cast_nonneg _) b0)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) b0
      _ = _ := by ring
  have hh := count_fibers S key (B^3) each
  have hI : ((S.image key).card : ℝ) ≤ 9*(L : ℝ)^4 := by
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(L : ℝ)^2+1)
      (by nlinarith [one_le_pow₀ hl (n := 2)] : 2*(L : ℝ)^2+1 ≤ 3*(L : ℝ)^2) 2
    exact (by exact_mod_cast hkey : ((S.image key).card : ℝ) ≤ (2*(L : ℝ)^2+1)^2).trans (by nlinarith only [h])
  have hx0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have eqp : (((X : ℝ)^8)^δ)^3 = (X : ℝ)^(η/2) := by
    rw [← Real.rpow_natCast_mul hx0.le,← Real.rpow_mul_natCast hx0.le]
    congr 1
    dsimp [δ]
    ring
  calc
    _ ≤ 9*(L : ℝ)^4 * B^3 := hh.trans (mul_le_r hI (by dsimp [B]; positivity))
    _ = (72*C^3) * (X : ℝ)^(η/2) * L^4 := by
      dsimp [B]
      rw [mul_pow,eqp]; ring
    _ ≤ (X : ℝ)^(η/2) * (X : ℝ)^(η/2) * L^4 := by gcongr; exact hlarge
    _ = _ := by rw [← rpow_add hx0]; congr 2; ring

lemma recover_numerator {p q r s b c : ℕ} (cop : p.Coprime q) (hr : r < p^2) (hs : s < p^2)
    (he : (r : ℤ)*q^2 - (b : ℤ)*p^2 = (s : ℤ)*q^2 - (c : ℤ)*p^2) : r = s := by
  have cp : IsCoprime ((p : ℤ)^2) ((q : ℤ)^2) := cop.isCoprime.pow
  have dvd : (p : ℤ)^2 ∣ (r : ℤ)-s := cp.dvd_of_dvd_mul_right
    ⟨(b : ℤ)-c,by linarith only [he]⟩
  have small : ((r : ℤ)-s).natAbs < ((p : ℤ)^2).natAbs := by
    simp only [Int.natAbs_pow,Int.natAbs_natCast]
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd small
  omega

lemma count_quadruples (points : H1) :
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 1 ≤ Y →
    ∀ T : Finset (Fin 4 → ℕ × ℕ),
      (∀ t ∈ T, Injective (fun i => (t i).1) ∧
        (∀ i, (t i).1.Prime ∧ (t i).1 ≤ X ∧ 0 < (t i).2 ∧ (t i).2 < (t i).1^2) ∧
        ∀ i j, |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| ≤ Y) →
      (T.card : ℝ) ≤ (X : ℝ)^η * Y^4 := by
  classical
  intro η hη
  filter_upwards [points (η/2) (half_pos hη), count_patterns (η/2) (half_pos hη),
    eventually_ge_atTop (1 : ℕ)] with X fixed patterns hX
  intro Y hY T spec
  let L := min ⌊Y⌋₊ (X^4)
  have hL : 0 < L := lt_min (le_floor (by simpa using hY)) (pow_pos (by omega) _)
  let minors (t : Fin 4 → ℕ × ℕ) (i j : Fin 4) :=
    ((t i).2 : ℤ) * (t j).1^2 - (t j).2 * ((t i).1 : ℤ)^2
  let den (t : Fin 4 → ℕ × ℕ) (i : Fin 4) := (t i).1
  have bounds (t) (ht : t ∈ T) (i j) : (minors t i j).natAbs ≤ L := by
    obtain ⟨_,v,sm⟩ := spec t ht
    have real_abs : ((minors t i j).natAbs : ℝ) =
        |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| := by
      dsimp [minors]
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
      push_cast
      rfl
    have prod_le (i j) : (t i).2 * (t j).1^2 ≤ X^4 := by
      have hi := (v i).2.2.2.le.trans (Nat.pow_le_pow_left (v i).2.1 2)
      exact (Nat.mul_le_mul hi (Nat.pow_le_pow_left (v j).2.1 2)).trans_eq (by ring)
    have a : ((t i).2 : ℤ) * (t j).1^2 ≤ (X^4 : ℕ) := by exact_mod_cast prod_le i j
    have b : ((t j).2 : ℤ) * (t i).1^2 ≤ (X^4 : ℕ) := by exact_mod_cast prod_le j i
    have a0 : (0 : ℤ) ≤ (t i).2 * ((t j).1 : ℤ)^2 := by positivity
    have b0 : (0 : ℤ) ≤ (t j).2 * ((t i).1 : ℤ)^2 := by positivity
    apply le_min (le_floor (real_abs.le.trans (sm i j)))
    dsimp [minors]
    omega
  have skew (t) (i j) : minors t i j = -minors t j i := by dsimp [minors]; ring
  have nz (t) (ht : t ∈ T) (i j) (hij : i ≠ j) : minors t i j ≠ 0 := by
    intro he
    obtain ⟨inj,v,_⟩ := spec t ht
    have cp := (Nat.coprime_primes (v i).1 (v j).1).mpr (fun e => hij (inj e))
    have h := recover_numerator (s := 0) (c := 0) cp (v i).2.2.2
      (pow_pos (v i).1.pos 2) (by simpa [minors] using he)
    exact (Nat.ne_of_gt (v i).2.2.1) h
  let S := T.image minors
  have nmat := patterns L hL minRight S (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact ⟨fun i j => ⟨skew _ _ _,bounds t ht i j⟩,nz t ht,by dsimp [minors]; ring⟩)
  have fiber (d) (hd : d ∈ S) :
      ((T.filter (fun t => minors t = d)).card : ℝ) ≤ (X : ℝ)^(η/2) := by
    obtain ⟨t₀,ht₀,rfl⟩ := mem_image.mp hd
    let V := T.filter (fun t => minors t = minors t₀)
    have ns := fixed (minors t₀)
      (fun i j => ⟨skew _ _ _,(bounds t₀ ht₀ i j).trans minRight⟩)
      (nz t₀ ht₀) (V.image den) (by
        intro p hp
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
        obtain ⟨ht,he⟩ := mem_filter.mp ht
        obtain ⟨inj,v,_⟩ := spec t ht
        refine ⟨inj,fun i => ⟨(v i).1,(v i).2.1⟩,?_⟩
        intro i j k
        rw [← he]
        dsimp [den,minors]
        ring)
    have inj : Set.InjOn den V := by
      intro t ht u hu he
      obtain ⟨ht,htd⟩ := mem_filter.mp ht
      obtain ⟨hu,hud⟩ := mem_filter.mp hu
      obtain ⟨it,vt,_⟩ := spec t ht
      obtain ⟨_,vu,_⟩ := spec u hu
      have pd (i) : (t i).1 = (u i).1 := congrFun he i
      have md := htd.trans hud.symm
      funext i
      obtain ⟨j,hj⟩ := exists_ne i
      have hh := congrFun (congrFun md i) j
      dsimp [minors] at hh
      rw [← pd i,← pd j] at hh
      apply Prod.ext (pd i)
      exact recover_numerator ((Nat.coprime_primes (vt i).1 (vt j).1).mpr (fun e => hj (it e).symm))
        (vt i).2.2.2 (by rw [pd]; exact (vu i).2.2.2) hh
    simpa only [Finset.card_image_iff.mpr inj] using ns
  have total := count_fibers T minors _ fiber
  have xl : 0 < (X : ℝ) := by exact_mod_cast hX
  have ly : (L : ℝ) ≤ Y := (by exact_mod_cast (min_le_left ⌊Y⌋₊ (X^4)) : (L : ℝ) ≤ ⌊Y⌋₊).trans
    (floor_le (by linarith))
  calc
    _ ≤ ((X : ℝ)^(η/2) * L^4) * (X : ℝ)^(η/2) :=
      total.trans (mul_le_r nmat (by positivity))
    _ = (X : ℝ)^η * L^4 := by
      rw [mul_right_comm,← rpow_add xl]; congr 2; ring
    _ ≤ _ := mul_le_l (pow_le_pow_left₀ (by positivity) ly 4) (by positivity)

lemma energy_at_prime (A : Finset ℕ) (hs : ∀ n ∈ A + A, Squarefree n)
    (p : ℕ) (hp : p.Prime) :
    (A.card : ℝ)^2 ≤ ∑ r ∈ (range (p^2)).erase 0,
      ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(((r : ℝ) / (p : ℝ)^2) * a))‖^2 := by
  classical
  let q := p^2
  have hq : 0 < q := pow_pos hp.pos _
  let z := exp (2 * Real.pi * Complex.I / q)
  have hz := Complex.isPrimitiveRoot_exp q hq.ne'
  let S (r : ℕ) := ∑ a ∈ A, z^(a*r)
  have vanish (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      ∑ r ∈ range q, (z^(a+b))^r = 0 := by
    have hnd := Nat.squarefree_iff_prime_squarefree.mp (hs _ (add_mem_add ha hb)) p hp
    have hne : z ^ (a+b) ≠ 1 := by
      intro he
      exact hnd (by simpa [q,pow_two] using (hz.pow_eq_one_iff_dvd _).mp he)
    have hpow : (z^(a+b))^q = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,show z^q = 1 from hz.pow_eq_one,one_pow]
    have h := geom_sum_mul (z^(a+b)) q
    rw [hpow,sub_self,mul_eq_zero] at h
    exact h.resolve_right (sub_ne_zero.mpr hne)
  have zero : ∑ r ∈ range q, (S r)^2 = 0 := by
    have term (r : ℕ) : (S r)^2 = ∑ a ∈ A, ∑ b ∈ A, (z^(a+b))^r := by
      simp only [S,pow_two,Finset.sum_mul_sum,← pow_add,← pow_mul,Nat.add_mul]
    simp_rw [term]
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    rw [sum_comm]
    exact sum_eq_zero (fun b hb => vanish _ ha _ hb)
  have erased := sum_erase_add (range q) (fun r => (S r)^2) (mem_range.mpr hq)
  have e0 : S 0 = (A.card : ℂ) := by simp [S]
  rw [zero,e0] at erased
  have hsum : ∑ r ∈ (range q).erase 0, (S r)^2 = -(A.card : ℂ)^2 := by
    linear_combination erased
  have bound := norm_sum_le ((range q).erase 0) (fun r => (S r)^2)
  rw [hsum,norm_neg,norm_pow] at bound
  simp only [Complex.norm_natCast,norm_pow] at bound
  convert bound using 2 with r
  congr 2
  apply sum_congr rfl
  intro a _
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  dsimp [q]
  push_cast
  ring

lemma bin_geometry {M X : ℕ} {Y : ℝ} (hm : 0 < M) (hXM : X^2 ≤ M)
    (hXY : (X : ℝ)^4 ≤ M * Y) :
    let α (u : ℕ × ℕ) := (u.2 : ℝ) / (u.1 : ℝ)^2
    let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
    let valid (u : ℕ × ℕ) := u.1.Prime ∧ u.1 ≤ X ∧ 0 < u.2 ∧ u.2 < u.1^2
    (∀ u, valid u → 1 / (M : ℝ) ≤ α u ∧ α u ≤ 1 - 1 / M) ∧
    (∀ u v, valid u → valid v → bin u = bin v → u.1 = v.1 → u = v) ∧
    ∀ u v, valid u → valid v → bin u = bin v →
      |(u.2 : ℝ) * (v.1 : ℝ)^2 - v.2 * (u.1 : ℝ)^2| ≤ Y := by
  dsimp only
  have hmR : (0 : ℝ) < M := by exact_mod_cast hm
  have denom {p : ℕ} (hp : p ≤ X) : (p : ℝ)^2 ≤ M := by
    exact_mod_cast (pow_le_pow_left' hp 2).trans hXM
  have near (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hb : ⌊(M : ℝ)*x⌋₊ = ⌊(M : ℝ)*y⌋₊) : |x-y| < 1 / (M : ℝ) := by
    have h1 := floor_le (mul_nonneg hmR.le hx)
    have h2 := floor_le (mul_nonneg hmR.le hy)
    have h3 := Nat.lt_floor_add_one ((M : ℝ)*x)
    have h4 := Nat.lt_floor_add_one ((M : ℝ)*y)
    rw [hb] at h1 h3
    rw [abs_lt]
    constructor
    · rw [neg_lt,neg_sub,lt_div_iff₀ hmR]
      linarith
    · apply (lt_div_iff₀ hmR).mpr
      linarith
  constructor
  · rintro ⟨p,r⟩ ⟨hp,hX,hr,hrp⟩
    change 1 / (M : ℝ) ≤ (r : ℝ) / (p : ℝ)^2 ∧ _ / _ ≤ _
    have hq : 0 < (p : ℝ)^2 := by exact_mod_cast pow_pos hp.pos 2
    have dlo : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have dhi : (r : ℝ) + 1 ≤ (p : ℝ)^2 := by exact_mod_cast hrp
    have dq := denom hX
    constructor
    · exact (one_div_le_one_div_of_le hq dq).trans (div_le_div_of_nonneg_right dlo hq.le)
    · have hi : (r : ℝ) / (p : ℝ)^2 + 1 / (p : ℝ)^2 ≤ 1 := by
        rw [← add_div,div_le_one hq]
        exact dhi
      linarith [one_div_le_one_div_of_le hq dq]
  constructor
  · rintro ⟨p,r⟩ ⟨s,t⟩ ⟨hp,hpX,hr,hrp⟩ ⟨hs,hsX,ht,hts⟩ hb he
    change p = s at he
    subst s
    congr 1
    have hq : 0 < (p : ℝ)^2 := by exact_mod_cast pow_pos hp.pos 2
    have h := near ((r : ℝ)/p^2) ((t : ℝ)/p^2) (by positivity) (by positivity) hb
    rw [← sub_div,abs_div,abs_of_pos hq] at h
    have h' := h.trans_le (one_div_le_one_div_of_le hq (denom hpX))
    rw [div_lt_div_iff_of_pos_right hq, abs_lt] at h'
    have hl : (r : ℝ) < t+1 := by linarith [h'.2]
    have hu : (t : ℝ) < r+1 := by linarith [h'.1]
    have hl' : r < t+1 := by exact_mod_cast hl
    have hu' : t < r+1 := by exact_mod_cast hu
    change r = t
    omega
  · rintro ⟨p,r⟩ ⟨s,t⟩ ⟨hp,hpX,hr,hrp⟩ ⟨hs,hsX,ht,hts⟩ hb
    have hp0 : 0 < (p : ℝ)^2 := by exact_mod_cast pow_pos hp.pos 2
    have hs0 : 0 < (s : ℝ)^2 := by exact_mod_cast pow_pos hs.pos 2
    have h := near ((r : ℝ)/p^2) ((t : ℝ)/s^2) (by positivity) (by positivity) hb
    rw [div_sub_div _ _ hp0.ne' hs0.ne',abs_div,abs_of_pos (mul_pos hp0 hs0)] at h
    have hX : (p : ℝ)^2 * (s : ℝ)^2 ≤ (X : ℝ)^4 := by
      rw [show (X : ℝ)^4 = (X : ℝ)^2 * (X : ℝ)^2 by ring]
      exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hpX 2) (Nat.pow_le_pow_left hsX 2)
    change |(r : ℝ)* (s : ℝ)^2 - (t : ℝ)*(p : ℝ)^2| ≤ Y
    apply (le_of_mul_le_mul_right (a := (M : ℝ)) ?_ hmR)
    have hh := (div_lt_div_iff₀ (mul_pos hp0 hs0) hmR).mp h
    rw [mul_comm ((p : ℝ)^2) (t : ℝ)] at hh
    linarith

lemma sample_colors (sieve : H2) (M : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (G : Finset (ℕ × ℕ)) (α : ℕ × ℕ → ℝ) (c : ℕ × ℕ → ℕ)
    (edge : ∀ u ∈ G, 1 / (M : ℝ) ≤ α u ∧ α u ≤ 1 - 1 / M)
    (hc : ∀ u ∈ G, c u < 3)
    (inj : ∀ u ∈ G, ∀ v ∈ G, ⌊(M : ℝ) * α u⌋₊ = ⌊(M : ℝ) * α v⌋₊ → c u = c v → u = v) :
    ∑ u ∈ G, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2 ≤
      48 * (M : ℝ) * A.card := by
  classical
  let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
  let key (u : ℕ × ℕ) := 2 * c u + bin u % 2
  let F (u : ℕ × ℕ) := ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : 0 < 1 / (M : ℝ) := by positivity
  have gap {u v : ℕ × ℕ} (hu : u ∈ G) (hv : v ∈ G) (hb : bin u + 2 ≤ bin v) :
      1 / (M : ℝ) ≤ α v - α u := by
    have h1 : (M : ℝ) * α u < (bin u : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (bin v : ℝ) ≤ M * α v := floor_le (mul_nonneg hm.le (hd.le.trans (edge v hv).1))
    have h3 : (bin u : ℝ) + 2 ≤ bin v := by exact_mod_cast hb
    apply (div_le_iff₀ hm).mpr
    linarith
  have per (k : ℕ) : ∑ u ∈ G.filter (fun u => key u = k), F u ≤ 8 * (M : ℝ) * A.card := by
    apply sieve _ M hM A hA α
    · intro u hu
      obtain ⟨lo,hi⟩ := edge u (mem_filter.mp hu).1
      constructor <;> linarith
    · intro u hu v hv hne
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      have hk : 2*c u + bin u%2 = 2*c v + bin v%2 := hu'.trans hv'.symm
      have hbin : bin u ≠ bin v := fun hb => hne (inj _ hu _ hv hb (by omega))
      obtain ⟨ul,ur⟩ := edge u hu
      obtain ⟨vl,vr⟩ := edge v hv
      constructor
      · rcases lt_or_gt_of_ne hbin with h | h
        · exact (gap hu hv (by omega)).trans (by rw [abs_sub_comm]; exact le_abs_self _)
        · exact (gap hv hu (by omega)).trans (le_abs_self _)
      · rw [le_sub_comm]
        apply abs_le.mpr
        constructor <;> linarith
  have maps (u) (hu : u ∈ G) : key u ∈ range 6 := by
    have := hc u hu
    apply mem_range.mpr
    dsimp [key]
    omega
  calc
    _ = ∑ k ∈ range 6, ∑ u ∈ G.filter (fun u => key u = k), F u :=
      (sum_fiberwise_of_maps_to maps F).symm
    _ ≤ ∑ _k ∈ range 6, 8 * (M : ℝ) * A.card := sum_le_sum fun k _ => per k
    _ = _ := by simp; ring

lemma finite_bound (sieve : H2) (X M : ℕ) (Y K : ℝ) (hm : 0 < M) (hXM : X^2 ≤ M)
    (hXY : (X : ℝ)^4 ≤ M * Y)
    (count : ∀ T : Finset (Fin 4 → ℕ × ℕ),
      (∀ t ∈ T, Injective (fun i => (t i).1) ∧
        (∀ i, (t i).1.Prime ∧ (t i).1 ≤ X ∧ 0 < (t i).2 ∧ (t i).2 < (t i).1^2) ∧
        ∀ i j, |((t i).2 : ℝ) * (t j).1^2 - (t j).2 * ((t i).1 : ℝ)^2| ≤ Y) →
      (T.card : ℝ) ≤ K)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 M) (hs : ∀ n ∈ A+A, Squarefree n) :
    (((range (X+1)).filter Nat.Prime).card : ℝ) * (A.card : ℝ)^2 ≤
      48 * (M : ℝ) * A.card + K * (A.card : ℝ)^2 := by
  classical
  let P := (range (X+1)).filter Nat.Prime
  let J := (P ×ˢ range (X^2)).filter (fun u => 0 < u.2 ∧ u.2 < u.1^2)
  let α (u : ℕ × ℕ) := (u.2 : ℝ) / (u.1 : ℝ)^2
  let bin (u : ℕ × ℕ) := ⌊(M : ℝ) * α u⌋₊
  let F (u : ℕ × ℕ) := ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α u * a))‖^2
  have valid {u : ℕ × ℕ} :
      u ∈ J ↔ u.1.Prime ∧ u.1 ≤ X ∧ 0 < u.2 ∧ u.2 < u.1^2 := by
    simp only [J,P,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
    constructor
    · tauto
    · rintro ⟨hp,hx,hr,hq⟩
      exact ⟨⟨⟨hx,hp⟩, hq.trans_le (Nat.pow_le_pow_left hx 2)⟩,hr,hq⟩
  obtain ⟨edge, same, minor⟩ := bin_geometry hm hXM hXY
  obtain ⟨B,c,T,hBJ,hBT,quad,hc,hi⟩ := pack_bins J bin
  have hTK : (T.card : ℝ) ≤ K := by
    apply count T
    intro t ht
    obtain ⟨ti,tm⟩ := quad t ht
    have tv (i) := valid.mp (tm i).1
    have beq (i j) := (tm i).2.trans (tm j).2.symm
    exact ⟨fun i j he => ti (same _ _ (tv i) (tv j) (beq i j) he),tv,
      fun i j => minor _ _ (tv i) (tv j) (beq i j)⟩
  have good : ∑ u ∈ J \ B, F u ≤ 48 * (M : ℝ) * A.card :=
    sample_colors sieve M hm A hA _ α c (fun u hu => edge _ (valid.mp (mem_sdiff.mp hu).1)) hc hi
  have bad : ∑ u ∈ B, F u ≤ K * (A.card : ℝ)^2 := by
    have point (u : ℕ × ℕ) : F u ≤ (A.card : ℝ)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      calc
        _ ≤ _ := norm_sum_le _ _
        _ = (A.card : ℝ) := by
          simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    calc
      _ ≤ ∑ _u ∈ B, (A.card : ℝ)^2 := sum_le_sum fun u _ => point u
      _ = (B.card : ℝ) * (A.card : ℝ)^2 := by simp
      _ ≤ _ := mul_le_r ((by exact_mod_cast hBT : (B.card : ℝ) ≤ T.card).trans hTK)
        (sq_nonneg _)
  have spec (u : ℕ × ℕ) : u ∈ J ↔ u.1 ∈ P ∧ u.2 ∈ (range (u.1^2)).erase 0 := by
    rw [valid]
    simp only [P,mem_filter,mem_range,Nat.lt_succ_iff,mem_erase]
    simp only [ne_eq, Nat.pos_iff_ne_zero]
    tauto
  calc
    _ = ∑ _p ∈ P, (A.card : ℝ)^2 := by simp [P]
    _ ≤ ∑ p ∈ P, ∑ r ∈ (range (p^2)).erase 0, F (p,r) :=
      sum_le_sum fun p hp => energy_at_prime A hs p (mem_filter.mp hp).2
    _ = ∑ u ∈ J, F u := (sum_finset_product J P _ spec).symm
    _ = (∑ u ∈ J \ B, F u) + ∑ u ∈ B, F u := (sum_sdiff hBJ).symm
    _ ≤ _ := add_le_add good bad

theorem pi_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 / log (n : ℝ) ≤ (primeCounting n : ℝ) := by
  have h0 : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ (9 / 100 : ℝ) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  have h1 : ∀ᶠ n : ℕ in atTop,
      ‖log ((n : ℝ) + 1)‖ ≤ (9 / 100 : ℝ) * ‖(n : ℝ) + 1‖ :=
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))).eventually h0
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogpos : 0 < log (n : ℝ) := log_pos (by linarith)
  have hl : log ((n : ℝ) + 1) ≤ 9 / 100 * ((n : ℝ) + 1) := by
    have h := (Real.le_norm_self _).trans hn
    rwa [Real.norm_of_nonneg (by linarith)] at h
  have h2 := Chebyshev.pi_ge n
  have hlog2 : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have h3 : (n : ℝ) * 0.6931471803 ≤ (n : ℝ) * log 2 :=
    mul_le_l hlog2.le (by linarith)
  refine le_trans ?_ h2
  rw [div_le_div_iff₀ hlogpos hlogpos]
  apply mul_le_r _ hlogpos.le
  linarith

lemma primes_at_cutoff :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(4/15-η) ≤ (((range (⌊(N : ℝ)^(4/15 : ℝ)⌋₊+1)).filter Nat.Prime).card : ℝ) := by
  intro η hη
  have hX : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hA : ∀ᶠ N : ℕ in atTop,
      ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) / 2 /
          log ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) ≤
        (primeCounting ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℝ) ∧
      2 ≤ ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ :=
    hX.eventually (pi_lower.and (eventually_ge_atTop 2))
  have hB : ∀ᶠ N : ℕ in atTop, ‖log (N : ℝ)‖ ≤ (1 / 4 : ℝ) * ‖(N : ℝ) ^ η‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop hη).bound (by norm_num))
  filter_upwards [hA, hB, eventually_ge_atTop 2] with N hA hB hN2
  obtain ⟨hpi, hX2⟩ := hA
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hP : (0 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 15) := rpow_nonneg hNpos.le _
  have hXle : ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 15) :=
    floor_le hP
  have hXgt : (N : ℝ) ^ ((4 : ℝ) / 15) < ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hXr : (2 : ℝ) ≤ ((⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hX2
  have hcard : ((Finset.range (⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ + 1)).filter Nat.Prime).card =
      primeCounting ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ := by
    rw [primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hcard]
  generalize ⌊(N : ℝ) ^ ((4 : ℝ) / 15)⌋₊ = X at hpi hX2 hXle hXgt hXr ⊢
  have hPN : (N : ℝ) ^ ((4 : ℝ) / 15) ≤ N := by
    calc (N : ℝ) ^ ((4 : ℝ) / 15) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hlogX : 0 < log (X : ℝ) := log_pos (by linarith)
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  have hlogle : log (X : ℝ) ≤ log (N : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hNη : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hNpos _
  have h4 : 4 * log (N : ℝ) ≤ (N : ℝ) ^ η := by
    rw [Real.norm_of_nonneg hlogN.le, Real.norm_of_nonneg hNη.le] at hB
    linarith
  refine le_trans ?_ hpi
  rw [Real.rpow_sub hNpos, div_le_div_iff₀ hNη hlogX]
  have h5 : (N : ℝ) ^ ((4 : ℝ) / 15) ≤ 2 * (X : ℝ) := by linarith
  have h6 : log (X : ℝ) ≤ (N : ℝ) ^ η / 4 := by linarith
  calc (N : ℝ) ^ ((4 : ℝ) / 15) * log (X : ℝ)
      ≤ (2 * (X : ℝ)) * ((N : ℝ) ^ η / 4) := mul_le_mul h5 h6 hlogX.le (by linarith)
    _ = (X : ℝ) / 2 * (N : ℝ) ^ η := by ring

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109.variants.konyagin_upper := by
  classical
  intro points sieve ε hε
  have quadruples := count_quadruples points
  let η := min (1/30 : ℝ) (ε/4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/30 := minLeft
  have hη₂ : η ≤ ε/4 := minRight
  have hcut : Tendsto (fun N : ℕ => ⌊(N : ℝ)^(4/15 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have grow := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  apply Asymptotics.IsBigO.of_bound 192
  filter_upwards [hcut.eventually (quadruples η hη), primes_at_cutoff η hη, grow,
    eventually_ge_atTop (1 : ℕ)] with N hquad hpr hge hN
  let X := ⌊(N : ℝ)^(4/15 : ℝ)⌋₊
  let M := ⌈(N : ℝ)^(1+η)⌉₊
  let Y := (N : ℝ)^(1/15-η)
  let K := (X : ℝ)^η * Y^4
  let P := ((range (X+1)).filter Nat.Prime).card
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hr (a b : ℝ) (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le hn h
  have power (a : ℝ) (k : ℕ) : ((N : ℝ)^a)^k = (N : ℝ)^(a*k) := by
    rw [Real.rpow_mul hn0.le,Real.rpow_natCast]
  have hx : (X : ℝ) ≤ (N : ℝ)^(4/15 : ℝ) := floor_le (by positivity)
  have hxN : (X : ℝ) ≤ N := hx.trans (by simpa using hr _ 1 (by norm_num : (4/15 : ℝ) ≤ 1))
  have hmlo : (N : ℝ)^(1+η) ≤ M := Nat.le_ceil _
  have hnM : N ≤ M := by
    exact_mod_cast (show (N : ℝ) ≤ M from (by simpa using hr 1 (1+η) (by linarith) :
      (N : ℝ) ≤ (N : ℝ)^(1+η)).trans hmlo)
  have hmhi : (M : ℝ) ≤ 2 * (N : ℝ)^(1+η) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ)^(1+η))
    change (⌈(N : ℝ)^(1+η)⌉₊ : ℝ) ≤ _
    linarith [Real.one_le_rpow hn (by linarith : 0 ≤ 1+η)]
  have hxM : X^2 ≤ M := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) X) hx 2
    rw [power] at hh
    exact_mod_cast hh.trans ((hr _ _ (by norm_num : (4/15 : ℝ)*2 ≤ 1)).trans
      ((Real.rpow_one _).le.trans (by exact_mod_cast hnM : (N : ℝ) ≤ M)))
  have hY : 1 ≤ Y := Real.one_le_rpow hn (by linarith)
  have hXY : (X : ℝ)^4 ≤ M * Y := by
    calc
      _ ≤ ((N : ℝ)^(4/15 : ℝ))^4 := pow_le_pow_left₀ (by positivity) hx 4
      _ = (N : ℝ)^(1+η) * Y := by
        rw [power, ← rpow_add hn0]; congr 1; ring
      _ ≤ _ := mul_le_r hmlo (by linarith)
  have hK : 2 * K ≤ (N : ℝ)^(4/15-η) := by
    have loss : K ≤ (N : ℝ)^(4/15-3*η) := by
      calc
        _ ≤ (N : ℝ)^η * Y^4 := mul_le_r (rpow_le_rpow (by positivity) hxN hη.le) (by positivity)
        _ = _ := by
          dsimp [Y]
          rw [power,← rpow_add hn0]; congr 1; ring
    calc
      _ ≤ (N : ℝ)^η * (N : ℝ)^(4/15-3*η) :=
        mul_le_mul hge loss (by dsimp [K,Y]; positivity) (by positivity)
      _ = (N : ℝ)^(4/15-2*η) := by rw [← rpow_add hn0]; congr 1; ring
      _ ≤ _ := hr _ _ (by linarith)
  change (N : ℝ)^(4/15-η) ≤ P at hpr
  simp only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
  apply (Nat.le_floor_iff (by positivity)).mp
  unfold Erdos1109.f
  apply csSup_le
  · exact ⟨0,∅,by simp,by simp,rfl⟩
  rintro _ ⟨A,hA,hs,rfl⟩
  apply le_floor
  by_cases hz : A.card = 0
  · simp [hz,rpow_nonneg]
  have hzR : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have bound := finite_bound sieve X M Y K (by omega) hxM hXY (hquad Y hY) A
    (hA.trans (Icc_subset_Icc_right hnM)) hs
  change (P : ℝ) * (A.card : ℝ)^2 ≤ _ at bound
  have sub : (N : ℝ)^(4/15-η) * A.card ≤ 96 * M := by
    apply le_of_mul_le_mul_right (a := (A.card : ℝ)) _ hzR
    nlinarith only [bound,mul_le_r hpr (sq_nonneg (A.card : ℝ)),
      mul_le_r hK (sq_nonneg (A.card : ℝ))]
  have ht : (A.card : ℝ) ≤ 192 * (N : ℝ)^(11/15+2*η) := by
    apply le_of_mul_le_mul_left (a := (N : ℝ)^(4/15-η)) _ (Real.rpow_pos_of_pos hn0 _)
    calc
      _ ≤ 192 * (N : ℝ)^(1+η) := by linarith
      _ = _ := by
        rw [mul_left_comm,← rpow_add hn0]
        congr 2; ring
  exact ht.trans (mul_le_l (hr _ _ (by linarith)) (by norm_num))

end OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2

end

section
open _root_ renaming Real → R, Rat → Q, Int → Z
open padicValNat renaming mul → vN_mul, eq_zero_of_not_dvd → vN_zero
open padicValRat renaming mul → vQ_mul, of_int → vQ_int, neg → vQ_neg, div → vQ_div, add_eq_min → vQ_add_min
open _root_ renaming padicValNat → vN, padicValRat → vQ, padicValInt → vZ, padicValNat_dvd_iff_le → dvd_iff_ord, one_le_padicValNat_of_dvd → ord_pos_of_dvd, dvd_mul_of_dvd_right → dvd_mul_r, dvd_mul_of_dvd_left → dvd_mul_l
open Real (dist_eq exp exp_nat_mul exp_pos log log_exp log_le_log log_mul log_nonneg log_one log_pos log_pow log_prod norm_eq_abs sq_sqrt sqrt_le_sqrt sqrt_nonneg sqrt_pos sqrt_sq)
open Finset (Icc card_biUnion_le card_erase_of_mem card_image_of_injOn card_le_card card_pos card_range card_univ filter_subset mem_Icc mem_biUnion mem_coe mem_erase mem_filter mem_image mem_image_of_mem mem_insert mem_range mem_union mem_univ mul_sum prod_congr prod_pow single_le_sum subset_univ sum_add_distrib sum_bij sum_comm sum_congr sum_const sum_eq_single sum_fiberwise_of_maps_to sum_insert sum_le_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_range_succ sum_sub_distrib sum_subset univ)
open Int (castRingHom cast_injective cast_natCast coe_castRingHom gcd_pos_iff isCoprime_iff_gcd_eq_one mul_ediv_cancel' natAbs natAbs_mul natAbs_natCast natAbs_ne_zero natAbs_neg natAbs_pos natAbs_pow natCast_dvd natCast_dvd_natCast natCast_ne_zero toNat_eq_zero)
open Nat (cast_mul cast_ofNat cast_one cast_pos cast_pow cast_sub factorization_def le_of_dvd mem_primeFactors prime_iff_prime_int prime_of_mem_primeFactors prime_two)
open Rat (num_div_den num_ne_zero)
open Function (Injective injective_id onFun)
open Fintype (card_bool card_coe card_fun sum_equiv)
namespace Erdos1109R2H1
open WeierstrassCurve.Affine
private lemma inaz {a:Z} (h:a≠0):a.natAbs≠0:=natAbs_ne_zero.mpr h
private lemma icnz {R:Type*} [AddGroupWithOne R] [CharZero R] {a:Z} (h:a≠0):(a:R)≠0:=Int.cast_ne_zero.mpr h
private lemma ncnz {R:Type*} [Semiring R] [CharZero R] {a:ℕ} (h:a≠0):(a:R)≠0:=Nat.cast_ne_zero.mpr h
private lemma snz {α:Type*} [AddGroup α] {a b:α} (h:a≠b):a-b≠0:=sub_ne_zero.mpr h
private lemma pmn {p n:ℕ} (hp:p∈n.primeFactors):p.Prime:=prime_of_mem_primeFactors hp
private lemma mnz {M:Type*} [MulZeroClass M] [NoZeroDivisors M] {a b:M} (ha:a≠0) (hb:b≠0):a*b≠0:=mul_ne_zero ha hb
private lemma pnz {M:Type*} [MonoidWithZero M] [NoZeroDivisors M] {a:M} (n:ℕ) (ha:a≠0):a^n≠0:=pow_ne_zero n ha
private lemma indm {a:ℕ} {b:Z} (h:a∣b.natAbs):(a:Z)∣b:=natCast_dvd.mpr h
private lemma indp {a:ℕ} {b:Z} (h:(a:Z)∣b):a∣b.natAbs:=natCast_dvd.mp h
private lemma mlr {a b c:R} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
private lemma mll {a b c:R} (h:a≤b) (hc:0≤c):c*a≤c*b:=mul_le_mul_of_nonneg_left h hc
open Filter Finset WeierstrassCurve
def L179 {F:Type*} [CommRing F] (e1 e2:F):WeierstrassCurve.Affine F where
 a₁:=0
 a₂:=-(e1+e2)
 a₃:=0
 a₄:=e1*e2
 a₆:=0
private abbrev ratCurve (a b : ℤ) := L179 (a : ℚ) (b : ℚ)
private abbrev RatPoint (a b : ℤ) := (ratCurve a b).Point
lemma L67 {F:Type*} [CommRing F] (e1 e2 x y:F) :
  (L179 e1 e2).Equation x y↔y^2=x*(x-e1)*(x-e2):=by
 rw [equation_iff]
 simp only [L179,zero_mul,add_zero]
 constructor <;> intro h <;> linear_combination h
lemma L39 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (x y:F) :
  (L179 e1 e2).Nonsingular x y↔y^2=x*(x-e1)*(x-e2):=by
 rw [nonsingular_iff,L67]
 simp only [L179,zero_mul,sub_zero]
 constructor
 · exact fun h=>h.1
 intro heq
 refine ⟨heq,?_⟩
 by_cases hy:y=0
 ·
  left
  rw [hy,zero_pow two_ne_zero] at heq
  have hroot:x=0∨x=e1∨x=e2:=by
   have h0:=eq_zero_or_eq_zero_of_mul_eq_zero heq.symm
   rcases h0 with h0 | h0
   ·
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with rfl | h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
   · exact Or.inr (Or.inr (sub_eq_zero.mp h0))
  have hderiv:-(3*x^2+2*-(e1+e2)*x+e1*e2) =
    -((x-e1)*(x-e2)+x*(x-e2)+x*(x-e1)):=by ring
  have hne0:(x-e1)*(x-e2)+x*(x-e2)+x*(x-e1)≠0:=by
   rcases hroot with rfl | rfl | rfl
   · simp [h1,h2]
   · simp [h1,snz h12]
   · simp [h2,snz h12.symm]
  intro h0
  apply hne0
  linear_combination -h0-hderiv
 ·
  right
  intro h0
  have h2y:(2:F)*y=0:=by linear_combination h0
  exact mnz (NeZero.ne 2) hy h2y
lemma L152 {F:Type*} [CommRing F] (e1 e2 x y:F) :
  (L179 e1 e2).negY x y=-y:=by
 simp [negY,L179]
def L151 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2 u:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hu:u≠0) :
  (L179 e1 e2).Point →+ (L179 (u^2*e1) (u^2*e2)).Point where
 toFun
  | 0=>0
  | .some x y h=>.some (u^2*x) (u^3*y) <| by
    have h1':u^2*e1≠0:=mnz (pnz 2 hu) h1
    have h2':u^2*e2≠0:=mnz (pnz 2 hu) h2
    have h12':u^2*e1≠u^2*e2:=fun heq=>h12 (mul_left_cancel₀ (pnz 2 hu) heq)
    rw [L39 h1' h2' h12']
    have heq:=(L39 h1 h2 h12 x y).mp h
    calc
     (u^3*y)^2=u^6*y^2:=by ring
     _ = u^6*(x*(x-e1)*(x-e2)):=by rw [heq]
     _ = (u^2*x)*(u^2*x-u^2*e1)*(u^2*x-u^2*e2):=by ring
 map_zero':=rfl
 map_add':=by
  have h1':u^2*e1≠0:=mnz (pnz 2 hu) h1
  have h2':u^2*e2≠0:=mnz (pnz 2 hu) h2
  have h12':u^2*e1≠u^2*e2:=fun heq=>h12 (mul_left_cancel₀ (pnz 2 hu) heq)
  rintro (_ | ⟨x1,y1,hP⟩) (_ | ⟨x2,y2,hQ⟩)
  · rfl
  ·
   have hL:(0:(L179 e1 e2).Point)+.some x2 y2 hQ=.some x2 y2 hQ:=zero_add _
   change (match (0:(L179 e1 e2).Point)+.some x2 y2 hQ with | _=>_) =
    (0:(L179 (u^2*e1) (u^2*e2)).Point)+_
   rw [hL];exact (zero_add _).symm
  ·
   have hL:.some x1 y1 hP+(0:(L179 e1 e2).Point)=.some x1 y1 hP:=add_zero _
   change (match .some x1 y1 hP+(0:(L179 e1 e2).Point) with | _=>_) =
    _+(0:(L179 (u^2*e1) (u^2*e2)).Point)
   rw [hL];exact (add_zero _).symm
  by_cases hxy:x1=x2∧y1=(L179 e1 e2).negY x2 y2
  ·
   have hxy':u^2*x1=u^2*x2 ∧
     u^3*y1=(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2):=by
    rw [L152] at hxy ⊢
    exact ⟨congrArg (u^2*·) hxy.1,by rw [hxy.2];ring⟩
   rw [Point.add_of_Y_eq hxy.1 hxy.2,
     Point.add_of_Y_eq hxy'.1 hxy'.2]
  have hxy':¬ (u^2*x1=u^2*x2 ∧
    u^3*y1=(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2)):=by
   rintro ⟨hx,hy⟩
   rw [L152] at hy
   apply hxy
   refine ⟨mul_left_cancel₀ (pnz 2 hu) hx,?_⟩
   rw [L152]
   exact mul_left_cancel₀ (pnz 3 hu) (by simpa [mul_neg] using hy)
  rw [Point.add_some hxy,
    Point.add_some hxy']
  have hsl:(L179 (u^2*e1) (u^2*e2)).slope
    (u^2*x1) (u^2*x2) (u^3*y1) (u^3*y2) =
    u*(L179 e1 e2).slope x1 x2 y1 y2:=by
   by_cases hx:x1=x2
   ·
    have hy:y1≠(L179 e1 e2).negY x2 y2:=fun hy=>hxy ⟨hx,hy⟩
    have hy':u^3*y1≠(L179 (u^2*e1) (u^2*e2)).negY (u^2*x2) (u^3*y2) :=
     fun hy'=>hxy' ⟨congrArg (u^2*·) hx,hy'⟩
    have hy12:=Y_eq_of_Y_ne hP.1 hQ.1 hx hy
    rw [slope_of_Y_ne hx hy,
      slope_of_Y_ne (congrArg (u^2*·) hx) hy',
      L152,L152]
    simp only [L179,zero_mul,sub_zero]
    have hy0:y1 - -y1≠0:=by
     rw [L152,← hy12] at hy
     intro h0;exact hy (by linear_combination h0)
    have hu3:u^3≠0:=pnz 3 hu
    field_simp [hy0,hu,hu3]
   have hx':u^2*x1≠u^2*x2:=fun h=>hx (mul_left_cancel₀ (pnz 2 hu) h)
   rw [slope_of_X_ne hx,
     slope_of_X_ne hx']
   have hsub:x1-x2≠0:=snz hx
   have hu2:u^2≠0:=pnz 2 hu
   field_simp [hsub,hu,hu2]
  simp only [Point.some.injEq]
  refine ⟨?_,?_⟩
  ·
   rw [hsl]
   simp only [addX,L179,zero_mul,add_zero]
   ring
  rw [hsl,addY,addY,
    L152,L152]
  simp only [negAddY,addX,
    L179,zero_mul,add_zero]
  ring
lemma L50 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2 u:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hu:u≠0) :
  Injective (L151 h1 h2 h12 hu):=by
 rintro (_ | ⟨x1,y1,_⟩) (_ | ⟨x2,y2,_⟩) h
 · rfl
 · simp [L151] at h
 · simp [L151] at h
 ·
  simp only [L151,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
   Point.some.injEq] at h
  exact (Point.some.injEq ..).mpr
   ⟨mul_left_cancel₀ (pnz 2 hu) h.1,mul_left_cancel₀ (pnz 3 hu) h.2⟩
def L148 {F:Type*} [Field F] [DecidableEq F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) :
  (L179 e1 e2).Point →+ (L179 (-e1) (e2-e1)).Point where
 toFun
  | 0=>0
  | .some x y h=>.some (x-e1) y <| by
    have h1':-e1≠0:=neg_ne_zero.mpr h1
    have h2':e2-e1≠0:=snz h12.symm
    have h12':-e1≠e2-e1:=fun heq=>h2 (by linear_combination -heq)
    rw [L39 h1' h2' h12']
    have heq:=(L39 h1 h2 h12 x y).mp h
    calc
     y^2=x*(x-e1)*(x-e2):=heq
     _ = (x-e1)*((x-e1) - -e1)*((x-e1)-(e2-e1)):=by ring
 map_zero':=rfl
 map_add':=by
  rintro (_ | ⟨x1,y1,hP⟩) (_ | ⟨x2,y2,hQ⟩)
  · rfl
  ·
   have hL:(0:(L179 e1 e2).Point)+.some x2 y2 hQ=.some x2 y2 hQ:=zero_add _
   change (match (0:(L179 e1 e2).Point)+.some x2 y2 hQ with | _=>_) =
    (0:(L179 (-e1) (e2-e1)).Point)+_
   rw [hL];exact (zero_add _).symm
  ·
   have hL:.some x1 y1 hP+(0:(L179 e1 e2).Point)=.some x1 y1 hP:=add_zero _
   change (match .some x1 y1 hP+(0:(L179 e1 e2).Point) with | _=>_) =
    _+(0:(L179 (-e1) (e2-e1)).Point)
   rw [hL];exact (add_zero _).symm
  by_cases hxy:x1=x2∧y1=(L179 e1 e2).negY x2 y2
  ·
   have hxy':x1-e1=x2-e1 ∧
     y1=(L179 (-e1) (e2-e1)).negY (x2-e1) y2:=by
    rw [L152] at hxy ⊢
    exact ⟨congrArg (· - e1) hxy.1,hxy.2⟩
   rw [Point.add_of_Y_eq hxy.1 hxy.2,
     Point.add_of_Y_eq hxy'.1 hxy'.2]
  have hxy':¬ (x1-e1=x2-e1 ∧
    y1=(L179 (-e1) (e2-e1)).negY (x2-e1) y2):=by
   rintro ⟨hx,hy⟩
   rw [L152] at hy
   exact hxy ⟨sub_left_inj.mp hx,by rw [L152];exact hy⟩
  rw [Point.add_some hxy,
    Point.add_some hxy']
  have hsl:(L179 (-e1) (e2-e1)).slope (x1-e1) (x2-e1) y1 y2 =
    (L179 e1 e2).slope x1 x2 y1 y2:=by
   by_cases hx:x1=x2
   ·
    have hy:y1≠(L179 e1 e2).negY x2 y2:=fun hy=>hxy ⟨hx,hy⟩
    have hy':y1≠(L179 (-e1) (e2-e1)).negY (x2-e1) y2 :=
     fun hy'=>hxy' ⟨congrArg (· - e1) hx,hy'⟩
    rw [slope_of_Y_ne hx hy,
      slope_of_Y_ne (congrArg (· - e1) hx) hy',
      L152,L152]
    simp only [L179,zero_mul,sub_zero]
    congr 1;ring
   ·
    have hx':x1-e1≠x2-e1:=fun h=>hx (sub_left_inj.mp h)
    rw [slope_of_X_ne hx,
      slope_of_X_ne hx']
    congr 1;ring
  simp only [Point.some.injEq]
  refine ⟨?_,?_⟩
  ·
   rw [hsl]
   simp only [addX,L179,zero_mul,add_zero]
   ring
  rw [hsl,addY,addY,
    L152,L152]
  simp only [negAddY,addX,
    L179,zero_mul,add_zero]
  ring
lemma L11 (e1 e2:Z) (h1:e1≠0) (h2:e2≠0) :
  ∃ (d:ℕ) (e₁' e₂':Z),0 < d ∧
   e1=(d:Z)^2*e₁'∧e2=(d:Z)^2*e₂' ∧
   ∀ p:ℕ,p.Prime→¬ ((p:Z)^2∣e₁'∧(p:Z)^2∣e₂'):=by
 suffices ∀ n:ℕ,∀ a b:Z,a≠0→b≠0→Int.gcd a b ≤ n →
   ∃ (d:ℕ) (a' b':Z),0 < d∧a=(d:Z)^2*a'∧b=(d:Z)^2*b' ∧
    ∀ p:ℕ,p.Prime→¬ ((p:Z)^2∣a'∧(p:Z)^2∣b') by
  exact this (Int.gcd e1 e2) e1 e2 h1 h2 le_rfl
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro a b ha hb hle
  by_cases hex:∃ p:ℕ,p.Prime∧(p:Z)^2∣a∧(p:Z)^2∣b
  ·
   obtain ⟨p,hp,⟨a₁,ha₁⟩,⟨b1,hb₁⟩⟩:=hex
   have ha₁0:a₁≠0:=fun h=>ha (by rw [ha₁,h,mul_zero])
   have hb₁0:b1≠0:=fun h=>hb (by rw [hb₁,h,mul_zero])
   have hgcd_eq:Int.gcd a b=p^2*Int.gcd a₁ b1:=by
    rw [ha₁,hb₁]
    have:Int.gcd ((p:Z)^2*a₁) ((p:Z)^2*b1) =
      ((p:Z)^2).natAbs*Int.gcd a₁ b1:=Int.gcd_mul_left _ _ _
    simpa [natAbs_pow] using this
   have hlt:Int.gcd a₁ b1 < n:=by
    have hpos:0 < Int.gcd a₁ b1:=gcd_pos_iff.mpr (Or.inl ha₁0)
    have hp2:4 ≤ p^2:=by nlinarith [hp.two_le]
    nlinarith [hgcd_eq,hle]
   obtain ⟨d,a',b',hd,ha',hb',hsf⟩:=ih (Int.gcd a₁ b1) hlt a₁ b1 ha₁0 hb₁0 le_rfl
   refine ⟨p*d,a',b',Nat.mul_pos hp.pos hd,?_,?_,hsf⟩
   · rw [ha₁,ha'];push_cast;ring
   · rw [hb₁,hb'];push_cast;ring
  ·
   push Not at hex
   exact ⟨1,a,b,Nat.one_pos,by simp,by simp,fun p hp h=>hex p hp h.1 h.2⟩
lemma L43 (D:Fin 4→Fin 4→Z)
  (p:Fin 4→ℕ) (hp0:p 0≠0)
  (heq:∀ i j k,(p i:Z)^2*D j k-(p j:Z)^2*D i k+(p k:Z)^2*D i j=0) :
  D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2=0:=by
 have h012:=heq 0 1 2
 have h013:=heq 0 1 3
 have h023:=heq 0 2 3
 have hp0sq:((p 0:Z)^2)≠0:=pnz 2 (ncnz hp0)
 have hmul:(p 0:Z)^2*(D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2)=0:=by
  linear_combination D 0 1*h023-D 0 2*h013+D 0 3*h012
 exact (mul_eq_zero.mp hmul).resolve_left hp0sq
lemma L65 (D:Fin 4→Fin 4→Z)
  (hDne:∀ i j,i≠j→D i j≠0)
  (hpl:D 0 1*D 2 3-D 0 2*D 1 3+D 0 3*D 1 2=0)
  (p:Fin 4→ℕ) (hpPrime:∀ i,(p i).Prime)
  (heq:∀ i j k,(p i:Z)^2*D j k-(p j:Z)^2*D i k+(p k:Z)^2*D i j=0) :
  let e1:Q:=(D 0 3*D 1 2:Z)
  let e2:Q:=(D 0 2*D 1 3:Z)
  let x:Q:=(D 0 2*D 0 3:Z)*(p 1:Q)^2/(p 0:Q)^2
  let y:Q:=(D 0 1*D 0 2*D 0 3:Z)*((p 1:Q)*(p 2:Q)*(p 3:Q))/(p 0:Q)^3
  (L179 e1 e2).Nonsingular x y:=by
 intro e1 e2 x y
 have h1:e1≠0 :=
  icnz (mnz (hDne 0 3 (by decide)) (hDne 1 2 (by decide)))
 have h2:e2≠0 :=
  icnz (mnz (hDne 0 2 (by decide)) (hDne 1 3 (by decide)))
 have h12:e1≠e2:=by
  intro he
  have hZ:D 0 3*D 1 2=D 0 2*D 1 3:=cast_injective he
  exact mnz (hDne 0 1 (by decide)) (hDne 2 3 (by decide)) (by linarith)
 rw [L39 h1 h2 h12]
 have hp0:(p 0:Q)≠0:=ncnz (hpPrime 0).ne_zero
 have h012:((p 0:Q)^2*(D 1 2:Q)-(p 1:Q)^2*(D 0 2:Q) +
   (p 2:Q)^2*(D 0 1:Q))=0:=by exact_mod_cast heq 0 1 2
 have h013:((p 0:Q)^2*(D 1 3:Q)-(p 1:Q)^2*(D 0 3:Q) +
   (p 3:Q)^2*(D 0 1:Q))=0:=by exact_mod_cast heq 0 1 3
 have hx1:x-e1=(D 0 3:Q)*(D 0 1:Q)*(p 2:Q)^2/(p 0:Q)^2:=by
  dsimp [x,e1];push_cast;field_simp [hp0];linear_combination -(D 0 3:Q)*h012
 have hx2:x-e2=(D 0 2:Q)*(D 0 1:Q)*(p 3:Q)^2/(p 0:Q)^2:=by
  dsimp [x,e2];push_cast;field_simp [hp0];linear_combination -(D 0 2:Q)*h013
 rw [hx1,hx2]
 dsimp [x,y]
 push_cast
 field_simp [hp0]
def L154:Subgroup Qˣ where
 carrier:={ u | ∃ v:Qˣ,v^2=u }
 mul_mem':=by rintro _ _ ⟨v1,rfl⟩ ⟨v2,rfl⟩;exact ⟨v1*v2,mul_pow _ _ 2⟩
 one_mem':=⟨1,one_pow 2⟩
 inv_mem':=by rintro _ ⟨v,rfl⟩;exact ⟨v⁻¹,inv_pow _ 2⟩
noncomputable def L172 (q:Q):Qˣ⧸L154 :=
 if h:q=0 then 1 else QuotientGroup.mk (Units.mk0 q h)
lemma L87 (a:Qˣ⧸L154):a*a=1:=by
 obtain ⟨u,rfl⟩:=QuotientGroup.mk_surjective a
 rw [← QuotientGroup.mk_mul,QuotientGroup.eq_one_iff]
 exact ⟨u,pow_two u⟩
lemma L137:L172 1=1:=by
 simp only [L172,one_ne_zero,dite_false]
 rw [QuotientGroup.eq_one_iff]
 exact ⟨1,by ext;simp⟩
lemma L143 {a b:Q} (ha:a≠0) (hb:b≠0) :
  L172 (a*b)=L172 a*L172 b:=by
 simp only [L172,dif_neg (mnz ha hb),dif_neg ha,dif_neg hb,← QuotientGroup.mk_mul]
 congr 1;ext;rfl
lemma L158 {a:Q} (ha:a≠0):L172 (a^2)=1:=by
 simp only [L172,dif_neg (pnz 2 ha)]
 rw [QuotientGroup.eq_one_iff]
 exact ⟨Units.mk0 a ha,by ext;simp [pow_two]⟩
lemma L68 {a:Q} (ha:a≠0) :
  L172 a=1↔∃ v:Q,v^2=a:=by
 simp only [L172,dif_neg ha]
 rw [QuotientGroup.eq_one_iff]
 change (∃ v:Qˣ,v^2=Units.mk0 a ha)↔∃ v:Q,v^2=a
 constructor
 ·
  rintro ⟨v,hv⟩
  exact ⟨v,by simpa using congrArg Units.val hv⟩
 ·
  rintro ⟨v,hv⟩
  have hv0:v≠0:=fun h=>ha (by rw [← hv,h,zero_pow two_ne_zero])
  exact ⟨Units.mk0 v hv0,by ext;simpa using hv⟩
lemma L145 {a:Q} (ha:a≠0):L172 a⁻¹=L172 a:=by
 have h1:L172 a*L172 a=1:=L87 _
 have h2:L172 a⁻¹*L172 a=1:=by
  rw [← L143 (inv_ne_zero ha) ha,inv_mul_cancel₀ ha,L137]
 exact mul_right_cancel (h2.trans h1.symm)
lemma L141 {a b:Q} (ha:a≠0) (hb:b≠0) :
  L172 (a/b)=L172 a*L172 b:=by
 rw [div_eq_mul_inv,L143 ha (inv_ne_zero hb),L145 hb]
noncomputable def L156 (e1 e2:Q) :
  (L179 e1 e2).Point→(Qˣ⧸L154) × (Qˣ⧸L154)
 | 0=>(1,1)
 | .some x _ _ =>
   if x=0 then (L172 (e1*e2),L172 (-e1))
   else if x=e1 then (L172 e1,L172 (e1*(e1-e2)))
   else (L172 x,L172 (x-e1))
lemma L24 {e1 e2 x y:Q} (hP:(L179 e1 e2).Nonsingular x y)
  (hx:x≠0):(L156 e1 e2 (.some x y hP)).1=L172 x:=by
 simp only [L156,if_neg hx]
 split_ifs with h
 · rw [h]
 · rfl
lemma L103 {e1 e2:Q} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {x y:Q} (hP:(L179 e1 e2).Nonsingular x y) (hx2:x≠e2) :
  (L156 e1 e2 (.some x y hP)).1*(L156 e1 e2 (.some x y hP)).2 =
   L172 (x-e2):=by
 have heq:=(L39 h1 h2 h12 x y).mp hP
 by_cases hx0:x=0
 ·
  simp only [L156,if_pos hx0]
  rw [hx0,zero_sub,← L143 (mnz h1 h2) (neg_ne_zero.mpr h1),
   show e1*e2*-e1=e1^2*(-e2) by ring,
   L143 (pnz 2 h1) (neg_ne_zero.mpr h2),L158 h1,one_mul]
 by_cases hx1:x=e1
 ·
  simp only [L156,if_neg hx0,if_pos hx1]
  rw [hx1,← L143 h1 (mnz h1 (snz h12)),
   show e1*(e1*(e1-e2))=e1^2*(e1-e2) by ring,
   L143 (pnz 2 h1) (snz h12),L158 h1,one_mul]
 simp only [L156,if_neg hx0,if_neg hx1]
 have hy0:y≠0:=by
  intro hy;rw [hy,zero_pow two_ne_zero] at heq
  exact mnz (mnz hx0 (snz hx1)) (snz hx2) heq.symm
 rw [← L143 hx0 (snz hx1)]
 have hsq:L172 (x*(x-e1)*(x-e2))=1:=by
  rw [← heq];exact L158 hy0
 rw [L143 (mnz hx0 (snz hx1)) (snz hx2)] at hsq
 exact mul_right_cancel (hsq.trans (L87 _).symm)
lemma L113 {e1 e2:Q} (P:(L179 e1 e2).Point) :
  L156 e1 e2 (-P)=L156 e1 e2 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L156 e1 e2 (.some x ((L179 e1 e2).negY x y) _)=_
  simp [L156]
lemma L74 {e1 e2:ℚ} (he1:e1≠0) (he2:e2≠0) (he12:e1≠e2)
  (P Q:(L179 e1 e2).Point) :
  (L156 e1 e2 (P+Q)).1=(L156 e1 e2 P).1*(L156 e1 e2 Q).1:=by
 have hcol:∀ {x1 y1 x2 y2 x3 y3 ℓ:ℚ}
   (hP:(L179 e1 e2).Nonsingular x1 y1) (hQ:(L179 e1 e2).Nonsingular x2 y2)
   (hR:(L179 e1 e2).Nonsingular x3 y3),
   x3=(L179 e1 e2).addX x1 x2 ℓ →
   ℓ=(L179 e1 e2).slope x1 x2 y1 y2 →
   ¬ (x1=x2∧y1=(L179 e1 e2).negY x2 y2) →
   (L156 e1 e2 (.some x3 y3 hR)).1 =
    (L156 e1 e2 (.some x1 y1 hP)).1*(L156 e1 e2 (.some x2 y2 hQ)).1:=by
  intro x1 y1 x2 y2 x3 y3 ℓ hP hQ hR hx₃ hℓ hne
  have hPeq:=(L39 he1 he2 he12 x1 y1).mp hP
  have hQeq:=(L39 he1 he2 he12 x2 y2).mp hQ
  have hpoly:=addPolynomial_slope hP.1 hQ.1 hne
  rw [← hℓ,← hx₃] at hpoly
  have hval0:=congrArg (fun f=>f.eval 0) hpoly
  simp only [addPolynomial_eq,Polynomial.eval_neg,
   Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
   Cubic.toPoly,Polynomial.eval_add,Polynomial.eval_pow,zero_sub,
   mul_zero,zero_mul,add_zero,L179] at hval0
  have hvieta:x1*x2*x3=(y1 - ℓ*x1)^2:=by
   have:-(-(x1^2*ℓ^2)+2*x1*y1*ℓ - y1^2)=-(-x1*-x2*-x3):=by
    simpa [sub_eq_add_neg] using hval0
   linear_combination -this
  by_cases h1:x1=0
  ·
   subst h1
   have hy1:y1=0:=by nlinarith [hPeq]
   subst hy1
   by_cases h2:x2=0
   ·
    subst h2
    have hy2:y2=0:=by nlinarith [hQeq]
    subst hy2
    exact (hne ⟨rfl,by rw [L152,neg_zero]⟩).elim
   have hℓ':ℓ=y2/x2:=by
    rw [hℓ,slope_of_X_ne (Ne.symm h2)];field_simp [h2];ring
   have hx3':x3=e1*e2/x2:=by
    rw [hx₃,addX,L179,hℓ']
    field_simp [h2];linear_combination hQeq
   have hx30:x3≠0:=by rw [hx3'];exact div_ne_zero (mnz he1 he2) h2
   rw [L24 hR hx30,L24 hQ h2]
   simp only [L156,ite_true]
   rw [hx3',L141 (mnz he1 he2) h2]
  by_cases h2:x2=0
  ·
   subst h2
   have hy2:y2=0:=by nlinarith [hQeq]
   subst hy2
   have hℓ':ℓ=y1/x1:=by
    rw [hℓ,slope_of_X_ne h1];field_simp [h1];ring
   have hx3':x3=e1*e2/x1:=by
    rw [hx₃,addX,L179,hℓ']
    field_simp [h1];linear_combination hPeq
   have hx30:x3≠0:=by rw [hx3'];exact div_ne_zero (mnz he1 he2) h1
   rw [L24 hR hx30,L24 hP h1]
   simp only [L156,ite_true]
   rw [hx3',L141 (mnz he1 he2) h1,mul_comm]
  by_cases h3:x3=0
  ·
   have hlin:y1=ℓ*x1:=by
    have h0:(y1 - ℓ*x1)^2=0:=by rw [← hvieta,h3,mul_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
   have hmul12:x1*x2=e1*e2:=by
    have hx3eq:ℓ^2+(e1+e2)-x1-x2=0:=by
     rw [← h3,hx₃,addX,L179];ring
    have hℓsq:ℓ^2*x1^2=x1*(x1-e1)*(x1-e2):=by
     rw [← mul_pow,← hlin];exact hPeq
    have h12:x1^2≠0:=pnz 2 h1
    have hmul0:x1*(x1*x2-e1*e2)=0:=by
     linear_combination hℓsq-x1^2*hx3eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left h1)
   rw [L24 hP h1,L24 hQ h2]
   simp only [L156,h3,ite_true]
   rw [← L143 h1 h2,hmul12]
  have h123:x1*x2*x3≠0:=mnz (mnz h1 h2) h3
  have hsq:L172 (x1*x2*x3)=1 :=
   (L68 h123).mpr ⟨y1 - ℓ*x1,hvieta.symm⟩
  rw [L143 (mnz h1 h2) h3,L143 h1 h2] at hsq
  rw [L24 hP h1,L24 hQ h2,
    L24 hR h3]
  calc
   L172 x3=(L172 x1*L172 x2*L172 x3)*L172 x3:=by
    rw [hsq,one_mul]
   _ = L172 x1*L172 x2:=by rw [mul_assoc,L87,mul_one]
 cases P with
 | zero =>
  change (L156 e1 e2 ((0:(L179 e1 e2).Point)+Q)).1 =
   (L156 e1 e2 0).1*(L156 e1 e2 Q).1
  rw [zero_add];simp [L156]
 | some x1 y1 hP =>
  cases Q with
  | zero =>
   change (L156 e1 e2 (.some x1 y1 hP+(0:(L179 e1 e2).Point))).1 =
    (L156 e1 e2 (.some x1 y1 hP)).1*(L156 e1 e2 0).1
   rw [add_zero];simp [L156]
  | some x2 y2 hQ =>
   by_cases hxy:x1=x2∧y1=(L179 e1 e2).negY x2 y2
   ·
    rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have hQneg:(Point.some x2 y2 hQ) =
      -(Point.some x1 y1 hP):=by
     rw [Point.neg_some]
     simp only [Point.some.injEq,L152]
     rw [L152] at hxy
     exact ⟨hxy.1.symm,by linear_combination hxy.2⟩
    rw [hQneg,L113,L87];rfl
   ·
    rw [Point.add_some hxy]
    exact hcol hP hQ _ rfl rfl hxy
lemma L107 {e1 e2:ℚ} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P Q:(L179 e1 e2).Point) :
  L156 e1 e2 (P+Q)=L156 e1 e2 P*L156 e1 e2 Q:=by
 have hfst:=L74 h1 h2 h12 P Q
 have h1':-e1≠0:=neg_ne_zero.mpr h1
 have h2':e2-e1≠0:=snz h12.symm
 have h12':-e1≠e2-e1:=fun heq=>h2 (by linear_combination -heq)
 have hsnd_eq:∀ R:(L179 e1 e2).Point,
   (L156 e1 e2 R).2 =
    (L156 (-e1) (e2-e1) (L148 h1 h2 h12 R)).1:=by
  intro R
  cases R with
  | zero=>rfl
  | some x y hR =>
   simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
   by_cases hx0:x=0
   ·
    simp only [L156,if_pos hx0]
    rw [hx0,zero_sub,if_neg h1',if_pos rfl]
   by_cases hx1:x=e1
   ·
    simp only [L156,if_neg hx0,if_pos hx1]
    rw [hx1,sub_self,if_pos rfl]
    congr 1;ring
   ·
    have hne0:x-e1≠0:=snz hx1
    rw [L24 _ hne0]
    simp only [L156,if_neg hx0,if_neg hx1]
 have hsnd:(L156 e1 e2 (P+Q)).2 =
   (L156 e1 e2 P).2*(L156 e1 e2 Q).2:=by
  rw [hsnd_eq,map_add,L74 h1' h2' h12',← hsnd_eq,← hsnd_eq]
 exact Prod.ext hfst hsnd
lemma L114 {e1 e2 xQ yQ x y:ℚ}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hQ:(L179 e1 e2).Nonsingular xQ yQ) (hP:(L179 e1 e2).Nonsingular x y)
  (hyQ:yQ≠0)
  (hx:(xQ^2-e1*e2)^2=4*yQ^2*x) :
  let Q:(L179 e1 e2).Point:=.some xQ yQ hQ
  let P:(L179 e1 e2).Point:=.some x y hP
  Q+Q=P∨(-Q)+(-Q)=P:=by
 intro Q P
 have hQeq:=(L39 h1 h2 h12 xQ yQ).mp hQ
 have hPeq:=(L39 h1 h2 h12 x y).mp hP
 have hne:¬ (xQ=xQ∧yQ=(L179 e1 e2).negY xQ yQ):=by
  rintro ⟨_,h⟩;rw [L152] at h;exact hyQ (by linear_combination h/2)
 have h2y:2*yQ≠0:=mnz two_ne_zero hyQ
 have hsl:(L179 e1 e2).slope xQ xQ yQ yQ =
   (3*xQ^2-2*(e1+e2)*xQ+e1*e2)/(2*yQ):=by
  rw [slope_of_Y_ne rfl (fun h=>hne ⟨rfl,h⟩),L152]
  simp only [L179,zero_mul,sub_zero];congr 1 <;> ring
 have hx_add:(L179 e1 e2).addX xQ xQ ((L179 e1 e2).slope xQ xQ yQ yQ)=x:=by
  rw [hsl,addX,L179]
  field_simp [h2y]
  have h4:2^2*yQ^2*x=(xQ^2-e1*e2)^2:=by linear_combination -hx
  rw [h4,hQeq];ring
 have hQQ:Q+Q=.some _ _ (nonsingular_add hQ hQ hne) :=
  Point.add_some hne
 have hy_sq:((L179 e1 e2).addY xQ xQ yQ ((L179 e1 e2).slope xQ xQ yQ yQ))^2=y^2:=by
  have hns:=(L39 h1 h2 h12 _ _).mp
   (nonsingular_add hQ hQ hne)
  rw [hx_add,← hPeq] at hns
  exact hns
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_pos | hy_neg
 ·
  left
  rw [hQQ]
  exact (Point.some.injEq ..).mpr ⟨hx_add,hy_pos⟩
 right
 rw [← neg_add,hQQ,Point.neg_some]
 dsimp only [P]
 simp only [Point.some.injEq,L152]
 exact ⟨hx_add,by rw [hy_neg,neg_neg]⟩
lemma L0 {e1 e2:ℚ}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {P:(L179 e1 e2).Point} (hker:L156 e1 e2 P=(1,1)) :
  ∃ Q:(L179 e1 e2).Point,Q+Q=P:=by
 cases P with
 | zero=>exact ⟨0,add_zero 0⟩
 | some x y hP =>
  have heq:=(L39 h1 h2 h12 x y).mp hP
  by_cases hx0:x=0
  ·
   have hy0:y=0:=by rw [hx0] at heq;nlinarith [heq]
   have hker':L172 (e1*e2)=1∧L172 (-e1)=1:=by
    simpa [L156,hx0] using hker
   obtain ⟨v,hv⟩:=(L68 (neg_ne_zero.mpr h1)).mp hker'.2
   obtain ⟨u,hu⟩:=(L68 (mnz h1 h2)).mp hker'.1
   have hv0:v≠0:=fun h=>h1 (by rw [h] at hv;linarith)
   have hu0:u≠0:=fun h=>mnz h1 h2 (by rw [← hu,h,zero_pow two_ne_zero])
   let w:=u/v
   have huvw:u=v*w:=by dsimp [w];field_simp [hv0]
   have hw:w^2=-e2:=by dsimp [w];rw [div_pow,hu,hv];field_simp [hv0]
   have hvw:v+w≠0:=by
    intro h
    have hv2:v^2=w^2:=by linear_combination (v-w)*h
    exact h12 (by linarith)
   have hQns:(L179 e1 e2).Nonsingular u (u*(v+w)):=by
    rw [L39 h1 h2 h12]
    have he1:e1=-v^2:=by linarith
    have he2:e2=-w^2:=by linarith
    rw [he1,he2,huvw];ring
   rcases L114 h1 h2 h12 hQns hP (mnz hu0 hvw)
     (by rw [hx0,hu];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  by_cases hx1:x=e1
  ·
   have hker':L172 e1=1∧L172 (e1*(e1-e2))=1:=by
    simpa [L156,hx0,hx1,h1] using hker
   obtain ⟨u,hu⟩:=(L68 h1).mp hker'.1
   obtain ⟨t,ht⟩:=(L68 (mnz h1 (snz h12))).mp hker'.2
   have hu0:u≠0:=fun h=>h1 (by rw [← hu,h,zero_pow two_ne_zero])
   let w:=t/u
   have hw:w^2=e1-e2:=by dsimp [w];rw [div_pow,ht,hu];field_simp [hu0]
   have he2:e2=u^2-w^2:=by linarith
   have hw0:w≠0:=fun h=>h12 (by rw [h] at hw;linarith)
   have huw:u+w≠0:=fun h=>h2 (by rw [he2];linear_combination (u-w)*h)
   have hQns:(L179 e1 e2).Nonsingular (u*(u+w)) (u*w*(u+w)):=by
    rw [L39 h1 h2 h12,← hu,he2];ring
   rcases L114 h1 h2 h12 hQns hP (mnz (mnz hu0 hw0) huw)
     (by rw [hx1,← hu,he2];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  by_cases hx2:x=e2
  ·
   have hker':L172 e2=1∧L172 (e2-e1)=1:=by
    simpa [L156,hx0,hx1,hx2,h2,h12.symm] using hker
   obtain ⟨u,hu⟩:=(L68 h2).mp hker'.1
   obtain ⟨v,hv⟩:=(L68 (snz h12.symm)).mp hker'.2
   have hu0:u≠0:=fun h=>h2 (by rw [← hu,h,zero_pow two_ne_zero])
   have hv0:v≠0:=fun h=>h12 (by rw [h] at hv;linarith)
   have he1:e1=u^2-v^2:=by linarith
   have huv:u+v≠0:=fun h=>h1 (by rw [he1];linear_combination (u-v)*h)
   have hQns:(L179 e1 e2).Nonsingular (u*(u+v)) (u*v*(u+v)):=by
    rw [L39 h1 h2 h12,← hu,he1];ring
   rcases L114 h1 h2 h12 hQns hP (mnz (mnz hu0 hv0) huv)
     (by rw [hx2,← hu,he1];ring) with h | h
   · exact ⟨_,h⟩
   · exact ⟨_,h⟩
  have hprod:=L103 h1 h2 h12 hP hx2
  rw [hker,one_mul] at hprod
  have hker':L172 x=1∧L172 (x-e1)=1:=by
   simpa [L156,hx0,hx1] using hker
  obtain ⟨u,hu⟩:=(L68 hx0).mp hker'.1
  obtain ⟨v,hv⟩:=(L68 (snz hx1)).mp hker'.2
  obtain ⟨w,hw⟩:=(L68 (snz hx2)).mp hprod.symm
  have he1:e1=u^2-v^2:=by linarith
  have he2:e2=u^2-w^2:=by linarith
  have huv:u+v≠0:=fun h=>h1 (by rw [he1];linear_combination (u-v)*h)
  have huw:u+w≠0:=fun h=>h2 (by rw [he2];linear_combination (u-w)*h)
  have hvw:v+w≠0:=fun h=>h12 (by rw [he1,he2];linear_combination -(v-w)*h)
  have hQns:(L179 e1 e2).Nonsingular ((u+v)*(u+w)) ((u+v)*(u+w)*(v+w)):=by
   rw [L39 h1 h2 h12,he1,he2];ring
  rcases L114 h1 h2 h12 hQns hP (mnz (mnz huv huw) hvw)
    (by rw [← hu,he1,he2];ring) with h | h
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩
lemma L15 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {x y:Q} (heq:y^2=x*(x-e1)*(x-e2))
  {p:ℕ} [Fact p.Prime] (hp:¬ ((p:Z)∣e1*e2*(e1-e2))) :
  (x≠0→Even (vQ p x))∧(x-e1≠0→Even (vQ p (x-e1))):=by
 have hp_e1:¬ ((p:Z)∣e1):=fun h=>hp (dvd_mul_l (dvd_mul_l h _) _)
 have hp_e2:¬ ((p:Z)∣e2):=fun h=>hp (dvd_mul_l (dvd_mul_r h _) _)
 have hp_12:¬ ((p:Z)∣e1-e2):=fun h=>hp (dvd_mul_r h _)
 have hve1:vQ p (e1:Q)=0:=by
  rw [vQ_int];exact_mod_cast padicValInt.eq_zero_of_not_dvd hp_e1
 have hve2:vQ p (e2:Q)=0:=by
  rw [vQ_int];exact_mod_cast padicValInt.eq_zero_of_not_dvd hp_e2
 have hv12:vQ p ((e1-e2:Z):Q)=0:=by
  rw [vQ_int];exact_mod_cast padicValInt.eq_zero_of_not_dvd hp_12
 constructor
 ·
  intro hx0
  by_cases hx1:x-e1=0
  · rw [sub_eq_zero.mp hx1,hve1];exact Even.zero
  by_cases hx2:x-e2=0
  · rw [sub_eq_zero.mp hx2,hve2];exact Even.zero
  have hy0:y≠0:=by
   intro hy;rw [hy,zero_pow two_ne_zero] at heq
   exact mnz (mnz hx0 hx1) hx2 heq.symm
  have hval:=congrArg (vQ p) heq
  rw [pow_two,vQ_mul hy0 hy0,vQ_mul (mnz hx0 hx1) hx2,
    vQ_mul hx0 hx1] at hval
  by_cases hneg:vQ p x < 0
  ·
   have hvx1:vQ p (x-e1)=vQ p x:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:Q))
     (by simpa [sub_eq_add_neg] using hx1) hx0 (neg_ne_zero.mpr (icnz h1))
     (by rw [vQ_neg,hve1];exact hneg.ne)
    simpa [sub_eq_add_neg,vQ_neg,hve1,min_eq_left hneg.le] using this
   have hvx2:vQ p (x-e2)=vQ p x:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e2:Q))
     (by simpa [sub_eq_add_neg] using hx2) hx0 (neg_ne_zero.mpr (icnz h2))
     (by rw [vQ_neg,hve2];exact hneg.ne)
    simpa [sub_eq_add_neg,vQ_neg,hve2,min_eq_left hneg.le] using this
   rw [hvx1,hvx2] at hval
   exact ⟨vQ p y-vQ p x,by linarith⟩
  push Not at hneg
  by_cases hpos:0 < vQ p x
  ·
   have hvx1:vQ p (x-e1)=0:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:Q))
     (by simpa [sub_eq_add_neg] using hx1) hx0 (neg_ne_zero.mpr (icnz h1))
     (by rw [vQ_neg,hve1];exact hpos.ne')
    simpa [sub_eq_add_neg,vQ_neg,hve1,min_eq_right hpos.le] using this
   have hvx2:vQ p (x-e2)=0:=by
    have:=vQ_add_min (p:=p) (q:=x) (r:=-(e2:Q))
     (by simpa [sub_eq_add_neg] using hx2) hx0 (neg_ne_zero.mpr (icnz h2))
     (by rw [vQ_neg,hve2];exact hpos.ne')
    simpa [sub_eq_add_neg,vQ_neg,hve2,min_eq_right hpos.le] using this
   rw [hvx1,hvx2] at hval
   exact ⟨vQ p y,by linarith⟩
  ·
   have:vQ p x=0:=by omega
   rw [this];exact Even.zero
 intro hx1
 by_cases hx0:x=0
 · rw [hx0,zero_sub,vQ_neg,hve1];exact Even.zero
 by_cases hx2:x-e2=0
 ·
  have hxe:x-e1=-((e1-e2:Z):Q):=by
   have:x=e2:=sub_eq_zero.mp hx2;push_cast;linarith
  rw [hxe,vQ_neg,hv12];exact Even.zero
 have hy0:y≠0:=by
  intro hy;rw [hy,zero_pow two_ne_zero] at heq
  exact mnz (mnz hx0 hx1) hx2 heq.symm
 have hval:=congrArg (vQ p) heq
 rw [pow_two,vQ_mul hy0 hy0,vQ_mul (mnz hx0 hx1) hx2,
   vQ_mul hx0 hx1] at hval
 by_cases hneg:vQ p (x-e1) < 0
 ·
  have hvx0:vQ p x=vQ p (x-e1):=by
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=(e1:Q))
    (by simpa using hx0) hx1 (icnz h1) (by rw [hve1];exact hneg.ne)
   simpa [hve1,min_eq_left hneg.le] using this
  have hvx2:vQ p (x-e2)=vQ p (x-e1):=by
   have hsum:(x-e1)+((e1-e2:Z):Q)=x-e2:=by push_cast;ring
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=((e1-e2:Z):Q))
    (by rwa [hsum]) hx1 (icnz (snz h12)) (by rw [hv12];exact hneg.ne)
   rw [hsum,hv12,min_eq_left hneg.le] at this
   exact this
  rw [hvx0,hvx2] at hval
  exact ⟨vQ p y-vQ p (x-e1),by linarith⟩
 push Not at hneg
 by_cases hpos:0 < vQ p (x-e1)
 ·
  have hvx0:vQ p x=0:=by
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=(e1:Q))
    (by simpa using hx0) hx1 (icnz h1) (by rw [hve1];exact hpos.ne')
   simpa [hve1,min_eq_right hpos.le] using this
  have hvx2:vQ p (x-e2)=0:=by
   have hsum:(x-e1)+((e1-e2:Z):Q)=x-e2:=by push_cast;ring
   have:=vQ_add_min (p:=p) (q:=x-e1) (r:=((e1-e2:Z):Q))
    (by rwa [hsum]) hx1 (icnz (snz h12)) (by rw [hv12];exact hpos.ne')
   rw [hsum,hv12,min_eq_right hpos.le] at this
   exact this
  rw [hvx0,hvx2] at hval
  exact ⟨vQ p y,by linarith⟩
 ·
  have:vQ p (x-e1)=0:=by omega
  rw [this];exact Even.zero
lemma L26 {e1 e2:Z}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (S:Finset (RatPoint e1 e2)) :
  letI:=Classical.decEq ((ℚˣ⧸L154) × (ℚˣ⧸L154))
  (S.image (L156 (e1:ℚ) (e2:ℚ))).card ≤
   2^(2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)):=by
 classical
 have h1q:(e1:ℚ)≠0:=icnz he1
 have h2q:(e2:ℚ)≠0:=icnz h2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 set M:ℕ:=(e1*e2*(e1-e2)).natAbs with hMdef
 have hM0:M≠0:=inaz
  (mnz (mnz he1 h2) (snz h12))
 let Pset:=M.primeFactors
 let sig (q:ℚ):Bool × (Pset→Bool) :=
  (decide (q < 0),fun p=>decide (Odd (vQ p.1 q)))
 have hsig_eq:∀ {a b:ℚ} (ha:a≠0) (hb:b≠0),
   (∀ p:ℕ,p.Prime→p∉Pset→Even (vQ p a)∧Even (vQ p b)) →
   sig a=sig b→L172 a=L172 b:=by
  intro a b ha hb heven hsig
  have hsign:(a < 0)↔(b < 0):=by
   have:=congrArg Prod.fst hsig;simpa [sig] using this
  have hab_pos:0 < a*b:=by
   rcases lt_or_gt_of_ne ha with ha' | ha'
   · exact mul_pos_of_neg_of_neg ha' (hsign.mp ha')
   ·
    have hb':0 < b:=lt_of_le_of_ne (not_lt.mp (fun h=>not_lt.mpr ha'.le (hsign.mpr h))) hb.symm
    exact mul_pos ha' hb'
  suffices hex:∃ v:ℚ,v^2=a*b by
   have h1:=(L68 (mnz ha hb)).mpr hex
   rw [L143 ha hb] at h1
   exact mul_right_cancel (h1.trans (L87 _).symm)
  have hval_even:∀ p:ℕ,p.Prime→Even (vQ p (a*b)):=by
   intro p hp
   have:Fact p.Prime:=⟨hp⟩
   rw [vQ_mul ha hb]
   by_cases hpM:p∈Pset
   ·
    have hodd:Odd (vQ p a)↔Odd (vQ p b):=by
     have:=congrFun (congrArg Prod.snd hsig) ⟨p,hpM⟩
     simpa [sig] using this
    rcases Int.even_or_odd (vQ p a) with hae | hao
    · exact hae.add (Int.not_odd_iff_even.mp (fun hbo=>(Int.not_odd_iff_even.mpr hae) (hodd.mpr hbo)))
    · exact hao.add_odd (hodd.mp hao)
   · exact (heven p hp hpM).1.add (heven p hp hpM).2
  set q:=a*b
  have hq_pos:0 < q:=hab_pos
  have hnum_pos:0 < q.num:=Rat.num_pos.mpr hq_pos
  have hden_pos:0 < q.den:=q.den_pos
  have hnum_sq:∃ n:ℕ,q.num.natAbs=n^2:=by
   have hne0:q.num.natAbs≠0:=inaz hnum_pos.ne'
   refine ⟨∏ p∈q.num.natAbs.factorization.support,p^(q.num.natAbs.factorization p/2),?_⟩
   conv_lhs=>rw [← Nat.prod_factorization_pow_eq_self hne0]
   rw [Finsupp.prod,← prod_pow]
   apply prod_congr rfl
   intro p hp
   have hp':p.Prime:=pmn hp
   have:Fact p.Prime:=⟨hp'⟩
   have hcop:¬ p∣q.den:=by
    intro hd
    have hg:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
    rw [q.reduced] at hg;exact hp'.not_dvd_one hg
   have hvq:vQ p q=(q.num.natAbs.factorization p:Z):=by
    rw [factorization_def _ hp']
    simp only [vQ,vN_zero hcop,vZ]
    simp
   have hev:=hval_even p hp'
   rw [hvq] at hev
   obtain ⟨k,hk⟩:=hev
   have hnat:q.num.natAbs.factorization p=2*k.toNat:=by omega
   rw [hnat,← pow_mul];congr 1;omega
  have hden_sq:∃ d:ℕ,q.den=d^2:=by
   have hne0:q.den≠0:=hden_pos.ne'
   refine ⟨∏ p∈q.den.factorization.support,p^(q.den.factorization p/2),?_⟩
   conv_lhs=>rw [← Nat.prod_factorization_pow_eq_self hne0]
   rw [Finsupp.prod,← prod_pow]
   apply prod_congr rfl
   intro p hp
   have hp':p.Prime:=pmn hp
   have:Fact p.Prime:=⟨hp'⟩
   have hcop:¬ p∣q.num.natAbs:=by
    intro hd
    have hg:=Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp)
    rw [q.reduced] at hg;exact hp'.not_dvd_one hg
   have hvq:vQ p q=-(q.den.factorization p:Z):=by
    rw [factorization_def _ hp']
    simp only [vQ,vZ,vN_zero hcop]
    simp
   have hev:=hval_even p hp'
   rw [hvq,even_neg] at hev
   obtain ⟨k,hk⟩:=hev
   have hnat:q.den.factorization p=2*k.toNat:=by omega
   rw [hnat,← pow_mul];congr 1;omega
  obtain ⟨n,hn⟩:=hnum_sq
  obtain ⟨d,hd⟩:=hden_sq
  refine ⟨(n:ℚ)/(d:ℚ),?_⟩
  rw [div_pow,← num_div_den q]
  have hnum_eq:(q.num:ℚ)=(n:ℚ)^2:=by
   have:q.num=(q.num.natAbs:Z):=(Int.natAbs_of_nonneg hnum_pos.le).symm
   rw [this,hn];push_cast;ring
  have hden_eq:(q.den:ℚ)=(d:ℚ)^2:=by rw [hd];push_cast;ring
  rw [hnum_eq,hden_eq]
 let pointSig:(RatPoint e1 e2) →
   (Bool × (Pset→Bool)) × (Bool × (Pset→Bool))
  | 0=>(sig 1,sig 1)
  | .some x _ _ =>
    if x=0 then (sig ((e1*e2:Z):ℚ),sig ((-e1:Z):ℚ))
    else if x=e1 then (sig (e1:ℚ),sig ((e1*(e1-e2):Z):ℚ))
    else (sig x,sig (x-e1))
 have hcoord:∀ P:(RatPoint e1 e2),
   ∃ a b:ℚ,a≠0∧b≠0 ∧
    L156 (e1:ℚ) (e2:ℚ) P=(L172 a,L172 b) ∧
    pointSig P=(sig a,sig b) ∧
    ∀ p:ℕ,p.Prime→p∉Pset→Even (vQ p a)∧Even (vQ p b):=by
  intro P
  cases P with
  | zero =>
   refine ⟨1,1,one_ne_zero,one_ne_zero,by simp [L156,L137],rfl,
    fun p hp _=>by have:Fact p.Prime:=⟨hp⟩;simp [padicValRat.one]⟩
  | some x y hP =>
   have heq:=(L39 h1q h2q h12q x y).mp hP
   have hndvd:∀ p:ℕ,p.Prime→p∉Pset→¬ ((p:Z)∣e1*e2*(e1-e2)):=by
    intro p hp hpM hd
    exact hpM (mem_primeFactors.mpr ⟨hp,indp hd,hM0⟩)
   by_cases hx0:x=0
   ·
    refine ⟨(e1*e2:Z),(-e1:Z),
     by push_cast;exact mnz h1q h2q,
     by push_cast;exact neg_ne_zero.mpr h1q,
     by simp [L156,hx0],by simp [pointSig,hx0],fun p hp hpM=>?_⟩
    have:Fact p.Prime:=⟨hp⟩
    have hnd:=hndvd p hp hpM
    have h1':¬ ((p:Z)∣e1*e2):=fun h=>hnd (dvd_mul_l h _)
    have h2':¬ ((p:Z)∣-e1):=fun h =>
     hnd (dvd_mul_l (dvd_mul_l (dvd_neg.mp h) _) _)
    rw [vQ_int,vQ_int,
      padicValInt.eq_zero_of_not_dvd h1',padicValInt.eq_zero_of_not_dvd h2']
    exact ⟨by simp,by simp⟩
   by_cases hx1:x=e1
   ·
    refine ⟨(e1:ℚ),(e1*(e1-e2):Z),h1q,
     by push_cast;exact mnz h1q (snz h12q),
     by simp [L156,hx1,h1q],by simp [pointSig,hx1,h1q],fun p hp hpM=>?_⟩
    have:Fact p.Prime:=⟨hp⟩
    have hnd:=hndvd p hp hpM
    have h1':¬ ((p:Z)∣e1):=fun h=>hnd (dvd_mul_l (dvd_mul_l h _) _)
    have h2':¬ ((p:Z)∣e1*(e1-e2)):=fun h=>hnd (by
     have:e1*e2*(e1-e2)=e1*(e1-e2)*e2:=by ring
     rw [this];exact dvd_mul_l h _)
    rw [vQ_int,vQ_int,
      padicValInt.eq_zero_of_not_dvd h1',padicValInt.eq_zero_of_not_dvd h2']
    exact ⟨by simp,by simp⟩
   refine ⟨x,x-e1,hx0,snz hx1,
    by simp [L156,hx0,hx1],by simp [pointSig,hx0,hx1],fun p hp hpM=>?_⟩
   have:Fact p.Prime:=⟨hp⟩
   have hpair:=L15 he1 h2 h12 heq (hndvd p hp hpM)
   exact ⟨hpair.1 hx0,hpair.2 (snz hx1)⟩
 let f:(Bool × (Pset→Bool)) × (Bool × (Pset→Bool)) →
   (ℚˣ⧸L154) × (ℚˣ⧸L154):=fun s =>
  if hs:∃ P∈S,pointSig P=s then L156 (e1:ℚ) (e2:ℚ) hs.choose else (1,1)
 have hle1:(S.image (L156 (e1:ℚ) (e2:ℚ))).card ≤ (S.image pointSig).card:=by
  apply Finset.card_le_card_of_surjOn f
  intro d hd
  obtain ⟨P,hPS,rfl⟩:=mem_image.mp hd
  refine ⟨pointSig P,mem_image_of_mem pointSig hPS,?_⟩
  have hex:∃ Q∈S,pointSig Q=pointSig P:=⟨P,hPS,rfl⟩
  simp only [f,dif_pos hex]
  obtain ⟨_,hsigEQ⟩:=hex.choose_spec
  obtain ⟨a₁,b1,ha₁,hb₁,hd₁,hs₁,he₁⟩:=hcoord hex.choose
  obtain ⟨a₂,b2,ha₂,hb₂,hd₂,hs₂,he₂⟩:=hcoord P
  rw [hd₁,hd₂]
  rw [hs₁,hs₂,Prod.mk.injEq] at hsigEQ
  exact Prod.ext
   (hsig_eq ha₁ ha₂ (fun p hp hpM=>⟨(he₁ p hp hpM).1,(he₂ p hp hpM).1⟩) hsigEQ.1)
   (hsig_eq hb₁ hb₂ (fun p hp hpM=>⟨(he₁ p hp hpM).2,(he₂ p hp hpM).2⟩) hsigEQ.2)
 have hle2:(S.image pointSig).card ≤
   Fintype.card ((Bool × (Pset→Bool)) × (Bool × (Pset→Bool))) :=
  Finset.card_le_univ _
 have hcard:Fintype.card ((Bool × (Pset→Bool)) × (Bool × (Pset→Bool))) =
   2^(2*(Pset.card+1)):=by
  simp only [Fintype.card_prod,card_fun,card_bool,card_coe]
  rw [← pow_succ',← pow_add,two_mul]
 have himg:@Finset.image _ _ (Classical.decEq _) (L156 (e1:ℚ) (e2:ℚ)) S =
   S.image (L156 (e1:ℚ) (e2:ℚ)):=by
  congr 1;exact Subsingleton.elim _ _
 rw [himg]
 exact hle1.trans (hle2.trans hcard.le)
def dupF {R:Type*} [CommRing R] (e1 e2 X Z:R):R :=
 (X^2-e1*e2*Z^2)^2
def dupG {R:Type*} [CommRing R] (e1 e2 X Z:R):R :=
 4*X*Z*(X-e1*Z)*(X-e2*Z)
lemma L146 {R:Type*} [CommRing R] (e1 e2 X Z:R) :
  let a:=e1+e2
  let b:=e1*e2
  (-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3) *
   dupF e1 e2 X Z +
  (3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3) *
   dupG e1 e2 X Z=4*(e1-e2)^2*X^7:=by
 dsimp only [dupF,dupG];ring
lemma L139 {R:Type*} [CommRing R] (e1 e2 X Z:R) :
  let a:=e1+e2
  let b:=e1*e2
  (-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3) *
   dupF e1 e2 X Z +
  (3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3) *
   dupG e1 e2 X Z=4*e1^2*e2^2*(e1-e2)^2*Z^7:=by
 dsimp only [dupF,dupG];ring
noncomputable def L175 (x:Q):R :=
 log (max (x.num.natAbs:R) (x.den:R))
lemma L122 (x:Q):0 ≤ L175 x:=by
 apply log_nonneg
 have h1:(1:R) ≤ (x.den:R):=by exact_mod_cast x.den_pos
 exact h1.trans maxRight
lemma L86 {X Z:ℤ} (hZ:Z≠0) :
  L175 ((X:Q)/(Z:Q)) =
   log (max (X.natAbs:R) (Z.natAbs:R))-log (Int.gcd X Z:R):=by
 set q:Q:=(X:Q)/(Z:Q)
 set g:ℕ:=Int.gcd X Z
 have hg_pos:0 < g:=gcd_pos_iff.mpr (Or.inr hZ)
 have hg_rpos:(0:R) < (g:R):=by exact_mod_cast hg_pos
 have hXg:(g:ℤ)∣X:=Int.gcd_dvd_left X Z
 have hZg:(g:ℤ)∣Z:=Int.gcd_dvd_right X Z
 obtain ⟨X',hX'⟩:=hXg
 obtain ⟨Z',hZ'⟩:=hZg
 have hZ'0:Z'≠0:=fun h=>hZ (by rw [hZ',h,mul_zero])
 have hcop:Nat.Coprime X'.natAbs Z'.natAbs:=by
  have h1:Int.gcd X Z=g*Int.gcd X' Z':=by
   rw [hX',hZ',Int.gcd_mul_left];simp
  have h2:Int.gcd X' Z'=1:=by
   have:g*1=g*Int.gcd X' Z':=by simpa [g] using h1
   exact (Nat.mul_left_cancel hg_pos this).symm
  exact h2
 have hqeq:q=(X':Q)/(Z':Q):=by
  dsimp [q];rw [hX',hZ'];push_cast
  have hg0:(g:Q)≠0:=ncnz hg_pos.ne'
  field_simp [hg0]
 have hqnum:q.num.natAbs=X'.natAbs∧q.den=Z'.natAbs:=by
  have hmul:q.num*Z'=X'*q.den:=by
   have h1:(q.num:Q)/(q.den:Q)=(X':Q)/(Z':Q):=by
    rw [num_div_den,hqeq]
   have hd0:(q.den:Q)≠0:=ncnz q.den_pos.ne'
   have hZ'q:(Z':Q)≠0:=icnz hZ'0
   have h2:(q.num:Q)*(Z':Q)=(X':Q)*(q.den:Q):=by
    field_simp [hd0,hZ'q] at h1;linarith
   exact_mod_cast h2
  have habs:q.num.natAbs*Z'.natAbs=X'.natAbs*q.den:=by
   have:=congrArg natAbs hmul
   simpa [natAbs_mul] using this
  have hd1:q.den∣Z'.natAbs:=by
   have h1:q.den∣q.num.natAbs*Z'.natAbs:=⟨X'.natAbs,by linarith⟩
   exact (q.reduced.symm).dvd_of_dvd_mul_left h1
  have hd2:Z'.natAbs∣q.den:=by
   have h1:Z'.natAbs∣X'.natAbs*q.den:=⟨q.num.natAbs,by linarith⟩
   exact (hcop.symm).dvd_of_dvd_mul_left h1
  have hden_eq:q.den=Z'.natAbs:=Nat.dvd_antisymm hd1 hd2
  have hZ'pos:0 < Z'.natAbs:=natAbs_pos.mpr hZ'0
  have hnum_eq:q.num.natAbs=X'.natAbs:=by
   rw [hden_eq] at habs
   exact Nat.mul_right_cancel hZ'pos habs
  exact ⟨hnum_eq,hden_eq⟩
 have hmax:max (X.natAbs:R) (Z.natAbs:R) =
   (g:R)*max (q.num.natAbs:R) (q.den:R):=by
  rw [hX',hZ',natAbs_mul,natAbs_mul,hqnum.1,hqnum.2]
  push_cast
  rw [natAbs_natCast,mul_max_of_nonneg _ _ hg_rpos.le]
 have hmax_pos:(0:R) < max (q.num.natAbs:R) (q.den:R):=by
  have:(0:R) < (q.den:R):=by exact_mod_cast q.den_pos
  exact lt_of_lt_of_le this maxRight
 rw [L175,hmax,log_mul hg_rpos.ne' hmax_pos.ne']
 ring
noncomputable def L173 {e1 e2:Q}:(L179 e1 e2).Point→R
 | 0=>0
 | .some x _ _=>L175 x
lemma L125 {e1 e2:Q} (P:(L179 e1 e2).Point):0 ≤ L173 P:=by
 cases P with
 | zero=>exact le_rfl
 | some x _ _=>exact L122 x
lemma L161 {e1 e2:Q} (P:(L179 e1 e2).Point):L173 (-P)=L173 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L173 (.some x ((L179 e1 e2).negY x y) _)=_
  rfl
lemma L41 (z:Z):|(z:R)| = (z.natAbs:R):=by
 rw [← Int.cast_abs,Int.abs_eq_natAbs,cast_natCast]
lemma L136 {e1 e2 x y:Q}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hP:(L179 e1 e2).Nonsingular x y) (hy:y≠0) :
  (L179 e1 e2).addX x x ((L179 e1 e2).slope x x y y) =
   dupF e1 e2 x 1/dupG e1 e2 x 1:=by
 have hne:¬ (x=x∧y=(L179 e1 e2).negY x y):=by
  rintro ⟨_,h⟩;rw [L152] at h;exact hy (by linear_combination h/2)
 have heq:=(L39 h1 h2 h12 x y).mp hP
 have h2y:2*y≠0:=mnz two_ne_zero hy
 have hsl:(L179 e1 e2).slope x x y y =
   (3*x^2-2*(e1+e2)*x+e1*e2)/(2*y):=by
  rw [slope_of_Y_ne rfl (fun h=>hne ⟨rfl,h⟩),L152]
  simp only [L179,zero_mul,sub_zero];congr 1 <;> ring
 have hG:dupG e1 e2 x 1=4*y^2:=by
  dsimp [dupG];rw [heq];ring
 rw [hsl,addX,L179,hG]
 dsimp [dupF]
 field_simp [h2y,hy]
 rw [heq];ring
lemma L72 {e1 e2:ℤ} (h12:e1≠e2) (X Z:ℤ)
  (hZX:(Z.natAbs:R) ≤ (X.natAbs:R)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 intro M H FGmax
 have hM2:(2:R) ≤ M:=maxLeft
 have hMpos:(0:R) < M:=by linarith
 have he1M:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have hHnn:0 ≤ H:=le_trans (Nat.cast_nonneg _) maxLeft
 have hXle:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
 have hZle:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
 have hF_eqR:dupF (e1:R) (e2:R) (X:R) (Z:R)=((dupF e1 e2 X Z:ℤ):R):=by dsimp [dupF];push_cast;rfl
 have hG_eqR:dupG (e1:R) (e2:R) (X:R) (Z:R)=((dupG e1 e2 X Z:ℤ):R):=by dsimp [dupG];push_cast;rfl
 have hF_le:|((dupF e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxLeft
 have hG_le:|((dupG e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxRight
 have haM:|(e1:R)+(e2:R)| ≤ 2*M:=(abs_add_le _ _).trans (by linarith)
 have hbM:|(e1:R)*(e2:R)| ≤ M^2:=by
  rw [abs_mul];exact mul_le_mul he1M he2M (abs_nonneg _) hMpos.le |> le_trans <| by rw [sq]
 have ha2bM:|((e1:R)+(e2:R))^2-4*((e1:R)*(e2:R))| ≤ 8*M^2:=by
  calc
   _ ≤ |((e1:R)+(e2:R))^2|+|4*((e1:R)*(e2:R))|:=abs_sub _ _
   _ = |(e1:R)+(e2:R)|^2+4 * |(e1:R)*(e2:R)|:=by
     rw [abs_pow,abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have h12_ge:(1:R) ≤ |(e1:R)-(e2:R)|:=by
  have h1:(1:ℕ) ≤ (e1-e2).natAbs:=Nat.one_le_iff_ne_zero.mpr (inaz (snz h12))
  have h2:|(e1:R)-(e2:R)| = ((e1-e2).natAbs:R):=by
   have:=L41 (e1-e2);push_cast at this;exact this
  rw [h2];exact_mod_cast h1
 have hM1:(1:R) ≤ M:=by linarith
 have hM26:M^2 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:2 ≤ 6)
 have hM36:M^3 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:3 ≤ 6)
 have hM46:M^4 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:4 ≤ 6)
 have hM56:M^5 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:5 ≤ 6)
 have hHX:H = |(X:R)|:=by rw [L41];exact max_eq_left hZX
 have hBezX:=L146 (e1:R) (e2:R) (X:R) (Z:R)
 rw [hF_eqR,hG_eqR] at hBezX
 have hLHS:4 * |(X:R)|^7 ≤ |4*((e1:R)-(e2:R))^2*(X:R)^7|:=by
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
  have h1sq:(1:R) ≤ |(e1:R)-(e2:R)|^2:=one_le_pow₀ h12_ge
  calc
   4 * |(X:R)|^7=4*1 * |(X:R)|^7:=by ring
   _ ≤ 4 * |(e1:R)-(e2:R)|^2 * |(X:R)|^7:=by gcongr
 rw [← hBezX] at hLHS
 set a:=(e1:R)+(e2:R);set b:=(e1:R)*(e2:R)
 have hA1:|-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2 +
   4*(a^2-4*b)*(X:R)^3| ≤ 60*M^6*H^3:=by
  have hcoeff:12*M^4+16*M^3+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2| +
     |4*(a^2-4*b)*(X:R)^3|:=abs_add_le _ _
   _ ≤ |-12*b^2*(Z:R)^2*(X:R)|+|8*a*b*(Z:R)*(X:R)^2| +
     |4*(a^2-4*b)*(X:R)^3|:=add_le_add (abs_add_le _ _) le_rfl
   _ = 12 * |b|^2 * |(Z:R)|^2 * |(X:R)|+8 * |a| * |b| * |(Z:R)| * |(X:R)|^2 +
     4 * |a^2-4*b| * |(X:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num:(0:R) ≤ 12),
      abs_of_nonneg (by norm_num:(0:R) ≤ 8),abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*(M^2)^2*H^2*H+8*(2*M)*M^2*H*H^2 +
     4*(8*M^2)*H^3:=by gcongr
   _ = (12*M^4+16*M^3+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have hB1:|3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
   5*b^2*(Z:R)*(X:R)^2-2*a*b*(X:R)^3| ≤ 14*M^6*H^3:=by
  have hcoeff:3*M^6+2*M^5+5*M^4+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
     5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3|:=abs_sub _ _
   _ ≤ |3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R)| +
     |5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3|:=add_le_add (abs_sub _ _) le_rfl
   _ ≤ |3*b^3*(Z:R)^3|+|a*b^2*(Z:R)^2*(X:R)| +
     |5*b^2*(Z:R)*(X:R)^2|+|2*a*b*(X:R)^3| :=
     add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
   _ = 3 * |b|^3 * |(Z:R)|^3+|a| * |b|^2 * |(Z:R)|^2 * |(X:R)| +
     5 * |b|^2 * |(Z:R)| * |(X:R)|^2+2 * |a| * |b| * |(X:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 3),
      abs_of_nonneg (by norm_num:(0:R) ≤ 5),abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*(M^2)^3*H^3+(2*M)*(M^2)^2*H^2*H +
     5*(M^2)^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3*M^6+2*M^5+5*M^4+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have htri:|(-12*b^2*(Z:R)^2*(X:R)+8*a*b*(Z:R)*(X:R)^2 +
    4*(a^2-4*b)*(X:R)^3)*((dupF e1 e2 X Z:ℤ):R) +
   (3*b^3*(Z:R)^3+a*b^2*(Z:R)^2*(X:R) -
    5*b^2*(Z:R)*(X:R)^2-2*a*b*(X:R)^3)*((dupG e1 e2 X Z:ℤ):R)| ≤
   (60*M^6*H^3)*FGmax+(14*M^6*H^3)*FGmax:=by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul];exact mul_le_mul hA1 hF_le (abs_nonneg _) (by positivity)
  · rw [abs_mul];exact mul_le_mul hB1 hG_le (abs_nonneg _) (by positivity)
 rw [← hHX] at hLHS
 have hFGnn:0 ≤ FGmax:=le_trans (Nat.cast_nonneg _) maxLeft
 have hMH3:0 ≤ M^6*H^3*FGmax:=by positivity
 have hH7nn:0 ≤ H^7:=pow_nonneg hHnn 7
 linarith
lemma L70 {e1 e2:ℤ} (he1:e1≠0) (he2:e2≠0) (he12:e1≠e2) (X Z:ℤ)
  (hXZ:(X.natAbs:R) ≤ (Z.natAbs:R)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 intro M H FGmax
 have hM2:(2:R) ≤ M:=maxLeft
 have hMpos:(0:R) < M:=by linarith
 have he1M:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have hHnn:0 ≤ H:=le_trans (Nat.cast_nonneg _) maxLeft
 have hXle:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
 have hZle:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
 have hF_eqR:dupF (e1:R) (e2:R) (X:R) (Z:R)=((dupF e1 e2 X Z:ℤ):R):=by dsimp [dupF];push_cast;rfl
 have hG_eqR:dupG (e1:R) (e2:R) (X:R) (Z:R)=((dupG e1 e2 X Z:ℤ):R):=by dsimp [dupG];push_cast;rfl
 have hF_le:|((dupF e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxLeft
 have hG_le:|((dupG e1 e2 X Z:ℤ):R)| ≤ FGmax:=by rw [L41];exact maxRight
 have haM:|(e1:R)+(e2:R)| ≤ 2*M:=(abs_add_le _ _).trans (by linarith)
 have hbM:|(e1:R)*(e2:R)| ≤ M^2:=by
  rw [abs_mul];exact mul_le_mul he1M he2M (abs_nonneg _) hMpos.le |> le_trans <| by rw [sq]
 have ha2bM:|((e1:R)+(e2:R))^2-4*((e1:R)*(e2:R))| ≤ 8*M^2:=by
  calc
   _ ≤ |((e1:R)+(e2:R))^2|+|4*((e1:R)*(e2:R))|:=abs_sub _ _
   _ = |(e1:R)+(e2:R)|^2+4 * |(e1:R)*(e2:R)|:=by
     rw [abs_pow,abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have h12_ge:(1:R) ≤ |(e1:R)-(e2:R)|:=by
  have h1:(1:ℕ) ≤ (e1-e2).natAbs:=Nat.one_le_iff_ne_zero.mpr (inaz (snz he12))
  have h2:|(e1:R)-(e2:R)| = ((e1-e2).natAbs:R):=by
   have:=L41 (e1-e2);push_cast at this;exact this
  rw [h2];exact_mod_cast h1
 have he1_ge:(1:R) ≤ |(e1:R)|:=by
  rw [L41];exact_mod_cast Nat.one_le_iff_ne_zero.mpr (inaz he1)
 have he2_ge:(1:R) ≤ |(e2:R)|:=by
  rw [L41];exact_mod_cast Nat.one_le_iff_ne_zero.mpr (inaz he2)
 have hM1:(1:R) ≤ M:=by linarith
 have hM16:(1:R) ≤ M^6:=one_le_pow₀ hM1
 have hM1le6:M ≤ M^6:=by simpa using pow_le_pow_right₀ hM1 (by decide:1 ≤ 6)
 have hM26:M^2 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:2 ≤ 6)
 have hM36:M^3 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:3 ≤ 6)
 have hHZ:H = |(Z:R)|:=by rw [L41];exact max_eq_right hXZ
 have hBezZ:=L139 (e1:R) (e2:R) (X:R) (Z:R)
 rw [hF_eqR,hG_eqR] at hBezZ
 have hLHS:4 * |(Z:R)|^7 ≤
   |4*(e1:R)^2*(e2:R)^2*((e1:R)-(e2:R))^2*(Z:R)^7|:=by
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
  have h1:(1:R) ≤ |(e1:R)|^2:=one_le_pow₀ he1_ge
  have h2:(1:R) ≤ |(e2:R)|^2:=one_le_pow₀ he2_ge
  have h3:(1:R) ≤ |(e1:R)-(e2:R)|^2:=one_le_pow₀ h12_ge
  have h12:(1:R) ≤ |(e1:R)|^2 * |(e2:R)|^2:=by
   simpa using mul_le_mul h1 h2 zero_le_one (by positivity)
  have h123:(1:R) ≤ |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2:=by
   simpa using mul_le_mul h12 h3 zero_le_one (by positivity)
  calc
   4 * |(Z:R)|^7=4*1 * |(Z:R)|^7:=by ring
   _ ≤ 4*(|(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2) * |(Z:R)|^7:=by gcongr
   _ = 4 * |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2 * |(Z:R)|^7:=by ring
 rw [← hBezZ] at hLHS
 set a:=(e1:R)+(e2:R);set b:=(e1:R)*(e2:R)
 have hA2:|-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2 +
   4*(a^2-4*b)*(Z:R)^3| ≤ 60*M^6*H^3:=by
  have hcoeff:12+16*M+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2| +
     |4*(a^2-4*b)*(Z:R)^3|:=abs_add_le _ _
   _ ≤ |-12*(X:R)^2*(Z:R)|+|8*a*(X:R)*(Z:R)^2| +
     |4*(a^2-4*b)*(Z:R)^3|:=add_le_add (abs_add_le _ _) le_rfl
   _ = 12 * |(X:R)|^2 * |(Z:R)|+8 * |a| * |(X:R)| * |(Z:R)|^2 +
     4 * |a^2-4*b| * |(Z:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num:(0:R) ≤ 12),
      abs_of_nonneg (by norm_num:(0:R) ≤ 8),abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*H^2*H+8*(2*M)*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12+16*M+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have hB2:|3*(X:R)^3+a*(X:R)^2*(Z:R) -
   5*b*(X:R)*(Z:R)^2-2*a*b*(Z:R)^3| ≤ 14*M^6*H^3:=by
  have hcoeff:3+2*M+5*M^2+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*(X:R)^3+a*(X:R)^2*(Z:R)-5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=abs_sub _ _
   _ ≤ |3*(X:R)^3+a*(X:R)^2*(Z:R)|+|5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=add_le_add (abs_sub _ _) le_rfl
   _ ≤ |3*(X:R)^3|+|a*(X:R)^2*(Z:R)|+|5*b*(X:R)*(Z:R)^2| +
     |2*a*b*(Z:R)^3|:=add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
   _ = 3 * |(X:R)|^3+|a| * |(X:R)|^2 * |(Z:R)| +
     5 * |b| * |(X:R)| * |(Z:R)|^2+2 * |a| * |b| * |(Z:R)|^3:=by
     simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 3),
      abs_of_nonneg (by norm_num:(0:R) ≤ 5),abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*H^3+(2*M)*H^2*H+5*M^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3+2*M+5*M^2+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have htri:|(-12*(X:R)^2*(Z:R)+8*a*(X:R)*(Z:R)^2 +
    4*(a^2-4*b)*(Z:R)^3)*((dupF e1 e2 X Z:ℤ):R) +
   (3*(X:R)^3+a*(X:R)^2*(Z:R) -
    5*b*(X:R)*(Z:R)^2-2*a*b*(Z:R)^3)*((dupG e1 e2 X Z:ℤ):R)| ≤
   (60*M^6*H^3)*FGmax+(14*M^6*H^3)*FGmax:=by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul];exact mul_le_mul hA2 hF_le (abs_nonneg _) (by positivity)
  · rw [abs_mul];exact mul_le_mul hB2 hG_le (abs_nonneg _) (by positivity)
 rw [← hHZ] at hLHS
 have hFGnn:0 ≤ FGmax:=le_trans (Nat.cast_nonneg _) maxLeft
 have hMH3:0 ≤ M^6*H^3*FGmax:=by positivity
 have hH7nn:0 ≤ H^7:=pow_nonneg hHnn 7
 linarith
lemma L33 {e1 e2:ℤ} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (X Z:ℤ) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H:R:=max (X.natAbs:R) (Z.natAbs:R)
  let FGmax:R:=max ((dupF e1 e2 X Z).natAbs:R) ((dupG e1 e2 X Z).natAbs:R)
  H^7 ≤ 100*M^6*H^3*FGmax:=by
 rcases le_total (Z.natAbs:R) (X.natAbs:R) with hZX | hXZ
 · exact L72 h12 X Z hZX
 · exact L70 h1 h2 h12 X Z hXZ
lemma L160 {e1 e2:ℤ} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  {X Z:ℤ} (hcop:Nat.Coprime X.natAbs Z.natAbs) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  (Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z):R) ≤ 16*M^6:=by
 intro M
 set F:=dupF e1 e2 X Z
 set G:=dupG e1 e2 X Z
 have he1M:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have hdvd:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2:=by
  have h1:=L146 e1 e2 X Z
  have h2:=L139 e1 e2 X Z
  have hgF:(Int.gcd F G:ℤ)∣F:=Int.gcd_dvd_left F G
  have hgG:(Int.gcd F G:ℤ)∣G:=Int.gcd_dvd_right F G
  have hX7:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2*X^7:=by
   have hd1:(Int.gcd F G:ℤ)∣4*(e1-e2)^2*X^7:=by
    rw [← h1];exact dvd_add (dvd_mul_r hgF _) (dvd_mul_r hgG _)
   have:4*e1^2*e2^2*(e1-e2)^2*X^7 =
     e1^2*e2^2*(4*(e1-e2)^2*X^7):=by ring
   rw [this];exact dvd_mul_r hd1 _
  have hZ7:(Int.gcd F G:ℤ)∣4*e1^2*e2^2*(e1-e2)^2*Z^7:=by
   rw [← h2];exact dvd_add (dvd_mul_r hgF _) (dvd_mul_r hgG _)
  have hcop7:Nat.Coprime (X.natAbs^7) (Z.natAbs^7):=hcop.pow 7 7
  have hdX':Int.gcd F G∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*X.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hX7
  have hdZ':Int.gcd F G∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*Z.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hZ7
  have hgd:=Nat.dvd_gcd hdX' hdZ'
  rw [Nat.gcd_mul_left,hcop7.gcd_eq_one,mul_one] at hgd
  exact indm hgd
 have hpos:(4*e1^2*e2^2*(e1-e2)^2).natAbs≠0 :=
  inaz (mnz (mnz (mnz (by norm_num)
   (pnz 2 he1)) (pnz 2 he2)) (pnz 2 (snz h12)))
 have hnat:Int.gcd F G ≤ (4*e1^2*e2^2*(e1-e2)^2).natAbs :=
  le_of_dvd (Nat.pos_of_ne_zero hpos) (indp hdvd)
 have hleR:(Int.gcd F G:R) ≤ |4*(e1:R)^2*(e2:R)^2*((e1:R)-(e2:R))^2|:=by
  have hcast:=L41 (4*e1^2*e2^2*(e1-e2)^2)
  push_cast at hcast
  rw [hcast];exact_mod_cast hnat
 calc
  (Int.gcd F G:R) ≤ 4 * |(e1:R)|^2 * |(e2:R)|^2 * |(e1:R)-(e2:R)|^2:=by
   simpa only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 4)] using hleR
  _ ≤ 4*M^2*M^2*(2*M)^2:=by
   have hsubM:|(e1:R)-(e2:R)| ≤ 2*M:=(abs_sub _ _).trans (by linarith [he1M,he2M])
   gcongr
  _ = 16*M^6:=by ring
lemma L4 {e1 e2:ℤ}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  |L173 (P+P)-4*L173 P| ≤ 12*log M+14:=by
 intro M
 have hM2:(2:R) ≤ M:=maxLeft
 have hMpos:(0:R) < M:=by linarith
 have hMlog:(0:R) ≤ log M:=log_nonneg (by linarith)
 have he1M:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz he2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 cases P with
 | zero =>
  change |L173 ((0:(RatPoint e1 e2))+0)-4*L173 (0:(RatPoint e1 e2))| ≤ _
  rw [add_zero]
  simp only [L173,mul_zero,sub_self,abs_zero]
  linarith
 | some x y hP =>
  have heq:=(L39 h1q h2q h12q x y).mp hP
  by_cases hy:y=0
  ·
   have hne:x=x∧y=(ratCurve e1 e2).negY x y:=by
    rw [L152,hy,neg_zero];exact ⟨rfl,rfl⟩
   rw [Point.add_of_Y_eq hne.1 hne.2]
   simp only [L173,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num:(0:R) ≤ 4) (L122 x))]
   rw [hy,zero_pow two_ne_zero] at heq
   have hroot:x=0∨x=e1∨x=e2:=by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero heq.symm with h0 | h0
    ·
     rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with rfl | h0
     · exact Or.inl rfl
     · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h0))
   have hxle:L175 x ≤ log M:=by
    rcases hroot with rfl | rfl | rfl
    ·
     rw [L175];simp only [Rat.num_zero,Int.natAbs_zero,Nat.cast_zero,Rat.den_zero,
      cast_one,max_eq_right zero_le_one,log_one];exact hMlog
    ·
     rw [L175];simp only [Rat.num_intCast,Rat.den_intCast,cast_one]
     apply log_le_log (lt_of_lt_of_le zero_lt_one maxRight)
     exact max_le (maxLeft.trans maxRight) (by linarith)
    ·
     rw [L175];simp only [Rat.num_intCast,Rat.den_intCast,cast_one]
     apply log_le_log (lt_of_lt_of_le zero_lt_one maxRight)
     exact max_le (maxRight.trans maxRight) (by linarith)
   linarith
  have hne:¬ (x=x∧y=(ratCurve e1 e2).negY x y):=by
   rintro ⟨_,h⟩;rw [L152] at h;exact hy (by linear_combination h/2)
  rw [Point.add_some hne]
  simp only [L173]
  rw [L136 h1q h2q h12q hP hy]
  set X:ℤ:=x.num
  set Z:ℤ:=(x.den:ℤ)
  have hZ0:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have hZq:(Z:Q)≠0:=icnz hZ0
  have hxXZ:x=(X:Q)/(Z:Q):=(num_div_den x).symm
  set F:ℤ:=dupF e1 e2 X Z
  set G:ℤ:=dupG e1 e2 X Z
  have hFG:dupF (e1:Q) (e2:Q) x 1/dupG (e1:Q) (e2:Q) x 1=(F:Q)/(G:Q):=by
   have hF':(F:Q)=(Z:Q)^4*dupF (e1:Q) (e2:Q) x 1:=by
    dsimp [F,dupF];rw [hxXZ];push_cast;field_simp [hZq]
   have hG':(G:Q)=(Z:Q)^4*dupG (e1:Q) (e2:Q) x 1:=by
    dsimp [G,dupG];rw [hxXZ];push_cast;field_simp [hZq]
   rw [hF',hG',mul_div_mul_left _ _ (pnz 4 hZq)]
  have hG0:G≠0:=by
   intro hG0
   have hG':(G:Q)=(Z:Q)^4*(4*y^2):=by
    dsimp [G,dupG];rw [heq,hxXZ];push_cast;field_simp [hZq]
   have:(Z:Q)^4*(4*y^2)=0:=by rw [← hG',hG0,Int.cast_zero]
   exact mnz (pnz 4 hZq) (mnz (by norm_num) (pnz 2 hy)) this
  rw [hFG,L86 hG0]
  set H:R:=max (X.natAbs:R) (Z.natAbs:R)
  have hH1:(1:R) ≤ H:=by
   have:(1:R) ≤ (Z.natAbs:R):=by
    simp only [Z,natAbs_natCast];exact_mod_cast x.den_pos
   exact this.trans maxRight
  have hHpos:0 < H:=by linarith
  have hnaive_x:L175 x=log H:=by simp [L175,H,X,Z]
  rw [hnaive_x]
  have hXle:|(X:R)| ≤ H:=by rw [L41];exact maxLeft
  have hZle:|(Z:R)| ≤ H:=by rw [L41];exact maxRight
  have hM12:(1:R) ≤ M^2:=by nlinarith
  have hF_up:(F.natAbs:R) ≤ 4*M^4*H^4:=by
   rw [← L41]
   have hFdef:(F:R)=((X:R)^2-(e1:R)*(e2:R)*(Z:R)^2)^2:=by
    dsimp [F,dupF];push_cast;rfl
   rw [hFdef,abs_pow]
   have h1:|(X:R)^2-(e1:R)*(e2:R)*(Z:R)^2| ≤ 2*M^2*H^2:=by
    calc
     _ ≤ |(X:R)^2|+|(e1:R)*(e2:R)*(Z:R)^2|:=abs_sub _ _
     _ = |(X:R)|^2+|(e1:R)| * |(e2:R)| * |(Z:R)|^2:=by simp only [abs_pow,abs_mul]
     _ ≤ H^2+M*M*H^2:=by gcongr
     _ ≤ 2*M^2*H^2:=by nlinarith [sq_nonneg H,hM12]
   calc
    _ ≤ (2*M^2*H^2)^2:=pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = 4*M^4*H^4:=by ring
  have hG_up:(G.natAbs:R) ≤ 16*M^2*H^4:=by
   rw [← L41]
   have hGdef:(G:R)=4*(X:R)*(Z:R)*((X:R)-(e1:R)*(Z:R)) *
     ((X:R)-(e2:R)*(Z:R)):=by dsimp [G,dupG];push_cast;rfl
   rw [hGdef]
   have h1:|(X:R)-(e1:R)*(Z:R)| ≤ 2*M*H:=by
    calc
     _ ≤ |(X:R)|+|(e1:R)| * |(Z:R)|:=by
       simpa [abs_mul] using abs_sub (X:R) ((e1:R)*(Z:R))
     _ ≤ H+M*H:=by gcongr
     _ ≤ 2*M*H:=by nlinarith [hH1,hM2]
   have h2:|(X:R)-(e2:R)*(Z:R)| ≤ 2*M*H:=by
    calc
     _ ≤ |(X:R)|+|(e2:R)| * |(Z:R)|:=by
       simpa [abs_mul] using abs_sub (X:R) ((e2:R)*(Z:R))
     _ ≤ H+M*H:=by gcongr
     _ ≤ 2*M*H:=by nlinarith [hH1,hM2]
   simp only [abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   calc
    _ ≤ 4*H*H*(2*M*H)*(2*M*H):=by gcongr
    _ = 16*M^2*H^4:=by ring
  set FGmax:R:=max (F.natAbs:R) (G.natAbs:R)
  have hFG_pos:0 < FGmax :=
   lt_of_lt_of_le (by exact_mod_cast natAbs_pos.mpr hG0) maxRight
  have hFG_up:FGmax ≤ 16*M^4*H^4:=by
   apply max_le
   · exact hF_up.trans (by nlinarith [pow_pos hMpos 4,pow_pos hHpos 4])
   ·
    have hM24:M^2 ≤ M^4:=by nlinarith [sq_nonneg M,hM12]
    exact hG_up.trans (by nlinarith [pow_pos hHpos 4])
  have hH_low:H^7 ≤ 100*M^6*H^3*FGmax :=
   L33 he1 he2 h12 X Z
  have hgcd_le:(Int.gcd F G:R) ≤ 16*M^6 :=
   L160 he1 he2 h12 (by simpa [X,Z] using x.reduced)
  have hgcd_ge1:(1:R) ≤ (Int.gcd F G:R):=by
   exact_mod_cast gcd_pos_iff.mpr (Or.inr hG0)
  have hlog_gcd_nonneg:0 ≤ log (Int.gcd F G:R):=log_nonneg hgcd_ge1
  have hlog_gcd_le:log (Int.gcd F G:R) ≤ log 16+6*log M:=by
   calc
    log (Int.gcd F G:R) ≤ log (16*M^6):=log_le_log (by linarith) hgcd_le
    _ = log 16+6*log M:=by
     rw [log_mul (by norm_num) (pnz 6 hMpos.ne'),log_pow];ring
  have hlog_FG_up:log FGmax ≤ log 16+4*log M+4*log H:=by
   calc
    log FGmax ≤ log (16*M^4*H^4):=log_le_log hFG_pos hFG_up
    _ = log 16+4*log M+4*log H:=by
     rw [log_mul (mnz (by norm_num) (pnz 4 hMpos.ne')) (pnz 4 hHpos.ne'),
       log_mul (by norm_num) (pnz 4 hMpos.ne'),log_pow,log_pow];ring
  have hlog_FG_low:4*log H-(log 100+6*log M) ≤ log FGmax:=by
   have hdiv:H^4 ≤ 100*M^6*FGmax:=by
    have hH3:0 < H^3:=pow_pos hHpos 3
    nlinarith [show H^7=H^3*H^4 by ring]
   have hlog:=log_le_log (pow_pos hHpos 4) hdiv
   rw [log_pow,log_mul (mnz (by norm_num) (pnz 6 hMpos.ne')) hFG_pos.ne',
     log_mul (by norm_num) (pnz 6 hMpos.ne'),log_pow] at hlog
   push_cast at hlog
   linarith
  have hlog16:log 16 < 3:=by
   have:(16:R) < exp 3:=by
    have he:(2.718281828:R) < exp 1:=by have:=Real.exp_one_gt_d9;linarith
    have h3:(2.718281828:R)^3 < exp 3:=by
     rw [show (3:R)=((3:ℕ):R)*1 by norm_num,exp_nat_mul]
     exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h3;linarith
   exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  have hlog100:log 100 < 5:=by
   have:(100:R) < exp 5:=by
    have he:(2.718281828:R) < exp 1:=by have:=Real.exp_one_gt_d9;linarith
    have h5:(2.718281828:R)^5 < exp 5:=by
     rw [show (5:R)=((5:ℕ):R)*1 by norm_num,exp_nat_mul]
     exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h5;linarith
   exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
  rw [abs_le]
  constructor <;> linarith
noncomputable def canH {e1 e2:Z} (P:(RatPoint e1 e2)):R :=
 limUnder atTop (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P))
lemma L134 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)) :
  Tendsto (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P))
   atTop (nhds (canH P)):=by
 set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
 set C:R:=12*log M+14
 have hC:0 ≤ C:=by
  have:0 ≤ log M:=log_nonneg (by linarith [le_max_left (2:R) (max (e1.natAbs:R) (e2.natAbs:R))])
  linarith
 let f:ℕ→R:=fun n=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)
 have hstep:∀ n:ℕ,|f (n+1)-f n| ≤ (C/8)*(1/4:R)^n:=by
  intro n
  have hpow:(2^(n+1))•P=(2^n)•P+(2^n)•P:=by
   rw [pow_succ',two_mul,add_nsmul]
  have hdiff:f (n+1)-f n =
    (1/8:R)*(1/4:R)^n*(L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)):=by
   dsimp [f]
   rw [hpow,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,inv_pow]]
   ring
  rw [hdiff,abs_mul,abs_of_nonneg (by positivity)]
  have hb:=L4 h1 h2 h12 ((2^n)•P)
  calc
   (1/8:R)*(1/4:R)^n * |L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)|
     ≤ (1/8:R)*(1/4:R)^n*C :=
    mll hb (by positivity)
   _ = (C/8)*(1/4:R)^n:=by ring
 have hcauchy:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/8) (by norm_num) (fun n=>by
  rw [dist_eq,abs_sub_comm];exact hstep n)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete hcauchy
 have hlim:canH P=L:=hL.limUnder_eq
 rw [hlim];exact hL
lemma L138 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)):0 ≤ canH P :=
 ge_of_tendsto (L134 h1 h2 h12 P) (Eventually.of_forall fun n=>by
  exact mul_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)) (L125 _))
lemma L162 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) :
  canH (0:(RatPoint e1 e2))=0:=by
 have h:=L134 h1 h2 h12 (0:(RatPoint e1 e2))
 have h0:(fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z)) *
   L173 ((2^n)•(0:(RatPoint e1 e2))))=fun _=>0:=by
  ext n;simp [L173]
 rw [h0] at h
 exact tendsto_nhds_unique h tendsto_const_nhds
lemma L167 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)):canH (-P)=canH P:=by
 have h1:=L134 he1 he2 h12 (-P)
 have h2:=L134 he1 he2 h12 P
 have heq:(fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•(-P))) =
   (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)):=by
  ext n
  have hneg:∀ m:ℕ,m•(-P)=-(m•P):=by
   intro m;induction m with
   | zero=>rw [zero_nsmul,zero_nsmul,neg_zero]
   | succ k ih=>rw [add_nsmul,one_nsmul,add_nsmul,one_nsmul,ih,neg_add]
  rw [hneg (2^n),L161]
 rw [heq] at h1
 exact tendsto_nhds_unique h1 h2
lemma L147 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)):canH (P+P)=4*canH P:=by
 have h1:=L134 he1 he2 h12 (P+P)
 have h2:=((L134 he1 he2 h12 P).comp (tendsto_add_atTop_nat 1)).const_mul 4
 change Tendsto (fun n:ℕ=>4*((1/2:R)*(4:R)^(-((n+1:ℕ):Z)) *
   L173 ((2^(n+1))•P))) atTop (nhds (4*canH P)) at h2
 have heq:(fun n:ℕ=>4*((1/2:R)*(4:R)^(-((n+1:ℕ):Z)) *
   L173 ((2^(n+1))•P))) =
   (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•(P+P))):=by
  ext n
  have hns:(2^(n+1))•P=(2^n)•(P+P):=by
   rw [pow_succ',mul_nsmul,two_nsmul,nsmul_add]
  rw [hns,zpow_neg,zpow_neg,Nat.cast_add,cast_one,
    zpow_add₀ (by norm_num:(4:R)≠0),zpow_natCast,zpow_one]
  ring
 rw [heq] at h2
 exact tendsto_nhds_unique h1 h2
lemma L13 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  |canH P-(1/2:R)*L173 P| ≤ 2*log M+3:=by
 intro M
 set C:R:=12*log M+14
 let f:ℕ→R:=fun n=>(1/2:R)*(4:R)^(-(n:Z))*L173 ((2^n)•P)
 have hstep:∀ n:ℕ,|f (n+1)-f n| ≤ (C/8)*(1/4:R)^n:=by
  intro n
  have hpow:(2^(n+1))•P=(2^n)•P+(2^n)•P:=by
   rw [pow_succ',two_mul,add_nsmul]
  have hdiff:f (n+1)-f n =
    (1/8:R)*(1/4:R)^n*(L173 ((2^n)•P+(2^n)•P)-4*L173 ((2^n)•P)):=by
   dsimp [f]
   rw [hpow,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,inv_pow]]
   ring
  rw [hdiff,abs_mul,abs_of_nonneg (by positivity)]
  have hb:=L4 h1 h2 h12 ((2^n)•P)
  calc
   _ ≤ (1/8:R)*(1/4:R)^n*C:=mll hb (by positivity)
   _ = (C/8)*(1/4:R)^n:=by ring
 have hbound:∀ n:ℕ,|f n-f 0| ≤ C/6:=by
  intro n
  have hsum:f n-f 0=∑ k∈Finset.range n,(f (k+1)-f k):=by
   induction n with
   | zero=>simp
   | succ k ih=>rw [sum_range_succ,← ih];ring
  rw [hsum]
  calc
   |∑ k∈Finset.range n,(f (k+1)-f k)|
     ≤ ∑ k∈Finset.range n,|f (k+1)-f k|:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ k∈Finset.range n,(C/8)*(1/4:R)^k:=sum_le_sum fun k _=>hstep k
   _ = (C/8)*∑ k∈Finset.range n,(1/4:R)^k:=(mul_sum ..).symm
   _ ≤ (C/8)*(4/3):=by
    have hC:0 ≤ C:=by
     have:0 ≤ log M:=log_nonneg (by linarith [le_max_left (2:R) (max (e1.natAbs:R) (e2.natAbs:R))])
     linarith
    apply mll _ (by positivity)
    rw [geom_sum_eq (by norm_num:(1/4:R)≠1)]
    have hnn:(0:R) ≤ (1/4:R)^n:=by positivity
    have heq:((1/4:R)^n-1)/(1/4-1)=4/3-4/3*(1/4:R)^n:=by ring
    linarith
   _ = C/6:=by ring
 have hf0:f 0=(1/2:R)*L173 P:=by simp [f]
 have hlim:Tendsto (fun n=>|f n-f 0|) atTop (nhds |canH P-f 0|) :=
  ((L134 h1 h2 h12 P).sub tendsto_const_nhds).abs
 have hle:|canH P-f 0| ≤ C/6:=le_of_tendsto hlim (Eventually.of_forall hbound)
 rw [hf0] at hle
 linarith
lemma L23 (a b c d:R) :
  (1/2:R)*max |a| |b| * max |c| |d| ≤ max (max |a*c| |b*d|) |a*d+b*c|:=by
 have hcase:∀ x y u v:R,|y| ≤ |x|→|v| ≤ |u| →
   (1/2:R) * |x| * |u| ≤ max (max |x*u| |y*v|) |x*v+y*u|:=by
  intro x y u v _ _
  have hle:(1/2:R) * |x| * |u| ≤ |x*u|:=by
   rw [abs_mul];nlinarith [abs_nonneg x,abs_nonneg u]
  exact hle.trans (maxLeft.trans maxLeft)
 have hcase2:∀ x y u v:R,|y| ≤ |x|→|u| ≤ |v| →
   (1/2:R) * |x| * |v| ≤ max (max |x*u| |y*v|) |x*v+y*u|:=by
  intro x y u v _ _
  by_cases h:|y*u| ≤ (1/2:R) * |x*v|
  ·
   have h1:(1/2:R) * |x*v| ≤ |x*v+y*u|:=by
    have:=abs_sub_abs_le_abs_sub (x*v) (-(y*u))
    simp only [sub_neg_eq_add,abs_neg] at this
    linarith
   rw [abs_mul,← mul_assoc] at h1
   exact h1.trans maxRight
  push Not at h
  have hprod:|x*u| * |y*v| = |x*v| * |y*u|:=by
   simp only [abs_mul];ring
  have hsq:((1/2:R) * |x*v|)^2 ≤ max |x*u| |y*v|^2:=by
   have hm1:|x*u| ≤ max |x*u| |y*v|:=maxLeft
   have hm2:|y*v| ≤ max |x*u| |y*v|:=maxRight
   have hmul:|x*u| * |y*v| ≤ max |x*u| |y*v|^2:=by
    rw [sq];exact mul_le_mul hm1 hm2 (abs_nonneg _) (le_trans (abs_nonneg _) hm1)
   nlinarith [abs_nonneg (x*v)]
  have hle:(1/2:R) * |x*v| ≤ max |x*u| |y*v|:=by
   nlinarith [abs_nonneg (x*v),le_max_left |x*u| |y*v|,abs_nonneg (x*u)]
  rw [abs_mul,← mul_assoc] at hle
  exact hle.trans maxLeft
 rcases le_total |b| |a| with hab | hba <;> rcases le_total |d| |c| with hcd | hdc
 · rw [max_eq_left hab,max_eq_left hcd];exact hcase a b c d hab hcd
 · rw [max_eq_left hab,max_eq_right hdc];exact hcase2 a b c d hab hdc
 ·
  rw [max_eq_right hba,max_eq_left hcd]
  have:=hcase2 b a d c hba hcd
  simpa [mul_comm,add_comm,max_comm] using this
 ·
  rw [max_eq_right hba,max_eq_right hdc]
  have:=hcase b a d c hba hdc
  simpa [mul_comm,add_comm,max_comm] using this
lemma L104 {e1 e2 X1 Z1 X2 Z2:Z} :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  let H1:R:=max (X1.natAbs:R) (Z1.natAbs:R)
  let H2:R:=max (X2.natAbs:R) (Z2.natAbs:R)
  let W0:Z:=(X1*Z2-X2*Z1)^2
  let W1:Z:=2*((X1*Z2+X2*Z1)*(X1*X2+e1*e2*Z1*Z2) -
    2*(e1+e2)*X1*X2*Z1*Z2)
  let W2:Z:=(X1*X2-e1*e2*Z1*Z2)^2
  |(W0:R)| ≤ 4*H1^2*H2^2 ∧
  |(W1:R)| ≤ 16*M^2*H1^2*H2^2 ∧
  |(W2:R)| ≤ 4*M^4*H1^2*H2^2:=by
 intro M H1 H2 W0 W1 W2
 have hM2:(2:R) ≤ M:=maxLeft
 have hM12:(1:R) ≤ M^2:=by nlinarith
 have he1M:|(e1:R)| ≤ M:=by rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by rw [L41];exact maxRight.trans maxRight
 have hX₁:|(X1:R)| ≤ H1:=by rw [L41];exact maxLeft
 have hZ₁:|(Z1:R)| ≤ H1:=by rw [L41];exact maxRight
 have hX₂:|(X2:R)| ≤ H2:=by rw [L41];exact maxLeft
 have hZ₂:|(Z2:R)| ≤ H2:=by rw [L41];exact maxRight
 have hH₁nn:0 ≤ H1:=le_trans (Nat.cast_nonneg _) maxLeft
 have hH₂nn:0 ≤ H2:=le_trans (Nat.cast_nonneg _) maxLeft
 have hH12nn:0 ≤ H1*H2:=mul_nonneg hH₁nn hH₂nn
 have hHsq:0 ≤ H1^2*H2^2:=by positivity
 refine ⟨?_,?_,?_⟩
 ·
  have h1:|(X1:R)*(Z2:R)-(X2:R)*(Z1:R)| ≤ 2*H1*H2:=by
   calc
    _ ≤ |(X1:R)| * |(Z2:R)|+|(X2:R)| * |(Z1:R)|:=by
      simpa [abs_mul] using abs_sub ((X1:R)*(Z2:R)) ((X2:R)*(Z1:R))
    _ ≤ H1*H2+H2*H1:=by gcongr
    _ = 2*H1*H2:=by ring
  have hW0r:(W0:R)=((X1:R)*(Z2:R)-(X2:R)*(Z1:R))^2:=by dsimp [W0];push_cast;rfl
  rw [hW0r,abs_pow]
  calc
   _ ≤ (2*H1*H2)^2:=pow_le_pow_left₀ (abs_nonneg _) h1 2
   _ = 4*H1^2*H2^2:=by ring
 have hW1r:(W1:R)=2*(((X1:R)*(Z2:R)+(X2:R)*(Z1:R)) *
   ((X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)) -
   2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)):=by
  dsimp [W1];push_cast;rfl
 rw [hW1r,abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
 have ht1:|(X1:R)*(Z2:R)+(X2:R)*(Z1:R)| ≤ 2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(Z2:R)|+|(X2:R)| * |(Z1:R)|:=by
     simpa [abs_mul] using abs_add_le ((X1:R)*(Z2:R)) ((X2:R)*(Z1:R))
   _ ≤ H1*H2+H2*H1:=by gcongr
   _ = 2*H1*H2:=by ring
 have ht2:|(X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)| ≤ 2*M^2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(X2:R)|+|(e1:R)| * |(e2:R)| * |(Z1:R)| * |(Z2:R)|:=by
     simpa [abs_mul] using abs_add_le ((X1:R)*(X2:R)) ((e1:R)*(e2:R)*(Z1:R)*(Z2:R))
   _ ≤ H1*H2+M*M*H1*H2:=by gcongr
   _ = (1+M^2)*(H1*H2):=by ring
   _ ≤ (2*M^2)*(H1*H2):=mlr (by linarith) hH12nn
   _ = 2*M^2*H1*H2:=by ring
 have ht3:|2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)| ≤ 4*M*H1^2*H2^2:=by
  have ha:|(e1:R)+(e2:R)| ≤ 2*M:=(abs_add_le _ _).trans (by linarith [he1M,he2M])
  simp only [abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
  calc
   _ ≤ 2*(2*M)*H1*H2*H1*H2:=by gcongr
   _ = 4*M*H1^2*H2^2:=by ring
 have hsub':|((X1:R)*(Z2:R)+(X2:R)*(Z1:R)) *
    ((X1:R)*(X2:R)+(e1:R)*(e2:R)*(Z1:R)*(Z2:R)) -
    2*((e1:R)+(e2:R))*(X1:R)*(X2:R)*(Z1:R)*(Z2:R)| ≤
   (2*H1*H2)*(2*M^2*H1*H2)+4*M*H1^2*H2^2:=by
  refine (abs_sub _ _).trans (add_le_add ?_ ht3)
  rw [abs_mul];exact mul_le_mul ht1 ht2 (abs_nonneg _) (by positivity)
 have hMleM2:M ≤ M^2:=by nlinarith [hM2]
 calc
  _ ≤ 2*((2*H1*H2)*(2*M^2*H1*H2)+4*M*H1^2*H2^2) :=
    mll hsub' (by norm_num)
  _ = (8*M^2+8*M)*(H1^2*H2^2):=by ring
  _ ≤ (16*M^2)*(H1^2*H2^2):=mlr (by linarith) hHsq
  _ = 16*M^2*H1^2*H2^2:=by ring
 have h1:|(X1:R)*(X2:R)-(e1:R)*(e2:R)*(Z1:R)*(Z2:R)| ≤ 2*M^2*H1*H2:=by
  calc
   _ ≤ |(X1:R)| * |(X2:R)|+|(e1:R)| * |(e2:R)| * |(Z1:R)| * |(Z2:R)|:=by
     simpa [abs_mul] using abs_sub ((X1:R)*(X2:R)) ((e1:R)*(e2:R)*(Z1:R)*(Z2:R))
   _ ≤ H1*H2+M*M*H1*H2:=by gcongr
   _ = (1+M^2)*(H1*H2):=by ring
   _ ≤ (2*M^2)*(H1*H2):=mlr (by linarith) hH12nn
   _ = 2*M^2*H1*H2:=by ring
 have hW2r:(W2:R)=((X1:R)*(X2:R)-(e1:R)*(e2:R)*(Z1:R)*(Z2:R))^2:=by
  dsimp [W2];push_cast;rfl
 rw [hW2r,abs_pow]
 calc
  _ ≤ (2*M^2*H1*H2)^2:=pow_le_pow_left₀ (abs_nonneg _) h1 2
  _ = 4*M^4*H1^2*H2^2:=by ring
lemma L10 {e1 e2:Z}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  let M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  L173 (P+Q)+L173 (P-Q) ≤ 2*L173 P+2*L173 Q+16*log M+20:=by
 intro M
 have hM2:(2:R) ≤ M:=maxLeft
 have hMpos:(0:R) < M:=by linarith
 have hMlog:(0:R) ≤ log M:=log_nonneg (by linarith)
 have he1M:|(e1:R)| ≤ M:=by
  rw [L41];exact maxLeft.trans maxRight
 have he2M:|(e2:R)| ≤ M:=by
  rw [L41];exact maxRight.trans maxRight
 have h1q:(e1:ℚ)≠0:=icnz he1
 have h2q:(e2:ℚ)≠0:=icnz he2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 cases P with
 | zero =>
  change L173 ((0:(RatPoint e1 e2))+Q) +
    L173 ((0:(RatPoint e1 e2))-Q) ≤
   2*L173 (0:(RatPoint e1 e2))+2*L173 Q+16*log M+20
  rw [zero_add,zero_sub,L161,show L173 (0:(RatPoint e1 e2))=0 from rfl]
  linarith [L125 Q]
 | some x1 y1 hP =>
  cases Q with
  | zero =>
   change L173 (.some x1 y1 hP+(0:(RatPoint e1 e2))) +
     L173 (.some x1 y1 hP-(0:(RatPoint e1 e2))) ≤
    2*L173 (.some x1 y1 hP)+2*L173 (0:(RatPoint e1 e2))+16*log M+20
   rw [add_zero,sub_zero,show L173 (0:(RatPoint e1 e2))=0 from rfl]
   linarith [L125 (.some x1 y1 hP)]
  | some x2 y2 hQ =>
   by_cases hx:x1=x2
   ·
    have hy:=Y_eq_of_X_eq hP.1 hQ.1 hx
    have hPQ:Point.some x1 y1 hP=.some x2 y2 hQ ∨
      Point.some x1 y1 hP=-(.some x2 y2 hQ):=by
     rcases hy with hy | hy
     · left;exact (Point.some.injEq ..).mpr ⟨hx,hy⟩
     ·
      right;rw [Point.neg_some]
      exact (Point.some.injEq ..).mpr ⟨hx,hy⟩
    rcases hPQ with heq | heq
    ·
     rw [← heq,sub_self,show L173 (0:(RatPoint e1 e2))=0 from rfl,add_zero]
     have hd:=(abs_le.mp (L4 he1 he2 h12 (.some x1 y1 hP))).2
     linarith
    ·
     rw [heq,neg_add_cancel,sub_eq_add_neg,← neg_add,L161,
       show L173 (0:(RatPoint e1 e2))=0 from rfl,zero_add,L161]
     have hd:=(abs_le.mp (L4 he1 he2 h12 (.some x2 y2 hQ))).2
     linarith
   have hne1:¬ (x1=x2∧y1=(ratCurve e1 e2).negY x2 y2):=fun h=>hx h.1
   have hne2:¬ (x1=x2∧y1=(ratCurve e1 e2).negY x2 ((ratCurve e1 e2).negY x2 y2)) :=
    fun h=>hx h.1
   rw [sub_eq_add_neg,Point.neg_some,
     Point.add_some hne1,
     Point.add_some hne2]
   simp only [L173]
   set x_p:=(ratCurve e1 e2).addX x1 x2 ((ratCurve e1 e2).slope x1 x2 y1 y2)
   set x_m:=(ratCurve e1 e2).addX x1 x2
    ((ratCurve e1 e2).slope x1 x2 y1 ((ratCurve e1 e2).negY x2 y2))
   have hPeq:=(L39 h1q h2q h12q x1 y1).mp hP
   have hQeq:=(L39 h1q h2q h12q x2 y2).mp hQ
   have hsub:x1-x2≠0:=snz hx
   have hsum_eq:x_p+x_m =
     (2*((x1+x2)*(x1*x2+(e1:ℚ)*(e2:ℚ)) -
      2*((e1:ℚ)+(e2:ℚ))*x1*x2))/(x1-x2)^2:=by
    dsimp [x_p,x_m]
    rw [slope_of_X_ne hx,slope_of_X_ne hx]
    simp only [L179,zero_mul,add_zero,sub_zero]
    field_simp [hsub]
    linear_combination 2*hPeq+2*hQeq
   have hprod_eq:x_p*x_m =
     (x1*x2-(e1:ℚ)*(e2:ℚ))^2/(x1-x2)^2:=by
    dsimp [x_p,x_m]
    rw [slope_of_X_ne hx,slope_of_X_ne hx]
    simp only [L179,zero_mul,add_zero,sub_zero]
    field_simp [hsub]
    have h1:((y1-y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) *
      ((y1+y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) =
      ((y1^2+y2^2)+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2))^2 -
      4*y1^2*y2^2:=by ring
    have hgoal:((y1-y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) *
      ((y1+y2)^2+(x1-x2)^2*((e1:ℚ)+(e2:ℚ)-x1-x2)) =
      (x1*x2-(e1:ℚ)*(e2:ℚ))^2*(x1-x2)^2:=by
     rw [h1,hPeq,hQeq];ring
    linear_combination hgoal
   set X1:Z:=x1.num;set Z1:Z:=(x1.den:Z)
   set X2:Z:=x2.num;set Z2:Z:=(x2.den:Z)
   set A:Z:=x_p.num;set B:Z:=(x_p.den:Z)
   set C:Z:=x_m.num;set D:Z:=(x_m.den:Z)
   have hZ₁0:(Z1:ℚ)≠0:=by dsimp [Z1];push_cast;exact ncnz x1.den_pos.ne'
   have hZ₂0:(Z2:ℚ)≠0:=by dsimp [Z2];push_cast;exact ncnz x2.den_pos.ne'
   have hB0:(B:ℚ)≠0:=by dsimp [B];push_cast;exact ncnz x_p.den_pos.ne'
   have hD0:(D:ℚ)≠0:=by dsimp [D];push_cast;exact ncnz x_m.den_pos.ne'
   let W0:Z:=(X1*Z2-X2*Z1)^2
   let W1:Z:=2*((X1*Z2+X2*Z1)*(X1*X2+e1*e2*Z1*Z2) -
     2*(e1+e2)*X1*X2*Z1*Z2)
   let W2:Z:=(X1*X2-e1*e2*Z1*Z2)^2
   have hW₀0:W0≠0:=by
    intro h
    have h0:X1*Z2-X2*Z1=0:=sq_eq_zero_iff.mp h
    apply hx
    rw [← num_div_den x1,← num_div_den x2]
    have h0q:(x1.num:ℚ)*(x2.den:ℚ)-(x2.num:ℚ)*(x1.den:ℚ)=0:=by
     dsimp [X1,Z1,X2,Z2] at h0;exact_mod_cast h0
    have hd1:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
    have hd2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
    field_simp [hd1,hd2]
    linarith
   have hW₀q_lin:((x1.num:ℚ)*(x2.den:ℚ)-(x2.num:ℚ)*(x1.den:ℚ))≠0:=by
    intro h
    have hz:X1*Z2-X2*Z1=0:=by dsimp [X1,Z1,X2,Z2];exact_mod_cast h
    exact hW₀0 (by dsimp [W0];rw [hz];ring)
   have hratio1:(A*D+B*C:Z)*W0=(B*D:Z)*W1:=by
    have hq:((A:ℚ)/B+(C:ℚ)/D)=(W1:ℚ)/(W0:ℚ):=by
     have hAB:(A:ℚ)/B=x_p:=by dsimp [A,B];push_cast;exact num_div_den x_p
     have hCD:(C:ℚ)/D=x_m:=by dsimp [C,D];push_cast;exact num_div_den x_m
     rw [hAB,hCD,hsum_eq,← num_div_den x1,← num_div_den x2]
     dsimp [W0,W1,X1,Z1,X2,Z2]
     have hd1:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
     have hd2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
     push_cast;field_simp [hd1,hd2,hW₀q_lin]
    have hW₀q:(W0:ℚ)≠0:=icnz hW₀0
    have hq':((A:ℚ)*D+B*C)*W0=B*D*W1:=by
     field_simp [hB0,hD0,hW₀q] at hq;linarith
    exact_mod_cast hq'
   have hratio2:(A*C:Z)*W0=(B*D:Z)*W2:=by
    have hq:((A:ℚ)/B*((C:ℚ)/D))=(W2:ℚ)/(W0:ℚ):=by
     have hAB:(A:ℚ)/B=x_p:=by dsimp [A,B];push_cast;exact num_div_den x_p
     have hCD:(C:ℚ)/D=x_m:=by dsimp [C,D];push_cast;exact num_div_den x_m
     rw [hAB,hCD,hprod_eq,← num_div_den x1,← num_div_den x2]
     dsimp [W0,W2,X1,Z1,X2,Z2]
     have hd1:(x1.den:ℚ)≠0:=ncnz x1.den_pos.ne'
     have hd2:(x2.den:ℚ)≠0:=ncnz x2.den_pos.ne'
     push_cast;field_simp [hd1,hd2,hW₀q_lin]
    have hW₀q:(W0:ℚ)≠0:=icnz hW₀0
    have hq':(A:ℚ)*C*W0=B*D*W2:=by
     field_simp [hB0,hD0,hW₀q] at hq;linarith
    exact_mod_cast hq'
   have hcop_segre:∀ p:ℕ,p.Prime →
     ¬ (p∣(A*C).natAbs∧p∣(A*D+B*C).natAbs∧p∣(B*D).natAbs):=by
    intro p hp ⟨hAC,hADBC,hBD⟩
    have hB_or_D:p∣B.natAbs∨p∣D.natAbs:=hp.dvd_mul.mp (by simpa [natAbs_mul] using hBD)
    rcases hB_or_D with hB | hD
    ·
     have hAn:¬ p∣A.natAbs:=fun hA=>by
      have:=Nat.dvd_gcd hA hB
      have hred:Nat.gcd A.natAbs B.natAbs=1:=by simpa [A,B] using x_p.reduced
      rw [hred] at this;exact hp.not_dvd_one this
     have hC:p∣C.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using hAC)).resolve_left hAn
     have hAD:(p:Z)∣A*D:=by
      have h1:(p:Z)∣A*D+B*C:=indm hADBC
      have h2:(p:Z)∣B*C:=dvd_mul_l (indm hB) _
      exact (dvd_add_left h2).mp h1
     have hD':p∣D.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using indp hAD)).resolve_left hAn
     have:=Nat.dvd_gcd hC hD'
     have hred:Nat.gcd C.natAbs D.natAbs=1:=by simpa [C,D] using x_m.reduced
     rw [hred] at this;exact hp.not_dvd_one this
    have hCn:¬ p∣C.natAbs:=fun hC=>by
     have:=Nat.dvd_gcd hC hD
     have hred:Nat.gcd C.natAbs D.natAbs=1:=by simpa [C,D] using x_m.reduced
     rw [hred] at this;exact hp.not_dvd_one this
    have hA:p∣A.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using hAC)).resolve_right hCn
    have hBC:(p:Z)∣B*C:=by
     have h1:(p:Z)∣A*D+B*C:=indm hADBC
     have h2:(p:Z)∣A*D:=dvd_mul_r (indm hD) _
     exact (dvd_add_right h2).mp h1
    have hB':p∣B.natAbs:=(hp.dvd_mul.mp (by simpa [natAbs_mul] using indp hBC)).resolve_right hCn
    have:=Nat.dvd_gcd hA hB'
    have hred:Nat.gcd A.natAbs B.natAbs=1:=by simpa [A,B] using x_p.reduced
    rw [hred] at this;exact hp.not_dvd_one this
   have hBD_dvd_W0:(B*D).natAbs∣W0.natAbs:=by
    have hBD0:(B*D).natAbs≠0 :=
     inaz (mnz (natCast_ne_zero.mpr x_p.den_pos.ne')
      (natCast_ne_zero.mpr x_m.den_pos.ne'))
    have hW₀n:W0.natAbs≠0:=inaz hW₀0
    rw [← Nat.factorization_le_iff_dvd hBD0 hW₀n]
    intro p
    by_cases hp:p.Prime
    ·
     have:Fact p.Prime:=⟨hp⟩
     by_contra hlt
     push Not at hlt
     have hBD_p:p∣(B*D).natAbs:=by
      have:0 < (B*D).natAbs.factorization p:=by omega
      exact hp.dvd_iff_one_le_factorization hBD0 |>.mpr this
     have hAC_p:p∣(A*C).natAbs:=by
      have h1:(A*C).natAbs*W0.natAbs=(B*D).natAbs*W2.natAbs:=by
       simpa [natAbs_mul] using congrArg natAbs hratio2
      by_cases hW2:W2.natAbs=0
      ·
       rw [hW2,mul_zero] at h1
       have:(A*C).natAbs=0:=(mul_eq_zero.mp h1).resolve_right hW₀n
       rw [this];exact dvd_zero p
      by_cases hAC0:(A*C).natAbs=0
      · rw [hAC0];exact dvd_zero p
      have hf:=congrArg (fun n=>n.factorization p) h1
      rw [Nat.factorization_mul hAC0 hW₀n,Nat.factorization_mul hBD0 hW2,
        Finsupp.add_apply,Finsupp.add_apply] at hf
      have:0 < (A*C).natAbs.factorization p:=by omega
      exact (hp.dvd_iff_one_le_factorization hAC0).mpr this
     have hADBC_p:p∣(A*D+B*C).natAbs:=by
      have h1:(A*D+B*C).natAbs*W0.natAbs=(B*D).natAbs*W1.natAbs:=by
       simpa [natAbs_mul] using congrArg natAbs hratio1
      by_cases hW1:W1.natAbs=0
      ·
       rw [hW1,mul_zero] at h1
       have:(A*D+B*C).natAbs=0:=(mul_eq_zero.mp h1).resolve_right hW₀n
       rw [this];exact dvd_zero p
      by_cases h0:(A*D+B*C).natAbs=0
      · rw [h0];exact dvd_zero p
      have hf:=congrArg (fun n=>n.factorization p) h1
      rw [Nat.factorization_mul h0 hW₀n,Nat.factorization_mul hBD0 hW1,
        Finsupp.add_apply,Finsupp.add_apply] at hf
      have:0 < (A*D+B*C).natAbs.factorization p:=by omega
      exact (hp.dvd_iff_one_le_factorization h0).mpr this
     exact hcop_segre p hp ⟨hAC_p,hADBC_p,hBD_p⟩
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
   have hBD_le_W0:|(B:R)*(D:R)| ≤ |(W0:R)|:=by
    have h1:((B*D).natAbs:R) ≤ (W0.natAbs:R) :=
     Nat.cast_le.mpr (le_of_dvd (natAbs_pos.mpr hW₀0) hBD_dvd_W0)
    rw [← Int.cast_mul,L41,L41];exact h1
   have hBD_pos:0 < |(B:R)*(D:R)|:=by
    rw [abs_mul]
    have hBp:0 < |(B:R)|:=abs_pos.mpr (by dsimp [B];push_cast;exact ncnz x_p.den_pos.ne')
    have hDp:0 < |(D:R)|:=abs_pos.mpr (by dsimp [D];push_cast;exact ncnz x_m.den_pos.ne')
    exact mul_pos hBp hDp
   have hW0_pos:0 < |(W0:R)|:=abs_pos.mpr (icnz hW₀0)
   have hAC_le:|(A:R)*(C:R)| ≤ |(W2:R)|:=by
    have he:|(A:R)*(C:R)| * |(W0:R)| = |(B:R)*(D:R)| * |(W2:R)|:=by
     have:=congrArg (fun z:Z=>|(z:R)|) hratio2
     simpa [abs_mul] using this
    nlinarith [abs_nonneg (W2:R)]
   have hADBC_le:|(A:R)*(D:R)+(B:R)*(C:R)| ≤ |(W1:R)|:=by
    have he:|(A:R)*(D:R)+(B:R)*(C:R)| * |(W0:R)| =
      |(B:R)*(D:R)| * |(W1:R)|:=by
     have:=congrArg (fun z:Z=>|(z:R)|) hratio1
     simpa [abs_mul] using this
    nlinarith [abs_nonneg (W1:R)]
   set H1:R:=max (X1.natAbs:R) (Z1.natAbs:R)
   set H2:R:=max (X2.natAbs:R) (Z2.natAbs:R)
   have hH₁1:1 ≤ H1:=le_trans (by dsimp [Z1];exact_mod_cast x1.den_pos) maxRight
   have hH₂1:1 ≤ H2:=le_trans (by dsimp [Z2];exact_mod_cast x2.den_pos) maxRight
   obtain ⟨hW0_up,hW1_up,hW2_up⟩:=L104 (e1:=e1) (e2:=e2) (X1:=X1) (Z1:=Z1) (X2:=X2) (Z2:=Z2)
   have hseg:=L23 (A:R) B C D
   have hWmax:max (max |(A:R)*C| |(B:R)*D|) |(A:R)*D+B*C| ≤
     16*M^4*H1^2*H2^2:=by
    have hM24:M^2 ≤ M^4:=pow_le_pow_right₀ (by linarith) (by decide:2 ≤ 4)
    have hM04:(1:R) ≤ M^4:=one_le_pow₀ (by linarith)
    have hHsq:0 ≤ H1^2*H2^2:=by positivity
    have hM4nn:0 ≤ M^4:=by positivity
    apply max_le
    ·
     apply max_le
     · exact hAC_le.trans (hW2_up.trans (by nlinarith [mul_nonneg hM4nn hHsq]))
     exact hBD_le_W0.trans (hW0_up.trans (by
      calc
       4*H1^2*H2^2=4*(H1^2*H2^2):=by ring
       _ ≤ (16*M^4)*(H1^2*H2^2):=mlr (by linarith) hHsq
       _ = 16*M^4*H1^2*H2^2:=by ring))
    exact hADBC_le.trans (hW1_up.trans (by
     calc
      16*M^2*H1^2*H2^2=(16*M^2)*(H1^2*H2^2):=by ring
      _ ≤ (16*M^4)*(H1^2*H2^2):=mlr (by linarith) hHsq
      _ = 16*M^4*H1^2*H2^2:=by ring))
   have hprod_H:max (A.natAbs:R) (B.natAbs:R)*max (C.natAbs:R) (D.natAbs:R) ≤
     32*M^4*H1^2*H2^2:=by
    have hAB:max |(A:R)| |(B:R)| = max (A.natAbs:R) (B.natAbs:R):=by
     simp only [L41]
    have hCD:max |(C:R)| |(D:R)| = max (C.natAbs:R) (D.natAbs:R):=by
     simp only [L41]
    rw [hAB,hCD] at hseg
    linarith
   have hHp_pos:0 < max (A.natAbs:R) (B.natAbs:R) :=
    lt_of_lt_of_le (by dsimp [B];exact_mod_cast x_p.den_pos) maxRight
   have hHm_pos:0 < max (C.natAbs:R) (D.natAbs:R) :=
    lt_of_lt_of_le (by dsimp [D];exact_mod_cast x_m.den_pos) maxRight
   have hlog:=log_le_log (mul_pos hHp_pos hHm_pos) hprod_H
   rw [log_mul hHp_pos.ne' hHm_pos.ne',
     log_mul (mnz (mnz (by norm_num) (pnz 4 hMpos.ne')) (pnz 2 (by linarith))) (pnz 2 (by linarith)),
     log_mul (mnz (by norm_num) (pnz 4 hMpos.ne')) (pnz 2 (by linarith)),
     log_mul (by norm_num) (pnz 4 hMpos.ne'),
     log_pow,log_pow,log_pow] at hlog
   push_cast at hlog
   have hlog32:log 32 < 4:=by
    have:(32:R) < exp 4:=by
     have he:(2.718281828:R) < exp 1:=by have:=Real.exp_one_gt_d9;linarith
     have h4:(2.718281828:R)^4 < exp 4:=by
      rw [show (4:R)=((4:ℕ):R)*1 by norm_num,exp_nat_mul]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
     norm_num at h4;linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
   have hnp:L175 x_p=log (max (A.natAbs:R) (B.natAbs:R)):=by simp [L175,A,B]
   have hnm:L175 x_m=log (max (C.natAbs:R) (D.natAbs:R)):=by simp [L175,C,D]
   have hn1:L175 x1=log H1:=by simp [L175,H1,X1,Z1]
   have hn2:L175 x2=log H2:=by simp [L175,H2,X2,Z2]
   rw [hnp,hnm,hn1,hn2]
   linarith
lemma L73 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  canH (P+Q)+canH (P-Q)=2*canH P+2*canH Q:=by
 have hle:∀ U V:(RatPoint e1 e2),
   canH (U+V)+canH (U-V) ≤ 2*canH U+2*canH V:=by
  intro U V
  set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  set C:R:=16*log M+20
  have hL:=(L134 he1 he2 h12 (U+V)).add (L134 he1 he2 h12 (U-V))
  have hR:=((L134 he1 he2 h12 U).const_mul 2).add
   (((L134 he1 he2 h12 V).const_mul 2).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul (C/2)))
  have hRlim:2*canH U+(2*canH V+C/2*0)=2*canH U+2*canH V:=by ring
  rw [hRlim] at hR
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n=>?_)
  have hb:=L10 he1 he2 h12 ((2^n)•U) ((2^n)•V)
  rw [← nsmul_add,← nsmul_sub] at hb
  have h4:(4:R)^(-(n:Z))=(1/4:R)^n:=by
   rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  dsimp only
  rw [h4]
  have hpos:(0:R) ≤ (1/2:R)*(1/4:R)^n:=by positivity
  nlinarith [mll hb hpos]
 have h1:=hle P Q
 have h2:=hle (P+Q) (P-Q)
 have hsum:(P+Q)+(P-Q)=P+P:=by abel
 have hdiff:(P+Q)-(P-Q)=Q+Q:=by abel
 rw [hsum,hdiff,L147 he1 he2 h12 P,L147 he1 he2 h12 Q] at h2
 linarith
def L171 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R):R × R :=
 (dupF e1 e2 p.1 p.2,dupG e1 e2 p.1 p.2)
def L168 {R:Type*} [CommRing R] (e1 e2:R) (n:ℕ) (p:R × R):R × R :=
 (L171 e1 e2)^[n] p
def L163 {R:Type*} [CommRing R] (e1 e2:R):R :=
 16*e1^2*e2^2*(e1-e2)^2
lemma L130 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R) :
  L168 e1 e2 0 p=p:=rfl
lemma L129 {R:Type*} [CommRing R] (e1 e2:R) (n:ℕ) (p:R × R) :
  L168 e1 e2 (n+1) p=L171 e1 e2 (L168 e1 e2 n p) :=
 Function.iterate_succ_apply' (L171 e1 e2) n p
lemma L59 {R:Type*} [CommRing R] (e1 e2 c X Z:R) (n:ℕ) :
  L168 e1 e2 n (c*X,c*Z) =
   (c^(4^n)*(L168 e1 e2 n (X,Z)).1,c^(4^n)*(L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  rw [show c^(4^(k+1))=(c^(4^k))^4 by rw [pow_succ,pow_mul]]
  exact Prod.ext (by ring) (by ring)
lemma L132 {R:Type*} [CommRing R] (e1 e2:R) (p:R × R) (n:ℕ) :
  L168 e2 e1 n p=L168 e1 e2 n p:=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by ring) (by ring)
lemma L124 {R:Type*} [CommRing R] (e1 e2 X Z:R) (n:ℕ) :
  L168 (-e1) (e2-e1) n (X-e1*Z,Z) =
   ((L168 e1 e2 n (X,Z)).1-e1*(L168 e1 e2 n (X,Z)).2,
    (L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by ring) (by ring)
lemma L51 {R:Type*} [CommRing R] (e1 e2 u X Z:R) (n:ℕ) :
  L168 (u^2*e1) (u^2*e2) n (u^2*X,Z) =
   (u^(2*4^n)*(L168 e1 e2 n (X,Z)).1,
    u^(2*(4^n-1))*(L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  have h4:1 ≤ 4^k:=Nat.one_le_pow k 4 (by decide)
  have hpow4:4^(k+1)=4*4^k:=by rw [pow_succ];ring
  have h7:u^(2*4^k)=u^(2*(4^k-1))*u^2:=by
   rw [← pow_add];congr 1;omega
  have h5:u^(2*4^(k+1))=(u^(2*(4^k-1)))^4*u^8:=by
   rw [← pow_mul,← pow_add];congr 1;omega
  have h6:u^(2*(4^(k+1)-1))=(u^(2*(4^k-1)))^4*u^6:=by
   rw [← pow_mul,← pow_add];congr 1;omega
  rw [h5,h6,h7]
  exact Prod.ext (by ring) (by ring)
lemma L115 {R:Type*} [CommRing R] (e1 e2 X:R) (n:ℕ) :
  L168 e1 e2 n (X,0)=(X^(4^n),0):=by
 induction n with
 | zero=>simp [L168]
 | succ k ih =>
  rw [L129,ih]
  dsimp only [L171,dupF,dupG]
  rw [show X^(4^(k+1))=(X^(4^k))^4 by rw [pow_succ,pow_mul]]
  exact Prod.ext (by ring) (by ring)
lemma L142 {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (e1 e2 X Z:R) (n:ℕ) :
  L168 (f e1) (f e2) n (f X,f Z)=(f (L168 e1 e2 n (X,Z)).1,f (L168 e1 e2 n (X,Z)).2):=by
 induction n with
 | zero=>rfl
 | succ k ih =>
  rw [L129,L129,ih]
  dsimp only [L171,dupF,dupG]
  exact Prod.ext (by simp only [map_pow,map_sub,map_mul])
   (by simp only [map_mul,map_sub,map_ofNat])
lemma L99 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {X Z:F} (hXZ:X≠0∨Z≠0) :
  (L171 e1 e2 (X,Z)).1≠0∨(L171 e1 e2 (X,Z)).2≠0:=by
 by_contra h
 push Not at h
 rcases h with ⟨hF,hG⟩
 dsimp only [L171] at hF hG
 have h4:(4:F)≠0:=by
  have:(4:F)=2*2:=by norm_num
  rw [this];exact mnz (NeZero.ne 2) (NeZero.ne 2)
 rcases hXZ with hX | hZ
 ·
  have hb:=L146 e1 e2 X Z
  dsimp only at hb
  rw [hF,hG,mul_zero,mul_zero,add_zero] at hb
  exact mnz (mnz h4 (pnz 2 (snz h12))) (pnz 7 hX) hb.symm
 have hb:=L139 e1 e2 X Z
 dsimp only at hb
 rw [hF,hG,mul_zero,mul_zero,add_zero] at hb
 exact mnz (mnz (mnz (mnz h4 (pnz 2 h1))
  (pnz 2 h2)) (pnz 2 (snz h12))) (pnz 7 hZ) hb.symm
lemma L106 {F:Type*} [Field F] [NeZero (2:F)]
  {e1 e2:F} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {X Z:F} (hXZ:X≠0∨Z≠0) (n:ℕ) :
  (L168 e1 e2 n (X,Z)).1≠0∨(L168 e1 e2 n (X,Z)).2≠0:=by
 induction n with
 | zero=>exact hXZ
 | succ k ih=>rw [L129];exact L99 h1 h2 h12 ih
lemma L37 {e1 e2:ℤ} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) (n:ℕ) :
  let P:(RatPoint e1 e2):=.some x y hP
  let X0:ℤ:=x.num
  let Z0:ℤ:=(x.den:ℤ)
  let p:=L168 e1 e2 n (X0,Z0)
  match (2^n)•P with
  | 0=>p.1≠0∧p.2=0
  | .some xn _ _=>p.2≠0∧xn=(p.1:Q)/(p.2:Q):=by
 intro P X0 Z0
 have h1q:(e1:Q)≠0:=icnz h1
 have h2q:(e2:Q)≠0:=icnz h2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hZ₀:Z0≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 induction n with
 | zero =>
  simp only [pow_zero,one_nsmul,L130]
  refine ⟨hZ₀,?_⟩
  dsimp [X0,Z0];push_cast;exact (num_div_den x).symm
 | succ k ih =>
  have hpow:(2^(k+1))•P=(2^k)•P+(2^k)•P:=by
   rw [pow_succ',two_mul,add_nsmul]
  rw [hpow,L129]
  set pk:=L168 e1 e2 k (X0,Z0)
  cases hQ:(2^k)•P with
  | zero =>
   rw [hQ] at ih
   rcases ih with ⟨hX0,hZ0⟩
   change (match (0:(RatPoint e1 e2))+0 with | _=>_)
   rw [add_zero]
   dsimp only [L171,dupF,dupG]
   rw [hZ0]
   refine ⟨?_,by ring⟩
   have:(pk.1^2-e1*e2*0^2)^2=pk.1^4:=by ring
   rw [this];exact pnz 4 hX0
  | some xk yk hQk =>
   rw [hQ] at ih
   rcases ih with ⟨hZk,hxk⟩
   have hZkq:(pk.2:Q)≠0:=icnz hZk
   have heqk:=(L39 h1q h2q h12q xk yk).mp hQk
   have hGq:((dupG e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*(4*yk^2):=by
    dsimp [dupG];push_cast;rw [heqk,hxk];field_simp [hZkq]
   by_cases hyk:yk=0
   ·
    have hne:xk=xk∧yk=(ratCurve e1 e2).negY xk yk:=by
     rw [L152,hyk,neg_zero];exact ⟨rfl,rfl⟩
    rw [Point.add_of_Y_eq hne.1 hne.2]
    have hG0:dupG e1 e2 pk.1 pk.2=0:=by
     apply cast_injective (α:=Q)
     rw [hGq,hyk];ring
    have hF0:dupF e1 e2 pk.1 pk.2≠0:=by
     have hne':=L99 h1q h2q h12q (X:=(pk.1:Q)) (Z:=(pk.2:Q)) (Or.inr hZkq)
     have hstep:=L142 (castRingHom Q) e1 e2 pk.1 pk.2 1
     simp only [L129,L130,L171,coe_castRingHom] at hstep
     have hG0q:dupG (e1:Q) (e2:Q) (pk.1:Q) (pk.2:Q)=0:=by
      have:=congrArg Prod.snd hstep
      simpa [hG0] using this
     have hF0q:dupF (e1:Q) (e2:Q) (pk.1:Q) (pk.2:Q)≠0 :=
      hne'.resolve_right (by simpa [L171] using hG0q)
     intro hF
     apply hF0q
     have:=congrArg Prod.fst hstep
     simpa [hF] using this
    exact ⟨hF0,hG0⟩
   have hne:¬ (xk=xk∧yk=(ratCurve e1 e2).negY xk yk):=by
    rintro ⟨_,h⟩;rw [L152] at h;exact hyk (by linear_combination h/2)
   rw [Point.add_some hne]
   have hG0:dupG e1 e2 pk.1 pk.2≠0:=by
    intro h0
    have:(pk.2:Q)^4*(4*yk^2)=0:=by rw [← hGq,h0,Int.cast_zero]
    exact mnz (pnz 4 hZkq) (mnz (by norm_num) (pnz 2 hyk)) this
   refine ⟨hG0,?_⟩
   rw [L136 h1q h2q h12q hQk hyk]
   have hFq:((dupF e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*dupF (e1:Q) (e2:Q) xk 1:=by
    dsimp [dupF];push_cast;rw [hxk];field_simp [hZkq]
   have hGq':((dupG e1 e2 pk.1 pk.2:ℤ):Q)=(pk.2:Q)^4*dupG (e1:Q) (e2:Q) xk 1:=by
    dsimp [dupG];push_cast;rw [hxk];field_simp [hZkq]
   dsimp only [L171]
   rw [hFq,hGq',mul_div_mul_left _ _ (pnz 4 hZkq)]
lemma L93 {e1 e2 X Z:ℤ} :
  Int.gcd X Z^4∣Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z) ∧
  (Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z):ℤ) ∣
   4*e1^2*e2^2*(e1-e2)^2*(Int.gcd X Z:ℤ)^4:=by
 set g:ℕ:=Int.gcd X Z
 obtain ⟨X',hX'⟩:=show (g:ℤ)∣X from Int.gcd_dvd_left X Z
 obtain ⟨Z',hZ'⟩:=show (g:ℤ)∣Z from Int.gcd_dvd_right X Z
 have hF:dupF e1 e2 X Z=(g:ℤ)^4*dupF e1 e2 X' Z':=by
  rw [hX',hZ'];dsimp [dupF];ring
 have hG:dupG e1 e2 X Z=(g:ℤ)^4*dupG e1 e2 X' Z':=by
  rw [hX',hZ'];dsimp [dupG];ring
 have hgcd:Int.gcd (dupF e1 e2 X Z) (dupG e1 e2 X Z) =
   g^4*Int.gcd (dupF e1 e2 X' Z') (dupG e1 e2 X' Z'):=by
  rw [hF,hG,Int.gcd_mul_left]
  simp [natAbs_pow]
 refine ⟨⟨_,hgcd⟩,?_⟩
 by_cases hg:g=0
 · rw [hg] at hgcd;simp [hgcd,hg]
 have hgpos:0 < g:=Nat.pos_of_ne_zero hg
 have hcop:Nat.Coprime X'.natAbs Z'.natAbs:=by
  have h1:g=g*Int.gcd X' Z':=by
   have:=Int.gcd_mul_left (g:ℤ) X' Z'
   rw [← hX',← hZ'] at this
   simpa [g] using this
  exact (Nat.mul_left_cancel hgpos (by linarith:g*1=g*Int.gcd X' Z')).symm
 have hdvd':(Int.gcd (dupF e1 e2 X' Z') (dupG e1 e2 X' Z'):ℤ) ∣
   4*e1^2*e2^2*(e1-e2)^2:=by
  set F':=dupF e1 e2 X' Z'
  set G':=dupG e1 e2 X' Z'
  have h1:=L146 e1 e2 X' Z'
  have h2:=L139 e1 e2 X' Z'
  have hgF:(Int.gcd F' G':ℤ)∣F':=Int.gcd_dvd_left F' G'
  have hgG:(Int.gcd F' G':ℤ)∣G':=Int.gcd_dvd_right F' G'
  have hX7:(Int.gcd F' G':ℤ)∣4*e1^2*e2^2*(e1-e2)^2*X'^7:=by
   have hd1:(Int.gcd F' G':ℤ)∣4*(e1-e2)^2*X'^7:=by
    rw [← h1];exact dvd_add (dvd_mul_r hgF _) (dvd_mul_r hgG _)
   have:4*e1^2*e2^2*(e1-e2)^2*X'^7 =
     e1^2*e2^2*(4*(e1-e2)^2*X'^7):=by ring
   rw [this];exact dvd_mul_r hd1 _
  have hZ7:(Int.gcd F' G':ℤ)∣4*e1^2*e2^2*(e1-e2)^2*Z'^7:=by
   rw [← h2];exact dvd_add (dvd_mul_r hgF _) (dvd_mul_r hgG _)
  have hcop7:Nat.Coprime (X'.natAbs^7) (Z'.natAbs^7):=hcop.pow 7 7
  have hdX':Int.gcd F' G'∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*X'.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hX7
  have hdZ':Int.gcd F' G'∣(4*e1^2*e2^2*(e1-e2)^2).natAbs*Z'.natAbs^7:=by
   simpa [natAbs_mul,natAbs_pow] using indp hZ7
  have hgd:=Nat.dvd_gcd hdX' hdZ'
  rw [Nat.gcd_mul_left,hcop7.gcd_eq_one,mul_one] at hgd
  exact indm hgd
 rw [hgcd];push_cast
 rw [mul_comm ((g:ℤ)^4)]
 exact mul_dvd_mul_right hdvd' _
noncomputable def wInf (p:R × R):R :=
 log (max |p.1| |p.2|)
noncomputable def L170 (e1 e2 X Z:R):R :=
 (1/2:R)*limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))) -
  (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|
noncomputable def L174 {e1 e2:Z}:(RatPoint e1 e2)→R
 | 0=>0
 | .some x _ _=>L170 (e1:R) (e2:R) (x:R) 1
lemma lamInf_neg {e1 e2:Z} (P:(RatPoint e1 e2)) :
  L174 (-P)=L174 P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change L174 (.some x ((ratCurve e1 e2).negY x y) _)=_
  rfl
lemma L44 {e1 e2 X Z:R} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hZX:|Z| ≤ |X|) :
  let M:R:=max 2 (max |e1| |e2|)
  let m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
  let H:R:=max |X| |Z|
  let FG:R:=max |dupF e1 e2 X Z| |dupG e1 e2 X Z|
  m^6*H^7 ≤ 100*M^6*H^3*FG:=by
 intro M m H FG
 have hM2:2 ≤ M:=maxLeft
 have hMpos:0 < M:=by linarith
 have hm_pos:0 < m:=lt_min zero_lt_one (lt_min (abs_pos.mpr h1) (lt_min (abs_pos.mpr h2) (abs_pos.mpr (snz h12))))
 have hm1:m ≤ 1:=minLeft
 have h12m:m ≤ |e1-e2|:=minRight.trans (minRight.trans minRight)
 have he1M:|e1| ≤ M:=maxLeft.trans maxRight
 have he2M:|e2| ≤ M:=maxRight.trans maxRight
 have hHnn:0 ≤ H:=le_trans (abs_nonneg _) maxLeft
 have hXle:|X| ≤ H:=maxLeft
 have hZle:|Z| ≤ H:=maxRight
 set a:=e1+e2;set b:=e1*e2
 have haM:|a| ≤ 2*M:=(abs_add_le _ _).trans (by linarith)
 have hbM:|b| ≤ M^2:=by rw [abs_mul];exact (mul_le_mul he1M he2M (abs_nonneg _) hMpos.le).trans (by rw [sq])
 have ha2bM:|a^2-4*b| ≤ 8*M^2:=by
  calc
   _ ≤ |a^2|+|4*b|:=abs_sub _ _
   _ = |a|^2+4 * |b|:=by rw [abs_pow,abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have hM1:(1:R) ≤ M:=by linarith
 have hM26:M^2 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:2 ≤ 6)
 have hM36:M^3 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:3 ≤ 6)
 have hM46:M^4 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:4 ≤ 6)
 have hM56:M^5 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:5 ≤ 6)
 have hHX:H = |X|:=max_eq_left hZX
 have hBezX:=L146 e1 e2 X Z
 have hm62:m^6 ≤ |e1-e2|^2 :=
  (pow_le_pow_of_le_one hm_pos.le hm1 (by decide:2 ≤ 6)).trans (pow_le_pow_left₀ hm_pos.le h12m 2)
 have hLHS:4*m^6 * |X|^7 ≤ |4*(e1-e2)^2*X^7|:=by
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 4)];gcongr
 rw [← hBezX] at hLHS
 have hA1:|-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3| ≤ 60*M^6*H^3:=by
  have hcoeff:12*M^4+16*M^3+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*b^2*Z^2*X+8*a*b*Z*X^2|+|4*(a^2-4*b)*X^3|:=abs_add_le _ _
   _ ≤ |-12*b^2*Z^2*X|+|8*a*b*Z*X^2|+|4*(a^2-4*b)*X^3|:=add_le_add (abs_add_le _ _) le_rfl
   _ = 12 * |b|^2 * |Z|^2 * |X|+8 * |a| * |b| * |Z| * |X|^2+4 * |a^2-4*b| * |X|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num:(0:R) ≤ 12),
      abs_of_nonneg (by norm_num:(0:R) ≤ 8),abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*(M^2)^2*H^2*H+8*(2*M)*M^2*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12*M^4+16*M^3+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have hB1:|3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3| ≤ 14*M^6*H^3:=by
  have hcoeff:3*M^6+2*M^5+5*M^4+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2|+|2*a*b*X^3|:=abs_sub _ _
   _ ≤ |3*b^3*Z^3+a*b^2*Z^2*X|+|5*b^2*Z*X^2|+|2*a*b*X^3|:=add_le_add (abs_sub _ _) le_rfl
   _ ≤ |3*b^3*Z^3|+|a*b^2*Z^2*X|+|5*b^2*Z*X^2|+|2*a*b*X^3| :=
     add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
   _ = 3 * |b|^3 * |Z|^3+|a| * |b|^2 * |Z|^2 * |X|+5 * |b|^2 * |Z| * |X|^2+2 * |a| * |b| * |X|^3:=by
     simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 3),
      abs_of_nonneg (by norm_num:(0:R) ≤ 5),abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*(M^2)^3*H^3+(2*M)*(M^2)^2*H^2*H+5*(M^2)^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3*M^6+2*M^5+5*M^4+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have htri:|(-12*b^2*Z^2*X+8*a*b*Z*X^2+4*(a^2-4*b)*X^3)*dupF e1 e2 X Z +
   (3*b^3*Z^3+a*b^2*Z^2*X-5*b^2*Z*X^2-2*a*b*X^3)*dupG e1 e2 X Z| ≤
   (60*M^6*H^3)*FG+(14*M^6*H^3)*FG:=by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul];exact mul_le_mul hA1 maxLeft (abs_nonneg _) (by positivity)
  · rw [abs_mul];exact mul_le_mul hB1 maxRight (abs_nonneg _) (by positivity)
 rw [← hHX] at hLHS
 have hFGnn:0 ≤ FG:=le_trans (abs_nonneg _) maxLeft
 have hpos1:0 ≤ m^6*H^7:=by positivity
 have hpos2:0 ≤ M^6*H^3*FG:=by positivity
 linarith
lemma L45 {e1 e2 X Z:R} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hXZ:|X| ≤ |Z|) :
  let M:R:=max 2 (max |e1| |e2|)
  let m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
  let H:R:=max |X| |Z|
  let FG:R:=max |dupF e1 e2 X Z| |dupG e1 e2 X Z|
  m^6*H^7 ≤ 100*M^6*H^3*FG:=by
 intro M m H FG
 have hM2:2 ≤ M:=maxLeft
 have hMpos:0 < M:=by linarith
 have hm_pos:0 < m:=lt_min zero_lt_one (lt_min (abs_pos.mpr h1) (lt_min (abs_pos.mpr h2) (abs_pos.mpr (snz h12))))
 have he1m:m ≤ |e1|:=minRight.trans minLeft
 have he2m:m ≤ |e2|:=minRight.trans (minRight.trans minLeft)
 have h12m:m ≤ |e1-e2|:=minRight.trans (minRight.trans minRight)
 have he1M:|e1| ≤ M:=maxLeft.trans maxRight
 have he2M:|e2| ≤ M:=maxRight.trans maxRight
 have hHnn:0 ≤ H:=le_trans (abs_nonneg _) maxLeft
 have hXle:|X| ≤ H:=maxLeft
 have hZle:|Z| ≤ H:=maxRight
 set a:=e1+e2;set b:=e1*e2
 have haM:|a| ≤ 2*M:=(abs_add_le _ _).trans (by linarith)
 have hbM:|b| ≤ M^2:=by rw [abs_mul];exact (mul_le_mul he1M he2M (abs_nonneg _) hMpos.le).trans (by rw [sq])
 have ha2bM:|a^2-4*b| ≤ 8*M^2:=by
  calc
   _ ≤ |a^2|+|4*b|:=abs_sub _ _
   _ = |a|^2+4 * |b|:=by rw [abs_pow,abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ (2*M)^2+4*M^2:=by gcongr
   _ = 8*M^2:=by ring
 have hM1:(1:R) ≤ M:=by linarith
 have hM16:(1:R) ≤ M^6:=one_le_pow₀ hM1
 have hM1le6:M ≤ M^6:=by simpa using pow_le_pow_right₀ hM1 (by decide:1 ≤ 6)
 have hM26:M^2 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:2 ≤ 6)
 have hM36:M^3 ≤ M^6:=pow_le_pow_right₀ hM1 (by decide:3 ≤ 6)
 have hHZ:H = |Z|:=max_eq_right hXZ
 have hBezZ:=L139 e1 e2 X Z
 have hLHS:4*m^6 * |Z|^7 ≤ |4*e1^2*e2^2*(e1-e2)^2*Z^7|:=by
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
  have hprod:m^6 ≤ |e1|^2 * |e2|^2 * |e1-e2|^2:=by
   have:m^6=m^2*m^2*m^2:=by ring
   rw [this];gcongr
  calc
   4*m^6 * |Z|^7 ≤ 4*(|e1|^2 * |e2|^2 * |e1-e2|^2) * |Z|^7:=by gcongr
   _ = 4 * |e1|^2 * |e2|^2 * |e1-e2|^2 * |Z|^7:=by ring
 rw [← hBezZ] at hLHS
 have hA2:|-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3| ≤ 60*M^6*H^3:=by
  have hcoeff:12+16*M+32*M^2 ≤ 60*M^6:=by linarith
  calc
   _ ≤ |-12*X^2*Z+8*a*X*Z^2|+|4*(a^2-4*b)*Z^3|:=abs_add_le _ _
   _ ≤ |-12*X^2*Z|+|8*a*X*Z^2|+|4*(a^2-4*b)*Z^3|:=add_le_add (abs_add_le _ _) le_rfl
   _ = 12 * |X|^2 * |Z|+8 * |a| * |X| * |Z|^2+4 * |a^2-4*b| * |Z|^3:=by
     simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num:(0:R) ≤ 12),
      abs_of_nonneg (by norm_num:(0:R) ≤ 8),abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
   _ ≤ 12*H^2*H+8*(2*M)*H*H^2+4*(8*M^2)*H^3:=by gcongr
   _ = (12+16*M+32*M^2)*H^3:=by ring
   _ ≤ (60*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have hB2:|3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3| ≤ 14*M^6*H^3:=by
  have hcoeff:3+2*M+5*M^2+4*M^3 ≤ 14*M^6:=by linarith
  calc
   _ ≤ |3*X^3+a*X^2*Z-5*b*X*Z^2|+|2*a*b*Z^3|:=abs_sub _ _
   _ ≤ |3*X^3+a*X^2*Z|+|5*b*X*Z^2|+|2*a*b*Z^3|:=add_le_add (abs_sub _ _) le_rfl
   _ ≤ |3*X^3|+|a*X^2*Z|+|5*b*X*Z^2|+|2*a*b*Z^3| :=
     add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
   _ = 3 * |X|^3+|a| * |X|^2 * |Z|+5 * |b| * |X| * |Z|^2+2 * |a| * |b| * |Z|^3:=by
     simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:(0:R) ≤ 3),
      abs_of_nonneg (by norm_num:(0:R) ≤ 5),abs_of_nonneg (by norm_num:(0:R) ≤ 2)]
   _ ≤ 3*H^3+(2*M)*H^2*H+5*M^2*H*H^2+2*(2*M)*M^2*H^3:=by gcongr
   _ = (3+2*M+5*M^2+4*M^3)*H^3:=by ring
   _ ≤ (14*M^6)*H^3:=mlr hcoeff (pow_nonneg hHnn 3)
 have htri:|(-12*X^2*Z+8*a*X*Z^2+4*(a^2-4*b)*Z^3)*dupF e1 e2 X Z +
   (3*X^3+a*X^2*Z-5*b*X*Z^2-2*a*b*Z^3)*dupG e1 e2 X Z| ≤
   (60*M^6*H^3)*FG+(14*M^6*H^3)*FG:=by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul];exact mul_le_mul hA2 maxLeft (abs_nonneg _) (by positivity)
  · rw [abs_mul];exact mul_le_mul hB2 maxRight (abs_nonneg _) (by positivity)
 rw [← hHZ] at hLHS
 have hFGnn:0 ≤ FG:=le_trans (abs_nonneg _) maxLeft
 have hpos1:0 ≤ m^6*H^7:=by positivity
 have hpos2:0 ≤ M^6*H^3*FG:=by positivity
 linarith
lemma L1 {e1 e2:R}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2) :
  ∃ C:R,0 ≤ C∧∀ X Z:R,X≠0∨Z≠0 →
   |wInf (L171 e1 e2 (X,Z))-4*wInf (X,Z)| ≤ C:=by
 set M:R:=max 2 (max |e1| |e2|)
 set m:R:=min 1 (min |e1| (min |e2| |e1-e2|))
 have hM2:2 ≤ M:=maxLeft
 have hMpos:0 < M:=by linarith
 have hm_pos:0 < m:=lt_min zero_lt_one (lt_min (abs_pos.mpr he1) (lt_min (abs_pos.mpr he2) (abs_pos.mpr (snz h12))))
 have he1M:|e1| ≤ M:=maxLeft.trans maxRight
 have he2M:|e2| ≤ M:=maxRight.trans maxRight
 refine ⟨max (log (16*M^4)) (log (100*M^6/m^6)),?_,fun X Z hXZ=>?_⟩
 ·
  have hM4:(1:R) ≤ M^4:=one_le_pow₀ (by linarith)
  exact le_trans (log_nonneg (by linarith)) maxLeft
 set H:R:=max |X| |Z|
 have hHpos:0 < H:=by
  rcases hXZ with hX | hZ
  · exact lt_of_lt_of_le (abs_pos.mpr hX) maxLeft
  · exact lt_of_lt_of_le (abs_pos.mpr hZ) maxRight
 set F:R:=dupF e1 e2 X Z
 set G:R:=dupG e1 e2 X Z
 set FG:R:=max |F| |G|
 have hFGpos:0 < FG:=by
  rcases L99 he1 he2 h12 hXZ with hF | hG
  · exact lt_of_lt_of_le (abs_pos.mpr hF) maxLeft
  · exact lt_of_lt_of_le (abs_pos.mpr hG) maxRight
 have hXle:|X| ≤ H:=maxLeft
 have hZle:|Z| ≤ H:=maxRight
 have hM12:(1:R) ≤ M^2:=by nlinarith
 have hM24:M^2 ≤ M^4:=pow_le_pow_right₀ (by linarith) (by decide:2 ≤ 4)
 have hF_up:|F| ≤ 4*M^4*H^4:=by
  dsimp [F,dupF];rw [abs_pow]
  have h1:|X^2-e1*e2*Z^2| ≤ 2*M^2*H^2:=by
   calc
    _ ≤ |X^2|+|e1*e2*Z^2|:=abs_sub _ _
    _ = |X|^2+|e1| * |e2| * |Z|^2:=by simp only [abs_pow,abs_mul]
    _ ≤ H^2+M*M*H^2:=by gcongr
    _ = (1+M^2)*H^2:=by ring
    _ ≤ (2*M^2)*H^2:=mlr (by linarith) (sq_nonneg H)
    _ = 2*M^2*H^2:=by ring
  calc
   _ ≤ (2*M^2*H^2)^2:=pow_le_pow_left₀ (abs_nonneg _) h1 2
   _ = 4*M^4*H^4:=by ring
 have hG_up:|G| ≤ 16*M^2*H^4:=by
  dsimp [G,dupG]
  have h1:|X-e1*Z| ≤ 2*M*H:=by
   calc
    _ ≤ |X|+|e1| * |Z|:=by simpa [abs_mul] using abs_sub X (e1*Z)
    _ ≤ H+M*H:=by gcongr
    _ ≤ 2*M*H:=by nlinarith
  have h2:|X-e2*Z| ≤ 2*M*H:=by
   calc
    _ ≤ |X|+|e2| * |Z|:=by simpa [abs_mul] using abs_sub X (e2*Z)
    _ ≤ H+M*H:=by gcongr
    _ ≤ 2*M*H:=by nlinarith
  simp only [abs_mul,abs_of_nonneg (by norm_num:(0:R) ≤ 4)]
  calc
   _ ≤ 4*H*H*(2*M*H)*(2*M*H):=by gcongr
   _ = 16*M^2*H^4:=by ring
 have hFG_up:FG ≤ 16*M^4*H^4:=by
  apply max_le
  · exact hF_up.trans (by nlinarith [pow_pos hMpos 4,pow_pos hHpos 4])
  · exact hG_up.trans (by nlinarith [pow_pos hHpos 4])
 have h7:m^6*H^7 ≤ 100*M^6*H^3*FG:=by
  rcases le_total |Z| |X| with hZX | hXZ'
  · exact L44 he1 he2 h12 hZX
  · exact L45 he1 he2 h12 hXZ'
 have hFG_low:m^6*H^4 ≤ 100*M^6*FG:=by
  have hH3:0 < H^3:=pow_pos hHpos 3
  nlinarith [show m^6*H^7=H^3*(m^6*H^4) by ring]
 have hlog_up:log FG-4*log H ≤ log (16*M^4):=by
  have h1:=log_le_log hFGpos hFG_up
  rw [log_mul (by positivity) (pnz 4 hHpos.ne'),log_pow] at h1
  push_cast at h1;linarith
 have hlog_low:-(log (100*M^6/m^6)) ≤ log FG-4*log H:=by
  have hdiv:H^4 ≤ (100*M^6/m^6)*FG:=by
   rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hm_pos 6)]
   linarith
  have h1:=log_le_log (pow_pos hHpos 4) hdiv
  rw [log_pow,log_mul (by positivity) hFGpos.ne'] at h1
  push_cast at h1;linarith
 dsimp [wInf,L171]
 rw [abs_le]
 exact ⟨by linarith [le_max_right (log (16*M^4)) (log (100*M^6/m^6))],
  by linarith [le_max_left (log (16*M^4)) (log (100*M^6/m^6))]⟩
lemma L77 {e1 e2 X Z:R}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hXZ:X≠0∨Z≠0) :
  Tendsto (fun n:ℕ=>(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)))
   atTop (nhds (limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))))):=by
 obtain ⟨C,hC,hstep⟩:=L1 h1 h2 h12
 let f:ℕ→R:=fun n=>(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z))
 have hcauchy:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/4) (by norm_num) (fun n=>by
  rw [dist_eq,abs_sub_comm]
  have hdiff:f (n+1)-f n =
    (1/4:R)*(1/4:R)^n *
     (wInf (L171 e1 e2 (L168 e1 e2 n (X,Z)))-4*wInf (L168 e1 e2 n (X,Z))):=by
   dsimp [f]
   rw [L129,zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,inv_pow]]
   ring
  rw [hdiff,abs_mul,abs_of_nonneg (by positivity)]
  have hb:=hstep _ _ (L106 h1 h2 h12 hXZ n)
  calc
   _ ≤ (1/4:R)*(1/4:R)^n*C:=mll hb (by positivity)
   _ = (C/4)*(1/4:R)^n:=by ring)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete hcauchy
 rw [hL.limUnder_eq];exact hL
lemma L96 {e1 e2 X Z:R}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hXZ:X≠0∨Z≠0) :
  Tendsto (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
   (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|)
   atTop (nhds (L170 e1 e2 X Z)):=by
 have h1:=(((L77 he1 h2 h12 hXZ).const_mul (1/2:R)).sub
  (tendsto_const_nhds (x:=(1/2:R)*log |Z|))).sub
  (tendsto_const_nhds (x:=(1/12:R)*log |L163 e1 e2|))
 simpa only [mul_assoc,L170] using h1
lemma L54 {e1 e2 c X Z:R}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hc:c≠0) (hZ:Z≠0) :
  L170 e1 e2 (c*X) (c*Z)=L170 e1 e2 X Z:=by
 have hL:=L96 h1 h2 h12 (Or.inr (mnz hc hZ)) (X:=c*X) (Z:=c*Z)
 have hR:=L96 h1 h2 h12 (Or.inr hZ) (X:=X) (Z:=Z)
 have heq:(fun n:ℕ=>(1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (c*X,c*Z)) -
   (1/2:R)*log |c*Z| - (1/12:R)*log |L163 e1 e2|) =
   (fun n:ℕ=>(1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
   (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|):=by
  ext n
  rw [L59]
  have hmax:max |c^(4^n)*(L168 e1 e2 n (X,Z)).1| |c^(4^n)*(L168 e1 e2 n (X,Z)).2| =
    |c|^(4^n)*max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|:=by
   simp only [abs_mul,abs_pow]
   rw [mul_max_of_nonneg _ _ (pow_nonneg (abs_nonneg c) _)]
  have hpos:0 < max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|:=by
   rcases L106 h1 h2 h12 (Or.inr hZ) n with hA | hB
   · exact lt_of_lt_of_le (abs_pos.mpr hA) maxLeft
   · exact lt_of_lt_of_le (abs_pos.mpr hB) maxRight
  dsimp only [wInf]
  rw [hmax,log_mul (pnz _ (abs_ne_zero.mpr hc)) hpos.ne',log_pow,
    abs_mul,log_mul (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hZ)]
  have h4:(4:R)^(-(n:ℤ))*((4^n:ℕ):R)=1:=by
   rw [zpow_neg,zpow_natCast,cast_pow,cast_ofNat]
   exact inv_mul_cancel₀ (pnz n (by norm_num))
  calc
   _ = (1/2:R)*((4:R)^(-(n:ℤ))*((4^n:ℕ):R))*log |c| +
     (1/2:R)*(4:R)^(-(n:ℤ))*log (max |(L168 e1 e2 n (X,Z)).1| |(L168 e1 e2 n (X,Z)).2|) -
     (1/2:R)*(log |c|+log |Z|)-(1/12:R)*log |L163 e1 e2|:=by ring
   _ = _:=by rw [h4];ring
 rw [heq] at hL
 exact tendsto_nhds_unique hL hR
lemma L131 (e1 e2 X Z:R):L170 e2 e1 X Z=L170 e1 e2 X Z:=by
 simp only [L170,L132,L163]
 have:16*e2^2*e1^2*(e2-e1)^2=16*e1^2*e2^2*(e1-e2)^2:=by ring
 rw [this]
lemma L119 {e1 e2 X Z:R}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hZ:Z≠0) :
  L170 (-e1) (e2-e1) (X-e1*Z) Z=L170 e1 e2 X Z:=by
 have h1':-e1≠0:=neg_ne_zero.mpr h1
 have h2':e2-e1≠0:=snz h12.symm
 have h12':-e1≠e2-e1:=fun h=>h2 (by linarith)
 have hdisc:L163 (-e1) (e2-e1)=L163 e1 e2:=by dsimp [L163];ring
 have hL:=L96 h1' h2' h12' (Or.inr hZ) (X:=X-e1*Z) (Z:=Z)
 have hR:=L96 h1 h2 h12 (Or.inr hZ) (X:=X) (Z:=Z)
 have hdiff_zero:Tendsto (fun n:ℕ =>
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 (-e1) (e2-e1)|) -
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|))
   atTop (nhds 0):=by
  have hbound:∀ n:ℕ,|wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
    wInf (L168 e1 e2 n (X,Z))| ≤ log (1+|e1|):=by
   intro n
   rw [L124]
   set A:=(L168 e1 e2 n (X,Z)).1
   set B:=(L168 e1 e2 n (X,Z)).2
   have hABpos:0 < max |A| |B|:=by
    rcases L106 h1 h2 h12 (Or.inr hZ) n with hA | hB
    · exact lt_of_lt_of_le (abs_pos.mpr hA) maxLeft
    · exact lt_of_lt_of_le (abs_pos.mpr hB) maxRight
   have hAB'pos:0 < max |A-e1*B| |B|:=by
    by_cases hB:B=0
    · rw [hB,mul_zero,sub_zero];simpa [hB] using hABpos
    · exact lt_of_lt_of_le (abs_pos.mpr hB) maxRight
   have hup:max |A-e1*B| |B| ≤ (1+|e1|)*max |A| |B|:=by
    apply max_le
    ·
     calc |A-e1*B| ≤ |A|+|e1| * |B|:=by simpa [abs_mul] using abs_sub A (e1*B)
      _ ≤ max |A| |B|+|e1| * max |A| |B|:=add_le_add maxLeft (mll maxRight (abs_nonneg _))
      _ = (1+|e1|)*max |A| |B|:=by ring
    ·
     calc |B| ≤ 1*max |A| |B|:=by rw [one_mul];exact le_max_right |A| |B|
      _ ≤ (1+|e1|)*max |A| |B|:=mlr (by linarith [abs_nonneg e1]) hABpos.le
   have hlow:max |A| |B| ≤ (1+|e1|)*max |A-e1*B| |B|:=by
    apply max_le
    ·
     have hAeq:A=(A-e1*B)+e1*B:=by ring
     calc
      |A| = |(A-e1*B)+e1*B|:=by rw [← hAeq]
      _ ≤ |A-e1*B|+|e1| * |B|:=by simpa [abs_mul] using abs_add_le (A-e1*B) (e1*B)
      _ ≤ max |A-e1*B| |B|+|e1| * max |A-e1*B| |B| :=
        add_le_add maxLeft (mll maxRight (abs_nonneg _))
      _ = (1+|e1|)*max |A-e1*B| |B|:=by ring
    ·
     calc |B| ≤ 1*max |A-e1*B| |B|:=by rw [one_mul];exact le_max_right |A-e1*B| |B|
      _ ≤ (1+|e1|)*max |A-e1*B| |B|:=mlr (by linarith [abs_nonneg e1]) hAB'pos.le
   have h1e:0 < 1+|e1|:=by linarith [abs_nonneg e1]
   dsimp only [wInf]
   rw [abs_le]
   constructor
   ·
    have:=log_le_log hABpos hlow
    rw [log_mul h1e.ne' hAB'pos.ne'] at this;linarith
   ·
    have:=log_le_log hAB'pos hup
    rw [log_mul h1e.ne' hABpos.ne'] at this;linarith
  have hzero:Tendsto (fun n:ℕ=>(1/2:R)*log (1+|e1|)*(1/4:R)^n) atTop (nhds 0):=by
   have h:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul
    ((1/2:R)*log (1+|e1|))
   rwa [mul_zero] at h
  refine squeeze_zero_norm (fun n=>?_) hzero
  rw [norm_eq_abs,hdisc]
  have h4:(4:R)^(-(n:ℤ))=(1/4:R)^n:=by rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  have hsimp:((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
     (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|) -
    ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
     (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|) =
    (1/2:R)*(1/4:R)^n*(wInf (L168 (-e1) (e2-e1) n (X-e1*Z,Z)) -
     wInf (L168 e1 e2 n (X,Z))):=by rw [h4];ring
  rw [hsimp,abs_mul,abs_of_nonneg (by positivity)]
  calc
   _ ≤ (1/2:R)*(1/4:R)^n*log (1+|e1|) :=
     mll (hbound n) (by positivity)
   _ = (1/2:R)*log (1+|e1|)*(1/4:R)^n:=by ring
 have hsub:=hL.sub hR
 exact sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff_zero)
lemma L63 {e1 e2 u X Z:R}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hu:u≠0) (hZ:Z≠0) :
  L170 (u^2*e1) (u^2*e2) (u^2*X) Z=L170 e1 e2 X Z:=by
 have h1':u^2*e1≠0:=mnz (pnz 2 hu) h1
 have h2':u^2*e2≠0:=mnz (pnz 2 hu) h2
 have h12':u^2*e1≠u^2*e2:=fun h=>h12 (mul_left_cancel₀ (pnz 2 hu) h)
 have hdisc:L163 (u^2*e1) (u^2*e2)=u^12*L163 e1 e2:=by
  dsimp [L163];ring
 have hdisc0:L163 e1 e2≠0:=by
  dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 h1)) (pnz 2 h2))
   (pnz 2 (snz h12))
 have hL:=L96 h1' h2' h12' (Or.inr hZ) (X:=u^2*X) (Z:=Z)
 have hR:=L96 h1 h2 h12 (Or.inr hZ) (X:=X) (Z:=Z)
 have hdiff_zero:Tendsto (fun n:ℕ =>
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (u^2*e1) (u^2*e2) n (u^2*X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 (u^2*e1) (u^2*e2)|) -
   ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 e1 e2 n (X,Z)) -
    (1/2:R)*log |Z| - (1/12:R)*log |L163 e1 e2|))
   atTop (nhds 0):=by
  set C:R:=2 * |log (|u|)|
  have hCnn:0 ≤ C:=by positivity
  have hzero:Tendsto (fun n:ℕ=>(C+|log (|u|)|)*(1/4:R)^n) atTop (nhds 0):=by
   have h:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:R) ≤ 1/4) (by norm_num)).const_mul
    (C+|log (|u|)|)
   rwa [mul_zero] at h
  refine squeeze_zero_norm (fun n=>?_) hzero
  rw [norm_eq_abs,L51,hdisc,abs_mul,abs_pow,
    log_mul (pnz 12 (abs_ne_zero.mpr hu)) (abs_ne_zero.mpr hdisc0),log_pow]
  set A:=(L168 e1 e2 n (X,Z)).1
  set B:=(L168 e1 e2 n (X,Z)).2
  have hABpos:0 < max |A| |B|:=by
   rcases L106 h1 h2 h12 (Or.inr hZ) n with hA | hB
   · exact lt_of_lt_of_le (abs_pos.mpr hA) maxLeft
   · exact lt_of_lt_of_le (abs_pos.mpr hB) maxRight
  have h4ge1:1 ≤ 4^n:=Nat.one_le_pow n 4 (by decide)
  have hpow_eq:2*4^n=2*(4^n-1)+2:=by omega
  have hmax_factor:max |u^(2*4^n)*A| |u^(2*(4^n-1))*B| =
    |u|^(2*(4^n-1))*max (|u|^2 * |A|) |B|:=by
   simp only [abs_mul,abs_pow,hpow_eq,pow_add]
   rw [mul_assoc,mul_max_of_nonneg _ _ (pow_nonneg (abs_nonneg u) _)]
  have hmax_pos:0 < max (|u|^2 * |A|) |B|:=by
   rcases L106 h1 h2 h12 (Or.inr hZ) n with hA | hB
   · exact lt_of_lt_of_le (mul_pos (pow_pos (abs_pos.mpr hu) 2) (abs_pos.mpr hA)) maxLeft
   · exact lt_of_lt_of_le (abs_pos.mpr hB) maxRight
  have hcmp:|log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)| ≤ 2 * |log (|u|)|:=by
   have hmin:min (|u|^2) 1*max |A| |B| ≤ max (|u|^2 * |A|) |B|:=by
    rw [mul_max_of_nonneg _ _ (le_min (sq_nonneg _) zero_le_one)]
    exact max_le_max (mlr minLeft (abs_nonneg _))
     (by simpa only [one_mul] using mlr (min_le_right (|u|^2) 1) (abs_nonneg B))
   have hmax':max (|u|^2 * |A|) |B| ≤ max (|u|^2) 1*max |A| |B|:=by
    rw [mul_max_of_nonneg _ _ (le_trans zero_le_one maxRight)]
    exact max_le_max (mlr maxLeft (abs_nonneg _))
     (by simpa only [one_mul] using mlr (le_max_right (|u|^2) 1) (abs_nonneg B))
   have hmin_pos:0 < min (|u|^2) 1:=lt_min (pow_pos (abs_pos.mpr hu) 2) zero_lt_one
   have hmax'_pos:0 < max (|u|^2) 1:=lt_of_lt_of_le zero_lt_one maxRight
   have hlog_max:log (max (|u|^2) 1) ≤ 2 * |log (|u|)|:=by
    rcases le_total (|u|^2) 1 with h | h
    · rw [max_eq_right h,log_one];positivity
    · rw [max_eq_left h,log_pow];push_cast;linarith [le_abs_self (log (|u|))]
   have hlog_min:-(2 * |log (|u|)|) ≤ log (min (|u|^2) 1):=by
    rcases le_total (|u|^2) 1 with h | h
    · rw [min_eq_left h,log_pow];push_cast;linarith [neg_abs_le (log (|u|))]
    · rw [min_eq_right h,log_one];linarith [abs_nonneg (log (|u|))]
   rw [abs_le]
   constructor
   ·
    have:=log_le_log (mul_pos hmin_pos hABpos) hmin
    rw [log_mul hmin_pos.ne' hABpos.ne'] at this;linarith
   ·
    have:=log_le_log hmax_pos hmax'
    rw [log_mul hmax'_pos.ne' hABpos.ne'] at this;linarith
  dsimp only [wInf]
  rw [hmax_factor,log_mul (pnz _ (abs_ne_zero.mpr hu)) hmax_pos.ne',log_pow]
  have h4:(4:R)^(-(n:ℤ))=(1/4:R)^n:=by rw [zpow_neg,zpow_natCast,one_div,inv_pow]
  have hcast:((2*(4^n-1):ℕ):R)=2*((4:R)^n-1):=by
   rw [cast_mul,cast_sub h4ge1];push_cast;ring
  have h4cancel:(1/4:R)^n*(4:R)^n=1:=by
   rw [← mul_pow];norm_num
  rw [h4,hcast]
  push_cast
  have hsimp:((1/2:R)*(1/4:R)^n*(2*((4:R)^n-1)*log |u| +
     log (max (|u|^2 * |A|) |B|))-(1/2:R)*log |Z| -
     (1/12:R)*(12*log |u|+log |L163 e1 e2|)) -
    ((1/2:R)*(1/4:R)^n*log (max |A| |B|)-(1/2:R)*log |Z| -
     (1/12:R)*log |L163 e1 e2|) =
    (1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)) -
     (1/4:R)^n*log |u|:=by
   calc
    _ = ((1/4:R)^n*(4:R)^n-1)*log |u| +
      (1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)) -
      (1/4:R)^n*log |u|:=by ring
    _ = _:=by rw [h4cancel];ring
  rw [hsimp]
  calc
   _ ≤ |(1/2:R)*(1/4:R)^n*(log (max (|u|^2 * |A|) |B|)-log (max |A| |B|))| +
     |(1/4:R)^n*log (|u|)|:=abs_sub _ _
   _ = (1/2:R)*(1/4:R)^n * |log (max (|u|^2 * |A|) |B|)-log (max |A| |B|)| +
     (1/4:R)^n * |log (|u|)|:=by
     rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity:(0:R) ≤ 1/2),
       abs_of_nonneg (by positivity:(0:R) ≤ (1/4:R)^n)]
   _ ≤ (1/2:R)*(1/4:R)^n*C+(1/4:R)^n * |log (|u|)|:=by gcongr
   _ ≤ (C+|log (|u|)|)*(1/4:R)^n:=by nlinarith [pow_nonneg (by norm_num:(0:R) ≤ 1/4) n]
 exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff_zero)
noncomputable def L169 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ):R :=
 -(1/2:R)*limUnder atTop (fun n:ℕ =>
   (4:R)^(-(n:ℤ))*(vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R)) *
   log (p:R) +
  (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
  (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)
noncomputable def lamP (e1 e2:Z) (p:ℕ):(RatPoint e1 e2)→R
 | 0=>0
 | .some x _ _=>L169 e1 e2 p x.num (x.den:Z)
lemma lamP_neg (e1 e2:Z) (p:ℕ) (P:(RatPoint e1 e2)) :
  lamP e1 e2 p (-P)=lamP e1 e2 p P:=by
 cases P with
 | zero=>rfl
 | some x y h =>
  change lamP e1 e2 p (.some x ((ratCurve e1 e2).negY x y) _)=_
  rfl
lemma L14 {e1 e2 X Z:ℤ} {p:ℕ} [Fact p.Prime]
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2) (hXZ:X≠0∨Z≠0) :
  let g:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
  Tendsto (fun n:ℕ=>(4:R)^(-(n:ℤ))*(vN p (g n):R))
   atTop (nhds (limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ))*(vN p (g n):R)))):=by
 intro g
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz he2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hXZq:(X:Q)≠0∨(Z:Q)≠0:=by
  rcases hXZ with h | h <;> [left;right] <;> exact icnz h
 have hg_ne0:∀ n:ℕ,g n≠0:=by
  intro n
  have hne:=L106 h1q h2q h12q hXZq n
  have hm:=L142 (castRingHom Q) e1 e2 X Z n
  simp only [coe_castRingHom] at hm
  rw [hm] at hne
  have hneZ:(L168 e1 e2 n (X,Z)).1≠0∨(L168 e1 e2 n (X,Z)).2≠0:=by
   rcases hne with h | h <;> [left;right] <;> exact fun h0=>h (by simp [h0])
  exact (gcd_pos_iff.mpr hneZ).ne'
 set D:ℕ:=(4*e1^2*e2^2*(e1-e2)^2).natAbs
 have hD0:D≠0:=inaz (mnz (mnz (mnz (by norm_num)
  (pnz 2 he1)) (pnz 2 he2)) (pnz 2 (snz h12)))
 set C:R:=(vN p D:R)
 have hstep:∀ n:ℕ,4*vN p (g n) ≤ vN p (g (n+1)) ∧
   vN p (g (n+1)) ≤ 4*vN p (g n)+vN p D:=by
  intro n
  have ⟨hd1,hd2⟩:=L93 (e1:=e1) (e2:=e2)
   (X:=(L168 e1 e2 n (X,Z)).1) (Z:=(L168 e1 e2 n (X,Z)).2)
  have hgn:g n≠0:=hg_ne0 n
  have hgn1:g (n+1)≠0:=hg_ne0 (n+1)
  have hd1':g n^4∣g (n+1):=by
   simpa [g,L129,L171] using hd1
  have hd2':g (n+1)∣D*g n^4:=by
   simpa [D,g,L129,L171,natAbs_mul,natAbs_pow] using indp hd2
  have hpow:vN p (g n^4)=4*vN p (g n):=by
   have h2:g n^2≠0:=pnz 2 hgn
   have h3:g n^3≠0:=pnz 3 hgn
   rw [show g n^4=g n*g n^3 by ring,vN_mul hgn h3,
     show g n^3=g n*g n^2 by ring,vN_mul hgn h2,
     show g n^2=g n*g n by ring,vN_mul hgn hgn]
   omega
  constructor
  ·
   obtain ⟨k,hk⟩:=hd1'
   have hk0:k≠0:=right_ne_zero_of_mul (hk ▸ hgn1)
   rw [hk,vN_mul (pnz 4 hgn) hk0,hpow];omega
  obtain ⟨k,hk⟩:=hd2'
  have hmul0:D*g n^4≠0:=mnz hD0 (pnz 4 hgn)
  have hk0:k≠0:=right_ne_zero_of_mul (hk ▸ hmul0)
  have hv:=congrArg (vN p) hk
  rw [vN_mul hD0 (pnz 4 hgn),hpow,vN_mul hgn1 hk0] at hv
  omega
 let f:ℕ→R:=fun n=>(4:R)^(-(n:ℤ))*(vN p (g n):R)
 have hcauchy:CauchySeq f:=cauchySeq_of_le_geometric (1/4) (C/4) (by norm_num) (fun n=>by
  rw [dist_eq,abs_sub_comm]
  have hdiff:f (n+1)-f n =
    (1/4:R)*(1/4:R)^n*((vN p (g (n+1)):R)-4*(vN p (g n):R)):=by
   dsimp [f]
   rw [zpow_neg,zpow_neg,zpow_add₀ (by norm_num:(4:R)≠0),
     zpow_natCast,zpow_one,show (1/4:R)^n=((4:R)^n)⁻¹ by rw [one_div,inv_pow]]
   ring
  rw [hdiff,abs_mul,abs_of_nonneg (by positivity)]
  have ⟨hlo,hhi⟩:=hstep n
  have habs:|(vN p (g (n+1)):R)-4*(vN p (g n):R)| ≤ C:=by
   have h1:(4*vN p (g n):R) ≤ (vN p (g (n+1)):R):=by exact_mod_cast hlo
   have h2:(vN p (g (n+1)):R) ≤ 4*(vN p (g n):R)+C:=by
    dsimp [C];exact_mod_cast hhi
   rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α:=R) (vN p D)]
  calc
   _ ≤ (1/4:R)*(1/4:R)^n*C:=mll habs (by positivity)
   _ = (C/4)*(1/4:R)^n:=by ring)
 obtain ⟨L,hL⟩:=cauchySeq_tendsto_of_complete hcauchy
 rw [hL.limUnder_eq];exact hL
lemma L102 {e1 e2 X Z:ℤ} {p:ℕ} [Fact p.Prime]
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (hXZ:X≠0∨Z≠0) :
  Tendsto (fun n:ℕ =>
   -(1/2:R)*((4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))*log (p:R) +
   (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
   (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R))
   atTop (nhds (L169 e1 e2 p X Z)):=by
 have h1:=(((L14 (p:=p) he1 h2 h12 hXZ).const_mul (-(1/2:R))).mul_const (log (p:R))).add
  (tendsto_const_nhds (x:=(1/2:R)*(vN p Z.natAbs:R)*log (p:R))) |>.add
  (tendsto_const_nhds (x:=(1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)))
 simpa only [L169] using h1
lemma L18 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hp:¬ p∣(L163 e1 e2).natAbs) (P:(RatPoint e1 e2)) :
  0 ≤ lamP e1 e2 p P:=by
 cases P with
 | zero=>exact le_rfl
 | some x y hP =>
  have hp_prime:p.Prime:=Fact.out
  have hlogp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
  have hD_not:¬ p∣(4*e1^2*e2^2*(e1-e2)^2).natAbs:=by
   intro hd
   apply hp
   have h4:L163 e1 e2=4*(4*e1^2*e2^2*(e1-e2)^2):=by dsimp [L163];ring
   rw [h4,natAbs_mul];exact dvd_mul_r hd _
  have hval0:∀ n:ℕ,vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
    (L168 e1 e2 n (x.num,(x.den:ℤ))).2)=0:=by
   intro n
   induction n with
   | zero =>
    simp only [L130]
    have hg:Int.gcd x.num (x.den:ℤ)=1:=by
     simpa [Int.gcd] using x.reduced
    simp [hg]
   | succ k ih =>
    have ⟨_,hd2⟩:=L93 (e1:=e1) (e2:=e2)
     (X:=(L168 e1 e2 k (x.num,(x.den:ℤ))).1) (Z:=(L168 e1 e2 k (x.num,(x.den:ℤ))).2)
    have hd2':Int.gcd (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).1
      (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).2 ∣
      (4*e1^2*e2^2*(e1-e2)^2).natAbs *
      Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1 (L168 e1 e2 k (x.num,(x.den:ℤ))).2^4:=by
     simpa [L129,L171,natAbs_mul,natAbs_pow] using indp hd2
    have hnot_k:¬ p∣Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1
      (L168 e1 e2 k (x.num,(x.den:ℤ))).2:=by
     intro hdk
     have hgk0:Int.gcd (L168 e1 e2 k (x.num,(x.den:ℤ))).1
       (L168 e1 e2 k (x.num,(x.den:ℤ))).2≠0:=by
      have h1q:(e1:Q)≠0:=icnz h1
      have h2q:(e2:Q)≠0:=icnz h2
      have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
      have hne:=L106 (X:=(x.num:Q)) (Z:=((x.den:ℤ):Q))
       h1q h2q h12q (Or.inr (by push_cast;exact ncnz x.den_pos.ne')) k
      have hm:=L142 (castRingHom Q) e1 e2 x.num (x.den:ℤ) k
      simp only [coe_castRingHom] at hm;rw [hm] at hne
      have hneZ:(L168 e1 e2 k (x.num,(x.den:ℤ))).1≠0∨(L168 e1 e2 k (x.num,(x.den:ℤ))).2≠0:=by
       rcases hne with h | h <;> [left;right] <;> exact fun h0=>h (by simp [h0])
      exact (gcd_pos_iff.mpr hneZ).ne'
     have hpos:=ord_pos_of_dvd hgk0 hdk
     omega
    have hnot_k1:¬ p∣Int.gcd (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).1
      (L168 e1 e2 (k+1) (x.num,(x.den:ℤ))).2:=fun hd =>
     (hp_prime.dvd_mul.mp (hd.trans hd2')).elim hD_not (fun h=>hnot_k (hp_prime.dvd_of_dvd_pow h))
    exact vN_zero hnot_k1
  have hlim0:limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
     (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R))=0:=by
   have:(fun n:ℕ=>(4:R)^(-(n:ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1
      (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R))=fun _=>0:=by
    ext n;simp [hval0 n]
   rw [this];exact tendsto_const_nhds.limUnder_eq
  simp only [lamP,L169,hlim0,mul_zero,zero_mul,zero_add]
  positivity
lemma L19 {n:ℕ} (hn:n≠0) {S:Finset ℕ}
  (hS:n.primeFactors⊆S) (hSpr:∀ p∈S,p.Prime) :
  log (n:R)=∑ p∈S,(vN p n:R)*log (p:R):=by
 have hprod:(n:R)=∏ p∈n.primeFactors,(p:R)^(vN p n):=by
  have h1:=Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod] at h1
  have h2:((∏ p∈n.factorization.support,p^n.factorization p:ℕ):R)=(n:R):=by
   exact_mod_cast h1
  rw [← h2,Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [cast_pow,factorization_def _ (pmn hp)]
 rw [hprod,log_prod (fun p hp=>pnz _ (ncnz (pmn hp).ne_zero))]
 have hsum:∑ p∈n.primeFactors,log ((p:R)^vN p n) =
   ∑ p∈n.primeFactors,(vN p n:R)*log (p:R):=by
  apply sum_congr rfl;intro p _;rw [log_pow]
 rw [hsum]
 apply sum_subset hS
 intro p hpS hpnot
 have hpr:p.Prime:=hSpr p hpS
 have hnd:¬ p∣n:=fun hd=>hpnot (mem_primeFactors.mpr ⟨hpr,hd,hn⟩)
 rw [vN_zero hnd];simp
lemma L12 {e1 e2:ℤ}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)) :
  L174 P+∑ p∈(L163 e1 e2).natAbs.primeFactors,lamP e1 e2 p P ≤ canH P:=by
 cases P with
 | zero =>
  simp only [L174,lamP,Finset.sum_const_zero,add_zero]
  exact L138 he1 he2 h12 0
 | some x y hP =>
  set X0:ℤ:=x.num
  set Z0:ℤ:=(x.den:ℤ)
  have hZ₀0:Z0≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have hdisc0:(L163 e1 e2).natAbs≠0:=by
   dsimp [L163]
   exact inaz (mnz (mnz (mnz (by norm_num)
    (pnz 2 he1)) (pnz 2 he2)) (pnz 2 (snz h12)))
  set S_bad:Finset ℕ:=(L163 e1 e2).natAbs.primeFactors
  set S:Finset ℕ:=S_bad ∪ x.den.primeFactors
  have hS_sub:S_bad⊆S:=Finset.subset_union_left
  have hsum_eq:canH (Point.some x y hP) =
    L174 (.some x y hP)+∑ p∈S,lamP e1 e2 p (.some x y hP):=by
   have hlamInf_eq:L174 (.some x y hP)=L170 (e1:R) (e2:R) (X0:R) (Z0:R):=by
    dsimp [L174]
    have h1:=L54 (e1:=(e1:R)) (e2:=(e2:R)) (c:=(Z0:R))
     (X:=(x:R)) (Z:=1) (icnz he1) (icnz he2)
     (fun h=>h12 (cast_injective h)) (icnz hZ₀0) one_ne_zero
    have hxXZ:(Z0:R)*(x:R)=(X0:R):=by
     dsimp [X0,Z0]
     have hq:(x.den:Q)*x=(x.num:Q):=by
      have hx:=num_div_den x
      calc
       (x.den:Q)*x=(x.den:Q)*((x.num:Q)/(x.den:Q)):=by rw [hx]
       _ = (x.num:Q):=mul_div_cancel₀ _ (ncnz x.den_pos.ne')
     have hr:=congrArg (Rat.cast (K:=R)) hq
     rw [cast_natCast]
     simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using hr
    rw [hxXZ,mul_one] at h1
    exact h1.symm
   rw [hlamInf_eq]
   have hL:=L134 he1 he2 h12 (.some x y hP)
   have hR_inf:=L96 (icnz he1) (icnz he2)
    (fun h=>h12 (cast_injective h)) (Or.inr (icnz hZ₀0)) (X:=(X0:R)) (Z:=(Z0:R))
   have hR_fin:Tendsto (fun n:ℕ=>∑ p∈S,
     (-(1/2:R)*((4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
     (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
     (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)))
     atTop (nhds (∑ p∈S,lamP e1 e2 p (.some x y hP))):=by
    apply tendsto_finsetSum
    intro p hpS
    have hp_prime:p.Prime:=by
     rcases mem_union.mp hpS with h | h <;> exact pmn h
    have:Fact p.Prime:=⟨hp_prime⟩
    exact L102 (p:=p) he1 he2 h12 (Or.inr hZ₀0)
   have hR:=hR_inf.add hR_fin
   have hseq_eq:∀ n:ℕ,
     (1/2:R)*(4:R)^(-(n:ℤ))*L173 ((2^n)•Point.some x y hP) =
     ((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (e1:R) (e2:R) n ((X0:R),(Z0:R))) -
      (1/2:R)*log |(Z0:R)| - (1/12:R)*log |L163 (e1:R) (e2:R)|) +
     ∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ)) *
       (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)):=by
    intro n
    set pn:=L168 e1 e2 n (X0,Z0)
    set gn:ℕ:=Int.gcd pn.1 pn.2
    have hmapR:=L142 (castRingHom R) e1 e2 X0 Z0 n
    simp only [coe_castRingHom] at hmapR
    have hgn_sub:gn.primeFactors⊆S:=by
     intro p hp
     have hp_pr:p.Prime:=pmn hp
     have hpdvd:p∣gn:=Nat.dvd_of_mem_primeFactors hp
     apply hS_sub
     by_contra hnot
     have hnd:¬ p∣(L163 e1 e2).natAbs:=fun hd=>hnot (mem_primeFactors.mpr ⟨hp_pr,hd,hdisc0⟩)
     have hD_not:¬ p∣(4*e1^2*e2^2*(e1-e2)^2).natAbs:=by
      intro hd;apply hnd
      have h4:L163 e1 e2=4*(4*e1^2*e2^2*(e1-e2)^2):=by dsimp [L163];ring
      rw [h4,natAbs_mul];exact dvd_mul_r hd _
     have hno:∀ k:ℕ,¬ p∣Int.gcd (L168 e1 e2 k (X0,Z0)).1 (L168 e1 e2 k (X0,Z0)).2:=by
      intro k;induction k with
      | zero =>
       simp only [L130]
       have hg:Int.gcd X0 Z0=1:=by simpa [X0,Z0,Int.gcd] using x.reduced
       rw [hg];exact hp_pr.not_dvd_one
      | succ m ihm =>
       have ⟨_,hd2⟩:=L93 (e1:=e1) (e2:=e2)
        (X:=(L168 e1 e2 m (X0,Z0)).1) (Z:=(L168 e1 e2 m (X0,Z0)).2)
       have hd2':Int.gcd (L168 e1 e2 (m+1) (X0,Z0)).1 (L168 e1 e2 (m+1) (X0,Z0)).2 ∣
         (4*e1^2*e2^2*(e1-e2)^2).natAbs *
         Int.gcd (L168 e1 e2 m (X0,Z0)).1 (L168 e1 e2 m (X0,Z0)).2^4:=by
        simpa [L129,L171,natAbs_mul,natAbs_pow] using indp hd2
       intro hd
       exact (hp_pr.dvd_mul.mp (hd.trans hd2')).elim hD_not (fun h=>ihm (hp_pr.dvd_of_dvd_pow h))
     exact hno n hpdvd
    have hSpr:∀ p∈S,p.Prime:=fun p hpS=>by
     rcases mem_union.mp hpS with h | h <;> exact pmn h
    have hsum_Z:∑ p∈S,(vN p Z0.natAbs:R)*log (p:R)=log |(Z0:R)|:=by
     rw [L41]
     have hsubZ:Z0.natAbs.primeFactors⊆S:=by
      simp only [Z0,natAbs_natCast];exact Finset.subset_union_right
     exact (L19 (inaz hZ₀0) hsubZ hSpr).symm
    have hsum_D:∑ p∈S,(vN p (L163 e1 e2).natAbs:R)*log (p:R) =
      log |L163 (e1:R) (e2:R)|:=by
     have hcast:|L163 (e1:R) (e2:R)| = ((L163 e1 e2).natAbs:R):=by
      have:=L41 (L163 e1 e2)
      dsimp [L163] at this ⊢;push_cast at this;exact this
     rw [hcast]
     exact (L19 hdisc0 hS_sub hSpr).symm
    have hmatch:=L37 he1 he2 h12 hP n
    dsimp only at hmatch
    have hgn0:gn≠0:=by
     cases hQ:(2^n)•Point.some x y hP with
     | zero=>rw [hQ] at hmatch;exact (gcd_pos_iff.mpr (Or.inl hmatch.1)).ne'
     | some _ _ _=>rw [hQ] at hmatch;exact (gcd_pos_iff.mpr (Or.inr hmatch.1)).ne'
    have hsum_g:∑ p∈S,(vN p gn:R)*log (p:R)=log (gn:R) :=
     (L19 hgn0 hgn_sub hSpr).symm
    have hsplit:∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ))*(vN p gn:R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R)) =
      -(1/2:R)*(4:R)^(-(n:ℤ))*log (gn:R) +
      (1/2:R)*log |(Z0:R)|+(1/12:R)*log |L163 (e1:R) (e2:R)|:=by
     simp only [sum_add_distrib]
     have h1:∑ p∈S,-(1/2:R)*((4:R)^(-(n:ℤ))*(vN p gn:R))*log (p:R) =
       -(1/2:R)*(4:R)^(-(n:ℤ))*∑ p∈S,(vN p gn:R)*log (p:R):=by
      rw [mul_sum];apply sum_congr rfl;intro p _;ring
     have h2:∑ p∈S,(1/2:R)*(vN p Z0.natAbs:R)*log (p:R) =
       (1/2:R)*∑ p∈S,(vN p Z0.natAbs:R)*log (p:R):=by
      rw [mul_sum];apply sum_congr rfl;intro p _;ring
     have h3:∑ p∈S,(1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R) =
       (1/12:R)*∑ p∈S,(vN p (L163 e1 e2).natAbs:R)*log (p:R):=by
      rw [mul_sum];apply sum_congr rfl;intro p _;ring
     rw [h1,h2,h3,hsum_g,hsum_Z,hsum_D]
    rw [hsplit,hmapR]
    have hpt:L173 ((2^n)•Point.some x y hP) =
      wInf ((pn.1:R),(pn.2:R))-log (gn:R):=by
     cases hQ:(2^n)•Point.some x y hP with
     | zero =>
      rw [hQ] at hmatch
      rcases hmatch with ⟨_,h2'⟩
      dsimp only [L173,wInf,gn]
      rw [h2',Int.cast_zero,abs_zero,max_eq_left (abs_nonneg _),L41,
        Int.gcd_zero_right,sub_self]
     | some xn yn hQn =>
      rw [hQ] at hmatch
      rcases hmatch with ⟨h2',hxn⟩
      dsimp only [L173,wInf,gn]
      rw [hxn,L86 h2',L41,L41]
    rw [hpt];ring
   have heq_fn:(fun n:ℕ=>(1/2:R)*(4:R)^(-(n:ℤ)) *
     L173 ((2^n)•Point.some x y hP)) =
     (fun n:ℕ=>((1/2:R)*(4:R)^(-(n:ℤ))*wInf (L168 (e1:R) (e2:R) n ((X0:R),(Z0:R))) -
      (1/2:R)*log |(Z0:R)| - (1/12:R)*log |L163 (e1:R) (e2:R)|) +
     ∑ p∈S,
      (-(1/2:R)*((4:R)^(-(n:ℤ)) *
       (vN p (Int.gcd (L168 e1 e2 n (X0,Z0)).1 (L168 e1 e2 n (X0,Z0)).2):R))*log (p:R) +
      (1/2:R)*(vN p Z0.natAbs:R)*log (p:R) +
      (1/12:R)*(vN p (L163 e1 e2).natAbs:R)*log (p:R))):=funext hseq_eq
   rw [heq_fn] at hL
   exact tendsto_nhds_unique hL hR
  rw [hsum_eq]
  have hle_sum:∑ p∈S_bad,lamP e1 e2 p (.some x y hP) ≤ ∑ p∈S,lamP e1 e2 p (.some x y hP):=by
   apply sum_le_sum_of_subset_of_nonneg hS_sub
   intro p hpS hpnot
   have hp_pr:p.Prime:=by
    rcases mem_union.mp hpS with h | h <;> exact pmn h
   have:Fact p.Prime:=⟨hp_pr⟩
   have hnd:¬ p∣(L163 e1 e2).natAbs:=fun hd=>hpnot (mem_primeFactors.mpr ⟨hp_pr,hd,hdisc0⟩)
   exact L18 he1 he2 h12 hnd _
  linarith
lemma L52 {lam u:R} (hlam0:0 < lam) (hlam1:lam < 1) (hu:0 ≤ u) :
  let t:=1-lam
  (1/2:R)*log (u+Real.sqrt t)-(1/12:R)*log (16*lam^2*t^2) ≤
   L170 lam 1 (1+u) 1:=by
 intro t
 have ht0:0 < t:=by linarith
 have ht1:t < 1:=by linarith
 have hst0:0 < Real.sqrt t:=sqrt_pos.mpr ht0
 have hst1:Real.sqrt t ≤ 1:=by
  rw [← Real.sqrt_one];exact sqrt_le_sqrt ht1.le
 have hst_sq:Real.sqrt t^2=t:=sq_sqrt ht0.le
 have hinv:∀ n:ℕ,
   let p:=L168 lam 1 n (1+u,1)
   0 ≤ p.2∧p.2 ≤ p.1∧(u+Real.sqrt t)^(4^n) ≤ (p.1-p.2)+Real.sqrt t*p.2:=by
  intro n
  induction n with
  | zero =>
   simp only [L130,pow_zero,pow_one]
   exact ⟨zero_le_one,by linarith,by linarith⟩
  | succ k ih =>
   rw [L129]
   set X:=(L168 lam 1 k (1+u,1)).1
   set Z:=(L168 lam 1 k (1+u,1)).2
   rcases ih with ⟨hZ0,hZX,hS⟩
   set U:=X-Z
   have hU0:0 ≤ U:=by linarith
   have hXeq:X=U+Z:=by ring
   have hFsubG:dupF lam 1 X Z-dupG lam 1 X Z=(U^2-t*Z^2)^2:=by
    dsimp [dupF,dupG,t];rw [hXeq];ring
   have hGeq:dupG lam 1 X Z=4*U*Z*(U+Z)*(U+t*Z):=by
    dsimp [dupG,t];rw [hXeq];ring
   have hG0:0 ≤ dupG lam 1 X Z:=by
    rw [hGeq]
    have:0 ≤ U+Z:=by linarith
    have:0 ≤ U+t*Z:=by nlinarith
    positivity
   have hFG:dupG lam 1 X Z ≤ dupF lam 1 X Z:=by
    have:0 ≤ (U^2-t*Z^2)^2:=sq_nonneg _
    linarith
   refine ⟨hG0,hFG,?_⟩
   set a:=U
   set b:=Real.sqrt t*Z
   have ha0:0 ≤ a:=hU0
   have hb0:0 ≤ b:=by positivity
   have hmid:(a+b)^2 ≤ (U+Z)*(U+t*Z):=by
    have hdiff:(U+Z)*(U+t*Z)-(a+b)^2=(Z*(1-Real.sqrt t)^2)*U:=by
     dsimp [a,b];linear_combination -(U*Z+Z^2)*hst_sq
    have:0 ≤ (Z*(1-Real.sqrt t)^2)*U:=by positivity
    linarith
   have hstep_S:(a+b)^4 ≤ (dupF lam 1 X Z-dupG lam 1 X Z)+Real.sqrt t*dupG lam 1 X Z:=by
    rw [hFsubG,hGeq]
    have h1:(U^2-t*Z^2)^2=(a^2-b^2)^2:=by
     dsimp [a,b];congr 1;nlinarith [hst_sq]
    have h2:Real.sqrt t*(4*U*Z*(U+Z)*(U+t*Z)) =
      4*a*b*((U+Z)*(U+t*Z)):=by dsimp [a,b];ring
    rw [h1,h2]
    have h3:4*a*b*(a+b)^2 ≤ 4*a*b*((U+Z)*(U+t*Z)) :=
     mll hmid (by positivity)
    have h4:(a^2-b^2)^2+4*a*b*(a+b)^2=(a+b)^4:=by ring
    linarith
   rw [pow_succ,pow_mul]
   exact (pow_le_pow_left₀ (by positivity) hS 4).trans hstep_S
 have hlim:=L96 hlam0.ne' one_ne_zero hlam1.ne (Or.inr one_ne_zero) (X:=1+u) (Z:=1)
 have hdisc_eq:|L163 lam 1| = 16*lam^2*t^2:=by
  have h1:L163 lam 1=16*lam^2*t^2:=by dsimp [L163,t];ring
  rw [h1,abs_of_nonneg (by positivity)]
 refine ge_of_tendsto hlim (Eventually.of_forall fun n=>?_)
 have ⟨hZ0,hZX,hS⟩:=hinv n
 set pn:=L168 lam 1 n (1+u,1)
 have hXpos:0 < pn.1:=by
  have h1:0 < (u+Real.sqrt t)^(4^n):=pow_pos (by linarith) _
  have h2:(pn.1-pn.2)+Real.sqrt t*pn.2 ≤ pn.1:=by nlinarith
  linarith
 have hXge:(u+Real.sqrt t)^(4^n) ≤ max |pn.1| |pn.2|:=by
  have h1:(pn.1-pn.2)+Real.sqrt t*pn.2 ≤ pn.1:=by nlinarith
  have h2:pn.1 ≤ max |pn.1| |pn.2|:=by
   rw [abs_of_pos hXpos];exact maxLeft
  exact hS.trans (h1.trans h2)
 have hlog:=log_le_log (pow_pos (by linarith) _) hXge
 rw [log_pow] at hlog
 have h4:(4:R)^(-(n:ℤ))*((4^n:ℕ):R)=1:=by
  rw [zpow_neg,zpow_natCast,cast_pow,cast_ofNat]
  exact inv_mul_cancel₀ (pnz n (by norm_num))
 have h4nn:(0:R) ≤ (4:R)^(-(n:ℤ)):=zpow_nonneg (by norm_num) _
 have hmul:=mll hlog h4nn
 rw [← mul_assoc,h4,one_mul] at hmul
 dsimp only [wInf]
 rw [abs_one,log_one,mul_zero,sub_zero,hdisc_eq]
 linarith
lemma L6 {lam u:R}
  (hlam0:0 < lam) (hlam1:lam < 1) (hu:1 ≤ u) :
  0 ≤ L170 lam 1 (1+u) 1:=by
 have ht0:0 < 1-lam:=by linarith
 have hbase:=L52 hlam0 hlam1 (by linarith)
 have h1:0 ≤ log (u+Real.sqrt (1-lam)) :=
  log_nonneg (by linarith [sqrt_nonneg (1-lam)])
 have h2:16*lam^2*(1-lam)^2 ≤ 1:=by
  have hlt:lam*(1-lam) ≤ 1/4:=by nlinarith [sq_nonneg (lam-1/2)]
  have hnn:0 ≤ lam*(1-lam):=by positivity
  nlinarith [show 16*lam^2*(1-lam)^2=16*(lam*(1-lam))^2 by ring]
 have hlog2:log (16*lam^2*(1-lam)^2) ≤ 0 :=
  Real.log_nonpos (by positivity) h2
 linarith
lemma L2 {lam u s:R}
  (hlam0:0 < lam) (hlam1:lam < 1) (hs0:0 < s) (hs6:s^6=1-lam)
  (hu:2*s^2 ≤ u) :
  0 ≤ L170 lam 1 (1+u) 1:=by
 have ht0:0 < 1-lam:=by linarith
 have hbase:=L52 (u:=u) hlam0 hlam1 (by nlinarith [sq_nonneg s])
 have h1:log (2*s^2) ≤ log (u+Real.sqrt (1-lam)) :=
  log_le_log (by positivity) (by linarith [sqrt_nonneg (1-lam)])
 have h2:16*lam^2*(1-lam)^2 ≤ 16*(s^6)^2:=by
  rw [hs6]
  have:lam^2 ≤ 1:=by nlinarith
  nlinarith [sq_nonneg (1-lam)]
 have hlog2:log (16*lam^2*(1-lam)^2) ≤ log (16*s^12):=by
  have:=log_le_log (by positivity) h2
  simpa [show 16*(s^6)^2=16*s^12 by ring] using this
 have hlog_lhs:log (2*s^2)=log 2+2*log s:=by
  rw [log_mul (by norm_num) (pnz 2 hs0.ne'),log_pow];push_cast;ring
 have hlog_rhs:log (16*s^12)=4*log 2+12*log s:=by
  rw [log_mul (by norm_num) (pnz 12 hs0.ne'),log_pow,
    show (16:R)=2^4 by norm_num,log_pow]
  push_cast;ring
 have hlog2_pos:0 ≤ log 2:=log_nonneg (by norm_num)
 linarith
lemma L69 {lam u1 u2 y1 y2:R}
  (hlam0:0 < lam) (hlam1:lam < 1)
  (hu1:0 ≤ u1) (hlt:u1 < u2) (hy1:0 ≤ y1) (hy2:0 ≤ y2)
  (heq1:y1^2=(1+u1)*(u1+(1-lam))*u1)
  (heq2:y2^2=(1+u2)*(u2+(1-lam))*u2) :
  let t:=1-lam
  let x_diff:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
  x_diff-1=((y1+y2)/(u2-u1))^2-1-t-u1-u2 ∧
  (0 < u2→t/u2-u1 ≤ x_diff-1) ∧
  (0 < u1→4*u1/u2-u1-t ≤ x_diff-1) ∧
  (1 ≤ u1→1 ≤ x_diff-1) ∧
  (u2 ≤ 2*u1→u2 ≤ 1→1 ≤ x_diff-1):=by
 intro t x_diff
 have ht0:0 < t:=by linarith
 have ht1:t < 1:=by linarith
 have hdu:0 < u2-u1:=by linarith
 have hdu2:0 < (u2-u1)^2:=sq_pos_of_pos hdu
 have hu20:0 ≤ u2:=by linarith
 have hy1_ge:u1 ≤ y1:=by nlinarith [sq_nonneg u1,sq_nonneg y1]
 have hy2_ge:u2 ≤ y2:=by nlinarith [sq_nonneg u2,sq_nonneg y2]
 have hform:x_diff-1=((y1+y2)/(u2-u1))^2-1-t-u1-u2:=by
  dsimp [x_diff,t];ring
 refine ⟨hform,?_,?_,?_,?_⟩
 ·
  intro hu2
  rw [hform]
  have h1:(y2/u2)^2 ≤ ((y1+y2)/(u2-u1))^2:=by
   apply pow_le_pow_left₀ (by positivity)
   rw [div_le_div_iff₀ hu2 hdu]
   nlinarith
  have h2:(y2/u2)^2=1+u2+t+t/u2:=by
   rw [div_pow,heq2];field_simp [hu2.ne'];dsimp [t];ring
  linarith
 intro hu1_pos
 rw [hform]
 have hnum:(u2-u1)^2+u2^3+4*u1*u2 ≤ (y1+y2)^2:=by
  have h1:y1^2 ≥ u1^2:=by nlinarith
  have h2:y2^2 ≥ (1+u2)*u2^2:=by nlinarith
  have h3:y1*y2 ≥ u1*u2:=by nlinarith
  nlinarith
 have hdiv:1+u2+4*u1/u2 ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ hdu2]
  have hle:(u2-u1)^2 ≤ u2^2:=by nlinarith
  have h4:(u2+4*u1/u2)*(u2-u1)^2 ≤ (u2+4*u1/u2)*u2^2 :=
   mll hle (by positivity)
  have h5:(u2+4*u1/u2)*u2^2=u2^3+4*u1*u2:=by
   field_simp [(lt_trans hu1_pos hlt).ne']
  nlinarith
 linarith
 intro hu1_ge1
 rw [hform]
 have hgoal:(u2-u1)^2*(u1+u2+2+t) ≤ (y1+y2)^2:=by
  have hdiff:(y1+y2)^2-(u2-u1)^2*(u1+u2+2+t) =
    2*y1*y2+(u1^2*u2-u1^2)+(u1*u2^2-u2^2) +
     (4+2*t)*u1*u2+t*(u1+u2):=by
   have h1:y1^2=u1^3+(1+t)*u1^2+t*u1:=by dsimp [t];linarith
   have h2:y2^2=u2^3+(1+t)*u2^2+t*u2:=by dsimp [t];linarith
   linear_combination h1+h2
  have hpos1:0 ≤ u1^2*u2-u1^2:=by nlinarith
  have hpos2:0 ≤ u1*u2^2-u2^2:=by nlinarith
  have hpos3:0 ≤ 2*y1*y2:=by positivity
  have hpos4:0 ≤ (4+2*t)*u1*u2:=by positivity
  have hpos5:0 ≤ t*(u1+u2):=by positivity
  linarith
 have hdiv:u1+u2+2+t ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ hdu2];linarith
 linarith
 intro h2u hu2_le1
 rw [hform]
 have h3:3*(u2-u1) ≤ y1+y2:=by linarith
 have h9:9 ≤ ((y1+y2)/(u2-u1))^2:=by
  rw [div_pow,le_div_iff₀ hdu2];nlinarith
 linarith
noncomputable def L155:List R→R→ℕ
 | [],_=>0
 | c :: cs,u=>if u ≤ c then 0 else 1+L155 cs u
lemma L47 (L:List R) (u:R):L155 L u ≤ L.length:=by
 induction L with
 | nil=>exact le_rfl
 | cons c cs ih =>
  dsimp [L155]
  split_ifs
  · exact Nat.zero_le _
  · omega
lemma L66 {c u1 u2:R} {cs:List R}
  (h:L155 (c :: cs) u1=L155 (c :: cs) u2) :
  (u1 ≤ c∧u2 ≤ c)∨(c < u1∧c < u2∧L155 cs u1=L155 cs u2):=by
 dsimp [L155] at h
 by_cases h1:u1 ≤ c <;> by_cases h2:u2 ≤ c
 · exact Or.inl ⟨h1,h2⟩
 · simp only [if_pos h1,if_neg h2] at h;omega
 · simp only [if_neg h1,if_pos h2] at h;omega
 ·
  simp only [if_neg h1,if_neg h2] at h
  exact Or.inr ⟨not_le.mp h1,not_le.mp h2,by omega⟩
lemma L5 {lam s:R} (hlam0:0 < lam) (hlam1:lam < 1)
  (hs0:0 < s) (hs_half:s < 1/2) (hs6:s^6=1-lam) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 let L:List R:=[(1/4:R)*s^4,(1/4:R)*s^3,(1/4:R)*s^2,s^2,3*s^2,2]
 have hLlen:L.length=6:=rfl
 refine ⟨fun u=>⟨L155 L u,by have:=L47 L u;omega⟩,
  fun u1 u2 y1 y2 hu1 hlt hy1 hy2 heq1 heq2 hbeq=>?_⟩
 have hsb:L155 L u1=L155 L u2:=congrArg Fin.val hbeq
 have hdiff:=L69 hlam0 hlam1 hu1 hlt hy1 hy2 heq1 heq2
 set xd:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
 have hxd_eq:xd=1+(xd-1):=by ring
 rw [hxd_eq]
 apply L2 hlam0 hlam1 hs0 hs6
 have hs2p:0 < s^2:=pow_pos hs0 2
 have hs3p:0 < s^3:=pow_pos hs0 3
 have hs4p:0 < s^4:=pow_pos hs0 4
 have hs2_lt:s^2 < 1/4:=by nlinarith
 have hs3_le:s^3 ≤ (1/2:R)*s^2:=by nlinarith
 have hs4_le:s^4 ≤ (1/4:R)*s^2:=by nlinarith
 have ht_le:1-lam ≤ (1/16:R)*s^2:=by rw [← hs6];nlinarith
 have hs2_le_s:s^2 ≤ (1/2:R)*s:=by nlinarith
 rcases L66 hsb with ⟨_,h0'⟩ | ⟨h0g,_,hsb⟩
 ·
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.1 hu2p
  have hdiv:4*s^2 ≤ (1-lam)/u2:=by
   rw [le_div_iff₀ hu2p,← hs6];nlinarith
  linarith
 rcases L66 hsb with ⟨_,h1'⟩ | ⟨h1g,_,hsb⟩
 ·
  have hu1p:0 < u1:=by linarith
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.2.1 hu1p
  have hdiv:4*s ≤ 4*u1/u2:=by
   rw [le_div_iff₀ hu2p];nlinarith
  linarith
 rcases L66 hsb with ⟨_,h2'⟩ | ⟨h2g,_,hsb⟩
 ·
  have hu1p:0 < u1:=by linarith
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.2.1 hu1p
  have hdiv:4*s ≤ 4*u1/u2:=by
   rw [le_div_iff₀ hu2p];nlinarith
  linarith
 rcases L66 hsb with ⟨_,h3'⟩ | ⟨h3g,_,hsb⟩
 ·
  have hu1p:0 < u1:=by linarith
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.2.1 hu1p
  have hdiv:1 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ hu2p];linarith
  linarith
 rcases L66 hsb with ⟨_,h4'⟩ | ⟨h4g,_,hsb⟩
 ·
  have hu1p:0 < u1:=by linarith
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.2.1 hu1p
  have hdiv:4/3 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ hu2p];linarith
  linarith
 rcases L66 hsb with ⟨_,h5'⟩ | ⟨h5g,_,_⟩
 ·
  have hu1p:0 < u1:=by linarith
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.2.1 hu1p
  have hdiv:2*u1 ≤ 4*u1/u2:=by
   rw [le_div_iff₀ hu2p]
   have hmul:(2*u1)*u2 ≤ (2*u1)*2:=mll h5' (by linarith)
   linarith
  linarith
 ·
  have hge:=hdiff.2.2.2.1 (by linarith)
  linarith
lemma L3 {lam:R} (hlam0:0 < lam) (hlam1:lam < 1)
  (ht_ge:1/64 ≤ 1-lam) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 let L:List R:=[(1-lam)/3,1/128,1/64,1/32,1/16,1/8,1/4,1/2,1]
 have hLlen:L.length=9:=rfl
 refine ⟨fun u=>⟨L155 L u,by have:=L47 L u;omega⟩,
  fun u1 u2 y1 y2 hu1 hlt hy1 hy2 heq1 heq2 hbeq=>?_⟩
 have hsb:L155 L u1=L155 L u2:=congrArg Fin.val hbeq
 have hdiff:=L69 hlam0 hlam1 hu1 hlt hy1 hy2 heq1 heq2
 set xd:=((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)
 have hxd_eq:xd=1+(xd-1):=by ring
 rw [hxd_eq]
 apply L6 hlam0 hlam1
 have hdyadic:∀ a:R,a < u1→u2 ≤ 2*a→2*a ≤ 1→1 ≤ xd-1:=fun a h1 h2 h3 =>
  hdiff.2.2.2.2 (by linarith) (by linarith)
 rcases L66 hsb with ⟨_,h0'⟩ | ⟨h0g,_,hsb⟩
 ·
  have hu2p:0 < u2:=by linarith
  have hge:=hdiff.2.1 hu2p
  have hdiv:3 ≤ (1-lam)/u2:=by rw [le_div_iff₀ hu2p];linarith
  linarith
 rcases L66 hsb with ⟨_,h1'⟩ | ⟨h1g,_,hsb⟩
 · exact hdyadic (1/256) (by linarith) (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h2'⟩ | ⟨h2g,_,hsb⟩
 · exact hdyadic (1/128) h1g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h3'⟩ | ⟨h3g,_,hsb⟩
 · exact hdyadic (1/64) h2g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h4'⟩ | ⟨h4g,_,hsb⟩
 · exact hdyadic (1/32) h3g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h5'⟩ | ⟨h5g,_,hsb⟩
 · exact hdyadic (1/16) h4g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h6'⟩ | ⟨h6g,_,hsb⟩
 · exact hdyadic (1/8) h5g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h7'⟩ | ⟨h7g,_,hsb⟩
 · exact hdyadic (1/4) h6g (by linarith) (by norm_num)
 rcases L66 hsb with ⟨_,h8'⟩ | ⟨h8g,_,_⟩
 · exact hdyadic (1/2) h7g (by linarith) (by norm_num)
 · exact hdiff.2.2.2.1 (by linarith)
lemma L17 {lam:R} (hlam0:0 < lam) (hlam1:lam < 1) :
  ∃ b:R→Fin 10,∀ u1 u2 y1 y2:R,
   0 ≤ u1→u1 < u2→0 ≤ y1→0 ≤ y2 →
   y1^2=(1+u1)*(u1+(1-lam))*u1 →
   y2^2=(1+u2)*(u2+(1-lam))*u2 →
   b u1=b u2 →
   0 ≤ L170 lam 1 (((y1+y2)/(u2-u1))^2+(1+lam)-(1+u1)-(1+u2)) 1:=by
 by_cases ht_small:1-lam < 1/64
 ·
  have ht0:0 < 1-lam:=by linarith
  set s:=Real.rpow (1-lam) (1/6:R)
  have hs0:0 < s:=Real.rpow_pos_of_pos ht0 _
  have hs6:s^6=1-lam:=by
   dsimp [s];rw [← Real.rpow_natCast,← Real.rpow_mul ht0.le];norm_num
  have hs_half:s < 1/2:=by
   by_contra h;push Not at h
   have h6:(1/2:R)^6 ≤ s^6:=pow_le_pow_left₀ (by norm_num) h 6
   norm_num at h6;linarith
  exact L5 hlam0 hlam1 hs0 hs_half hs6
 · exact L3 hlam0 hlam1 (not_lt.mp ht_small)
def L111 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2):W1.Point ≃+ W2.Point:=by
 subst h;exact AddEquiv.refl _
lemma L60 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2):L111 h 0=0:=by
 subst h;rfl
lemma L62 {F:Type*} [Field F] [DecidableEq F]
  {W1 W2:WeierstrassCurve.Affine F} (h:W1=W2) {x y:F} (hns:W1.Nonsingular x y) :
  L111 h (.some x y hns)=.some x y (h ▸ hns):=by
 subst h;rfl
lemma L8 {root1 e2:ℤ}
  (h1:root1≠0) (h2:e2≠0) (he12:root1≠e2) :
  ∃ b:(RatPoint root1 e2)→Fin 42,
   ∀ P Q:(RatPoint root1 e2),P≠Q→b P=b Q→0 ≤ L174 (P-Q):=by
 classical
 have h1q:(root1:ℚ)≠0:=icnz h1
 have h2q:(e2:ℚ)≠0:=icnz h2
 have h12q:(root1:ℚ)≠(e2:ℚ):=fun h=>he12 (cast_injective h)
 have h1r:(root1:ℝ)≠0:=icnz h1
 have h2r:(e2:ℝ)≠0:=icnz h2
 have h12r:(root1:ℝ)≠(e2:ℝ):=fun h=>he12 (cast_injective h)
 have hleg:∃ (lam:ℝ) (φ:(RatPoint root1 e2) →+ (L179 lam 1).Point),
   0 < lam∧lam < 1∧Injective φ ∧
   ∀ P:(RatPoint root1 e2),
    match φ P with
    | 0=>P=0
    | .some x _ _=>L174 P=L170 lam 1 x 1:=by
  let toR:(RatPoint root1 e2) →+ (L179 (root1:ℝ) (e2:ℝ)).Point :=
   {
    toFun:=fun P=>match P with
     | 0=>0
     | .some x y h=>.some (x:ℝ) (y:ℝ) <| by
       rw [L39 h1r h2r h12r]
       have:=(L39 h1q h2q h12q x y).mp h
       exact_mod_cast this
    map_zero':=rfl
    map_add':=by
     rintro (_ | ⟨x₁,y₁,hP⟩) (_ | ⟨x₂,y₂,hQ⟩)
     · rfl
     ·
      have hL:(0:(RatPoint root1 e2))+.some x₂ y₂ hQ=.some x₂ y₂ hQ:=zero_add _
      change (match (0:(RatPoint root1 e2))+.some x₂ y₂ hQ with | _=>_) =
       (0:(L179 (root1:ℝ) (e2:ℝ)).Point)+_
      rw [hL];exact (zero_add _).symm
     ·
      have hL:.some x₁ y₁ hP+(0:(RatPoint root1 e2))=.some x₁ y₁ hP:=add_zero _
      change (match .some x₁ y₁ hP+(0:(RatPoint root1 e2)) with | _=>_) =
       _+(0:(L179 (root1:ℝ) (e2:ℝ)).Point)
      rw [hL];exact (add_zero _).symm
     by_cases hxy:x₁=x₂∧y₁=(ratCurve root1 e2).negY x₂ y₂
     ·
      have hxy':(x₁:ℝ)=(x₂:ℝ)∧(y₁:ℝ)=(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ):=by
       rw [L152] at hxy ⊢;exact ⟨by rw [hxy.1],by rw [hxy.2];push_cast;rfl⟩
      rw [Point.add_of_Y_eq hxy.1 hxy.2,
        Point.add_of_Y_eq hxy'.1 hxy'.2]
     have hxy':¬ ((x₁:ℝ)=(x₂:ℝ)∧(y₁:ℝ)=(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ)):=by
      rintro ⟨hx,hy⟩;rw [L152] at hy
      exact hxy ⟨Rat.cast_injective hx,by rw [L152];exact Rat.cast_injective (by simpa using hy)⟩
     rw [Point.add_some hxy,Point.add_some hxy']
     have hsl:(L179 (root1:ℝ) (e2:ℝ)).slope (x₁:ℝ) (x₂:ℝ) (y₁:ℝ) (y₂:ℝ) =
       (((ratCurve root1 e2).slope x₁ x₂ y₁ y₂:ℚ):ℝ):=by
      by_cases hx:x₁=x₂
      ·
       have hy:y₁≠(ratCurve root1 e2).negY x₂ y₂:=fun h=>hxy ⟨hx,h⟩
       have hy':(y₁:ℝ)≠(L179 (root1:ℝ) (e2:ℝ)).negY (x₂:ℝ) (y₂:ℝ):=fun h=>hxy' ⟨by rw [hx],h⟩
       rw [slope_of_Y_ne hx hy,
         slope_of_Y_ne (congrArg _ hx) hy',L152,L152]
       simp only [L179,zero_mul,sub_zero];push_cast;rfl
      ·
       have hx':(x₁:ℝ)≠(x₂:ℝ):=fun h=>hx (Rat.cast_injective h)
       rw [slope_of_X_ne hx,slope_of_X_ne hx']
       push_cast;rfl
     simp only [Point.some.injEq]
     refine ⟨?_,?_⟩
     · rw [hsl];simp only [addX,L179,zero_mul,add_zero];push_cast;ring
     ·
      rw [hsl,addY,addY,L152,L152]
      simp only [negAddY,addX,L179,zero_mul,add_zero]
      push_cast;ring }
  have htoR_inj:Injective toR:=by
   rintro (_ | ⟨x₁,y₁,_⟩) (_ | ⟨x₂,y₂,_⟩) h
   · rfl
   · simp [toR] at h
   · simp [toR] at h
   ·
    simp only [toR,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
    exact (Point.some.injEq ..).mpr ⟨Rat.cast_injective h.1,Rat.cast_injective h.2⟩
  have hscale_pos:∀ (a b:ℝ),0 < a→a < b →
    ∃ (lam:ℝ) (ψ:(L179 a b).Point →+ (L179 lam 1).Point),
     0 < lam∧lam < 1∧Injective ψ ∧
     ∀ R:(L179 a b).Point,match R with
      | 0=>ψ R=0
      | .some x y h=>∃ x' y' h',ψ R=.some x' y' h'∧L170 a b x 1=L170 lam 1 x' 1:=by
   intro a b ha hab
   have hb:0 < b:=lt_trans ha hab
   set u:ℝ:=(Real.sqrt b)⁻¹
   have hu:u≠0:=inv_ne_zero (sqrt_pos.mpr hb).ne'
   have hu2:u^2=b⁻¹:=by dsimp [u];rw [inv_pow,sq_sqrt hb.le]
   have hlam_eq:u^2*a=a/b:=by rw [hu2,div_eq_inv_mul]
   have h1_eq:u^2*b=1:=by rw [hu2,inv_mul_cancel₀ hb.ne']
   let ψ0:=L151 (F:=ℝ) ha.ne' hb.ne' hab.ne hu
   have hswap_eq:L179 (u^2*a) (u^2*b)=L179 (a/b) 1:=by rw [hlam_eq,h1_eq]
   let eψ:=L111 hswap_eq
   refine ⟨a/b,eψ.toAddMonoidHom.comp ψ0,div_pos ha hb,(div_lt_one hb).mpr hab,
    eψ.injective.comp (L50 ha.ne' hb.ne' hab.ne hu),fun R=>?_⟩
   cases R with
   | zero=>simp [ψ0,L151,eψ,L60]
   | some x y h =>
    have hlamR:=L63 ha.ne' hb.ne' hab.ne hu one_ne_zero (X:=x) (Z:=1)
    have hcast:eψ (ψ0 (.some x y h))=.some (u^2*x) (u^3*y) _ :=
     L62 hswap_eq _
    refine ⟨u^2*x,u^3*y,_,hcast,?_⟩
    rw [← hlamR,hlam_eq,h1_eq]
  have hswap_iso:∀ a b:ℝ,L179 a b=L179 b a:=fun a b=>by
   simp only [L179,add_comm,mul_comm]
  have hshift_inj:∀ {a b:ℝ} (ha:a≠0) (hb:b≠0) (hab:a≠b),
    Injective (L148 ha hb hab):=by
   intro a b ha hb hab
   rintro (_ | ⟨x₁,y₁,_⟩) (_ | ⟨x₂,y₂,_⟩) h
   · rfl
   · simp [L148] at h
   · simp [L148] at h
   ·
    simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
    exact (Point.some.injEq ..).mpr ⟨sub_left_inj.mp h.1,h.2⟩
  have hmin_case:∃ (a b:ℝ) (θ:(L179 (root1:ℝ) (e2:ℝ)).Point →+ (L179 a b).Point),
    0 < a∧a < b∧Injective θ ∧
    ∀ R:(L179 (root1:ℝ) (e2:ℝ)).Point,match R with
     | 0=>θ R=0
     | .some x y h=>∃ x' y' h',θ R=.some x' y' h'∧L170 (root1:ℝ) (e2:ℝ) x 1=L170 a b x' 1:=by
   by_cases h01:(0:ℝ) < (root1:ℝ)∧(0:ℝ) < (e2:ℝ)
   ·
    rcases lt_or_gt_of_ne h12r with hlt | hgt
    ·
     exact ⟨root1,e2,AddMonoidHom.id _,h01.1,hlt,injective_id,fun R=>by
      cases R with | zero=>rfl | some x y h=>exact ⟨x,y,h,rfl,rfl⟩⟩
    let e:=L111 (hswap_iso (root1:ℝ) (e2:ℝ))
    refine ⟨e2,root1,e.toAddMonoidHom,h01.2,hgt,e.injective,fun R=>?_⟩
    cases R with
    | zero=>exact L60 _
    | some x y h =>
     exact ⟨x,y,_,L62 (hswap_iso (root1:ℝ) (e2:ℝ)) h,
      (L131 root1 e2 x 1).symm⟩
   by_cases he1min:(root1:ℝ) < 0∧(root1:ℝ) < (e2:ℝ)
   ·
    let sh:=L148 h1r h2r h12r
    have ha:0 < -(root1:ℝ):=by linarith
    have hb:0 < (e2:ℝ)-(root1:ℝ):=by linarith
    rcases lt_or_gt_of_ne (show -(root1:ℝ)≠(e2:ℝ)-(root1:ℝ) from fun h=>h2r (by linarith)) with hlt | hgt
    ·
     refine ⟨-root1,e2-root1,sh,ha,hlt,hshift_inj h1r h2r h12r,fun R=>?_⟩
     cases R with
     | zero=>rfl
     | some x y h =>
      exact ⟨x-root1,y,_,rfl,by simpa using (L119 h1r h2r h12r one_ne_zero (X:=x) (Z:=1)).symm⟩
    let e:=L111 (hswap_iso (-(root1:ℝ)) ((e2:ℝ)-(root1:ℝ)))
    refine ⟨e2-root1,-root1,e.toAddMonoidHom.comp sh,hb,hgt,e.injective.comp (hshift_inj h1r h2r h12r),fun R=>?_⟩
    cases R with
    | zero=>simp [sh,L148,e,L60]
    | some x y h =>
     refine ⟨x-root1,y,_,L62 (hswap_iso (-(root1:ℝ)) ((e2:ℝ)-(root1:ℝ))) _,?_⟩
     rw [← L131 ((e2:ℝ)-(root1:ℝ)) (-(root1:ℝ)) (x-root1) 1]
     simpa using (L119 h1r h2r h12r one_ne_zero (X:=x) (Z:=1)).symm
   have he2min:(e2:ℝ) < 0∧(e2:ℝ) < (root1:ℝ):=by
    rcases lt_or_gt_of_ne h1r with h1n | h1p <;> rcases lt_or_gt_of_ne h2r with h2n | h2p <;>
     rcases lt_or_gt_of_ne h12r with h12 | h21
    · exact absurd ⟨h1n,h12⟩ he1min
    · exact ⟨h2n,h21⟩
    · exact absurd ⟨h1n,h12⟩ he1min
    · linarith
    · linarith
    · exact ⟨h2n,h21⟩
    · exact absurd ⟨h1p,h2p⟩ h01
    · exact absurd ⟨h1p,h2p⟩ h01
   let e0:=L111 (hswap_iso (root1:ℝ) (e2:ℝ))
   let sh:=(L148 h2r h1r h12r.symm).comp e0.toAddMonoidHom
   have ha:0 < -(e2:ℝ):=by linarith
   have hb:0 < (root1:ℝ)-(e2:ℝ):=by linarith
   rcases lt_or_gt_of_ne (show -(e2:ℝ)≠(root1:ℝ)-(e2:ℝ) from fun h=>h1r (by linarith)) with hlt | hgt
   ·
    refine ⟨-e2,root1-e2,sh,ha,hlt,(hshift_inj h2r h1r h12r.symm).comp e0.injective,fun R=>?_⟩
    cases R with
    | zero =>
     change L148 h2r h1r h12r.symm (e0 0)=0
     rw [L60];rfl
    | some x y h =>
     have hns':(L179 (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ))).Nonsingular (x-e2) y:=by
      rw [L39 ha.ne' hb.ne' hlt.ne]
      have heq:=(L39 h1r h2r h12r x y).mp h
      linear_combination heq
     refine ⟨x-e2,y,hns',?_,?_⟩
     ·
      change L148 h2r h1r h12r.symm (e0 (.some x y h))=_
      rw [L62 (hswap_iso (root1:ℝ) (e2:ℝ)) h];rfl
     ·
      rw [L131 (e2:ℝ) (root1:ℝ) x 1]
      simpa using (L119 h2r h1r h12r.symm one_ne_zero (X:=x) (Z:=1)).symm
   let e1:=L111 (hswap_iso (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ)))
   refine ⟨root1-e2,-e2,e1.toAddMonoidHom.comp sh,hb,hgt,
    e1.injective.comp ((hshift_inj h2r h1r h12r.symm).comp e0.injective),fun R=>?_⟩
   cases R with
   | zero =>
    change e1 (L148 h2r h1r h12r.symm (e0 0))=0
    rw [L60];exact L60 _
   | some x y h =>
    have hns':(L179 ((root1:ℝ)-(e2:ℝ)) (-(e2:ℝ))).Nonsingular (x-e2) y:=by
     rw [L39 hb.ne' ha.ne' hgt.ne]
     have heq:=(L39 h1r h2r h12r x y).mp h
     linear_combination heq
    refine ⟨x-e2,y,hns',?_,?_⟩
    ·
     change e1 (L148 h2r h1r h12r.symm (e0 (.some x y h)))=_
     rw [L62 (hswap_iso (root1:ℝ) (e2:ℝ)) h]
     exact L62 (hswap_iso (-(e2:ℝ)) ((root1:ℝ)-(e2:ℝ))) _
    ·
     rw [← L131 ((root1:ℝ)-(e2:ℝ)) (-(e2:ℝ)) (x-e2) 1,
       L131 (e2:ℝ) (root1:ℝ) x 1]
     simpa using (L119 h2r h1r h12r.symm one_ne_zero (X:=x) (Z:=1)).symm
  obtain ⟨a,b,θ,ha,hab,hθ_inj,hθ_lam⟩:=hmin_case
  obtain ⟨lam,ψ,hlam0,hlam1,hψ_inj,hψ_lam⟩:=hscale_pos a b ha hab
  refine ⟨lam,ψ.comp (θ.comp toR),hlam0,hlam1,hψ_inj.comp (hθ_inj.comp htoR_inj),fun P=>?_⟩
  cases P with
  | zero =>
   change match ψ (θ (toR 0)) with | 0=>(0:(RatPoint root1 e2))=0 | .some x _ _=>_
   rw [map_zero,map_zero,map_zero]
  | some x y hP =>
   obtain ⟨x1,y1,h1',hθeq,hlam1'⟩:=hθ_lam (toR (.some x y hP))
   obtain ⟨x2,y2,h2',hψeq,hlam2'⟩:=hψ_lam (.some x1 y1 h1')
   have hφeq:(ψ.comp (θ.comp toR)) (.some x y hP)=.some x2 y2 h2':=by
    simp only [AddMonoidHom.comp_apply,hθeq,hψeq]
   rw [hφeq]
   dsimp only [L174]
   exact hlam1'.trans hlam2'
 obtain ⟨lam,φ,hlam0,hlam1,hφ_inj,hφ_lam⟩:=hleg
 obtain ⟨b10,hb10⟩:=L17 hlam0 hlam1
 have hT0_ns:(L179 lam 1).Nonsingular 0 0:=by
  rw [L39 hlam0.ne' one_ne_zero hlam1.ne];ring
 let T0:(L179 lam 1).Point:=.some 0 0 hT0_ns
 have hoval_shift:∀ (x y:ℝ) (h:(L179 lam 1).Nonsingular x y),
   x < 1→x≠0→∃ x' y' h',(Point.some x y h)+T0=.some x' y' h'∧1 ≤ x':=by
  intro x y h hx1 hx0
  have heq:=(L39 hlam0.ne' one_ne_zero hlam1.ne x y).mp h
  have hx_le_lam:0 < x∧x ≤ lam:=by
   have hy0:0 ≤ x*(x-lam)*(x-1):=by rw [← heq];exact sq_nonneg y
   constructor
   ·
    by_contra hle;push Not at hle
    have hlt:x < 0:=lt_of_le_of_ne hle hx0
    nlinarith [mul_pos_of_neg_of_neg (show x-lam < 0 by linarith) (show x-1 < 0 by linarith)]
   ·
    by_contra hgt;push Not at hgt
    nlinarith [mul_pos (show 0 < x by linarith) (show 0 < x-lam by linarith)]
  have hne:¬ (x=0∧y=(L179 lam 1).negY 0 0):=fun h'=>hx0 h'.1
  refine ⟨(L179 lam 1).addX x 0 ((L179 lam 1).slope x 0 y 0),_,_,
   Point.add_some hne,?_⟩
  rw [slope_of_X_ne hx0,addX,L179]
  have hx':((y-0)/(x-0))^2+0*((y-0)/(x-0)) - -(lam+1)-x-0=lam/x:=by
   simp only [sub_zero,zero_mul,add_zero,sub_neg_eq_add]
   field_simp [hx0];linear_combination heq
  rw [hx',one_le_div hx_le_lam.1];exact hx_le_lam.2
 let bucketLeg:(L179 lam 1).Point→Fin 42:=fun R =>
  match R with
  | 0=>⟨0,by decide⟩
  | .some x y h =>
    if hx1:1 ≤ x then
     if 0 ≤ y then ⟨2+(b10 (x-1)).1,by omega⟩
     else ⟨12+(b10 (x-1)).1,by omega⟩
    else if hx0:x=0 then ⟨1,by decide⟩
    else
     match R+T0 with
     | 0=>⟨1,by decide⟩
     | .some x' y' _ =>
       if 0 ≤ y' then ⟨22+(b10 (x'-1)).1,by omega⟩
       else ⟨32+(b10 (x'-1)).1,by omega⟩
 refine ⟨fun P=>bucketLeg (φ P),fun P Q hPQ hb=>?_⟩
 have hE0_pair:∀ (x₁ y₁ x₂ y₂:ℝ) (h₁':(L179 lam 1).Nonsingular x₁ y₁) (h₂':(L179 lam 1).Nonsingular x₂ y₂),
   1 ≤ x₁→1 ≤ x₂→0 ≤ y₁→0 ≤ y₂→b10 (x₁-1)=b10 (x₂-1) →
   (Point.some x₁ y₁ h₁')≠.some x₂ y₂ h₂' →
   match (Point.some x₁ y₁ h₁')-(.some x₂ y₂ h₂') with
   | 0=>False
   | .some xd _ _=>0 ≤ L170 lam 1 xd 1:=by
  intro x₁ y₁ x₂ y₂ h₁' h₂' hx1 hx2 hy1 hy2 hb10_eq hneR
  have hxne:x₁≠x₂:=by
   intro hxeq;apply hneR
   have he1:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₁ y₁).mp h₁'
   have he2:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₂ y₂).mp h₂'
   have hyeq:y₁=y₂:=by
    rw [hxeq] at he1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he1.trans he2.symm) with h | h <;> linarith
   exact (Point.some.injEq ..).mpr ⟨hxeq,hyeq⟩
  have hne_sub:¬ (x₁=x₂∧y₁=(L179 lam 1).negY x₂ ((L179 lam 1).negY x₂ y₂)):=fun h=>hxne h.1
  rw [sub_eq_add_neg,Point.neg_some,Point.add_some hne_sub]
  dsimp only
  rw [slope_of_X_ne hxne,addX,L152,L179]
  have hx_simp:((y₁ - -y₂)/(x₁-x₂))^2+0*((y₁ - -y₂)/(x₁-x₂)) - -(lam+1)-x₁-x₂ =
    ((y₁+y₂)/((x₂-1)-(x₁-1)))^2+(1+lam)-(1+(x₁-1))-(1+(x₂-1)):=by
   have:((y₁ - -y₂)/(x₁-x₂))^2=((y₁+y₂)/((x₂-1)-(x₁-1)))^2:=by
    rw [div_pow,div_pow];congr 1 <;> ring
   rw [this];ring
  have heq1:y₁^2=(1+(x₁-1))*((x₁-1)+(1-lam))*(x₁-1):=by
   have:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₁ y₁).mp h₁';linarith [show (1+(x₁-1))*((x₁-1)+(1-lam))*(x₁-1)=x₁*(x₁-lam)*(x₁-1) by ring]
  have heq2:y₂^2=(1+(x₂-1))*((x₂-1)+(1-lam))*(x₂-1):=by
   have:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₂ y₂).mp h₂';linarith [show (1+(x₂-1))*((x₂-1)+(1-lam))*(x₂-1)=x₂*(x₂-lam)*(x₂-1) by ring]
  rw [hx_simp]
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact hb10 (x₁-1) (x₂-1) y₁ y₂ (by linarith) (by linarith) hy1 hy2 heq1 heq2 hb10_eq
  have hsym:((y₁+y₂)/((x₂-1)-(x₁-1)))^2+(1+lam)-(1+(x₁-1))-(1+(x₂-1)) =
    ((y₂+y₁)/((x₁-1)-(x₂-1)))^2+(1+lam)-(1+(x₂-1))-(1+(x₁-1)):=by
   have:((y₁+y₂)/((x₂-1)-(x₁-1)))^2=((y₂+y₁)/((x₁-1)-(x₂-1)))^2:=by
    rw [div_pow,div_pow];congr 1 <;> ring
   rw [this];ring
  rw [hsym]
  exact hb10 (x₂-1) (x₁-1) y₂ y₁ (by linarith) (by linarith) hy2 hy1 heq2 heq1 hb10_eq.symm
 have hPQ':φ P≠φ Q:=fun h=>hPQ (hφ_inj h)
 have hsub_ne:φ (P-Q)≠0:=by rw [map_sub];exact snz hPQ'
 have hlamPQ:=hφ_lam (P-Q)
 cases hD:φ (P-Q) with
 | zero=>exact (hsub_ne hD).elim
 | some xd yd hDd =>
  rw [hD] at hlamPQ
  rw [hlamPQ]
  have hDsub:φ P - φ Q=.some xd yd hDd:=by rw [← map_sub,hD]
  have hval:(bucketLeg (φ P)).1=(bucketLeg (φ Q)).1:=congrArg Fin.val hb
  have hbk_zero:(bucketLeg .zero).1=0:=rfl
  have hbk_pos:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ x→0 ≤ y →
    (bucketLeg (.some x y h)).1=2+(b10 (x-1)).1:=fun h hx hy=>by
   dsimp only [bucketLeg];rw [dif_pos hx,if_pos hy]
  have hbk_neg:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ x→¬ 0 ≤ y →
    (bucketLeg (.some x y h)).1=12+(b10 (x-1)).1:=fun h hx hy=>by
   dsimp only [bucketLeg];rw [dif_pos hx,if_neg hy]
  have hbk_T0:∀ {x y} (h:(L179 lam 1).Nonsingular x y),¬ 1 ≤ x→x=0 →
    (bucketLeg (.some x y h)).1=1:=fun h hx1 hx0=>by
   dsimp only [bucketLeg];rw [dif_neg hx1,dif_pos hx0]
  have hbk_oval:∀ {x y x' y'} (h:(L179 lam 1).Nonsingular x y) (h':(L179 lam 1).Nonsingular x' y'),
    ¬ 1 ≤ x→x≠0→Point.some x y h+T0=.some x' y' h' →
    (bucketLeg (.some x y h)).1=if 0 ≤ y' then 22+(b10 (x'-1)).1 else 32+(b10 (x'-1)).1:=by
   intro x y x' y' h h' hx1 hx0 heq
   dsimp only [bucketLeg];rw [dif_neg hx1,dif_neg hx0,heq]
   by_cases hy':0 ≤ y'
   · simp only [if_pos hy']
   · simp only [if_neg hy']
  have hbk_some_pos:∀ {x y} (h:(L179 lam 1).Nonsingular x y),1 ≤ (bucketLeg (.some x y h)).1:=by
   intro x y h
   by_cases hx1:1 ≤ x
   ·
    by_cases hy:0 ≤ y
    · rw [hbk_pos h hx1 hy];omega
    · rw [hbk_neg h hx1 hy];omega
   by_cases hx0:x=0
   · rw [hbk_T0 h hx1 hx0]
   ·
    obtain ⟨x',y',h',heq',_⟩:=hoval_shift x y h (not_le.mp hx1) hx0
    rw [hbk_oval h h' hx1 hx0 heq'];split_ifs <;> omega
  cases hFP:φ P with
  | zero =>
   cases hFQ:φ Q with
   | zero=>exact (hPQ' (hFP.trans hFQ.symm)).elim
   | some x₂ y₂ h₂' =>
    rw [hFP,hFQ,hbk_zero] at hval
    linarith [hbk_some_pos h₂']
  | some x₁ y₁ h₁' =>
   cases hFQ:φ Q with
   | zero =>
    rw [hFP,hFQ,hbk_zero] at hval
    linarith [hbk_some_pos h₁']
   | some x₂ y₂ h₂' =>
    rw [hFP,hFQ] at hval hDsub hPQ'
    have huse_neg:∀ (a₁ b1 a₂ b2:ℝ) (ha1:(L179 lam 1).Nonsingular a₁ b1) (ha2:(L179 lam 1).Nonsingular a₂ b2),
      1 ≤ a₁→1 ≤ a₂→b1 < 0→b2 < 0→b10 (a₁-1)=b10 (a₂-1) →
      Point.some a₁ b1 ha1 - .some a₂ b2 ha2=.some xd yd hDd →
      0 ≤ L170 lam 1 xd 1:=by
     intro a₁ b1 a₂ b2 ha1 ha2 h1ge h2ge hb1 hb2 hbe hsub_eq
     have hns1:(L179 lam 1).Nonsingular a₁ (-b1):=by
      rw [L39 hlam0.ne' one_ne_zero hlam1.ne,neg_sq]
      exact (L39 hlam0.ne' one_ne_zero hlam1.ne a₁ b1).mp ha1
     have hns2:(L179 lam 1).Nonsingular a₂ (-b2):=by
      rw [L39 hlam0.ne' one_ne_zero hlam1.ne,neg_sq]
      exact (L39 hlam0.ne' one_ne_zero hlam1.ne a₂ b2).mp ha2
     have hneg1:-(Point.some a₁ b1 ha1)=.some a₁ (-b1) hns1:=by
      rw [Point.neg_some];simp only [L152]
     have hneg2:-(Point.some a₂ b2 ha2)=.some a₂ (-b2) hns2:=by
      rw [Point.neg_some];simp only [L152]
     have hsub_neg:(Point.some a₁ (-b1) hns1)-(.some a₂ (-b2) hns2) =
       -(Point.some xd yd hDd):=by
      rw [← hneg1,← hneg2,← hsub_eq];abel
     have hne':(Point.some a₁ (-b1) hns1)≠.some a₂ (-b2) hns2:=by
      intro h;rw [h,sub_self] at hsub_neg
      have:(Point.some xd yd hDd)=0:=neg_eq_zero.mp hsub_neg.symm
      exact absurd this (by simp)
     have hres:=hE0_pair a₁ (-b1) a₂ (-b2) hns1 hns2 h1ge h2ge (by linarith) (by linarith) hbe hne'
     rw [hsub_neg,Point.neg_some] at hres
     exact hres
    by_cases hx1:1 ≤ x₁ <;> by_cases hx2:1 ≤ x₂
    ·
     have hb1lt:=(b10 (x₁-1)).2
     have hb2lt:=(b10 (x₂-1)).2
     by_cases hy1:0 ≤ y₁ <;> by_cases hy2:0 ≤ y₂
     ·
      rw [hbk_pos h₁' hx1 hy1,hbk_pos h₂' hx2 hy2] at hval
      have hb10':b10 (x₁-1)=b10 (x₂-1):=Fin.ext (by omega)
      have hres:=hE0_pair x₁ y₁ x₂ y₂ h₁' h₂' hx1 hx2 hy1 hy2 hb10' hPQ'
      rwa [hDsub] at hres
     · rw [hbk_pos h₁' hx1 hy1,hbk_neg h₂' hx2 hy2] at hval;omega
     · rw [hbk_neg h₁' hx1 hy1,hbk_pos h₂' hx2 hy2] at hval;omega
     ·
      rw [hbk_neg h₁' hx1 hy1,hbk_neg h₂' hx2 hy2] at hval
      have hb10':b10 (x₁-1)=b10 (x₂-1):=Fin.ext (by omega)
      exact huse_neg x₁ y₁ x₂ y₂ h₁' h₂' hx1 hx2 (not_le.mp hy1) (not_le.mp hy2) hb10' hDsub
    exfalso
    have h1_range:2 ≤ (bucketLeg (.some x₁ y₁ h₁')).1∧(bucketLeg (.some x₁ y₁ h₁')).1 ≤ 21:=by
     have:=(b10 (x₁-1)).2
     by_cases hy1:0 ≤ y₁
     · rw [hbk_pos h₁' hx1 hy1];omega
     · rw [hbk_neg h₁' hx1 hy1];omega
    by_cases hx20:x₂=0
    · rw [hbk_T0 h₂' hx2 hx20] at hval;omega
    ·
     obtain ⟨x',y',h',heq',_⟩:=hoval_shift x₂ y₂ h₂' (not_le.mp hx2) hx20
     rw [hbk_oval h₂' h' hx2 hx20 heq'] at hval
     split_ifs at hval <;> omega
    exfalso
    have h2_range:2 ≤ (bucketLeg (.some x₂ y₂ h₂')).1∧(bucketLeg (.some x₂ y₂ h₂')).1 ≤ 21:=by
     have:=(b10 (x₂-1)).2
     by_cases hy2:0 ≤ y₂
     · rw [hbk_pos h₂' hx2 hy2];omega
     · rw [hbk_neg h₂' hx2 hy2];omega
    by_cases hx10:x₁=0
    · rw [hbk_T0 h₁' hx1 hx10] at hval;omega
    ·
     obtain ⟨x',y',h',heq',_⟩:=hoval_shift x₁ y₁ h₁' (not_le.mp hx1) hx10
     rw [hbk_oval h₁' h' hx1 hx10 heq'] at hval
     split_ifs at hval <;> omega
    by_cases hx10:x₁=0
    ·
     by_cases hx20:x₂=0
     ·
      exfalso;apply hPQ'
      have he1:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₁ y₁).mp h₁'
      have he2:=(L39 hlam0.ne' one_ne_zero hlam1.ne x₂ y₂).mp h₂'
      rw [hx10] at he1;rw [hx20] at he2
      have hy10:y₁=0:=by nlinarith
      have hy20:y₂=0:=by nlinarith
      exact (Point.some.injEq ..).mpr ⟨hx10.trans hx20.symm,hy10.trans hy20.symm⟩
     ·
      exfalso
      obtain ⟨x',y',h',heq',_⟩:=hoval_shift x₂ y₂ h₂' (not_le.mp hx2) hx20
      rw [hbk_T0 h₁' hx1 hx10,hbk_oval h₂' h' hx2 hx20 heq'] at hval
      split_ifs at hval <;> omega
    by_cases hx20:x₂=0
    ·
     exfalso
     obtain ⟨x',y',h',heq',_⟩:=hoval_shift x₁ y₁ h₁' (not_le.mp hx1) hx10
     rw [hbk_oval h₁' h' hx1 hx10 heq',hbk_T0 h₂' hx2 hx20] at hval
     split_ifs at hval <;> omega
    obtain ⟨x₁',y₁',h₁'',heq₁',hx₁'ge⟩:=hoval_shift x₁ y₁ h₁' (not_le.mp hx1) hx10
    obtain ⟨x₂',y₂',h₂'',heq₂',hx₂'ge⟩:=hoval_shift x₂ y₂ h₂' (not_le.mp hx2) hx20
    have hsub_shift:(Point.some x₁' y₁' h₁'') -
      (.some x₂' y₂' h₂'')=.some xd yd hDd:=by
     rw [← heq₁',← heq₂'];abel_nf;exact hDsub
    have hne_shift:(Point.some x₁' y₁' h₁'')≠.some x₂' y₂' h₂'':=by
     intro h;rw [← heq₁',← heq₂'] at h;exact hPQ' (add_right_cancel h)
    rw [hbk_oval h₁' h₁'' hx1 hx10 heq₁',hbk_oval h₂' h₂'' hx2 hx20 heq₂'] at hval
    have hb1lt:=(b10 (x₁'-1)).2
    have hb2lt:=(b10 (x₂'-1)).2
    by_cases hy1':0 ≤ y₁' <;> by_cases hy2':0 ≤ y₂'
    ·
     rw [if_pos hy1',if_pos hy2'] at hval
     have hb10':b10 (x₁'-1)=b10 (x₂'-1):=Fin.ext (by omega)
     have hres:=hE0_pair x₁' y₁' x₂' y₂' h₁'' h₂'' hx₁'ge hx₂'ge hy1' hy2' hb10' hne_shift
     rwa [hsub_shift] at hres
    · rw [if_pos hy1',if_neg hy2'] at hval;omega
    · rw [if_neg hy1',if_pos hy2'] at hval;omega
    ·
     rw [if_neg hy1',if_neg hy2'] at hval
     have hb10':b10 (x₁'-1)=b10 (x₂'-1):=Fin.ext (by omega)
     exact huse_neg x₁' y₁' x₂' y₂' h₁'' h₂'' hx₁'ge hx₂'ge (not_le.mp hy1') (not_le.mp hy2') hb10' hsub_shift
noncomputable def L149 (t:R):R:=t^2-t+1/6
lemma L71 (t:R):L149 (1-t)=L149 t:=by
 dsimp [L149];ring
lemma L56 {c:ℕ} [NeZero c] :
  ∑ r:ZMod c,L149 ((r.val:R)/(c:R))=1/(6*(c:R)):=by
 have hc:0 < c:=NeZero.pos c
 have hc0:(c:R)≠0:=ncnz hc.ne'
 have hbij:∑ r:ZMod c,L149 ((r.val:R)/(c:R)) =
   ∑ k∈Finset.range c,L149 ((k:R)/(c:R)):=by
  refine sum_bij (fun r _=>r.val) (fun r _=>mem_range.mpr (ZMod.val_lt r))
   (fun a _ b _ h=>ZMod.val_injective c h) (fun k hk=>⟨(k:ZMod c),mem_univ _,
    ZMod.val_natCast_of_lt (mem_range.mp hk)⟩) (fun _ _=>rfl)
 rw [hbij]
 have hsum_sq_all:∀ m:ℕ,6*(∑ k∈Finset.range m,((k:R)^2)) =
   (m:R)*((m:R)-1)*(2*(m:R)-1):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw [sum_range_succ,mul_add,ih]
   push_cast;ring
 have hsum_lin_all:∀ m:ℕ,2*(∑ k∈Finset.range m,(k:R)) =
   (m:R)*((m:R)-1):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw [sum_range_succ,mul_add,ih]
   push_cast;ring
 have hsum_sq:∑ k∈Finset.range c,((k:R)^2) =
   (c:R)*((c:R)-1)*(2*(c:R)-1)/6:=by
  linarith [hsum_sq_all c]
 have hsum_lin:∑ k∈Finset.range c,(k:R)=(c:R)*((c:R)-1)/2:=by
  linarith [hsum_lin_all c]
 have hexpand:∑ k∈Finset.range c,L149 ((k:R)/(c:R)) =
   (∑ k∈Finset.range c,(k:R)^2)/(c:R)^2 -
   (∑ k∈Finset.range c,(k:R))/(c:R)+(c:R)/6:=by
  simp only [L149,sum_add_distrib,sum_sub_distrib,div_pow,
   ← Finset.sum_div,sum_const,card_range,nsmul_eq_mul]
  ring
 rw [hexpand,hsum_sq,hsum_lin]
 field_simp [hc0];ring
lemma L90 (c:ℕ) [NeZero c]:(-1:ZMod c).val=c-1:=by
 have hc:0 < c:=NeZero.pos c
 have h:(-1:ZMod c)=((c-1:ℕ):ZMod c):=by
  rw [cast_sub hc,cast_one,ZMod.natCast_self,zero_sub]
 rw [h,ZMod.val_natCast_of_lt (by omega)]
lemma L21 {c:ℕ} [NeZero c] (r:ZMod c) :
  2*L149 ((r.val:R)/(c:R)) -
   L149 (((r+1).val:R)/(c:R)) -
   L149 (((r-1).val:R)/(c:R)) =
  (if r=0 then 2/(c:R) else 0)-2/(c:R)^2:=by
 have hc:0 < c:=NeZero.pos c
 have hc0:(c:R)≠0:=ncnz hc.ne'
 by_cases hc1:c=1
 ·
  subst hc1
  have hr0:r=0:=Subsingleton.elim r 0
  subst hr0
  have h0:(0:ZMod 1).val=0:=Nat.lt_one_iff.mp (ZMod.val_lt _)
  have h1:((0:ZMod 1)+1).val=0:=Nat.lt_one_iff.mp (ZMod.val_lt _)
  have h2:((0:ZMod 1)-1).val=0:=Nat.lt_one_iff.mp (ZMod.val_lt _)
  rw [if_pos rfl,h0,h1,h2]
  norm_num [L149]
 have hc2:2 ≤ c:=by omega
 have:Fact (1 < c):=⟨by omega⟩
 by_cases hr0:r=0
 ·
  subst hr0
  have hv0:((0:ZMod c).val:R)=0:=by simp
  have hv1:(((0:ZMod c)+1).val:R)=1:=by
   rw [zero_add,ZMod.val_one c];simp
  have hvm1:(((0:ZMod c)-1).val:R)=(c:R)-1:=by
   rw [zero_sub,L90 c,cast_sub hc];simp
  rw [if_pos rfl,hv0,hv1,hvm1]
  dsimp [L149];field_simp [hc0];ring
 rw [if_neg hr0]
 have hpos:0 < r.val:=Nat.pos_of_ne_zero (fun h=>hr0 ((ZMod.val_eq_zero r).mp h))
 have hlt:r.val < c:=ZMod.val_lt r
 have hvm1:((r-1).val:R)=(r.val:R)-1:=by
  have h1:r-1=((r.val-1:ℕ):ZMod c):=by
   rw [cast_sub hpos];simp
  rw [h1,ZMod.val_natCast_of_lt (by omega),cast_sub hpos];simp
 by_cases htop:r.val+1=c
 ·
  have hv1:((r+1).val:R)=0:=by
   have h1:r+1=((r.val+1:ℕ):ZMod c):=by simp
   rw [h1,htop,ZMod.natCast_self];simp
  have hrc:(r.val:R)=(c:R)-1:=by
   have:(r.val:R)+1=(c:R):=by exact_mod_cast htop
   linarith
  rw [hv1,hvm1,hrc]
  dsimp [L149];field_simp [hc0];ring
 have hv1:((r+1).val:R)=(r.val:R)+1:=by
  have h1:r+1=((r.val+1:ℕ):ZMod c):=by simp
  rw [h1,ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
 rw [hv1,hvm1]
 dsimp [L149];field_simp [hc0];ring
lemma L34 {c N:ℕ} [NeZero c] (f:Fin N→ZMod c) :
  (N:R)^2/(6*(c:R)^2) ≤
   ∑ i:Fin N,∑ j:Fin N,L149 (((f i-f j).val:R)/(c:R)):=by
 have hc:0 < c:=NeZero.pos c
 have hc0:(c:R)≠0:=ncnz hc.ne'
 have hcpos:(0:R) < (c:R):=cast_pos.mpr hc
 let K:ZMod c→R:=fun r=>L149 ((r.val:R)/(c:R))
 let n:ZMod c→R:=fun k=>((univ.filter fun i:Fin N=>f i=k).card:R)
 let d:ZMod c→R:=fun k=>n k-(N:R)/(c:R)
 have hsum_n:∑ k:ZMod c,n k=(N:R):=by
  have hcard:∑ k:ZMod c,(univ.filter fun i:Fin N=>f i=k).card=N:=by
   have:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ)
    (fun i _=>mem_univ _)
   simpa using this.symm
  dsimp only [n]
  exact_mod_cast hcard
 have hsum_d:∑ k:ZMod c,d k=0:=by
  simp only [d,sum_sub_distrib,hsum_n,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp [hc0];ring
 have hfib:∑ i:Fin N,∑ j:Fin N,K (f i-f j) =
   ∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l):=by
  have h1:∀ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
    ∑ i∈univ.filter (fun i:Fin N=>f i=k),
     ∑ l:ZMod c,n l*K (k-l):=by
   intro k
   rw [sum_const,nsmul_eq_mul,mul_sum]
   apply sum_congr rfl;intro l _;ring
  have h2:∀ (k:ZMod c) (i:Fin N),f i=k →
    ∑ l:ZMod c,n l*K (k-l)=∑ j:Fin N,K (f i-f j):=by
   intro k i hi
   rw [hi]
   trans ∑ l:ZMod c,∑ j∈univ.filter (fun j:Fin N=>f j=l),K (k-l)
   · apply sum_congr rfl;intro l _;rw [sum_const,nsmul_eq_mul]
   trans ∑ l:ZMod c,∑ j∈univ.filter (fun j:Fin N=>f j=l),K (k-f j)
   ·
    apply sum_congr rfl;intro l _
    apply sum_congr rfl;intro j hj
    rw [(mem_filter.mp hj).2]
   · exact sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  calc
   ∑ i:Fin N,∑ j:Fin N,K (f i-f j)
    = ∑ k:ZMod c,∑ i∈univ.filter (fun i:Fin N=>f i=k),∑ j:Fin N,K (f i-f j) :=
     (sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _).symm
   _ = ∑ k:ZMod c,∑ i∈univ.filter (fun i:Fin N=>f i=k),∑ l:ZMod c,n l*K (k-l):=by
     apply sum_congr rfl;intro k _
     apply sum_congr rfl;intro i hi
     exact (h2 k i (mem_filter.mp hi).2).symm
   _ = ∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l):=by
     apply sum_congr rfl;intro k _;exact (h1 k).symm
 have hsumK:∀ a:ZMod c,∑ l:ZMod c,K (a-l)=1/(6*(c:R)):=by
  intro a
  rw [← L56 (c:=c)]
  exact sum_equiv (Equiv.subLeft a) _ _ (fun _=>rfl)
 have hsumK':∀ b:ZMod c,∑ k:ZMod c,K (k-b)=1/(6*(c:R)):=by
  intro b
  rw [← L56 (c:=c)]
  exact sum_equiv (Equiv.subRight b) _ _ (fun _=>rfl)
 have hsplit:∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
   (N:R)^2/(6*(c:R)^2)+∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
  have hnk:∀ k:ZMod c,n k=(N:R)/(c:R)+d k:=fun k=>by dsimp [d];ring
  have hexp:∑ k:ZMod c,∑ l:ZMod c,n k*n l*K (k-l) =
    ((N:R)/(c:R))^2*(∑ k:ZMod c,∑ l:ZMod c,K (k-l)) +
    ((N:R)/(c:R))*(∑ k:ZMod c,d k*(∑ l:ZMod c,K (k-l))) +
    ((N:R)/(c:R))*(∑ l:ZMod c,d l*(∑ k:ZMod c,K (k-l))) +
    ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
   have h1:∀ k l:ZMod c,n k*n l*K (k-l) =
     ((N:R)/(c:R))^2*K (k-l) +
     ((N:R)/(c:R))*(d k*K (k-l)) +
     ((N:R)/(c:R))*(d l*K (k-l)) +
     d k*d l*K (k-l):=fun k l=>by rw [hnk k,hnk l];ring
   simp only [h1,sum_add_distrib]
   have ha:∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))^2*K (k-l) =
     ((N:R)/(c:R))^2*∑ k:ZMod c,∑ l:ZMod c,K (k-l):=by
    rw [mul_sum];apply sum_congr rfl;intro k _;rw [mul_sum]
   have hb:∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))*(d k*K (k-l)) =
     ((N:R)/(c:R))*∑ k:ZMod c,d k*∑ l:ZMod c,K (k-l):=by
    simp only [← mul_sum]
   have hc':∑ k:ZMod c,∑ l:ZMod c,((N:R)/(c:R))*(d l*K (k-l)) =
     ((N:R)/(c:R))*∑ l:ZMod c,d l*∑ k:ZMod c,K (k-l):=by
    rw [sum_comm];simp only [← mul_sum]
   rw [ha,hb,hc']
  rw [hexp]
  simp only [hsumK,hsumK',sum_const,card_univ,ZMod.card,nsmul_eq_mul,
   ← sum_mul,hsum_d,zero_mul,mul_zero,add_zero]
  field_simp [hc0]
 let T:ZMod c→R:=fun k=>∑ t∈Finset.range (k.val+1),d (t:ZMod c)
 have hd_eq:∀ k:ZMod c,d k=T k-T (k-1):=by
  intro k
  by_cases hk0:k=0
  ·
   subst hk0
   have hT0:T 0=d 0:=by dsimp [T];simp
   have hTm1:T (0-1)=0:=by
    dsimp [T]
    rw [zero_sub,L90 c,Nat.sub_add_cancel hc]
    have hbij:∑ t∈Finset.range c,d (t:ZMod c)=∑ x:ZMod c,d x:=by
     symm
     refine sum_bij (fun r _=>r.val) (fun r _=>mem_range.mpr (ZMod.val_lt r))
      (fun a _ b _ h=>ZMod.val_injective c h) (fun m hm=>⟨(m:ZMod c),mem_univ _,
       ZMod.val_natCast_of_lt (mem_range.mp hm)⟩) (fun r _=>by simp)
    rw [hbij,hsum_d]
   rw [hT0,hTm1,sub_zero]
  have hpos:0 < k.val:=Nat.pos_of_ne_zero (fun h=>hk0 ((ZMod.val_eq_zero k).mp h))
  have hkm1:(k-1).val+1=k.val:=by
   have h1:k-1=((k.val-1:ℕ):ZMod c):=by rw [cast_sub hpos];simp
   rw [h1,ZMod.val_natCast_of_lt (by have:=ZMod.val_lt k;omega)]
   omega
  dsimp [T]
  rw [hkm1,sum_range_succ,ZMod.natCast_zmod_val];ring
 have hsbp:∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l) =
   ∑ k:ZMod c,∑ l:ZMod c,T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
  have hshift:∀ (g:ZMod c→R),∑ k:ZMod c,g (k-1)=∑ k:ZMod c,g k:=fun g =>
   sum_equiv (Equiv.subRight (1:ZMod c)) _ _ (fun _=>rfl)
  have hstep1:∀ l:ZMod c,∑ k:ZMod c,(T k-T (k-1))*K (k-l) =
    ∑ k:ZMod c,T k*(K (k-l)-K (k-l+1)):=by
   intro l
   simp only [sub_mul,sum_sub_distrib]
   have h1:∑ k:ZMod c,T (k-1)*K (k-l)=∑ k:ZMod c,T k*K (k-l+1):=by
    rw [← hshift (fun k=>T k*K (k-l+1))]
    apply sum_congr rfl;intro k _;congr 2;abel
   rw [h1,← sum_sub_distrib]
   apply sum_congr rfl;intro k _;ring
  have hstep2:∀ k:ZMod c,∑ l:ZMod c,(T l-T (l-1))*(K (k-l)-K (k-l+1)) =
    ∑ l:ZMod c,T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
   intro k
   simp only [sub_mul,sum_sub_distrib]
   have h1:∑ l:ZMod c,T (l-1)*(K (k-l)-K (k-l+1)) =
     ∑ l:ZMod c,T l*(K (k-l-1)-K (k-l)):=by
    rw [← hshift (fun l=>T l*(K (k-l-1)-K (k-l)))]
    apply sum_congr rfl;intro l _
    have ha:k-(l-1)-1=k-l:=by abel
    have hb:k-(l-1)=k-l+1:=by abel
    rw [ha,hb]
   rw [h1,← sum_sub_distrib]
   apply sum_congr rfl;intro l _;ring
  calc
   ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l)
    = ∑ l:ZMod c,d l*∑ k:ZMod c,(T k-T (k-1))*K (k-l):=by
     rw [sum_comm];apply sum_congr rfl;intro l _
     rw [mul_sum];apply sum_congr rfl;intro k _;rw [hd_eq k];ring
   _ = ∑ l:ZMod c,d l*∑ k:ZMod c,T k*(K (k-l)-K (k-l+1)):=by
     apply sum_congr rfl;intro l _;rw [hstep1 l]
   _ = ∑ k:ZMod c,T k*∑ l:ZMod c,(T l-T (l-1))*(K (k-l)-K (k-l+1)):=by
     simp only [mul_sum];rw [sum_comm]
     apply sum_congr rfl;intro k _
     apply sum_congr rfl;intro l _;rw [hd_eq l];ring
   _ = ∑ k:ZMod c,T k*∑ l:ZMod c,T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
     apply sum_congr rfl;intro k _;rw [hstep2 k]
   _ = ∑ k:ZMod c,∑ l:ZMod c,T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)):=by
     apply sum_congr rfl;intro k _;rw [mul_sum]
     apply sum_congr rfl;intro l _;ring
 have hnonneg:0 ≤ ∑ k:ZMod c,∑ l:ZMod c,d k*d l*K (k-l):=by
  rw [hsbp]
  have hlap:∀ k l:ZMod c,
    T k*T l*(2*K (k-l)-K (k-l+1)-K (k-l-1)) =
    (if k=l then (2/(c:R))*T k^2 else 0)-(2/(c:R)^2)*(T k*T l):=by
   intro k l
   have h1:=L21 (c:=c) (k-l)
   dsimp only [K]
   rw [h1]
   by_cases hkl:k=l
   · subst hkl;simp only [sub_self,↓reduceIte];ring
   ·
    have hne:k-l≠0:=snz hkl
    simp only [if_neg hne,if_neg hkl];ring
  simp only [hlap,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,↓reduceIte]
  have hsq_sum:∑ k:ZMod c,∑ l:ZMod c,(2/(c:R)^2)*(T k*T l) =
    (2/(c:R)^2)*(∑ k:ZMod c,T k)^2:=by
   rw [sq (∑ k:ZMod c,T k),sum_mul,mul_sum]
   apply sum_congr rfl;intro k _
   rw [mul_sum,mul_sum]
  rw [hsq_sum]
  set Tbar:R:=(∑ k:ZMod c,T k)/(c:R)
  have hvar:(2/(c:R))*∑ k:ZMod c,(T k-Tbar)^2 =
    (∑ k:ZMod c,(2/(c:R))*T k^2)-(2/(c:R)^2)*(∑ k:ZMod c,T k)^2:=by
   have hexp:∑ k:ZMod c,(T k-Tbar)^2 =
     (∑ k:ZMod c,T k^2)-2*Tbar*(∑ k:ZMod c,T k)+(c:R)*Tbar^2:=by
    have:∀ k:ZMod c,(T k-Tbar)^2=T k^2-2*Tbar*T k+Tbar^2:=fun k=>by ring
    simp only [this,sum_add_distrib,sum_sub_distrib,← mul_sum,
     sum_const,card_univ,ZMod.card,nsmul_eq_mul]
   rw [hexp,← mul_sum]
   dsimp [Tbar];field_simp [hc0];ring
  rw [← hvar]
  exact mul_nonneg (by positivity) (sum_nonneg fun k _=>sq_nonneg _)
 change (N:R)^2/(6*(c:R)^2) ≤ ∑ i:Fin N,∑ j:Fin N,K (f i-f j)
 rw [hfib,hsplit]
 linarith
lemma L112 (e1 e2:Z):L163 e2 e1=L163 e1 e2:=by
 dsimp [L163];ring
lemma L101 (e1 e2:Z):L163 (-e1) (e2-e1)=L163 e1 e2:=by
 dsimp [L163];ring
lemma L135 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ) :
  L169 e2 e1 p X Z=L169 e1 e2 p X Z:=by
 dsimp only [L169]
 have hiter:∀ n:ℕ,L168 e2 e1 n (X,Z)=L168 e1 e2 n (X,Z) :=
  fun n=>L132 e1 e2 (X,Z) n
 simp only [hiter,L112]
lemma L42 (a b c:Z):Int.gcd (a-c*b) b=Int.gcd a b:=by
 apply Nat.dvd_antisymm
 ·
  refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
  have h1:=Int.gcd_dvd_left (a-c*b) b
  have h2:=Int.gcd_dvd_right (a-c*b) b
  have h3:(Int.gcd (a-c*b) b:Z)∣(a-c*b)+c*b :=
   dvd_add h1 (dvd_mul_r h2 c)
  simpa using h3
 ·
  refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
  have h1:=Int.gcd_dvd_left a b
  have h2:=Int.gcd_dvd_right a b
  exact dvd_sub h1 (dvd_mul_r h2 c)
lemma L126 (e1 e2:ℤ) (p:ℕ) (X Z:ℤ) :
  L169 (-e1) (e2-e1) p (X-e1*Z) Z=L169 e1 e2 p X Z:=by
 dsimp only [L169]
 have hgcd:∀ n:ℕ,
   Int.gcd (L168 (-e1) (e2-e1) n (X-e1*Z,Z)).1
       (L168 (-e1) (e2-e1) n (X-e1*Z,Z)).2 =
   Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2:=by
  intro n
  rw [L124]
  exact L42 _ _ _
 simp only [hgcd,L101]
lemma L127 {F:Type*} [Field F] (a b:F):L179 a b=L179 b a:=by
 simp only [L179,add_comm,mul_comm]
lemma L164 {e1 e2:Z} (p:ℕ) (P:(RatPoint e1 e2)) :
  lamP e2 e1 p (L111 (L127 (e1:Q) (e2:Q)) P)=lamP e1 e2 p P:=by
 cases P with
 | zero =>
  change lamP e2 e1 p (L111 _ 0)=lamP e1 e2 p 0
  rw [L60];rfl
 | some x y h =>
  rw [L62]
  exact L135 e1 e2 p x.num (x.den:Z)
lemma L61 (x:Q) (c:Z) :
  (x-(c:Q)).num=x.num-c*(x.den:Z)∧(x-(c:Q)).den=x.den:=by
 have hcop:Nat.Coprime (x.num-c*(x.den:Z)).natAbs x.den:=by
  have h1:Int.gcd (x.num-c*(x.den:Z)) (x.den:Z)=Int.gcd x.num (x.den:Z) :=
   L42 x.num (x.den:Z) c
  have h2:Int.gcd x.num (x.den:Z)=1:=by simpa [Int.gcd] using x.reduced
  rw [h2] at h1
  simpa [Int.gcd,Nat.Coprime] using h1
 have hden0:(x.den:Q)≠0:=ncnz x.den_pos.ne'
 have hq:x-(c:Q)=((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by
  calc
   x-(c:Q)=(x.num:Q)/(x.den:Q)-(c:Q):=by rw [num_div_den x]
   _ = ((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by push_cast;field_simp [hden0]
 have hcross:(x-(c:Q)).num*(x.den:Z)=(x.num-c*(x.den:Z))*((x-(c:Q)).den:Z):=by
  have h1:=num_div_den (x-(c:Q))
  have hq1:((x-(c:Q)).num:Q)/((x-(c:Q)).den:Q) =
    ((x.num-c*(x.den:Z):Z):Q)/(x.den:Q):=by rw [h1,hq]
  have hd1:((x-(c:Q)).den:Q)≠0:=ncnz (x-(c:Q)).den_pos.ne'
  have hq2:((x-(c:Q)).num:Q)*(x.den:Q) =
    ((x.num-c*(x.den:Z):Z):Q)*((x-(c:Q)).den:Q):=by
   field_simp [hd1,hden0] at hq1;linarith
  exact_mod_cast hq2
 have hden:(x-(c:Q)).den=x.den:=by
  have habs:(x-(c:Q)).num.natAbs*x.den=(x.num-c*(x.den:Z)).natAbs*(x-(c:Q)).den:=by
   have:=congrArg natAbs hcross
   simpa only [natAbs_mul,natAbs_natCast] using this
  have h1':(x-(c:Q)).den∣(x-(c:Q)).num.natAbs*x.den :=
   ⟨(x.num-c*(x.den:Z)).natAbs,by linarith⟩
  have h2':x.den∣(x.num-c*(x.den:Z)).natAbs*(x-(c:Q)).den :=
   ⟨(x-(c:Q)).num.natAbs,by linarith⟩
  exact Nat.dvd_antisymm (((x-(c:Q)).reduced.symm).dvd_of_dvd_mul_left h1')
   (hcop.symm.dvd_of_dvd_mul_left h2')
 have hnum:(x-(c:Q)).num=x.num-c*(x.den:Z):=by
  rw [hden] at hcross
  exact mul_right_cancel₀ (natCast_ne_zero.mpr x.den_pos.ne') hcross
 exact ⟨hnum,hden⟩
lemma L150 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2) (p:ℕ)
  (P:(RatPoint e1 e2)) :
  let h1q:(e1:Q)≠0:=icnz h1
  let h2q:(e2:Q)≠0:=icnz h2
  let h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
  have hcast:L179 (-(e1:Q)) ((e2:Q)-(e1:Q))=L179 ((-e1:Z):Q) ((e2-e1:Z):Q):=by
   push_cast;rfl
  lamP (-e1) (e2-e1) p (L111 hcast (L148 h1q h2q h12q P))=lamP e1 e2 p P:=by
 intro h1q h2q h12q hcast
 cases P with
 | zero =>
  change lamP (-e1) (e2-e1) p (L111 hcast 0)=lamP e1 e2 p 0
  rw [L60];rfl
 | some x y h =>
  change lamP (-e1) (e2-e1) p (L111 hcast (.some (x-(e1:Q)) y _))=_
  rw [L62]
  dsimp only [lamP]
  obtain ⟨hnum,hden⟩:=L61 x e1
  rw [hnum,hden]
  exact L126 e1 e2 p x.num (x.den:Z)
lemma L32 {p:ℕ} [Fact p.Prime] {a b:Z} (hab:a-b≠0) (ha:a≠0) (hb:b≠0) :
  min (vN p a.natAbs) (vN p b.natAbs) ≤ vN p (a-b).natAbs:=by
 set k:=min (vN p a.natAbs) (vN p b.natAbs)
 have hda:(p:Z)^k∣a:=by
  have h1:p^k∣a.natAbs:=(dvd_iff_ord (inaz ha)).mpr minLeft
  exact indm (by simpa using h1)
 have hdb:(p:Z)^k∣b:=by
  have h1:p^k∣b.natAbs:=(dvd_iff_ord (inaz hb)).mpr minRight
  exact indm (by simpa using h1)
 have hdab:p^k∣(a-b).natAbs:=by
  have:=dvd_sub hda hdb
  exact_mod_cast indp (by simpa using this)
 exact (dvd_iff_ord (inaz hab)).mp hdab
lemma L55 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2)) :
  ∃ (e₁' e₂':Z) (φ:(RatPoint e1 e2) →+ (RatPoint e₁' e₂')),
   e₁'≠0∧e₂'≠0∧e₁'≠e₂'∧Injective φ ∧
   L163 e₁' e₂'=L163 e1 e2 ∧
   (∀ P,lamP e₁' e₂' p (φ P)=lamP e1 e2 p P) ∧
   vN p e₁'.natAbs=vN p e₂'.natAbs ∧
   vN p e₁'.natAbs ≤ vN p (e₁'-e₂').natAbs ∧
   vN p e₁'.natAbs ≤ 1 ∧
   (p=2→ vN 2 e₁'.natAbs=1→2 ≤ vN 2 (e₁'-e₂').natAbs):=by
 have hp:p.Prime:=Fact.out
 have h1q:(e1:Q)≠0:=icnz h1
 have h2q:(e2:Q)≠0:=icnz h2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hfinish:∀ {a b:Z} (ha:a≠0) (hb:b≠0) (hab:a≠b),
   (¬ ((p:Z)^2∣a∧(p:Z)^2∣b)) →
   vN p a.natAbs=vN p b.natAbs →
   vN p a.natAbs ≤ vN p (a-b).natAbs →
   vN p a.natAbs ≤ 1∧(p=2→ vN 2 a.natAbs=1→2 ≤ vN 2 (a-b).natAbs):=by
  intro a b ha hb hab hsq hv_eq hv_le
  have hv1:vN p a.natAbs ≤ 1:=by
   by_contra hge;push Not at hge
   have hda:(p:Z)^2∣a:=by
    have:=(dvd_iff_ord (inaz ha)).mpr hge
    exact indm (by simpa using this)
   have hdb:(p:Z)^2∣b:=by
    have:=(dvd_iff_ord (inaz hb)).mpr (hv_eq ▸ hge)
    exact indm (by simpa using this)
   exact hsq ⟨hda,hdb⟩
  refine ⟨hv1,fun hp2 hva1=>?_⟩
  subst hp2
  have hvb1:vN 2 b.natAbs=1:=hv_eq.symm.trans hva1
  have hda:(2:Z)∣a:=indm ((dvd_iff_ord (p:=2) (n:=1) (inaz ha)).mpr (by omega))
  have hdb:(2:Z)∣b:=indm ((dvd_iff_ord (p:=2) (n:=1) (inaz hb)).mpr (by omega))
  have hnda:¬ (4:Z)∣a:=fun hd=>by
   have:=(dvd_iff_ord (p:=2) (n:=2) (inaz ha)).mp (indp (show ((2^2:ℕ):Z)∣a by norm_num;exact hd))
   omega
  have hndb:¬ (4:Z)∣b:=fun hd=>by
   have:=(dvd_iff_ord (p:=2) (n:=2) (inaz hb)).mp (indp (show ((2^2:ℕ):Z)∣b by norm_num;exact hd))
   omega
  obtain ⟨a',rfl⟩:=hda;obtain ⟨b',rfl⟩:=hdb
  have ha'_odd:a' % 2≠0:=fun h=>hnda (by obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h;exact ⟨k,by linarith⟩)
  have hb'_odd:b' % 2≠0:=fun h=>hndb (by obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero h;exact ⟨k,by linarith⟩)
  have hd4:((2^2:ℕ):Z)∣2*a'-2*b':=by
   have:(2:Z)∣a'-b':=Int.dvd_of_emod_eq_zero (by omega)
   obtain ⟨k,hk⟩:=this;exact ⟨k,by push_cast;linarith⟩
  exact (dvd_iff_ord (inaz (snz hab))).mp (indp hd4)
 have hshift_inj:∀ {a b:Q} (ha:a≠0) (hb:b≠0) (hab:a≠b),
   Injective (L148 ha hb hab):=by
  intro a b ha hb hab
  rintro (_ | ⟨x1,y1,_⟩) (_ | ⟨x2,y2,_⟩) h
  · rfl
  · simp [L148] at h
  · simp [L148] at h
  ·
   simp only [L148,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Point.some.injEq] at h
   exact (Point.some.injEq ..).mpr ⟨sub_left_inj.mp h.1,h.2⟩
 set v1:=vN p e1.natAbs
 set v2:=vN p e2.natAbs
 set v12:=vN p (e1-e2).natAbs
 by_cases hm12:v1 ≤ v12∧v2 ≤ v12
 ·
  have hv_eq:v1=v2:=by
   apply le_antisymm
   ·
    have h:=L32 (p:=p) (a:=e1) (b:=e1-e2) (by simpa using h2) h1 (snz h12)
    have h':min v1 v12 ≤ v2:=by simpa [v1,v2,v12] using h
    omega
   ·
    have h:=L32 (p:=p) (a:=e2) (b:=e2-e1) (by rw [sub_sub_cancel];exact h1) h2 (snz h12.symm)
    rw [sub_sub_cancel,show (e2-e1).natAbs=(e1-e2).natAbs by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]] at h
    have h':min v2 v12 ≤ v1:=h
    omega
  obtain ⟨hv1,hp2⟩:=hfinish h1 h2 h12 (hsqf p hp) hv_eq hm12.1
  exact ⟨e1,e2,AddMonoidHom.id _,h1,h2,h12,injective_id,rfl,fun _=>rfl,hv_eq,hm12.1,hv1,hp2⟩
 by_cases hm2:v1 ≤ v2∧v12 ≤ v2
 ·
  have hcast:L179 (-(e1:Q)) ((e2:Q)-(e1:Q))=L179 ((-e1:Z):Q) ((e2-e1:Z):Q):=by push_cast;rfl
  let φ:=(L111 hcast).toAddMonoidHom.comp (L148 h1q h2q h12q)
  have ha:-e1≠0:=neg_ne_zero.mpr h1
  have hb:e2-e1≠0:=snz h12.symm
  have hab:-e1≠e2-e1:=fun h=>h2 (by linarith)
  have hsq':¬ ((p:Z)^2∣-e1∧(p:Z)^2∣e2-e1):=by
   rintro ⟨h1',h2'⟩
   have he1:(p:Z)^2∣e1:=dvd_neg.mp h1'
   have he2:(p:Z)^2∣e2:=by simpa using dvd_add h2' he1
   exact hsqf p hp ⟨he1,he2⟩
  have hv_diff:vN p ((-e1)-(e2-e1)).natAbs=v2:=by
   rw [show (-e1)-(e2-e1)=-e2 by ring,natAbs_neg]
  have hv_a:vN p (-e1).natAbs=v1:=by rw [natAbs_neg]
  have hv_b:vN p (e2-e1).natAbs=v12:=by
   rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]
  have hv_eq:vN p (-e1).natAbs=vN p (e2-e1).natAbs:=by
   rw [hv_a,hv_b]
   apply le_antisymm
   ·
    have h:=L32 (p:=p) (a:=e1) (b:=e2) (snz h12) h1 h2
    have h':min v1 v2 ≤ v12:=h
    omega
   ·
    have h:=L32 (p:=p) (a:=e2) (b:=e2-e1) (by rw [sub_sub_cancel];exact h1) h2 (snz h12.symm)
    rw [sub_sub_cancel,show (e2-e1).natAbs=(e1-e2).natAbs by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg]] at h
    have h':min v2 v12 ≤ v1:=h
    omega
  have hv_le:vN p (-e1).natAbs ≤ vN p ((-e1)-(e2-e1)).natAbs:=by
   rw [hv_a,hv_diff];exact hm2.1
  obtain ⟨hv1,hp2⟩:=hfinish ha hb hab hsq' hv_eq hv_le
  exact ⟨-e1,e2-e1,φ,ha,hb,hab,(L111 hcast).injective.comp (hshift_inj h1q h2q h12q),
   L101 e1 e2,fun P=>L150 h1 h2 h12 p P,hv_eq,hv_le,hv1,hp2⟩
 have hm1:v2 ≤ v1∧v12 ≤ v1:=by omega
 let e0:=L111 (L127 (e1:Q) (e2:Q))
 have hcast:L179 (-(e2:Q)) ((e1:Q)-(e2:Q))=L179 ((-e2:Z):Q) ((e1-e2:Z):Q):=by push_cast;rfl
 let φ:=((L111 hcast).toAddMonoidHom.comp (L148 h2q h1q h12q.symm)).comp e0.toAddMonoidHom
 have ha:-e2≠0:=neg_ne_zero.mpr h2
 have hb:e1-e2≠0:=snz h12
 have hab:-e2≠e1-e2:=fun h=>h1 (by linarith)
 have hsq':¬ ((p:Z)^2∣-e2∧(p:Z)^2∣e1-e2):=by
  rintro ⟨h1',h2'⟩
  have he2:(p:Z)^2∣e2:=dvd_neg.mp h1'
  have he1:(p:Z)^2∣e1:=by simpa using dvd_add h2' he2
  exact hsqf p hp ⟨he1,he2⟩
 have hv_diff:vN p ((-e2)-(e1-e2)).natAbs=v1:=by
  rw [show (-e2)-(e1-e2)=-e1 by ring,natAbs_neg]
 have hv_a:vN p (-e2).natAbs=v2:=by rw [natAbs_neg]
 have hv_b:vN p (e1-e2).natAbs=v12:=rfl
 have hv_eq:vN p (-e2).natAbs=vN p (e1-e2).natAbs:=by
  rw [hv_a,hv_b]
  apply le_antisymm
  ·
   have h:=L32 (p:=p) (a:=e1) (b:=e2) (snz h12) h1 h2
   omega
  ·
   have h:=L32 (p:=p) (a:=e1) (b:=e1-e2) (by simpa using h2) h1 (snz h12)
   have h':min v1 v12 ≤ v2:=by simpa [v1,v2,v12] using h
   omega
 have hv_le:vN p (-e2).natAbs ≤ vN p ((-e2)-(e1-e2)).natAbs:=by
  rw [hv_a,hv_diff];exact hm1.1
 obtain ⟨hv1,hp2⟩:=hfinish ha hb hab hsq' hv_eq hv_le
 refine ⟨-e2,e1-e2,φ,ha,hb,hab,
  ((L111 hcast).injective.comp (hshift_inj h2q h1q h12q.symm)).comp e0.injective,
  (L101 e2 e1).trans (L112 e1 e2),fun P=>?_,hv_eq,hv_le,hv1,hp2⟩
 change lamP (-e2) (e1-e2) p (L111 hcast (L148 h2q h1q h12q.symm (e0 P)))=lamP e1 e2 p P
 rw [L150 h2 h1 h12.symm p (e0 P),L164 p P]
lemma L57 {N:ℕ} (f:Fin N→ZMod 2 × ZMod 2)
  (w:ZMod 2 × ZMod 2→R) (hw23:w (1,0)=w (1,1))
  (hlam1:0 ≤ w (0,0)+w (0,1)-2*w (1,0))
  (hlam2:w (0,1) ≤ w (0,0)) :
  (N:R)^2/4*(w (0,0)+w (0,1)+2*w (1,0)) ≤
   ∑ i:Fin N,∑ j:Fin N,w (f i-f j):=by
 let c:ZMod 2 × ZMod 2→R:=fun g=>((univ.filter fun i:Fin N=>f i=g).card:R)
 set c0:=c (0,0);set c1:=c (0,1);set c2:=c (1,0);set c3:=c (1,1)
 have hsum2:∀ F:ZMod 2→R,∑ x:ZMod 2,F x=F 0+F 1:=fun F=>by
  rw [show (univ:Finset (ZMod 2))={0,1} by decide]
  simp
 have hprod_sum:∀ F:ZMod 2 × ZMod 2→R,
   ∑ g:ZMod 2 × ZMod 2,F g=F (0,0)+F (0,1)+F (1,0)+F (1,1):=by
  intro F;rw [Fintype.sum_prod_type]
  simp only [hsum2];ring
 have hsum_c:c0+c1+c2+c3=(N:R):=by
  have hcard:∑ g:ZMod 2 × ZMod 2,(univ.filter fun i:Fin N=>f i=g).card=N:=by
   have:=Finset.card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ)
    (fun i _=>mem_univ _)
   simpa using this.symm
  have h4:∑ g:ZMod 2 × ZMod 2,c g=c0+c1+c2+c3:=hprod_sum c
  rw [← h4];dsimp only [c];exact_mod_cast hcard
 have hfib:∑ i:Fin N,∑ j:Fin N,w (f i-f j) =
   ∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h):=by
  have h1:∀ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h) =
    ∑ i∈univ.filter (fun i:Fin N=>f i=g),
     ∑ h:ZMod 2 × ZMod 2,c h*w (g-h):=by
   intro g;rw [sum_const,nsmul_eq_mul,mul_sum]
   apply sum_congr rfl;intro h _;ring
  have h2:∀ (g:ZMod 2 × ZMod 2) (i:Fin N),f i=g →
    ∑ h:ZMod 2 × ZMod 2,c h*w (g-h)=∑ j:Fin N,w (f i-f j):=by
   intro g i hi;rw [hi]
   trans ∑ h:ZMod 2 × ZMod 2,∑ j∈univ.filter (fun j:Fin N=>f j=h),w (g-h)
   · apply sum_congr rfl;intro h _;rw [sum_const,nsmul_eq_mul]
   trans ∑ h:ZMod 2 × ZMod 2,∑ j∈univ.filter (fun j:Fin N=>f j=h),w (g-f j)
   ·
    apply sum_congr rfl;intro h _
    apply sum_congr rfl;intro j hj;rw [(mem_filter.mp hj).2]
   · exact sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _
  calc
   ∑ i:Fin N,∑ j:Fin N,w (f i-f j)
    = ∑ g:ZMod 2 × ZMod 2,∑ i∈univ.filter (fun i:Fin N=>f i=g),
      ∑ j:Fin N,w (f i-f j) :=
     (sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _).symm
   _ = ∑ g:ZMod 2 × ZMod 2,∑ i∈univ.filter (fun i:Fin N=>f i=g),
      ∑ h:ZMod 2 × ZMod 2,c h*w (g-h):=by
     apply sum_congr rfl;intro g _
     apply sum_congr rfl;intro i hi
     exact (h2 g i (mem_filter.mp hi).2).symm
   _ = ∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h):=by
     apply sum_congr rfl;intro g _;exact (h1 g).symm
 have hexpand:∑ g:ZMod 2 × ZMod 2,∑ h:ZMod 2 × ZMod 2,c g*c h*w (g-h) =
   (1/4:R)*((w (0,0)+w (0,1)+2*w (1,0))*(c0+c1+c2+c3)^2 +
    (w (0,0)+w (0,1)-2*w (1,0))*(c0+c1-c2-c3)^2 +
    (w (0,0)-w (0,1))*(c0-c1+c2-c3)^2 +
    (w (0,0)-w (0,1))*(c0-c1-c2+c3)^2):=by
  have hsub:∀ a b:ZMod 2,a-b=a+b:=fun a b=>by fin_cases a <;> fin_cases b <;> decide
  simp only [hprod_sum]
  have h11:((1:ZMod 2)-1)=0:=sub_self _
  have h01:((0:ZMod 2)-1)=1:=by decide
  have h10:((1:ZMod 2)-0)=1:=by decide
  have h00:((0:ZMod 2)-0)=0:=by decide
  simp only [Prod.mk_sub_mk,h00,h01,h10,h11,hw23]
  dsimp only [c0,c1,c2,c3]
  ring
 rw [hfib,hexpand,hsum_c]
 nlinarith [sq_nonneg (c0+c1-c2-c3),sq_nonneg (c0-c1+c2-c3),sq_nonneg (c0-c1-c2+c3)]
noncomputable def L121 (p:ℕ) [Fact p.Prime]:(Qˣ⧸L154) →* Multiplicative (ZMod 2) :=
 QuotientGroup.lift L154
  {
   toFun:=fun u=>Multiplicative.ofAdd ((vQ p (u:Q):Z):ZMod 2)
   map_one':=by simp
   map_mul':=fun a b=>by
    rw [Units.val_mul,vQ_mul a.ne_zero b.ne_zero]
    simp [ofAdd_add] }
  (fun u hu=>by
   obtain ⟨r,hr⟩:=hu
   have hval:(u:Q)=(r:Q)*(r:Q):=by
    have:=congrArg (Units.val (α:=Q)) hr;simpa [sq] using this.symm
   change Multiplicative.ofAdd ((vQ p (u:Q):Z):ZMod 2)=1
   rw [hval,vQ_mul r.ne_zero r.ne_zero]
   have h0:((vQ p (r:Q)+vQ p (r:Q):Z):ZMod 2)=0:=by
    have h20:(2:ZMod 2)=0:=by decide
    rw [← two_mul];push_cast;rw [h20,zero_mul]
   rw [h0];rfl)
lemma L38 (p:ℕ) [Fact p.Prime] {q:Q} (hq:q≠0) :
  Multiplicative.toAdd (L121 p (L172 q))=((vQ p q:Z):ZMod 2):=by
 simp only [L172,dif_neg hq,L121,QuotientGroup.lift_mk]
 rfl
noncomputable def L123 {e1 e2:ℚ} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (p:ℕ) [Fact p.Prime]:(L179 e1 e2).Point →+ ZMod 2 × ZMod 2 where
 toFun P:=(Multiplicative.toAdd (L121 p (L156 e1 e2 P).1),
       Multiplicative.toAdd (L121 p (L156 e1 e2 P).2))
 map_zero':=by simp [L156]
 map_add' P Q:=by
  rw [L107 h1 h2 h12 P Q]
  simp only [Prod.fst_mul,Prod.snd_mul,map_mul,toAdd_mul,Prod.mk_add_mk]
lemma L27 {e1 e2:Q} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (p:ℕ) [Fact p.Prime] (P:(L179 e1 e2).Point) :
  L123 h1 h2 h12 p (2•P)=(0,0):=by
 have h20:(2:ZMod 2)=0:=by decide
 rw [map_nsmul]
 apply Prod.ext
 ·
  change 2•(L123 h1 h2 h12 p P).1=0
  rw [nsmul_eq_mul,cast_ofNat,h20,zero_mul]
 ·
  change 2•(L123 h1 h2 h12 p P).2=0
  rw [nsmul_eq_mul,cast_ofNat,h20,zero_mul]
lemma L76 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hv1:vN p e1.natAbs=1) (hv2:vN p e2.natAbs=1)
  (hv12:1 ≤ vN p (e1-e2).natAbs)
  (hp2_m:p=2→2 ≤ vN 2 (e1-e2).natAbs)
  {N:ℕ} (P:Fin N→(RatPoint e1 e2)) (hP:Injective P) :
  ((N:R)^2/48-(N:R)/12)*(vN p (L163 e1 e2).natAbs:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 have hlogp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast hp.one_lt.le)
 have h1q:(e1:ℚ)≠0:=icnz he1
 have h2q:(e2:ℚ)≠0:=icnz he2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 set m:ℕ:=vN p (e1-e2).natAbs-1
 have hm_eq:vN p (e1-e2).natAbs=m+1:=by omega
 set a:ℕ:=if p=2 then 4 else 0
 have hv16:vN p 16=a:=by
  by_cases h2:p=2
  · subst h2;dsimp [a];rw [show (16:ℕ)=2^4 by norm_num,padicValNat.prime_pow]
  ·
   dsimp [a];rw [if_neg h2]
   apply vN_zero
   intro hd;have:=hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd)
   exact h2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp this)
 have hvD:vN p (L163 e1 e2).natAbs=2*m+6+a:=by
  have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have h1a:e1.natAbs≠0:=inaz he1
  have h2a:e2.natAbs≠0:=inaz he2
  have h12a:(e1-e2).natAbs≠0:=inaz (snz h12)
  have hpow2:∀ {n:ℕ},n≠0→ vN p (n^2)=2*vN p n:=fun hn=>by
   rw [sq,vN_mul hn hn];omega
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a)) (pnz 2 h12a),
    vN_mul (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a),
    vN_mul (by norm_num) (pnz 2 h1a),
    hv16,hpow2 h1a,hpow2 h2a,hpow2 h12a,hv1,hv2,hm_eq]
  omega
 have hpe1:(p:ℤ)∣e1:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz he1)).mpr (by omega))
 have hpe2:(p:ℤ)∣e2:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz he2)).mpr (by omega))
 have hgood_iter:∀ {X Z:ℤ},¬ (p:ℤ)∣X →
   ∀ n:ℕ,¬ (p:ℤ)∣(L168 e1 e2 n (X,Z)).1 ∧
    vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2)=0:=by
  intro X Z hX n
  induction n with
  | zero =>
   simp only [L130]
   refine ⟨hX,vN_zero (fun hd=>hX ((natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left X Z)))⟩
  | succ k ih =>
   rw [L129]
   set Xk:=(L168 e1 e2 k (X,Z)).1
   set Zk:=(L168 e1 e2 k (X,Z)).2
   have hF:¬ (p:ℤ)∣dupF e1 e2 Xk Zk:=by
    intro hd
    have hprZ:Prime (p:ℤ):=prime_iff_prime_int.mp hp
    have hbase:(p:ℤ)∣Xk^2-e1*e2*Zk^2:=hprZ.dvd_of_dvd_pow (by simpa [dupF] using hd)
    have he12:(p:ℤ)∣e1*e2*Zk^2:=dvd_mul_l (dvd_mul_l hpe1 e2) _
    have hX2:(p:ℤ)∣Xk^2:=by simpa using dvd_add hbase he12
    exact ih.1 (hprZ.dvd_of_dvd_pow hX2)
   exact ⟨hF,vN_zero (fun hd=>hF ((natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)))⟩
 have hlim_from_step1:∀ {X Z:ℤ} (hZ:Z≠0) (B:ℕ),
   let p1:=L171 e1 e2 (X,Z)
   let g1:=Int.gcd p1.1 p1.2
   vN p g1 ≤ B →
   (p1.2=0∨¬ (p:ℤ)∣(p1.1/(g1:ℤ))) →
   limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ)) *
    (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R)) ≤ (B:R)/4:=by
  intro X Z hZ B p1 g1 hg1_le hcase
  have hlim:=L14 (p:=p) he1 he2 h12 (Or.inr hZ) (X:=X) (Z:=Z)
  have hg1_ne0:g1≠0:=by
   have hne:=L99 h1q h2q h12q (Or.inr (icnz hZ)) (X:=(X:ℚ)) (Z:=(Z:ℚ))
   have hm:=L142 (castRingHom ℚ) e1 e2 X Z 1
   simp only [L129,L130,coe_castRingHom] at hm
   rw [hm] at hne
   have hneZ:p1.1≠0∨p1.2≠0:=by
    rcases hne with h | h <;> [left;right] <;> exact fun h0=>h (by simp [p1,h0])
   exact (gcd_pos_iff.mpr hneZ).ne'
  have hbound:∀ k:ℕ,
    (4:R)^(-((k+1:ℕ):ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 (k+1) (X,Z)).1 (L168 e1 e2 (k+1) (X,Z)).2):R) ≤
    (B:R)/4:=by
   intro k
   have hiter_shift:L168 e1 e2 (k+1) (X,Z)=L168 e1 e2 k p1:=by
    clear hcase hlim hg1_le hg1_ne0
    induction k with
    | zero=>simp [L129,L130,p1]
    | succ j ih=>rw [L129,ih,← L129]
   rw [hiter_shift]
   set A1:ℤ:=p1.1/(g1:ℤ)
   set B1:ℤ:=p1.2/(g1:ℤ)
   have hp1_eq:p1=((g1:ℤ)*A1,(g1:ℤ)*B1):=by
    ext
    · exact (mul_ediv_cancel' (Int.gcd_dvd_left p1.1 p1.2)).symm
    · exact (mul_ediv_cancel' (Int.gcd_dvd_right p1.1 p1.2)).symm
   rw [hp1_eq,L59]
   set qk:=L168 e1 e2 k (A1,B1)
   have hgcd_k:Int.gcd ((g1:ℤ)^4^k*qk.1) ((g1:ℤ)^4^k*qk.2) =
     g1^4^k*Int.gcd qk.1 qk.2:=by
    have hpos:0 ≤ (g1:ℤ)^4^k:=pow_nonneg (Int.natCast_nonneg g1) _
    have h1:Int.gcd ((g1:ℤ)^4^k*qk.1) ((g1:ℤ)^4^k*qk.2) =
      ((g1:ℤ)^4^k).natAbs*Int.gcd qk.1 qk.2:=Int.gcd_mul_left _ _ _
    rw [h1,natAbs_pow,natAbs_natCast]
   rw [hgcd_k]
   have hqk_v:vN p (Int.gcd qk.1 qk.2)=0:=by
    rcases hcase with hZ0 | hA1
    ·
     have hB1:B1=0:=by dsimp [B1];rw [hZ0];simp
     have hA1_unit:A1.natAbs=1:=by
      have hg1:g1=p1.1.natAbs:=by dsimp [g1];rw [hZ0,Int.gcd_zero_right]
      have hm:(g1:ℤ)*A1=p1.1:=mul_ediv_cancel' (Int.gcd_dvd_left p1.1 p1.2)
      have hm':=congrArg natAbs hm
      rw [natAbs_mul,natAbs_natCast,hg1] at hm'
      have hp1_ne0:p1.1.natAbs≠0:=by rwa [← hg1]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp1_ne0) (by simpa using hm')
     have hqk_eq:qk=(A1^4^k,0):=by dsimp [qk];rw [hB1,L115]
     rw [hqk_eq,Int.gcd_zero_right,natAbs_pow,hA1_unit,one_pow]
     simp
    · exact (hgood_iter hA1 k).2
   have hqk_ne0:Int.gcd qk.1 qk.2≠0:=by
    rcases hcase with hZ0 | hA1
    ·
     have hB1:B1=0:=by dsimp [B1];rw [hZ0];simp
     have hA1_ne0:A1≠0:=by
      intro h0
      have hm:(g1:ℤ)*A1=p1.1:=mul_ediv_cancel' (Int.gcd_dvd_left p1.1 p1.2)
      have hp10:p1.1=0:=by rw [← hm,h0,mul_zero]
      exact hg1_ne0 (by dsimp [g1];rw [hp10,hZ0];rfl)
     have hqk_eq:qk=(A1^4^k,0):=by dsimp [qk];rw [hB1,L115]
     rw [hqk_eq,Int.gcd_zero_right]
     exact inaz (pnz _ hA1_ne0)
    · exact gcd_pos_iff.mpr (Or.inl (fun h0=>(hgood_iter hA1 k).1 (h0 ▸ dvd_zero _))) |>.ne'
   have hv_prod:vN p (g1^4^k*Int.gcd qk.1 qk.2)=4^k*vN p g1:=by
    rw [vN_mul (pnz _ hg1_ne0) hqk_ne0,hqk_v,add_zero]
    have hpow_nat:∀ n:ℕ,vN p (g1^n)=n*vN p g1:=by
     intro n;induction n with
     | zero=>simp
     | succ j ihj=>rw [pow_succ,vN_mul (pnz _ hg1_ne0) hg1_ne0,ihj];ring
    exact hpow_nat (4^k)
   rw [hv_prod,cast_mul,cast_pow,cast_ofNat]
   have h4eq:(4:R)^(-((k+1:ℕ):ℤ))*((4:R)^k*(vN p g1:R)) =
     (vN p g1:R)/4:=by
    rw [zpow_neg,zpow_natCast,pow_succ]
    field_simp [pnz k (by norm_num:(4:R)≠0)]
   rw [h4eq]
   have:(vN p g1:R) ≤ (B:R):=by exact_mod_cast hg1_le
   linarith
  exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1,fun n hn=>by
   obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' hn
   exact hbound k⟩)
 let w:ZMod 2 × ZMod 2→R:=fun g =>
  if g=(0,0) then ((2*m+6+a:R)/12)*log (p:R)
  else if g=(0,1) then ((2*m+a:R)/12)*log (p:R)
  else (((a:R)-(m:R))/12)*log (p:R)
 let f:(RatPoint e1 e2) →+ ZMod 2 × ZMod 2:=L123 h1q h2q h12q p
 have hpt:∀ Q:(RatPoint e1 e2),Q≠0→w (f Q) ≤ lamP e1 e2 p Q:=by
  intro Q hQ0
  cases Q with
  | zero=>exact (hQ0 rfl).elim
  | some x y hQ =>
   set X:ℤ:=x.num
   set Z:ℤ:=(x.den:ℤ)
   have hZ0:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
   have hcop:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
   have hlam_def:lamP e1 e2 p (.some x y hQ) =
     -(1/2:R)*limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))*log (p:R) +
     (1/2:R)*(vN p Z.natAbs:R)*log (p:R) +
     (1/12:R)*((2*m+6+a:ℕ):R)*log (p:R):=by
    dsimp only [lamP,L169];rw [hvD]
   have hZnn:0 ≤ (1/2:R)*(vN p Z.natAbs:R)*log (p:R):=by positivity
   by_cases hpX:(p:ℤ)∣X
   ·
    have hpZ:¬ (p:ℤ)∣Z:=fun hd =>
     (prime_iff_prime_int.mp hp).not_isUnit (hcop.isUnit_of_dvd' hpX hd)
    have hvZ:vN p Z.natAbs=0 :=
     vN_zero (fun hd=>hpZ (indm hd))
    have hstep1_ok :
      let p1:=L171 e1 e2 (X,Z)
      let g1:=Int.gcd p1.1 p1.2
      p1.2=0∨¬ (p:ℤ)∣(p1.1/(g1:ℤ)):=by
     intro p1 g1
     have hmatch:=L37 he1 he2 h12 hQ 1
     simp only [L129,L130,pow_one] at hmatch
     cases h2Q:(2:ℕ)•Point.some x y hQ with
     | zero=>rw [h2Q] at hmatch;exact Or.inl hmatch.2
     | some x2 y2 hQ2 =>
      rw [h2Q] at hmatch
      rcases hmatch with ⟨hZ2,hx2_eq⟩
      right
      have hf2:f (.some x2 y2 hQ2)=(0,0):=by
       rw [← h2Q];exact L27 h1q h2q h12q p _
      intro hdivA
      have hg1_pos:0 < g1:=gcd_pos_iff.mpr (Or.inr hZ2)
      have hcop1:IsCoprime (p1.1/(g1:ℤ)) (p1.2/(g1:ℤ)):=by
       rw [isCoprime_iff_gcd_eq_one]
       have h1:=mul_ediv_cancel' (Int.gcd_dvd_left p1.1 p1.2)
       have h2:=mul_ediv_cancel' (Int.gcd_dvd_right p1.1 p1.2)
       have h3:Int.gcd ((g1:ℤ)*(p1.1/(g1:ℤ))) ((g1:ℤ)*(p1.2/(g1:ℤ))) =
         g1*Int.gcd (p1.1/(g1:ℤ)) (p1.2/(g1:ℤ)):=by
        rw [Int.gcd_mul_left,natAbs_natCast]
       rw [h1,h2] at h3
       exact Nat.eq_of_mul_eq_mul_left hg1_pos (by simpa [g1] using h3.symm)
      have hndivB:¬ (p:ℤ)∣(p1.2/(g1:ℤ)):=fun hd =>
       (prime_iff_prime_int.mp hp).not_isUnit (hcop1.isUnit_of_dvd' hdivA hd)
      have hx2_rat:x2=((p1.1/(g1:ℤ):ℤ):ℚ)/((p1.2/(g1:ℤ):ℤ):ℚ):=by
       have h1:=mul_ediv_cancel' (Int.gcd_dvd_left p1.1 p1.2)
       have h2:=mul_ediv_cancel' (Int.gcd_dvd_right p1.1 p1.2)
       have hg1q:((g1:ℤ):ℚ)≠0:=icnz (natCast_ne_zero.mpr hg1_pos.ne')
       have hB1q:((p1.2/(g1:ℤ):ℤ):ℚ)≠0:=by
        intro h0;apply hZ2;rw [← h2,Int.cast_eq_zero.mp h0,mul_zero]
       calc
        x2=(p1.1:ℚ)/(p1.2:ℚ):=hx2_eq
        _ = (((g1:ℤ)*(p1.1/(g1:ℤ)):ℤ):ℚ)/(((g1:ℤ)*(p1.2/(g1:ℤ)):ℤ):ℚ):=by rw [h1,h2]
        _ = ((p1.1/(g1:ℤ):ℤ):ℚ)/((p1.2/(g1:ℤ):ℤ):ℚ):=by push_cast;field_simp [hg1q,hB1q]
      have hB1_ne0:p1.2/(g1:ℤ)≠0:=fun h0=>hZ2 (by rw [← mul_ediv_cancel' (Int.gcd_dvd_right p1.1 p1.2),h0,mul_zero])
      have hvB1:vQ p ((p1.2/(g1:ℤ):ℤ):ℚ)=0:=by
       rw [vQ_int,vZ]
       exact_mod_cast vN_zero (fun hd=>hndivB (indm hd))
      by_cases hx20:x2=0
      ·
       have hf2_snd:(f (.some x2 y2 hQ2)).2=1:=by
        simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,if_pos hx20]
        rw [L38 p (neg_ne_zero.mpr h1q),vQ_neg]
        have hve1:vQ p (e1:ℚ)=1:=by
         rw [vQ_int,vZ,hv1];rfl
        rw [hve1];rfl
       rw [hf2] at hf2_snd;exact absurd hf2_snd (by decide)
      have hA1_ne0:p1.1/(g1:ℤ)≠0:=fun h0=>hx20 (by rw [hx2_rat,h0];simp)
      have hvA1:1 ≤ vN p (p1.1/(g1:ℤ)).natAbs :=
       ord_pos_of_dvd (inaz hA1_ne0) (indp hdivA)
      have hvx2:1 ≤ vQ p x2:=by
       rw [hx2_rat,vQ_div (icnz hA1_ne0) (icnz hB1_ne0),
         hvB1,sub_zero,vQ_int,vZ]
       exact_mod_cast hvA1
      by_cases hvx2_eq1:vQ p x2=1
      ·
       have hf2_fst:(f (.some x2 y2 hQ2)).1=1:=by
        dsimp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
        rw [L24 hQ2 hx20,L38 p hx20,hvx2_eq1];rfl
       rw [hf2] at hf2_fst;exact absurd hf2_fst (by decide)
      have hvx2_ge2:2 ≤ vQ p x2:=by omega
      have hve1:vQ p (e1:ℚ)=1:=by
       rw [vQ_int,vZ,hv1];rfl
      have hx2_ne_e1:x2-(e1:ℚ)≠0:=by
       intro h;have hx2e:x2=e1:=sub_eq_zero.mp h
       rw [hx2e,hve1] at hvx2_ge2;omega
      have hv_sub:vQ p (x2-(e1:ℚ))=1:=by
       have:=vQ_add_min (p:=p) (q:=x2) (r:=-(e1:ℚ))
        (by simpa [sub_eq_add_neg] using hx2_ne_e1) hx20 (neg_ne_zero.mpr h1q)
        (by rw [vQ_neg,hve1];omega)
       rw [vQ_neg,hve1] at this
       simpa [sub_eq_add_neg,min_eq_right (by omega:(1:ℤ) ≤ vQ p x2)] using this
      have hf2_snd:(f (.some x2 y2 hQ2)).2=1:=by
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,
        if_neg hx20,if_neg (sub_ne_zero.mp hx2_ne_e1)]
       rw [L38 p hx2_ne_e1,hv_sub];rfl
      rw [hf2] at hf2_snd;exact absurd hf2_snd (by decide)
    by_cases hp2X:(p:ℤ)^2∣X
    ·
     have hf_val:f (.some x y hQ)=(0,1)∨(f (.some x y hQ)).1=1:=by
      by_cases hx0:x=0
      ·
       left
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,if_pos hx0]
       rw [L38 p (mnz h1q h2q),
         L38 p (neg_ne_zero.mpr h1q),vQ_mul h1q h2q,vQ_neg]
       have hv1q:vQ p (e1:ℚ)=1:=by rw [vQ_int,vZ,hv1];rfl
       have hv2q:vQ p (e2:ℚ)=1:=by rw [vQ_int,vZ,hv2];rfl
       rw [hv1q,hv2q];ext <;> decide
      have hX0:X≠0:=by intro h;exact hx0 (Rat.num_eq_zero.mp h)
      have hvx_ge2:2 ≤ vQ p x:=by
       have hx_eq:x=(X:ℚ)/(Z:ℚ):=by dsimp [X,Z];exact (num_div_den x).symm
       rw [hx_eq,vQ_div (icnz hX0) (icnz hZ0)]
       have hvZq:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,hvZ];rfl
       rw [hvZq,sub_zero,vQ_int,vZ]
       exact_mod_cast (dvd_iff_ord (inaz hX0)).mp (indp (by simpa using hp2X))
      have hv1q:vQ p (e1:ℚ)=1:=by rw [vQ_int,vZ,hv1];rfl
      have hx_ne_e1:x-(e1:ℚ)≠0:=fun h=>by
       have:=sub_eq_zero.mp h;rw [this,hv1q] at hvx_ge2;omega
      have hv_sub:vQ p (x-(e1:ℚ))=1:=by
       have:=vQ_add_min (p:=p) (q:=x) (r:=-(e1:ℚ))
        (by simpa [sub_eq_add_neg] using hx_ne_e1) hx0 (neg_ne_zero.mpr h1q)
        (by rw [vQ_neg,hv1q];omega)
       rw [vQ_neg,hv1q] at this
       simpa [sub_eq_add_neg,min_eq_right (by omega:(1:ℤ) ≤ vQ p x)] using this
      have hf_snd:(f (.some x y hQ)).2=1:=by
       simp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L156,
        if_neg hx0,if_neg (sub_ne_zero.mp hx_ne_e1)]
       rw [L38 p hx_ne_e1,hv_sub];rfl
      rcases eq_or_ne (f (.some x y hQ)).1 0 with h0 | h1
      · left;exact Prod.ext h0 hf_snd
      ·
       right
       have hz:∀ z:ZMod 2,z≠0→z=1:=by decide
       exact hz _ h1
     have hw_le:w (f (.some x y hQ)) ≤ ((2*m+a:R)/12)*log (p:R):=by
      rcases hf_val with heq | h1
      · rw [heq];dsimp only [w];rw [if_neg (by decide),if_pos rfl]
      dsimp only [w]
      have hne0:f (.some x y hQ)≠(0,0):=fun h=>by rw [h] at h1;exact absurd h1 (by decide)
      have hne1:f (.some x y hQ)≠(0,1):=fun h=>by rw [h] at h1;exact absurd h1 (by decide)
      rw [if_neg hne0,if_neg hne1]
      have:((a:R)-(m:R))/12 ≤ (2*(m:R)+(a:R))/12:=by linarith [Nat.cast_nonneg (α:=R) m]
      exact mlr this hlogp
     have hvF4:vN p (dupF e1 e2 X Z).natAbs=4:=by
      have hve12Z:vN p (e1*e2*Z^2).natAbs=2:=by
       have h1a:e1.natAbs≠0:=inaz he1
       have h2a:e2.natAbs≠0:=inaz he2
       have hZa:Z.natAbs≠0:=inaz hZ0
       simp only [natAbs_mul,natAbs_pow]
       rw [vN_mul (mnz h1a h2a) (pnz 2 hZa),
         vN_mul h1a h2a,sq,vN_mul hZa hZa,hv1,hv2,hvZ]
      have hp3_X2:(p:ℤ)^3∣X^2:=by
       obtain ⟨k,hk⟩:=hp2X;exact ⟨p*k^2,by rw [hk];ring⟩
      have hbase_ne0:X^2-e1*e2*Z^2≠0:=by
       intro h0
       have:(p:ℤ)^3∣e1*e2*Z^2:=by rw [← sub_eq_zero.mp h0];exact hp3_X2
       have hge3:=(dvd_iff_ord (inaz (mnz (mnz he1 he2) (pnz 2 hZ0)))).mp
        (indp (by simpa using this))
       omega
      have hvbase:vN p (X^2-e1*e2*Z^2).natAbs=2:=by
       apply le_antisymm
       ·
        by_contra hgt;push Not at hgt
        have hd3:(p:ℤ)^3∣X^2-e1*e2*Z^2 :=
         indm (by simpa using (dvd_iff_ord (inaz hbase_ne0)).mpr hgt)
        have hd3':(p:ℤ)^3∣e1*e2*Z^2:=by simpa using dvd_sub hp3_X2 hd3
        have hge3:=(dvd_iff_ord (inaz (mnz (mnz he1 he2) (pnz 2 hZ0)))).mp
         (indp (by simpa using hd3'))
        omega
       have hd2_X2:(p:ℤ)^2∣X^2:=dvd_trans (by exact ⟨p,by ring⟩) hp3_X2
       have hd2_e:(p:ℤ)^2∣e1*e2*Z^2:=by
        obtain ⟨a1,ha1⟩:=hpe1;obtain ⟨a2,ha2⟩:=hpe2;exact ⟨a1*a2*Z^2,by rw [ha1,ha2];ring⟩
       exact (dvd_iff_ord (inaz hbase_ne0)).mp
        (indp (by simpa using dvd_sub hd2_X2 hd2_e))
      dsimp only [dupF]
      rw [natAbs_pow,sq,vN_mul (inaz hbase_ne0) (inaz hbase_ne0),hvbase]
     have hg1_le4:vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 4:=by
      have hFne:(L171 e1 e2 (X,Z)).1≠0:=by
       intro h0;rw [L171] at h0;dsimp only at h0
       have:(dupF e1 e2 X Z).natAbs=0:=by rw [h0];rfl
       rw [this,padicValNat_zero_right] at hvF4;omega
      have hdvd:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2∣(dupF e1 e2 X Z).natAbs :=
       indp (Int.gcd_dvd_left _ _)
      obtain ⟨k,hk⟩:=hdvd
      have hk0:k≠0:=right_ne_zero_of_mul (hk ▸ inaz hFne)
      have hg0:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2≠0 :=
       left_ne_zero_of_mul (hk ▸ inaz hFne)
      have hv:=congrArg (vN p) hk
      rw [hvF4,vN_mul hg0 hk0] at hv;omega
     have hlim_le:=hlim_from_step1 hZ0 4 hg1_le4 hstep1_ok
     rw [hlam_def]
     have hcast:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
     rw [hcast]
     nlinarith
    have hX0:X≠0:=fun h=>hp2X (h ▸ dvd_zero _)
    have hx0:x≠0:=fun h=>hX0 (Rat.num_eq_zero.mpr h)
    have hvX1:vN p X.natAbs=1:=by
     apply le_antisymm
     ·
      by_contra hgt;push Not at hgt
      exact hp2X (indm (by simpa using (dvd_iff_ord (inaz hX0)).mpr hgt))
     · exact ord_pos_of_dvd (inaz hX0) (indp hpX)
    have hvx1:vQ p x=1:=by
     have hx_eq:x=(X:ℚ)/(Z:ℚ):=(num_div_den x).symm
     rw [hx_eq,vQ_div (icnz hX0) (icnz hZ0)]
     have hvZq:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,hvZ];rfl
     rw [hvZq,sub_zero,vQ_int,vZ,hvX1];rfl
    have hf_fst:(f (.some x y hQ)).1=1:=by
     dsimp only [f,L123,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
     rw [L24 hQ hx0,L38 p hx0,hvx1];rfl
    have hw_eq:w (f (.some x y hQ))=(((a:R)-(m:R))/12)*log (p:R):=by
     dsimp only [w]
     have hne0:f (.some x y hQ)≠(0,0):=fun h=>by rw [h] at hf_fst;exact absurd hf_fst (by decide)
     have hne1:f (.some x y hQ)≠(0,1):=fun h=>by rw [h] at hf_fst;exact absurd hf_fst (by decide)
     rw [if_neg hne0,if_neg hne1]
    have hFsub1:dupF e1 e2 X Z-e1*dupG e1 e2 X Z=((X-e1*Z)^2+e1*(e2-e1)*Z^2)^2:=by
     dsimp [dupF,dupG];ring
    have hFsub2:dupF e1 e2 X Z-e2*dupG e1 e2 X Z=((X-e2*Z)^2+e2*(e1-e2)*Z^2)^2:=by
     dsimp [dupF,dupG];ring
    have hdiv_sq:(p:ℤ)^(m+3)∣(X-e1*Z)^2∨(p:ℤ)^(m+3)∣(X-e2*Z)^2:=by
     by_cases hxe1:X-e1*Z=0
     · left;rw [hxe1,zero_pow two_ne_zero];exact dvd_zero _
     by_cases hxe2:X-e2*Z=0
     · right;rw [hxe2,zero_pow two_ne_zero];exact dvd_zero _
     have hx1q:x-(e1:ℚ)≠0:=by
      intro h;apply hxe1
      have hq:(X:ℚ)/(Z:ℚ)=(e1:ℚ):=by rwa [← num_div_den x,sub_eq_zero] at h
      have hq2:(X:ℚ)=(e1:ℚ)*(Z:ℚ):=(div_eq_iff (icnz hZ0)).mp hq
      exact sub_eq_zero.mpr (by exact_mod_cast hq2)
     have hx2q:x-(e2:ℚ)≠0:=by
      intro h;apply hxe2
      have hq:(X:ℚ)/(Z:ℚ)=(e2:ℚ):=by rwa [← num_div_den x,sub_eq_zero] at h
      have hq2:(X:ℚ)=(e2:ℚ)*(Z:ℚ):=(div_eq_iff (icnz hZ0)).mp hq
      exact sub_eq_zero.mpr (by exact_mod_cast hq2)
     have heq:=(L39 h1q h2q h12q x y).mp hQ
     have hy0:y≠0:=fun hy=>by
      rw [hy,zero_pow two_ne_zero] at heq
      exact mnz (mnz hx0 hx1q) hx2q heq.symm
     have hval:=congrArg (vQ p) heq
     rw [sq,vQ_mul hy0 hy0,vQ_mul (mnz hx0 hx1q) hx2q,
       vQ_mul hx0 hx1q,hvx1] at hval
     have hv_sum_odd:vQ p (x-(e1:ℚ))≠vQ p (x-(e2:ℚ)):=by
      intro h;omega
     have hq1_eq:x-(e1:ℚ)=((X-e1*Z:ℤ):ℚ)/(Z:ℚ):=by
      calc
       x-(e1:ℚ)=(X:ℚ)/(Z:ℚ)-(e1:ℚ):=by
         dsimp [X,Z];rw [cast_natCast,num_div_den x]
       _ = ((X-e1*Z:ℤ):ℚ)/(Z:ℚ):=by push_cast;field_simp [icnz hZ0]
     have hq2_eq:x-(e2:ℚ)=((X-e2*Z:ℤ):ℚ)/(Z:ℚ):=by
      calc
       x-(e2:ℚ)=(X:ℚ)/(Z:ℚ)-(e2:ℚ):=by
         dsimp [X,Z];rw [cast_natCast,num_div_den x]
       _ = ((X-e2*Z:ℤ):ℚ)/(Z:ℚ):=by push_cast;field_simp [icnz hZ0]
     have hvZq:vQ p (Z:ℚ)=0:=by rw [vQ_int,vZ,hvZ];rfl
     have hvq1:vQ p (x-(e1:ℚ))=(vN p (X-e1*Z).natAbs:ℤ):=by
      rw [hq1_eq,vQ_div (icnz hxe1) (icnz hZ0),hvZq,sub_zero,
        vQ_int,vZ]
     have hvq2:vQ p (x-(e2:ℚ))=(vN p (X-e2*Z).natAbs:ℤ):=by
      rw [hq2_eq,vQ_div (icnz hxe2) (icnz hZ0),hvZq,sub_zero,
        vQ_int,vZ]
     have hv_ne:vN p (X-e1*Z).natAbs≠vN p (X-e2*Z).natAbs:=by
      intro h;apply hv_sum_odd;rw [hvq1,hvq2,h]
     have hv_diff_Z:vN p ((e1-e2)*Z).natAbs=m+1:=by
      rw [natAbs_mul,vN_mul (inaz (snz h12)) (inaz hZ0),
        hm_eq,hvZ,add_zero]
     have hmin_ge:min (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) ≤ m+1:=by
      have hle:=L32 (p:=p) (a:=X-e2*Z) (b:=X-e1*Z)
       (by rw [show (X-e2*Z)-(X-e1*Z)=(e1-e2)*Z by ring];exact mnz (snz h12) hZ0)
       hxe2 hxe1
      rw [show (X-e2*Z)-(X-e1*Z)=(e1-e2)*Z by ring,hv_diff_Z] at hle
      rw [min_comm] at hle;exact hle
     have hmax_ge:m+2 ≤ max (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs):=by
      by_contra hlt;push Not at hlt
      have hle_max:max (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) ≤ m+1 :=
       Nat.lt_succ_iff.mp hlt
      have h1:vN p (X-e1*Z).natAbs ≤ m+1:=le_trans maxLeft hle_max
      have h2:vN p (X-e2*Z).natAbs ≤ m+1:=le_trans maxRight hle_max
      rcases lt_or_gt_of_ne hv_ne with hlt12 | hgt12
      ·
       have hle:=L32 (p:=p) (a:=X-e2*Z) (b:=(e1-e2)*Z)
        (by rw [show (X-e2*Z)-(e1-e2)*Z=X-e1*Z by ring];exact hxe1)
        hxe2 (mnz (snz h12) hZ0)
       rw [show (X-e2*Z)-(e1-e2)*Z=X-e1*Z by ring,hv_diff_Z] at hle
       omega
      have hle:=L32 (p:=p) (a:=X-e1*Z) (b:=-((e1-e2)*Z))
       (by rw [show (X-e1*Z) - -((e1-e2)*Z)=X-e2*Z by ring];exact hxe2)
       hxe1 (neg_ne_zero.mpr (mnz (snz h12) hZ0))
      rw [show (X-e1*Z) - -((e1-e2)*Z)=X-e2*Z by ring,natAbs_neg,hv_diff_Z] at hle
      omega
     rcases le_total (vN p (X-e1*Z).natAbs) (vN p (X-e2*Z).natAbs) with hle | hle
     ·
      right
      rw [max_eq_right hle] at hmax_ge
      have hd1:p^(m+2)∣(X-e2*Z).natAbs :=
       (dvd_iff_ord (inaz hxe2)).mpr hmax_ge
      have hd1Z:(p:ℤ)^(m+2)∣X-e2*Z:=indm (by simpa using hd1)
      obtain ⟨k,hk⟩:=hd1Z
      exact ⟨(p:ℤ)^(m+1)*k^2,by rw [hk];ring⟩
     left
     rw [max_eq_left hle] at hmax_ge
     have hd1:p^(m+2)∣(X-e1*Z).natAbs :=
      (dvd_iff_ord (inaz hxe1)).mpr hmax_ge
     have hd1Z:(p:ℤ)^(m+2)∣X-e1*Z:=indm (by simpa using hd1)
     obtain ⟨k,hk⟩:=hd1Z
     exact ⟨(p:ℤ)^(m+1)*k^2,by rw [hk];ring⟩
    have hg1_le:vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 2*m+4:=by
     have hbound_sub:∀ {e u:ℤ},
       vN p e.natAbs=1→ vN p u.natAbs=m+1 →
       e≠0→u≠0 →
       (p:ℤ)^(m+3)∣(X-e*Z)^2 →
       (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2:ℤ) ∣
        ((X-e*Z)^2+e*u*Z^2)^2 →
       vN p (Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2) ≤ 2*m+4:=by
      intro e u hve hvu he0 hu0 hdivX hdvd_g
      have hveuZ:vN p (e*u*Z^2).natAbs=m+2:=by
       have hea:e.natAbs≠0:=inaz he0
       have hua:u.natAbs≠0:=inaz hu0
       have hZa:Z.natAbs≠0:=inaz hZ0
       simp only [natAbs_mul,natAbs_pow]
       rw [vN_mul (mnz hea hua) (pnz 2 hZa),
         vN_mul hea hua,sq,vN_mul hZa hZa,hve,hvu,hvZ]
       omega
      have hbase_ne0:(X-e*Z)^2+e*u*Z^2≠0:=by
       intro h0
       have hd:(p:ℤ)^(m+3)∣e*u*Z^2:=by
        have:e*u*Z^2=-((X-e*Z)^2):=by linarith
        rw [this];exact dvd_neg.mpr hdivX
       have hge:=(dvd_iff_ord (inaz (mnz (mnz he0 hu0) (pnz 2 hZ0)))).mp
        (indp (by simpa using hd))
       omega
      have hvbase_le:vN p ((X-e*Z)^2+e*u*Z^2).natAbs ≤ m+2:=by
       by_contra hgt;push Not at hgt
       have hd:(p:ℤ)^(m+3)∣(X-e*Z)^2+e*u*Z^2 :=
        indm (by simpa using (dvd_iff_ord (inaz hbase_ne0)).mpr hgt)
       have hd':(p:ℤ)^(m+3)∣e*u*Z^2:=by simpa using dvd_sub hd hdivX
       have hge:=(dvd_iff_ord (inaz (mnz (mnz he0 hu0) (pnz 2 hZ0)))).mp
        (indp (by simpa using hd'))
       omega
      have hvsq:vN p (((X-e*Z)^2+e*u*Z^2)^2).natAbs ≤ 2*m+4:=by
       rw [natAbs_pow,sq,vN_mul (inaz hbase_ne0) (inaz hbase_ne0)]
       omega
      have hdvd_nat:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2 ∣
        (((X-e*Z)^2+e*u*Z^2)^2).natAbs:=indp hdvd_g
      obtain ⟨k,hk⟩:=hdvd_nat
      have hne:(((X-e*Z)^2+e*u*Z^2)^2).natAbs≠0 :=
       inaz (pnz 2 hbase_ne0)
      have hg0:Int.gcd (L171 e1 e2 (X,Z)).1 (L171 e1 e2 (X,Z)).2≠0 :=
       left_ne_zero_of_mul (hk ▸ hne)
      have hk0:k≠0:=right_ne_zero_of_mul (hk ▸ hne)
      have hv:=congrArg (vN p) hk
      rw [vN_mul hg0 hk0] at hv;omega
     rcases hdiv_sq with hdiv1 | hdiv2
     ·
      refine hbound_sub hv1 (by rw [show e2-e1=-(e1-e2) by ring,natAbs_neg,hm_eq])
       he1 (snz h12.symm) hdiv1 ?_
      rw [← hFsub1];exact dvd_sub (Int.gcd_dvd_left _ _) (dvd_mul_r (Int.gcd_dvd_right _ _) e1)
     ·
      refine hbound_sub hv2 hm_eq he2 (snz h12) hdiv2 ?_
      rw [← hFsub2];exact dvd_sub (Int.gcd_dvd_left _ _) (dvd_mul_r (Int.gcd_dvd_right _ _) e2)
    have hlim_le:=hlim_from_step1 hZ0 (2*m+4) hg1_le hstep1_ok
    rw [hw_eq,hlam_def]
    have hcast:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
    have hcast2:((2*m+4:ℕ):R)=2*(m:R)+4:=by push_cast;ring
    rw [hcast]
    rw [hcast2] at hlim_le
    nlinarith
   have hlim0:limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ)) *
     (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))=0:=by
    have:(fun n:ℕ=>(4:R)^(-(n:ℤ)) *
      (vN p (Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2):R))=fun _=>0:=by
     ext n;simp [(hgood_iter hpX n).2]
    rw [this];exact tendsto_const_nhds.limUnder_eq
   have hw_max:w (f (.some x y hQ)) ≤ ((2*m+6+a:R)/12)*log (p:R):=by
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact mlr (by linarith) hlogp
    · exact mlr (by linarith [Nat.cast_nonneg (α:=R) m]) hlogp
   rw [hlam_def,hlim0,mul_zero,zero_mul,zero_add]
   have hcast:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
   rw [hcast]
   linarith
 have hw23:w (1,0)=w (1,1):=by dsimp [w]
 have hw00:w (0,0)=((2*m+6+a:R)/12)*log (p:R):=by dsimp [w]
 have hw01:w (0,1)=((2*m+a:R)/12)*log (p:R):=by dsimp [w]
 have hw10:w (1,0)=(((a:R)-(m:R))/12)*log (p:R):=by dsimp [w]
 have hlam1:0 ≤ w (0,0)+w (0,1)-2*w (1,0):=by
  rw [hw00,hw01,hw10]
  have:(2*(m:R)+6+(a:R))/12+(2*(m:R)+(a:R))/12-2*(((a:R)-(m:R))/12) =
    ((m:R)+1)/2:=by ring
  nlinarith [Nat.cast_nonneg (α:=R) m]
 have hlam2:w (0,1) ≤ w (0,0):=by
  rw [hw00,hw01];nlinarith
 have hqf:=L57 (fun i=>f (P i)) w hw23 hlam1 hlam2
 have hsplit_diag:∑ i:Fin N,∑ j:Fin N,w (f (P i)-f (P j)) =
   (N:R)*w (0,0)+∑ i:Fin N,∑ j∈univ.filter (·≠i),w (f (P i-P j)):=by
  have h1:∀ i:Fin N,∑ j:Fin N,w (f (P i)-f (P j)) =
    w (0,0)+∑ j∈univ.filter (·≠i),w (f (P i-P j)):=by
   intro i
   rw [← Finset.add_sum_erase _ _ (mem_univ i),sub_self]
   congr 1
   have hfilt:univ.erase i=univ.filter (·≠i):=by
    ext j;simp [ne_comm]
   rw [hfilt]
   apply sum_congr rfl;intro j _;rw [map_sub]
  simp only [h1,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hoff_le:∑ i:Fin N,∑ j∈univ.filter (·≠i),w (f (P i-P j)) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro j hj
  have hij:i≠j:=(mem_filter.mp hj).2.symm
  exact hpt (P i-P j) (snz (fun h=>hij (hP h)))
 rw [hvD]
 have hcast:((2*m+6+a:ℕ):R)=2*(m:R)+6+(a:R):=by push_cast;ring
 rw [hcast]
 have hsum_w:((2*(m:R)+6+(a:R))/12)*log (p:R) ≤ w (0,0)+w (0,1)+2*w (1,0):=by
  rw [hw00,hw01,hw10]
  have:(2*(m:R)+6+(a:R))/12+(2*(m:R)+(a:R))/12+2*(((a:R)-(m:R))/12) =
    (2*(m:R)+6+4*(a:R))/12:=by ring
  nlinarith [Nat.cast_nonneg (α:=R) a]
 rw [hsplit_diag,hw00] at hqf
 nlinarith [sq_nonneg (N:R)]
lemma L31 {e1 e2 x1 y1 x2 y2:Q}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hP:(L179 e1 e2).Nonsingular x1 y1) (hQ:(L179 e1 e2).Nonsingular x2 y2)
  (hxy:¬ (x1=x2∧y1=(L179 e1 e2).negY x2 y2)) :
  let ℓ:=(L179 e1 e2).slope x1 x2 y1 y2
  let x3:=(L179 e1 e2).addX x1 x2 ℓ
  let y3:=-((L179 e1 e2).addY x1 x2 y1 ℓ)
  let u1:=x1-e1
  let u2:=x2-e1
  let u3:=x3-e1
  let μ:=y1 - ℓ*u1
  let d:=e2-e1
  y1=ℓ*u1+μ ∧
  y2=ℓ*u2+μ ∧
  y3=ℓ*u3+μ ∧
  u1+u2+u3=ℓ^2-e1+d ∧
  u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ) ∧
  u1*u2*u3=μ^2:=by
 intro ℓ x3 y3 u1 u2 u3 μ d
 have heq1:y1^2=(u1+e1)*u1*(u1-d):=by
  have:=(L39 he1 h2 h12 x1 y1).mp hP
  dsimp [u1,d];linear_combination this
 have heq2:y2^2=(u2+e1)*u2*(u2-d):=by
  have:=(L39 he1 h2 h12 x2 y2).mp hQ
  dsimp [u2,d];linear_combination this
 have hy1:y1=ℓ*u1+μ:=by dsimp [μ];ring
 have hy2:y2=ℓ*u2+μ:=by
  by_cases hx:x1=x2
  ·
   have hy:y1=y2:=by
    have h12':y1^2=y2^2:=by rw [heq1,heq2,show u1=u2 by dsimp [u1,u2];rw [hx]]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12' with h | h
    · exact h
    · exfalso;apply hxy;rw [L152];exact ⟨hx,h⟩
   dsimp [u1,u2,μ];rw [hx,hy];ring
  have hdu:u2-u1≠0:=by dsimp [u1,u2];intro h;apply hx;linarith
  have hℓ:ℓ=(y1-y2)/(x1-x2):=slope_of_X_ne hx
  have hℓu:ℓ*(u2-u1)=y2-y1:=by
   rw [hℓ];dsimp [u1,u2]
   have hx':x1-x2≠0:=snz hx
   field_simp [hx'];ring
  dsimp [μ];linarith
 have hy3:y3=ℓ*u3+μ:=by
  dsimp [y3,addY,negAddY,negY,
   addX,L179,u1,u3,x3,μ];ring
 have hv1:u1+u2+u3=ℓ^2-e1+d:=by
  dsimp [u1,u2,u3,x3,addX,L179,d];ring
 have hv2:u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ):=by
  by_cases hx:x1=x2
  ·
   have hyne:y1≠(L179 e1 e2).negY x2 y2:=fun h=>hxy ⟨hx,h⟩
   have hy:y1=y2:=by
    have h12':y1^2=y2^2:=by rw [heq1,heq2,show u1=u2 by dsimp [u1,u2];rw [hx]]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12' with h | h
    · exact h
    · exfalso;exact hyne (by rw [L152];exact h)
   have hℓ:ℓ=(3*x1^2+2*(-(e1+e2))*x1+e1*e2)/(2*y1):=by
    have h1:=slope_of_Y_ne hx hyne
    rw [L152] at h1
    dsimp [ℓ];rw [h1];simp only [L179,zero_mul,sub_zero,sub_neg_eq_add]
    congr 1;ring
   have hy10:y1≠0:=fun h0=>hyne (by rw [L152,← hy,h0,neg_zero])
   have htan:2*y1*ℓ=3*u1^2+2*(e1-d)*u1-e1*d:=by
    have h2y:2*y1≠0:=mnz two_ne_zero hy10
    have h1':ℓ*(2*y1)=3*x1^2+2*(-(e1+e2))*x1+e1*e2:=by
     rw [hℓ];exact div_mul_cancel₀ _ h2y
    dsimp [u1,d]
    linear_combination h1'
   have hu21:u2=u1:=by dsimp [u1,u2];rw [hx]
   rw [hu21] at hv1 ⊢
   linear_combination htan+(2*u1)*hv1-(2*ℓ)*hy1
  have hdu:u2-u1≠0:=by dsimp [u1,u2];intro h;apply hx;linarith
  have hdiff:(u2-u1)*(u1^2+u1*u2+u2^2+(e1-d)*(u1+u2)-e1*d - ℓ^2*(u1+u2)-2*ℓ*μ)=0:=by
   linear_combination -heq2+heq1+(y2+y1)*(hy2-hy1)+ℓ*(u2-u1)*(hy2+hy1)
  have hq:u1^2+u1*u2+u2^2+(e1-d)*(u1+u2)-e1*d - ℓ^2*(u1+u2)-2*ℓ*μ=0 :=
   (mul_eq_zero.mp hdiff).resolve_left hdu
  linear_combination -hq+(u1+u2)*hv1
 have hv3:u1*u2*u3=μ^2:=by
  linear_combination -heq1+(y1+ℓ*u1+μ)*hy1-u1^2*hv1+u1*hv2
 exact ⟨hy1,hy2,hy3,hv1,hv2,hv3⟩
lemma L64 {e1 d ℓ μ u1 u2 u3 y1 y2:Q}
  (hy1:y1=ℓ*u1+μ) (hy2:y2=ℓ*u2+μ)
  (hv2:u1*u2+u2*u3+u3*u1=-(e1*d+2*ℓ*μ))
  (hv3:u1*u2*u3=μ^2) (hu1:u1≠0) (hu2:u2≠0) (hμ:μ≠0) :
  y1/u1+y2/u2=-(e1*d+u1*u2)/μ:=by
 field_simp [hu1,hu2,hμ]
 have h1:(y1*u2+y2*u1)*μ*u3=-(e1*d+u1*u2)*(u1*u2)*u3:=by
  linear_combination (μ*u2*u3)*hy1+(μ*u1*u3)*hy2+(u1*u2*u3)*hv2-(u3*(u1+u2))*hv3
 have hu3:u3≠0:=fun h0=>hμ (sq_eq_zero_iff.mp (by rw [← hv3,h0,mul_zero]))
 exact mul_right_cancel₀ hu3 (by linear_combination h1)
lemma L7 {p:ℕ} [Fact p.Prime] {a b:Z}
  (ha:¬ (p:Z)∣a) (hb:¬ (p:Z)∣b):¬ (p:Z)∣a*b:=fun hd =>
 ((prime_iff_prime_int.mp Fact.out).dvd_or_dvd hd).elim ha hb
lemma L29 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (hp2:p≠2) (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hv1:vN p e1.natAbs=0) (hv2:vN p e2.natAbs=0)
  (hm:1 ≤ vN p (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  let m:=vN p (e1-e2).natAbs
  let k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
  (1/2:R)*L149 ((k0:R)/(2*(m:R)))*(2*(m:R))*log (p:R) ≤
   lamP e1 e2 p (.some x y hP):=by
 intro m k0
 have hp:p.Prime:=Fact.out
 have hpZ:Prime (p:ℤ):=prime_iff_prime_int.mp hp
 have hlogp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast hp.one_lt.le)
 have hmpos:(0:R) < (m:R):=cast_pos.mpr hm
 have hm0:(m:R)≠0:=hmpos.ne'
 have hnd1:¬ (p:ℤ)∣e1:=fun hd=>by
  have:=ord_pos_of_dvd (inaz he1) (indp hd);omega
 have hnd2:¬ (p:ℤ)∣e2:=fun hd=>by
  have:=ord_pos_of_dvd (inaz he2) (indp hd);omega
 have hnd2_int:¬ (p:ℤ)∣2:=fun hd=>by
  have hdN:p∣2:=natCast_dvd_natCast.mp hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp hdN)
 have hnd4:¬ (p:ℤ)∣4:=fun hd=>hnd2_int (hpZ.dvd_of_dvd_pow (show (p:ℤ)∣2^2 by simpa using hd))
 have hvD:vN p (L163 e1 e2).natAbs=2*m:=by
  have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have h1a:e1.natAbs≠0:=inaz he1
  have h2a:e2.natAbs≠0:=inaz he2
  have h12a:(e1-e2).natAbs≠0:=inaz (snz h12)
  have hv16:vN p 16=0:=vN_zero (fun hd =>
   hp2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd))))
  have hpow2:∀ {n:ℕ},n≠0→ vN p (n^2)=2*vN p n:=fun hn=>by
   rw [sq,vN_mul hn hn];omega
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a)) (pnz 2 h12a),
    vN_mul (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a),
    vN_mul (by norm_num) (pnz 2 h1a),
    hv16,hpow2 h1a,hpow2 h2a,hpow2 h12a,hv1,hv2]
  omega
 let T:ℕ→ℕ:=fun k=>if 2*k ≤ m then 2*k else 2*m-2*k
 let ψ:ℕ→R:=fun k=>(k:R)*(2*(m:R)-(k:R))/(2*(m:R))
 have hψ_step:∀ k:ℕ,k ≤ m→4*ψ k - ψ (T k)=2*(k:R):=by
  intro k hkm
  dsimp only [T,ψ]
  split_ifs with h2k
  · push_cast;field_simp [hm0];ring
  ·
   have hle:2*k ≤ 2*m:=by omega
   rw [cast_sub hle];push_cast;field_simp [hm0];ring
 let kv:ℤ→ℤ→ℕ:=fun A B=>if A-e1*B=0 then m else min m (vN p (A-e1*B).natAbs)
 have h1step:∀ {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B
   let G:=dupG e1 e2 A B
   let g:=Int.gcd F G
   g≠0∧vN p g=2*kv A B∧kv (F/(g:ℤ)) (G/(g:ℤ))=T (kv A B):=by
  intro A B hcop F G g
  have hAB_ne:A≠0∨B≠0:=by
   by_contra h;push Not at h
   have:Int.gcd A B=0:=by rw [h.1,h.2];rfl
   have h1:=isCoprime_iff_gcd_eq_one.mp hcop
   omega
  have h1q:(e1:Q)≠0:=icnz he1
  have h2q:(e2:Q)≠0:=icnz he2
  have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
  have hFG_ne:F≠0∨G≠0:=by
   have hne:=L99 h1q h2q h12q
    (by rcases hAB_ne with h | h <;> [left;right] <;> exact icnz h) (X:=(A:Q)) (Z:=(B:Q))
   have hm1:=L142 (castRingHom Q) e1 e2 A B 1
   simp only [L129,L130,coe_castRingHom] at hm1
   rw [hm1] at hne
   rcases hne with h | h <;> [left;right] <;> exact fun h0=>h (by simp [F,G,L171,h0])
  have hg0:g≠0:=(gcd_pos_iff.mpr hFG_ne).ne'
  set U:ℤ:=A-e1*B
  have hF_eq:F=(U^2+2*e1*B*U+e1*(e1-e2)*B^2)^2:=by
   dsimp [F,dupF,U];ring
  have hG_eq:G=4*A*B*U*(U+(e1-e2)*B):=by
   dsimp [G,dupG,U];ring
  have hFsubG:F-e1*G=(U^2-e1*(e1-e2)*B^2)^2:=by
   dsimp [F,G,dupF,dupG,U];ring
  by_cases hU0:¬ (p:ℤ)∣U
  ·
   have hkv0:kv A B=0:=by
    have hUne:U≠0:=fun h0=>hU0 (h0 ▸ dvd_zero _)
    dsimp [kv];rw [if_neg hUne,vN_zero (fun hd=>hU0 (indm hd)),min_eq_right (Nat.zero_le _)]
   have hp_e12:(p:ℤ)∣e1-e2:=indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz (snz h12))).mpr hm)
   have hnd_Fsub:¬ (p:ℤ)∣F-e1*G:=by
    rw [hFsubG];intro hd
    have hb:=hpZ.dvd_of_dvd_pow hd
    have h2':(p:ℤ)∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r hp_e12 e1) _
    have hU2:(p:ℤ)∣U^2:=by simpa using dvd_add hb h2'
    exact hU0 (hpZ.dvd_of_dvd_pow hU2)
   have hnd_g:¬ (p:ℤ)∣(g:ℤ):=fun hd =>
    hnd_Fsub (dvd_trans hd (dvd_sub (Int.gcd_dvd_left F G) (dvd_mul_r (Int.gcd_dvd_right F G) e1)))
   have hvg0:vN p g=0:=vN_zero (fun hd=>hnd_g (natCast_dvd_natCast.mpr hd))
   have hnd_next:¬ (p:ℤ)∣F/(g:ℤ)-e1*(G/(g:ℤ)):=by
    intro hd;apply hnd_Fsub
    have hmul:(g:ℤ)*(F/(g:ℤ)-e1*(G/(g:ℤ)))=F-e1*G:=by
     rw [mul_sub,mul_ediv_cancel' (Int.gcd_dvd_left F G),← mul_assoc,mul_comm (g:ℤ) e1,mul_assoc,
       mul_ediv_cancel' (Int.gcd_dvd_right F G)]
    rw [← hmul];exact dvd_mul_r hd _
   have hkv_next:kv (F/(g:ℤ)) (G/(g:ℤ))=0:=by
    have hne:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>hnd_next (h0 ▸ dvd_zero _)
    dsimp [kv];rw [if_neg hne,vN_zero (fun hd=>hnd_next (indm hd)),min_eq_right (Nat.zero_le _)]
   refine ⟨hg0,by rw [hvg0,hkv0],by rw [hkv_next,hkv0];simp [T]⟩
  push Not at hU0
  have hndB:¬ (p:ℤ)∣B:=by
   intro hdB
   have hdA:(p:ℤ)∣A:=by
    have:A=U+e1*B:=by dsimp [U];ring
    rw [this];exact dvd_add hU0 (dvd_mul_r hdB e1)
   exact hpZ.not_isUnit (hcop.isUnit_of_dvd' hdA hdB)
  have hndA:¬ (p:ℤ)∣A:=by
   intro hdA
   have:(p:ℤ)∣e1*B:=by
    have h1:e1*B=A-U:=by dsimp [U];ring
    rw [h1];exact dvd_sub hdA hU0
   exact L7 hnd1 hndB this
  have hB0:B≠0:=fun h=>hndB (h ▸ dvd_zero _)
  have hA0:A≠0:=fun h=>hndA (h ▸ dvd_zero _)
  have hvB:vN p B.natAbs=0:=vN_zero (fun hd=>hndB (indm hd))
  have hvA:vN p A.natAbs=0:=vN_zero (fun hd=>hndA (indm hd))
  have hv_e12B:vN p (e1*(e1-e2)*B^2).natAbs=m:=by
   have h1a:=inaz he1
   have h12a:=inaz (snz h12)
   have hBa:=inaz hB0
   simp only [natAbs_mul,natAbs_pow]
   rw [vN_mul (mnz h1a h12a) (pnz 2 hBa),
     vN_mul h1a h12a,sq,vN_mul hBa hBa,hv1,hvB]
   omega
  have hmul_sub:(g:ℤ)*(F/(g:ℤ)-e1*(G/(g:ℤ)))=F-e1*G:=by
   rw [mul_sub,mul_ediv_cancel' (Int.gcd_dvd_left F G),← mul_assoc,mul_comm (g:ℤ) e1,mul_assoc,
     mul_ediv_cancel' (Int.gcd_dvd_right F G)]
  by_cases hpmU:(p:ℤ)^m∣U
  ·
   have hkvm:kv A B=m:=by
    dsimp [kv];split_ifs with h0
    · rfl
    · exact min_eq_left ((dvd_iff_ord (inaz h0)).mp (indp (by simpa using hpmU)))
   have hp_m1_U2:(p:ℤ)^(m+1)∣U^2:=by
    obtain ⟨q,hq⟩:=hpmU
    exact ⟨(p:ℤ)^(m-1)*q^2,by
     rw [hq];have:m+1+(m-1)=2*m:=by omega
     calc
      ((p:ℤ)^m*q)^2=(p:ℤ)^(2*m)*q^2:=by ring
      _ = (p:ℤ)^(m+1+(m-1))*q^2:=by rw [this]
      _ = (p:ℤ)^(m+1)*((p:ℤ)^(m-1)*q^2):=by rw [pow_add];ring⟩
   have hbase_ne0:U^2-e1*(e1-e2)*B^2≠0:=by
    intro h0
    have hd:(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by rw [← sub_eq_zero.mp h0];exact hp_m1_U2
    have hge:=(dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mp
     (indp (by simpa using hd))
    omega
   have hvbase:vN p (U^2-e1*(e1-e2)*B^2).natAbs=m:=by
    apply le_antisymm
    ·
     by_contra hgt;push Not at hgt
     have hd:(p:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz hbase_ne0)).mpr hgt)
     have hd':(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by simpa using dvd_sub hp_m1_U2 hd
     have hge:=(dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mp
      (indp (by simpa using hd'))
     omega
    ·
     have hd1:(p:ℤ)^m∣U^2:=dvd_trans (pow_dvd_pow (p:ℤ) (by omega:m ≤ m+1)) hp_m1_U2
     have hd2:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mpr hv_e12B.ge)
     exact (dvd_iff_ord (inaz hbase_ne0)).mp (indp (by simpa using dvd_sub hd1 hd2))
   have hv_Fsub:vN p (F-e1*G).natAbs=2*m:=by
    rw [hFsubG,natAbs_pow,sq,vN_mul (inaz hbase_ne0) (inaz hbase_ne0),hvbase];omega
   have hp_m_e12:(p:ℤ)^m∣e1-e2 :=
    indm (by simpa using (dvd_iff_ord (inaz (snz h12))).mpr le_rfl)
   have hpm_F:(p:ℤ)^(2*m)∣F:=by
    rw [hF_eq]
    have hU2:(p:ℤ)^m∣U^2:=by
     obtain ⟨q,hq⟩:=hpmU;exact ⟨(p:ℤ)^m*q^2,by rw [hq];ring⟩
    have h1:(p:ℤ)^m∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
     dvd_add (dvd_add hU2 (dvd_mul_r hpmU _))
      (dvd_mul_l (dvd_mul_r hp_m_e12 e1) _)
    obtain ⟨q,hq⟩:=h1;exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
   have hpm_G:(p:ℤ)^(2*m)∣G:=by
    rw [hG_eq]
    have h2':(p:ℤ)^m∣U+(e1-e2)*B:=dvd_add hpmU (dvd_mul_l hp_m_e12 B)
    obtain ⟨q1,hq1⟩:=hpmU;obtain ⟨q2,hq2⟩:=h2'
    exact ⟨4*A*B*q1*q2,by rw [hq2,hq1,two_mul,pow_add];ring⟩
   have hpm_g:p^(2*m)∣g:=by
    have h1:((p^(2*m):ℕ):ℤ)∣F:=by push_cast;exact hpm_F
    have h2:((p^(2*m):ℕ):ℤ)∣G:=by push_cast;exact hpm_G
    exact Int.dvd_gcd h1 h2
   have hv_g_ge:2*m ≤ vN p g:=(dvd_iff_ord hg0).mp hpm_g
   have hFsub_ne0:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 hbase_ne0
   have hnext_ne0:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>hFsub_ne0 (by rw [← hmul_sub,h0,mul_zero])
   have hv_split:=congrArg (fun z:ℤ=>vN p z.natAbs) hmul_sub
   rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hnext_ne0),hv_Fsub] at hv_split
   have hv_g_eq:vN p g=2*m:=by omega
   have hv_next0:vN p (F/(g:ℤ)-e1*(G/(g:ℤ))).natAbs=0:=by omega
   have hkv_next:kv (F/(g:ℤ)) (G/(g:ℤ))=0:=by
    dsimp [kv];rw [if_neg hnext_ne0,hv_next0,min_eq_right (Nat.zero_le _)]
   refine ⟨hg0,by rw [hv_g_eq,hkvm],?_⟩
   rw [hkv_next,hkvm];dsimp [T];rw [if_neg (by omega)];omega
  have hU_ne0:U≠0:=fun h0=>hpmU (h0 ▸ dvd_zero _)
  set k:=vN p U.natAbs
  have hk_pos:1 ≤ k:=ord_pos_of_dvd (inaz hU_ne0) (indp hU0)
  have hk_lt:k < m:=by
   by_contra hge;push Not at hge
   exact hpmU (indm (by simpa using (dvd_iff_ord (inaz hU_ne0)).mpr hge))
  have hkv_eq:kv A B=k:=by dsimp [kv];rw [if_neg hU_ne0,min_eq_right hk_lt.le]
  have hU2_ne0:U+(e1-e2)*B≠0:=by
   intro h0
   have hd:(p:ℤ)^m∣U:=by
    have:U=-((e1-e2)*B):=by linarith
    rw [this];exact dvd_neg.mpr (dvd_mul_l (indm (by simpa using (dvd_iff_ord (inaz (snz h12))).mpr le_rfl)) B)
   exact hpmU hd
  have hv_U2:vN p (U+(e1-e2)*B).natAbs=k:=by
   have hp_m_eB:(p:ℤ)^m∣(e1-e2)*B :=
    dvd_mul_l (indm (by simpa using (dvd_iff_ord (inaz (snz h12))).mpr le_rfl)) B
   have hpk_U:(p:ℤ)^k∣U:=indm (by simpa using (dvd_iff_ord (inaz hU_ne0)).mpr le_rfl)
   apply le_antisymm
   ·
    by_contra hgt;push Not at hgt
    have hd1:(p:ℤ)^(k+1)∣U+(e1-e2)*B :=
     indm (by simpa using (dvd_iff_ord (inaz hU2_ne0)).mpr hgt)
    have hd2:(p:ℤ)^(k+1)∣(e1-e2)*B:=dvd_trans (pow_dvd_pow _ (by omega:k+1 ≤ m)) hp_m_eB
    have hdU:(p:ℤ)^(k+1)∣U:=by simpa using dvd_sub hd1 hd2
    have:=(dvd_iff_ord (inaz hU_ne0)).mp (indp (by simpa using hdU))
    omega
   ·
    exact (dvd_iff_ord (inaz hU2_ne0)).mp
     (indp (by simpa using dvd_add hpk_U (dvd_trans (pow_dvd_pow _ hk_lt.le) hp_m_eB)))
  have hvG:vN p G.natAbs=2*k:=by
   rw [hG_eq]
   have hv4:vN p (4:ℤ).natAbs=0:=vN_zero (fun hd=>hnd4 (indm hd))
   have h4a:(4:ℤ).natAbs≠0:=by norm_num
   have hAa:=inaz hA0
   have hBa:=inaz hB0
   have hUa:=inaz hU_ne0
   have hU2a:=inaz hU2_ne0
   simp only [natAbs_mul]
   rw [vN_mul (mnz (mnz (mnz h4a hAa) hBa) hUa) hU2a,
     vN_mul (mnz (mnz h4a hAa) hBa) hUa,
     vN_mul (mnz h4a hAa) hBa,
     vN_mul h4a hAa,hv4,hvA,hvB,hv_U2]
   omega
  have hpk_U:(p:ℤ)^k∣U:=indm (by simpa using (dvd_iff_ord (inaz hU_ne0)).mpr le_rfl)
  have hpk_e:(p:ℤ)^k∣e1*(e1-e2)*B^2 :=
   indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mpr (by omega))
  have hp2k_F:(p:ℤ)^(2*k)∣F:=by
   rw [hF_eq]
   have h1:(p:ℤ)^k∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
    dvd_add (dvd_add (by obtain ⟨q,hq⟩:=hpk_U;exact ⟨(p:ℤ)^k*q^2,by rw [hq];ring⟩)
     (dvd_mul_r hpk_U _)) hpk_e
   obtain ⟨q,hq⟩:=h1;exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
  have hG_ne0:G≠0:=by rw [hG_eq];exact mnz (mnz (mnz (mnz (by norm_num) hA0) hB0) hU_ne0) hU2_ne0
  have hp2k_G:(p:ℤ)^(2*k)∣G :=
   indm (by simpa using (dvd_iff_ord (inaz hG_ne0)).mpr hvG.ge)
  have hv_g_ge:2*k ≤ vN p g:=by
   have h1:((p^(2*k):ℕ):ℤ)∣F:=by push_cast;exact hp2k_F
   have h2:((p^(2*k):ℕ):ℤ)∣G:=by push_cast;exact hp2k_G
   exact (dvd_iff_ord hg0).mp (Int.dvd_gcd h1 h2)
  have hv_g_le:vN p g ≤ 2*k:=by
   obtain ⟨q,hq⟩:=indp (Int.gcd_dvd_right F G)
   have hq0:q≠0:=right_ne_zero_of_mul (hq ▸ inaz hG_ne0)
   have hv:=congrArg (vN p) hq
   rw [hvG,vN_mul hg0 hq0] at hv;omega
  have hv_g_eq:vN p g=2*k:=le_antisymm hv_g_le hv_g_ge
  have hv_U2sq:vN p (U^2).natAbs=2*k:=by
   rw [natAbs_pow,sq,vN_mul (inaz hU_ne0) (inaz hU_ne0)];omega
  have hkv_next:kv (F/(g:ℤ)) (G/(g:ℤ))=T k:=by
   by_cases h2k_lt:2*k < m
   ·
    have hbase_ne0:U^2-e1*(e1-e2)*B^2≠0:=by
     intro h0
     have:vN p (U^2).natAbs=vN p (e1*(e1-e2)*B^2).natAbs:=by
      rw [sub_eq_zero.mp h0]
     omega
    have hvbase:vN p (U^2-e1*(e1-e2)*B^2).natAbs=2*k:=by
     have hd2k_U2:(p:ℤ)^(2*k)∣U^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (pnz 2 hU_ne0))).mpr hv_U2sq.ge)
     have hdm_e:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mpr hv_e12B.ge)
     apply le_antisymm
     ·
      by_contra hgt;push Not at hgt
      have hd1:(p:ℤ)^(2*k+1)∣U^2-e1*(e1-e2)*B^2 :=
       indm (by simpa using (dvd_iff_ord (inaz hbase_ne0)).mpr hgt)
      have hd2:(p:ℤ)^(2*k+1)∣e1*(e1-e2)*B^2:=dvd_trans (pow_dvd_pow _ (by omega:2*k+1 ≤ m)) hdm_e
      have hdU2:(p:ℤ)^(2*k+1)∣U^2:=by simpa using dvd_add hd1 hd2
      have:=(dvd_iff_ord (inaz (pnz 2 hU_ne0))).mp (indp (by simpa using hdU2))
      omega
     ·
      exact (dvd_iff_ord (inaz hbase_ne0)).mp
       (indp (by simpa using dvd_sub hd2k_U2 (dvd_trans (pow_dvd_pow _ h2k_lt.le) hdm_e)))
    have hFsub_ne0:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 hbase_ne0
    have hnext_ne0:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>hFsub_ne0 (by rw [← hmul_sub,h0,mul_zero])
    have hv_Fsub:vN p (F-e1*G).natAbs=4*k:=by
     rw [hFsubG,natAbs_pow,sq,vN_mul (inaz hbase_ne0) (inaz hbase_ne0),hvbase];omega
    have hv_split:=congrArg (fun z:ℤ=>vN p z.natAbs) hmul_sub
    rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hnext_ne0),hv_Fsub,hv_g_eq] at hv_split
    dsimp [kv,T];rw [if_neg hnext_ne0,if_pos h2k_lt.le];omega
   by_cases h2k_eq:2*k=m
   ·
    have hdm_U2:(p:ℤ)^m∣U^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (pnz 2 hU_ne0))).mpr (by omega))
    have hdm_e:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mpr hv_e12B.ge)
    have hd2m:(p:ℤ)^(2*m)∣F-e1*G:=by
     rw [hFsubG];obtain ⟨q,hq⟩:=dvd_sub hdm_U2 hdm_e
     exact ⟨q^2,by rw [hq,pow_mul,mul_pow];ring⟩
    dsimp [kv,T];rw [if_pos h2k_eq.le]
    split_ifs with hnext0
    · omega
    have hv_Fsub_ge:2*m ≤ vN p (F-e1*G).natAbs :=
     (dvd_iff_ord (inaz (by rw [← hmul_sub];exact mnz (natCast_ne_zero.mpr hg0) hnext0))).mp
      (indp (by simpa using hd2m))
    have hv_split:=congrArg (fun z:ℤ=>vN p z.natAbs) hmul_sub
    rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hnext0),hv_g_eq] at hv_split
    omega
   have h2k_gt:m < 2*k:=by omega
   have hbase_ne0:U^2-e1*(e1-e2)*B^2≠0:=by
    intro h0
    have:vN p (U^2).natAbs=vN p (e1*(e1-e2)*B^2).natAbs:=by rw [sub_eq_zero.mp h0]
    omega
   have hvbase:vN p (U^2-e1*(e1-e2)*B^2).natAbs=m:=by
    have hd_U2:(p:ℤ)^(m+1)∣U^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (pnz 2 hU_ne0))).mpr (by omega))
    have hdm_e:(p:ℤ)^m∣e1*(e1-e2)*B^2 :=
     indm (by simpa using (dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mpr hv_e12B.ge)
    apply le_antisymm
    ·
     by_contra hgt;push Not at hgt
     have hd1:(p:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2 :=
      indm (by simpa using (dvd_iff_ord (inaz hbase_ne0)).mpr hgt)
     have hd2:(p:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by simpa using dvd_sub hd_U2 hd1
     have:=(dvd_iff_ord (inaz (mnz (mnz he1 (snz h12)) (pnz 2 hB0)))).mp
      (indp (by simpa using hd2))
     omega
    ·
     exact (dvd_iff_ord (inaz hbase_ne0)).mp
      (indp (by simpa using dvd_sub (dvd_trans (pow_dvd_pow _ (by omega:m ≤ m+1)) hd_U2) hdm_e))
   have hFsub_ne0:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 hbase_ne0
   have hnext_ne0:F/(g:ℤ)-e1*(G/(g:ℤ))≠0:=fun h0=>hFsub_ne0 (by rw [← hmul_sub,h0,mul_zero])
   have hv_Fsub:vN p (F-e1*G).natAbs=2*m:=by
    rw [hFsubG,natAbs_pow,sq,vN_mul (inaz hbase_ne0) (inaz hbase_ne0),hvbase];omega
   have hv_split:=congrArg (fun z:ℤ=>vN p z.natAbs) hmul_sub
   rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hnext_ne0),hv_Fsub,hv_g_eq] at hv_split
   dsimp [kv,T];rw [if_neg hnext_ne0,if_neg (by omega)];omega
  exact ⟨hg0,by rw [hv_g_eq,hkv_eq],by rw [hkv_next,hkv_eq]⟩
 set X:ℤ:=x.num
 set Z:ℤ:=(x.den:ℤ)
 have hZ0:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 have hcop0:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
 have hkv0_eq:kv X Z=k0:=by
  by_cases hxe1:x=(e1:Q)
  ·
   have hUX:X-e1*Z=0:=by
    have hx:(X:Q)/(Z:Q)=(e1:Q):=by dsimp [X,Z];rw [cast_natCast,num_div_den x,hxe1]
    have hx2:(X:Q)=(e1:Q)*(Z:Q):=(div_eq_iff (icnz hZ0)).mp hx
    exact sub_eq_zero.mpr (by exact_mod_cast hx2)
   dsimp [kv,k0];rw [if_pos hUX,if_pos hxe1]
  have hUX:X-e1*Z≠0:=by
   intro h0;apply hxe1
   have hx2:(X:Q)=(e1:Q)*(Z:Q):=by exact_mod_cast sub_eq_zero.mp h0
   calc
    x=(X:Q)/(Z:Q):=by dsimp [X,Z];rw [cast_natCast,num_div_den x]
    _ = (e1:Q):=(div_eq_iff (icnz hZ0)).mpr hx2
  have hq:x-(e1:Q)=((X-e1*Z:ℤ):Q)/(Z:Q):=by
   calc
    x-(e1:Q)=(X:Q)/(Z:Q)-(e1:Q):=by dsimp [X,Z];rw [cast_natCast,num_div_den x]
    _ = ((X-e1*Z:ℤ):Q)/(Z:Q):=by push_cast;field_simp [icnz hZ0]
  dsimp [kv,k0];rw [if_neg hUX,if_neg hxe1]
  rw [hq,vQ_div (icnz hUX) (icnz hZ0),
    vQ_int,vQ_int,vZ,vZ]
  by_cases hdivZ:(p:ℤ)∣Z
  ·
   have hndX:¬ (p:ℤ)∣X:=fun hd=>hpZ.not_isUnit (hcop0.isUnit_of_dvd' hd hdivZ)
   have hndU:¬ (p:ℤ)∣X-e1*Z:=fun hd=>hndX (by simpa using dvd_add hd (dvd_mul_r hdivZ e1))
   have hvU0:vN p (X-e1*Z).natAbs=0:=vN_zero (fun hd=>hndU (indm hd))
   rw [hvU0];simp
  ·
   have hvZ0:vN p Z.natAbs=0:=vN_zero (fun hd=>hdivZ (indm hd))
   rw [hvZ0];simp
 let gn:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
 let An:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).1/(gn n:ℤ)
 let Bn:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).2/(gn n:ℤ)
 have hinv:∀ n:ℕ,gn n≠0∧IsCoprime (An n) (Bn n)∧kv (An n) (Bn n) ≤ m ∧
   (4:R)^(-(n:ℤ))*(vN p (gn n):R)+(4:R)^(-(n:ℤ))*ψ (kv (An n) (Bn n))=ψ k0:=by
  intro n
  induction n with
  | zero =>
   have hg0:gn 0=1:=by simpa [gn,L130,X,Z,Int.gcd] using x.reduced
   have hA0:An 0=X:=by simp [An,L130,hg0]
   have hB0:Bn 0=Z:=by simp [Bn,L130,hg0]
   refine ⟨by omega,by rw [hA0,hB0];exact hcop0,?_,?_⟩
   · rw [hA0,hB0];dsimp [kv];split_ifs <;> [exact le_rfl;exact minLeft]
   · rw [hg0,hA0,hB0,hkv0_eq];simp
  | succ j ih =>
   rcases ih with ⟨hgj0,hcopj,hkv_le,htele⟩
   have hstep:=h1step hcopj
   rcases hstep with ⟨hgs0,hvgs,hkv_next⟩
   set gs:=Int.gcd (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j))
   have hpj_eq:L168 e1 e2 j (X,Z)=((gn j:ℤ)*An j,(gn j:ℤ)*Bn j):=by
    ext
    · exact (mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
   have hnext_eq:L168 e1 e2 (j+1) (X,Z) =
     ((gn j:ℤ)^4*dupF e1 e2 (An j) (Bn j),(gn j:ℤ)^4*dupG e1 e2 (An j) (Bn j)):=by
    rw [L129,hpj_eq]
    have:=L59 (e1:=e1) (e2:=e2) (c:=(gn j:ℤ)) (X:=An j) (Z:=Bn j) 1
    simpa [L129,L130,L171] using this
   have hgn_succ:gn (j+1)=gn j^4*gs:=by
    dsimp [gn];rw [hnext_eq,Int.gcd_mul_left,natAbs_pow,natAbs_natCast]
   have hgn_succ0:gn (j+1)≠0:=by rw [hgn_succ];exact mnz (pnz 4 hgj0) hgs0
   have hgj4_pos:0 < (gn j:ℤ)^4:=pow_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hgj0)) 4
   have hAn_succ:An (j+1)=dupF e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [An];rw [hnext_eq,hgn_succ]
    have h1:((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ):=by push_cast;rfl
    rw [h1,Int.mul_ediv_mul_of_pos _ _ hgj4_pos]
   have hBn_succ:Bn (j+1)=dupG e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [Bn];rw [hnext_eq,hgn_succ]
    have h1:((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ):=by push_cast;rfl
    rw [h1,Int.mul_ediv_mul_of_pos _ _ hgj4_pos]
   have hcop_succ:IsCoprime (An (j+1)) (Bn (j+1)):=by
    rw [hAn_succ,hBn_succ,isCoprime_iff_gcd_eq_one]
    have h1:=mul_ediv_cancel' (Int.gcd_dvd_left (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h2:=mul_ediv_cancel' (Int.gcd_dvd_right (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h3:Int.gcd ((gs:ℤ)*(dupF e1 e2 (An j) (Bn j)/(gs:ℤ)))
             ((gs:ℤ)*(dupG e1 e2 (An j) (Bn j)/(gs:ℤ))) =
      gs*Int.gcd (dupF e1 e2 (An j) (Bn j)/(gs:ℤ)) (dupG e1 e2 (An j) (Bn j)/(gs:ℤ)):=by
     rw [Int.gcd_mul_left,natAbs_natCast]
    rw [h1,h2] at h3
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hgs0) (by simpa [gs] using h3.symm)
   have hv_succ:vN p (gn (j+1))=4*vN p (gn j)+2*kv (An j) (Bn j):=by
    rw [hgn_succ,vN_mul (pnz 4 hgj0) hgs0,hvgs]
    have hpow4:vN p (gn j^4)=4*vN p (gn j):=by
     have h2:gn j^2≠0:=pnz 2 hgj0
     have h3:gn j^3≠0:=pnz 3 hgj0
     rw [show gn j^4=gn j*gn j^3 by ring,vN_mul hgj0 h3,
       show gn j^3=gn j*gn j^2 by ring,vN_mul hgj0 h2,
       show gn j^2=gn j*gn j by ring,vN_mul hgj0 hgj0];omega
    rw [hpow4]
   have hkv_succ:kv (An (j+1)) (Bn (j+1))=T (kv (An j) (Bn j)):=by
    rw [hAn_succ,hBn_succ];exact hkv_next
   have hkv_succ_le:kv (An (j+1)) (Bn (j+1)) ≤ m:=by
    rw [hkv_succ];dsimp [T];split_ifs <;> omega
   refine ⟨hgn_succ0,hcop_succ,hkv_succ_le,?_⟩
   rw [hv_succ,hkv_succ]
   push_cast
   have hstep_ψ:=hψ_step (kv (An j) (Bn j)) hkv_le
   have h4_succ:(4:R)^(-((j:ℤ)+1))=(1/4:R)*(4:R)^(-(j:ℤ)):=by
    rw [neg_add,zpow_add₀ (by norm_num:(4:R)≠0)];norm_num;ring
   rw [h4_succ]
   linear_combination htele-((1/4:R)*(4:R)^(-(j:ℤ)))*hstep_ψ
 have hlim_le:limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ))*(vN p (gn n):R)) ≤ ψ k0:=by
  have hlim:=L14 (p:=p) he1 he2 h12 (Or.inr hZ0) (X:=X) (Z:=Z)
  refine le_of_tendsto hlim (Eventually.of_forall fun n=>?_)
  have ⟨_,_,hkle,htele⟩:=hinv n
  have hψ_nn:0 ≤ ψ (kv (An n) (Bn n)):=by
   dsimp [ψ]
   have:(kv (An n) (Bn n):R) ≤ (m:R):=by exact_mod_cast hkle
   have:0 ≤ 2*(m:R)-(kv (An n) (Bn n):R):=by linarith
   positivity
  have h4nn:(0:R) ≤ (4:R)^(-(n:ℤ)):=zpow_nonneg (by norm_num) _
  nlinarith
 dsimp only [lamP,L169]
 rw [hvD]
 have hZnn:0 ≤ (1/2:R)*(vN p Z.natAbs:R)*log (p:R):=by positivity
 have hB2:(1/2:R)*L149 ((k0:R)/(2*(m:R)))*(2*(m:R)) =
   -(1/2:R)*ψ k0+(1/12:R)*((2*m:ℕ):R):=by
  dsimp [L149,ψ];push_cast;field_simp [hm0];ring
 rw [hB2];nlinarith
def L153 (p:ℕ) (B:Z) (q:Q):Prop:=q=0∨B ≤ vQ p q
lemma padicValGe_zero (p:ℕ) (B:Z):L153 p B 0:=Or.inl rfl
lemma L94 {p:ℕ} {B1 B2:Z} {q:Q} (hB:B1 ≤ B2) (hq:L153 p B2 q) :
  L153 p B1 q:=hq.imp_right (le_trans hB)
lemma L108 {p:ℕ} {B:Z} {q:Q} (hq:L153 p B q):L153 p B (-q):=by
 rcases hq with rfl | h
 · exact Or.inl neg_zero
 · exact Or.inr (by rwa [vQ_neg])
lemma L117 {p:ℕ} [Fact p.Prime] {B:Z} {a b:Q}
  (ha:L153 p B a) (hb:L153 p B b):L153 p B (a+b):=by
 by_cases hab:a+b=0
 · exact Or.inl hab
 right
 rcases ha with rfl | ha'
 · rw [zero_add] at hab ⊢;exact hb.resolve_left hab
 ·
  rcases hb with rfl | hb'
  · rwa [add_zero]
  · exact le_trans (le_min ha' hb') (padicValRat.min_le_padicValRat_add hab)
lemma L110 {p:ℕ} [Fact p.Prime] {B:Z} {a b:Q}
  (ha:L153 p B a) (hb:L153 p B b):L153 p B (a-b):=by
 rw [sub_eq_add_neg];exact L117 ha (L108 hb)
lemma L109 {p:ℕ} [Fact p.Prime] {B1 B2:Z} {a b:Q}
  (ha:L153 p B1 a) (hb:L153 p B2 b):L153 p (B1+B2) (a*b):=by
 by_cases hab:a*b=0
 · exact Or.inl hab
 right
 have ha0:a≠0:=left_ne_zero_of_mul hab
 have hb0:b≠0:=right_ne_zero_of_mul hab
 rw [vQ_mul ha0 hb0]
 exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)
lemma L84 {p:ℕ} [Fact p.Prime] {a b:Q}
  (ha:a≠0) (hb:L153 p (vQ p a+1) b) :
  a+b≠0∧vQ p (a+b)=vQ p a:=by
 rcases hb with rfl | hb'
 · exact ⟨by simpa using ha,by simp⟩
 by_cases hb_zero:b=0
 · exact ⟨by simpa [hb_zero] using ha,by simp [hb_zero]⟩
 have hab:a+b≠0:=fun h0=>by
  have:=congrArg (vQ p) (eq_neg_of_add_eq_zero_left h0)
  rw [vQ_neg] at this;omega
 have h:=vQ_add_min (p:=p) hab ha hb_zero (by omega)
 rw [min_eq_left (by omega)] at h
 exact ⟨hab,h⟩
lemma L82 {e1 e2:Z} {p δ c:ℕ} [Fact p.Prime] [NeZero c]
  (r:(RatPoint e1 e2) →+ ZMod c)
  (hpt_r:∀ (x y:Q) (hP:(ratCurve e1 e2).Nonsingular x y),
   (1/2:R)*L149 (((r (.some x y hP)).val:R)/(c:R))*(δ:R)*log (p:R) ≤
    lamP e1 e2 p (.some x y hP))
  {N:ℕ} (P:Fin N→(RatPoint e1 e2)) (hP:Injective P) :
  ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 have hlogp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast hp.one_lt.le)
 have hB2:=L34 (c:=c) (fun i:Fin N=>r (P i))
 have hsplit:∑ i:Fin N,∑ j:Fin N,L149 (((r (P i)-r (P j)).val:R)/(c:R)) =
   (N:R)*(1/6:R)+∑ i:Fin N,∑ j∈univ.filter (·≠i),
    L149 (((r (P i-P j)).val:R)/(c:R)):=by
  have h1:∀ i:Fin N,∑ j:Fin N,L149 (((r (P i)-r (P j)).val:R)/(c:R)) =
    (1/6:R)+∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by
   intro i
   rw [← Finset.add_sum_erase _ _ (mem_univ i),sub_self]
   have h0:L149 (((0:ZMod c).val:R)/(c:R))=1/6:=by simp [L149]
   rw [h0];congr 1
   have hfilt:univ.erase i=univ.filter (·≠i):=by ext j;simp [ne_comm]
   rw [hfilt];apply sum_congr rfl;intro j _;rw [map_sub]
  simp only [h1,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 rw [hsplit] at hB2
 have hscale:((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),
    (1/2:R)*L149 (((r (P i-P j)).val:R)/(c:R))*(δ:R)*log (p:R):=by
  have hfac:∑ i:Fin N,∑ j∈univ.filter (·≠i),
    (1/2:R)*L149 (((r (P i-P j)).val:R)/(c:R))*(δ:R)*log (p:R) =
    (1/2:R)*(δ:R)*log (p:R) *
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by
   rw [mul_sum];apply sum_congr rfl;intro i _
   rw [mul_sum];apply sum_congr rfl;intro j _;ring
  rw [hfac]
  have hnn:0 ≤ (1/2:R)*(δ:R)*log (p:R):=by positivity
  have hsub:(N:R)^2/(6*(c:R)^2)-(N:R)*(1/6:R) ≤
    ∑ i:Fin N,∑ j∈univ.filter (·≠i),L149 (((r (P i-P j)).val:R)/(c:R)):=by linarith
  have hmul:=mll hsub hnn
  have hlhs:(1/2:R)*(δ:R)*log (p:R)*((N:R)^2/(6*(c:R)^2)-(N:R)*(1/6:R)) =
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R):=by ring
  linarith
 refine hscale.trans (sum_le_sum fun i _=>sum_le_sum fun j hj=>?_)
 have hne:P i-P j≠0:=snz (fun h=>(mem_filter.mp hj).2 (hP h).symm)
 cases hD:P i-P j with
 | zero=>exact (hne hD).elim
 | some x y hQ=>exact hpt_r x y hQ
lemma L95 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hv1:vN p e1.natAbs=0)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y)
  (hu:x-(e1:Q)≠0) (hu_pos:0 < vQ p (x-(e1:Q)))
  (hu_lt:vQ p (x-(e1:Q)) < (vN p (e1-e2).natAbs:Z)) :
  y≠0∧vQ p (y/(x-(e1:Q)))=0 ∧
   L153 p 1 ((y/(x-(e1:Q)))^2-(e1:Q)):=by
 set u:=x-(e1:Q)
 set d:=(e2:Q)-(e1:Q)
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz h2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hd0:d≠0:=snz h12q.symm
 have hve1q:vQ p (e1:Q)=0:=by rw [vQ_int,vZ,hv1];rfl
 have hvdq:vQ p d=(vN p (e1-e2).natAbs:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have heq:y^2=(u+(e1:Q))*u*(u-d):=by
  have:=(L39 h1q h2q h12q x y).mp hP;dsimp [u,d];linear_combination this
 have ⟨hu_e1_ne,hv_ue1⟩:=L84 (p:=p) (a:=(e1:Q)) (b:=u) h1q (Or.inr (by omega))
 rw [add_comm] at hu_e1_ne hv_ue1
 have ⟨hu_d_ne,hv_ud⟩:=L84 (p:=p) (a:=u) (b:=-d) hu (Or.inr (by rw [vQ_neg,hvdq];omega))
 rw [← sub_eq_add_neg] at hu_d_ne hv_ud
 have hy0:y≠0:=fun h0=>by
  rw [h0,zero_pow two_ne_zero] at heq;exact mnz (mnz hu_e1_ne hu) hu_d_ne heq.symm
 have hval:=congrArg (vQ p) heq
 rw [sq,vQ_mul hy0 hy0,vQ_mul (mnz hu_e1_ne hu) hu_d_ne,
   vQ_mul hu_e1_ne hu,hv_ue1,hve1q,hv_ud] at hval
 have hvyu:vQ p (y/u)=0:=by rw [vQ_div hy0 hu];omega
 have hsq_diff:(y/u)^2-(e1:Q)=(u-d)-(e1:Q)*d/u:=by
  rw [div_pow,heq];field_simp [hu];ring
 have hge1:L153 p 1 ((y/u)^2-(e1:Q)):=by
  rw [hsq_diff]
  refine L110 (Or.inr (by rw [hv_ud];omega)) (Or.inr ?_)
  rw [vQ_div (mnz h1q hd0) hu,vQ_mul h1q hd0,hve1q,hvdq];omega
 exact ⟨hy0,hvyu,hge1⟩
noncomputable def L177 (e1 e2:Z) (p:ℕ) (u:Q):ℕ :=
 if u=0 then vN p (e1-e2).natAbs else min (vN p (e1-e2).natAbs) (vQ p u).toNat
lemma L166 (e1 e2:Z) (p:ℕ) (u:Q):L177 e1 e2 p u ≤ vN p (e1-e2).natAbs:=by
 dsimp [L177];split_ifs <;> [exact le_rfl;exact minLeft]
lemma L79 {e1 e2:Z} {p:ℕ} (hm:1 ≤ vN p (e1-e2).natAbs) {u:Q}
  (h:L177 e1 e2 p u=0):u≠0∧vQ p u ≤ 0:=by
 dsimp [L177] at h
 by_cases hu0:u=0
 · rw [if_pos hu0] at h;omega
 ·
  rw [if_neg hu0] at h
  exact ⟨hu0,toNat_eq_zero.mp (by omega)⟩
lemma L120 {e1 e2:Z} {p:ℕ} {u:Q}
  (hpos:0 < L177 e1 e2 p u) (hlt:L177 e1 e2 p u < vN p (e1-e2).natAbs) :
  u≠0∧vQ p u=(L177 e1 e2 p u:Z):=by
 dsimp [L177] at hpos hlt ⊢
 by_cases hu0:u=0
 · rw [if_pos hu0] at hlt;omega
 rw [if_neg hu0] at hpos hlt ⊢
 have hv_pos:0 < (vQ p u).toNat:=by omega
 have hv_nn:0 ≤ vQ p u:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have hle:(vQ p u).toNat ≤ vN p (e1-e2).natAbs:=by omega
 rw [min_eq_right hle,Int.toNat_of_nonneg hv_nn]
 exact ⟨hu0,rfl⟩
lemma L91 {e1 e2:Z} {p:ℕ} {u:Q} (hpos:0 < L177 e1 e2 p u) :
  L153 p (L177 e1 e2 p u:Z) u:=by
 by_cases hu0:u=0
 · exact Or.inl hu0
 right
 dsimp [L177] at hpos ⊢;rw [if_neg hu0] at hpos ⊢
 have hv_pos:0 < (vQ p u).toNat:=by omega
 have hv_nn:0 ≤ vQ p u:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 calc
  ((min (vN p (e1-e2).natAbs) (vQ p u).toNat:ℕ):Z)
   ≤ ((vQ p u).toNat:Z):=by exact_mod_cast minRight
  _ = vQ p u:=Int.toNat_of_nonneg hv_nn
lemma L25 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (hp2:p≠2) (he1:e1≠0) (he2:e2≠0) (he12:e1≠e2)
  (hv1:vN p e1.natAbs=0) (hm:1 ≤ vN p (e1-e2).natAbs)
  {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
  (hP1:(ratCurve e1 e2).Nonsingular x1 y1)
  (hP2:(ratCurve e1 e2).Nonsingular x2 y2)
  (hP3:(ratCurve e1 e2).Nonsingular x3 y3)
  (hy1:y1=ℓ*(x1-(e1:Q))+μ) (hy2:y2=ℓ*(x2-(e1:Q))+μ) (hy3:y3=ℓ*(x3-(e1:Q))+μ)
  (hv1_v:(x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)))
  (hv2_v:(x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
   -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ))
  (hv3_v:(x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2)
  (hk12:L177 e1 e2 p (x1-(e1:Q)) ≤ L177 e1 e2 p (x2-(e1:Q)))
  (hk23:L177 e1 e2 p (x2-(e1:Q)) ≤ L177 e1 e2 p (x3-(e1:Q))) :
  let m:=vN p (e1-e2).natAbs
  let u1:=x1-(e1:Q);let u2:=x2-(e1:Q);let u3:=x3-(e1:Q)
  let k:=L177 e1 e2 p
  (k u1=0∧k u2=0∧k u3=0) ∨
  (k u1=0∧0 < k u2∧k u2=k u3∧(k u2 < m→u2≠0∧u3≠0∧L153 p 1 (y2/u2+y3/u3))) ∨
  (0 < k u1∧k u3 < m∧k u1+k u2=k u3∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0) ∧
   L153 p 1 (y1/u1+y3/u3)∧L153 p 1 (y2/u2+y3/u3)) ∨
  (0 < k u1∧k u3 < m∧k u1+k u2+k u3=2*m∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0) ∧
   (y1/u1+y3/u3≠0∧vQ p (y1/u1+y3/u3)=0) ∧
   (y2/u2+y3/u3≠0∧vQ p (y2/u2+y3/u3)=0)) ∨
  (0 < k u1∧k u2 < m∧k u3=m∧k u1+k u2=m∧u1≠0∧u2≠0 ∧
   (y1/u1+y2/u2≠0∧vQ p (y1/u1+y2/u2)=0)):=by
 intro m u1 u2 u3 k
 change k u1 ≤ k u2 at hk12
 change k u2 ≤ k u3 at hk23
 change u1*u2*u3=μ^2 at hv3_v
 set d:=(e2:Q)-(e1:Q)
 have hp:p.Prime:=Fact.out
 have h1q:(e1:Q)≠0:=icnz he1
 have hd0:d≠0:=snz (fun h=>he12 (cast_injective h.symm))
 have hve1q:vQ p (e1:Q)=0:=by rw [vQ_int,vZ,hv1];rfl
 have hvdq:vQ p d=(m:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have hve1d:vQ p ((e1:Q)*d)=(m:Z):=by rw [vQ_mul h1q hd0,hve1q,hvdq,zero_add]
 have hv2q:vQ p (2:Q)=0:=by
  rw [show (2:Q)=((2:Z):Q) by rfl,vQ_int,vZ]
  exact_mod_cast vN_zero (fun hd=>hp2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp hd))
 have hk_le_m:∀ u,k u ≤ m:=L166 e1 e2 p
 have hk_eq0:∀ {u},k u=0→u≠0∧vQ p u ≤ 0:=L79 hm
 have hk_mid:∀ {u},0 < k u→k u < m→u≠0∧vQ p u=(k u:Z):=L120
 have hk_ge:∀ {u},0 < k u→L153 p (k u:Z) u:=L91
 have hμ_val:u1≠0→u2≠0→u3≠0→μ≠0∧2*vQ p μ=vQ p u1+vQ p u2+vQ p u3:=by
  intro h1 h2 h3
  have hμ0:μ≠0:=fun h0=>mnz (mnz h1 h2) h3 (by rw [hv3_v,h0,zero_pow two_ne_zero])
  have hv:=congrArg (vQ p) hv3_v
  rw [sq,vQ_mul hμ0 hμ0,vQ_mul (mnz h1 h2) h3,vQ_mul h1 h2] at hv
  exact ⟨hμ0,by omega⟩
 have hℓ_bound:∀ {B:Z},B ≤ 0→L153 p B u1→L153 p B u2→L153 p B u3 →
   ℓ=0∨B ≤ 2*vQ p ℓ:=by
  intro B hB0 h1 h2 h3
  by_cases hℓ0:ℓ=0
  · exact Or.inl hℓ0
  right
  have hsq:ℓ^2=u1+u2+u3+(e1:Q)-d:=by linear_combination -hv1_v
  have hge:=L110 (L117 (L117 (L117 h1 h2) h3) (Or.inr (by rw [hve1q];exact hB0)))
   (Or.inr (by rw [hvdq];omega))
  rw [← hsq] at hge
  have hge':=hge.resolve_left (pnz 2 hℓ0)
  rw [sq,vQ_mul hℓ0 hℓ0] at hge';omega
 have hno_jump:∀ (hu1:u1≠0) (hu2:u2≠0),vQ p u1 ≤ 0 →
   vQ p u1+vQ p u2 < (m:Z) →
   L153 p (max (vQ p u1) (vQ p u2)+1) u3 →
   L153 p (min (vQ p u1) (vQ p u2)) u3 →
   False:=by
  intro hu1 hu2 hvu1_le hsum_lt hvu3_gt hvu3_min
  have h12_ne:u1*u2≠0:=mnz hu1 hu2
  have h12_v:vQ p (u1*u2)=vQ p u1+vQ p u2:=vQ_mul hu1 hu2
  have hrest:L153 p (vQ p (u1*u2)+1) (u2*u3+u3*u1+(e1:Q)*d):=by
   refine L117 (L117 ?_ ?_) (Or.inr (by rw [hve1d,h12_v];omega))
   · exact L94 (by rw [h12_v];omega) (L109 (Or.inr le_rfl) hvu3_gt)
   · exact L94 (by rw [h12_v];omega) (L109 hvu3_gt (Or.inr le_rfl))
  have h2ℓμ_eq:-(2*ℓ*μ)=u1*u2+(u2*u3+u3*u1+(e1:Q)*d):=by linear_combination -hv2_v
  have ⟨h2ℓμ_ne,h2ℓμ_v⟩:=L84 h12_ne hrest
  rw [← h2ℓμ_eq] at h2ℓμ_ne h2ℓμ_v
  rw [neg_ne_zero] at h2ℓμ_ne
  rw [vQ_neg,h12_v] at h2ℓμ_v
  have hℓ_ne:ℓ≠0:=fun h0=>h2ℓμ_ne (by rw [h0];ring)
  have hμ_ne:μ≠0:=fun h0=>h2ℓμ_ne (by rw [h0];ring)
  have hu3_ne:u3≠0:=fun h0=>hμ_ne (sq_eq_zero_iff.mp (by rw [← hv3_v,h0,mul_zero]))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1 hu2 hu3_ne
  have hv3_gt':max (vQ p u1) (vQ p u2)+1 ≤ vQ p u3:=hvu3_gt.resolve_left hu3_ne
  rw [vQ_mul (mnz two_ne_zero hℓ_ne) hμ_ne,vQ_mul two_ne_zero hℓ_ne,hv2q,zero_add] at h2ℓμ_v
  have h2vℓ:=(hℓ_bound (B:=min (vQ p u1) (vQ p u2)) (by omega)
   (Or.inr minLeft) (Or.inr minRight) hvu3_min).resolve_left hℓ_ne
  omega
 by_cases hk1_0:k u1=0
 ·
  obtain ⟨hu1_ne,hvu1_le⟩:=hk_eq0 hk1_0
  by_cases hk2_0:k u2=0
  ·
   obtain ⟨hu2_ne,hvu2_le⟩:=hk_eq0 hk2_0
   left;refine ⟨hk1_0,hk2_0,?_⟩
   by_contra hk3_ne
   have hk3_pos:0 < k u3:=Nat.pos_of_ne_zero hk3_ne
   have hge1:L153 p 1 u3:=L94 (by omega:(1:Z) ≤ (k u3:Z)) (hk_ge hk3_pos)
   exact hno_jump hu1_ne hu2_ne hvu1_le (by omega) (L94 (by omega) hge1) (L94 (by omega) hge1)
  have hk2_pos:0 < k u2:=Nat.pos_of_ne_zero hk2_0
  right;left
  have hk23_eq:k u2=k u3:=by
   apply le_antisymm hk23
   by_contra hgt;push Not at hgt
   have hk2_lt:k u2 < m:=lt_of_lt_of_le hgt (hk_le_m u3)
   obtain ⟨hu2_ne,hvu2⟩:=hk_mid hk2_pos hk2_lt
   have hge3:L153 p (max (vQ p u1) (vQ p u2)+1) u3 :=
    L94 (by omega:max (vQ p u1) (vQ p u2)+1 ≤ (k u3:Z)) (hk_ge (by omega:0 < k u3))
   exact hno_jump hu1_ne hu2_ne hvu1_le (by omega) hge3 (L94 (by omega) hge3)
  refine ⟨hk1_0,hk2_pos,hk23_eq,fun hk2_lt=>?_⟩
  obtain ⟨hu2_ne,hvu2⟩:=hk_mid hk2_pos hk2_lt
  obtain ⟨hu3_ne,hvu3⟩:=hk_mid (by omega) (by omega:k u3 < m)
  obtain ⟨hμ_ne,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  refine ⟨hu2_ne,hu3_ne,?_⟩
  rw [L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1)
   hy2 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu2_ne hu3_ne hμ_ne]
  by_cases hnum0:(e1:Q)*d+u2*u3=0
  · exact Or.inl (by rw [hnum0,neg_zero,zero_div])
  right;rw [vQ_div (neg_ne_zero.mpr hnum0) hμ_ne,vQ_neg]
  have hmin:=(L117 (p:=p) (B:=min (m:Z) (2*(k u2:Z)))
   (Or.inr (by rw [hve1d];exact minLeft))
   (Or.inr (by rw [vQ_mul hu2_ne hu3_ne,hvu2,hvu3,← hk23_eq];exact le_trans minRight (by omega)))).resolve_left hnum0
  omega
 have hk1_pos:0 < k u1:=Nat.pos_of_ne_zero hk1_0
 have hk2_pos:0 < k u2:=lt_of_lt_of_le hk1_pos hk12
 have hk3_pos:0 < k u3:=lt_of_lt_of_le hk2_pos hk23
 have hℓ_unit:ℓ≠0∧vQ p ℓ=0:=by
  have hsq:ℓ^2=(e1:Q)+(u1+u2+u3-d):=by linear_combination -hv1_v
  have htail:L153 p 1 (u1+u2+u3-d) :=
   L110 (L117 (L117 (L94 (by omega) (hk_ge hk1_pos))
    (L94 (by omega) (hk_ge hk2_pos))) (L94 (by omega) (hk_ge hk3_pos)))
    (Or.inr (by rw [hvdq];omega))
  have ⟨hℓ2_ne,hℓ2_v⟩:=L84 (p:=p) (a:=(e1:Q)) (b:=u1+u2+u3-d) h1q (by rw [hve1q];exact htail)
  rw [← hsq] at hℓ2_ne hℓ2_v;rw [hve1q] at hℓ2_v
  have hℓ0:ℓ≠0:=fun h0=>hℓ2_ne (by rw [h0,zero_pow two_ne_zero])
  rw [sq,vQ_mul hℓ0 hℓ0] at hℓ2_v
  exact ⟨hℓ0,by omega⟩
 by_cases hk3_lt:k u3 < m
 ·
  obtain ⟨hu1_ne,hvu1⟩:=hk_mid hk1_pos (by omega)
  obtain ⟨hu2_ne,hvu2⟩:=hk_mid hk2_pos (by omega)
  obtain ⟨hu3_ne,hvu3⟩:=hk_mid hk3_pos hk3_lt
  obtain ⟨hμ_ne,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have ⟨hy1_ne,hvy1,_⟩:=L95 he1 he2 he12 hv1 hP1 hu1_ne (by change 0 < vQ p u1;omega) (by change vQ p u1 < (m:Z);omega)
  have ⟨hy2_ne,hvy2,_⟩:=L95 he1 he2 he12 hv1 hP2 hu2_ne (by change 0 < vQ p u2;omega) (by change vQ p u2 < (m:Z);omega)
  have ⟨hy3_ne,hvy3,_⟩:=L95 he1 he2 he12 hv1 hP3 hu3_ne (by change 0 < vQ p u3;omega) (by change vQ p u3 < (m:Z);omega)
  change vQ p (y1/u1)=0 at hvy1
  change vQ p (y2/u2)=0 at hvy2
  change vQ p (y3/u3)=0 at hvy3
  have hnot_all3:¬ (L153 p 1 (y1/u1+y2/u2)∧L153 p 1 (y1/u1+y3/u3)∧L153 p 1 (y2/u2+y3/u3)):=by
   rintro ⟨h12,h13,h23⟩
   have h2y1:2*(y1/u1)=(y1/u1+y2/u2)+(y1/u1+y3/u3)-(y2/u2+y3/u3):=by ring
   have hge:=L110 (L117 h12 h13) h23
   rw [← h2y1] at hge
   have hpos:=hge.resolve_left (mnz two_ne_zero (div_ne_zero hy1_ne hu1_ne))
   rw [vQ_mul two_ne_zero (div_ne_zero hy1_ne hu1_ne),hv2q,hvy1] at hpos;omega
  have hvμ_ge3:(k u3:Z) ≤ vQ p μ:=by
   have heq:μ/u3=y3/u3 - ℓ:=by rw [hy3];field_simp [hu3_ne];ring
   have hge:=(L110 (p:=p) (B:=0) (a:=y3/u3) (b:=ℓ) (Or.inr (by omega)) (Or.inr (by omega))).resolve_left (heq ▸ div_ne_zero hμ_ne hu3_ne)
   rw [← heq,vQ_div hμ_ne hu3_ne,hvu3] at hge;omega
  have hrat12:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u2) (u3:=u3) hy1 hy2 hv2_v hv3_v hu1_ne hu2_ne hμ_ne
  have hrat13:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u3) (u3:=u2) hy1 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu1_ne hu3_ne hμ_ne
  have hrat23:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1) hy2 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu2_ne hu3_ne hμ_ne
  have hpair_ge1:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    vQ p μ < (m:Z)→ vQ p μ < vQ p a+vQ p b →
    L153 p 1 (-(e1*d+a*b)/μ):=by
   intro a b ha hb hltm hltab
   by_cases h0:(e1:Q)*d+a*b=0
   · exact Or.inl (by rw [h0,neg_zero,zero_div])
   ·
    right;rw [vQ_div (neg_ne_zero.mpr h0) hμ_ne,vQ_neg]
    have hmin:=(L117 (p:=p) (B:=vQ p μ+1)
     (Or.inr (by rw [hve1d];omega)) (Or.inr (by rw [vQ_mul ha hb];omega))).resolve_left h0
    omega
  have hpair_eq0:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    (vQ p μ=vQ p a+vQ p b∧vQ p a+vQ p b < (m:Z)) ∨
    (vQ p μ=(m:Z)∧(m:Z) < vQ p a+vQ p b) →
    -(e1*d+a*b)/μ≠0∧vQ p (-(e1*d+a*b)/μ)=0:=by
   intro a b ha hb hcase
   rcases hcase with ⟨hμe,hlt⟩ | ⟨hμe,hgt⟩
   ·
    have ⟨hne,hv⟩:=L84 (p:=p) (a:=a*b) (b:=(e1:Q)*d) (mnz ha hb)
     (Or.inr (by rw [vQ_mul ha hb,hve1d];omega))
    rw [add_comm] at hne hv;rw [vQ_mul ha hb] at hv
    exact ⟨div_ne_zero (neg_ne_zero.mpr hne) hμ_ne,by rw [vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv];omega⟩
   ·
    have ⟨hne,hv⟩:=L84 (p:=p) (a:=(e1:Q)*d) (b:=a*b) (mnz h1q hd0)
     (Or.inr (by rw [vQ_mul ha hb,hve1d];omega))
    rw [hve1d] at hv
    exact ⟨div_ne_zero (neg_ne_zero.mpr hne) hμ_ne,by rw [vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv];omega⟩
  by_cases h12_lt:k u1+k u2 < m
  ·
   have heq3:k u1+k u2=k u3:=by
    by_contra hne3
    apply hnot_all3;rw [hrat12,hrat13,hrat23]
    exact ⟨hpair_ge1 hu1_ne hu2_ne (by omega) (by omega),
        hpair_ge1 hu1_ne hu3_ne (by omega) (by omega),
        hpair_ge1 hu2_ne hu3_ne (by omega) (by omega)⟩
   right;right;left
   refine ⟨hk1_pos,hk3_lt,heq3,hu1_ne,hu2_ne,hu3_ne,?_,?_,?_⟩
   · rw [hrat12];exact hpair_eq0 hu1_ne hu2_ne (Or.inl (by omega))
   · rw [hrat13];exact hpair_ge1 hu1_ne hu3_ne (by omega) (by omega)
   · rw [hrat23];exact hpair_ge1 hu2_ne hu3_ne (by omega) (by omega)
  have heq2m:k u1+k u2+k u3=2*m:=by
   by_contra hne2m
   rcases lt_or_gt_of_ne hne2m with hlt2m | hgt2m
   ·
    apply hnot_all3;rw [hrat12,hrat13,hrat23]
    exact ⟨hpair_ge1 hu1_ne hu2_ne (by omega) (by omega),
        hpair_ge1 hu1_ne hu3_ne (by omega) (by omega),
        hpair_ge1 hu2_ne hu3_ne (by omega) (by omega)⟩
   have ⟨hne,hv⟩:=L84 (p:=p) (a:=(e1:Q)*d) (b:=u1*u2) (mnz h1q hd0)
    (Or.inr (by rw [vQ_mul hu1_ne hu2_ne,hve1d];omega))
   have hge0:=(L117 (p:=p) (B:=0) (a:=y1/u1) (b:=y2/u2) (Or.inr (by omega)) (Or.inr (by omega))).resolve_left
    (hrat12 ▸ div_ne_zero (neg_ne_zero.mpr hne) hμ_ne)
   rw [hrat12,vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv,hve1d] at hge0;omega
  right;right;right;left
  refine ⟨hk1_pos,hk3_lt,heq2m,hu1_ne,hu2_ne,hu3_ne,?_,?_,?_⟩
  · rw [hrat12];exact hpair_eq0 hu1_ne hu2_ne (Or.inr (by omega))
  · rw [hrat13];exact hpair_eq0 hu1_ne hu3_ne (Or.inr (by omega))
  · rw [hrat23];exact hpair_eq0 hu2_ne hu3_ne (Or.inr (by omega))
 have hk3_eq:k u3=m:=le_antisymm (hk_le_m u3) (not_lt.mp hk3_lt)
 have hge3m:L153 p (m:Z) u3:=by rw [← hk3_eq];exact hk_ge hk3_pos
 have hμ_ge_of:∀ B:Z,(2*B-1 ≤ (k u1:Z)+(k u2:Z)+(m:Z))→L153 p B (2*ℓ*μ):=by
  intro B hB
  by_cases hμ0:μ=0
  · exact Or.inl (by rw [hμ0,mul_zero])
  right
  have hu1_ne:u1≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  have hu2_ne:u2≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  have hu3_ne:u3≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have h1:=(hk_ge hk1_pos).resolve_left hu1_ne
  have h2:=(hk_ge hk2_pos).resolve_left hu2_ne
  have h3:=hge3m.resolve_left hu3_ne
  rw [vQ_mul (mnz two_ne_zero hℓ_unit.1) hμ0,vQ_mul two_ne_zero hℓ_unit.1,hv2q,hℓ_unit.2]
  omega
 have hk2_lt:k u2 < m:=by
  by_contra hge2;push Not at hge2
  have hk2_eq:k u2=m:=le_antisymm (hk_le_m u2) hge2
  have hge2m:L153 p (m:Z) u2:=by rw [← hk2_eq];exact hk_ge hk2_pos
  have he1d_eq:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination hv2_v
  have hbig:L153 p ((m:Z)+1) ((e1:Q)*d):=by
   rw [he1d_eq];apply L108
   refine L117 (L117 (L117 ?_ ?_) ?_) (hμ_ge_of ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (hk_ge hk1_pos) hge2m)
   · exact L94 (by omega) (L109 hge2m hge3m)
   · exact L94 (by omega) (L109 hge3m (hk_ge hk1_pos))
  have:=hbig.resolve_left (mnz h1q hd0);omega
 obtain ⟨hu1_ne,hvu1⟩:=hk_mid hk1_pos (by omega)
 obtain ⟨hu2_ne,hvu2⟩:=hk_mid hk2_pos hk2_lt
 have h12_eq_m:k u1+k u2=m:=by
  by_contra hne_m
  rcases lt_or_gt_of_ne hne_m with hlt_m | hgt_m
  ·
   have hu12_eq:u1*u2=-(u2*u3+u3*u1+(e1:Q)*d+2*ℓ*μ):=by linear_combination hv2_v
   have hbig:L153 p ((k u1+k u2:Z)+1) (u1*u2):=by
    rw [hu12_eq];apply L108
    refine L117 (L117 (L117 ?_ ?_) (Or.inr (by rw [hve1d];omega)))
     (hμ_ge_of ((k u1+k u2:Z)+1) (by omega))
    · exact L94 (by omega) (L109 (hk_ge hk2_pos) hge3m)
    · exact L94 (by omega) (L109 hge3m (hk_ge hk1_pos))
   have:=hbig.resolve_left (mnz hu1_ne hu2_ne)
   rw [vQ_mul hu1_ne hu2_ne,hvu1,hvu2] at this;omega
  have he1d_eq:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination hv2_v
  have hbig:L153 p ((m:Z)+1) ((e1:Q)*d):=by
   rw [he1d_eq];apply L108
   refine L117 (L117 (L117
    (Or.inr (by rw [vQ_mul hu1_ne hu2_ne,hvu1,hvu2];omega)) ?_) ?_)
    (hμ_ge_of ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (hk_ge hk2_pos) hge3m)
   · exact L94 (by omega) (L109 hge3m (hk_ge hk1_pos))
  have:=hbig.resolve_left (mnz h1q hd0);omega
 right;right;right;right
 refine ⟨hk1_pos,hk2_lt,hk3_eq,h12_eq_m,hu1_ne,hu2_ne,?_⟩
 have hsum_id:y1/u1+y2/u2=2*ℓ+μ*(u1+u2)/(u1*u2):=by
  rw [hy1,hy2];field_simp [hu1_ne,hu2_ne];ring
 rw [hsum_id]
 have hv2ℓ:vQ p (2*ℓ)=0:=by rw [vQ_mul two_ne_zero hℓ_unit.1,hv2q,hℓ_unit.2,add_zero]
 have htail:L153 p 1 (μ*(u1+u2)/(u1*u2)):=by
  by_cases ht0:μ*(u1+u2)/(u1*u2)=0
  · exact Or.inl ht0
  right
  have hμ_ne:μ≠0:=fun h=>ht0 (by rw [h,zero_mul,zero_div])
  have hu12_ne:u1+u2≠0:=fun h=>ht0 (by rw [h,mul_zero,zero_div])
  have hu3_ne:u3≠0:=fun h=>hμ_ne (sq_eq_zero_iff.mp (by rw [← hv3_v,h,mul_zero]))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have hv3m:=hge3m.resolve_left hu3_ne
  have hvu12:=(L117 (p:=p) (B:=(k u1:Z)) (L94 (by omega) (hk_ge hk1_pos))
   (L94 (by omega) (hk_ge hk2_pos))).resolve_left hu12_ne
  rw [vQ_div (mnz hμ_ne hu12_ne) (mnz hu1_ne hu2_ne),
    vQ_mul hμ_ne hu12_ne,vQ_mul hu1_ne hu2_ne,hvu1,hvu2]
  omega
 have ⟨hne,hv⟩:=L84 (p:=p) (a:=2*ℓ) (b:=μ*(u1+u2)/(u1*u2))
  (mnz two_ne_zero hℓ_unit.1) (by rw [hv2ℓ];exact htail)
 rw [hv2ℓ] at hv;exact ⟨hne,hv⟩
private abbrev SortedChords {e1 e2 : Z} {G : Type*} [AddCommGroup G]
  (k : Q → ℕ) (rFun : (RatPoint e1 e2) → G) : Prop :=
  ∀ {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
    (hP1:(ratCurve e1 e2).Nonsingular x1 y1)
    (hP2:(ratCurve e1 e2).Nonsingular x2 y2)
    (hP3:(ratCurve e1 e2).Nonsingular x3 y3),
    y1=ℓ*(x1-(e1:Q))+μ→y2=ℓ*(x2-(e1:Q))+μ→y3=ℓ*(x3-(e1:Q))+μ →
    (x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)) →
    (x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
     -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ) →
    (x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2 →
    k (x1-(e1:Q)) ≤ k (x2-(e1:Q))→k (x2-(e1:Q)) ≤ k (x3-(e1:Q)) →
    rFun (.some x1 y1 hP1)+rFun (.some x2 y2 hP2)+rFun (.some x3 y3 hP3)=0

private theorem chordMapAdd {e1 e2 : Z} {G : Type*} [AddCommGroup G]
  (h1q : (e1:ℚ) ≠ 0) (h2q : (e2:ℚ) ≠ 0) (h12q : (e1:ℚ) ≠ (e2:ℚ))
  (rFun : (RatPoint e1 e2) → G) (k : ℚ → ℕ)
  (hzero : rFun 0 = 0) (hrFun_neg : ∀ P, rFun (-P) = -rFun P)
  (hsorted : SortedChords k rFun) (P Q : (RatPoint e1 e2)) :
  rFun (P + Q) = rFun P + rFun Q := by
  cases P with
  | zero=>rw [show Point.zero=0 from rfl,zero_add];simp [hzero]
  | some x1 y1 hP1 =>
   cases Q with
   | zero=>rw [show Point.zero=0 from rfl,add_zero];simp [hzero]
   | some x2 y2 hP2 =>
    by_cases hxy:x1=x2∧y1=(ratCurve e1 e2).negY x2 y2
    ·
     rw [Point.add_of_Y_eq hxy.1 hxy.2]
     have hQneg:Point.some x2 y2 hP2=-(.some x1 y1 hP1):=by
      rw [Point.neg_some]
      simp only [Point.some.injEq,L152]
      rw [L152] at hxy;exact ⟨hxy.1.symm,by linear_combination hxy.2⟩
     rw [hQneg,hrFun_neg,add_neg_cancel,hzero]
    rw [Point.add_some hxy]
    have hv:=L31 h1q h2q h12q hP1 hP2 hxy
    let ℓ:=(ratCurve e1 e2).slope x1 x2 y1 y2
    let x3:=(ratCurve e1 e2).addX x1 x2 ℓ
    let y3:=(ratCurve e1 e2).addY x1 x2 y1 ℓ
    have hP3:(ratCurve e1 e2).Nonsingular x3 (-y3):=by
     rw [L39 h1q h2q h12q,neg_sq]
     exact (L39 h1q h2q h12q x3 y3).mp (nonsingular_add hP1 hP2 hxy)
    have hcol:rFun (.some x1 y1 hP1)+rFun (.some x2 y2 hP2)+rFun (.some x3 (-y3) hP3)=0:=by
     have hswap:∀ {u v w:G},u+v+w=0→v+u+w=0:=fun {u v w} h=>by rwa [add_comm u v] at h
     have hrot:∀ {u v w:G},u+v+w=0→v+w+u=0:=fun {u v w} h=>by
      rw [add_assoc,add_comm u (v+w)] at h;exact h
     rcases le_total (k (x1-(e1:ℚ))) (k (x2-(e1:ℚ))) with h12 | h21
     ·
      rcases le_total (k (x2-(e1:ℚ))) (k (x3-(e1:ℚ))) with h23 | h32
      · exact hsorted hP1 hP2 hP3 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2 h12 h23
      ·
       rcases le_total (k (x1-(e1:ℚ))) (k (x3-(e1:ℚ))) with h13 | h31
       · exact hswap (hrot (hrot (hsorted hP1 hP3 hP2 hv.1 hv.2.2.1 hv.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h13 h32)))
       · exact hrot (hsorted hP3 hP1 hP2 hv.2.2.1 hv.1 hv.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h31 h12)
     rcases le_total (k (x1-(e1:ℚ))) (k (x3-(e1:ℚ))) with h13 | h31
     · exact hswap (hsorted hP2 hP1 hP3 hv.2.1 hv.1 hv.2.2.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h21 h13)
     ·
      rcases le_total (k (x2-(e1:ℚ))) (k (x3-(e1:ℚ))) with h23 | h32
      · exact hrot (hrot (hsorted hP2 hP3 hP1 hv.2.1 hv.2.2.1 hv.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h23 h31))
      · exact hswap (hrot (hsorted hP3 hP2 hP1 hv.2.2.1 hv.2.1 hv.1 (by linear_combination hv.2.2.2.1) (by linear_combination hv.2.2.2.2.1) (by linear_combination hv.2.2.2.2.2) h32 h21))
    have hneg3:Point.some x3 (-y3) hP3=-(.some x3 y3 (nonsingular_add hP1 hP2 hxy)):=by
     rw [Point.neg_some];simp only [L152]
    rw [hneg3,hrFun_neg] at hcol
    exact (eq_of_sub_eq_zero (by rwa [← sub_eq_add_neg] at hcol)).symm

lemma L75 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (hp2:p≠2) (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hv1:vN p e1.natAbs=0) (hv2:vN p e2.natAbs=0)
  (hm:1 ≤ vN p (e1-e2).natAbs) :
  let m:=vN p (e1-e2).natAbs
  ∃ c:ℕ,1 ≤ c∧c ≤ 2*m ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*((2*m:ℕ):R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 intro m
 classical
 have hp:p.Prime:=Fact.out
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz he2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hnd1:¬ (p:Z)∣e1:=fun hd=>by
  have:=ord_pos_of_dvd (inaz he1) (indp hd);omega
 have hv2q:vQ p (2:Q)=0:=by
  rw [show (2:Q)=((2:Z):Q) by rfl,vQ_int,vZ]
  exact_mod_cast vN_zero (fun hd=>hp2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp hd))
 let k:=L177 e1 e2 p
 by_cases hsplit:∃ α:Z,(p:Z)∣α^2-e1
 ·
  obtain ⟨α,hα⟩:=hsplit
  have hα_nd:¬ (p:Z)∣α:=fun hd=>hnd1 (by
   have h1:(p:Z)∣α^2:=by obtain ⟨q,rfl⟩:=hd;exact ⟨p*q^2,by ring⟩
   simpa using dvd_sub h1 hα)
  have hα0:(α:Q)≠0:=icnz (fun h=>hα_nd (h ▸ dvd_zero _))
  have hvα:vQ p (α:Q)=0:=by
   rw [vQ_int,vZ]
   exact_mod_cast vN_zero (fun hd=>hα_nd (indm hd))
  have hv_α2e:L153 p 1 ((α:Q)^2-(e1:Q)):=by
   by_cases h0:(α:Q)^2-(e1:Q)=0
   · exact Or.inl h0
   right
   have hcast:(α:Q)^2-(e1:Q)=((α^2-e1:Z):Q):=by push_cast;rfl
   rw [hcast,vQ_int,vZ]
   have hne:α^2-e1≠0:=fun h=>h0 (by rw [hcast,h,Int.cast_zero])
   exact_mod_cast ord_pos_of_dvd (inaz hne) (indp hα)
  let isPlus (q:Q):Prop:=L153 p 1 (q-(α:Q))
  have hisPlus_dich:∀ {q:Q},vQ p q=0→L153 p 1 (q^2-(e1:Q)) →
    (isPlus q↔¬ isPlus (-q)):=by
   intro q hvq hsq
   have hnot_both:¬ (isPlus q∧isPlus (-q)):=by
    rintro ⟨h1,h2⟩
    have h2α:-2*(α:Q)=(q-(α:Q))+(-q-(α:Q)):=by ring
    have hpos:=(L117 h1 h2).resolve_left (h2α ▸ mnz (neg_ne_zero.mpr two_ne_zero) hα0)
    rw [← h2α,vQ_mul (neg_ne_zero.mpr two_ne_zero) hα0,vQ_neg,hv2q,hvα] at hpos;omega
   have hat_least:isPlus q∨isPlus (-q):=by
    by_cases h1:q-(α:Q)=0;· exact Or.inl (Or.inl h1)
    by_cases h2:q+(α:Q)=0;· exact Or.inr (Or.inl (by linarith))
    have hprod:(q-(α:Q))*(q+(α:Q))=(q^2-(e1:Q))-((α:Q)^2-(e1:Q)):=by ring
    have hge:=(L110 hsq hv_α2e).resolve_left (hprod ▸ mnz h1 h2)
    rw [← hprod,vQ_mul h1 h2] at hge
    have hg1:=(L110 (p:=p) (B:=0) (Or.inr hvq.ge) (Or.inr hvα.ge)).resolve_left h1
    have hg2:=(L117 (p:=p) (B:=0) (Or.inr hvq.ge) (Or.inr hvα.ge)).resolve_left h2
    by_cases hp1:1 ≤ vQ p (q-(α:Q))
    · exact Or.inl (Or.inr hp1)
    · right;right;rw [show -q-(α:Q)=-(q+(α:Q)) by ring,vQ_neg];omega
   exact ⟨fun h1 h2=>hnot_both ⟨h1,h2⟩,fun h2=>hat_least.resolve_right h2⟩
  have hsame_sign_iff:∀ {q1 q2:Q},vQ p q1=0→ vQ p q2=0 →
    L153 p 1 (q1^2-(e1:Q))→L153 p 1 (q2^2-(e1:Q)) →
    ((isPlus q1↔isPlus q2)↔(q1+q2≠0∧vQ p (q1+q2)=0)):=by
   intro q1 q2 hv1' hv2' hs1 hs2
   have hv2α:vQ p (2*(α:Q))=0:=by rw [vQ_mul two_ne_zero hα0,hv2q,hvα,add_zero]
   constructor
   ·
    intro hiff
    by_cases h1:isPlus q1
    ·
     have h2:isPlus q2:=hiff.mp h1
     have hsum:q1+q2=2*(α:Q)+((q1-(α:Q))+(q2-(α:Q))):=by ring
     have ⟨hne,hv⟩:=L84 (p:=p) (a:=2*(α:Q)) (b:=(q1-(α:Q))+(q2-(α:Q)))
      (mnz two_ne_zero hα0) (by rw [hv2α,zero_add];exact L117 h1 h2)
     rw [← hsum] at hne hv;rw [hv2α] at hv;exact ⟨hne,hv⟩
    have h1':isPlus (-q1):=by by_contra h;exact h1 ((hisPlus_dich hv1' hs1).mpr h)
    have h2':isPlus (-q2):=by by_contra h;exact h1 (hiff.mpr ((hisPlus_dich hv2' hs2).mpr h))
    have hsum:-(q1+q2)=2*(α:Q)+((-q1-(α:Q))+(-q2-(α:Q))):=by ring
    have ⟨hne,hv⟩:=L84 (p:=p) (a:=2*(α:Q)) (b:=(-q1-(α:Q))+(-q2-(α:Q)))
     (mnz two_ne_zero hα0) (by rw [hv2α,zero_add];exact L117 h1' h2')
    rw [← hsum] at hne hv;rw [neg_ne_zero] at hne;rw [vQ_neg,hv2α] at hv;exact ⟨hne,hv⟩
   rintro ⟨hne,hv0⟩
   by_contra hnot
   have hdiff:(isPlus q1∧isPlus (-q2))∨(isPlus (-q1)∧isPlus q2):=by
    by_cases h1:isPlus q1
    · left;refine ⟨h1,?_⟩;by_contra h2;exact hnot ⟨fun _=>(hisPlus_dich hv2' hs2).mpr h2,fun _=>h1⟩
    ·
     right;have h2:isPlus q2:=by by_contra h2';exact hnot ⟨fun h=>absurd h h1,fun h=>absurd h h2'⟩
     refine ⟨?_,h2⟩;by_contra h1';exact h1 ((hisPlus_dich hv1' hs1).mpr h1')
   rcases hdiff with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·
    have heq:q1+q2=(q1-(α:Q))-(-q2-(α:Q)):=by ring
    have hpos:=(L110 h1 h2).resolve_left (heq ▸ hne);rw [← heq,hv0] at hpos;omega
   ·
    have heq:q1+q2=(q2-(α:Q))-(-q1-(α:Q)):=by ring
    have hpos:=(L110 h2 h1).resolve_left (heq ▸ hne);rw [← heq,hv0] at hpos;omega
  have:NeZero (2*m):=⟨by omega⟩
  let rFun:(RatPoint e1 e2)→ZMod (2*m):=fun P =>
   match P with
   | 0=>0
   | .some x y _ =>
    let ku:=k (x-(e1:Q))
    if ku=0 then 0 else if ku=m then (m:ZMod (2*m))
    else if isPlus (y/(x-(e1:Q))) then (ku:ZMod (2*m)) else -(ku:ZMod (2*m))
  have hrFun_neg:∀ P,rFun (-P)=-rFun P:=fun P=>by
   cases P with
   | zero=>rw [show Point.zero=0 from rfl,neg_zero];simp [rFun]
   | some x y hP =>
    rw [Point.neg_some];dsimp only [rFun];rw [L152]
    set u:=x-(e1:Q)
    by_cases hk0:k u=0
    · simp [hk0]
    by_cases hkm:k u=m
    ·
     simp only [if_neg hk0,if_pos hkm]
     exact eq_neg_of_add_eq_zero_left (by rw [← two_mul];norm_cast;exact ZMod.natCast_self (2*m))
    simp only [if_neg hk0,if_neg hkm]
    have hk_pos:0 < k u:=Nat.pos_of_ne_zero hk0
    have hk_lt:k u < m:=lt_of_le_of_ne (L166 e1 e2 p u) hkm
    obtain ⟨hu_ne,hvu⟩:=L120 hk_pos hk_lt
    rw [show L177 e1 e2 p=k from rfl] at hvu
    have ⟨_,hvyu,hsq⟩:=L95 he1 he2 h12 hv1 hP hu_ne (by change 0 < vQ p u;omega) (by change vQ p u < (m:Z);omega)
    rw [neg_div]
    have hdich:=hisPlus_dich hvyu hsq
    by_cases hp1:isPlus (y/u)
    · rw [if_pos hp1,if_neg (hdich.mp hp1)]
    · rw [if_neg hp1,if_pos (by by_contra h;exact hp1 (hdich.mpr h)),neg_neg]
  have hsorted : SortedChords k rFun := by
   intro x1 y1 x2 y2 x3 y3 ℓ μ hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hk12 hk23
   set u1:=x1-(e1:Q);set u2:=x2-(e1:Q);set u3:=x3-(e1:Q)
   have h2m0:((2*m:ℕ):ZMod (2*m))=0:=ZMod.natCast_self (2*m)
   have hmid_val:∀ {x y u:Q} (hP:(ratCurve e1 e2).Nonsingular x y),
     x-(e1:Q)=u→u≠0→0 < k u→k u < m →
     vQ p (y/u)=0∧L153 p 1 ((y/u)^2-(e1:Q)):=by
    intro x y u hP hueq hu hpos hlt
    obtain ⟨_,hvu⟩:=L120 hpos hlt
    rw [show L177 e1 e2 p=k from rfl] at hvu
    have ⟨_,a,b⟩:=L95 he1 he2 h12 hv1 hP (hueq.symm ▸ hu) (by rw [hueq];omega) (by rw [hueq];omega)
    rw [hueq] at a b
    exact ⟨a,b⟩
   have htr:=L25 hp2 he1 he2 h12 hv1 hm hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hk12 hk23
   dsimp only at htr
   have hu1_eq:x1-(e1:Q)=u1:=rfl
   have hu2_eq:x2-(e1:Q)=u2:=rfl
   have hu3_eq:x3-(e1:Q)=u3:=rfl
   have hk_eq:L177 e1 e2 p=k:=rfl
   rw [hu1_eq,hu2_eq,hu3_eq,hk_eq] at htr
   dsimp only [rFun]
   rw [hu1_eq,hu2_eq,hu3_eq]
   rcases htr with ⟨h1,h2,h3⟩ | ⟨h1,h2pos,h23,hmid⟩ | ⟨h1pos,h3lt,hsum,hu1,hu2,hu3,h12u,h13p,_⟩ |
     ⟨h1pos,h3lt,hsum,hu1,hu2,hu3,h12u,h13u,_⟩ | ⟨h1pos,h2lt,h3m,hsum,hu1,hu2,h12u⟩
   · rw [if_pos h1,if_pos h2,if_pos h3];simp
   by_cases h2m:k u2=m
   ·
    rw [if_pos h1,if_neg (by omega),if_pos h2m,if_neg (by omega),if_pos (by omega),zero_add]
    rw [← two_mul];norm_cast
   have h2lt:k u2 < m:=lt_of_le_of_ne (L166 e1 e2 p u2) h2m
   obtain ⟨hu2,hu3,h23ge⟩:=hmid h2lt
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 h2pos h2lt
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) (by omega)
   have hopp:¬ (isPlus (y2/u2)↔isPlus (y3/u3)):=fun hiff=>by
    have ⟨hne,hv0⟩:=(hsame_sign_iff hvy2 hvy3 hs2 hs3).mp hiff
    have:=h23ge.resolve_left hne;omega
   rw [if_pos h1,if_neg (show k u2≠0 by omega),if_neg h2m,if_neg (show k u3≠0 by omega),if_neg (show k u3≠m by omega),zero_add,h23]
   by_cases hp2':isPlus (y2/u2)
   · rw [if_pos hp2',if_neg (fun h3'=>hopp ⟨fun _=>h3',fun _=>hp2'⟩),add_neg_cancel]
   · rw [if_neg hp2',if_pos (by by_contra h3';exact hopp ⟨fun h=>absurd h hp2',fun h=>absurd h h3'⟩),neg_add_cancel]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) (by omega)
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) h3lt
   have hsame12:isPlus (y1/u1)↔isPlus (y2/u2):=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   have hopp13:¬ (isPlus (y1/u1)↔isPlus (y3/u3)):=fun hiff=>by
    have ⟨hne,hv0⟩:=(hsame_sign_iff hvy1 hvy3 hs1 hs3).mp hiff
    have:=h13p.resolve_left hne;omega
   rw [if_neg (show k u1≠0 by omega),if_neg (show k u1≠m by omega),
     if_neg (show k u2≠0 by omega),if_neg (show k u2≠m by omega),
     if_neg (show k u3≠0 by omega),if_neg (show k u3≠m by omega)]
   have hsumZ:((k u1:ZMod (2*m))+(k u2:ZMod (2*m)))=(k u3:ZMod (2*m)):=by norm_cast;rw [hsum]
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),if_neg (fun h3'=>hopp13 ⟨fun _=>h3',fun _=>hp1'⟩),hsumZ,add_neg_cancel]
   ·
    rw [if_neg hp1',if_neg (fun h2'=>hp1' (hsame12.mpr h2')),
      if_pos (by by_contra h3';exact hopp13 ⟨fun h=>absurd h hp1',fun h=>absurd h h3'⟩),← neg_add,hsumZ,neg_add_cancel]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) (by omega)
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) h3lt
   have hsame12:=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   have hsame13:=(hsame_sign_iff hvy1 hvy3 hs1 hs3).mpr h13u
   rw [if_neg (show k u1≠0 by omega),if_neg (show k u1≠m by omega),
     if_neg (show k u2≠0 by omega),if_neg (show k u2≠m by omega),
     if_neg (show k u3≠0 by omega),if_neg (show k u3≠m by omega)]
   have hsumZ:((k u1:ZMod (2*m))+(k u2:ZMod (2*m))+(k u3:ZMod (2*m)))=0:=by
    norm_cast;rw [hsum];exact h2m0
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),if_pos (hsame13.mp hp1')];exact hsumZ
   ·
    rw [if_neg hp1',if_neg (fun h=>hp1' (hsame12.mpr h)),if_neg (fun h=>hp1' (hsame13.mpr h)),
      ← neg_add,← neg_add,hsumZ,neg_zero]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) h2lt
   have hsame12:=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   rw [if_neg (show k u1≠0 by omega),if_neg (show k u1≠m by omega),
     if_neg (show k u2≠0 by omega),if_neg (show k u2≠m by omega),
     if_neg (show k u3≠0 by omega),if_pos h3m]
   have hsumZ:((k u1:ZMod (2*m))+(k u2:ZMod (2*m)))=(m:ZMod (2*m)):=by norm_cast;rw [hsum]
   have hmm:(m:ZMod (2*m))+(m:ZMod (2*m))=0:=by rw [← two_mul];norm_cast
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),hsumZ,hmm]
   · rw [if_neg hp1',if_neg (fun h=>hp1' (hsame12.mpr h)),← neg_add,hsumZ,neg_add_cancel]
  let rHom:(RatPoint e1 e2) →+ ZMod (2*m) :=
   {
    toFun:=rFun
    map_zero':=rfl
    map_add':=chordMapAdd h1q h2q h12q rFun k rfl hrFun_neg hsorted }
  refine ⟨2*m,by omega,le_rfl,fun P hP=>L82 (δ:=2*m) rHom (fun x y hQ=>?_) P hP⟩
  have hbase:=L29 hp2 he1 he2 h12 hv1 hv2 hm hQ
  set k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
  have hk0_eq:k (x-(e1:Q))=k0:=by
   dsimp [k,L177,k0];by_cases h:x=(e1:Q)
   · rw [if_pos h,if_pos (sub_eq_zero.mpr h)]
   · rw [if_neg h,if_neg (snz h)]
  have hk0_le:k0 ≤ m:=by dsimp [k0];split_ifs <;> [exact le_rfl;exact minLeft]
  have hB2_eq:L149 (((rHom (.some x y hQ)).val:R)/((2*m:ℕ):R)) =
    L149 ((k0:R)/(2*(m:R))):=by
   change L149 (((rFun (.some x y hQ)).val:R)/((2*m:ℕ):R))=_
   dsimp only [rFun];rw [hk0_eq]
   by_cases h0:k0=0
   · rw [if_pos h0,h0];simp
   by_cases hm':k0=m
   · rw [if_neg h0,if_pos hm',hm',ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   rw [if_neg h0,if_neg hm']
   split_ifs
   · rw [ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   have hval_neg:(-(k0:ZMod (2*m))).val=2*m-k0:=by
    have h1:(-(k0:ZMod (2*m)))=((2*m-k0:ℕ):ZMod (2*m)):=by
     rw [cast_sub (by omega:k0 ≤ 2*m),ZMod.natCast_self,zero_sub]
    rw [h1,ZMod.val_natCast_of_lt (by omega)]
   rw [hval_neg,cast_sub (by omega:k0 ≤ 2*m)]
   push_cast
   have hm0:(m:R)≠0:=ncnz (by omega)
   rw [show (2*(m:R)-(k0:R))/(2*(m:R))=1-(k0:R)/(2*(m:R)) by field_simp [hm0],
     L71]
  rw [hB2_eq];rw [cast_mul,cast_ofNat];exact hbase
 have hno_mid:∀ {x y:Q},(ratCurve e1 e2).Nonsingular x y →
   k (x-(e1:Q))=0∨k (x-(e1:Q))=m:=by
  intro x y hP
  set u:=x-(e1:Q)
  by_contra hnot;push Not at hnot
  have hk_pos:0 < k u:=Nat.pos_of_ne_zero hnot.1
  have hk_lt:k u < m:=lt_of_le_of_ne (L166 e1 e2 p u) hnot.2
  obtain ⟨hu_ne,hvu⟩:=L120 hk_pos hk_lt
  rw [show L177 e1 e2 p=k from rfl] at hvu
  have ⟨hy0,hvyu,hsq⟩:=L95 he1 he2 h12 hv1 hP hu_ne (by change 0 < vQ p u;omega) (by change vQ p u < (m:Z);omega)
  set q:=y/u
  have hq0:q≠0:=div_ne_zero hy0 hu_ne
  have hp_nd_den:¬ p∣q.den:=fun hd=>by
   have hvq:vQ p q=(vN p q.num.natAbs:Z)-(vN p q.den:Z):=by
    calc
     vQ p q=vQ p ((q.num:Q)/(q.den:Q)):=by rw [num_div_den q]
     _ = (vN p q.num.natAbs:Z)-(vN p q.den:Z):=by
       rw [vQ_div (icnz (num_ne_zero.mpr hq0)) (ncnz q.den_pos.ne'),
         vQ_int,vZ,padicValRat.of_nat]
   have hnd_num:¬ p∣q.num.natAbs:=fun hd'=>hp.not_dvd_one (Nat.dvd_gcd hd' hd |> fun h=>by rwa [q.reduced] at h)
   rw [vN_zero hnd_num] at hvq
   have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
  obtain ⟨s,t,hst⟩:IsCoprime (q.den:Z) (p:Z):=by
   rw [isCoprime_iff_gcd_eq_one];exact (hp.coprime_iff_not_dvd.mpr hp_nd_den).symm
  have hdiv_num:(p:Z)∣q.num^2-e1*(q.den:Z)^2:=by
   have hq_diff:q^2-(e1:Q)=((q.num^2-e1*(q.den:Z)^2:Z):Q)/((q.den:Z)^2:Q):=by
    have hd0:(q.den:Q)≠0:=ncnz q.den_pos.ne'
    calc
     q^2-(e1:Q)=((q.num:Q)/(q.den:Q))^2-(e1:Q):=by rw [num_div_den q]
     _ = _:=by push_cast;field_simp [hd0]
   by_cases h0:q.num^2-e1*(q.den:Z)^2=0
   · rw [h0];exact dvd_zero _
   have hge:=hsq.resolve_left (by rw [hq_diff];exact div_ne_zero (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))))
   have hvden2:vQ p (((q.den:Z):Q)^2)=0:=by
    rw [sq,vQ_mul (icnz (natCast_ne_zero.mpr q.den_pos.ne'))
      (icnz (natCast_ne_zero.mpr q.den_pos.ne')),
      vQ_int,vZ,natAbs_natCast,vN_zero hp_nd_den];simp
   rw [hq_diff,vQ_div (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))),
     vQ_int,vZ,hvden2] at hge
   exact indm (by simpa using (dvd_iff_ord (p:=p) (n:=1) (inaz h0)).mpr (by omega))
  apply hsplit;refine ⟨q.num*s,?_⟩
  have h1:(q.num*s)^2-e1=s^2*(q.num^2-e1*(q.den:Z)^2)-e1*(t*(p:Z))*(s*(q.den:Z)+1):=by
   linear_combination (e1*(s*(q.den:Z)+1))*hst
  rw [h1]
  exact dvd_sub (dvd_mul_r hdiv_num _) (dvd_mul_l (dvd_mul_r (dvd_mul_left (p:Z) t) e1) _)
 let rFun:(RatPoint e1 e2)→ZMod 2:=fun P =>
  match P with | 0=>0 | .some x _ _=>if k (x-(e1:Q))=0 then 0 else 1
 have hrFun_neg:∀ P,rFun (-P)=rFun P:=fun P=>by
  cases P with | zero=>rw [show Point.zero=0 from rfl,neg_zero] | some x y hP=>rw [Point.neg_some]
 have hsorted : SortedChords k rFun := by
  intro x1 y1 x2 y2 x3 y3 ℓ μ hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hk12 hk23
  have h1m:=hno_mid hP1;have h2m:=hno_mid hP2;have h3m:=hno_mid hP3
  have htr:=L25 hp2 he1 he2 h12 hv1 hm hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hk12 hk23
  dsimp only at htr
  have hk_eq:L177 e1 e2 p=k:=rfl
  rw [hk_eq] at htr
  dsimp only [rFun]
  rcases htr with ⟨h1,h2,h3⟩ | ⟨h1,h2pos,h23,_⟩ | ⟨h1pos,h3lt,_⟩ | ⟨h1pos,h3lt,_⟩ | ⟨h1pos,h2lt,_⟩
  · rw [if_pos h1,if_pos h2,if_pos h3];decide
  · rw [if_pos h1,if_neg (by omega),if_neg (by omega)];decide
  · omega
  · omega
  · omega
 let rHom:(RatPoint e1 e2) →+ ZMod 2 :=
  {
   toFun:=rFun
   map_zero':=rfl
   map_add':=chordMapAdd h1q h2q h12q rFun k rfl (fun P => by rw [hrFun_neg, ZMod.neg_eq_self_mod_two]) hsorted }
 refine ⟨2,by omega,by omega,fun P hP=>L82 (δ:=2*m) rHom (fun x y hQ=>?_) P hP⟩
 have hbase:=L29 hp2 he1 he2 h12 hv1 hv2 hm hQ
 set k0:=if x=(e1:Q) then m else min m (vQ p (x-(e1:Q))).toNat
 have hk0_eq:k (x-(e1:Q))=k0:=by
  dsimp [k,L177,k0];by_cases h:x=(e1:Q)
  · rw [if_pos h,if_pos (sub_eq_zero.mpr h)]
  · rw [if_neg h,if_neg (snz h)]
 have h0m:=hno_mid hQ
 rw [hk0_eq] at h0m
 have hB2_eq:L149 (((rHom (.some x y hQ)).val:R)/((2:ℕ):R)) =
   L149 ((k0:R)/(2*(m:R))):=by
  change L149 (((rFun (.some x y hQ)).val:R)/((2:ℕ):R))=_
  dsimp only [rFun];rw [hk0_eq]
  rcases h0m with h0 | hm'
  · rw [if_pos h0,h0];simp
  rw [if_neg (by omega),hm']
  have hm0:(m:R)≠0:=ncnz (by omega)
  have h1:((1:ZMod 2).val:R)/((2:ℕ):R)=(m:R)/(2*(m:R)):=by
   rw [show (1:ZMod 2).val=1 by decide];push_cast;field_simp [hm0]
  rw [h1]
 rw [hB2_eq];rw [cast_mul,cast_ofNat];exact hbase
lemma L49 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (hv2:vN 2 e2.natAbs=0) :
  vN 2 (L163 e1 e2).natAbs=2*vN 2 (e1-e2).natAbs+4:=by
 have hD:(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
  dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
 have h1a:=inaz h1
 have h2a:=inaz h2
 have h12a:=inaz (snz h12)
 have hv16:vN 2 16=4:=by
  rw [show (16:ℕ)=2^4 by norm_num,padicValNat.prime_pow]
 have hpow2:∀ {n:ℕ},n≠0→ vN 2 (n^2)=2*vN 2 n:=fun hn=>by
  rw [sq,vN_mul hn hn];omega
 rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a)) (pnz 2 h12a),
   vN_mul (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a),
   vN_mul (by norm_num) (pnz 2 h1a),
   hv16,hpow2 h1a,hpow2 h2a,hpow2 h12a,hv1,hv2]
 omega
lemma L9 {e1 e2:ℤ} {p:ℕ} [Fact p.Prime]
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (φ:ℤ→ℤ→R) (hφ_nn:∀ A B,0 ≤ φ A B)
  (hstep:∀ {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN p g:R) ≤ 4*φ A B - φ (F/(g:ℤ)) (G/(g:ℤ)))
  {x:Q} :
  limUnder atTop (fun n:ℕ=>(4:R)^(-(n:ℤ)) *
   (vN p (Int.gcd (L168 e1 e2 n (x.num,(x.den:ℤ))).1 (L168 e1 e2 n (x.num,(x.den:ℤ))).2):R)) ≤
   φ x.num (x.den:ℤ):=by
 set X:ℤ:=x.num;set Z:ℤ:=(x.den:ℤ)
 have hZ0:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
 have hcop0:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
 let gn:ℕ→ℕ:=fun n=>Int.gcd (L168 e1 e2 n (X,Z)).1 (L168 e1 e2 n (X,Z)).2
 let An:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).1/(gn n:ℤ)
 let Bn:ℕ→ℤ:=fun n=>(L168 e1 e2 n (X,Z)).2/(gn n:ℤ)
 have hinv:∀ n:ℕ,gn n≠0∧IsCoprime (An n) (Bn n) ∧
   (4:R)^(-(n:ℤ))*(vN p (gn n):R)+(4:R)^(-(n:ℤ))*φ (An n) (Bn n) ≤ φ X Z:=by
  intro n;induction n with
  | zero =>
   have hg0:gn 0=1:=by simpa [gn,L130,X,Z,Int.gcd] using x.reduced
   have hA0:An 0=X:=by simp [An,L130,hg0]
   have hB0:Bn 0=Z:=by simp [Bn,L130,hg0]
   refine ⟨by omega,by rw [hA0,hB0];exact hcop0,?_⟩
   rw [hg0,hA0,hB0];simp
  | succ j ih =>
   rcases ih with ⟨hgj0,hcopj,htele⟩
   obtain ⟨hgs0,hvgs⟩:=hstep hcopj
   set gs:=Int.gcd (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j))
   have hpj_eq:L168 e1 e2 j (X,Z)=((gn j:ℤ)*An j,(gn j:ℤ)*Bn j):=by
    ext <;> exact (mul_ediv_cancel' (by first | exact Int.gcd_dvd_left _ _ | exact Int.gcd_dvd_right _ _)).symm
   have hnext_eq:L168 e1 e2 (j+1) (X,Z) =
     ((gn j:ℤ)^4*dupF e1 e2 (An j) (Bn j),(gn j:ℤ)^4*dupG e1 e2 (An j) (Bn j)):=by
    rw [L129,hpj_eq]
    simpa [L129,L130,L171] using
     L59 (e1:=e1) (e2:=e2) (c:=(gn j:ℤ)) (X:=An j) (Z:=Bn j) 1
   have hgn_succ:gn (j+1)=gn j^4*gs:=by
    dsimp [gn];rw [hnext_eq,Int.gcd_mul_left,natAbs_pow,natAbs_natCast]
   have hgn_succ0:gn (j+1)≠0:=by rw [hgn_succ];exact mnz (pnz 4 hgj0) hgs0
   have hgj4_pos:0 < (gn j:ℤ)^4:=pow_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hgj0)) 4
   have hAn_succ:An (j+1)=dupF e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [An];rw [hnext_eq,hgn_succ,show ((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ) by push_cast;rfl,
     Int.mul_ediv_mul_of_pos _ _ hgj4_pos]
   have hBn_succ:Bn (j+1)=dupG e1 e2 (An j) (Bn j)/(gs:ℤ):=by
    dsimp [Bn];rw [hnext_eq,hgn_succ,show ((gn j^4*gs:ℕ):ℤ)=(gn j:ℤ)^4*(gs:ℤ) by push_cast;rfl,
     Int.mul_ediv_mul_of_pos _ _ hgj4_pos]
   have hcop_succ:IsCoprime (An (j+1)) (Bn (j+1)):=by
    rw [hAn_succ,hBn_succ,isCoprime_iff_gcd_eq_one]
    have h1:=mul_ediv_cancel' (Int.gcd_dvd_left (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h2:=mul_ediv_cancel' (Int.gcd_dvd_right (dupF e1 e2 (An j) (Bn j)) (dupG e1 e2 (An j) (Bn j)))
    have h3:Int.gcd ((gs:ℤ)*(dupF e1 e2 (An j) (Bn j)/(gs:ℤ)))
             ((gs:ℤ)*(dupG e1 e2 (An j) (Bn j)/(gs:ℤ))) =
      gs*Int.gcd (dupF e1 e2 (An j) (Bn j)/(gs:ℤ)) (dupG e1 e2 (An j) (Bn j)/(gs:ℤ)):=by
     rw [Int.gcd_mul_left,natAbs_natCast]
    rw [h1,h2] at h3
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hgs0) (by simpa [gs] using h3.symm)
   have hv_succ:vN p (gn (j+1))=4*vN p (gn j)+vN p gs:=by
    rw [hgn_succ,vN_mul (pnz 4 hgj0) hgs0]
    have h2:gn j^2≠0:=pnz 2 hgj0
    have h3:gn j^3≠0:=pnz 3 hgj0
    rw [show gn j^4=gn j*gn j^3 by ring,vN_mul hgj0 h3,
      show gn j^3=gn j*gn j^2 by ring,vN_mul hgj0 h2,
      show gn j^2=gn j*gn j by ring,vN_mul hgj0 hgj0];omega
   refine ⟨hgn_succ0,hcop_succ,?_⟩
   rw [hv_succ,hAn_succ,hBn_succ];push_cast
   have h4_succ:(4:R)^(-((j:ℤ)+1))=(1/4:R)*(4:R)^(-(j:ℤ)):=by
    rw [neg_add,zpow_add₀ (by norm_num:(4:R)≠0)];norm_num;ring
   have h4nn:(0:R) ≤ (4:R)^(-(j:ℤ)):=zpow_nonneg (by norm_num) _
   rw [h4_succ];nlinarith
 have hlim:=L14 (p:=p) he1 he2 h12 (Or.inr hZ0) (X:=X) (Z:=Z)
 refine le_of_tendsto hlim (Eventually.of_forall fun n=>?_)
 have ⟨_,_,htele⟩:=hinv n
 have h4nn:(0:R) ≤ (4:R)^(-(n:ℤ)):=zpow_nonneg (by norm_num) _
 have hnn:=hφ_nn (An n) (Bn n)
 nlinarith
lemma L16 {z:Z} {n:ℕ} (hz:z≠0) :
  (2:Z)^n∣z↔n ≤ vN 2 z.natAbs:=by
 rw [show (2:Z)^n=((2^n:ℕ):Z) by push_cast;rfl,natCast_dvd,
   dvd_iff_ord (inaz hz)]
lemma L92 {e1 e2:ℤ} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0)
  (hm:1 ≤ vN 2 (e1-e2).natAbs)
  {A B:ℤ} (hcop:IsCoprime A B) :
  let m:=vN 2 (e1-e2).natAbs
  let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
  let U:=A-e1*B;let U':=F/(g:ℤ)-e1*(G/(g:ℤ))
  g≠0 ∧
  (¬ (2:ℤ)∣U→ vN 2 g=0∧¬ (2:ℤ)∣U') ∧
  ((2:ℤ)∣U →
   (U≠0∧vN 2 U.natAbs=1 →
    (m=1→ vN 2 g ≤ 2) ∧
    (m=2→ vN 2 g ≤ 4) ∧
    (3 ≤ m→ vN 2 g=4∧¬ (2:ℤ)∣U')) ∧
   (U≠0∧2 ≤ vN 2 U.natAbs∧vN 2 U.natAbs+1 < m →
    vN 2 g=2*vN 2 U.natAbs+2 ∧
    ((2*vN 2 U.natAbs < m→U'≠0∧vN 2 U'.natAbs=2*vN 2 U.natAbs-2) ∧
     (2*vN 2 U.natAbs=m→(2:ℤ)^m∣U') ∧
     (m < 2*vN 2 U.natAbs→U'≠0∧vN 2 U'.natAbs=2*m-2*vN 2 U.natAbs-2))) ∧
   ((2:ℤ)^(m-1)∣U →
    (m=1→ vN 2 g ≤ 2) ∧
    (m=2→ vN 2 g ≤ 4) ∧
    (3 ≤ m→ vN 2 g=2*m∧¬ (2:ℤ)∣U'))):=by
 intro m F G g U U'
 have hp2:Nat.Prime 2:=prime_two
 have hpZ:Prime (2:ℤ):=prime_iff_prime_int.mp hp2
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz he2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hnd1:¬ (2:ℤ)∣e1:=fun hd=>by
  have:=(L16 (n:=1) he1).mp (by simpa using hd);omega
 have hAB_ne:A≠0∨B≠0:=by
  by_contra h;push Not at h
  have h1:=isCoprime_iff_gcd_eq_one.mp hcop
  rw [h.1,h.2] at h1;norm_num at h1
 have hFG_ne:F≠0∨G≠0:=by
  have hne:=L99 h1q h2q h12q
   (by rcases hAB_ne with h | h <;> [left;right] <;> exact icnz h) (X:=(A:Q)) (Z:=(B:Q))
  have hm1:=L142 (castRingHom Q) e1 e2 A B 1
  simp only [L129,L130,coe_castRingHom] at hm1
  rw [hm1] at hne
  rcases hne with h | h <;> [left;right] <;> exact fun h0=>h (by simp [F,G,L171,h0])
 have hg0:g≠0:=(gcd_pos_iff.mpr hFG_ne).ne'
 have hF_eq:F=(U^2+2*e1*B*U+e1*(e1-e2)*B^2)^2:=by dsimp [F,dupF,U];ring
 have hG_eq:G=4*A*B*U*(U+(e1-e2)*B):=by dsimp [G,dupG,U];ring
 have hFsubG:F-e1*G=(U^2-e1*(e1-e2)*B^2)^2:=by dsimp [F,G,dupF,dupG,U];ring
 have hmul_sub:(g:ℤ)*U'=F-e1*G:=by
  dsimp [U']
  rw [mul_sub,mul_ediv_cancel' (Int.gcd_dvd_left F G),← mul_assoc,mul_comm (g:ℤ) e1,mul_assoc,
    mul_ediv_cancel' (Int.gcd_dvd_right F G)]
 have hpm_e12:(2:ℤ)^m∣e1-e2:=(L16 (snz h12)).mpr le_rfl
 have hval_eq:∀ {z:ℤ} {n:ℕ},z≠0→(2:ℤ)^n∣z→¬ (2:ℤ)^(n+1)∣z→ vN 2 z.natAbs=n:=by
  intro z n hz h1 h2
  have hle:=(L16 hz).mp h1
  have hlt:¬ n+1 ≤ vN 2 z.natAbs:=fun hge=>h2 ((L16 hz).mpr hge)
  omega
 have hval_add_lt:∀ {a b:ℤ} {n:ℕ},a≠0→ vN 2 a.natAbs=n→(2:ℤ)^(n+1)∣b →
   a+b≠0∧vN 2 (a+b).natAbs=n:=by
  intro a b n ha hva hdb
  have hda:(2:ℤ)^n∣a:=(L16 ha).mpr hva.ge
  have hnda:¬ (2:ℤ)^(n+1)∣a:=fun h=>by
   have:=(L16 ha).mp h;omega
  have hne:a+b≠0:=fun h0=>hnda (by rw [show a=-b by linarith];exact dvd_neg.mpr hdb)
  refine ⟨hne,hval_eq hne (dvd_add hda (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) hdb)) (fun hd=>hnda (by simpa using dvd_sub hd hdb))⟩
 have hval_sub_lt:∀ {a b:ℤ} {n:ℕ},a≠0→ vN 2 a.natAbs=n→(2:ℤ)^(n+1)∣b →
   a-b≠0∧vN 2 (a-b).natAbs=n:=fun ha hva hdb=>by
  have ⟨hne,hv⟩:=hval_add_lt ha hva (dvd_neg.mpr hdb)
  rw [← sub_eq_add_neg] at hne hv;exact ⟨hne,hv⟩
 refine ⟨hg0,?_,?_⟩
 ·
  intro hU0
  have hp_e12:(2:ℤ)∣e1-e2:=by simpa using dvd_trans (pow_dvd_pow (2:ℤ) hm) hpm_e12
  have hnd_Fsub:¬ (2:ℤ)∣F-e1*G:=by
   rw [hFsubG];intro hd
   have hb:=hpZ.dvd_of_dvd_pow hd
   have h2':(2:ℤ)∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r hp_e12 e1) _
   exact hU0 (hpZ.dvd_of_dvd_pow (by simpa using dvd_add hb h2'))
  have hnd_g:¬ (2:ℤ)∣(g:ℤ):=fun hd =>
   hnd_Fsub (dvd_trans hd (dvd_sub (Int.gcd_dvd_left F G) (dvd_mul_r (Int.gcd_dvd_right F G) e1)))
  exact ⟨vN_zero (fun hd=>hnd_g (natCast_dvd_natCast.mpr hd)),
   fun hd=>hnd_Fsub (by rw [← hmul_sub];exact dvd_mul_r hd _)⟩
 intro hU2
 have hndB:¬ (2:ℤ)∣B:=fun hdB=>hpZ.not_isUnit (hcop.isUnit_of_dvd'
  (by rw [show A=U+e1*B by dsimp [U];ring];exact dvd_add hU2 (dvd_mul_r hdB e1)) hdB)
 have hndA:¬ (2:ℤ)∣A:=fun hdA =>
  L7 hnd1 hndB (by rw [show e1*B=A-U by dsimp [U];ring];exact dvd_sub hdA hU2)
 have hA0:A≠0:=fun h=>hndA (h ▸ dvd_zero _)
 have hB0:B≠0:=fun h=>hndB (h ▸ dvd_zero _)
 have hvA:vN 2 A.natAbs=0:=vN_zero (fun hd=>hndA (indm hd))
 have hvB:vN 2 B.natAbs=0:=vN_zero (fun hd=>hndB (indm hd))
 have hE0:e1*(e1-e2)*B^2≠0:=mnz (mnz he1 (snz h12)) (pnz 2 hB0)
 have hvE:vN 2 (e1*(e1-e2)*B^2).natAbs=m:=by
  have h1a:=inaz he1;have h12a:=inaz (snz h12);have hBa:=inaz hB0
  simp only [natAbs_mul,natAbs_pow]
  rw [vN_mul (mnz h1a h12a) (pnz 2 hBa),vN_mul h1a h12a,sq,vN_mul hBa hBa,hv1,hvB];omega
 have h2m_E:(2:ℤ)^m∣e1*(e1-e2)*B^2:=dvd_mul_l (dvd_mul_r hpm_e12 e1) _
 have hvG_of:∀ {k:ℕ},U≠0→ vN 2 U.natAbs=k→k < m→G≠0∧vN 2 G.natAbs=2*k+2:=by
  intro k hU0 hvU hkm
  have ⟨hU2ne,hvU2⟩:=hval_add_lt hU0 hvU (dvd_trans (pow_dvd_pow _ (by omega:k+1 ≤ m)) (dvd_mul_l hpm_e12 B))
  have hGne:G≠0:=by rw [hG_eq];exact mnz (mnz (mnz (mnz (by norm_num) hA0) hB0) hU0) hU2ne
  refine ⟨hGne,?_⟩
  rw [hG_eq]
  have h4a:(4:ℤ).natAbs≠0:=by norm_num
  have hv4:vN 2 (4:ℤ).natAbs=2:=by rw [show (4:ℤ).natAbs=2^2 by norm_num,padicValNat.prime_pow]
  simp only [natAbs_mul]
  rw [vN_mul (mnz (mnz (mnz h4a (inaz hA0)) (inaz hB0)) (inaz hU0)) (inaz hU2ne),
    vN_mul (mnz (mnz h4a (inaz hA0)) (inaz hB0)) (inaz hU0),
    vN_mul (mnz h4a (inaz hA0)) (inaz hB0),
    vN_mul h4a (inaz hA0),hv4,hvA,hvB,hvU,hvU2];omega
 have hvg_le_of_dvd:∀ {z:ℤ},z≠0→(g:ℤ)∣z→ vN 2 g ≤ vN 2 z.natAbs:=by
  intro z hz hdz
  obtain ⟨q,hq⟩:=indp hdz
  have hq0:q≠0:=right_ne_zero_of_mul (hq ▸ inaz hz)
  have hv:=congrArg (vN 2) hq
  rw [vN_mul hg0 hq0] at hv;omega
 have hvg_ge_of:∀ {n:ℕ},(2:ℤ)^n∣F→(2:ℤ)^n∣G→n ≤ vN 2 g:=fun hF hG =>
  (dvd_iff_ord hg0).mp (Int.dvd_gcd (by push_cast;exact hF) (by push_cast;exact hG))
 have hsub_split:∀ {n:ℕ},F-e1*G≠0→ vN 2 (F-e1*G).natAbs=n →
   U'≠0∧vN 2 g+vN 2 U'.natAbs=n:=by
  intro n hFne hvF
  have hU'ne:U'≠0:=fun h0=>hFne (by rw [← hmul_sub,h0,mul_zero])
  have hv:=congrArg (fun z:ℤ=>vN 2 z.natAbs) hmul_sub
  rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hU'ne),hvF] at hv
  exact ⟨hU'ne,hv⟩
 refine ⟨?_,?_,?_⟩
 ·
  rintro ⟨hU0,hvU1⟩
  have h2U:(2:ℤ)∣U:=hU2
  have h4_U2:(2:ℤ)^2∣U^2:=by obtain ⟨q,hq⟩:=h2U;exact ⟨q^2,by rw [hq];ring⟩
  have hvU2:vN 2 (U^2).natAbs=2:=by
   rw [natAbs_pow,sq,vN_mul (inaz hU0) (inaz hU0),hvU1]
  refine ⟨fun hm1=>?_,fun hm2=>?_,fun hm3=>?_⟩
  ·
   have ⟨hbne,hvb⟩:=hval_sub_lt (b:=U^2) hE0 hvE (by rw [hm1];exact h4_U2)
   have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 (by intro h;apply hbne;linarith)
   have hvF:vN 2 (F-e1*G).natAbs=2:=by
    rw [hFsubG,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
      natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb,hm1]
   exact (hvg_le_of_dvd hFne (by rw [← hmul_sub];exact dvd_mul_right _ _)).trans_eq hvF
  ·
   have ⟨hGne,hvG⟩:=hvG_of hU0 hvU1 (by omega)
   exact (hvg_le_of_dvd hGne (Int.gcd_dvd_right F G)).trans_eq hvG
  have ⟨hGne,hvG⟩:=hvG_of hU0 hvU1 (by omega)
  have h16_G:(2:ℤ)^4∣G:=(L16 hGne).mpr (by omega)
  have h4_base:(2:ℤ)^2∣U^2+2*e1*B*U+e1*(e1-e2)*B^2 :=
   dvd_add (dvd_add h4_U2 (by obtain ⟨q,hq⟩:=h2U;exact ⟨e1*B*q,by rw [hq];ring⟩))
    (dvd_trans (pow_dvd_pow _ (by omega:2 ≤ m)) h2m_E)
  have h16_F:(2:ℤ)^4∣F:=by rw [hF_eq];obtain ⟨q,hq⟩:=h4_base;exact ⟨q^2,by rw [hq];ring⟩
  have hvg_eq:vN 2 g=4:=le_antisymm ((hvg_le_of_dvd hGne (Int.gcd_dvd_right F G)).trans_eq hvG) (hvg_ge_of h16_F h16_G)
  have ⟨hbne,hvb⟩:=hval_sub_lt (pnz 2 hU0) hvU2 (dvd_trans (pow_dvd_pow _ (by omega:3 ≤ m)) h2m_E)
  have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 hbne
  have hvF:vN 2 (F-e1*G).natAbs=4:=by
   rw [hFsubG,natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb]
  have ⟨hU'ne,hsp⟩:=hsub_split hFne hvF
  exact ⟨hvg_eq,fun hd=>by have:=(L16 (n:=1) hU'ne).mp (by simpa using hd);omega⟩
 rintro ⟨hU0,hk2,hkm⟩
 set k:=vN 2 U.natAbs
 have ⟨hGne,hvG⟩:=hvG_of hU0 rfl (by omega)
 have h2k_U:(2:ℤ)^k∣U:=(L16 hU0).mpr le_rfl
 have h2k1_base:(2:ℤ)^(k+1)∣U^2+2*e1*B*U+e1*(e1-e2)*B^2:=by
  have hU2d:(2:ℤ)^(k+1)∣U^2:=by
   obtain ⟨q,hq⟩:=h2k_U
   exact ⟨(2:ℤ)^(k-1)*q^2,by
    rw [hq];have:k+1+(k-1)=k+k:=by omega
    calc
     ((2:ℤ)^k*q)^2=(2:ℤ)^(k+k)*q^2:=by rw [pow_add];ring
     _ = (2:ℤ)^(k+1+(k-1))*q^2:=by rw [this]
     _ = (2:ℤ)^(k+1)*((2:ℤ)^(k-1)*q^2):=by rw [pow_add];ring⟩
  have hmid:(2:ℤ)^(k+1)∣2*e1*B*U:=by
   obtain ⟨q,hq⟩:=h2k_U;exact ⟨e1*B*q,by rw [hq,pow_succ];ring⟩
  exact dvd_add (dvd_add hU2d hmid) (dvd_trans (pow_dvd_pow _ (by omega:k+1 ≤ m)) h2m_E)
 have hF_dvd:(2:ℤ)^(2*k+2)∣F:=by
  rw [hF_eq];obtain ⟨q,hq⟩:=h2k1_base
  exact ⟨q^2,by rw [hq,show 2*k+2=(k+1)+(k+1) by omega,pow_add];ring⟩
 have hG_dvd:(2:ℤ)^(2*k+2)∣G:=(L16 hGne).mpr hvG.ge
 have hvg_eq:vN 2 g=2*k+2 :=
  le_antisymm ((hvg_le_of_dvd hGne (Int.gcd_dvd_right F G)).trans_eq hvG) (hvg_ge_of hF_dvd hG_dvd)
 have hvU2:vN 2 (U^2).natAbs=2*k:=by
  rw [natAbs_pow,sq,vN_mul (inaz hU0) (inaz hU0)];omega
 refine ⟨hvg_eq,?_,?_,?_⟩
 ·
  intro h2k_lt
  have ⟨hbne,hvb⟩:=hval_sub_lt (pnz 2 hU0) hvU2 (dvd_trans (pow_dvd_pow _ (by omega:2*k+1 ≤ m)) h2m_E)
  have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 hbne
  have hvF:vN 2 (F-e1*G).natAbs=4*k:=by
   rw [hFsubG,natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb];omega
  have ⟨hU'ne,hsp⟩:=hsub_split hFne hvF
  exact ⟨hU'ne,by omega⟩
 intro h2k_eq
 have h2m_U2:(2:ℤ)^m∣U^2:=(L16 (pnz 2 hU0)).mpr (by omega)
 obtain ⟨q1,hq1⟩:=h2m_U2;obtain ⟨q2,hq2⟩:=h2m_E
 have hndq1:¬ (2:ℤ)∣q1:=fun hd=>by
  have hd':(2:ℤ)^(m+1)∣U^2:=by obtain ⟨r,rfl⟩:=hd;exact ⟨r,by rw [hq1,pow_succ];ring⟩
  have:=(L16 (pnz 2 hU0)).mp hd';omega
 have hndq2:¬ (2:ℤ)∣q2:=fun hd=>by
  have hd':(2:ℤ)^(m+1)∣e1*(e1-e2)*B^2:=by obtain ⟨r,rfl⟩:=hd;exact ⟨r,by rw [hq2,pow_succ];ring⟩
  have:=(L16 hE0).mp hd';omega
 have h2_q12:(2:ℤ)∣q1-q2:=by
  have h1:q1 % 2=1:=by omega
  have h2:q2 % 2=1:=by omega
  omega
 have hd_m1:(2:ℤ)^(m+1)∣U^2-e1*(e1-e2)*B^2:=by
  obtain ⟨r,hr⟩:=h2_q12
  exact ⟨r,by rw [hq1,hq2,pow_succ];linear_combination (2:ℤ)^m*hr⟩
 have hd_Fsub:(2:ℤ)^(2*m+2)∣F-e1*G:=by
  rw [hFsubG];obtain ⟨r,hr⟩:=hd_m1
  exact ⟨r^2,by rw [hr,show 2*m+2=(m+1)+(m+1) by omega,pow_add];ring⟩
 by_cases hU'0:U'=0
 · rw [hU'0];exact dvd_zero _
 have hvF_ge:2*m+2 ≤ vN 2 (F-e1*G).natAbs :=
  (L16 (by rw [← hmul_sub];exact mnz (natCast_ne_zero.mpr hg0) hU'0)).mp hd_Fsub
 have hv:=congrArg (fun z:ℤ=>vN 2 z.natAbs) hmul_sub
 rw [natAbs_mul,natAbs_natCast,vN_mul hg0 (inaz hU'0),hvg_eq] at hv
 exact (L16 hU'0).mpr (by omega)
 intro h2k_gt
 have hU2_dvd:(2:ℤ)^(m+1)∣U^2:=(L16 (pnz 2 hU0)).mpr (by omega)
 have ⟨hbne,hvb⟩:=hval_sub_lt hE0 hvE hU2_dvd
 have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 (by intro h;apply hbne;linarith)
 have hvF:vN 2 (F-e1*G).natAbs=2*m:=by
  rw [hFsubG,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
    natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb];omega
 have ⟨hU'ne,hsp⟩:=hsub_split hFne hvF
 exact ⟨hU'ne,by omega⟩
 intro hUm1
 refine ⟨fun hm1=>?_,fun hm2=>?_,fun hm3=>?_⟩
 ·
  have hU2d:(2:ℤ)^2∣U^2:=by obtain ⟨q,hq⟩:=hU2;exact ⟨q^2,by rw [hq];ring⟩
  have ⟨hbne,hvb⟩:=hval_sub_lt (b:=U^2) hE0 hvE (by rw [hm1];exact hU2d)
  have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 (by intro h;apply hbne;linarith)
  have hvF:vN 2 (F-e1*G).natAbs=2:=by
   rw [hFsubG,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
     natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb,hm1]
  exact (hvg_le_of_dvd hFne (by rw [← hmul_sub];exact dvd_mul_right _ _)).trans_eq hvF
 by_cases h4U:(2:ℤ)^2∣U
 ·
  have h16_U2:(2:ℤ)^4∣U^2:=by obtain ⟨q,hq⟩:=h4U;exact ⟨q^2,by rw [hq];ring⟩
  have ⟨hbne,hvb⟩:=hval_sub_lt hE0 hvE (dvd_trans (pow_dvd_pow _ (by omega:m+1 ≤ 4)) h16_U2)
  have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 (by intro h;apply hbne;linarith)
  have hvF:vN 2 (F-e1*G).natAbs=4:=by
   rw [hFsubG,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
     natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb,hm2]
  exact (hvg_le_of_dvd hFne (by rw [← hmul_sub];exact dvd_mul_right _ _)).trans_eq hvF
 ·
  have hU0:U≠0:=fun h0=>h4U (h0 ▸ dvd_zero _)
  have hvU1:vN 2 U.natAbs=1:=hval_eq hU0 (by simpa using hU2) h4U
  have ⟨hGne,hvG⟩:=hvG_of hU0 hvU1 (by omega)
  exact (hvg_le_of_dvd hGne (Int.gcd_dvd_right F G)).trans_eq hvG
 have hU2_dvd:(2:ℤ)^(m+1)∣U^2:=by
  obtain ⟨q,hq⟩:=hUm1
  exact ⟨(2:ℤ)^(m-3)*q^2,by
   rw [hq];have:m+1+(m-3)=(m-1)+(m-1):=by omega
   calc
    ((2:ℤ)^(m-1)*q)^2=(2:ℤ)^((m-1)+(m-1))*q^2:=by rw [pow_add];ring
    _ = (2:ℤ)^(m+1+(m-3))*q^2:=by rw [this]
    _ = (2:ℤ)^(m+1)*((2:ℤ)^(m-3)*q^2):=by rw [pow_add];ring⟩
 have ⟨hbne,hvb⟩:=hval_sub_lt hE0 hvE hU2_dvd
 have hFne:F-e1*G≠0:=by rw [hFsubG];exact pnz 2 (by intro h;apply hbne;linarith)
 have hvF:vN 2 (F-e1*G).natAbs=2*m:=by
  rw [hFsubG,show U^2-e1*(e1-e2)*B^2=-(e1*(e1-e2)*B^2-U^2) by ring,neg_sq,
    natAbs_pow,sq,vN_mul (inaz hbne) (inaz hbne),hvb];omega
 have h2m_F:(2:ℤ)^(2*m)∣F:=by
  rw [hF_eq]
  have h1:(2:ℤ)^m∣U^2:=dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) hU2_dvd
  have h2:(2:ℤ)^m∣2*e1*B*U:=by
   have hm1':(2:ℤ)^m=(2:ℤ)^(m-1)*2:=by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
   obtain ⟨q,hq⟩:=hUm1;exact ⟨e1*B*q,by rw [hq,hm1'];ring⟩
  obtain ⟨q,hq⟩:=dvd_add (dvd_add h1 h2) h2m_E
  exact ⟨q^2,by rw [hq,two_mul,pow_add];ring⟩
 have h2m_G:(2:ℤ)^(2*m)∣G:=by
  rw [hG_eq]
  have h2:(2:ℤ)^(m-1)∣U+(e1-e2)*B :=
   dvd_add hUm1 (dvd_mul_l (dvd_trans (pow_dvd_pow _ (by omega:m-1 ≤ m)) hpm_e12) B)
  obtain ⟨q1,hq1⟩:=hUm1;obtain ⟨q2,hq2⟩:=h2
  exact ⟨A*B*q1*q2,by
   rw [hq2,hq1];have:2*m=(m-1)+(m-1)+2:=by omega
   rw [this,pow_add,pow_add];norm_num;ring⟩
 have hvg_eq:vN 2 g=2*m :=
  le_antisymm ((hvg_le_of_dvd hFne (by rw [← hmul_sub];exact dvd_mul_right _ _)).trans_eq hvF) (hvg_ge_of h2m_F h2m_G)
 have ⟨hU'ne,hsp⟩:=hsub_split hFne hvF
 exact ⟨hvg_eq,fun hd=>by have:=(L16 (n:=1) hU'ne).mp (by simpa using hd);omega⟩
lemma L28 {e1 e2:ℤ}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (hv2:vN 2 e2.natAbs=0)
  (hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  let m:=vN 2 (e1-e2).natAbs
  let M:=m-4
  let j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
  (1/2:R)*L149 ((j0:R)/(2*(M:R)))*(2*(M:R))*log 2 ≤
   lamP e1 e2 2 (.some x y hP):=by
 intro m M j0
 have hMpos:(0:R) < (M:R):=cast_pos.mpr (by omega)
 have hM0:(M:R)≠0:=hMpos.ne'
 have hlog2:0 ≤ log 2:=log_nonneg (by norm_num)
 have hvD:=L49 he1 h2 h12 hv1 hv2
 let ψ2:ℕ→R:=fun j=>2+(j:R)*(2*(M:R)-(j:R))/(2*(M:R))
 let T:ℕ→ℕ:=fun j=>if 2*j ≤ M then 2*j else 2*M-2*j
 have hψ2_step:∀ j ≤ M,4*ψ2 j - ψ2 (T j)=2*(j:R)+6:=by
  intro j hj;dsimp only [T,ψ2]
  split_ifs with h2j
  · push_cast;field_simp [hM0];ring
  · rw [cast_sub (by omega:2*j ≤ 2*M)];push_cast;field_simp [hM0];ring
 let φ:ℤ→ℤ→R:=fun A B =>
  let U:=A-e1*B
  if ¬ (2:ℤ)∣U then 0
  else if U=0 then ψ2 M
  else if vN 2 U.natAbs=1 then 1
  else ψ2 (min M (vN 2 U.natAbs-2))
 have hψ2_nn:∀ j ≤ M,0 ≤ ψ2 j:=fun j hj=>by
  dsimp [ψ2];have:(j:R) ≤ (M:R):=by exact_mod_cast hj
  have:0 ≤ 2*(M:R)-(j:R):=by linarith
  positivity
 have hφ_nn:∀ A B,0 ≤ φ A B:=fun A B=>by
  dsimp only [φ];split_ifs <;> first | exact le_rfl | exact zero_le_one | exact hψ2_nn _ le_rfl | exact hψ2_nn _ minLeft
 have hstep:∀ {A B:ℤ},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN 2 g:R) ≤ 4*φ A B - φ (F/(g:ℤ)) (G/(g:ℤ)):=by
  intro A B hcop F G g
  have hdp:=L92 he1 h2 h12 hv1 (by omega) hcop
  rcases hdp with ⟨hg0,hodd,heven⟩
  refine ⟨hg0,?_⟩
  set U:=A-e1*B;set U':=F/(g:ℤ)-e1*(G/(g:ℤ))
  by_cases h2U:(2:ℤ)∣U
  ·
   rcases heven h2U with ⟨hk1,hmid,hbig⟩
   by_cases hUm1:(2:ℤ)^(m-1)∣U
   ·
    obtain ⟨hvg,hndU'⟩:=(hbig hUm1).2.2 (by omega)
    have hφ_cur:φ A B=ψ2 M:=by
     dsimp only [φ];change (if ¬ (2:ℤ)∣U then 0 else if U=0 then ψ2 M else if vN 2 U.natAbs=1 then 1 else ψ2 (min M (vN 2 U.natAbs-2)))=ψ2 M
     rw [if_neg (not_not.mpr h2U)]
     by_cases hU0:U=0
     · rw [if_pos hU0]
     ·
      have hge:=(L16 hU0).mp hUm1
      rw [if_neg hU0,if_neg (by omega),min_eq_left (by omega)]
    have hφ_next:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [if_pos hndU']
    rw [hvg,hφ_cur,hφ_next];dsimp [ψ2]
    have hm_eq:(m:R)=(M:R)+4:=by dsimp [M];rw [cast_sub (by omega:4 ≤ m)];push_cast;ring
    push_cast;rw [hm_eq];field_simp [hM0];linarith
   have hU0:U≠0:=fun h0=>hUm1 (h0 ▸ dvd_zero _)
   have hvU_lt:vN 2 U.natAbs < m-1:=by
    by_contra hge;push Not at hge
    exact hUm1 ((L16 hU0).mpr hge)
   have hvU_ge1:1 ≤ vN 2 U.natAbs:=(L16 (n:=1) hU0).mp (by simpa using h2U)
   by_cases hv1U:vN 2 U.natAbs=1
   ·
    obtain ⟨hvg,hndU'⟩:=(hk1 ⟨hU0,hv1U⟩).2.2 (by omega)
    have hφ_cur:φ A B=1:=by dsimp [φ];rw [if_neg (not_not.mpr h2U),if_neg hU0,if_pos hv1U]
    have hφ_next:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [if_pos hndU']
    rw [hvg,hφ_cur,hφ_next];norm_num
   set k:=vN 2 U.natAbs
   set j:=k-2
   have hj_le:j ≤ M:=by omega
   obtain ⟨hvg,hlt,heq,hgt⟩:=hmid ⟨hU0,by omega,by omega⟩
   have hφ_cur:φ A B=ψ2 j:=by
    dsimp [φ];rw [if_neg (not_not.mpr h2U),if_neg hU0,if_neg hv1U,min_eq_right hj_le]
   have hφ_next:φ (F/(g:ℤ)) (G/(g:ℤ))=ψ2 (T j):=by
    by_cases h2k_lt:2*k < m
    ·
     obtain ⟨hU'0,hvU'⟩:=hlt h2k_lt
     have h2U':(2:ℤ)∣U':=by simpa using (L16 (n:=1) hU'0).mpr (by omega)
     dsimp only [φ,T]
     change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
      ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
     rw [if_neg (not_not.mpr h2U'),if_neg hU'0,if_neg (show vN 2 U'.natAbs≠1 by omega),
       if_pos (show 2*j ≤ M by omega),hvU',min_eq_right (by omega)]
     congr 1;omega
    by_cases h2k_eq:2*k=m
    ·
     have h2mU':=heq h2k_eq
     have h2U':(2:ℤ)∣U':=by simpa using dvd_trans (pow_dvd_pow (2:ℤ) (by omega:1 ≤ m)) h2mU'
     dsimp only [φ,T]
     change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
      ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
     rw [if_neg (not_not.mpr h2U'),if_pos (show 2*j ≤ M by omega)]
     split_ifs with hU'0 h1
     · congr 1;omega
     · have:=(L16 hU'0).mp h2mU';omega
     · have:=(L16 hU'0).mp h2mU';rw [min_eq_left (by omega)];congr 1;omega
    obtain ⟨hU'0,hvU'⟩:=hgt (by omega)
    have h2U':(2:ℤ)∣U':=by simpa using (L16 (n:=1) hU'0).mpr (by omega)
    dsimp only [φ,T]
    change (if ¬ (2:ℤ)∣U' then 0 else if U'=0 then ψ2 M else if vN 2 U'.natAbs=1 then 1 else ψ2 (min M (vN 2 U'.natAbs-2))) =
     ψ2 (if 2*j ≤ M then 2*j else 2*M-2*j)
    rw [if_neg (not_not.mpr h2U'),if_neg hU'0,if_neg (show vN 2 U'.natAbs≠1 by omega),
      if_neg (show ¬ 2*j ≤ M by omega),hvU',min_eq_right (by omega)]
    congr 1;omega
   rw [hvg,hφ_cur,hφ_next,hψ2_step j hj_le]
   have hk_eq:(k:R)=(j:R)+2:=by dsimp [j];rw [cast_sub (by omega:2 ≤ k)];push_cast;ring
   push_cast;rw [hk_eq];linarith
  ·
   obtain ⟨hvg,hndU'⟩:=hodd h2U
   have hφ_cur:φ A B=0:=by dsimp [φ];rw [if_pos h2U]
   have hφ_next:φ (F/(g:ℤ)) (G/(g:ℤ))=0:=by dsimp [φ];rw [if_pos hndU']
   rw [hvg,hφ_cur,hφ_next];norm_num
 have hlim_le:=L9 he1 h2 h12 φ hφ_nn hstep (x:=x)
 have hφ0_le:φ x.num (x.den:ℤ) ≤ ψ2 j0:=by
  set X:ℤ:=x.num;set Z:ℤ:=(x.den:ℤ)
  have hZ0:Z≠0:=natCast_ne_zero.mpr x.den_pos.ne'
  have hcop0:IsCoprime X Z:=isCoprime_iff_gcd_eq_one.mpr (by simpa [X,Z,Int.gcd] using x.reduced)
  have hψ2_ge2:∀ j ≤ M,(2:R) ≤ ψ2 j:=fun j hj=>by
   dsimp [ψ2];have:(j:R) ≤ (M:R):=by exact_mod_cast hj
   have:0 ≤ (j:R)*(2*(M:R)-(j:R))/(2*(M:R)):=by
    have:0 ≤ 2*(M:R)-(j:R):=by linarith
    positivity
   linarith
  have hj0_le:j0 ≤ M:=by dsimp [j0];split_ifs <;> [exact le_rfl;exact minLeft]
  by_cases hxe1:x=(e1:Q)
  ·
   have hUX:X-e1*Z=0:=by
    have hx:(X:Q)=(e1:Q)*(Z:Q):=(div_eq_iff (icnz hZ0)).mp (by dsimp [X,Z];rw [cast_natCast,num_div_den x,hxe1])
    exact sub_eq_zero.mpr (by exact_mod_cast hx)
   dsimp [φ,j0];rw [if_neg (not_not.mpr (hUX ▸ dvd_zero _)),if_pos hUX,if_pos hxe1]
  have hUX:X-e1*Z≠0:=fun h0=>hxe1 (by
   have hx2:(X:Q)=(e1:Q)*(Z:Q):=by exact_mod_cast sub_eq_zero.mp h0
   calc
    x=(X:Q)/(Z:Q):=by dsimp [X,Z];rw [cast_natCast,num_div_den x]
    _ = (e1:Q):=(div_eq_iff (icnz hZ0)).mpr hx2)
  dsimp only [φ]
  change (if ¬ (2:ℤ)∣X-e1*Z then 0 else if X-e1*Z=0 then ψ2 M else if vN 2 (X-e1*Z).natAbs=1 then 1 else ψ2 (min M (vN 2 (X-e1*Z).natAbs-2))) ≤ ψ2 j0
  by_cases hndU:¬ (2:ℤ)∣X-e1*Z
  · rw [if_pos hndU];linarith [hψ2_ge2 j0 hj0_le]
  rw [if_neg hndU,if_neg hUX]
  by_cases h1:vN 2 (X-e1*Z).natAbs=1
  · rw [if_pos h1];linarith [hψ2_ge2 j0 hj0_le]
  rw [if_neg h1]
  push Not at hndU
  have hndZ:¬ (2:ℤ)∣Z:=fun hdZ=>(prime_iff_prime_int.mp prime_two).not_isUnit
   (hcop0.isUnit_of_dvd' (by rw [show X=(X-e1*Z)+e1*Z by ring];exact dvd_add hndU (dvd_mul_r hdZ e1)) hdZ)
  have hq:x-(e1:Q)=((X-e1*Z:ℤ):Q)/(Z:Q):=by
   calc
    x-(e1:Q)=(X:Q)/(Z:Q)-(e1:Q):=by dsimp [X,Z];rw [cast_natCast,num_div_den x]
    _ = _:=by push_cast;field_simp [icnz hZ0]
  have hv_eq:vQ 2 (x-(e1:Q))=(vN 2 (X-e1*Z).natAbs:ℤ):=by
   rw [hq,vQ_div (icnz hUX) (icnz hZ0),
     vQ_int,vZ,vQ_int,vZ,
     vN_zero (fun hd=>hndZ (indm hd)),Nat.cast_zero,sub_zero]
  have hv_ge2:2 ≤ vN 2 (X-e1*Z).natAbs:=by
   have:=(L16 (n:=1) hUX).mp (by simpa using hndU);omega
  have hj_eq:j0=min M (vN 2 (X-e1*Z).natAbs-2):=by
   dsimp [j0];rw [if_neg hxe1,hv_eq];congr 1;omega
  rw [hj_eq]
 dsimp only [lamP,L169];rw [hvD]
 have hZnn:0 ≤ (1/2:R)*(vN 2 (x.den:ℤ).natAbs:R)*log 2:=by positivity
 have hB2:(1/2:R)*L149 ((j0:R)/(2*(M:R)))*(2*(M:R)) =
   -(1/2:R)*ψ2 j0+(1/12:R)*((2*m+4:ℕ):R):=by
  dsimp [L149,ψ2]
  have hm_eq:(m:R)=(M:R)+4:=by dsimp [M];rw [cast_sub (by omega:4 ≤ m)];push_cast;ring
  push_cast;rw [hm_eq];field_simp [hM0];ring
 rw [hB2];nlinarith
lemma L58 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (hv2:vN 2 e2.natAbs=0)
  (hm1:1 ≤ vN 2 (e1-e2).natAbs) (hm4:vN 2 (e1-e2).natAbs ≤ 4)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y) :
  (if vN 2 (e1-e2).natAbs=1 then (1/6:R)*log 2 else 0) ≤
   lamP e1 e2 2 (.some x y hP):=by
 set m:=vN 2 (e1-e2).natAbs
 have hvD:=L49 h1 h2 h12 hv1 hv2
 have hlog2:0 ≤ log 2:=log_nonneg (by norm_num)
 have hZnn:0 ≤ (1/2:R)*(vN 2 (x.den:Z).natAbs:R)*log 2:=by positivity
 by_cases hm_le2:m ≤ 2
 ·
  let c0:R:=if m=1 then 2/3 else 4/3
  have hstep:∀ {A B:Z},IsCoprime A B →
    let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
    g≠0∧(vN 2 g:R) ≤ 4*c0-c0:=by
   intro A B hcop F G g
   obtain ⟨hg0,hodd,heven⟩:=L92 h1 h2 h12 hv1 hm1 hcop
   refine ⟨hg0,?_⟩
   by_cases h2U:(2:Z)∣A-e1*B
   ·
    obtain ⟨_,_,hbig⟩:=heven h2U
    have hUm1:(2:Z)^(m-1)∣A-e1*B:=by
     rcases (show m=1∨m=2 by omega) with h | h
     · rw [h];norm_num
     · rw [h];simpa using h2U
    rcases (show m=1∨m=2 by omega) with h | h
    ·
     have hv:=(hbig hUm1).1 h
     dsimp [c0];rw [if_pos h];have:(vN 2 g:R) ≤ 2:=by exact_mod_cast hv
     linarith
    ·
     have hv:=(hbig hUm1).2.1 h
     dsimp [c0];rw [if_neg (by omega)];have:(vN 2 g:R) ≤ 4:=by exact_mod_cast hv
     linarith
   · rw [(hodd h2U).1];dsimp [c0];split_ifs <;> norm_num
  have hlim:=L9 h1 h2 h12 (fun _ _=>c0) (fun _ _=>by dsimp [c0];split_ifs <;> norm_num) hstep (x:=x)
  dsimp only [lamP,L169];rw [hvD,show vN 2 (e1-e2).natAbs=m from rfl]
  rcases (show m=1∨m=2 by omega) with h | h
  · rw [if_pos h];dsimp [c0] at hlim;rw [if_pos h] at hlim;rw [h];push_cast;nlinarith
  · rw [if_neg (by omega)];dsimp [c0] at hlim;rw [if_neg (by omega)] at hlim;rw [h];push_cast;nlinarith
 let φ:Z→Z→R:=fun A B=>if (2:Z)∣A-e1*B then (m:R)/2 else 0
 have hstep:∀ {A B:Z},IsCoprime A B →
   let F:=dupF e1 e2 A B;let G:=dupG e1 e2 A B;let g:=Int.gcd F G
   g≠0∧(vN 2 g:R) ≤ 4*φ A B - φ (F/(g:Z)) (G/(g:Z)):=by
  intro A B hcop F G g
  obtain ⟨hg0,hodd,heven⟩:=L92 h1 h2 h12 hv1 hm1 hcop
  refine ⟨hg0,?_⟩
  set U:=A-e1*B
  by_cases h2U:(2:Z)∣U
  ·
   obtain ⟨hk1,hmid,hbig⟩:=heven h2U
   have hφ_cur:φ A B=(m:R)/2:=by dsimp [φ];rw [if_pos h2U]
   have hφ_le:φ (F/(g:Z)) (G/(g:Z)) ≤ (m:R)/2:=by dsimp [φ];split_ifs <;> [exact le_rfl;positivity]
   by_cases hUm1:(2:Z)^(m-1)∣U
   ·
    obtain ⟨hvg,hndU'⟩:=(hbig hUm1).2.2 (by omega)
    have hφ_next:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [if_neg hndU']
    rw [hvg,hφ_cur,hφ_next];push_cast;linarith
   have hU0:U≠0:=fun h0=>hUm1 (h0 ▸ dvd_zero _)
   have hvU_lt:vN 2 U.natAbs < m-1:=by
    by_contra hge;push Not at hge
    exact hUm1 ((L16 hU0).mpr hge)
   have hvU_ge1:1 ≤ vN 2 U.natAbs:=(L16 (n:=1) hU0).mp (by simpa using h2U)
   by_cases hv1U:vN 2 U.natAbs=1
   ·
    obtain ⟨hvg,hndU'⟩:=(hk1 ⟨hU0,hv1U⟩).2.2 (by omega)
    have hφ_next:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [if_neg hndU']
    rw [hvg,hφ_cur,hφ_next];have:(3:R) ≤ (m:R):=by exact_mod_cast (by omega:3 ≤ m)
    push_cast;linarith
   ·
    obtain ⟨hvg,_⟩:=hmid ⟨hU0,by omega,by omega⟩
    have hm4':m=4:=by omega
    have hvU2:vN 2 U.natAbs=2:=by omega
    rw [hvg,hvU2,hφ_cur];rw [hm4'] at hφ_le ⊢;push_cast;linarith
  ·
   obtain ⟨hvg,hndU'⟩:=hodd h2U
   have hφ_cur:φ A B=0:=by dsimp [φ];rw [if_neg h2U]
   have hφ_next:φ (F/(g:Z)) (G/(g:Z))=0:=by dsimp [φ];rw [if_neg hndU']
   rw [hvg,hφ_cur,hφ_next];norm_num
 have hlim:=L9 h1 h2 h12 φ (fun A B=>by dsimp [φ];split_ifs <;> positivity) hstep (x:=x)
 have hφ0_le:φ x.num (x.den:Z) ≤ (m:R)/2:=by dsimp [φ];split_ifs <;> [exact le_rfl;positivity]
 dsimp only [lamP,L169];rw [hvD,show vN 2 (e1-e2).natAbs=m from rfl,if_neg (by omega)]
 have hm_le4:(m:R) ≤ 4:=by exact_mod_cast hm4
 push_cast;nlinarith
noncomputable def L178 (e1 e2:Z) (u:Q):ℕ :=
 let M:=vN 2 (e1-e2).natAbs-4
 if u=0 then M else min M (vQ 2 u-2).toNat
lemma L165 (e1 e2:Z) (u:Q):L178 e1 e2 u ≤ vN 2 (e1-e2).natAbs-4:=by
 dsimp [L178];split_ifs <;> [exact le_rfl;exact minLeft]
lemma L78 {e1 e2:Z} (hm:5 ≤ vN 2 (e1-e2).natAbs) {u:Q}
  (h:L178 e1 e2 u=0):u≠0∧vQ 2 u ≤ 2:=by
 dsimp [L178] at h
 by_cases hu0:u=0
 · rw [if_pos hu0] at h;omega
 ·
  rw [if_neg hu0] at h
  have h0:(vQ 2 u-2).toNat=0:=by omega
  have hle:vQ 2 u-2 ≤ 0:=toNat_eq_zero.mp h0
  exact ⟨hu0,by omega⟩
lemma L128 {e1 e2:Z} {u:Q}
  (hpos:0 < L178 e1 e2 u) (hlt:L178 e1 e2 u < vN 2 (e1-e2).natAbs-4) :
  u≠0∧vQ 2 u=(L178 e1 e2 u:Z)+2:=by
 dsimp [L178] at hpos hlt ⊢
 by_cases hu0:u=0
 · rw [if_pos hu0] at hlt;omega
 rw [if_neg hu0] at hpos hlt ⊢
 have hv_pos:0 < (vQ 2 u-2).toNat:=by omega
 have hv_nn:0 ≤ vQ 2 u-2:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have hle:(vQ 2 u-2).toNat ≤ vN 2 (e1-e2).natAbs-4:=by omega
 rw [min_eq_right hle,Int.toNat_of_nonneg hv_nn];exact ⟨hu0,by omega⟩
lemma L89 {e1 e2:Z} {u:Q} (hpos:0 < L178 e1 e2 u) :
  L153 2 ((L178 e1 e2 u:Z)+2) u:=by
 by_cases hu0:u=0
 · exact Or.inl hu0
 right;dsimp [L178] at hpos ⊢;rw [if_neg hu0] at hpos ⊢
 have hv_pos:0 < (vQ 2 u-2).toNat:=by omega
 have hv_nn:0 ≤ vQ 2 u-2:=by
  by_contra h;push Not at h;have:=toNat_eq_zero.mpr h.le;omega
 have hle:((min (vN 2 (e1-e2).natAbs-4) (vQ 2 u-2).toNat:ℕ):Z) ≤
   vQ 2 u-2:=by
  calc
   _ ≤ ((vQ 2 u-2).toNat:Z):=by exact_mod_cast minRight
   _ = vQ 2 u-2:=Int.toNat_of_nonneg hv_nn
 omega
lemma L105 {e1 e2:Z}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (_hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x y:Q} (hP:(ratCurve e1 e2).Nonsingular x y)
  (hu:x-(e1:Q)≠0) (hu_pos:2 < vQ 2 (x-(e1:Q)))
  (hu_lt:vQ 2 (x-(e1:Q)) < (vN 2 (e1-e2).natAbs:Z)-2) :
  y≠0∧vQ 2 (y/(x-(e1:Q)))=0 ∧
   L153 2 3 ((y/(x-(e1:Q)))^2-(e1:Q)):=by
 set u:=x-(e1:Q);set d:=(e2:Q)-(e1:Q)
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz h2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 have hd0:d≠0:=snz h12q.symm
 have hve1q:vQ 2 (e1:Q)=0:=by rw [vQ_int,vZ,hv1];rfl
 have hvdq:vQ 2 d=(vN 2 (e1-e2).natAbs:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have heq:y^2=(u+(e1:Q))*u*(u-d):=by
  have:=(L39 h1q h2q h12q x y).mp hP;dsimp [u,d];linear_combination this
 have ⟨hu_e1_ne,hv_ue1⟩:=L84 (p:=2) (a:=(e1:Q)) (b:=u) h1q (Or.inr (by omega))
 rw [add_comm] at hu_e1_ne hv_ue1
 have ⟨hu_d_ne,hv_ud⟩:=L84 (p:=2) (a:=u) (b:=-d) hu (Or.inr (by rw [vQ_neg,hvdq];omega))
 rw [← sub_eq_add_neg] at hu_d_ne hv_ud
 have hy0:y≠0:=fun h0=>by
  rw [h0,zero_pow two_ne_zero] at heq;exact mnz (mnz hu_e1_ne hu) hu_d_ne heq.symm
 have hval:=congrArg (vQ 2) heq
 rw [sq,vQ_mul hy0 hy0,vQ_mul (mnz hu_e1_ne hu) hu_d_ne,
   vQ_mul hu_e1_ne hu,hv_ue1,hve1q,hv_ud] at hval
 have hvyu:vQ 2 (y/u)=0:=by rw [vQ_div hy0 hu];omega
 have hsq_diff:(y/u)^2-(e1:Q)=(u-d)-(e1:Q)*d/u:=by
  rw [div_pow,heq];field_simp [hu];ring
 have hge3:L153 2 3 ((y/u)^2-(e1:Q)):=by
  rw [hsq_diff]
  refine L110 (Or.inr (by rw [hv_ud];omega)) (Or.inr ?_)
  rw [vQ_div (mnz h1q hd0) hu,vQ_mul h1q hd0,hve1q,hvdq];omega
 exact ⟨hy0,hvyu,hge3⟩
lemma L22 {e1 e2:Z}
  (he1:e1≠0) (he2:e2≠0) (he12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (hm:5 ≤ vN 2 (e1-e2).natAbs)
  {x1 y1 x2 y2 x3 y3 ℓ μ:Q}
  (hP1:(ratCurve e1 e2).Nonsingular x1 y1)
  (hP2:(ratCurve e1 e2).Nonsingular x2 y2)
  (hP3:(ratCurve e1 e2).Nonsingular x3 y3)
  (hy1:y1=ℓ*(x1-(e1:Q))+μ) (hy2:y2=ℓ*(x2-(e1:Q))+μ) (hy3:y3=ℓ*(x3-(e1:Q))+μ)
  (hv1_v:(x1-(e1:Q))+(x2-(e1:Q))+(x3-(e1:Q))=ℓ^2-(e1:Q)+((e2:Q)-(e1:Q)))
  (hv2_v:(x1-(e1:Q))*(x2-(e1:Q))+(x2-(e1:Q))*(x3-(e1:Q))+(x3-(e1:Q))*(x1-(e1:Q)) =
   -((e1:Q)*((e2:Q)-(e1:Q))+2*ℓ*μ))
  (hv3_v:(x1-(e1:Q))*(x2-(e1:Q))*(x3-(e1:Q))=μ^2)
  (hj12:L178 e1 e2 (x1-(e1:Q)) ≤ L178 e1 e2 (x2-(e1:Q)))
  (hj23:L178 e1 e2 (x2-(e1:Q)) ≤ L178 e1 e2 (x3-(e1:Q))) :
  let m:=vN 2 (e1-e2).natAbs
  let M:=m-4
  let u1:=x1-(e1:Q);let u2:=x2-(e1:Q);let u3:=x3-(e1:Q)
  let j:=L178 e1 e2
  (j u1=0∧j u2=0∧j u3=0) ∨
  (j u1=0∧0 < j u2∧j u2=j u3∧(j u2 < M→u2≠0∧u3≠0∧L153 2 2 (y2/u2+y3/u3))) ∨
  (0 < j u1∧j u3 < M∧j u1+j u2=j u3∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1) ∧
   L153 2 2 (y1/u1+y3/u3)∧L153 2 2 (y2/u2+y3/u3)) ∨
  (0 < j u1∧j u3 < M∧j u1+j u2+j u3=2*M∧u1≠0∧u2≠0∧u3≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1) ∧
   (y1/u1+y3/u3≠0∧vQ 2 (y1/u1+y3/u3)=1) ∧
   (y2/u2+y3/u3≠0∧vQ 2 (y2/u2+y3/u3)=1)) ∨
  (0 < j u1∧j u2 < M∧j u3=M∧j u1+j u2=M∧u1≠0∧u2≠0 ∧
   (y1/u1+y2/u2≠0∧vQ 2 (y1/u1+y2/u2)=1)):=by
 intro m M u1 u2 u3 j
 change j u1 ≤ j u2 at hj12;change j u2 ≤ j u3 at hj23
 change u1*u2*u3=μ^2 at hv3_v
 set d:=(e2:Q)-(e1:Q)
 have h1q:(e1:Q)≠0:=icnz he1
 have hd0:d≠0:=snz (fun h=>he12 (cast_injective h.symm))
 have hve1q:vQ 2 (e1:Q)=0:=by rw [vQ_int,vZ,hv1];rfl
 have hvdq:vQ 2 d=(m:Z):=by
  have h1:d=(-(e1-e2:Z):Q):=by dsimp [d];push_cast;ring
  rw [h1,vQ_neg,vQ_int,vZ]
 have hve1d:vQ 2 ((e1:Q)*d)=(m:Z):=by rw [vQ_mul h1q hd0,hve1q,hvdq,zero_add]
 have hv2q:vQ 2 (2:Q)=1:=by
  rw [show (2:Q)=((2:ℕ):Q) by rfl,padicValRat.of_nat,padicValNat.self (by norm_num)];rfl
 have hj_le_M:∀ u,j u ≤ M:=L165 e1 e2
 have hj_eq0:∀ {u},j u=0→u≠0∧vQ 2 u ≤ 2:=L78 hm
 have hj_mid:∀ {u},0 < j u→j u < M→u≠0∧vQ 2 u=(j u:Z)+2:=L128
 have hj_ge:∀ {u},0 < j u→L153 2 ((j u:Z)+2) u:=L89
 have hμ_val:u1≠0→u2≠0→u3≠0→μ≠0∧2*vQ 2 μ=vQ 2 u1+vQ 2 u2+vQ 2 u3:=by
  intro h1 h2 h3
  have hμ0:μ≠0:=fun h0=>mnz (mnz h1 h2) h3 (by rw [hv3_v,h0,zero_pow two_ne_zero])
  have hv:=congrArg (vQ 2) hv3_v
  rw [sq,vQ_mul hμ0 hμ0,vQ_mul (mnz h1 h2) h3,vQ_mul h1 h2] at hv
  exact ⟨hμ0,by omega⟩
 have hℓ_bound:∀ {B:Z},B ≤ 0→L153 2 B u1→L153 2 B u2→L153 2 B u3 →
   ℓ=0∨B ≤ 2*vQ 2 ℓ:=by
  intro B hB0 h1 h2 h3
  by_cases hℓ0:ℓ=0
  · exact Or.inl hℓ0
  right
  have hsq:ℓ^2=u1+u2+u3+(e1:Q)-d:=by linear_combination -hv1_v
  have hge:=L110 (L117 (L117 (L117 h1 h2) h3) (Or.inr (by rw [hve1q];exact hB0)))
   (Or.inr (by rw [hvdq];omega))
  rw [← hsq] at hge
  have hge':=hge.resolve_left (pnz 2 hℓ0)
  rw [sq,vQ_mul hℓ0 hℓ0] at hge';omega
 have hno_jump:∀ (hu1:u1≠0) (hu2:u2≠0),
   vQ 2 u1+vQ 2 u2 < (m:Z) →
   L153 2 (max (vQ 2 u1) (vQ 2 u2)+1) u3 →
   L153 2 (min (vQ 2 u1) (min (vQ 2 u2) 0)) u3 →
   L153 2 (vQ 2 u1+vQ 2 u2-min (vQ 2 u1) (min (vQ 2 u2) 0)-1) u3 →
   False:=by
  intro hu1 hu2 hsum_lt hvu3_gt hvu3_min hvu3_big
  have h12_ne:u1*u2≠0:=mnz hu1 hu2
  have h12_v:vQ 2 (u1*u2)=vQ 2 u1+vQ 2 u2:=vQ_mul hu1 hu2
  have hrest:L153 2 (vQ 2 (u1*u2)+1) (u2*u3+u3*u1+(e1:Q)*d):=by
   refine L117 (L117 ?_ ?_) (Or.inr (by rw [hve1d,h12_v];omega))
   · exact L94 (by rw [h12_v];omega) (L109 (Or.inr le_rfl) hvu3_gt)
   · exact L94 (by rw [h12_v];omega) (L109 hvu3_gt (Or.inr le_rfl))
  have h2ℓμ_eq:-(2*ℓ*μ)=u1*u2+(u2*u3+u3*u1+(e1:Q)*d):=by linear_combination -hv2_v
  have ⟨h2ℓμ_ne,h2ℓμ_v⟩:=L84 h12_ne hrest
  rw [← h2ℓμ_eq] at h2ℓμ_ne h2ℓμ_v;rw [neg_ne_zero] at h2ℓμ_ne;rw [vQ_neg,h12_v] at h2ℓμ_v
  have hℓ_ne:ℓ≠0:=fun h0=>h2ℓμ_ne (by rw [h0];ring)
  have hμ_ne:μ≠0:=fun h0=>h2ℓμ_ne (by rw [h0];ring)
  have hu3_ne:u3≠0:=fun h0=>hμ_ne (sq_eq_zero_iff.mp (by rw [← hv3_v,h0,mul_zero]))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1 hu2 hu3_ne
  have hv3_big':=hvu3_big.resolve_left hu3_ne
  rw [vQ_mul (mnz two_ne_zero hℓ_ne) hμ_ne,vQ_mul two_ne_zero hℓ_ne,hv2q] at h2ℓμ_v
  have h2vℓ:=(hℓ_bound (B:=min (vQ 2 u1) (min (vQ 2 u2) 0)) (by omega)
   (Or.inr minLeft) (Or.inr (le_trans minRight minLeft)) hvu3_min).resolve_left hℓ_ne
  omega
 by_cases hj1_0:j u1=0
 ·
  obtain ⟨hu1_ne,hvu1_le⟩:=hj_eq0 hj1_0
  by_cases hj2_0:j u2=0
  ·
   obtain ⟨hu2_ne,hvu2_le⟩:=hj_eq0 hj2_0
   left;refine ⟨hj1_0,hj2_0,?_⟩
   by_contra hj3_ne
   have hj3_pos:0 < j u3:=Nat.pos_of_ne_zero hj3_ne
   have hge3:L153 2 3 u3:=L94 (by omega:(3:Z) ≤ (j u3:Z)+2) (hj_ge hj3_pos)
   exact hno_jump hu1_ne hu2_ne (by omega) (L94 (by omega) hge3) (L94 (by omega) hge3) (L94 (by omega) hge3)
  have hj2_pos:0 < j u2:=Nat.pos_of_ne_zero hj2_0
  right;left
  have hj23_eq:j u2=j u3:=by
   apply le_antisymm hj23
   by_contra hgt;push Not at hgt
   have hj2_lt:j u2 < M:=lt_of_lt_of_le hgt (hj_le_M u3)
   obtain ⟨hu2_ne,hvu2⟩:=hj_mid hj2_pos hj2_lt
   have hge3:L153 2 (vQ 2 u2+1) u3 :=
    L94 (by omega:vQ 2 u2+1 ≤ (j u3:Z)+2) (hj_ge (by omega:0 < j u3))
   exact hno_jump hu1_ne hu2_ne (by omega) (L94 (by omega) hge3) (L94 (by omega) hge3) (L94 (by omega) hge3)
  refine ⟨hj1_0,hj2_pos,hj23_eq,fun hj2_lt=>?_⟩
  obtain ⟨hu2_ne,hvu2⟩:=hj_mid hj2_pos hj2_lt
  obtain ⟨hu3_ne,hvu3⟩:=hj_mid (by omega) (by omega:j u3 < M)
  obtain ⟨hμ_ne,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  refine ⟨hu2_ne,hu3_ne,?_⟩
  rw [L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1)
   hy2 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu2_ne hu3_ne hμ_ne]
  by_cases hnum0:(e1:Q)*d+u2*u3=0
  · exact Or.inl (by rw [hnum0,neg_zero,zero_div])
  right;rw [vQ_div (neg_ne_zero.mpr hnum0) hμ_ne,vQ_neg]
  have hmin:=(L117 (p:=2) (B:=min (m:Z) (2*(j u2:Z)+4))
   (Or.inr (by rw [hve1d];exact minLeft))
   (Or.inr (by rw [vQ_mul hu2_ne hu3_ne,hvu2,hvu3,← hj23_eq];exact le_trans minRight (by omega)))).resolve_left hnum0
  omega
 have hj1_pos:0 < j u1:=Nat.pos_of_ne_zero hj1_0
 have hj2_pos:0 < j u2:=lt_of_lt_of_le hj1_pos hj12
 have hj3_pos:0 < j u3:=lt_of_lt_of_le hj2_pos hj23
 have hℓ_unit:ℓ≠0∧vQ 2 ℓ=0:=by
  have hsq:ℓ^2=(e1:Q)+(u1+u2+u3-d):=by linear_combination -hv1_v
  have htail:L153 2 1 (u1+u2+u3-d) :=
   L110 (L117 (L117 (L94 (by omega) (hj_ge hj1_pos))
    (L94 (by omega) (hj_ge hj2_pos))) (L94 (by omega) (hj_ge hj3_pos)))
    (Or.inr (by rw [hvdq];omega))
  have ⟨hℓ2_ne,hℓ2_v⟩:=L84 (p:=2) (a:=(e1:Q)) (b:=u1+u2+u3-d) h1q (by rw [hve1q];exact htail)
  rw [← hsq] at hℓ2_ne hℓ2_v;rw [hve1q] at hℓ2_v
  have hℓ0:ℓ≠0:=fun h0=>hℓ2_ne (by rw [h0,zero_pow two_ne_zero])
  rw [sq,vQ_mul hℓ0 hℓ0] at hℓ2_v
  exact ⟨hℓ0,by omega⟩
 have hunit_sum_ge1:∀ {a b:Q},a≠0→b≠0→ vQ 2 a=0→ vQ 2 b=0→L153 2 1 (a+b):=by
  intro a b ha0 hb0 hva hvb
  by_cases hab:a+b=0
  · exact Or.inl hab
  right
  have hodd_nd:∀ {q:Q},q≠0→ vQ 2 q=0→¬ 2∣q.den∧¬ 2∣q.num.natAbs:=by
   intro q hq0 hvq
   have hqeq:vQ 2 q=(vN 2 q.num.natAbs:Z)-(vN 2 q.den:Z):=by
    calc
     vQ 2 q=vQ 2 ((q.num:Q)/(q.den:Q)):=by rw [num_div_den q]
     _ = _:=by rw [vQ_div (icnz (num_ne_zero.mpr hq0)) (ncnz q.den_pos.ne'),
             vQ_int,vZ,padicValRat.of_nat]
   have h1:¬ 2∣q.den:=fun hd=>by
    have hn:¬ 2∣q.num.natAbs:=fun h=>prime_two.not_dvd_one (q.reduced ▸ Nat.dvd_gcd h hd)
    rw [vN_zero hn] at hqeq
    have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
   have h2:¬ 2∣q.num.natAbs:=fun hn=>by
    rw [vN_zero h1] at hqeq
    have:=ord_pos_of_dvd (inaz (num_ne_zero.mpr hq0)) hn;omega
   exact ⟨h1,h2⟩
  have ⟨hda,hna⟩:=hodd_nd ha0 hva;have ⟨hdb,hnb⟩:=hodd_nd hb0 hvb
  have hsum_eq:a+b=((a.num*(b.den:Z)+b.num*(a.den:Z):Z):Q)/(((a.den*b.den:ℕ):Q)):=by
   have ha':(a.den:Q)≠0:=ncnz a.den_pos.ne'
   have hb':(b.den:Q)≠0:=ncnz b.den_pos.ne'
   calc
    a+b=(a.num:Q)/(a.den:Q)+(b.num:Q)/(b.den:Q):=by rw [num_div_den a,num_div_den b]
    _ = _:=by push_cast;field_simp [ha',hb']
  have hnum0:a.num*(b.den:Z)+b.num*(a.den:Z)≠0:=fun h0=>hab (by rw [hsum_eq,h0,Int.cast_zero,zero_div])
  have hden0:a.den*b.den≠0:=mnz a.den_pos.ne' b.den_pos.ne'
  have h2num:(2:Z)∣a.num*(b.den:Z)+b.num*(a.den:Z):=by
   have h1:¬ (2:Z)∣a.num:=fun h=>hna (indp h)
   have h2:¬ (2:Z)∣b.num:=fun h=>hnb (indp h)
   have h3:¬ (2:Z)∣(a.den:Z):=fun h=>hda (natCast_dvd_natCast.mp h)
   have h4:¬ (2:Z)∣(b.den:Z):=fun h=>hdb (natCast_dvd_natCast.mp h)
   have ha1:a.num=2*(a.num/2)+1:=by omega
   have hb1:b.num=2*(b.num/2)+1:=by omega
   have hda1:(a.den:Z)=2*((a.den:Z)/2)+1:=by omega
   have hdb1:(b.den:Z)=2*((b.den:Z)/2)+1:=by omega
   refine ⟨2*(a.num/2)*((b.den:Z)/2)+(a.num/2)+((b.den:Z)/2) +
       2*(b.num/2)*((a.den:Z)/2)+(b.num/2)+((a.den:Z)/2)+1,?_⟩
   linear_combination (b.den:Z)*ha1+(2*(a.num/2)+1)*hdb1+(a.den:Z)*hb1+(2*(b.num/2)+1)*hda1
  rw [hsum_eq,vQ_div (icnz hnum0) (ncnz hden0),
    vQ_int,vZ,padicValRat.of_nat,
    vN_mul a.den_pos.ne' b.den_pos.ne',
    vN_zero hda,vN_zero hdb]
  simp only [add_zero,Nat.cast_zero,sub_zero]
  exact_mod_cast (L16 (n:=1) hnum0).mp (by simpa using h2num)
 by_cases hj3_lt:j u3 < M
 ·
  obtain ⟨hu1_ne,hvu1⟩:=hj_mid hj1_pos (by omega)
  obtain ⟨hu2_ne,hvu2⟩:=hj_mid hj2_pos (by omega)
  obtain ⟨hu3_ne,hvu3⟩:=hj_mid hj3_pos hj3_lt
  obtain ⟨hμ_ne,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have ⟨hy1_ne,hvy1,_⟩:=L105 he1 he2 he12 hv1 hm hP1 hu1_ne (by change 2 < vQ 2 u1;omega) (by change vQ 2 u1 < (m:Z)-2;omega)
  have ⟨hy2_ne,hvy2,_⟩:=L105 he1 he2 he12 hv1 hm hP2 hu2_ne (by change 2 < vQ 2 u2;omega) (by change vQ 2 u2 < (m:Z)-2;omega)
  have ⟨hy3_ne,hvy3,_⟩:=L105 he1 he2 he12 hv1 hm hP3 hu3_ne (by change 2 < vQ 2 u3;omega) (by change vQ 2 u3 < (m:Z)-2;omega)
  change vQ 2 (y1/u1)=0 at hvy1;change vQ 2 (y2/u2)=0 at hvy2;change vQ 2 (y3/u3)=0 at hvy3
  have hnot_all3:¬ (L153 2 2 (y1/u1+y2/u2)∧L153 2 2 (y1/u1+y3/u3)∧L153 2 2 (y2/u2+y3/u3)):=by
   rintro ⟨h12,h13,h23⟩
   have h2y1:2*(y1/u1)=(y1/u1+y2/u2)+(y1/u1+y3/u3)-(y2/u2+y3/u3):=by ring
   have hge:=L110 (L117 h12 h13) h23
   rw [← h2y1] at hge
   have hpos:=hge.resolve_left (mnz two_ne_zero (div_ne_zero hy1_ne hu1_ne))
   rw [vQ_mul two_ne_zero (div_ne_zero hy1_ne hu1_ne),hv2q,hvy1] at hpos;omega
  have hvμ_ge3:(j u3:Z)+3 ≤ vQ 2 μ:=by
   have heq:μ/u3=y3/u3+(-ℓ):=by rw [hy3];field_simp [hu3_ne];ring
   have hge:=(hunit_sum_ge1 (div_ne_zero hy3_ne hu3_ne) (neg_ne_zero.mpr hℓ_unit.1) hvy3 (by rw [vQ_neg,hℓ_unit.2])).resolve_left
    (heq ▸ div_ne_zero hμ_ne hu3_ne)
   rw [← heq,vQ_div hμ_ne hu3_ne,hvu3] at hge;omega
  have hrat12:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u2) (u3:=u3) hy1 hy2 hv2_v hv3_v hu1_ne hu2_ne hμ_ne
  have hrat13:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u1) (u2:=u3) (u3:=u2) hy1 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu1_ne hu3_ne hμ_ne
  have hrat23:=L64 (e1:=(e1:Q)) (d:=d) (ℓ:=ℓ) (μ:=μ) (u1:=u2) (u2:=u3) (u3:=u1) hy2 hy3 (by linear_combination hv2_v) (by linear_combination hv3_v) hu2_ne hu3_ne hμ_ne
  have hpair_ge2:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    vQ 2 μ+2 ≤ (m:Z)→ vQ 2 μ+2 ≤ vQ 2 a+vQ 2 b →
    L153 2 2 (-(e1*d+a*b)/μ):=by
   intro a b ha hb hltm hltab
   by_cases h0:(e1:Q)*d+a*b=0
   · exact Or.inl (by rw [h0,neg_zero,zero_div])
   ·
    right;rw [vQ_div (neg_ne_zero.mpr h0) hμ_ne,vQ_neg]
    have hmin:=(L117 (p:=2) (B:=vQ 2 μ+2)
     (Or.inr (by rw [hve1d];omega)) (Or.inr (by rw [vQ_mul ha hb];omega))).resolve_left h0
    omega
  have hpair_eq1:∀ {a b:Q} (ha:a≠0) (hb:b≠0),
    (vQ 2 μ+1=vQ 2 a+vQ 2 b∧vQ 2 a+vQ 2 b < (m:Z)) ∨
    (vQ 2 μ+1=(m:Z)∧(m:Z) < vQ 2 a+vQ 2 b) →
    -(e1*d+a*b)/μ≠0∧vQ 2 (-(e1*d+a*b)/μ)=1:=by
   intro a b ha hb hcase
   rcases hcase with ⟨hμe,hlt⟩ | ⟨hμe,hgt⟩
   ·
    have ⟨hne,hv⟩:=L84 (p:=2) (a:=a*b) (b:=(e1:Q)*d) (mnz ha hb)
     (Or.inr (by rw [vQ_mul ha hb,hve1d];omega))
    rw [add_comm] at hne hv;rw [vQ_mul ha hb] at hv
    exact ⟨div_ne_zero (neg_ne_zero.mpr hne) hμ_ne,by rw [vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv];omega⟩
   ·
    have ⟨hne,hv⟩:=L84 (p:=2) (a:=(e1:Q)*d) (b:=a*b) (mnz h1q hd0)
     (Or.inr (by rw [vQ_mul ha hb,hve1d];omega))
    rw [hve1d] at hv
    exact ⟨div_ne_zero (neg_ne_zero.mpr hne) hμ_ne,by rw [vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv];omega⟩
  by_cases h12_lt:j u1+j u2 < M
  ·
   have heq3:j u1+j u2=j u3:=by
    by_contra hne3
    apply hnot_all3;rw [hrat12,hrat13,hrat23]
    exact ⟨hpair_ge2 hu1_ne hu2_ne (by omega) (by omega),
        hpair_ge2 hu1_ne hu3_ne (by omega) (by omega),
        hpair_ge2 hu2_ne hu3_ne (by omega) (by omega)⟩
   right;right;left
   refine ⟨hj1_pos,hj3_lt,heq3,hu1_ne,hu2_ne,hu3_ne,?_,?_,?_⟩
   · rw [hrat12];exact hpair_eq1 hu1_ne hu2_ne (Or.inl (by omega))
   · rw [hrat13];exact hpair_ge2 hu1_ne hu3_ne (by omega) (by omega)
   · rw [hrat23];exact hpair_ge2 hu2_ne hu3_ne (by omega) (by omega)
  have heq2M:j u1+j u2+j u3=2*M:=by
   by_contra hne2M
   rcases lt_or_gt_of_ne hne2M with hlt2M | hgt2M
   ·
    apply hnot_all3;rw [hrat12,hrat13,hrat23]
    exact ⟨hpair_ge2 hu1_ne hu2_ne (by omega) (by omega),
        hpair_ge2 hu1_ne hu3_ne (by omega) (by omega),
        hpair_ge2 hu2_ne hu3_ne (by omega) (by omega)⟩
   have ⟨hne,hv⟩:=L84 (p:=2) (a:=(e1:Q)*d) (b:=u1*u2) (mnz h1q hd0)
    (Or.inr (by rw [vQ_mul hu1_ne hu2_ne,hve1d];omega))
   have hge1:=(hunit_sum_ge1 (div_ne_zero hy1_ne hu1_ne) (div_ne_zero hy2_ne hu2_ne) hvy1 hvy2).resolve_left
    (hrat12 ▸ div_ne_zero (neg_ne_zero.mpr hne) hμ_ne)
   rw [hrat12,vQ_div (neg_ne_zero.mpr hne) hμ_ne,vQ_neg,hv,hve1d] at hge1;omega
  right;right;right;left
  refine ⟨hj1_pos,hj3_lt,heq2M,hu1_ne,hu2_ne,hu3_ne,?_,?_,?_⟩
  · rw [hrat12];exact hpair_eq1 hu1_ne hu2_ne (Or.inr (by omega))
  · rw [hrat13];exact hpair_eq1 hu1_ne hu3_ne (Or.inr (by omega))
  · rw [hrat23];exact hpair_eq1 hu2_ne hu3_ne (Or.inr (by omega))
 have hj3_eq:j u3=M:=le_antisymm (hj_le_M u3) (not_lt.mp hj3_lt)
 have hge3M:L153 2 ((M:Z)+2) u3:=by rw [← hj3_eq];exact hj_ge hj3_pos
 have hμ_ge_of:∀ B:Z,(2*B-1 ≤ (j u1:Z)+(j u2:Z)+(M:Z)+8)→L153 2 B (2*ℓ*μ):=by
  intro B hB
  by_cases hμ0:μ=0
  · exact Or.inl (by rw [hμ0,mul_zero])
  right
  have hu1_ne:u1≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  have hu2_ne:u2≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  have hu3_ne:u3≠0:=fun h=>hμ0 (sq_eq_zero_iff.mp (by rw [← hv3_v,h];ring))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have h1:=(hj_ge hj1_pos).resolve_left hu1_ne
  have h2:=(hj_ge hj2_pos).resolve_left hu2_ne
  have h3:=hge3M.resolve_left hu3_ne
  rw [vQ_mul (mnz two_ne_zero hℓ_unit.1) hμ0,vQ_mul two_ne_zero hℓ_unit.1,hv2q,hℓ_unit.2]
  omega
 have hj2_lt:j u2 < M:=by
  by_contra hge2;push Not at hge2
  have hj2_eq:j u2=M:=le_antisymm (hj_le_M u2) hge2
  have hge2M:L153 2 ((M:Z)+2) u2:=by rw [← hj2_eq];exact hj_ge hj2_pos
  have he1d_eq:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination hv2_v
  have hbig:L153 2 ((m:Z)+1) ((e1:Q)*d):=by
   rw [he1d_eq];apply L108
   refine L117 (L117 (L117 ?_ ?_) ?_) (hμ_ge_of ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (hj_ge hj1_pos) hge2M)
   · exact L94 (by omega) (L109 hge2M hge3M)
   · exact L94 (by omega) (L109 hge3M (hj_ge hj1_pos))
  have:=hbig.resolve_left (mnz h1q hd0);omega
 obtain ⟨hu1_ne,hvu1⟩:=hj_mid hj1_pos (by omega)
 obtain ⟨hu2_ne,hvu2⟩:=hj_mid hj2_pos hj2_lt
 have h12_eq_M:j u1+j u2=M:=by
  by_contra hne_M
  rcases lt_or_gt_of_ne hne_M with hlt_M | hgt_M
  ·
   have hu12_eq:u1*u2=-(u2*u3+u3*u1+(e1:Q)*d+2*ℓ*μ):=by linear_combination hv2_v
   have hbig:L153 2 ((j u1+j u2:Z)+5) (u1*u2):=by
    rw [hu12_eq];apply L108
    refine L117 (L117 (L117 ?_ ?_) (Or.inr (by rw [hve1d];omega)))
     (hμ_ge_of ((j u1+j u2:Z)+5) (by omega))
    · exact L94 (by omega) (L109 (hj_ge hj2_pos) hge3M)
    · exact L94 (by omega) (L109 hge3M (hj_ge hj1_pos))
   have:=hbig.resolve_left (mnz hu1_ne hu2_ne)
   rw [vQ_mul hu1_ne hu2_ne,hvu1,hvu2] at this;omega
  have he1d_eq:(e1:Q)*d=-(u1*u2+u2*u3+u3*u1+2*ℓ*μ):=by linear_combination hv2_v
  have hbig:L153 2 ((m:Z)+1) ((e1:Q)*d):=by
   rw [he1d_eq];apply L108
   refine L117 (L117 (L117
    (Or.inr (by rw [vQ_mul hu1_ne hu2_ne,hvu1,hvu2];omega)) ?_) ?_)
    (hμ_ge_of ((m:Z)+1) (by omega))
   · exact L94 (by omega) (L109 (hj_ge hj2_pos) hge3M)
   · exact L94 (by omega) (L109 hge3M (hj_ge hj1_pos))
  have:=hbig.resolve_left (mnz h1q hd0);omega
 right;right;right;right
 refine ⟨hj1_pos,hj2_lt,hj3_eq,h12_eq_M,hu1_ne,hu2_ne,?_⟩
 have hsum_id:y1/u1+y2/u2=2*ℓ+μ*(u1+u2)/(u1*u2):=by
  rw [hy1,hy2];field_simp [hu1_ne,hu2_ne];ring
 rw [hsum_id]
 have hv2ℓ:vQ 2 (2*ℓ)=1:=by rw [vQ_mul two_ne_zero hℓ_unit.1,hv2q,hℓ_unit.2,add_zero]
 have htail:L153 2 2 (μ*(u1+u2)/(u1*u2)):=by
  by_cases ht0:μ*(u1+u2)/(u1*u2)=0
  · exact Or.inl ht0
  right
  have hμ_ne:μ≠0:=fun h=>ht0 (by rw [h,zero_mul,zero_div])
  have hu12_ne:u1+u2≠0:=fun h=>ht0 (by rw [h,mul_zero,zero_div])
  have hu3_ne:u3≠0:=fun h=>hμ_ne (sq_eq_zero_iff.mp (by rw [← hv3_v,h,mul_zero]))
  obtain ⟨_,h2vμ⟩:=hμ_val hu1_ne hu2_ne hu3_ne
  have hv3M:=hge3M.resolve_left hu3_ne
  have hvu12:=(L117 (p:=2) (B:=(j u1:Z)+2) (L94 (by omega) (hj_ge hj1_pos))
   (L94 (by omega) (hj_ge hj2_pos))).resolve_left hu12_ne
  rw [vQ_div (mnz hμ_ne hu12_ne) (mnz hu1_ne hu2_ne),
    vQ_mul hμ_ne hu12_ne,vQ_mul hu1_ne hu2_ne,hvu1,hvu2]
  omega
 have ⟨hne,hv⟩:=L84 (p:=2) (a:=2*ℓ) (b:=μ*(u1+u2)/(u1*u2))
  (mnz two_ne_zero hℓ_unit.1) (by rw [hv2ℓ];exact htail)
 rw [hv2ℓ] at hv;exact ⟨hne,hv⟩
lemma L83 {e1 e2:Z}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hv1:vN 2 e1.natAbs=0) (hv2:vN 2 e2.natAbs=0)
  (hm:1 ≤ vN 2 (e1-e2).natAbs) :
  ∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN 2 (L163 e1 e2).natAbs ∧
   vN 2 (L163 e1 e2).natAbs ≤ δ+12 ∧
   (vN 2 (e1-e2).natAbs=1→0 < δ) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log 2 ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 2 (P i-P j):=by
 classical
 set m:=vN 2 (e1-e2).natAbs
 have hvD:=L49 he1 he2 h12 hv1 hv2
 have h1q:(e1:Q)≠0:=icnz he1
 have h2q:(e2:Q)≠0:=icnz he2
 have h12q:(e1:Q)≠(e2:Q):=fun h=>h12 (cast_injective h)
 by_cases hm4:m ≤ 4
 ·
  by_cases hm1:m=1
  ·
   refine ⟨2,1,le_rfl,by omega,by omega,by omega,by omega,by omega,fun {N} P hP=>?_⟩
   have hcard:∀ i:Fin N,(univ.filter (·≠i)).card=N-1:=fun i=>by
    have h1:univ.filter (·≠i)=univ.erase i:=by ext j;simp [ne_comm]
    rw [h1,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
   have hpt:∀ i:Fin N,∀ j∈univ.filter (·≠i),(1/6:R)*log 2 ≤ lamP e1 e2 2 (P i-P j):=by
    intro i j hj
    have hne:P i-P j≠0:=snz (fun h=>(mem_filter.mp hj).2 (hP h).symm)
    cases hD:P i-P j with
    | zero=>exact (hne hD).elim
    | some x y hQ=>have h:=L58 he1 he2 h12 hv1 hv2 hm hm4 hQ;rwa [if_pos hm1] at h
   push_cast
   calc
    ((N:R)^2/(12*(1:R)^2)-(N:R)/12)*(2:R)*log 2
     = ∑ _i:Fin N,∑ _j∈univ.filter (·≠_i),((1/6:R)*log 2):=by
      simp only [sum_const,hcard,nsmul_eq_mul,card_univ,Fintype.card_fin]
      cases N with
      | zero=>simp
      | succ n=>rw [cast_sub (Nat.succ_pos n)];push_cast;ring
    _ ≤ _:=sum_le_sum fun i _=>sum_le_sum fun j hj=>hpt i j hj
  refine ⟨0,1,le_rfl,fun _=>rfl,by omega,by omega,by omega,fun h=>absurd h hm1,fun {N} P hP=>?_⟩
  simp only [Nat.cast_zero,mul_zero,zero_mul]
  refine sum_nonneg fun i _=>sum_nonneg fun j hj=>?_
  have hne:P i-P j≠0:=snz (fun h=>(mem_filter.mp hj).2 (hP h).symm)
  cases hD:P i-P j with
  | zero=>exact (hne hD).elim
  | some x y hQ=>have h:=L58 he1 he2 h12 hv1 hv2 hm hm4 hQ;rwa [if_neg hm1] at h
 have hm5:5 ≤ m:=by omega
 set M:=m-4
 let j:=L178 e1 e2
 have hv2q:vQ 2 (2:Q)=1:=by
  rw [show (2:Q)=((2:ℕ):Q) by rfl,padicValRat.of_nat,padicValNat.self (by norm_num)];rfl
 by_cases hsplit:(8:Z)∣e1-1
 ·
  have hv_1e:L153 2 3 ((1:Q)-(e1:Q)):=by
   by_cases h0:(1:Q)-(e1:Q)=0
   · exact Or.inl h0
   right
   have hcast:(1:Q)-(e1:Q)=((1-e1:Z):Q):=by push_cast;rfl
   rw [hcast,vQ_int,vZ]
   have hne:1-e1≠0:=fun h=>h0 (by rw [hcast,h,Int.cast_zero])
   have h8:(2:Z)^3∣1-e1:=by obtain ⟨q,hq⟩:=hsplit;exact ⟨-q,by linarith⟩
   exact_mod_cast (dvd_iff_ord (inaz hne)).mp (indp (by simpa using h8))
  let isPlus (q:Q):Prop:=L153 2 2 (q-1)
  have hisPlus_dich:∀ {q:Q},vQ 2 q=0→L153 2 3 (q^2-(e1:Q)) →
    (isPlus q↔¬ isPlus (-q)):=by
   intro q hvq hsq
   have hnot_both:¬ (isPlus q∧isPlus (-q)):=by
    rintro ⟨h1,h2⟩
    have h2eq:(-2:Q)=(q-1)+(-q-1):=by ring
    have hpos:=(L117 h1 h2).resolve_left (by rw [← h2eq];norm_num)
    rw [← h2eq,vQ_neg,hv2q] at hpos;omega
   have hat_least:isPlus q∨isPlus (-q):=by
    by_cases h1:q-1=0;· exact Or.inl (Or.inl h1)
    by_cases h2:q+1=0;· exact Or.inr (Or.inl (by linarith))
    have hprod:(q-1)*(q+1)=(q^2-(e1:Q))-((1:Q)-(e1:Q)):=by ring
    have hge:=(L110 hsq hv_1e).resolve_left (hprod ▸ mnz h1 h2)
    rw [← hprod,vQ_mul h1 h2] at hge
    by_cases hp1:2 ≤ vQ 2 (q-1)
    · exact Or.inl (Or.inr hp1)
    · right;right;rw [show -q-1=-(q+1) by ring,vQ_neg];omega
   exact ⟨fun h1 h2=>hnot_both ⟨h1,h2⟩,fun h2=>hat_least.resolve_right h2⟩
  have hsame_sign_iff:∀ {q1 q2:Q},vQ 2 q1=0→ vQ 2 q2=0 →
    L153 2 3 (q1^2-(e1:Q))→L153 2 3 (q2^2-(e1:Q)) →
    ((isPlus q1↔isPlus q2)↔(q1+q2≠0∧vQ 2 (q1+q2)=1)):=by
   intro q1 q2 hv1' hv2' hs1 hs2
   constructor
   ·
    intro hiff
    by_cases h1:isPlus q1
    ·
     have h2:isPlus q2:=hiff.mp h1
     have hsum:q1+q2=(2:Q)+((q1-1)+(q2-1)):=by ring
     have ⟨hne,hv⟩:=L84 (p:=2) (a:=(2:Q)) (b:=(q1-1)+(q2-1))
      two_ne_zero (by rw [hv2q];exact L117 h1 h2)
     rw [← hsum] at hne hv;rw [hv2q] at hv;exact ⟨hne,hv⟩
    have h1':isPlus (-q1):=by by_contra h;exact h1 ((hisPlus_dich hv1' hs1).mpr h)
    have h2':isPlus (-q2):=by by_contra h;exact h1 (hiff.mpr ((hisPlus_dich hv2' hs2).mpr h))
    have hsum:-(q1+q2)=(2:Q)+((-q1-1)+(-q2-1)):=by ring
    have ⟨hne,hv⟩:=L84 (p:=2) (a:=(2:Q)) (b:=(-q1-1)+(-q2-1))
     two_ne_zero (by rw [hv2q];exact L117 h1' h2')
    rw [← hsum] at hne hv;rw [neg_ne_zero] at hne;rw [vQ_neg,hv2q] at hv;exact ⟨hne,hv⟩
   rintro ⟨hne,hv1sum⟩
   by_contra hnot
   have hdiff:(isPlus q1∧isPlus (-q2))∨(isPlus (-q1)∧isPlus q2):=by
    by_cases h1:isPlus q1
    · left;refine ⟨h1,?_⟩;by_contra h2;exact hnot ⟨fun _=>(hisPlus_dich hv2' hs2).mpr h2,fun _=>h1⟩
    ·
     right;have h2:isPlus q2:=by by_contra h2';exact hnot ⟨fun h=>absurd h h1,fun h=>absurd h h2'⟩
     refine ⟨?_,h2⟩;by_contra h1';exact h1 ((hisPlus_dich hv1' hs1).mpr h1')
   rcases hdiff with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·
    have heq:q1+q2=(q1-1)-(-q2-1):=by ring
    have hpos:=(L110 h1 h2).resolve_left (heq ▸ hne);rw [← heq,hv1sum] at hpos;omega
   ·
    have heq:q1+q2=(q2-1)-(-q1-1):=by ring
    have hpos:=(L110 h2 h1).resolve_left (heq ▸ hne);rw [← heq,hv1sum] at hpos;omega
  have:NeZero (2*M):=⟨by omega⟩
  let rFun:(RatPoint e1 e2)→ZMod (2*M):=fun P =>
   match P with
   | 0=>0
   | .some x y _ =>
    let ju:=j (x-(e1:Q))
    if ju=0 then 0 else if ju=M then (M:ZMod (2*M))
    else if isPlus (y/(x-(e1:Q))) then (ju:ZMod (2*M)) else -(ju:ZMod (2*M))
  have hrFun_neg:∀ P,rFun (-P)=-rFun P:=fun P=>by
   cases P with
   | zero=>rw [show Point.zero=0 from rfl,neg_zero];simp [rFun]
   | some x y hP =>
    rw [Point.neg_some];dsimp only [rFun];rw [L152]
    set u:=x-(e1:Q)
    by_cases hj0:j u=0
    · simp [hj0]
    by_cases hjM:j u=M
    ·
     simp only [if_neg hj0,if_pos hjM]
     exact eq_neg_of_add_eq_zero_left (by rw [← two_mul];norm_cast;exact ZMod.natCast_self (2*M))
    simp only [if_neg hj0,if_neg hjM]
    have hj_pos:0 < j u:=Nat.pos_of_ne_zero hj0
    have hj_lt:j u < M:=lt_of_le_of_ne (L165 e1 e2 u) hjM
    obtain ⟨hu_ne,hvu⟩:=L128 hj_pos hj_lt
    rw [show L178 e1 e2=j from rfl] at hvu
    have ⟨_,hvyu,hsq⟩:=L105 he1 he2 h12 hv1 hm5 hP hu_ne (by change 2 < vQ 2 u;omega) (by change vQ 2 u < (m:Z)-2;omega)
    rw [neg_div]
    have hdich:=hisPlus_dich hvyu hsq
    by_cases hp1:isPlus (y/u)
    · rw [if_pos hp1,if_neg (hdich.mp hp1)]
    · rw [if_neg hp1,if_pos (by by_contra h;exact hp1 (hdich.mpr h)),neg_neg]
  have hsorted : SortedChords j rFun := by
   intro x1 y1 x2 y2 x3 y3 ℓ μ hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hj12 hj23
   set u1:=x1-(e1:Q);set u2:=x2-(e1:Q);set u3:=x3-(e1:Q)
   have h2M0:((2*M:ℕ):ZMod (2*M))=0:=ZMod.natCast_self (2*M)
   have hmid_val:∀ {x y u:Q} (hP:(ratCurve e1 e2).Nonsingular x y),
     x-(e1:Q)=u→u≠0→0 < j u→j u < M →
     vQ 2 (y/u)=0∧L153 2 3 ((y/u)^2-(e1:Q)):=by
    intro x y u hP hueq hu hpos hlt
    obtain ⟨_,hvu⟩:=L128 hpos hlt
    rw [show L178 e1 e2=j from rfl] at hvu
    have ⟨_,a,b⟩:=L105 he1 he2 h12 hv1 hm5 hP (hueq.symm ▸ hu) (by rw [hueq];omega) (by rw [hueq];omega)
    rw [hueq] at a b;exact ⟨a,b⟩
   have htr:=L22 he1 he2 h12 hv1 hm5 hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hj12 hj23
   dsimp only at htr
   have hu1_eq:x1-(e1:Q)=u1:=rfl;have hu2_eq:x2-(e1:Q)=u2:=rfl;have hu3_eq:x3-(e1:Q)=u3:=rfl
   have hj_eq:L178 e1 e2=j:=rfl
   rw [hu1_eq,hu2_eq,hu3_eq,hj_eq] at htr
   dsimp only [rFun];rw [hu1_eq,hu2_eq,hu3_eq]
   rcases htr with ⟨h1,h2,h3⟩ | ⟨h1,h2pos,h23,hmid⟩ | ⟨h1pos,h3lt,hsum,hu1,hu2,hu3,h12u,h13p,_⟩ |
     ⟨h1pos,h3lt,hsum,hu1,hu2,hu3,h12u,h13u,_⟩ | ⟨h1pos,h2lt,h3M,hsum,hu1,hu2,h12u⟩
   · rw [if_pos h1,if_pos h2,if_pos h3];simp
   by_cases h2M:j u2=M
   ·
    rw [if_pos h1,if_neg (show j u2≠0 by omega),if_pos h2M,if_neg (show j u3≠0 by omega),if_pos (show j u3=M by omega),zero_add]
    rw [← two_mul];norm_cast
   have h2lt:j u2 < M:=lt_of_le_of_ne (L165 e1 e2 u2) h2M
   obtain ⟨hu2,hu3,h23ge⟩:=hmid h2lt
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 h2pos h2lt
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) (by omega)
   have hopp:¬ (isPlus (y2/u2)↔isPlus (y3/u3)):=fun hiff=>by
    have ⟨hne,hv1'⟩:=(hsame_sign_iff hvy2 hvy3 hs2 hs3).mp hiff
    have:=h23ge.resolve_left hne;omega
   rw [if_pos h1,if_neg (show j u2≠0 by omega),if_neg h2M,if_neg (show j u3≠0 by omega),if_neg (show j u3≠M by omega),zero_add,h23]
   by_cases hp2':isPlus (y2/u2)
   · rw [if_pos hp2',if_neg (fun h3'=>hopp ⟨fun _=>h3',fun _=>hp2'⟩),add_neg_cancel]
   · rw [if_neg hp2',if_pos (by by_contra h3';exact hopp ⟨fun h=>absurd h hp2',fun h=>absurd h h3'⟩),neg_add_cancel]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) (by omega)
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) h3lt
   have hsame12:=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   have hopp13:¬ (isPlus (y1/u1)↔isPlus (y3/u3)):=fun hiff=>by
    have ⟨hne,hv1'⟩:=(hsame_sign_iff hvy1 hvy3 hs1 hs3).mp hiff
    have:=h13p.resolve_left hne;omega
   rw [if_neg (show j u1≠0 by omega),if_neg (show j u1≠M by omega),
     if_neg (show j u2≠0 by omega),if_neg (show j u2≠M by omega),
     if_neg (show j u3≠0 by omega),if_neg (show j u3≠M by omega)]
   have hsumZ:((j u1:ZMod (2*M))+(j u2:ZMod (2*M)))=(j u3:ZMod (2*M)):=by norm_cast;rw [hsum]
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),if_neg (fun h3'=>hopp13 ⟨fun _=>h3',fun _=>hp1'⟩),hsumZ,add_neg_cancel]
   ·
    rw [if_neg hp1',if_neg (fun h2'=>hp1' (hsame12.mpr h2')),
      if_pos (by by_contra h3';exact hopp13 ⟨fun h=>absurd h hp1',fun h=>absurd h h3'⟩),← neg_add,hsumZ,neg_add_cancel]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) (by omega)
   have ⟨hvy3,hs3⟩:=hmid_val hP3 hu3_eq hu3 (by omega) h3lt
   have hsame12:=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   have hsame13:=(hsame_sign_iff hvy1 hvy3 hs1 hs3).mpr h13u
   rw [if_neg (show j u1≠0 by omega),if_neg (show j u1≠M by omega),
     if_neg (show j u2≠0 by omega),if_neg (show j u2≠M by omega),
     if_neg (show j u3≠0 by omega),if_neg (show j u3≠M by omega)]
   have hsumZ:((j u1:ZMod (2*M))+(j u2:ZMod (2*M))+(j u3:ZMod (2*M)))=0:=by
    norm_cast;rw [hsum];exact h2M0
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),if_pos (hsame13.mp hp1')];exact hsumZ
   ·
    rw [if_neg hp1',if_neg (fun h=>hp1' (hsame12.mpr h)),if_neg (fun h=>hp1' (hsame13.mpr h)),
      ← neg_add,← neg_add,hsumZ,neg_zero]
   have ⟨hvy1,hs1⟩:=hmid_val hP1 hu1_eq hu1 h1pos (by omega)
   have ⟨hvy2,hs2⟩:=hmid_val hP2 hu2_eq hu2 (by omega) h2lt
   have hsame12:=(hsame_sign_iff hvy1 hvy2 hs1 hs2).mpr h12u
   rw [if_neg (show j u1≠0 by omega),if_neg (show j u1≠M by omega),
     if_neg (show j u2≠0 by omega),if_neg (show j u2≠M by omega),
     if_neg (show j u3≠0 by omega),if_pos h3M]
   have hsumZ:((j u1:ZMod (2*M))+(j u2:ZMod (2*M)))=(M:ZMod (2*M)):=by norm_cast;rw [hsum]
   have hMM:(M:ZMod (2*M))+(M:ZMod (2*M))=0:=by rw [← two_mul];norm_cast
   by_cases hp1':isPlus (y1/u1)
   · rw [if_pos hp1',if_pos (hsame12.mp hp1'),hsumZ,hMM]
   · rw [if_neg hp1',if_neg (fun h=>hp1' (hsame12.mpr h)),← neg_add,hsumZ,neg_add_cancel]
  let rHom:(RatPoint e1 e2) →+ ZMod (2*M) :=
   {
    toFun:=rFun
    map_zero':=rfl
    map_add':=chordMapAdd h1q h2q h12q rFun j rfl hrFun_neg hsorted }
  refine ⟨2*M,2*M,by omega,by omega,fun _=>le_rfl,by omega,by omega,by omega,fun P hP =>
   L82 (p:=2) (δ:=2*M) rHom (fun x y hQ=>?_) P hP⟩
  have hbase:=L28 he1 he2 h12 hv1 hv2 hm5 hQ
  set j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
  have hj0_eq:j (x-(e1:Q))=j0:=by
   dsimp [j,L178,j0];by_cases h:x=(e1:Q)
   · rw [if_pos h,if_pos (sub_eq_zero.mpr h)]
   · rw [if_neg h,if_neg (snz h)]
  have hj0_le:j0 ≤ M:=by dsimp [j0];split_ifs <;> [exact le_rfl;exact minLeft]
  have hB2_eq:L149 (((rHom (.some x y hQ)).val:R)/((2*M:ℕ):R)) =
    L149 ((j0:R)/(2*(M:R))):=by
   change L149 (((rFun (.some x y hQ)).val:R)/((2*M:ℕ):R))=_
   dsimp only [rFun];rw [hj0_eq]
   by_cases h0:j0=0
   · rw [if_pos h0,h0];simp
   by_cases hM':j0=M
   · rw [if_neg h0,if_pos hM',hM',ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   rw [if_neg h0,if_neg hM']
   split_ifs
   · rw [ZMod.val_natCast_of_lt (by omega)];push_cast;rfl
   have hval_neg:(-(j0:ZMod (2*M))).val=2*M-j0:=by
    have h1:(-(j0:ZMod (2*M)))=((2*M-j0:ℕ):ZMod (2*M)):=by
     rw [cast_sub (by omega:j0 ≤ 2*M),ZMod.natCast_self,zero_sub]
    rw [h1,ZMod.val_natCast_of_lt (by omega)]
   rw [hval_neg,cast_sub (by omega:j0 ≤ 2*M)];push_cast
   have hM0:(M:R)≠0:=ncnz (by omega)
   rw [show (2*(M:R)-(j0:R))/(2*(M:R))=1-(j0:R)/(2*(M:R)) by field_simp [hM0],
     L71]
  rw [hB2_eq];rw [cast_mul,cast_ofNat];exact hbase
 have hno_mid:∀ {x y:Q},(ratCurve e1 e2).Nonsingular x y →
   j (x-(e1:Q))=0∨j (x-(e1:Q))=M:=by
  intro x y hP;set u:=x-(e1:Q)
  by_contra hnot;push Not at hnot
  have hj_pos:0 < j u:=Nat.pos_of_ne_zero hnot.1
  have hj_lt:j u < M:=lt_of_le_of_ne (L165 e1 e2 u) hnot.2
  obtain ⟨hu_ne,hvu⟩:=L128 hj_pos hj_lt
  rw [show L178 e1 e2=j from rfl] at hvu
  have ⟨hy0,hvyu,hsq⟩:=L105 he1 he2 h12 hv1 hm5 hP hu_ne (by change 2 < vQ 2 u;omega) (by change vQ 2 u < (m:Z)-2;omega)
  set q:=y/u
  have hq0:q≠0:=div_ne_zero hy0 hu_ne
  have hvq:vQ 2 q=(vN 2 q.num.natAbs:Z)-(vN 2 q.den:Z):=by
   calc
    vQ 2 q=vQ 2 ((q.num:Q)/(q.den:Q)):=by rw [num_div_den q]
    _ = _:=by rw [vQ_div (icnz (num_ne_zero.mpr hq0)) (ncnz q.den_pos.ne'),
            vQ_int,vZ,padicValRat.of_nat]
  have hnd_den:¬ 2∣q.den:=fun hd=>by
   have hn:¬ 2∣q.num.natAbs:=fun h=>prime_two.not_dvd_one (q.reduced ▸ Nat.dvd_gcd h hd)
   rw [vN_zero hn] at hvq
   have:=ord_pos_of_dvd q.den_pos.ne' hd;omega
  have hnd_num:¬ 2∣q.num.natAbs:=fun hn=>by
   rw [vN_zero hnd_den] at hvq
   have:=ord_pos_of_dvd (inaz (num_ne_zero.mpr hq0)) hn;omega
  have hdiv_num:(8:Z)∣q.num^2-e1*(q.den:Z)^2:=by
   have hq_diff:q^2-(e1:Q)=((q.num^2-e1*(q.den:Z)^2:Z):Q)/((q.den:Z)^2:Q):=by
    have hd0:(q.den:Q)≠0:=ncnz q.den_pos.ne'
    calc
     q^2-(e1:Q)=((q.num:Q)/(q.den:Q))^2-(e1:Q):=by rw [num_div_den q]
     _ = _:=by push_cast;field_simp [hd0]
   by_cases h0:q.num^2-e1*(q.den:Z)^2=0
   · rw [h0];exact dvd_zero _
   have hge:=hsq.resolve_left (by rw [hq_diff];exact div_ne_zero (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))))
   have hvden2:vQ 2 (((q.den:Z):Q)^2)=0:=by
    rw [sq,vQ_mul (icnz (natCast_ne_zero.mpr q.den_pos.ne'))
      (icnz (natCast_ne_zero.mpr q.den_pos.ne')),
      vQ_int,vZ,natAbs_natCast,vN_zero hnd_den];simp
   rw [hq_diff,vQ_div (icnz h0) (pnz 2 (icnz (natCast_ne_zero.mpr q.den_pos.ne'))),
     vQ_int,vZ,hvden2] at hge
   have h8:=(dvd_iff_ord (p:=2) (n:=3) (inaz h0)).mpr (by omega)
   exact indm (by simpa using h8)
  have hodd_sq:∀ z:Z,¬ (2:Z)∣z→(8:Z)∣z^2-1:=fun z hz=>by
   have:z % 8=1∨z % 8=3∨z % 8=5∨z % 8=7:=by omega
   rcases this with h | h | h | h <;> exact Int.dvd_of_emod_eq_zero (by rw [sq,Int.sub_emod,Int.mul_emod,h];norm_num)
  have ha8:(8:Z)∣q.num^2-1:=hodd_sq q.num (fun h=>hnd_num (indp h))
  have hb8:(8:Z)∣(q.den:Z)^2-1:=hodd_sq (q.den:Z) (fun h=>hnd_den (natCast_dvd_natCast.mp h))
  apply hsplit
  have heq:e1-1=(q.num^2-1)-(q.num^2-e1*(q.den:Z)^2)-e1*((q.den:Z)^2-1):=by ring
  rw [heq];exact dvd_sub (dvd_sub ha8 hdiv_num) (dvd_mul_r hb8 e1)
 let rFun:(RatPoint e1 e2)→ZMod 2:=fun P =>
  match P with | 0=>0 | .some x _ _=>if j (x-(e1:Q))=0 then 0 else 1
 have hrFun_neg:∀ P,rFun (-P)=rFun P:=fun P=>by
  cases P with | zero=>rw [show Point.zero=0 from rfl,neg_zero] | some x y hP=>rw [Point.neg_some]
 have hsorted : SortedChords j rFun := by
  intro x1 y1 x2 y2 x3 y3 ℓ μ hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hj12 hj23
  have h1M:=hno_mid hP1;have h2M:=hno_mid hP2;have h3M:=hno_mid hP3
  have htr:=L22 he1 he2 h12 hv1 hm5 hP1 hP2 hP3 hy1 hy2 hy3 hv1_v hv2_v hv3_v hj12 hj23
  dsimp only at htr;rw [show L178 e1 e2=j from rfl] at htr
  dsimp only [rFun]
  rcases htr with ⟨h1,h2,h3⟩ | ⟨h1,h2pos,h23,_⟩ | ⟨h1pos,h3lt,_⟩ | ⟨h1pos,h3lt,_⟩ | ⟨h1pos,h2lt,_⟩
  · rw [if_pos h1,if_pos h2,if_pos h3];decide
  · rw [if_pos h1,if_neg (by omega),if_neg (by omega)];decide
  · omega
  · omega
  · omega
 let rHom:(RatPoint e1 e2) →+ ZMod 2 :=
  {
   toFun:=rFun
   map_zero':=rfl
   map_add':=chordMapAdd h1q h2q h12q rFun j rfl (fun P => by rw [hrFun_neg, ZMod.neg_eq_self_mod_two]) hsorted }
 refine ⟨2*M,2,by omega,by omega,by omega,by omega,by omega,by omega,fun P hP =>
  L82 (p:=2) (δ:=2*M) rHom (fun x y hQ=>?_) P hP⟩
 have hbase:=L28 he1 he2 h12 hv1 hv2 hm5 hQ
 set j0:=if x=(e1:Q) then M else min M (vQ 2 (x-(e1:Q))-2).toNat
 have hj0_eq:j (x-(e1:Q))=j0:=by
  dsimp [j,L178,j0];by_cases h:x=(e1:Q)
  · rw [if_pos h,if_pos (sub_eq_zero.mpr h)]
  · rw [if_neg h,if_neg (snz h)]
 have h0M:=hno_mid hQ;rw [hj0_eq] at h0M
 have hB2_eq:L149 (((rHom (.some x y hQ)).val:R)/((2:ℕ):R)) =
   L149 ((j0:R)/(2*(M:R))):=by
  change L149 (((rFun (.some x y hQ)).val:R)/((2:ℕ):R))=_
  dsimp only [rFun];rw [hj0_eq]
  rcases h0M with h0 | hM'
  · rw [if_pos h0,h0];simp
  rw [if_neg (by omega),hM']
  have hM0:(M:R)≠0:=ncnz (by omega)
  have h1:((1:ZMod 2).val:R)/((2:ℕ):R)=(M:R)/(2*(M:R)):=by
   rw [show (1:ZMod 2).val=1 by decide];push_cast;field_simp [hM0]
  rw [h1]
 rw [hB2_eq];rw [cast_mul,cast_ofNat];exact hbase
lemma L40 {e1 e2:Z} {p:ℕ} [Fact p.Prime]
  (h1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  (hpD:p∣(L163 e1 e2).natAbs) :
  ∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ=vN p (L163 e1 e2).natAbs∧0 < δ) ∧
   (δ=0→∃ q∈(L163 e1 e2).natAbs.primeFactors,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=by
 have hp:p.Prime:=Fact.out
 obtain ⟨e₁',e₂',φ,h₁',h₂',h₁₂',hφinj,hD_eq,hlam_eq,hv12_eq,hv_le,hv1_le1,hp2_m⟩ :=
  L55 (p:=p) h1 he2 h12 hsqf
 have hD_ne:(L163 e₁' e₂').natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 h₁')) (pnz 2 h₂'))
   (pnz 2 (snz h₁₂'))
 have hpull:∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e₁' e₂' p (φ (P i) - φ (P j)) =
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun P =>
  sum_congr rfl fun i _=>sum_congr rfl fun j _=>by rw [← map_sub,hlam_eq]
 have hvD_pos:1 ≤ vN p (L163 e₁' e₂').natAbs :=
  ord_pos_of_dvd hD_ne (hD_eq.symm ▸ hpD)
 by_cases hv1:vN p e₁'.natAbs=1
 ·
  have hv2:vN p e₂'.natAbs=1:=by omega
  have hv12:1 ≤ vN p (e₁'-e₂').natAbs:=by omega
  have hvD_ge2:2 ≤ vN p (L163 e₁' e₂').natAbs:=by
   have h1a:=inaz h₁';have h2a:=inaz h₂'
   have h12a:=inaz (snz h₁₂')
   have hD:(L163 e₁' e₂').natAbs=16*e₁'.natAbs^2*e₂'.natAbs^2*(e₁'-e₂').natAbs^2:=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
   rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a)) (pnz 2 h12a),
     vN_mul (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a),
     vN_mul (by norm_num) (pnz 2 h1a),
     sq,vN_mul h1a h1a,hv1];omega
  refine ⟨vN p (L163 e1 e2).natAbs,2,by omega,by rw [← hD_eq];omega,
   by rw [← hD_eq];omega,le_rfl,fun _=>⟨rfl,by rw [← hD_eq];omega⟩,
   fun h0=>by rw [← hD_eq] at h0;omega,fun {N} P hP=>?_⟩
  rw [← hpull P,← hD_eq]
  have hadd:=L76 h₁' h₂' h₁₂' hv1 hv2 hv12 (fun h2=>hp2_m h2 (h2 ▸ hv1)) (fun i=>φ (P i)) (hφinj.comp hP)
  have h48:(12*((2:ℕ):R)^2:R)=48:=by norm_num
  rwa [h48]
 have hv10:vN p e₁'.natAbs=0:=by omega
 have hv20:vN p e₂'.natAbs=0:=by omega
 by_cases hp2:p=2
 ·
  subst hp2
  have hnd1:¬ (2:Z)∣e₁':=fun hd=>by have:=(L16 (n:=1) h₁').mp (by simpa using hd);omega
  have hnd2:¬ (2:Z)∣e₂':=fun hd=>by have:=(L16 (n:=1) h₂').mp (by simpa using hd);omega
  have h2sub:(2:Z)∣e₁'-e₂':=by omega
  have hm1:1 ≤ vN 2 (e₁'-e₂').natAbs:=(L16 (n:=1) (snz h₁₂')).mp (by simpa using h2sub)
  obtain ⟨δ,c,hc1,hδ0,hδpos,hδle,hle12,hm1pos,hsum⟩:=L83 h₁' h₂' h₁₂' hv10 hv20 hm1
  refine ⟨δ,c,hc1,hδ0,hδpos,hD_eq ▸ hδle,fun h=>(h rfl).elim,fun hδz=>?_,fun P hP=>?_⟩
  ·
   have hm2:2 ≤ vN 2 (e₁'-e₂').natAbs:=by
    by_contra hm_lt;push Not at hm_lt
    have:=hm1pos (by omega);omega
   have h4sub:(4:Z)∣e₁'-e₂':=by
    simpa using (L16 (n:=2) (snz h₁₂')).mpr hm2
   have hprod_ge3:3 ≤ e₁'.natAbs*e₂'.natAbs:=by
    by_contra hlt;push Not at hlt
    have h1le:e₁'.natAbs ≤ 2:=by nlinarith [natAbs_pos.mpr h₂']
    have h2le:e₂'.natAbs ≤ 2:=by nlinarith [natAbs_pos.mpr h₁']
    have h1eq:e₁'=1∨e₁'=-1:=by omega
    have h2eq:e₂'=1∨e₂'=-1:=by omega
    rcases h1eq with rfl | rfl <;> rcases h2eq with rfl | rfl <;> omega
   have hodd_prod:¬ 2∣e₁'.natAbs*e₂'.natAbs:=fun hd =>
    (prime_two.dvd_mul.mp hd).elim (fun h=>hnd1 (indm h)) (fun h=>hnd2 (indm h))
   obtain ⟨q,hqp,hqd⟩:=Nat.exists_prime_and_dvd (by omega:e₁'.natAbs*e₂'.natAbs≠1)
   refine ⟨q,mem_primeFactors.mpr ⟨hqp,?_,hD_eq ▸ hD_ne⟩,fun hq2=>hodd_prod (hq2 ▸ hqd)⟩
   rw [← hD_eq]
   have hD:(L163 e₁' e₂').natAbs=(e₁'.natAbs*e₂'.natAbs)*(16*e₁'.natAbs*e₂'.natAbs*(e₁'-e₂').natAbs^2):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   rw [hD];exact dvd_mul_l hqd _
  · rw [← hpull P];exact hsum (fun i=>φ (P i)) (hφinj.comp hP)
 have hvD_eq:vN p (L163 e₁' e₂').natAbs=2*vN p (e₁'-e₂').natAbs:=by
  have hD:(L163 e₁' e₂').natAbs=16*e₁'.natAbs^2*e₂'.natAbs^2*(e₁'-e₂').natAbs^2:=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
  have h1a:=inaz h₁';have h2a:=inaz h₂'
  have h12a:=inaz (snz h₁₂')
  have hv16:vN p 16=0:=vN_zero (fun hd =>
   hp2 ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^4 by simpa using hd))))
  rw [hD,vN_mul (mnz (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a)) (pnz 2 h12a),
    vN_mul (mnz (by norm_num) (pnz 2 h1a)) (pnz 2 h2a),
    vN_mul (by norm_num) (pnz 2 h1a),hv16,
    sq,vN_mul h1a h1a,sq,vN_mul h2a h2a,sq,vN_mul h12a h12a,hv10,hv20];omega
 have hm1:1 ≤ vN p (e₁'-e₂').natAbs:=by omega
 obtain ⟨c,hc1,hcle,hsum⟩:=L75 hp2 h₁' h₂' h₁₂' hv10 hv20 hm1
 refine ⟨2*vN p (e₁'-e₂').natAbs,c,hc1,by omega,fun _=>hcle,by rw [← hD_eq,hvD_eq],
  fun _=>⟨by rw [← hD_eq,hvD_eq],by omega⟩,by omega,fun P hP=>?_⟩
 rw [← hpull P];exact hsum (fun i=>φ (P i)) (hφinj.comp hP)
lemma L159 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)) (n:ℕ) :
  canH (n•P)=(n:R)^2*canH P:=by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  match n with
  | 0=>simp [L162 h1 h2 h12]
  | 1=>simp
  | k+2 =>
   have hpar:=L73 h1 h2 h12 ((k+1)•P) P
   have hadd:(k+1)•P+P=(k+2)•P:=by rw [← succ_nsmul]
   have hsub:(k+1)•P-P=k•P:=by rw [succ_nsmul,add_sub_cancel_right]
   rw [hadd,hsub,ih (k+1) (by omega),ih k (by omega)] at hpar
   push_cast at hpar ⊢;linarith
theorem L48 {e1 e2:Z}
  (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2)) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  0 < D_log∧0 < N_log ∧
  ∀ (S:Finset (RatPoint e1 e2)),
   (∀ P∈S,canH P ≤ D_log/(600*σ^2))→(S.card:R) ≤ 252*σ^2:=by
 classical
 intro S_bad D_log N_log σ
 have hD_ne:(L163 e1 e2).natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact mnz (mnz (mnz (by norm_num) (pnz 2 he1)) (pnz 2 he2))
   (pnz 2 (snz h12))
 have hD_ge16:16 ≤ (L163 e1 e2).natAbs:=by
  have hD:(L163 e1 e2).natAbs=16*(e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  have hpos:1 ≤ e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2 :=
   Nat.pos_of_ne_zero (mnz (mnz (pnz 2 (inaz he1))
    (pnz 2 (inaz he2))) (pnz 2 (inaz (snz h12))))
  rw [hD];nlinarith
 have h2mem:2∈S_bad:=mem_primeFactors.mpr ⟨prime_two,by
  have hD:(L163 e1 e2).natAbs=2*(8*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  rw [hD];exact dvd_mul_right _ _,hD_ne⟩
 have hD_pos:0 < D_log:=log_pos (by exact_mod_cast (by omega:1 < (L163 e1 e2).natAbs))
 have hN_pos:0 < N_log:=lt_of_lt_of_le (log_pos (by norm_num:(1:R) < 2))
  (single_le_sum (f:=fun p:ℕ=>log (p:R))
   (fun p hp=>log_nonneg (by exact_mod_cast (pmn hp).one_lt.le)) h2mem)
 have hσ_ge1:(1:R) ≤ σ:=maxLeft
 have hσ_pos:0 < σ:=by linarith
 refine ⟨hD_pos,hN_pos,fun S hS=>?_⟩
 have hchoice:∀ p∈S_bad,∃ δ c:ℕ,1 ≤ c∧(δ=0→c=1)∧(0 < δ→c ≤ δ) ∧
   δ ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ=vN p (L163 e1 e2).natAbs∧0 < δ) ∧
   (δ=0→∃ q∈S_bad,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c:R)^2)-(N:R)/12)*(δ:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun p hp=>by
  have:Fact p.Prime:=⟨pmn hp⟩
  exact L40 he1 he2 h12 hsqf (Nat.dvd_of_mem_primeFactors hp)
 let δ:ℕ→ℕ:=fun p=>if hp:p∈S_bad then (hchoice p hp).choose else 0
 let c:ℕ→ℕ:=fun p=>if hp:p∈S_bad then (hchoice p hp).choose_spec.choose else 1
 have hspec:∀ p∈S_bad,1 ≤ c p∧(δ p=0→c p=1)∧(0 < δ p→c p ≤ δ p) ∧
   δ p ≤ vN p (L163 e1 e2).natAbs ∧
   (p≠2→δ p=vN p (L163 e1 e2).natAbs∧0 < δ p) ∧
   (δ p=0→∃ q∈S_bad,q≠2) ∧
   ∀ {N:ℕ} (P:Fin N→(RatPoint e1 e2)),Injective P →
    ((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) ≤
     ∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j):=fun p hp=>by
  dsimp only [δ,c];rw [dif_pos hp,dif_pos hp];exact (hchoice p hp).choose_spec.choose_spec
 have hD_sum:∑ p∈S_bad,(vN p (L163 e1 e2).natAbs:R)*log (p:R)=D_log:=by
  have hfac:=Nat.prod_factorization_pow_eq_self hD_ne
  have hprod:((L163 e1 e2).natAbs:R)=∏ p∈S_bad,((p:R)^vN p (L163 e1 e2).natAbs):=by
   have h1:(L163 e1 e2).natAbs=∏ p∈S_bad,p^vN p (L163 e1 e2).natAbs:=by
    conv_lhs=>rw [← hfac]
    rw [Finsupp.prod];apply prod_congr (by ext p;simp [S_bad,Nat.support_factorization])
    intro p hp;rw [factorization_def _ (pmn hp)]
   exact_mod_cast h1
  dsimp [D_log];rw [hprod,log_prod (fun p hp=>pnz _ (ncnz (pmn hp).ne_zero))]
  apply sum_congr rfl;intro p _;rw [log_pow]
 set S_pos:=S_bad.filter (fun p=>0 < δ p)
 have hN_half:N_log/2 ≤ ∑ p∈S_pos,log (p:R):=by
  by_cases h2pos:0 < δ 2
  ·
   have hEq:S_pos=S_bad:=by
    ext p;simp only [S_pos,mem_filter,and_iff_left_iff_imp];intro hp
    by_cases h2:p=2
    · exact h2 ▸ h2pos
    · exact ((hspec p hp).2.2.2.2.1 h2).2
   rw [hEq];linarith
  have hδ2:δ 2=0:=by omega
  obtain ⟨q,hqS,hq2⟩:=(hspec 2 h2mem).2.2.2.2.2.1 hδ2
  have hqpos:q∈S_pos:=mem_filter.mpr ⟨hqS,((hspec q hqS).2.2.2.2.1 hq2).2⟩
  have hq_ge3:3 ≤ q:=by have:=(pmn hqS).two_le;omega
  have hlog2_le:log 2 ≤ ∑ p∈S_pos,log (p:R) :=
   le_trans (log_le_log (by norm_num) (by exact_mod_cast (by omega:2 ≤ q)))
    (single_le_sum (fun p hp=>log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp).1).one_lt.le)) hqpos)
  have hsub:S_bad⊆insert 2 S_pos:=fun p hp=>by
   by_cases h2:p=2
   · exact mem_insert.mpr (Or.inl h2)
   · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hp,((hspec p hp).2.2.2.2.1 h2).2⟩))
  have hN_le:N_log ≤ log 2+∑ p∈S_pos,log (p:R):=by
   calc
    N_log ≤ ∑ p∈insert 2 S_pos,log (p:R) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>by
       rcases mem_insert.mp hp with rfl | hp'
       · exact log_nonneg (by norm_num)
       · exact log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp').1).one_lt.le))
    _ = log 2+∑ p∈S_pos,log (p:R):=by
      rw [sum_insert (a:=2) (s:=S_pos) (fun h=>h2pos (mem_filter.mp h).2)];norm_num
  linarith
 set W:R:=∑ p∈S_pos,((δ p:R)/(c p:R)^2)*log (p:R)
 have hδsum_le:∑ p∈S_pos,(δ p:R)*log (p:R) ≤ D_log:=by
  rw [← hD_sum]
  calc
   ∑ p∈S_pos,(δ p:R)*log (p:R)
    ≤ ∑ p∈S_pos,(vN p (L163 e1 e2).natAbs:R)*log (p:R) :=
     sum_le_sum fun p hp=>mlr (by exact_mod_cast (hspec p (mem_filter.mp hp).1).2.2.2.1)
      (log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp).1).one_lt.le))
   _ ≤ _:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
     mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (pmn hp).one_lt.le))
 have hW_ge:D_log/(4*σ^2) ≤ W:=by
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq S_pos
   (fun p=>Real.sqrt ((δ p:R)*log (p:R)))
   (fun p=>Real.sqrt (log (p:R)/(δ p:R)))
  have hlhs:∑ p∈S_pos,Real.sqrt ((δ p:R)*log (p:R))*Real.sqrt (log (p:R)/(δ p:R)) =
    ∑ p∈S_pos,log (p:R):=by
   apply sum_congr rfl;intro p hp
   have hδp:(0:R) < (δ p:R):=cast_pos.mpr (mem_filter.mp hp).2
   have hlp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp).1).one_lt.le)
   rw [← Real.sqrt_mul (by positivity),show (δ p:R)*log (p:R)*(log (p:R)/(δ p:R))=log (p:R)^2 by field_simp [hδp.ne'],
     sqrt_sq hlp]
  have hrhs1:∑ p∈S_pos,Real.sqrt ((δ p:R)*log (p:R))^2=∑ p∈S_pos,(δ p:R)*log (p:R) :=
   sum_congr rfl fun p hp=>sq_sqrt (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp).1).one_lt.le)))
  have hrhs2:∑ p∈S_pos,Real.sqrt (log (p:R)/(δ p:R))^2 ≤ W:=by
   apply sum_le_sum;intro p hp
   have hpS:=(mem_filter.mp hp).1
   have hδp_pos:0 < δ p:=(mem_filter.mp hp).2
   have hlp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast (pmn hpS).one_lt.le)
   rw [sq_sqrt (div_nonneg hlp (Nat.cast_nonneg _))]
   have hcle:(c p:R) ≤ (δ p:R):=by exact_mod_cast (hspec p hpS).2.2.1 hδp_pos
   have hcpos:(0:R) < (c p:R):=cast_pos.mpr (hspec p hpS).1
   have hδpos:(0:R) < (δ p:R):=cast_pos.mpr hδp_pos
   have hinv:1/(δ p:R) ≤ (δ p:R)/(c p:R)^2:=by
    rw [div_le_div_iff₀ hδpos (sq_pos_of_pos hcpos)];nlinarith
   calc
    log (p:R)/(δ p:R)=(1/(δ p:R))*log (p:R):=by ring
    _ ≤ ((δ p:R)/(c p:R)^2)*log (p:R):=mlr hinv hlp
  rw [hlhs,hrhs1] at hCS
  have hW_nn:0 ≤ W:=sum_nonneg fun p hp=>mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
   (log_nonneg (by exact_mod_cast (pmn (mem_filter.mp hp).1).one_lt.le))
  have hN2:(N_log/2)^2 ≤ D_log*W:=calc
   (N_log/2)^2 ≤ (∑ p∈S_pos,log (p:R))^2:=pow_le_pow_left₀ (by positivity) hN_half 2
   _ ≤ (∑ p∈S_pos,(δ p:R)*log (p:R))*(∑ p∈S_pos,Real.sqrt (log (p:R)/(δ p:R))^2):=hCS
   _ ≤ D_log*W:=mul_le_mul hδsum_le hrhs2 (sum_nonneg fun _ _=>sq_nonneg _) hD_pos.le
  have hDN:D_log/σ ≤ N_log:=by
   rw [div_le_iff₀ hσ_pos]
   have hle:D_log/N_log ≤ σ:=maxRight
   rwa [div_le_iff₀ hN_pos,mul_comm] at hle
  have hN2':(D_log/(2*σ))^2 ≤ D_log*W :=
   le_trans (pow_le_pow_left₀ (by positivity) (by rw [show D_log/(2*σ)=(D_log/σ)/2 by ring];linarith) 2) hN2
  rw [div_le_iff₀ (by positivity:(0:R) < 4*σ^2)]
  have h1:D_log^2/(4*σ^2) ≤ D_log*W:=by convert hN2' using 1;ring
  have h2:D_log^2 ≤ D_log*W*(4*σ^2):=(div_le_iff₀ (by positivity:(0:R) < 4*σ^2)).mp h1
  nlinarith
 by_contra hbig;push Not at hbig
 obtain ⟨b,hb⟩:=L8 he1 he2 h12
 have hsum_card:∑ k:Fin 42,(S.filter (fun P=>b P=k)).card=S.card:=by
  rw [← Finset.card_biUnion (fun i _ j _ hij=>Finset.disjoint_filter.mpr fun _ _ h1 h2=>hij (h1.symm.trans h2))]
  congr 1;ext P;simp
 have hex_k:∃ k:Fin 42,6*σ^2 < ((S.filter (fun P=>b P=k)).card:R):=by
  by_contra hall;push Not at hall
  have hle:(S.card:R) ≤ ∑ _k:Fin 42,(6*σ^2):=by
   rw [← hsum_card,Nat.cast_sum];exact sum_le_sum fun k _=>hall k
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
  push_cast at hle;linarith
 obtain ⟨k0,hk0⟩:=hex_k
 set T:=S.filter (fun P=>b P=k0)
 set N:=T.card
 let e:Fin N≃T:=(Fintype.equivFinOfCardEq (card_coe T)).symm
 let P:Fin N→(RatPoint e1 e2):=fun i=>(e i).1
 have hPinj:Injective P:=fun i j h=>e.injective (Subtype.ext h)
 have hPT:∀ i,P i∈T:=fun i=>(e i).2
 have hUpper:∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j) ≤
   (N:R)^2*(D_log/(150*σ^2)):=by
  have hpair:∀ i j:Fin N,canH (P i-P j) ≤ D_log/(150*σ^2):=fun i j=>by
   have hpar:=L73 he1 he2 h12 (P i) (P j)
   have hnn:=L138 he1 he2 h12 (P i+P j)
   have hi:=hS (P i) (mem_filter.mp (hPT i)).1
   have hj:=hS (P j) (mem_filter.mp (hPT j)).1
   have h150:2*(D_log/(600*σ^2))+2*(D_log/(600*σ^2))=D_log/(150*σ^2):=by ring
   linarith
  calc
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j)
    ≤ ∑ i:Fin N,∑ j∈univ.filter (·≠i),(D_log/(150*σ^2)) :=
     sum_le_sum fun i _=>sum_le_sum fun j _=>hpair i j
   _ ≤ ∑ _i:Fin N,∑ _j:Fin N,(D_log/(150*σ^2)) :=
     sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
   _ = (N:R)^2*(D_log/(150*σ^2)):=by
     simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
 have hLower:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤
   ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j):=by
  have hstep1:∑ p∈S_bad,∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j) ≤
    ∑ i:Fin N,∑ j∈univ.filter (·≠i),canH (P i-P j):=by
   rw [sum_comm]
   refine sum_le_sum fun i _=>?_
   rw [sum_comm]
   refine sum_le_sum fun j hj=>?_
   have hne:P i≠P j:=fun h=>(mem_filter.mp hj).2 (hPinj h).symm
   have hbi:b (P i)=b (P j):=by rw [(mem_filter.mp (hPT i)).2,(mem_filter.mp (hPT j)).2]
   have hinf:=hb (P i) (P j) hne hbi
   have htot:=L12 he1 he2 h12 (P i-P j)
   linarith
  have hstep2:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) ≤
    ∑ p∈S_bad,∑ i:Fin N,∑ j∈univ.filter (·≠i),lamP e1 e2 p (P i-P j) :=
   sum_le_sum fun p hp=>(hspec p hp).2.2.2.2.2.2 P hPinj
  have hstep3:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) =
    ((N:R)^2/12)*W-((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R):=by
   have hfilt:∑ p∈S_bad,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R) =
     ∑ p∈S_pos,((N:R)^2/(12*(c p:R)^2)-(N:R)/12)*(δ p:R)*log (p:R):=by
    symm;apply sum_subset (filter_subset _ _)
    intro p hp hnot;simp only [mem_filter,not_and,not_lt,Nat.le_zero] at hnot
    rw [hnot hp];simp
   rw [hfilt,mul_sum,mul_sum,← sum_sub_distrib]
   apply sum_congr rfl;intro p _;ring
  have hNnn:(0:R) ≤ (N:R):=Nat.cast_nonneg N
  have hstep4:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤
    ((N:R)^2/12)*W-((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R):=by
   have h1:(N:R)^2/(48*σ^2)*D_log ≤ ((N:R)^2/12)*W:=by
    have hmul:=mll hW_ge (div_nonneg (sq_nonneg (N:R)) (by norm_num:(0:R) ≤ 12))
    have hlhs:((N:R)^2/12)*(D_log/(4*σ^2))=(N:R)^2/(48*σ^2)*D_log:=by ring
    rwa [hlhs] at hmul
   have h2:((N:R)/12)*∑ p∈S_pos,(δ p:R)*log (p:R) ≤ ((N:R)/12)*D_log :=
    mll hδsum_le (div_nonneg hNnn (by norm_num:(0:R) ≤ 12))
   rw [sub_mul]
   exact sub_le_sub h1 h2
  exact hstep4.trans (by rw [← hstep3];exact hstep2.trans hstep1)
 have hcomb:((N:R)^2/(48*σ^2)-(N:R)/12)*D_log ≤ (N:R)^2*(D_log/(150*σ^2)) :=
  hLower.trans hUpper
 have hdiv:(N:R)^2/(48*σ^2)-(N:R)/12 ≤ (N:R)^2/(150*σ^2):=by
  have hr:(N:R)^2*(D_log/(150*σ^2))=(N:R)^2/(150*σ^2)*D_log:=by ring
  rw [hr] at hcomb
  exact le_of_mul_le_mul_right hcomb hD_pos
 have hNpos:(0:R) < (N:R):=by linarith [sq_pos_of_pos hσ_pos]
 have hmul:(N:R)^2*(17/1200) ≤ (N:R)*(σ^2/12):=by
  have h1:=mlr hdiv (sq_pos_of_pos hσ_pos).le
  have hσ2:σ^2≠0:=(sq_pos_of_pos hσ_pos).ne'
  have hlhs:((N:R)^2/(48*σ^2)-(N:R)/12)*σ^2=(N:R)^2/48-(N:R)*σ^2/12:=by
   field_simp [hσ2]
  have hrhs:(N:R)^2/(150*σ^2)*σ^2=(N:R)^2/150:=by field_simp [hσ2]
  rw [hlhs,hrhs] at h1;linarith
 nlinarith
lemma L118 {e1 e2:Z}
  (he1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  {P:(RatPoint e1 e2)} (hP:0 < canH P) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  D_log/(40000000*σ^6) ≤ canH P:=by
 classical
 intro S_bad D_log N_log σ
 obtain ⟨hD_pos,_,hpet⟩:=L48 he1 h2 h12 hsqf
 have hσ_ge1:(1:R) ≤ σ:=maxLeft
 have hσ_pos:0 < σ:=by linarith
 by_contra hlt;push Not at hlt
 set K:ℕ:=Nat.floor (252*σ^2)+1
 have hK_gt:252*σ^2 < (K:R):=by dsimp [K];push_cast;exact Nat.lt_floor_add_one _
 have hK_le:(K:R) ≤ 253*σ^2:=by
  have hfl:(Nat.floor (252*σ^2):R) ≤ 252*σ^2:=Nat.floor_le (by positivity)
  have h1:(1:R) ≤ σ^2:=by nlinarith
  dsimp [K];push_cast;linarith
 set S:=(Finset.range K).image (fun k=>(k+1)•P)
 have hcard:S.card=K:=by
  rw [card_image_of_injOn]
  · exact card_range K
  intro a _ b _ hab
  have h:=congrArg canH hab
  rw [L159 he1 h2 h12,L159 he1 h2 h12] at h
  have hsq:((a+1:ℕ):R)^2=((b+1:ℕ):R)^2:=mul_right_cancel₀ hP.ne' h
  have hnn1:(0:R) ≤ ((a+1:ℕ):R):=Nat.cast_nonneg _
  have hnn2:(0:R) ≤ ((b+1:ℕ):R):=Nat.cast_nonneg _
  have heq:((a+1:ℕ):R)=((b+1:ℕ):R):=by nlinarith
  have:a+1=b+1:=by exact_mod_cast heq
  omega
 have hbound:∀ Q∈S,canH Q ≤ D_log/(600*σ^2):=by
  intro Q hQ;obtain ⟨k,hk,rfl⟩:=mem_image.mp hQ
  rw [L159 he1 h2 h12]
  have hk_le:((k+1:ℕ):R) ≤ (K:R):=by exact_mod_cast mem_range.mp hk
  have hsq_le:((k+1:ℕ):R)^2 ≤ (253*σ^2)^2 :=
   pow_le_pow_left₀ (Nat.cast_nonneg _) (hk_le.trans hK_le) 2
  have hmul:=mul_le_mul hsq_le hlt.le hP.le (by positivity)
  have hnum:(253*σ^2)^2*(D_log/(40000000*σ^6)) ≤ D_log/(600*σ^2):=by
   have hσ6:(0:R) < σ^6:=pow_pos hσ_pos 6
   have hσ2:(0:R) < σ^2:=sq_pos_of_pos hσ_pos
   have hlhs:(253*σ^2)^2*(D_log/(40000000*σ^6))=(64009/40000000:R)*(D_log/σ^2):=by
    field_simp [hσ_pos.ne'];ring
   have hrhs:D_log/(600*σ^2)=(1/600:R)*(D_log/σ^2):=by ring
   rw [hlhs,hrhs];apply mlr (by norm_num) (div_nonneg hD_pos.le hσ2.le)
  exact hmul.trans hnum
 have hle:=hpet S hbound
 rw [hcard] at hle;linarith
lemma L85 {e1 e2:Z}
  (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P=0) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:R)
  let N_log:=∑ p∈S_bad,log (p:R)
  let σ:=max (1:R) (D_log/N_log)
  (S.card:R) ≤ 252*σ^2:=by
 intro S_bad D_log N_log σ
 obtain ⟨hD_pos,_,hpet⟩:=L48 h1 h2 h12 hsqf
 exact hpet S fun P hP=>by rw [hS P hP];positivity
noncomputable def L176 {e1 e2:Z} (P Q:(RatPoint e1 e2)):R :=
 (canH (P+Q)-canH P-canH Q)/2
lemma L140 {e1 e2:Z} (P Q:(RatPoint e1 e2)) :
  L176 P Q=L176 Q P:=by
 dsimp [L176];rw [add_comm];ring
lemma L144 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P:(RatPoint e1 e2)):L176 P P=canH P:=by
 dsimp [L176];rw [L147 h1 h2 h12];ring
lemma L100 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P Q R:(RatPoint e1 e2)) :
  L176 (P+Q) R=L176 P R+L176 Q R:=by
 have h1:=L73 he1 he2 h12 (P+R) Q
 have h2:=L73 he1 he2 h12 (Q+R) P
 have h3:=L73 he1 he2 h12 (P-Q) R
 have h4:=L73 he1 he2 h12 P Q
 have ha1:(P+R)+Q=P+Q+R:=by abel
 have ha2:(P+R)-Q=P-Q+R:=by abel
 have ha3:(Q+R)+P=P+Q+R:=by abel
 have ha4:(Q+R)-P=-(P-Q-R):=by abel
 rw [ha1,ha2] at h1
 rw [ha3,ha4,L167 he1 he2 h12] at h2
 dsimp [L176];linarith
lemma L88 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (Q:(RatPoint e1 e2)):L176 0 Q=0:=by
 dsimp [L176];rw [zero_add,L162 h1 h2 h12];ring
lemma L97 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (P Q:(RatPoint e1 e2)):L176 (-P) Q=-L176 P Q:=by
 have h:=L100 h1 h2 h12 P (-P) Q
 rw [add_neg_cancel,L88 h1 h2 h12] at h;linarith
lemma L80 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (z:Z) (P Q:(RatPoint e1 e2)):L176 (z•P) Q=(z:R)*L176 P Q:=by
 have hnat:∀ n:ℕ,L176 (n•P) Q=(n:R)*L176 P Q:=fun n=>by
  induction n with
  | zero=>rw [zero_nsmul,L88 h1 h2 h12];simp
  | succ k ih=>rw [succ_nsmul,L100 h1 h2 h12,ih];push_cast;ring
 cases z with
 | ofNat n=>simpa using hnat n
 | negSucc n =>
  rw [negSucc_zsmul,L97 h1 h2 h12,hnat (n+1)]
  push_cast;ring
lemma L157 {e1 e2:Z} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (z:Z) (P:(RatPoint e1 e2)):canH (z•P)=(z:R)^2*canH P:=by
 rw [← L144 h1 h2 h12,L80 h1 h2 h12,L140,
   L80 h1 h2 h12,L144 h1 h2 h12];ring
lemma L98 {e1 e2:Z} {ι:Type*} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (s:Finset ι) (f:ι→(RatPoint e1 e2)) (Q:(RatPoint e1 e2)) :
  L176 (∑ i∈s,f i) Q=∑ i∈s,L176 (f i) Q:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [L88 h1 h2 h12]
 | insert a s ha ih=>rw [sum_insert ha,sum_insert ha,L100 h1 h2 h12,ih]
lemma L116 {e1 e2:Z} {ι:Type*} (h1:e1≠0) (h2:e2≠0) (h12:e1≠e2)
  (s:Finset ι) (c:ι→Z) (v:ι→(RatPoint e1 e2)) :
  canH (∑ i∈s,c i•v i)=∑ i∈s,∑ j∈s,(c i:R)*(c j:R)*L176 (v i) (v j):=by
 rw [← L144 h1 h2 h12,L98 h1 h2 h12]
 apply sum_congr rfl;intro i _
 rw [L80 h1 h2 h12,L140,L98 h1 h2 h12,mul_sum]
 apply sum_congr rfl;intro j _
 rw [L80 h1 h2 h12,L140];ring
lemma L133 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (P Q:(RatPoint e1 e2)) :
  L176 P Q^2 ≤ canH P*canH Q:=by
 have hquad:∀ a b:Z,0 ≤ (a:R)^2*canH P+2*(a:R)*(b:R)*L176 P Q+(b:R)^2*canH Q:=by
  intro a b
  have hnn:=L138 he1 he2 h12 (a•P+b•Q)
  have hexp:canH (a•P+b•Q)=(a:R)^2*canH P+2*(a:R)*(b:R)*L176 P Q+(b:R)^2*canH Q:=by
   have hbi:L176 (a•P) (b•Q)=(a:R)*(b:R)*L176 P Q:=by
    rw [L80 he1 he2 h12,L140,L80 he1 he2 h12,L140];ring
   dsimp [L176] at hbi ⊢
   rw [L157 he1 he2 h12,L157 he1 he2 h12] at hbi
   linarith
  linarith
 have hreal:∀ t:R,0 ≤ t^2*canH P+2*t*L176 P Q+canH Q:=fun t=>by
  have hrat:∀ q:ℚ,0 ≤ (q:R)^2*canH P+2*(q:R)*L176 P Q+canH Q:=fun q=>by
   have h:=hquad q.num (q.den:Z)
   have hd:(0:R) < (q.den:R)^2:=sq_pos_of_pos (cast_pos.mpr q.den_pos)
   have hq:(q:R)=(q.num:R)/(q.den:R):=by exact_mod_cast (num_div_den q).symm
   rw [hq]
   have h1:((q.num:R)/(q.den:R))^2*canH P+2*((q.num:R)/(q.den:R))*L176 P Q+canH Q =
     ((q.num:R)^2*canH P+2*(q.num:R)*(q.den:R)*L176 P Q+(q.den:R)^2*canH Q)/(q.den:R)^2:=by
    field_simp [hd.ne']
   rw [h1];exact div_nonneg (by push_cast at h;linarith) hd.le
  by_contra hlt;push Not at hlt
  have hcont:Continuous (fun s:R=>s^2*canH P+2*s*L176 P Q+canH Q):=by fun_prop
  obtain ⟨ε,hε,hball⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (-(t^2*canH P+2*t*L176 P Q+canH Q)/2) (by linarith)
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show t - ε < t+ε by linarith)
  have hdist:dist (q:R) t < ε:=by rw [dist_eq,abs_lt];constructor <;> linarith
  have hval:=hball hdist
  rw [dist_eq,abs_lt] at hval
  linarith [hrat q]
 by_cases hP0:canH P=0
 ·
  rw [hP0,zero_mul]
  have h0:L176 P Q=0:=by
   by_contra hne
   have h1:=hreal (-(canH Q+1)/(2*L176 P Q))
   rw [hP0,mul_zero,zero_add] at h1
   have h2:2*(-(canH Q+1)/(2*L176 P Q))*L176 P Q=-(canH Q+1):=by field_simp [hne]
   linarith
  rw [h0];norm_num
 have hPpos:0 < canH P:=lt_of_le_of_ne (L138 he1 he2 h12 P) (Ne.symm hP0)
 have h:=hreal (-L176 P Q/canH P)
 have h1:(-L176 P Q/canH P)^2*canH P+2*(-L176 P Q/canH P)*L176 P Q+canH Q =
   (canH P*canH Q-L176 P Q^2)/canH P:=by field_simp [hPpos.ne'];ring
 rw [h1] at h
 have:=(div_nonneg_iff.mp h).resolve_right (fun hc=>by linarith)
 linarith
lemma L35 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (R:ℝ) (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P ≤ R) :
  let M:ℝ:=max 2 (max (e1.natAbs:ℝ) (e2.natAbs:ℝ))
  let H:ℕ:=Nat.ceil (exp (2*(max 0 R+2*log M+3)))
  S.card ≤ 1+2*((2*H+1)*H):=by
 classical
 intro M H
 have h1q:(e1:ℚ)≠0:=icnz he1
 have h2q:(e2:ℚ)≠0:=icnz he2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 let xCoord:(RatPoint e1 e2)→ℚ:=fun P=>match P with | 0=>0 | .some x _ _=>x
 let B:=(Icc (-(H:Z)) (H:Z)) ×ˢ (Icc (1:ℕ) H)
 let S0:=S.erase 0
 have hS_le:S.card ≤ 1+S0.card:=by
  dsimp [S0]
  by_cases h0:(0:(RatPoint e1 e2))∈S
  · rw [card_erase_of_mem h0];have:=card_pos.mpr ⟨0,h0⟩;omega
  · rw [Finset.erase_eq_of_notMem h0];omega
 let enc:(RatPoint e1 e2)→(Z × ℕ) × Bool:=fun P =>
  match P with | 0=>((0,1),true) | .some x y _=>((x.num,x.den),decide (0 ≤ y))
 have hinj:Set.InjOn enc S0:=by
  intro P hP Q hQ heq
  have hP0:P≠0:=(mem_erase.mp hP).1
  have hQ0:Q≠0:=(mem_erase.mp hQ).1
  cases P with
  | zero=>exact (hP0 rfl).elim
  | some x1 y1 h1 =>
   cases Q with
   | zero=>exact (hQ0 rfl).elim
   | some x2 y2 h2 =>
    simp only [enc,Prod.mk.injEq] at heq
    have hx:x1=x2:=by
     rw [← num_div_den x1,← num_div_den x2,heq.1.1,heq.1.2]
    have hy2:y1^2=y2^2:=by
     rw [(L39 h1q h2q h12q x1 y1).mp h1,(L39 h1q h2q h12q x2 y2).mp h2,hx]
    have hy:y1=y2:=by
     rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with h | h
     · exact h
     have hb:=heq.2
     by_cases hy1:0 ≤ y1
     ·
      rw [decide_eq_true hy1] at hb
      have hy2':0 ≤ y2:=of_decide_eq_true hb.symm
      linarith
     ·
      rw [decide_eq_false hy1] at hb
      have hy2':¬ 0 ≤ y2:=of_decide_eq_false hb.symm
      linarith
    subst hx;subst hy;rfl
 have himg:S0.image enc⊆B ×ˢ (univ:Finset Bool):=by
  intro z hz;obtain ⟨P,hP,rfl⟩:=mem_image.mp hz
  have hP0:P≠0:=(mem_erase.mp hP).1
  have hPS:P∈S:=(mem_erase.mp hP).2
  cases P with
  | zero=>exact (hP0 rfl).elim
  | some x y hQ =>
   simp only [enc,Finset.mem_product,mem_univ,and_true,B,mem_Icc]
   have habs:=L13 he1 he2 h12 (.some x y hQ)
   have hcan:=hS _ hPS
   have hptH:L173 (.some x y hQ) ≤ 2*(max 0 R+2*log M+3):=by
    have h1:=(abs_le.mp habs).1
    have h2:R ≤ max 0 R:=maxRight
    linarith
   have hnaive:log (max (x.num.natAbs:ℝ) (x.den:ℝ)) ≤ 2*(max 0 R+2*log M+3):=by
    simpa [L173,L175] using hptH
   have hmax_pos:(0:ℝ) < max (x.num.natAbs:ℝ) (x.den:ℝ):=lt_of_lt_of_le (cast_pos.mpr x.den_pos) maxRight
   have hmax_le:max (x.num.natAbs:ℝ) (x.den:ℝ) ≤ (H:ℝ) :=
    le_trans ((Real.log_le_iff_le_exp hmax_pos).mp hnaive) (Nat.le_ceil _)
   have hnum_le:x.num.natAbs ≤ H:=by
    have:(x.num.natAbs:ℝ) ≤ (H:ℝ):=maxLeft.trans hmax_le
    exact_mod_cast this
   have hden_le:x.den ≤ H:=by
    have:(x.den:ℝ) ≤ (H:ℝ):=maxRight.trans hmax_le
    exact_mod_cast this
   exact ⟨⟨by omega,by omega⟩,x.den_pos,hden_le⟩
 have hS0_le:S0.card ≤ 2*((2*H+1)*H):=by
  calc
   S0.card=(S0.image enc).card:=(card_image_of_injOn hinj).symm
   _ ≤ (B ×ˢ (univ:Finset Bool)).card:=card_le_card himg
   _ = B.card*2:=by rw [Finset.card_product,card_univ,card_bool]
   _ = 2*((2*H+1)*H):=by
     dsimp [B];rw [Finset.card_product,Int.card_Icc,Nat.card_Icc]
     have:(H:Z)+1 - -(H:Z)=((2*H+1:ℕ):Z):=by omega
     rw [this,Int.toNat_natCast,Nat.add_sub_cancel];ring
 omega
lemma L20 {e1 e2:Z} (he1:e1≠0) (he2:e2≠0) (h12:e1≠e2)
  (v:Fin (2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1)→(RatPoint e1 e2)) :
  ∃ c:Fin (2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1)→Z,
   c≠0∧canH (∑ i,c i•v i)=0:=by
 classical
 let d0:=2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)
 let k:=d0+1
 let D:ℕ:=2^d0
 have h1q:(e1:ℚ)≠0:=icnz he1
 have h2q:(e2:ℚ)≠0:=icnz he2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 have hcover:∀ (t:ℕ) (A:Finset (RatPoint e1 e2)),
   ∃ R:Finset (RatPoint e1 e2),R.card ≤ D^t ∧
    ∀ P∈A,∃ r∈R,∃ W,P=r+(2^t)•W:=by
  intro t;induction t with
  | zero =>
   intro A;refine ⟨{0},by simp,fun P _=>⟨0,Finset.mem_singleton_self 0,P,by simp⟩⟩
  | succ t ih =>
   intro A
   let f:=L156 (e1:ℚ) (e2:ℚ)
   let I:=A.image f
   have hI_le:I.card ≤ D:=by convert L26 he1 he2 h12 A
   have hrep:∀ g∈I,∃ P0∈A,f P0=g:=fun g hg=>mem_image.mp hg
   let rep:(ℚˣ⧸L154) × (ℚˣ⧸L154)→(RatPoint e1 e2) :=
    fun g=>if hg:g∈I then (hrep g hg).choose else 0
   have hrep_eq:∀ g (hg:g∈I),f (rep g)=g:=fun g hg=>by
    dsimp [rep];rw [dif_pos hg];exact (hrep g hg).choose_spec.2
   have hhalf:∀ P∈A,∃ Q,P-rep (f P)=2•Q:=fun P hP=>by
    have hg:f P∈I:=mem_image_of_mem f hP
    have hf_eq:f (P-rep (f P))=(1,1):=by
     have h1:P=(P-rep (f P))+rep (f P):=by abel
     have h2:=congrArg f h1
     dsimp [f] at h2
     rw [L107 h1q h2q h12q] at h2
     have h3:L156 (↑e1) (↑e2) (rep (f P))=f P:=hrep_eq (f P) hg
     rw [h3] at h2
     have h4:f (P-rep (f P))*f P=1*f P:=by rw [one_mul];exact h2.symm
     exact mul_right_cancel h4
    obtain ⟨Q,hQ⟩:=L0 h1q h2q h12q hf_eq
    exact ⟨Q,by rw [two_nsmul];exact hQ.symm⟩
   let qMap:(RatPoint e1 e2)→(RatPoint e1 e2) :=
    fun P=>if hP:P∈A then (hhalf P hP).choose else 0
   have hqMap:∀ P (hP:P∈A),P=rep (f P)+2•qMap P:=fun P hP=>by
    dsimp [qMap];rw [dif_pos hP]
    have h:=(hhalf P hP).choose_spec
    calc
     P=rep (f P)+(P-rep (f P)):=by abel
     _ = rep (f P)+2•(hhalf P hP).choose:=congrArg (rep (f P)+·) h
   obtain ⟨R',hR'_le,hR'_cov⟩:=ih (A.image qMap)
   let R:=I.biUnion (fun g=>R'.image (fun r'=>rep g+2•r'))
   refine ⟨R,?_,fun P hP=>?_⟩
   ·
    calc R.card ≤ ∑ g∈I,(R'.image (fun r'=>rep g+2•r')).card:=card_biUnion_le
     _ ≤ ∑ _g∈I,R'.card:=sum_le_sum fun _ _=>Finset.card_image_le
     _ = I.card*R'.card:=by simp
     _ ≤ D*D^t:=Nat.mul_le_mul hI_le hR'_le
     _ = D^(t+1):=by rw [pow_succ']
   ·
    obtain ⟨r',hr',W,hW⟩:=hR'_cov (qMap P) (mem_image_of_mem qMap hP)
    refine ⟨rep (f P)+2•r',mem_biUnion.mpr ⟨f P,mem_image_of_mem f hP,mem_image_of_mem _ hr'⟩,W,?_⟩
    conv_lhs=>rw [hqMap P hP]
    rw [hW,nsmul_add,← mul_nsmul,← pow_succ,add_assoc]
 by_contra hno;push Not at hno
 have hind:∀ c:Fin k→Z,c≠0→0 < canH (∑ i,c i•v i):=fun c hc =>
  lt_of_le_of_ne (L138 he1 he2 h12 _) (Ne.symm (hno c hc))
 set Bv:ℝ:=∑ i:Fin k,Real.sqrt (canH (v i))
 have hcanH_comb:∀ (a:Fin k→Z) (L:ℝ),(∀ i,|(a i:ℝ)| ≤ L) →
   canH (∑ i,a i•v i) ≤ (L*Bv)^2:=by
  intro a L ha
  rw [L116 he1 he2 h12]
  have hterm:∀ i j:Fin k,(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j) ≤
    (L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))):=fun i j=>by
   have habs:|L176 (v i) (v j)| ≤ Real.sqrt (canH (v i))*Real.sqrt (canH (v j)):=by
    rw [← Real.sqrt_mul (L138 he1 he2 h12 _),← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (L133 he1 he2 h12 _ _)
   have h1:|(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j)| ≤ (L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))):=by
    rw [abs_mul,abs_mul]
    have hLnn:0 ≤ L:=(abs_nonneg _).trans (ha i)
    have hmul1:|(a i:ℝ)| * |(a j:ℝ)| ≤ L*L:=mul_le_mul (ha i) (ha j) (abs_nonneg _) hLnn
    have hmul2:=mul_le_mul hmul1 habs (abs_nonneg _) (mul_nonneg hLnn hLnn)
    linarith
   exact (le_abs_self _).trans h1
  calc
   ∑ i:Fin k,∑ j:Fin k,(a i:ℝ)*(a j:ℝ)*L176 (v i) (v j)
    ≤ ∑ i:Fin k,∑ j:Fin k,(L*Real.sqrt (canH (v i)))*(L*Real.sqrt (canH (v j))) :=
     sum_le_sum fun i _=>sum_le_sum fun j _=>hterm i j
   _ = (L*Bv)^2:=by
     dsimp [Bv];rw [sq,mul_sum]
     simp only [sum_mul,mul_sum];apply sum_congr rfl;intro i _
     apply sum_congr rfl;intro j _;ring
 set M:ℝ:=max 2 (max (e1.natAbs:ℝ) (e2.natAbs:ℝ))
 set H:ℕ:=Nat.ceil (exp (2*(max 0 (Bv^2)+2*log M+3)))
 set N0:ℕ:=1+2*((2*H+1)*H)
 set t:ℕ:=N0+1
 have h2t_gt:N0 < 2^t:=lt_trans (Nat.lt_succ_self N0) (Nat.lt_two_pow_self)
 let comb:(Fin k→Fin (2^t))→(RatPoint e1 e2):=fun a=>∑ i,((a i:ℕ):Z)•v i
 have hcomb_inj:Injective comb:=by
  intro a b hab
  by_contra hne
  have hdiff_ne:(fun i=>((a i:ℕ):Z)-((b i:ℕ):Z))≠0:=by
   intro h0;apply hne;ext i
   have:=congrFun h0 i;simp at this;omega
  have hsum0:∑ i:Fin k,(((a i:ℕ):Z)-((b i:ℕ):Z))•v i=0:=by
   dsimp [comb] at hab
   rw [sum_congr rfl (fun i _=>sub_zsmul _ _ _),sum_add_distrib,Finset.sum_neg_distrib,hab,add_neg_cancel]
  have hpos:=hind _ hdiff_ne
  rw [hsum0,L162 he1 he2 h12] at hpos;linarith
 set At:=univ.image comb
 have hAt_card:At.card=2^t*D^t:=by
  rw [Finset.card_image_of_injective _ hcomb_inj,card_univ,card_fun,Fintype.card_fin,Fintype.card_fin]
  dsimp [D,k];rw [pow_succ',← pow_mul,mul_comm t d0,pow_mul]
 obtain ⟨R,hR_le,hR_cov⟩:=hcover t At
 have hex_r:∃ r∈R,N0 < (At.filter (fun P=>∃ W,P=r+(2^t)•W)).card:=by
  by_contra hall;push Not at hall
  have hle:At.card ≤ ∑ r∈R,(At.filter (fun P=>∃ W,P=r+(2^t)•W)).card:=by
   calc
    At.card ≤ (R.biUnion (fun r=>At.filter (fun P=>∃ W,P=r+(2^t)•W))).card :=
      card_le_card fun P hP=>by
       obtain ⟨r,hr,W,hW⟩:=hR_cov P hP
       exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hP,W,hW⟩⟩
    _ ≤ _:=card_biUnion_le
  have hle2:At.card ≤ R.card*N0:=by
   calc
    At.card ≤ ∑ _r∈R,N0:=hle.trans (sum_le_sum hall)
    _ = R.card*N0:=by simp
  have hle3:At.card ≤ D^t*N0:=hle2.trans (Nat.mul_le_mul_right N0 hR_le)
  rw [hAt_card,mul_comm (D^t) N0] at hle3
  have hDpos:0 < D^t:=pow_pos (pow_pos (by norm_num) _) _
  have:=Nat.le_of_mul_le_mul_right hle3 hDpos
  omega
 obtain ⟨r0,_,hr0_big⟩:=hex_r
 set C:=At.filter (fun P=>∃ W,P=r0+(2^t)•W)
 obtain ⟨P0,hP0⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le N0) hr0_big)
 obtain ⟨W0,hW0⟩:=(mem_filter.mp hP0).2
 have hQ_ex:∀ P∈C,∃ Q,P-P0=(2^t)•Q:=fun P hP=>by
  obtain ⟨W,hW⟩:=(mem_filter.mp hP).2
  exact ⟨W-W0,by rw [hW,hW0,nsmul_sub];abel⟩
 let qPt:(RatPoint e1 e2)→(RatPoint e1 e2) :=
  fun P=>if hP:P∈C then (hQ_ex P hP).choose else 0
 have hqPt:∀ P (hP:P∈C),P-P0=(2^t)•qPt P:=fun P hP=>by
  dsimp [qPt];rw [dif_pos hP];exact (hQ_ex P hP).choose_spec
 set QS:=C.image qPt
 have hQS_card:QS.card=C.card:=by
  apply card_image_of_injOn
  intro P1 hP1 P2 hP2 hq
  have h1:=hqPt P1 hP1;have h2:=hqPt P2 hP2
  rw [hq] at h1;exact sub_left_inj.mp (h1.trans h2.symm)
 have hQS_bound:∀ Q∈QS,canH Q ≤ Bv^2:=by
  intro Q hQ;obtain ⟨P,hPC,rfl⟩:=mem_image.mp hQ
  obtain ⟨a,_,ha⟩:=mem_image.mp (mem_filter.mp hPC).1
  obtain ⟨b,_,hb⟩:=mem_image.mp (mem_filter.mp hP0).1
  have hdiff:P-P0=∑ i:Fin k,(((a i:ℕ):Z)-((b i:ℕ):Z))•v i:=by
   rw [← ha,← hb];dsimp [comb]
   rw [sum_congr rfl (fun i _=>sub_zsmul _ _ _),sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hcan_le:=hcanH_comb (fun i=>((a i:ℕ):Z)-((b i:ℕ):Z)) (2^t:ℝ) fun i=>by
   have ha':((a i:ℕ):ℝ) < (2^t:ℝ):=by exact_mod_cast (a i).isLt
   have hb':((b i:ℕ):ℝ) < (2^t:ℝ):=by exact_mod_cast (b i).isLt
   have ha0:(0:ℝ) ≤ ((a i:ℕ):ℝ):=Nat.cast_nonneg _
   have hb0:(0:ℝ) ≤ ((b i:ℕ):ℝ):=Nat.cast_nonneg _
   rw [abs_le];push_cast;constructor <;> linarith
  rw [← hdiff,hqPt P hPC,L159 he1 he2 h12] at hcan_le
  have h4t:(0:ℝ) < ((2^t:ℕ):ℝ)^2:=sq_pos_of_pos (cast_pos.mpr (pow_pos (by norm_num) _))
  have h4t_eq:((2^t:ℕ):ℝ)^2=((2^t:ℝ))^2:=by push_cast;rfl
  rw [h4t_eq] at hcan_le
  nlinarith [sq_pos_of_pos (pow_pos (by norm_num:(0:ℝ) < 2) t)]
 have hnorth:=L35 he1 he2 h12 (Bv^2) QS hQS_bound
 dsimp only at hnorth
 change QS.card ≤ N0 at hnorth
 omega
lemma L53 {ι:Type*} [Fintype ι] [DecidableEq ι]
  (β:(ι→R)→(ι→R)→R)
  (hadd:∀ x y z,β (x+y) z=β x z+β y z)
  (hsmul:∀ (a:R) x y,β (a•x) y=a*β x y)
  (hsymm:∀ x y,β x y=β y x)
  (hpsd:∀ x,0 ≤ β x x)
  (J:Finset ι)
  (hpd:∀ c:ι→R,(∀ i∉J,c i=0)→β c c=0→c=0)
  (hmax:∀ i:ι,i∉J→∃ c:ι→R,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0) :
  ∃ L:Fin J.card→((ι→R) →ₗ[R] R),∀ x,β x x=∑ k:Fin J.card,(L k x)^2:=by
 classical
 suffices ∀ (d:ℕ) (β:(ι→R)→(ι→R)→R),
   (∀ x y z,β (x+y) z=β x z+β y z) →
   (∀ (a:R) x y,β (a•x) y=a*β x y) →
   (∀ x y,β x y=β y x)→(∀ x,0 ≤ β x x) →
   ∀ (J:Finset ι),J.card=d →
   (∀ c:ι→R,(∀ i∉J,c i=0)→β c c=0→c=0) →
   (∀ i:ι,i∉J→∃ c:ι→R,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0) →
   ∃ L:Fin d→((ι→R) →ₗ[R] R),∀ x,β x x=∑ k:Fin d,(L k x)^2 by
  exact this J.card β hadd hsmul hsymm hpsd J rfl hpd hmax
 intro d;induction d with
 | zero =>
  intro β hadd hsmul hsymm hpsd J hJc _ hmax
  have hJ0:J=∅:=Finset.card_eq_zero.mp hJc
  have hrad':∀ x y,β x x=0→β x y=0:=fun x y hx=>by
   by_contra hne
   set t:R:=-(β y y+1)/(2*β x y)
   have h0:=hpsd (t•x+y)
   have hadd_r:∀ a b c,β a (b+c)=β a b+β a c:=fun a b c=>by rw [hsymm,hadd,hsymm b a,hsymm c a]
   have hsmul_r:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [hsymm,hsmul,hsymm]
   rw [hadd,hadd_r,hadd_r,hsmul,hsmul_r,hx,hsmul,hsmul_r,hsymm y x] at h0
   have h2:t*(β x y)+t*(β x y)=-(β y y+1):=by dsimp [t];field_simp [hne];ring
   linarith
  have he0:∀ i:ι,β (Pi.single i 1) (Pi.single i 1)=0:=fun i=>by
   obtain ⟨c,hsupp,hci,hbc⟩:=hmax i (by rw [hJ0];exact Finset.notMem_empty i)
   have hceq:c=Pi.single i 1:=by
    ext j;by_cases hij:j=i
    · subst hij;simp [hci]
    · rw [Pi.single_eq_of_ne hij];exact hsupp j (by simp [hJ0,hij])
   rwa [← hceq]
  have hsum_left:∀ (s:Finset ι) (f:ι→(ι→R)) (y:ι→R),β (∑ i∈s,f i) y=∑ i∈s,β (f i) y:=by
   intro s f y;induction s using Finset.induction_on with
   | empty =>
    have h0:β 0 y=0:=by have:=hsmul 0 0 y;simp at this;exact this
    simpa using h0
   | insert a s ha ih=>rw [sum_insert ha,sum_insert ha,hadd,ih]
  refine ⟨Fin.elim0,fun x=>?_⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty]
  have hx_eq:x=∑ i:ι,x i•Pi.single i 1:=by
   ext j;simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs=>arg 1;rw [hx_eq]
  rw [hsum_left];apply Finset.sum_eq_zero;intro i _
  rw [hsmul,hrad' (Pi.single i 1) x (he0 i),mul_zero]
 | succ d ih =>
  intro β hadd hsmul hsymm hpsd J hJc hpd hmax
  obtain ⟨j0,hj0⟩:=card_pos.mp (by omega:0 < J.card)
  set v0:ι→R:=Pi.single j0 1
  have hv0_pos:0 < β v0 v0:=by
   refine lt_of_le_of_ne (hpsd v0) (fun h0=>?_)
   have hv0_eq0:=hpd v0 (fun i hi=>by
    dsimp [v0];rw [Pi.single_eq_of_ne (show i≠j0 from fun h=>by subst h;exact hi hj0)]) h0.symm
   have:=congrFun hv0_eq0 j0;simp [v0] at this
  set r0:R:=Real.sqrt (β v0 v0)
  have hr0_pos:0 < r0:=sqrt_pos.mpr hv0_pos
  have hr0_sq:r0^2=β v0 v0:=sq_sqrt hv0_pos.le
  let f:(ι→R) →ₗ[R] R :=
   {
    toFun:=fun x=>β x v0/r0
    map_add':=fun x y=>by rw [hadd,add_div]
    map_smul':=fun a x=>by simp [hsmul,mul_div_assoc] }
  let β':(ι→R)→(ι→R)→R:=fun x y=>β x y-f x*f y
  have hadd':∀ x y z,β' (x+y) z=β' x z+β' y z:=fun x y z=>by
   dsimp [β'];rw [hadd,map_add];ring
  have hsmul':∀ (a:R) x y,β' (a•x) y=a*β' x y:=fun a x y=>by
   dsimp [β'];rw [hsmul,map_smul];simp;ring
  have hsymm':∀ x y,β' x y=β' y x:=fun x y=>by dsimp [β'];rw [hsymm];ring
  have hβ'_proj:∀ x y,β' x y=β (x-(β x v0/β v0 v0)•v0) (y-(β y v0/β v0 v0)•v0):=fun x y=>by
   have hsub:∀ u w z,β (u-w) z=β u z - β w z:=fun u w z=>by
    rw [sub_eq_add_neg,hadd,show -w=(-1:R)•w by simp,hsmul];ring
   have hsub_r:∀ u w z,β u (w-z)=β u w - β u z:=fun u w z=>by rw [hsymm,hsub,hsymm w u,hsymm z u]
   have hsmul_r:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [hsymm,hsmul,hsymm]
   rw [hsub,hsub_r,hsub_r,hsmul,hsmul_r,hsmul,hsmul_r,hsymm v0 y]
   dsimp [β',f];field_simp [hr0_pos.ne',hv0_pos.ne'];rw [hr0_sq];ring
  have hpsd':∀ x,0 ≤ β' x x:=fun x=>by rw [hβ'_proj];exact hpsd _
  set J':=J.erase j0
  have hJ'c:J'.card=d:=by rw [card_erase_of_mem hj0,hJc];omega
  have hpd':∀ c:ι→R,(∀ i∉J',c i=0)→β' c c=0→c=0:=by
   intro c hsupp h0
   rw [hβ'_proj] at h0
   have hsupp':∀ i∉J,(c-(β c v0/β v0 v0)•v0) i=0:=fun i hi=>by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v0]
    rw [hsupp i (fun h=>hi (Finset.mem_of_mem_erase h)),Pi.single_eq_of_ne (show i≠j0 from fun h=>by subst h;exact hi hj0)];ring
   have heq0:=hpd _ hsupp' h0
   ext i;by_cases hij:i=j0
   · subst hij;exact hsupp i (Finset.notMem_erase i J)
   ·
    have:=congrFun heq0 i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v0,Pi.single_eq_of_ne hij,mul_zero,sub_zero] at this
    exact this
  have hβ'v0:∀ y,β' v0 y=0:=fun y=>by
   dsimp [β',f];rw [hsymm y v0];field_simp [hr0_pos.ne'];rw [hr0_sq];ring
  have hmax':∀ i:ι,i∉J'→∃ c:ι→R,(∀ j∉insert i J',c j=0)∧c i=1∧β' c c=0:=by
   intro i hiJ'
   by_cases hi:i=j0
   ·
    subst hi
    refine ⟨v0,fun j hj=>by dsimp [v0];rw [Pi.single_eq_of_ne (show j≠i from fun h=>by subst h;exact hj (Finset.mem_insert_self _ _))],by simp [v0],hβ'v0 v0⟩
   have hiJ:i∉J:=fun h=>hiJ' (mem_erase.mpr ⟨hi,h⟩)
   obtain ⟨c,hsupp,hci,hbc⟩:=hmax i hiJ
   set c':ι→R:=c-c j0•v0
   have hbc':β' c' c'=0:=by
    have hsub':∀ u w z,β' (u-w) z=β' u z - β' w z:=fun u w z=>by
     rw [sub_eq_add_neg,hadd',show -w=(-1:R)•w by simp,hsmul'];ring
    have h1:β' c' c'=β' c c:=by
     dsimp [c'];rw [hsub',hsmul',hβ'v0,mul_zero,sub_zero,hsymm',hsub',hsmul',hβ'v0,mul_zero,sub_zero,hsymm']
    rw [h1];dsimp [β',f]
    have hradc:β c v0=0:=by
     by_contra hne
     set t:R:=-(β v0 v0+1)/(2*β c v0)
     have h0:=hpsd (t•c+v0)
     have hadd_r:∀ a b e,β a (b+e)=β a b+β a e:=fun a b e=>by rw [hsymm,hadd,hsymm b a,hsymm e a]
     have hsmul_r:∀ (a:R) u w,β u (a•w)=a*β u w:=fun a u w=>by rw [hsymm,hsmul,hsymm]
     rw [hadd,hadd_r,hadd_r,hsmul,hsmul_r,hbc,hsmul,hsmul_r,hsymm v0 c] at h0
     have h2:t*(β c v0)+t*(β c v0)=-(β v0 v0+1):=by dsimp [t];field_simp [hne];ring
     linarith
    rw [hbc,hradc];norm_num
   refine ⟨c',fun j hj=>?_,?_,hbc'⟩
   ·
    simp only [c',Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v0]
    by_cases hjj0:j=j0
    · subst hjj0;simp
    rw [Pi.single_eq_of_ne hjj0,mul_zero,sub_zero]
    exact hsupp j (fun h=>hj (by
     rcases mem_insert.mp h with rfl | hJ
     · exact Finset.mem_insert_self _ _
     · exact Finset.mem_insert_of_mem (mem_erase.mpr ⟨hjj0,hJ⟩)))
   · simp [c',v0,Pi.single_eq_of_ne hi,hci]
  obtain ⟨L',hL'⟩:=ih β' hadd' hsmul' hsymm' hpsd' J' hJ'c hpd' hmax'
  refine ⟨Fin.cons f L',fun x=>?_⟩
  rw [Fin.sum_univ_succ];simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← hL' x];dsimp [β'];ring
lemma L36 {α:Type*} [DecidableEq α] {d:ℕ}
  (T:Finset α) (φ:α→EuclideanSpace ℝ (Fin d)) {R ρ:ℝ}
  (hR:0 ≤ R) (hρ:0 < ρ)
  (hnorm:∀ x∈T,‖φ x‖ ≤ R)
  (hsep:∀ x∈T,∀ y∈T,x≠y→ρ ≤ ‖φ x - φ y‖) :
  (T.card:ℝ) ≤ (1+2*R/ρ)^d:=by
 by_cases hd:d=0
 ·
  subst hd
  have hle1:T.card ≤ 1:=Finset.card_le_one.mpr fun x hx y hy=>by
   by_contra hne
   have h:=hsep x hx y hy hne
   have h0:φ x - φ y=0:=Subsingleton.elim _ _
   rw [h0,norm_zero] at h;linarith
  have:(T.card:ℝ) ≤ 1:=by exact_mod_cast hle1
  simpa using this
 have:Nonempty (Fin d):=⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
 have hdisj:Set.PairwiseDisjoint (T:Set α) (fun x=>Metric.ball (φ x) (ρ/2)):=by
  intro x hx y hy hxy
  rw [onFun,Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball,dist_eq_norm] at hzx hzy
  have htri:‖φ x - φ y‖ ≤ ‖φ x-z‖+‖z - φ y‖:=by
   simpa [sub_add_sub_cancel] using norm_add_le (φ x-z) (z - φ y)
  rw [norm_sub_rev (φ x) z] at htri
  have hs:=hsep x hx y hy hxy
  linarith
 have hsub:(⋃ x∈T,Metric.ball (φ x) (ρ/2))⊆Metric.ball (0:EuclideanSpace ℝ (Fin d)) (R+ρ/2):=by
  intro z hz;obtain ⟨x,hx,hzx⟩:=Set.mem_iUnion₂.mp hz
  rw [Metric.mem_ball,dist_zero_right]
  rw [Metric.mem_ball,dist_eq_norm] at hzx
  have htri:‖z‖ ≤ ‖z - φ x‖+‖φ x‖:=by simpa [sub_add_cancel] using norm_add_le (z - φ x) (φ x)
  linarith [hnorm x hx]
 have hmeas_le:∑ x∈T,MeasureTheory.volume (Metric.ball (φ x) (ρ/2)) ≤
   MeasureTheory.volume (Metric.ball (0:EuclideanSpace ℝ (Fin d)) (R+ρ/2)):=by
  rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _=>Metric.isOpen_ball.measurableSet)]
  exact MeasureTheory.measure_mono hsub
 simp only [EuclideanSpace.volume_ball,Fintype.card_fin,sum_const,nsmul_eq_mul] at hmeas_le
 set c_d:ℝ:=√Real.pi^d/Real.Gamma ((d:ℝ)/2+1)
 have hcd_pos:0 < c_d:=div_pos (pow_pos (sqrt_pos.mpr Real.pi_pos) d)
  (Real.Gamma_pos_of_pos (by positivity))
 have h1:(T.card:ℝ)*(ρ/2)^d*c_d ≤ (R+ρ/2)^d*c_d:=by
  have hL:(T.card:ENNReal)*(ENNReal.ofReal (ρ/2)^d*ENNReal.ofReal c_d) =
    ENNReal.ofReal ((T.card:ℝ)*(ρ/2)^d*c_d):=by
   rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
     ← ENNReal.ofReal_mul (by positivity)];ring_nf
  have hR':ENNReal.ofReal (R+ρ/2)^d*ENNReal.ofReal c_d=ENNReal.ofReal ((R+ρ/2)^d*c_d):=by
   rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  rw [hL,hR'] at hmeas_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_le
 have h2:(T.card:ℝ)*(ρ/2)^d ≤ (R+ρ/2)^d:=le_of_mul_le_mul_right h1 hcd_pos
 have h3:(T.card:ℝ) ≤ ((R+ρ/2)/(ρ/2))^d:=by
  rw [div_pow,le_div_iff₀ (pow_pos (by positivity) d)];exact h2
 rwa [show (R+ρ/2)/(ρ/2)=1+2*R/ρ by field_simp [hρ.ne'];ring] at h3
theorem L81 {e1 e2:Z}
  (he1:e1≠0) (he2:e2≠0) (he12:e1≠e2)
  (hsqf:∀ q:ℕ,q.Prime→¬ ((q:Z)^2∣e1∧(q:Z)^2∣e2))
  {R_sq:ℝ} (hR_sq:0 ≤ R_sq)
  (S:Finset (RatPoint e1 e2)) (hS:∀ P∈S,canH P ≤ R_sq) :
  let S_bad:=(L163 e1 e2).natAbs.primeFactors
  let D_log:=log ((L163 e1 e2).natAbs:ℝ)
  let N_log:=∑ p∈S_bad,log (p:ℝ)
  let σ:=max (1:ℝ) (D_log/N_log)
  let h_min:=D_log/(40000000*σ^6)
  (S.card:ℝ) ≤ 252*σ^2*(1+2*Real.sqrt (R_sq/h_min))^(2*S_bad.card+2):=by
 classical
 intro S_bad D_log N_log σ h_min
 obtain ⟨hD_pos,hN_pos,_⟩:=L48 he1 he2 he12 hsqf
 have hσ_pos:0 < σ:=lt_of_lt_of_le zero_lt_one maxLeft
 have hhmin_pos:0 < h_min:=div_pos hD_pos (by positivity)
 let eqv (P Q:(RatPoint e1 e2)):Prop:=canH (P-Q)=0
 have heqv_trans:∀ P Q R,eqv P Q→eqv Q R→eqv P R:=fun P Q R h1 h2=>by
  have hpar:=L73 he1 he2 he12 (P-Q) (Q-R)
  have hnn:=L138 he1 he2 he12 ((P-Q)-(Q-R))
  have hnn2:=L138 he1 he2 he12 (P-R)
  have hsum:(P-Q)+(Q-R)=P-R:=by abel
  rw [hsum,h1,h2] at hpar;dsimp [eqv];linarith
 have heqv_symm:∀ P Q,eqv P Q→eqv Q P:=fun P Q h=>by
  dsimp [eqv];rw [show Q-P=-(P-Q) by abel,L167 he1 he2 he12];exact h
 let cls (P:(RatPoint e1 e2)):Finset (RatPoint e1 e2) :=
  S.filter (fun Q=>eqv P Q)
 let Cs:=S.image cls
 have hC_card:∀ C∈Cs,(C.card:ℝ) ≤ 252*σ^2:=by
  intro C hC;obtain ⟨P0,_,rfl⟩:=mem_image.mp hC
  let shiftC:=(cls P0).image (fun Q=>P0-Q)
  have hsc:shiftC.card=(cls P0).card :=
   card_image_of_injOn fun Q1 _ Q2 _ h=>sub_right_inj.mp h
  rw [← hsc]
  exact L85 he1 he2 he12 hsqf shiftC fun R hR=>by
   obtain ⟨Q,hQ,rfl⟩:=mem_image.mp hR;exact (mem_filter.mp hQ).2
 have hS_cov:(S.card:ℝ) ≤ 252*σ^2*(Cs.card:ℝ):=by
  have hle:S.card ≤ ∑ C∈Cs,C.card:=by
   calc
    S.card ≤ (Cs.biUnion id).card:=card_le_card fun P hP =>
       mem_biUnion.mpr ⟨cls P,mem_image_of_mem cls hP,
        mem_filter.mpr ⟨hP,by dsimp [eqv];rw [sub_self,L162 he1 he2 he12]⟩⟩
    _ ≤ _:=card_biUnion_le
  calc
   (S.card:ℝ) ≤ ∑ C∈Cs,(C.card:ℝ):=by exact_mod_cast hle
   _ ≤ ∑ _C∈Cs,(252*σ^2):=sum_le_sum hC_card
   _ = 252*σ^2*(Cs.card:ℝ):=by simp [mul_comm]
 have hC_ne:∀ C∈Cs,C.Nonempty:=fun C hC=>by
  obtain ⟨P,hP,rfl⟩:=mem_image.mp hC
  exact ⟨P,mem_filter.mpr ⟨hP,by dsimp [eqv];rw [sub_self,L162 he1 he2 he12]⟩⟩
 let pick:Finset (RatPoint e1 e2)→(RatPoint e1 e2) :=
  fun C=>if hC:C∈Cs then (hC_ne C hC).choose else 0
 have hpick_mem:∀ C (hC:C∈Cs),pick C∈C:=fun C hC=>by dsimp [pick];rw [dif_pos hC];exact (hC_ne C hC).choose_spec
 have hpick_S:∀ C (hC:C∈Cs),pick C∈S:=fun C hC=>by
  obtain ⟨P0,_,rfl⟩:=mem_image.mp hC
  exact (mem_filter.mp (hpick_mem _ hC)).1
 have hpick_sep:∀ C1 (hC1:C1∈Cs),∀ C2 (hC2:C2∈Cs),C1≠C2→h_min ≤ canH (pick C1-pick C2):=by
  intro C1 hC1 C2 hC2 hne
  apply L118 he1 he2 he12 hsqf
  refine lt_of_le_of_ne (L138 he1 he2 he12 _) (fun h0=>hne ?_)
  obtain ⟨P1,_,rfl⟩:=mem_image.mp hC1
  obtain ⟨P2,_,rfl⟩:=mem_image.mp hC2
  have h1:=(mem_filter.mp (hpick_mem _ hC1)).2
  have h2:=(mem_filter.mp (hpick_mem _ hC2)).2
  have h12:eqv P1 P2:=heqv_trans P1 (pick (cls P1)) P2 h1 (heqv_trans _ (pick (cls P2)) P2 h0.symm (heqv_symm _ _ h2))
  ext Q;simp only [cls,mem_filter,and_congr_right_iff];intro _
  exact ⟨fun h=>heqv_trans P2 P1 Q (heqv_symm _ _ h12) h,fun h=>heqv_trans P1 P2 Q h12 h⟩
 let ι:=↥Cs
 let β:(ι→ℝ)→(ι→ℝ)→ℝ:=fun x y=>∑ i:ι,∑ j:ι,x i*y j*L176 (pick i.1) (pick j.1)
 have hβ_add:∀ x y z,β (x+y) z=β x z+β y z:=fun x y z=>by
  dsimp [β];simp only [add_mul,sum_add_distrib]
 have hβ_smul:∀ (a:ℝ) x y,β (a•x) y=a*β x y:=fun a x y=>by
  dsimp [β];rw [mul_sum];apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _;ring
 have hβ_symm:∀ x y,β x y=β y x:=fun x y=>by
  dsimp [β];rw [sum_comm];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;rw [L140];ring
 have hβ_psd:∀ x,0 ≤ β x x:=fun x=>by
  have hrat:∀ q:ι→ℚ,0 ≤ β (fun i=>(q i:ℝ)) (fun i=>(q i:ℝ)):=fun q=>by
   set Dq:ℕ:=∏ i:ι,(q i).den
   have hDq_pos:0 < Dq:=Finset.prod_pos fun i _=>(q i).den_pos
   let a:ι→Z:=fun i=>(q i).num*((Dq/(q i).den:ℕ):Z)
   have ha_eq:∀ i:ι,(a i:ℝ)=(Dq:ℝ)*(q i:ℝ):=fun i=>by
    have hdvd:(q i).den∣Dq:=Finset.dvd_prod_of_mem _ (mem_univ i)
    have hq':(q i:ℝ)=((q i).num:ℝ)/((q i).den:ℝ):=by exact_mod_cast (num_div_den (q i)).symm
    have hz:a i*((q i).den:Z)=(Dq:Z)*(q i).num:=by
     dsimp [a];rw [mul_assoc,Int.ediv_mul_cancel (natCast_dvd_natCast.mpr hdvd)];ring
    have hr:(a i:ℝ)*((q i).den:ℝ)=(Dq:ℝ)*((q i).num:ℝ):=by exact_mod_cast hz
    rw [hq']
    have hdne:((q i).den:ℝ)≠0:=ncnz (q i).den_pos.ne'
    field_simp [hdne];linarith only [hr]
   have hnn:=L138 he1 he2 he12 (∑ i:ι,a i•pick i.1)
   rw [L116 he1 he2 he12] at hnn
   have hscale:∑ i:ι,∑ j:ι,(a i:ℝ)*(a j:ℝ)*L176 (pick i.1) (pick j.1) =
     (Dq:ℝ)^2*β (fun i=>(q i:ℝ)) (fun i=>(q i:ℝ)):=by
    dsimp [β];rw [mul_sum];apply sum_congr rfl;intro i _
    rw [mul_sum];apply sum_congr rfl;intro j _;rw [ha_eq i,ha_eq j];ring
   rw [hscale] at hnn
   exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos (cast_pos.mpr hDq_pos))
  by_contra hlt;push Not at hlt
  have hcont:Continuous (fun y:ι→ℝ=>β y y):=by
   dsimp [β];fun_prop
  obtain ⟨ε,hε,hball⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (-β x x/2) (by linarith)
  have hq_ex:∀ i:ι,∃ q:ℚ,|(q:ℝ)-x i| < ε:=fun i=>by
   obtain ⟨q,h1,h2⟩:=exists_rat_btwn (show x i - ε < x i+ε by linarith)
   exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  let q:ι→ℚ:=fun i=>(hq_ex i).choose
  have hdist:dist (fun i=>(q i:ℝ)) x < ε:=by
   rw [dist_pi_lt_iff hε];intro i;rw [dist_eq];exact (hq_ex i).choose_spec
  have hval:=hball hdist;rw [dist_eq,abs_lt] at hval
  linarith [hrat q]
 let isPD (J:Finset ι):Prop:=∀ c:ι→ℝ,(∀ i∉J,c i=0)→β c c=0→c=0
 have hPD_empty:isPD ∅:=fun c hsupp _=>funext fun i=>hsupp i (Finset.notMem_empty i)
 let PDs:=univ.filter isPD
 have hPDs_ne:PDs.Nonempty:=⟨∅,mem_filter.mpr ⟨mem_univ _,hPD_empty⟩⟩
 obtain ⟨J,hJPDs,hJmax⟩:=Finset.exists_max_image PDs Finset.card hPDs_ne
 have hJpd:isPD J:=(mem_filter.mp hJPDs).2
 have hJmax':∀ i:ι,i∉J→∃ c:ι→ℝ,(∀ j∉insert i J,c j=0)∧c i=1∧β c c=0:=by
  intro i hi
  have hnotPD:¬ isPD (insert i J):=fun hpd'=>by
   have hle:=hJmax (insert i J) (mem_filter.mpr ⟨mem_univ _,hpd'⟩)
   rw [Finset.card_insert_of_notMem hi] at hle;omega
  dsimp [isPD] at hnotPD;push Not at hnotPD
  obtain ⟨c,hsupp,hbc,hcne⟩:=hnotPD
  have hci:c i≠0:=fun h0=>hcne (hJpd c (fun j hj=>by
   by_cases hji:j=i
   · exact hji ▸ h0
   · exact hsupp j (by simp [hji,hj])) hbc)
  refine ⟨(c i)⁻¹•c,fun j hj=>by simp [hsupp j hj],by simp [hci],?_⟩
  rw [hβ_smul,hβ_symm,hβ_smul,hbc,mul_zero,mul_zero]
 have hJ_le:J.card ≤ 2*S_bad.card+2:=by
  have hM_sub:(e1*e2*(e1-e2)).natAbs.primeFactors⊆S_bad:=by
   intro p hp
   have hD_ne:(L163 e1 e2).natAbs≠0:=by
    rw [natAbs_ne_zero];dsimp [L163]
    exact mnz (mnz (mnz (by norm_num) (pnz 2 he1)) (pnz 2 he2))
     (pnz 2 (snz he12))
   have hD:(L163 e1 e2).natAbs=(e1*e2*(e1-e2)).natAbs*(16*(e1*e2*(e1-e2)).natAbs):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   exact mem_primeFactors.mpr ⟨pmn hp,
    by rw [hD];exact dvd_mul_l (Nat.dvd_of_mem_primeFactors hp) _,hD_ne⟩
  have hM_le:(e1*e2*(e1-e2)).natAbs.primeFactors.card ≤ S_bad.card:=card_le_card hM_sub
  set k:=2*((e1*e2*(e1-e2)).natAbs.primeFactors.card+1)+1
  by_contra hgt;push Not at hgt
  have hk_le:k ≤ J.card:=by omega
  let eJ:Fin J.card≃↥J:=(Fintype.equivFinOfCardEq (card_coe J)).symm
  let emb:Fin k→Fin J.card:=fun m=>⟨m.val,lt_of_lt_of_le m.isLt hk_le⟩
  have hemb_inj:Injective emb:=fun a b h=>Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let v:Fin k→(RatPoint e1 e2):=fun m=>pick (eJ (emb m)).1.1
  obtain ⟨c,hcne,hcan0⟩:=L20 he1 he2 he12 v
  let c':ι→ℝ:=fun i =>
   if hi:i∈J then
    let idx:=(eJ.symm ⟨i,hi⟩).val
    if hlt:idx < k then (c ⟨idx,hlt⟩:ℝ) else 0
   else 0
  have hsum1:∀ y:ι→ℝ,∑ i:ι,c' i*y i=∑ m:Fin k,(c m:ℝ)*y (eJ (emb m)).1:=by
   intro y
   calc
    ∑ i:ι,c' i*y i=∑ i∈J,c' i*y i:=by
       symm;apply sum_subset (subset_univ _)
       intro i _ hi;dsimp [c'];rw [dif_neg hi,zero_mul]
    _ = ∑ i:↥J,c' i.1*y i.1:=(Finset.sum_coe_sort J (fun i=>c' i*y i)).symm
    _ = ∑ n:Fin J.card,c' (eJ n).1*y (eJ n).1:=(Equiv.sum_comp eJ _).symm
    _ = ∑ n∈univ.image emb,c' (eJ n).1*y (eJ n).1:=by
       symm;apply sum_subset (subset_univ _)
       intro n _ hn;dsimp [c'];rw [dif_pos (eJ n).2,Equiv.symm_apply_apply]
       have hge:¬ n.val < k:=fun hlt=>hn (mem_image.mpr ⟨⟨n.val,hlt⟩,mem_univ _,Fin.ext rfl⟩)
       rw [dif_neg hge,zero_mul]
    _ = ∑ m:Fin k,c' (eJ (emb m)).1*y (eJ (emb m)).1:=Finset.sum_image (fun a _ b _ h=>hemb_inj h)
    _ = ∑ m:Fin k,(c m:ℝ)*y (eJ (emb m)).1:=by
       apply sum_congr rfl;intro m _
       dsimp [c'];rw [dif_pos (eJ (emb m)).2,Equiv.symm_apply_apply,dif_pos m.isLt]
  have hβ0:β c' c'=0:=by
   rw [L116 he1 he2 he12] at hcan0
   rw [← hcan0];dsimp [β]
   have h1:∀ i:ι,∑ j:ι,c' i*c' j*L176 (pick i.1) (pick j.1) =
     c' i*∑ j:ι,c' j*L176 (pick i.1) (pick j.1):=fun i=>by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
   simp only [h1]
   rw [hsum1]
   apply sum_congr rfl;intro m _
   rw [hsum1,mul_sum]
   apply sum_congr rfl;intro n _;dsimp [v];ring
  have hc'0:=hJpd c' (fun i hi=>by dsimp [c'];rw [dif_neg hi]) hβ0
  apply hcne;ext m
  have h1:=congrFun hc'0 (eJ (emb m)).1
  dsimp [c'] at h1
  rw [dif_pos (eJ (emb m)).2,Equiv.symm_apply_apply,dif_pos m.isLt] at h1
  exact_mod_cast h1
 obtain ⟨L,hL⟩:=L53 β hβ_add hβ_smul hβ_symm hβ_psd J hJpd hJmax'
 let φ:ι→EuclideanSpace ℝ (Fin J.card):=fun i =>
  (EuclideanSpace.equiv (Fin J.card) ℝ).symm (fun k=>L k (Pi.single i 1))
 have hnorm_sq:∀ x:ι→ℝ,‖(EuclideanSpace.equiv (Fin J.card) ℝ).symm (fun k=>L k x)‖^2=β x x:=fun x=>by
  rw [EuclideanSpace.norm_eq,sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _),hL x]
  apply sum_congr rfl;intro k _;simp [norm_eq_abs,sq_abs]
 have hβ_single:∀ i:ι,β (Pi.single i 1) (Pi.single i 1)=canH (pick i.1):=fun i=>by
  dsimp [β]
  rw [sum_eq_single i (fun j _ hj=>by simp [Pi.single_eq_of_ne hj]) (fun h=>(h (mem_univ i)).elim)]
  rw [sum_eq_single i (fun j _ hj=>by simp [Pi.single_eq_of_ne hj]) (fun h=>(h (mem_univ i)).elim)]
  simp [L144 he1 he2 he12]
 have hβ_diff:∀ i j:ι,β (Pi.single i 1-Pi.single j 1) (Pi.single i 1-Pi.single j 1)=canH (pick i.1-pick j.1):=fun i j=>by
  have hsub:∀ u w z,β (u-w) z=β u z - β w z:=fun u w z=>by
   rw [sub_eq_add_neg,hβ_add,show -w=(-1:ℝ)•w by simp,hβ_smul];ring
  have hsub_r:∀ u w z,β u (w-z)=β u w - β u z:=fun u w z=>by rw [hβ_symm,hsub,hβ_symm w u,hβ_symm z u]
  rw [hsub,hsub_r,hsub_r]
  have hcross:β (Pi.single i 1) (Pi.single j 1)=L176 (pick i.1) (pick j.1):=by
   dsimp [β]
   rw [sum_eq_single i (fun k _ hk=>by simp [Pi.single_eq_of_ne hk]) (fun h=>(h (mem_univ i)).elim)]
   rw [sum_eq_single j (fun k _ hk=>by simp [Pi.single_eq_of_ne hk]) (fun h=>(h (mem_univ j)).elim)]
   simp
  rw [hβ_single i,hβ_single j,hcross,hβ_symm (Pi.single j 1),hcross]
  have hpar:=L73 he1 he2 he12 (pick i.1) (pick j.1)
  dsimp [L176];linarith
 have hnorm_le:∀ i∈(univ:Finset ι),‖φ i‖ ≤ Real.sqrt R_sq:=fun i _=>by
  have hsq:‖φ i‖^2 ≤ R_sq:=by rw [hnorm_sq,hβ_single i];exact hS _ (hpick_S i.1 i.2)
  calc
   ‖φ i‖=Real.sqrt (‖φ i‖^2):=(sqrt_sq (norm_nonneg _)).symm
   _ ≤ Real.sqrt R_sq:=sqrt_le_sqrt hsq
 have hsep:∀ i∈(univ:Finset ι),∀ j∈(univ:Finset ι),i≠j→Real.sqrt h_min ≤ ‖φ i - φ j‖:=fun i _ j _ hij=>by
  have hsub_φ:φ i - φ j=(EuclideanSpace.equiv (Fin J.card) ℝ).symm (fun k=>L k (Pi.single i 1-Pi.single j 1)):=by
   ext k;simp [φ,map_sub]
  have hsq:h_min ≤ ‖φ i - φ j‖^2:=by
   rw [hsub_φ,hnorm_sq,hβ_diff i j]
   exact hpick_sep i.1 i.2 j.1 j.2 (fun h=>hij (Subtype.ext h))
  calc
   Real.sqrt h_min ≤ Real.sqrt (‖φ i - φ j‖^2):=sqrt_le_sqrt hsq
   _ = ‖φ i - φ j‖:=sqrt_sq (norm_nonneg _)
 have hpack:=L36 (univ:Finset ι) φ (sqrt_nonneg R_sq) (sqrt_pos.mpr hhmin_pos) hnorm_le hsep
 have hcard_eq:((univ:Finset ι).card:ℝ)=(Cs.card:ℝ):=by simp [ι]
 rw [hcard_eq,mul_div_assoc,← Real.sqrt_div hR_sq] at hpack
 have hbase_ge1:(1:ℝ) ≤ 1+2*Real.sqrt (R_sq/h_min):=by linarith [sqrt_nonneg (R_sq/h_min)]
 have hpow_le:(1+2*Real.sqrt (R_sq/h_min))^J.card ≤ (1+2*Real.sqrt (R_sq/h_min))^(2*S_bad.card+2) :=
  pow_le_pow_right₀ hbase_ge1 hJ_le
 exact hS_cov.trans (mll (hpack.trans hpow_le) (by positivity))
lemma L46 (S:Finset ℕ) (h1:∀ p∈S,1 ≤ p) (h4:4 ≤ S.card) :
  ((S.card:R)/2)*log ((S.card:R)/2) ≤ ∑ p∈S,log (p:R):=by
 set k:=S.card/2
 set S_lo:=S.filter (· ≤ k)
 set S_hi:=S.filter (fun p=>k < p)
 have hlo_sub:S_lo⊆Icc 1 k:=fun p hp =>
  mem_Icc.mpr ⟨h1 p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
 have hlo_le:S_lo.card ≤ k:=(card_le_card hlo_sub).trans (by rw [Nat.card_Icc];omega)
 have hsum_card:S_lo.card+S_hi.card=S.card:=by
  simpa [S_lo,S_hi,not_le] using Finset.card_filter_add_card_filter_not (s:=S) (p:=(· ≤ k))
 have hhi_ge:(S.card:R)/2 ≤ (S_hi.card:R):=by
  have:S.card ≤ 2*S_hi.card:=by omega
  have h2:(S.card:R) ≤ 2*(S_hi.card:R):=by exact_mod_cast this
  linarith
 have hlog_nn:0 ≤ log ((S.card:R)/2):=log_nonneg (by
  have:(4:R) ≤ (S.card:R):=by exact_mod_cast h4
  linarith)
 calc
  ((S.card:R)/2)*log ((S.card:R)/2)
   ≤ (S_hi.card:R)*log ((S.card:R)/2):=mlr hhi_ge hlog_nn
  _ = ∑ _p∈S_hi,log ((S.card:R)/2):=by simp
  _ ≤ ∑ p∈S_hi,log (p:R):=sum_le_sum fun p hp=>by
    apply log_le_log (by have:(4:R) ≤ (S.card:R):=(by exact_mod_cast h4);linarith)
    have hgt:k < p:=(mem_filter.mp hp).2
    have h2p:S.card ≤ 2*p:=by omega
    have h2p':(S.card:R) ≤ 2*(p:R):=by exact_mod_cast h2p
    linarith
  _ ≤ ∑ p∈S,log (p:R):=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
    log_nonneg (by exact_mod_cast h1 p hp)
lemma L30 (η:R) (hη:0 < η) :
  ∃ X0:ℕ,25 ≤ X0∧∀ X:ℕ,X0 ≤ X →
   ∀ (s:ℕ) (D_log N_log:R),
    1 ≤ s→log 2 ≤ N_log →
    (4 ≤ s→((s:R)/2)*log ((s:R)/2) ≤ N_log) →
    N_log ≤ D_log→2 ≤ D_log→D_log ≤ 52*log (X:R) →
    let σ:=max (1:R) (D_log/N_log)
    let h_min:=D_log/(40000000*σ^6)
    252*σ^2*(1+2*Real.sqrt (22*log (X:R)/h_min))^(2*s+2) ≤ (X:R)^η:=by
 set δ:R:=min 1 (η/100)
 have hδ_pos:0 < δ:=lt_min zero_lt_one (by positivity)
 have hδ_le1:δ ≤ 1:=minLeft
 have hδ_leη:δ ≤ η/100:=minRight
 set Cδ:R:=1+2*Real.sqrt (880000000*(8/δ)*(416/δ)^6)
 have hCδ_ge1:1 ≤ Cδ:=by dsimp [Cδ];linarith [sqrt_nonneg (880000000*(8/δ)*(416/δ)^6)]
 have hlogCδ_nn:0 ≤ log Cδ:=log_nonneg hCδ_ge1
 set U0:R:=max 20 (max (100/η) (32/δ))
 have hU0_ge20:20 ≤ U0:=maxLeft
 set A0:R:=max (U0^4) (exp (3000*log Cδ/η))
 set X0:ℕ:=max 25 (Nat.ceil (exp A0)+1)
 refine ⟨X0,maxLeft,fun X hX s D_log N_log hs hNlog2 hprim hND hD2 hD52=>?_⟩
 intro σ h_min
 set A:R:=log (X:R)
 have hX_pos:(0:R) < (X:R):=cast_pos.mpr (by omega)
 have hX_ge_exp:exp A0 ≤ (X:R):=by
  have h1:exp A0 ≤ (Nat.ceil (exp A0):R):=Nat.le_ceil _
  have h2:(Nat.ceil (exp A0):R) ≤ (X:R):=by exact_mod_cast (by omega:Nat.ceil (exp A0) ≤ X)
  linarith
 have hA_ge:A0 ≤ A:=by
  rw [show A0=log (exp A0) from (log_exp A0).symm]
  exact log_le_log (exp_pos A0) hX_ge_exp
 have hA_ge_U4:U0^4 ≤ A:=maxLeft.trans hA_ge
 have hA_ge_160000:160000 ≤ A:=by
  have h2:(400:R) ≤ U0^2:=by nlinarith
  have h4:(160000:R) ≤ U0^4:=by nlinarith
  linarith
 have hA_ge_1000:1000 ≤ A:=by linarith
 set u:R:=Real.sqrt (Real.sqrt A)
 have hu_pos:0 < u:=sqrt_pos.mpr (sqrt_pos.mpr (by linarith))
 have hu4:u^4=A:=by
  have h1:u^2=Real.sqrt A:=sq_sqrt (sqrt_nonneg A)
  calc
   u^4=(u^2)^2:=by ring
   _ = Real.sqrt A^2:=by rw [h1]
   _ = A:=sq_sqrt (by linarith)
 have hu_ge_U0:U0 ≤ u:=by
  by_contra hlt;push Not at hlt
  have h4:u^4 < U0^4:=pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
  linarith
 have hu_ge10:10 ≤ u:=by linarith
 have hu_ge_η:100/η ≤ u:=(le_trans maxLeft maxRight).trans hu_ge_U0
 have hu_ge_δ:32/δ ≤ u:=(le_trans maxRight maxRight).trans hu_ge_U0
 have hlogA_eq:log A=4*log u:=by rw [← hu4,log_pow];ring
 have hlogA_pos:0 < log A:=log_pos (by linarith)
 have hlogA_le:log A ≤ 4*u:=by
  rw [hlogA_eq];linarith [Real.log_le_sub_one_of_pos hu_pos]
 have hσ_ge1:1 ≤ σ:=maxLeft
 have hσ_pos:0 < σ:=by linarith
 have hhmin_pos:0 < h_min:=div_pos (by linarith) (by positivity)
 have hbase_ge1:1 ≤ 1+2*Real.sqrt (22*A/h_min):=by linarith [sqrt_nonneg (22*A/h_min)]
 have hσ_le_100A:σ ≤ 100*A:=by
  apply max_le (by linarith only [hA_ge_1000])
  rw [div_le_iff₀ (lt_of_lt_of_le (log_pos (by norm_num:(1:R) < 2)) hNlog2)]
  have hlog2_ge:(52/100:R) ≤ log 2:=by linarith only [Real.log_two_gt_d9]
  nlinarith only [hD52,hNlog2,hlog2_ge,hA_ge_1000]
 have hlog_pref:log (252*σ^2) ≤ (η/3)*A:=by
  have h1:252*σ^2 ≤ A^4:=by
   have h1a:252*σ^2 ≤ 2520000*A^2:=by
    have hsq:σ^2 ≤ (100*A)^2:=pow_le_pow_left₀ hσ_pos.le hσ_le_100A 2
    have hr:(100*A)^2=10000*A^2:=by ring
    linarith only [hsq,hr]
   have hA2:(2520000:R) ≤ A^2:=by nlinarith only [hA_ge_160000]
   have h1b:2520000*A^2 ≤ A^4:=by
    rw [show A^4=A^2*A^2 by ring]
    exact mlr hA2 (sq_nonneg A)
   exact h1a.trans h1b
  have h2:log (252*σ^2) ≤ 4*log A:=by
   calc
    log (252*σ^2) ≤ log (A^4):=log_le_log (mul_pos (by norm_num) (sq_pos_of_pos hσ_pos)) h1
    _ = 4*log A:=by rw [log_pow];ring
  have h3:16*u ≤ (η/3)*A:=by
   rw [← hu4]
   have hηu:100 ≤ u*η:=(div_le_iff₀ hη).mp hu_ge_η
   have hu2:100 ≤ u^2:=by nlinarith only [hu_ge10]
   have hu3:1000 ≤ u^3:=by nlinarith only [hu_ge10,hu2]
   have h1':100*u^3 ≤ (u*η)*u^3:=mlr hηu (pow_nonneg hu_pos.le 3)
   have h2':16*u ≤ 100/3*u^3:=by nlinarith only [hu_ge10,hu2,hu3]
   have hr:(u*η)*u^3/3=(η/3)*u^4:=by ring
   linarith only [h1',h2',hr]
  linarith only [h2,hlogA_le,h3]
 have hlog_exp:(4*(s:R))*log (1+2*Real.sqrt (22*A/h_min)) ≤ (2*η/3)*A:=by
  by_cases hs_small:(s:R) ≤ δ*A/log A
  ·
   have hbase_le:1+2*Real.sqrt (22*A/h_min) ≤ A^8:=by
    have hrad:22*A/h_min ≤ 440000000*A*σ^6:=by
     dsimp [h_min]
     rw [div_div_eq_mul_div,div_le_iff₀ (by linarith only [hD2]:(0:R) < D_log)]
     calc
      22*A*(40000000*σ^6)=440000000*A*σ^6*2:=by ring
      _ ≤ 440000000*A*σ^6*D_log :=
       mll hD2 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hA_ge_1000])) (pow_nonneg hσ_pos.le 6))
    have hsq:Real.sqrt (22*A/h_min) ≤ 21000*A*σ^3:=by
     calc
      Real.sqrt (22*A/h_min) ≤ Real.sqrt (440000000*A*σ^6):=sqrt_le_sqrt hrad
      _ ≤ Real.sqrt ((21000*A*σ^3)^2):=sqrt_le_sqrt (by
        calc
         440000000*A*σ^6 ≤ 441000000*A^2*σ^6 :=
           mlr (by nlinarith only [hA_ge_1000]) (pow_nonneg hσ_pos.le 6)
         _ = (21000*A*σ^3)^2:=by ring)
      _ = 21000*A*σ^3 :=
       sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hA_ge_1000])) (pow_nonneg hσ_pos.le 3))
    have hlin:1+2*Real.sqrt (22*A/h_min) ≤ 50000*A*σ^3:=by
     have hσ3_ge1:(1:R) ≤ σ^3:=one_le_pow₀ hσ_ge1
     have h1':1 ≤ A*σ^3:=by nlinarith only [hA_ge_1000,hσ3_ge1]
     linarith only [hsq,h1']
    have hσ3:σ^3 ≤ (100*A)^3:=pow_le_pow_left₀ hσ_pos.le hσ_le_100A 3
    have hA2:(160000:R)^2 ≤ A^2:=pow_le_pow_left₀ (by norm_num) hA_ge_160000 2
    have hA4:(50000*100^3:R) ≤ A^4:=by nlinarith only [hA2]
    have h1:50000*A*σ^3 ≤ 50000*100^3*A^4:=by
     have hmul:=mll hσ3 (mul_nonneg (by norm_num) (by linarith only [hA_ge_1000]):(0:R) ≤ 50000*A)
     have hr:50000*A*(100*A)^3=50000*100^3*A^4:=by ring
     linarith only [hmul,hr]
    have h2:50000*100^3*A^4 ≤ A^8:=by
     rw [show A^8=A^4*A^4 by ring]
     exact mlr hA4 (pow_nonneg (by linarith only [hA_ge_1000]) 4)
    linarith only [hlin,h1,h2]
   have hlog_base:log (1+2*Real.sqrt (22*A/h_min)) ≤ 8*log A:=by
    calc
     log (1+2*Real.sqrt (22*A/h_min)) ≤ log (A^8):=log_le_log (by linarith only [hbase_ge1]) hbase_le
     _ = 8*log A:=by rw [log_pow];ring
   calc
    (4*(s:R))*log (1+2*Real.sqrt (22*A/h_min))
     ≤ (4*(δ*A/log A))*(8*log A) :=
      mul_le_mul (by linarith only [hs_small]) hlog_base (log_nonneg hbase_ge1)
       (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hδ_pos.le (by linarith only [hA_ge_1000])) hlogA_pos.le))
    _ = 32*δ*A:=by field_simp [hlogA_pos.ne'];ring
    _ ≤ (2*η/3)*A:=by nlinarith only [hδ_leη,hη,hA_ge_1000]
  push Not at hs_small
  have hδu:32 ≤ u*δ:=(div_le_iff₀ hδ_pos).mp hu_ge_δ
  have hs_half_ge_u:u ≤ (s:R)/2:=by
   have h1:δ*A/(4*u) ≤ δ*A/log A :=
    div_le_div_of_nonneg_left (mul_nonneg hδ_pos.le (by linarith only [hA_ge_1000])) hlogA_pos hlogA_le
   have h2:2*u ≤ δ*A/(4*u):=by
    rw [le_div_iff₀ (mul_pos (by norm_num) hu_pos),← hu4]
    have hu2:100 ≤ u^2:=by nlinarith only [hu_ge10]
    have h1':32*u^3 ≤ (u*δ)*u^3:=mlr hδu (pow_nonneg hu_pos.le 3)
    have h2':8*u^2 ≤ 32*u^3:=by nlinarith only [hu_ge10,hu2]
    have hr:(u*δ)*u^3=δ*u^4:=by ring
    linarith only [h1',h2',hr]
   linarith only [hs_small,h1,h2]
  have hs_ge4:4 ≤ s:=by
   have:(20:R) ≤ (s:R):=by linarith
   exact_mod_cast (by linarith:(4:R) ≤ (s:R))
  have hlog_s2:log A/4 ≤ log ((s:R)/2):=by
   rw [hlogA_eq,show 4*log u/4=log u by ring]
   exact log_le_log hu_pos hs_half_ge_u
  have hN_ge:(δ/8)*A ≤ N_log:=by
   have h1:=hprim hs_ge4
   have h1a:δ*A/(2*log A)=(δ*A/log A)/2:=by ring
   have h2:(δ*A/(2*log A))*(log A/4) ≤ ((s:R)/2)*log ((s:R)/2) :=
    mul_le_mul (by linarith only [hs_small,h1a]) hlog_s2 (by positivity) (by positivity)
   have h3:(δ*A/(2*log A))*(log A/4)=(δ/8)*A:=by
    field_simp [hlogA_pos.ne'];ring
   linarith only [h1,h2,h3]
  have hD_ge:(δ/8)*A ≤ D_log:=hN_ge.trans hND
  have hσ_le_const:σ ≤ 416/δ:=by
   apply max_le (by rw [le_div_iff₀ hδ_pos];linarith only [hδ_le1])
   rw [div_le_iff₀ (lt_of_lt_of_le (log_pos (by norm_num:(1:R) < 2)) hNlog2)]
   have h416:(416/δ)*((δ/8)*A)=52*A:=by field_simp [hδ_pos.ne'];ring
   have hmul:=mll hN_ge (div_nonneg (by norm_num) hδ_pos.le:(0:R) ≤ 416/δ)
   linarith only [hD52,h416,hmul]
  have hs_le_const:(s:R) ≤ 416*A/log A:=by
   have h1:=hprim hs_ge4
   have h2:((s:R)/2)*(log A/4) ≤ 52*A:=by
    have hmul:=mll hlog_s2 (div_nonneg (Nat.cast_nonneg s) (by norm_num):(0:R) ≤ (s:R)/2)
    linarith only [h1,hND,hD52,hmul]
   rw [le_div_iff₀ hlogA_pos];linarith only [h2]
  have hbase_le_Cδ:1+2*Real.sqrt (22*A/h_min) ≤ Cδ:=by
   dsimp [Cδ];apply add_le_add (le_refl 1);apply mll _ (by norm_num)
   apply sqrt_le_sqrt
   dsimp [h_min]
   rw [div_div_eq_mul_div,div_le_iff₀ (by linarith:(0:R) < D_log)]
   have hσ6:σ^6 ≤ (416/δ)^6:=pow_le_pow_left₀ hσ_pos.le hσ_le_const 6
   have h1:22*A*(40000000*σ^6) ≤ 880000000*A*(416/δ)^6:=by
    have:=mll hσ6 (by positivity:(0:R) ≤ 880000000*A)
    linarith
   have h2:880000000*A*(416/δ)^6=880000000*(8/δ)*(416/δ)^6*((δ/8)*A):=by
    field_simp [hδ_pos.ne']
   have h3:=mll hD_ge (by positivity:(0:R) ≤ 880000000*(8/δ)*(416/δ)^6)
   linarith
  have hlog_base:log (1+2*Real.sqrt (22*A/h_min)) ≤ log Cδ :=
   log_le_log (by linarith) hbase_le_Cδ
  have hlogA_ge:3000*log Cδ/η ≤ log A:=by
   have h1:exp (3000*log Cδ/η) ≤ A:=maxRight.trans hA_ge
   rw [show 3000*log Cδ/η=log (exp (3000*log Cδ/η)) from (log_exp _).symm]
   exact log_le_log (exp_pos _) h1
  calc
   (4*(s:R))*log (1+2*Real.sqrt (22*A/h_min))
    ≤ (4*(416*A/log A))*log Cδ :=
     mul_le_mul (by linarith) hlog_base (log_nonneg hbase_ge1) (by positivity)
   _ = (1664*log Cδ/log A)*A:=by ring
   _ ≤ (2*η/3)*A:=by
     apply mlr _ (by linarith)
     rw [div_le_iff₀ hlogA_pos]
     have h1:3000*log Cδ ≤ η*log A:=by
      have:=(div_le_iff₀ hη).mp hlogA_ge;linarith
     linarith
 have hlhs_le:252*σ^2*(1+2*Real.sqrt (22*A/h_min))^(2*s+2) ≤
   252*σ^2*(1+2*Real.sqrt (22*A/h_min))^(4*s) :=
  mll (pow_le_pow_right₀ hbase_ge1 (by omega)) (by positivity)
 have hlhs_pos:0 < 252*σ^2*(1+2*Real.sqrt (22*A/h_min))^(4*s):=by positivity
 have hlog_tot:log (252*σ^2*(1+2*Real.sqrt (22*A/h_min))^(4*s)) ≤ η*A:=by
  rw [log_mul (by positivity) (by positivity),log_pow];push_cast;linarith
 have hexp_le:252*σ^2*(1+2*Real.sqrt (22*A/h_min))^(4*s) ≤ (X:R)^η:=by
  rw [Real.rpow_def_of_pos hX_pos,mul_comm A η]
  exact (Real.log_le_iff_le_exp hlhs_pos).mp hlog_tot
 exact hlhs_le.trans hexp_le
end Erdos1109R2H1
private theorem konyaginStep1 : OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.H1:=by
 classical
 open Erdos1109R2H1 in
 intro η hη
 obtain ⟨X0,hX0_20,hbound⟩:=L30 η hη
 rw [Filter.eventually_atTop]
 refine ⟨X0,fun X hX D hD hDne U hU=>?_⟩
 by_cases hU0:U=∅
 ·
  rw [hU0,Finset.card_empty,Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg X) η
 obtain ⟨p0,hp0U⟩:=Finset.nonempty_iff_ne_empty.mpr hU0
 obtain ⟨_,hp0P,hp0eq⟩:=hU p0 hp0U
 have hpl:=L43 D p0 (hp0P 0).1.ne_zero hp0eq
 set E1:Z:=D 0 3*D 1 2
 set E2:Z:=D 0 2*D 1 3
 have hE₁:E1≠0:=mul_ne_zero (hDne 0 3 (by decide)) (hDne 1 2 (by decide))
 have hE₂:E2≠0:=mul_ne_zero (hDne 0 2 (by decide)) (hDne 1 3 (by decide))
 have hE₁₂:E1≠E2:=fun h=>mul_ne_zero (hDne 0 1 (by decide)) (hDne 2 3 (by decide)) (by linear_combination hpl-h)
 obtain ⟨d,e1,e2,hd_pos,he₁_eq,he₂_eq,hsqf⟩:=L11 E1 E2 hE₁ hE₂
 have he1:e1≠0:=fun h=>hE₁ (by rw [he₁_eq,h,mul_zero])
 have he2:e2≠0:=fun h=>hE₂ (by rw [he₂_eq,h,mul_zero])
 have h12:e1≠e2:=fun h=>hE₁₂ (by rw [he₁_eq,he₂_eq,h])
 have hd_ne:(d:ℚ)≠0:=Nat.cast_ne_zero.mpr hd_pos.ne'
 have hE₁q:(E1:ℚ)≠0:=Int.cast_ne_zero.mpr hE₁
 have hE₂q:(E2:ℚ)≠0:=Int.cast_ne_zero.mpr hE₂
 have hE₁₂q:(E1:ℚ)≠(E2:ℚ):=fun h=>hE₁₂ (cast_injective h)
 have h1q:(e1:ℚ)≠0:=Int.cast_ne_zero.mpr he1
 have h2q:(e2:ℚ)≠0:=Int.cast_ne_zero.mpr he2
 have h12q:(e1:ℚ)≠(e2:ℚ):=fun h=>h12 (cast_injective h)
 have hcurve_eq:L179 (((d:ℚ)⁻¹)^2*(E1:ℚ)) (((d:ℚ)⁻¹)^2*(E2:ℚ))=L179 (e1:ℚ) (e2:ℚ):=by
  have h1:((d:ℚ)⁻¹)^2*(E1:ℚ)=(e1:ℚ):=by rw [he₁_eq];push_cast;field_simp [hd_ne]
  have h2:((d:ℚ)⁻¹)^2*(E2:ℚ)=(e2:ℚ):=by rw [he₂_eq];push_cast;field_simp [hd_ne]
  rw [h1,h2]
 let toPt:(Fin 4→ℕ)→(RatPoint e1 e2):=fun p =>
  if hp:p∈U then
   let hns:=L65 D hDne hpl p (fun i=>(hU p hp).2.1 i |>.1) (hU p hp).2.2
   L111 hcurve_eq (L151 hE₁q hE₂q hE₁₂q (inv_ne_zero hd_ne) (.some _ _ hns))
  else 0
 have htoPt_inj:Set.InjOn toPt U:=by
  intro p hp q hq heq
  have hpU:p∈U:=mem_coe.mp hp
  have hqU:q∈U:=mem_coe.mp hq
  dsimp [toPt] at heq;rw [dif_pos hpU,dif_pos hqU] at heq
  have hcast_inj:∀ {W1 W2:WeierstrassCurve.Affine ℚ} (h:W1=W2),Injective (L111 h):=fun h=>by
   subst h;exact fun _ _ h=>h
  have heq1:=L50 hE₁q hE₂q hE₁₂q (inv_ne_zero hd_ne) (hcast_inj hcurve_eq heq)
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at heq1
  have hD023:((D 0 2*D 0 3:Z):ℚ)≠0:=Int.cast_ne_zero.mpr (mul_ne_zero (hDne 0 2 (by decide)) (hDne 0 3 (by decide)))
  have hx:((p 1:ℚ)^2/(p 0:ℚ)^2)=((q 1:ℚ)^2/(q 0:ℚ)^2):=by
   have h1:=heq1.1
   rw [mul_div_assoc,mul_div_assoc] at h1
   exact mul_left_cancel₀ hD023 h1
  have hp0_ne:(p 0:ℚ)≠0:=Nat.cast_ne_zero.mpr ((hU p hpU).2.1 0).1.ne_zero
  have hq0_ne:(q 0:ℚ)≠0:=Nat.cast_ne_zero.mpr ((hU q hqU).2.1 0).1.ne_zero
  have hcross_q:((p 1:ℚ)*(q 0:ℚ))^2=((q 1:ℚ)*(p 0:ℚ))^2:=by
   have h1:=(div_eq_div_iff (pow_ne_zero 2 hp0_ne) (pow_ne_zero 2 hq0_ne)).mp hx
   linear_combination h1
  have hcross_n:(p 1*q 0)^2=(q 1*p 0)^2:=by exact_mod_cast hcross_q
  have hcross:p 1*q 0=q 1*p 0:=Nat.pow_left_injective (by norm_num:2≠0) hcross_n
  have hcop_p:Nat.Coprime (p 1) (p 0) :=
   (Nat.coprime_primes ((hU p hpU).2.1 1).1 ((hU p hpU).2.1 0).1).mpr (fun h=>by have:=(hU p hpU).1 h;omega)
  have hcop_q:Nat.Coprime (q 1) (q 0) :=
   (Nat.coprime_primes ((hU q hqU).2.1 1).1 ((hU q hqU).2.1 0).1).mpr (fun h=>by have:=(hU q hqU).1 h;omega)
  have hp0_eq:p 0=q 0:=Nat.dvd_antisymm
   (hcop_p.symm.dvd_of_dvd_mul_left ⟨q 1,by linarith⟩)
   (hcop_q.symm.dvd_of_dvd_mul_left ⟨p 1,by linarith⟩)
  have hp1_eq:p 1=q 1:=Nat.eq_of_mul_eq_mul_right ((hU p hpU).2.1 0).1.pos (by rw [← hp0_eq] at hcross;exact hcross)
  have h23:∀ k:Fin 4,p k=q k:=fun k=>by
   fin_cases k
   · exact hp0_eq
   · exact hp1_eq
   have heqp:=(hU p hpU).2.2 0 1 2;have heqq:=(hU q hqU).2.2 0 1 2
   rw [hp0_eq,hp1_eq] at heqp
   have hsq:((p 2:Z)^2-(q 2:Z)^2)*D 0 1=0:=by linear_combination heqp-heqq
   have hsq0:(p 2:Z)^2=(q 2:Z)^2:=sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (hDne 0 1 (by decide)))
   have hsqn:p 2^2=q 2^2:=by exact_mod_cast hsq0
   exact Nat.pow_left_injective (by norm_num:2≠0) hsqn
   have heqp:=(hU p hpU).2.2 0 1 3;have heqq:=(hU q hqU).2.2 0 1 3
   rw [hp0_eq,hp1_eq] at heqp
   have hsq:((p 3:Z)^2-(q 3:Z)^2)*D 0 1=0:=by linear_combination heqp-heqq
   have hsq0:(p 3:Z)^2=(q 3:Z)^2:=sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right (hDne 0 1 (by decide)))
   have hsqn:p 3^2=q 3^2:=by exact_mod_cast hsq0
   exact Nat.pow_left_injective (by norm_num:2≠0) hsqn
  exact funext h23
 have hX_ge25:25 ≤ X:=le_trans hX0_20 hX
 have hX_pos:(0:R) < (X:R):=cast_pos.mpr (by omega)
 have hlogX_ge3:3 ≤ log (X:R):=by
  have:exp 3 ≤ (X:R):=by
   have h1:exp 1 < 2.72:=Real.exp_one_lt_d9.trans (by norm_num)
   have h1pos:0 < exp 1:=exp_pos 1
   have h3:exp 3 < 25:=by
    rw [show (3:R)=1+1+1 by norm_num,Real.exp_add,Real.exp_add]
    have h2:exp 1*exp 1 < 2.72*2.72:=mul_lt_mul'' h1 h1 h1pos.le h1pos.le
    nlinarith
   have h2:(25:R) ≤ (X:R):=by exact_mod_cast hX_ge25
   linarith
  exact (Real.le_log_iff_exp_le hX_pos).mpr this
 have hlogX_ge1:1 ≤ log (X:R):=by linarith
 have hE₁_le:E1.natAbs ≤ X^8:=by
  dsimp [E1];rw [natAbs_mul]
  calc
   (D 0 3).natAbs*(D 1 2).natAbs ≤ X^4*X^4:=Nat.mul_le_mul (hD 0 3).2 (hD 1 2).2
   _ = X^8:=by ring
 have hE₂_le:E2.natAbs ≤ X^8:=by
  dsimp [E2];rw [natAbs_mul]
  calc
   (D 0 2).natAbs*(D 1 3).natAbs ≤ X^4*X^4:=Nat.mul_le_mul (hD 0 2).2 (hD 1 3).2
   _ = X^8:=by ring
 have hE₁₂_le:(E1-E2).natAbs ≤ X^8:=by
  have heq:E1-E2=-(D 0 1*D 2 3):=by linear_combination hpl
  rw [heq,natAbs_neg,natAbs_mul]
  calc
   (D 0 1).natAbs*(D 2 3).natAbs ≤ X^4*X^4:=Nat.mul_le_mul (hD 0 1).2 (hD 2 3).2
   _ = X^8:=by ring
 have hd2_ge1:1 ≤ d^2:=Nat.pos_of_ne_zero (pow_ne_zero 2 hd_pos.ne')
 have he₁_le:e1.natAbs ≤ X^8:=by
  have h1:E1.natAbs=d^2*e1.natAbs:=by rw [he₁_eq,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   e1.natAbs=1*e1.natAbs:=(one_mul _).symm
   _ ≤ d^2*e1.natAbs:=Nat.mul_le_mul_right _ hd2_ge1
   _ = E1.natAbs:=h1.symm
   _ ≤ X^8:=hE₁_le
 have he₂_le:e2.natAbs ≤ X^8:=by
  have h1:E2.natAbs=d^2*e2.natAbs:=by rw [he₂_eq,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   e2.natAbs=1*e2.natAbs:=(one_mul _).symm
   _ ≤ d^2*e2.natAbs:=Nat.mul_le_mul_right _ hd2_ge1
   _ = E2.natAbs:=h1.symm
   _ ≤ X^8:=hE₂_le
 have he₁₂_le:(e1-e2).natAbs ≤ X^8:=by
  have h1:(E1-E2).natAbs=d^2*(e1-e2).natAbs:=by
   rw [show E1-E2=(d:Z)^2*(e1-e2) by rw [he₁_eq,he₂_eq];ring,natAbs_mul,natAbs_pow,natAbs_natCast]
  calc
   (e1-e2).natAbs=1*(e1-e2).natAbs:=(one_mul _).symm
   _ ≤ d^2*(e1-e2).natAbs:=Nat.mul_le_mul_right _ hd2_ge1
   _ = (E1-E2).natAbs:=h1.symm
   _ ≤ X^8:=hE₁₂_le
 have hd_le:d^2 ≤ X^8:=by
  have h1:E1.natAbs=d^2*e1.natAbs:=by rw [he₁_eq,natAbs_mul,natAbs_pow,natAbs_natCast]
  have he1p:1 ≤ e1.natAbs:=natAbs_pos.mpr he1
  calc
   d^2=d^2*1:=(mul_one _).symm
   _ ≤ d^2*e1.natAbs:=Nat.mul_le_mul_left _ he1p
   _ = E1.natAbs:=h1.symm
   _ ≤ X^8:=hE₁_le
 set S:=U.image toPt
 have hS_card:S.card=U.card:=card_image_of_injOn htoPt_inj
 have hS_canH:∀ Q∈S,canH Q ≤ 22*log (X:R):=by
  intro Q hQ;obtain ⟨p,hpU,rfl⟩:=mem_image.mp hQ
  have habs:=L13 he1 he2 h12 (toPt p)
  set M:R:=max 2 (max (e1.natAbs:R) (e2.natAbs:R))
  have hM_le:M ≤ (X:R)^8:=by
   apply max_le
   ·
    have hX25:(25:R) ≤ (X:R):=by exact_mod_cast hX_ge25
    have hpow:=pow_le_pow_left₀ (by norm_num:(0:R) ≤ 25) hX25 8
    linarith
   · exact max_le (by exact_mod_cast he₁_le) (by exact_mod_cast he₂_le)
  have hlogM_le:log M ≤ 8*log (X:R):=by
   calc
    log M ≤ log ((X:R)^8):=log_le_log (lt_of_lt_of_le (by norm_num) maxLeft) hM_le
    _ = 8*log (X:R):=by rw [log_pow];ring
  have hptH_le:L173 (toPt p) ≤ 10*log (X:R):=by
   dsimp [toPt];rw [dif_pos hpU,L151,AddMonoidHom.coe_mk,ZeroHom.coe_mk,L62]
   dsimp [L173,L175]
   set numZ:Z:=(D 0 2*D 0 3)*(p 1:Z)^2
   set denN:ℕ:=d^2*(p 0)^2
   have hdenN_pos:0 < denN:=mul_pos (pow_pos hd_pos 2) (pow_pos ((hU p hpU).2.1 0).1.pos 2)
   have hx_eq:((d:ℚ)⁻¹)^2*(((D 0 2*D 0 3:Z):ℚ)*(p 1:ℚ)^2/(p 0:ℚ)^2) =
     (numZ:ℚ)/(denN:ℚ):=by
    dsimp [numZ,denN];push_cast;field_simp [hd_ne,Nat.cast_ne_zero.mpr ((hU p hpU).2.1 0).1.ne_zero]
   rw [hx_eq]
   set q:=(numZ:ℚ)/(denN:ℚ)
   have hred:q.num*(denN:Z)=numZ*(q.den:Z):=by
    have h1:(q.num:ℚ)/(q.den:ℚ)=(numZ:ℚ)/(denN:ℚ):=num_div_den q
    have h2:=(div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne') (Nat.cast_ne_zero.mpr hdenN_pos.ne')).mp h1
    exact_mod_cast h2
   have hqden_le:q.den ≤ denN:=by
    have hdvd:q.den∣denN:=by
     have h1:(q.den:Z)∣q.num*(denN:Z):=⟨numZ,by linarith⟩
     have h2:q.den∣q.num.natAbs*denN:=by
      have:=natCast_dvd.mp h1;rwa [natAbs_mul,natAbs_natCast] at this
     exact q.reduced.symm.dvd_of_dvd_mul_left h2
    exact le_of_dvd hdenN_pos hdvd
   have hqnum_le:q.num.natAbs ≤ numZ.natAbs:=by
    have h1:q.num.natAbs*denN=numZ.natAbs*q.den:=by
     have:=congrArg natAbs hred;simpa only [natAbs_mul,natAbs_natCast] using this
    have h2:q.num.natAbs*denN ≤ numZ.natAbs*denN:=by
     rw [h1];exact Nat.mul_le_mul_left _ hqden_le
    exact Nat.le_of_mul_le_mul_right h2 hdenN_pos
   have hnumZ_le:numZ.natAbs ≤ X^10:=by
    dsimp [numZ];rw [natAbs_mul,natAbs_mul,natAbs_pow,natAbs_natCast]
    calc
     (D 0 2).natAbs*(D 0 3).natAbs*p 1^2 ≤ X^4*X^4*X^2 :=
       Nat.mul_le_mul (Nat.mul_le_mul (hD 0 2).2 (hD 0 3).2) (Nat.pow_le_pow_left ((hU p hpU).2.1 1).2 2)
     _ = X^10:=by ring
   have hdenN_le:denN ≤ X^10:=by
    dsimp [denN]
    calc
     d^2*p 0^2 ≤ X^8*X^2:=Nat.mul_le_mul hd_le (Nat.pow_le_pow_left ((hU p hpU).2.1 0).2 2)
     _ = X^10:=by ring
   have hmax_le:max (q.num.natAbs:R) (q.den:R) ≤ (X:R)^10 :=
    max_le (by exact_mod_cast hqnum_le.trans hnumZ_le) (by exact_mod_cast hqden_le.trans hdenN_le)
   calc
    log (max (q.num.natAbs:R) (q.den:R))
     ≤ log ((X:R)^10):=log_le_log (lt_of_lt_of_le (cast_pos.mpr q.den_pos) maxRight) hmax_le
    _ = 10*log (X:R):=by rw [log_pow];ring
  have h1:=(abs_le.mp habs).2
  linarith
 have hball:=L81 he1 he2 h12 hsqf (R_sq:=22*log (X:R)) (by linarith) S hS_canH
 rw [hS_card] at hball
 set S_bad:=(L163 e1 e2).natAbs.primeFactors
 set D_log:=log ((L163 e1 e2).natAbs:R)
 set N_log:=∑ p∈S_bad,log (p:R)
 have hD_ne:(L163 e1 e2).natAbs≠0:=by
  rw [natAbs_ne_zero];dsimp [L163]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 he1)) (pow_ne_zero 2 he2))
   (pow_ne_zero 2 (sub_ne_zero.mpr h12))
 have h2mem:2∈S_bad:=mem_primeFactors.mpr ⟨prime_two,by
  have hD':(L163 e1 e2).natAbs=2*(8*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
   dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
  rw [hD'];exact dvd_mul_right _ _,hD_ne⟩
 have hs1:1 ≤ S_bad.card:=card_pos.mpr ⟨2,h2mem⟩
 have hNlog2:log 2 ≤ N_log:=single_le_sum (f:=fun p:ℕ=>log (p:R))
  (fun p hp=>log_nonneg (by exact_mod_cast (prime_of_mem_primeFactors hp).one_lt.le)) h2mem
 have hprim:4 ≤ S_bad.card→((S_bad.card:R)/2)*log ((S_bad.card:R)/2) ≤ N_log:=fun h4 =>
  L46 S_bad (fun p hp=>(prime_of_mem_primeFactors hp).one_lt.le) h4
 have hND:N_log ≤ D_log:=by
  have hfac:=Nat.prod_factorization_pow_eq_self hD_ne
  have hDprod:((L163 e1 e2).natAbs:R)=∏ p∈S_bad,((p:R)^vN p (L163 e1 e2).natAbs):=by
   have h1:(L163 e1 e2).natAbs=∏ p∈S_bad,p^vN p (L163 e1 e2).natAbs:=by
    conv_lhs=>rw [← hfac]
    rw [Finsupp.prod];apply prod_congr (by ext p;simp [S_bad,Nat.support_factorization])
    intro p hp;rw [factorization_def _ (prime_of_mem_primeFactors hp)]
   exact_mod_cast h1
  dsimp [D_log,N_log]
  rw [hDprod,log_prod (fun p hp=>pow_ne_zero _ (Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero))]
  refine sum_le_sum fun p hp=>?_
  rw [log_pow]
  have hvp:1 ≤ vN p (L163 e1 e2).natAbs :=
   have:Fact p.Prime:=⟨prime_of_mem_primeFactors hp⟩
   ord_pos_of_dvd hD_ne (Nat.dvd_of_mem_primeFactors hp)
  have hvp':(1:R) ≤ (vN p (L163 e1 e2).natAbs:R):=by exact_mod_cast hvp
  have hlp:0 ≤ log (p:R):=log_nonneg (by exact_mod_cast (prime_of_mem_primeFactors hp).one_lt.le)
  nlinarith only [hvp',hlp]
 have hD2:2 ≤ D_log:=by
  have hD_ge16:16 ≤ (L163 e1 e2).natAbs:=by
   have hD':(L163 e1 e2).natAbs=16*(e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2):=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];ring
   have hpos:1 ≤ e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2 :=
    Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (natAbs_ne_zero.mpr he1))
     (pow_ne_zero 2 (natAbs_ne_zero.mpr he2))) (pow_ne_zero 2 (natAbs_ne_zero.mpr (sub_ne_zero.mpr h12))))
   rw [hD'];exact Nat.le_mul_of_pos_right 16 hpos
  have h16:exp 2 ≤ 16:=by
   have he:exp 1 < 3:=Real.exp_one_lt_d9.trans (by norm_num)
   rw [show (2:R)=1+1 by norm_num,Real.exp_add];nlinarith only [he,exp_pos 1]
  exact (Real.le_log_iff_exp_le (cast_pos.mpr (by omega))).mpr (h16.trans (by exact_mod_cast hD_ge16))
 have hD52:D_log ≤ 52*log (X:R):=by
  have hD_le:(L163 e1 e2).natAbs ≤ X^52:=by
   have hD':(L163 e1 e2).natAbs=16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2:=by
    dsimp [L163];simp only [natAbs_mul,natAbs_pow];norm_num
   rw [hD']
   have h16:16 ≤ X^4:=le_trans (by norm_num:16 ≤ 2^4) (Nat.pow_le_pow_left (by omega) 4)
   calc
    16*e1.natAbs^2*e2.natAbs^2*(e1-e2).natAbs^2
     ≤ X^4*(X^8)^2*(X^8)^2*(X^8)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h16 (Nat.pow_le_pow_left he₁_le 2))
       (Nat.pow_le_pow_left he₂_le 2)) (Nat.pow_le_pow_left he₁₂_le 2)
    _ = X^52:=by ring
  calc
   D_log ≤ log ((X:R)^52):=log_le_log (cast_pos.mpr (Nat.pos_of_ne_zero hD_ne)) (by exact_mod_cast hD_le)
   _ = 52*log (X:R):=by rw [log_pow];ring
 exact hball.trans (hbound X hX S_bad.card D_log N_log hs1 hNlog2 hprim hND hD2 hD52)

end

section
open Real (cos pi_pos sin)
open Finset (mul_sum sum_congr sum_le_sum)
open Complex (conj_ofReal continuous_im continuous_re exp imCLM normSq_apply normSq_eq_norm_sq reCLM re_sum)
open Function (onFun)
open Finset

private lemma integral_cos_two_pi_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, cos (2 * Real.pi * (k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => sin (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ)))
          (cos (2 * Real.pi * (k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (k : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
      simpa [mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun t : ℝ => cos (2 * Real.pi * (k : ℝ) * t))
        MeasureTheory.volume 0 1 := by
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have harg : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [harg]
      exact Real.sin_int_mul_pi (2 * k)
    simp [hsin1]

private lemma integral_norm_exp_sum_sq (A : Finset ℕ) (c : ℕ) (r : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..1,
      ‖∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 =
      ∑ a ∈ A, r a ^ 2 := by
  have hexpand : ∀ t : ℝ,
      ‖∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A,
        (r a * r b) * cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    set z : ℂ := ∑ a ∈ A, (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
    have hsq : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, normSq_eq_norm_sq]
    rw [hsq]
    have hmul : z * starRingEnd ℂ z =
        ∑ a ∈ A, ∑ b ∈ A,
          ((r a * r b : ℝ) : ℂ) *
            exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
      simp only [z, map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [map_mul, conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)) =
          -(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)) := by
        simp only [map_mul, map_sub, map_ofNat, conj_ofReal, Complex.conj_I]
        ring
      rw [hconj]
      calc
        (r a : ℂ) * exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) *
            ((r b : ℂ) * exp (-(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t))))
          = ((r a : ℂ) * (r b : ℂ)) *
              (exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) *
                exp (-(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t)))) := by ring
        _ = ((r a * r b : ℝ) : ℂ) *
              exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t) +
                -(2 * Real.pi * Complex.I * (((b : ℝ) - (c : ℝ)) * t))) := by
              rw [Complex.ofReal_mul, ← Complex.exp_add]
        _ = ((r a * r b : ℝ) : ℂ) *
              exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ)) := by
              congr 2
              push_cast
              ring
    rw [hmul, re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [re_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Complex.re_ofReal_mul]
    have hre : (exp (Complex.I * ((2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ))).re =
        cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [hre]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun a ha => ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ b ∈ A,
          (∫ t in (0 : ℝ)..1,
            (r a * r b) * cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * t)) =
          if b = a then r a ^ 2 else 0 := by
        intro b _
        rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_int ((a : ℤ) - (b : ℤ))]
        by_cases hba : b = a
        · subst hba
          simp [sq]
        · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
          rw [if_neg hne, if_neg hba, mul_zero]
      rw [sum_congr rfl hterm]
      simp [ha]
    · intro b _
      exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  · intro a _
    exact (continuous_finsetSum A fun b _ =>
      continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1

private lemma gallagher_sobolev (g g' : ℝ → ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (x δ : ℝ) (hδ : 0 < δ) :
    g x ≤ (1 / δ) * (∫ u in (x - δ / 2)..(x + δ / 2), g u) +
      ∫ t in (x - δ / 2)..(x + δ / 2), |g' t| := by
  set a := x - δ / 2
  set b := x + δ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hax : a ≤ x := by dsimp [a]; linarith
  have hxb : x ≤ b := by dsimp [b]; linarith
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hint_abs : ∀ p q : ℝ, IntervalIntegrable (fun t => |g' t|) MeasureTheory.volume p q :=
    fun p q => hg'.abs.intervalIntegrable p q
  have hpoint : ∀ u ∈ Set.Icc a b, g x ≤ g u + ∫ t in a..b, |g' t| := by
    intro u hu
    have hau : a ≤ u := hu.1
    have hub : u ≤ b := hu.2
    rcases le_total u x with hux | hxu
    · have hsub : ∫ t in u..x, g' t = g x - g u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hg'.intervalIntegrable u x)
      have h1 : ∫ t in u..x, g' t ≤ ∫ t in u..x, |g' t| :=
        intervalIntegral.integral_mono_on hux (hg'.intervalIntegrable u x) (hint_abs u x)
          (fun t _ => le_abs_self (g' t))
      have h2 : ∫ t in u..x, |g' t| ≤ ∫ t in a..b, |g' t| := by
        have hsplit1 : (∫ t in a..u, |g' t|) + (∫ t in u..x, |g' t|) = ∫ t in a..x, |g' t| :=
          intervalIntegral.integral_add_adjacent_intervals (hint_abs a u) (hint_abs u x)
        have hsplit2 : (∫ t in a..x, |g' t|) + (∫ t in x..b, |g' t|) = ∫ t in a..b, |g' t| :=
          intervalIntegral.integral_add_adjacent_intervals (hint_abs a x) (hint_abs x b)
        have hnn1 : 0 ≤ ∫ t in a..u, |g' t| :=
          intervalIntegral.integral_nonneg hau (fun t _ => abs_nonneg _)
        have hnn2 : 0 ≤ ∫ t in x..b, |g' t| :=
          intervalIntegral.integral_nonneg hxb (fun t _ => abs_nonneg _)
        linarith
      linarith
    · have hsub : ∫ t in x..u, g' t = g u - g x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hg'.intervalIntegrable x u)
      have h1 : ∫ t in x..u, (-g' t) ≤ ∫ t in x..u, |g' t| :=
        intervalIntegral.integral_mono_on hxu (hg'.neg.intervalIntegrable x u) (hint_abs x u)
          (fun t _ => neg_le_abs (g' t))
      rw [intervalIntegral.integral_neg] at h1
      have h2 : ∫ t in x..u, |g' t| ≤ ∫ t in a..b, |g' t| := by
        have hsplit1 : (∫ t in a..x, |g' t|) + (∫ t in x..u, |g' t|) = ∫ t in a..u, |g' t| :=
          intervalIntegral.integral_add_adjacent_intervals (hint_abs a x) (hint_abs x u)
        have hsplit2 : (∫ t in a..u, |g' t|) + (∫ t in u..b, |g' t|) = ∫ t in a..b, |g' t| :=
          intervalIntegral.integral_add_adjacent_intervals (hint_abs a u) (hint_abs u b)
        have hnn1 : 0 ≤ ∫ t in a..x, |g' t| :=
          intervalIntegral.integral_nonneg hax (fun t _ => abs_nonneg _)
        have hnn2 : 0 ≤ ∫ t in u..b, |g' t| :=
          intervalIntegral.integral_nonneg hub (fun t _ => abs_nonneg _)
        linarith
      linarith
  set C := ∫ t in a..b, |g' t|
  have hint_mono : (∫ _u in a..b, g x) ≤ ∫ u in a..b, (g u + C) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hg_cont.add continuous_const).intervalIntegrable a b) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hg_cont.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const] at hint_mono
  simp only [smul_eq_mul] at hint_mono
  have hba : b - a = δ := by dsimp [a, b]; ring
  rw [hba] at hint_mono
  have hmul : δ * g x ≤ (∫ u in a..b, g u) + δ * C := hint_mono
  have hdiv : g x ≤ ((∫ u in a..b, g u) + δ * C) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  calc
    g x ≤ ((∫ u in a..b, g u) + δ * C) / δ := hdiv
    _ = (1 / δ) * (∫ u in a..b, g u) + C := by field_simp [hδ.ne']

private lemma sum_intervalIntegral_le_periodic {ι : Type*} [DecidableEq ι]
    (h : ℝ → ℝ) (h_cont : Continuous h) (h_nonneg : ∀ t, 0 ≤ h t)
    (h_per : Function.Periodic h 1)
    (J : Finset ι) (α : ι → ℝ) (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ ≤ |α x - α y| ∧ δ ≤ 1 - |α x - α y|) :
    ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t := by
  by_cases hJ : J.Nonempty
  · obtain ⟨x₀, hx₀J, hx₀_min⟩ := J.exists_min_image α hJ
    set a₀ := α x₀ - δ / 2
    have hsub : ∀ x ∈ J, Set.Ioc (α x - δ / 2) (α x + δ / 2) ⊆ Set.Ioc a₀ (a₀ + 1) := by
      intro x hxJ t ht
      have hmin : α x₀ ≤ α x := hx₀_min x hxJ
      have hhi : α x + δ / 2 ≤ a₀ + 1 := by
        by_cases hxx₀ : x = x₀
        · subst hxx₀
          dsimp [a₀]
          linarith
        · have hgap := (hsep x hxJ x₀ hx₀J hxx₀).2
          rw [abs_of_nonneg (sub_nonneg.mpr hmin)] at hgap
          dsimp [a₀]
          linarith
      exact ⟨by dsimp [a₀]; linarith [ht.1], by linarith [ht.2]⟩
    have hdisj : Set.PairwiseDisjoint (J : Set ι) (fun x => Set.Ioc (α x - δ / 2) (α x + δ / 2)) := by
      intro x hxJ y hyJ hne
      rw [onFun, Set.disjoint_left]
      intro t htx hty
      have hgap := (hsep x hxJ y hyJ hne).1
      have hlt1 : α x - α y < δ := by linarith [htx.1, hty.2]
      have hlt2 : α y - α x < δ := by linarith [hty.1, htx.2]
      have habs : |α x - α y| < δ := abs_lt.mpr ⟨by linarith, hlt1⟩
      linarith
    have hint_big : MeasureTheory.IntegrableOn h (Set.Ioc a₀ (a₀ + 1)) MeasureTheory.volume :=
      h_cont.integrableOn_Ioc
    have hrew : ∀ x ∈ J,
        (∫ t in (α x - δ / 2)..(α x + δ / 2), h t) =
        ∫ t in Set.Ioc (α x - δ / 2) (α x + δ / 2), h t := by
      intro x _
      exact intervalIntegral.integral_of_le (by linarith)
    calc
      ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t
          = ∑ x ∈ J, ∫ t in Set.Ioc (α x - δ / 2) (α x + δ / 2), h t :=
            sum_congr rfl hrew
      _ = ∫ t in ⋃ x ∈ J, Set.Ioc (α x - δ / 2) (α x + δ / 2), h t :=
            (MeasureTheory.integral_biUnion_finset J
              (fun _ _ => measurableSet_Ioc) hdisj
              (fun x hxJ => hint_big.mono_set (hsub x hxJ))).symm
      _ ≤ ∫ t in Set.Ioc a₀ (a₀ + 1), h t :=
            MeasureTheory.setIntegral_mono_set hint_big
              (Filter.Eventually.of_forall h_nonneg)
              (Filter.Eventually.of_forall (Set.iUnion₂_subset hsub))
      _ = ∫ t in a₀..(a₀ + 1), h t :=
            (intervalIntegral.integral_of_le (by linarith)).symm
      _ = ∫ t in (0 : ℝ)..1, h t := by
            simpa using h_per.intervalIntegral_add_eq a₀ 0
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => h_nonneg t)

private theorem konyaginStep2 : OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.H2 := by
  intro J M hM A hA α _ hsep
  set c : ℕ := (M + 1) / 2
  set δ : ℝ := 1 / (M : ℝ)
  set L : ℝ := Real.pi * (M : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := div_le_one_of_le₀ hM_ge1 hM_pos.le
  have hL_pos : 0 < L := mul_pos pi_pos hM_pos
  have hinv_δ : 1 / δ = (M : ℝ) := by
    dsimp [δ]
    rw [one_div_one_div]
  let S : ℝ → ℂ := fun t =>
    ∑ a ∈ A, exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
  let S' : ℝ → ℂ := fun t =>
    ∑ a ∈ A, (2 * Real.pi * Complex.I * ((a : ℝ) - (c : ℝ))) *
      exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))
  let g : ℝ → ℝ := fun t => (S t).re ^ 2 + (S t).im ^ 2
  let g' : ℝ → ℝ := fun t => 2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    have hterm : ∀ a ∈ A, HasDerivAt
        (fun x : ℝ => exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x)))
        ((2 * Real.pi * Complex.I * ((a : ℝ) - (c : ℝ))) *
          exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))) t := by
      intro a _
      set k : ℂ := 2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ) : ℝ) : ℂ)
      have hkt : ∀ x : ℝ, 2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x) = k * (x : ℂ) := by
        intro x
        dsimp [k]
        push_cast
        ring
      have h1 : HasDerivAt (fun x : ℝ => k * (x : ℂ)) k t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
      have h2 := (Complex.hasDerivAt_exp (k * (t : ℂ))).comp t h1
      have hfn : (fun x : ℝ => exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * x))) =
          exp ∘ (fun x : ℝ => k * (x : ℂ)) := by
        ext x
        simp only [Function.comp_apply, hkt]
      rw [hfn, hkt t]
      refine h2.congr_deriv ?_
      rw [mul_comm]
      congr 1
      dsimp [k]
      push_cast
      ring
    simpa [S, S'] using HasDerivAt.fun_sum hterm
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hre : HasDerivAt (fun x => (S x).re) (S' t).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
    have him : HasDerivAt (fun x => (S x).im) (S' t).im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
    have hsum := (hre.pow 2).add (him.pow 2)
    refine hsum.congr_deriv ?_
    dsimp [g']
    ring
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t => (hS_deriv t).continuousAt
  have hS'_cont : Continuous S' := by
    refine continuous_finsetSum A fun a _ => ?_
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)
  have hg_cont : Continuous g :=
    ((continuous_re.comp hS_cont).pow 2).add ((continuous_im.comp hS_cont).pow 2)
  have hg'_cont : Continuous g' := by
    refine continuous_const.mul ?_
    exact ((continuous_re.comp hS_cont).mul (continuous_re.comp hS'_cont)).add
      ((continuous_im.comp hS_cont).mul (continuous_im.comp hS'_cont))
  have hg_eq_norm : ∀ t : ℝ, g t = ‖S t‖ ^ 2 := by
    intro t
    dsimp [g]
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hexp_per : ∀ (a : ℕ) (t : ℝ),
      exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * ((t + 1 : ℝ) : ℂ))) =
      exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * (t : ℂ))) := by
    intro a t
    have h1 : exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * ((t + 1 : ℝ) : ℂ))) =
        exp (2 * Real.pi * Complex.I * (((a : ℂ) - (c : ℂ)) * (t : ℂ)) +
          (((a : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hS_per : Function.Periodic S 1 := by
    intro t
    dsimp [S]
    exact sum_congr rfl fun a _ => hexp_per a t
  have hS'_per : Function.Periodic S' 1 := by
    intro t
    dsimp [S']
    exact sum_congr rfl fun a _ => congrArg _ (hexp_per a t)
  let h : ℝ → ℝ := fun t => (1 / δ) * g t + |g' t|
  have hh_cont : Continuous h := (continuous_const.mul hg_cont).add hg'_cont.abs
  have hh_nonneg : ∀ t : ℝ, 0 ≤ h t := fun t => by
    dsimp [h]
    rw [hg_eq_norm]
    positivity
  have hh_per : Function.Periodic h 1 := by
    intro t
    dsimp [h, g, g']
    rw [hS_per t, hS'_per t]
  have hnorm_shift : ∀ t : ℝ,
      ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(t * a))‖ ^ 2 = g t := by
    intro t
    rw [hg_eq_norm]
    congr 1
    have hfac : (∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(t * a))) =
        exp (Complex.I * ((2 * Real.pi * (c : ℝ) * t : ℝ) : ℂ)) * S t := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hstep1 : ∑ x ∈ J, ‖∑ a ∈ A, exp (2 * Real.pi * Complex.I * ↑(α x * a))‖ ^ 2 ≤
      ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t := by
    refine sum_le_sum fun x _ => ?_
    rw [hnorm_shift (α x)]
    calc
      g (α x) ≤ (1 / δ) * (∫ u in (α x - δ / 2)..(α x + δ / 2), g u) +
          ∫ t in (α x - δ / 2)..(α x + δ / 2), |g' t| :=
        gallagher_sobolev g g' hg_deriv hg'_cont (α x) δ hδ_pos
      _ = ∫ t in (α x - δ / 2)..(α x + δ / 2), h t := by
        dsimp [h]
        have hint_g : IntervalIntegrable (fun t => (1 / δ) * g t) MeasureTheory.volume
            (α x - δ / 2) (α x + δ / 2) :=
          (continuous_const.mul hg_cont).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hint_g (hg'_cont.abs.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
  have hstep2 : ∑ x ∈ J, ∫ t in (α x - δ / 2)..(α x + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t :=
    sum_intervalIntegral_le_periodic h hh_cont hh_nonneg hh_per J α δ hδ_pos hδ_le hsep
  have hpoint_h : ∀ t : ℝ, h t ≤ ((M : ℝ) + L) * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2 := by
    intro t
    have h1 : |g' t| ≤ L * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2 := by
      have hS_sq : ‖S t‖ ^ 2 = (S t).re ^ 2 + (S t).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have hS'_sq : ‖S' t‖ ^ 2 = (S' t).re ^ 2 + (S' t).im ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      rw [hS_sq, hS'_sq]
      dsimp [g']
      rw [abs_le]
      have hne : L ≠ 0 := hL_pos.ne'
      constructor
      · have hsq : 0 ≤ (L * (S t).re + (S' t).re) ^ 2 + (L * (S t).im + (S' t).im) ^ 2 := by
          positivity
        have hmul : 0 ≤ L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
            L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) +
            2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) := by
          have : L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
              L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) +
              2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) =
              (L * (S t).re + (S' t).re) ^ 2 + (L * (S t).im + (S' t).im) ^ 2 := by
            field_simp [hne]
            ring
          linarith
        nlinarith
      · have hsq : 0 ≤ (L * (S t).re - (S' t).re) ^ 2 + (L * (S t).im - (S' t).im) ^ 2 := by
          positivity
        have hmul : 0 ≤ L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
            L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) -
            2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) := by
          have : L * (L * ((S t).re ^ 2 + (S t).im ^ 2) +
              L⁻¹ * ((S' t).re ^ 2 + (S' t).im ^ 2) -
              2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)) =
              (L * (S t).re - (S' t).re) ^ 2 + (L * (S t).im - (S' t).im) ^ 2 := by
            field_simp [hne]
            ring
          linarith
        nlinarith
    dsimp [h]
    rw [hinv_δ, hg_eq_norm]
    linarith
  have hS_norm_int : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 = (A.card : ℝ) := by
    have h1 := integral_norm_exp_sum_sq A c (fun _ => (1 : ℝ))
    simpa [S] using h1
  have hS'_norm_int : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 =
      ∑ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 := by
    have hnorm : ∀ t : ℝ, ‖S' t‖ ^ 2 =
        ‖∑ a ∈ A, ((2 * Real.pi * ((a : ℝ) - (c : ℝ)) : ℝ) : ℂ) *
          exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t))‖ ^ 2 := by
      intro t
      have hI : S' t = Complex.I *
          ∑ a ∈ A, ((2 * Real.pi * ((a : ℝ) - (c : ℝ)) : ℝ) : ℂ) *
            exp (2 * Real.pi * Complex.I * (((a : ℝ) - (c : ℝ)) * t)) := by
        rw [mul_sum]
        dsimp [S']
        refine sum_congr rfl fun a _ => ?_
        push_cast
        ring
      rw [hI, norm_mul, Complex.norm_I, one_mul]
    simp_rw [hnorm]
    exact integral_norm_exp_sum_sq A c (fun a => 2 * Real.pi * ((a : ℝ) - (c : ℝ)))
  have hS'_bound : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 ≤ (A.card : ℝ) * L ^ 2 := by
    rw [hS'_norm_int]
    have hterm : ∀ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 ≤ L ^ 2 := by
      intro a ha
      have haIcc := Finset.mem_Icc.mp (hA ha)
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast haIcc.1
      have haM : (a : ℝ) ≤ M := by exact_mod_cast haIcc.2
      have hc1 : (2 * c : ℝ) ≤ M + 1 := by
        have : 2 * c ≤ M + 1 := by dsimp [c]; omega
        exact_mod_cast this
      have hc2 : (M : ℝ) ≤ 2 * c := by
        have : M ≤ 2 * c := by dsimp [c]; omega
        exact_mod_cast this
      have hdiff : |(a : ℝ) - (c : ℝ)| ≤ (M : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmul : |2 * Real.pi * ((a : ℝ) - (c : ℝ))| ≤ L := by
        rw [abs_mul, abs_of_pos (mul_pos two_pos pi_pos)]
        dsimp [L]
        nlinarith [pi_pos]
      calc
        (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 = |2 * Real.pi * ((a : ℝ) - (c : ℝ))| ^ 2 :=
          (sq_abs _).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
    calc
      ∑ a ∈ A, (2 * Real.pi * ((a : ℝ) - (c : ℝ))) ^ 2 ≤ ∑ _a ∈ A, L ^ 2 :=
        sum_le_sum hterm
      _ = (A.card : ℝ) * L ^ 2 := by simp
  have hstep3 : ∫ t in (0 : ℝ)..1, h t ≤ (1 + 2 * Real.pi) * (M : ℝ) * A.card := by
    have hint1 : IntervalIntegrable (fun t => ((M : ℝ) + L) * ‖S t‖ ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hS_cont.norm.pow 2)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t => L⁻¹ * ‖S' t‖ ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hS'_cont.norm.pow 2)).intervalIntegrable 0 1
    have hmono : ∫ t in (0 : ℝ)..1, h t ≤
        ∫ t in (0 : ℝ)..1, (((M : ℝ) + L) * ‖S t‖ ^ 2 + L⁻¹ * ‖S' t‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hh_cont.intervalIntegrable 0 1) (hint1.add hint2) (fun t _ => hpoint_h t)
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hS_norm_int] at hmono
    have hinv_le : L⁻¹ * (∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2) ≤ L⁻¹ * ((A.card : ℝ) * L ^ 2) :=
      mul_le_mul_of_nonneg_left hS'_bound (inv_nonneg.mpr hL_pos.le)
    have hsimp : ((M : ℝ) + L) * (A.card : ℝ) + L⁻¹ * ((A.card : ℝ) * L ^ 2) =
        (1 + 2 * Real.pi) * (M : ℝ) * A.card := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      dsimp [L] at hL_ne ⊢
      field_simp [hL_ne]
      ring
    linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hstep4 : (1 + 2 * Real.pi) * (M : ℝ) * A.card ≤ 8 * (M : ℝ) * A.card := by
    have hMA : 0 ≤ (M : ℝ) * A.card := by positivity
    nlinarith
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

theorem OMA.solution : type_of% @Erdos1109.erdos_1109.variants.konyagin_upper :=
  OMA.R_Erdos1109_erdos_1109_variants_konyagin_upper_R2.main konyaginStep1 konyaginStep2

end
