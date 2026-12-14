import OMAReductions.R_mo_342353_R1
import Mathlib

-- Credit: @SaveEnergy. Codex gpt-6.2-astra.
-- The doubling argument follows T. Cai, Acta Arithmetica 103 (2002), 313–320.
-- https://www.impan.pl/shop/publication/transaction/download/product/83800
-- At p=3 the proof keeps the quadratic term and sums it over the units.

namespace OMA.R_mo_342353_R1_H2_R2

namespace DigitProducts
private def MorleyMod (m n : ℕ) : Prop :=
  ((n-1).choose ((n-1)/2):ℤ) ≡ (-1)^((n-1)/2)*4^(n-1) [ZMOD (m:ℤ)]
end DigitProducts

namespace MorleyComposite.ReciprocalCubes
private def D (n : ℕ) := ((-1:ℤ)^((n-1)/2)*4^(n-1)-((n-1).choose ((n-1)/2):ℤ)).natAbs
end MorleyComposite.ReciprocalCubes

namespace MorleyComposite.ReciprocalCubes

private def screen : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, k, b, t =>
    decide (¬ (2*k+1)^6 ∣ ((-1:ℤ)^k*(t:ℤ)-(b:ℤ)).natAbs) &&
      screen fuel (k+1) (2*(2*k+1)*b/(k+1)) (16*t)

private theorem odd_defect (k : ℕ) :
    D (2*k+1) = ((-1:ℤ)^k*((16^k:ℕ):ℤ)-(k.centralBinom:ℤ)).natAbs := by
  simp only [D,Nat.add_sub_cancel,show 2*k/2=k by omega,Nat.centralBinom,Nat.cast_pow,Nat.cast_ofNat,
    pow_mul]
  norm_num

private theorem screen_sound (fuel k : ℕ)
    (h : screen fuel k (k.centralBinom) (16^k) = true) :
    ∀ j, k ≤ j → j < k+fuel → ¬ (2*j+1)^6 ∣ D (2*j+1) := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    rw [screen, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨this,next⟩ := h
    intro j hkj hj
    rcases eq_or_lt_of_le hkj with he|hl
    · subst j
      rwa [odd_defect]
    · rw [←Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _),
        mul_comm 16,←pow_succ] at next
      exact ih (k+1) next j (by omega) (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem initial_screen : screen 4096 1 2 16 = true := by decide +kernel

/-- The sixth-power test fails for every odd base from 3 through 8193. -/
theorem square_screen {p : ℕ} (ho : Odd p) (hl : 1<p) (hu : p≤8193) :
    ¬p^6 ∣ D p := by
  obtain ⟨k,rfl⟩ := ho
  have h : screen 4096 1 (Nat.centralBinom 1) (16^1) = true := initial_screen
  exact screen_sound 4096 1 h k (by omega) (by omega)

end MorleyComposite.ReciprocalCubes

namespace CaiMorley
open Finset

private def half (n m : ℕ) :=  (Icc 1 m).filter (fun j => j.Coprime n)

theorem mem_half {n m j : ℕ} : j ∈ half n m ↔ (1 ≤ j ∧ j ≤ m) ∧ j.Coprime n :=  by
  simp [half]

private def foldIndex (n m j : ℕ) :=  if 2 * j ≤ m then 2 * j else n - 2 * j

end CaiMorley

namespace CaiMorley
open Finset

private def A (n : ℕ) : ℤ := (-1)^((n-1)/2)*((n-1).choose ((n-1)/2):ℤ)
private def ratio (n j : ℕ) : ℚ := ((j:ℚ)-n)/j

theorem full_ratio {n m : ℕ} (hm : n = 2*m+1) :
    (∏ j ∈ Icc 1 m, ratio n j) = (A n:ℚ) := by
  have den : (∏ j ∈ Icc 1 m,j)=m.factorial := by
    rw [←Finset.Ico_add_one_right_eq_Icc,Finset.prod_Ico_id_eq_factorial]
  have num : (∏ j ∈ Icc 1 m,(n-j))=(2*m).descFactorial m := by
    rw [←Finset.Ico_add_one_right_eq_Icc,Finset.prod_Ico_eq_prod_range,show m+1-1=m by omega,
      Nat.descFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => by omega)
  have scalar (j : ℕ) (hj : j ∈ Icc 1 m) : (j:ℚ)-n=(-1)*((n-j:ℕ):ℚ) := by
    have := (mem_Icc.mp hj).2
    rw [Nat.cast_sub (by omega)]; ring
  have hn : (∏ j ∈ Icc 1 m, ((j:ℚ)-n))=(-1)^m*((2*m).descFactorial m:ℕ) := by
    rw [prod_congr rfl scalar,prod_mul_distrib,prod_const,←Nat.cast_prod,num]
    simp
  have hd : (∏ j ∈ Icc 1 m,(j:ℚ))=(m.factorial:ℚ) := by rw [←Nat.cast_prod,den]
  unfold ratio
  rw [prod_div_distrib,hn,hd,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have fd : (m.factorial:ℚ) ≠ 0 := by positivity
  simp only [A,show n-1=2*m by omega,show 2*m/2=m by omega,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast]
  field_simp

private def multiples (p a : ℕ) := (Icc 1 a).image (fun j => p*j)

theorem multiple_range {p q m a : ℕ} (hp : 0<p) (hm : p*q=2*m+1) (ha : q=2*a+1)
    {j : ℕ} : j ∈ multiples p a ↔ j ∈ Icc 1 m ∧ p∣j := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have step : p*(2*i)<p*q := Nat.mul_lt_mul_of_pos_left (by omega) hp
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hp lo,by nlinarith⟩,dvd_mul_right _ _⟩
  · rintro ⟨hj,⟨k,rfl⟩⟩
    obtain ⟨lo,up⟩ := mem_Icc.mp hj
    have step : p*(2*k)<p*q := by nlinarith
    have := (Nat.mul_lt_mul_left hp).mp step
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨by by_contra! h; simp [show k=0 by omega] at lo,by omega⟩,rfl⟩

theorem multiple_card {p a : ℕ} (hp : 0<p) : (multiples p a).card=a := by
  rw [multiples,card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_left hp e)]
  simp

theorem multiple_ratio {p q a : ℕ} (hp : 0<p) (hq : q=2*a+1) :
    (∏ j ∈ multiples p a,ratio (p*q) j)=(A q:ℚ) := by
  rw [multiples,prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e),←full_ratio hq]
  apply prod_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  unfold ratio
  push_cast
  field_simp

end CaiMorley

namespace CaiMorley
/-- The project test, with the sign moved onto the central binomial coefficient. -/
private def passes (m n : ℕ) : Prop := (A n:ZMod m) = 4^(n-1)

theorem passes_iff (m n : ℕ) : passes m n ↔ DigitProducts.MorleyMod m n := by
  unfold passes DigitProducts.MorleyMod
  rw [←ZMod.intCast_eq_intCast_iff]
  let t : ZMod m := (-1)^((n-1)/2)
  have ht : t*t=1 := by
    dsimp [t]
    rw [←pow_add,(show Even ((n-1)/2+(n-1)/2) from ⟨_,rfl⟩).neg_one_pow]
  simp only [A,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_ofNat]
  change t*_ = _ ↔ _ = t*_
  constructor
  · intro h
    rw [←h,←mul_assoc,ht,one_mul]
  · intro h
    rw [h,←mul_assoc,ht,one_mul]

end CaiMorley

namespace CaiLocal
open Finset CaiMorley

theorem fold_inj {n m k : ℕ} (hm : n = 2 * m + 1) : Set.InjOn (foldIndex n m) (half k m) := by
  intro i hi j hj e
  have bi := (mem_half.mp hi).1
  have bj := (mem_half.mp hj).1
  unfold foldIndex at e
  split at e <;> split at e <;> omega

theorem coprime_reflect {n k j : ℕ} (hd : k ∣ n) (hj : j ≤ n) (hc : j.Coprime k) :
    (n-j).Coprime k := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [Nat.cast_sub hj,(ZMod.natCast_eq_zero_iff n k).mpr hd,zero_sub]
  exact ((ZMod.isUnit_iff_coprime _ _).mpr hc).neg

theorem fold_image {n m k : ℕ} (hd : k ∣ n) (hm : n = 2 * m + 1) : (half k m).image (foldIndex n m) = half k m := by
  have two : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  apply eq_of_subset_of_card_le _ (card_image_of_injOn (fold_inj hm)).ge
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨lo,hi⟩,hc⟩ := mem_half.mp hj
  apply mem_half.mpr
  have h2 := (two.coprime_dvd_right hd).mul_left hc
  unfold foldIndex
  split
  · exact ⟨⟨by omega,by omega⟩,h2⟩
  · exact ⟨⟨by omega,by omega⟩,coprime_reflect hd (by omega) h2⟩

theorem reflected_product {n m k : ℕ} (hd : k ∣ n) (hm : n = 2 * m + 1) :
    2^(half k m).card * (∏ j ∈ half k m, (n - 2 * j)) = ∏ j ∈ half k m, (n - j) := by
  let s := half k m
  have perm : (∏ j ∈ s, foldIndex n m j * (n - foldIndex n m j)) = ∏ j ∈ s, j * (n - j) := by
    calc
      _ = ∏ i ∈ s.image (foldIndex n m), i * (n - i) := (prod_image (fold_inj hm)).symm
      _ = _ := by rw [fold_image hd hm]
  have term (j : ℕ) (hj : j ∈ s) : foldIndex n m j * (n - foldIndex n m j) = 2 * j * (n - 2 * j) := by
    have := (mem_half.mp hj).1
    unfold foldIndex
    split
    · rfl
    · rw [show n - (n - 2 * j) = 2 * j by omega,mul_comm]
  have ident : (∏ j ∈ s, 2 * j * (n - 2 * j)) = ∏ j ∈ s,j * (n - j) := by
    rw [←perm]
    exact prod_congr rfl (fun j hj => (term j hj).symm)
  have scale : (∏ j ∈ s, 2 * j) = 2^s.card * (∏ j ∈ s,j) := by
    calc
      _ = (∏ _j ∈ s, (2:ℕ)) * (∏ j ∈ s,j) := prod_mul_distrib
      _ = _ := by simp
  simp only [prod_mul_distrib] at ident
  rw [scale] at ident
  have pos : 0 < ∏ j ∈ s,j := Finset.prod_pos (fun j hj => (mem_half.mp hj).1.1)
  apply Nat.eq_of_mul_eq_mul_left pos
  change (∏ j ∈ s,j) * (2^s.card * (∏ j ∈ s,(n - 2 * j))) = _
  rw [←ident]
  ring

/-- Sum over the lower half of the interval, retaining residues coprime to the divisor k. -/
theorem inverse_squares {n m k : ℕ} (hd : k ∣ n) (hm : n = 2 * m + 1) (h3 : Nat.Coprime 3 k) :
    ∑ j ∈ half k m, (((j:ZMod k)⁻¹)^2) = 0 := by
  let s := half k m
  let F (j : ℕ) := ((j:ZMod k)⁻¹)^2
  have perm : (∑ j ∈ s, F (foldIndex n m j)) = ∑ j ∈ s,F j := by
    calc
      _ = ∑ i ∈ s.image (foldIndex n m),F i := (sum_image (fold_inj hm)).symm
      _ = _ := by rw [fold_image hd hm]
  have term (j : ℕ) (hj : j ∈ s) : 4 * F (foldIndex n m j) = F j := by
    have bj := (mem_half.mp hj).1
    have hf : foldIndex n m j ∈ half k m := fold_image hd hm ▸ (mem_image_of_mem (foldIndex n m) hj)
    have uj := (ZMod.isUnit_iff_coprime _ _).mpr (mem_half.mp hj).2
    have uf := (ZMod.isUnit_iff_coprime _ _).mpr (mem_half.mp hf).2
    have sqr : ((foldIndex n m j:ℕ):ZMod k)^2 = 4 * (j:ZMod k)^2 := by
      unfold foldIndex
      split
      · push_cast; ring
      · rw [Nat.cast_sub (by omega),(ZMod.natCast_eq_zero_iff n k).mpr hd]
        push_cast
        ring
    let x : ZMod k := j
    let y : ZMod k := foldIndex n m j
    change 4 * (y⁻¹)^2 = x⁻¹^2
    have hx : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit _ uj
    have hy : y * y⁻¹ = 1 := ZMod.mul_inv_of_unit _ uf
    calc
      _ = 4 * (y⁻¹)^2 * (x * x⁻¹)^2 := by rw [hx]; ring
      _ = (4 * x^2) * (y⁻¹)^2 * (x⁻¹)^2 := by ring
      _ = (y * y⁻¹)^2 * (x⁻¹)^2 := by rw [←sqr]; ring
      _ = _ := by rw [hy]; ring
  have hs : (4:ZMod k) * (∑ j ∈ s,F j) = ∑ j ∈ s,F j := by
    conv_lhs => rw [←perm,mul_sum]
    exact sum_congr rfl term
  have hunit : IsUnit (3:ZMod k) := (ZMod.isUnit_iff_coprime 3 k).mpr h3
  apply hunit.mul_left_cancel
  change (3:ZMod k) * (∑ j ∈ s,F j) = 3 * 0
  linear_combination hs

end CaiLocal

namespace CaiCorrection
open Finset CaiMorley

private theorem first_order {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R)
    {t : R} (ht : t^2 = 0) :
    (∏ j ∈ s, (1+t*f j)) = 1+t*(∑ j ∈ s,f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,ih]
    linear_combination f j * (∑ i ∈ s,f i) * ht

private theorem nilpotent {n k : ℕ} (hd : k ∣ n) : (n:ZMod (k^3))^3 = 0 := by
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hd 3

private theorem lift_zero {n k : ℕ} (hd : k ∣ n) {a : ℤ} (ha : (a:ZMod k)=0) :
    (n:ZMod (k^3))^2*(a:ZMod (k^3))=0 := by
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a k).mp ha
  obtain ⟨v,rfl⟩ := hd
  rw [hb,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  linear_combination (v:ZMod (k^3))^2*(b:ZMod (k^3))*nilpotent (dvd_refl k)

private def b (n j : ℕ) : ℤ := 4*(j:ℤ)*((j:ℤ)-n)
private def z (n j : ℕ) : ℤ := (((4:ZMod n)⁻¹*((j:ZMod n)⁻¹)^2).val:ℤ)

theorem primitive_expansion {n m k : ℕ} (hd : k ∣ n) (hm : n=2*m+1) :
    (∏ j ∈ half k m, ((n:ZMod (k^3))-2*j)^2) =
      (∏ j ∈ half k m, (b n j:ZMod (k^3))) *
        (1+(n:ZMod (k^3))^2*(∑ j ∈ half k m,(z k j:ZMod (k^3)))) := by
  let s := half k m
  let N : ZMod (k^3) := n
  let : NeZero k := ⟨fun h => by subst k; simp at hd; omega⟩
  have two : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have f4 : IsUnit (4:ZMod k) := by
    have hu := (ZMod.isUnit_iff_coprime 2 k).mpr (two.coprime_dvd_right hd)
    convert hu.pow 2 using 1
    norm_num
  have zn (j : ℕ) : (z k j:ZMod k) = (4:ZMod k)⁻¹*((j:ZMod k)⁻¹)^2 := by
    simp [z]
  have oneTerm (j : ℕ) (hj : j ∈ s) :
      (N-2*j)^2 = (b n j:ZMod (k^3))*(1+N^2*(z k j:ZMod (k^3))) := by
    have uj := (ZMod.isUnit_iff_coprime j k).mpr (mem_half.mp hj).2
    have hc : (((b n j*z k j-1:ℤ)):ZMod k)=0 := by
      push_cast
      rw [zn]
      have bj : (b n j:ZMod k)=4*(j:ZMod k)^2 := by
        simp [b,(ZMod.natCast_eq_zero_iff n k).mpr hd]; ring
      rw [bj]
      have h4 := ZMod.mul_inv_of_unit _ f4
      have hj' := ZMod.mul_inv_of_unit _ uj
      calc
        _ = (4*(4:ZMod k)⁻¹)*((j:ZMod k)*(j:ZMod k)⁻¹)^2-1 := by ring
        _ = 0 := by rw [h4,hj']; norm_num
    have hh := lift_zero hd hc
    push_cast at hh
    have ident : (N-2*j)^2=(b n j:ZMod (k^3))+N^2 := by
      simp only [N,b,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]; ring
    rw [ident]
    change N^2*((b n j:ZMod (k^3))*(z k j:ZMod (k^3))-1)=0 at hh
    linear_combination -hh
  have ht : (N^2)^2=0 := by
    have nil : N^3=0 := nilpotent hd
    linear_combination N*nil
  calc
    _ = ∏ j ∈ s, ((b n j:ZMod (k^3))*(1+N^2*(z k j:ZMod (k^3)))) :=
      prod_congr rfl oneTerm
    _ = _ := by
      rw [prod_mul_distrib,first_order s _ ht]

/-- Cai's primitive half-product identity, with all denominators cleared. -/
theorem primitive_product {n m k : ℕ} (hd : k ∣ n) (hm : n=2*m+1) :
    (∏ j ∈ half k m, ((j:ZMod (k^3))-n)) =
      4^(2*(half k m).card)*(∏ j ∈ half k m,(j:ZMod (k^3)))*
        (1+(n:ZMod (k^3))^2*(∑ j ∈ half k m,(z k j:ZMod (k^3)))) := by
  let s := half k m
  let N : ZMod (k^3) := n
  let U := ∏ j ∈ s,((j:ZMod (k^3))-N)
  let J := ∏ j ∈ s,(j:ZMod (k^3))
  let V := ∏ j ∈ s,(N-2*(j:ZMod (k^3)))
  have iU : IsUnit U := by
    apply (IsUnit.prod_iff).mpr
    intro j hj
    have bound := (mem_half.mp hj).1
    have cop := CaiLocal.coprime_reflect hd (by omega : j≤n) (mem_half.mp hj).2
    have u := (ZMod.isUnit_iff_coprime (n-j) (k^3)).mpr (cop.pow_right 3)
    rw [Nat.cast_sub (by omega)] at u
    change IsUnit ((j:ZMod (k^3))-(n:ZMod (k^3)))
    rw [←neg_sub]
    exact u.neg
  have ref := congrArg (fun x : ℕ => (x:ZMod (k^3))) (CaiLocal.reflected_product hd hm)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod] at ref
  have lhs (j : ℕ) (hj : j ∈ s) : ((n-2*j:ℕ):ZMod (k^3))=N-2*j := by
    have := (mem_half.mp hj).1; rw [Nat.cast_sub (by omega),Nat.cast_mul]; rfl
  have rhs (j : ℕ) (hj : j ∈ s) : ((n-j:ℕ):ZMod (k^3))= -( (j:ZMod (k^3))-N) := by
    have := (mem_half.mp hj).1; rw [Nat.cast_sub (by omega)]; ring
  have u2 : U^2=((2:ZMod (k^3))^s.card*V)^2 := by
    dsimp only [U,V]
    change (2:ZMod (k^3))^s.card*(∏ j ∈ s,((n-2*j:ℕ):ZMod (k^3)))=∏ j ∈ s,((n-j:ℕ):ZMod (k^3)) at ref
    rw [←prod_congr (s₁:=s) rfl lhs,ref]
    rw [←prod_pow,←prod_pow]
    apply prod_congr rfl
    intro j hj
    rw [rhs j hj,neg_sq]
  have e := CaiCorrection.primitive_expansion hd hm
  have form : V^2=(4:ZMod (k^3))^s.card*J*U*(1+N^2*(∑ j ∈ s,(z k j:ZMod (k^3)))) := by
    dsimp only [V,J,U,N]
    rw [←prod_pow,e]
    simp only [b,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_sub]
    rw [prod_mul_distrib,prod_mul_distrib,prod_const]
  have hp : ((2:ZMod (k^3))^s.card)^2 = (4:ZMod (k^3))^s.card := by
    rw [←pow_mul,mul_comm,pow_mul]; norm_num
  change U=4^(2*s.card)*J*(1+N^2*(∑ j ∈ s,(z k j:ZMod (k^3))))
  apply iU.mul_left_cancel
  calc
    U*U = U^2 := by ring
    _ = _ := by rw [u2,mul_pow,hp,form,show 2*s.card=s.card+s.card by omega,pow_add]; ring

end CaiCorrection

namespace CaiLocal
open Finset CaiMorley

theorem primitive_product {n m k : ℕ} (hd : k ∣ n) (hm : n=2*m+1) (h3 : Nat.Coprime 3 k) :
    (∏ j ∈ half k m, ((j:ZMod (k^3))-n)) =
      4^(2*(half k m).card)*(∏ j ∈ half k m,(j:ZMod (k^3))) := by
  let : NeZero k := ⟨fun h => by subst k; simp at hd; omega⟩
  have hz : ((∑ j ∈ half k m,CaiCorrection.z k j : ℤ):ZMod k)=0 := by
    simp only [Int.cast_sum,CaiCorrection.z,Int.cast_natCast,ZMod.natCast_zmod_val,←mul_sum,
      CaiLocal.inverse_squares hd hm h3,mul_zero]
  have hs := CaiCorrection.lift_zero hd hz
  rw [Int.cast_sum] at hs
  rw [CaiCorrection.primitive_product hd hm,hs]
  ring

end CaiLocal

namespace CaiLocal
open Finset CaiMorley

theorem clear {p q m k d : ℕ} (T : ℤ)
    (hu : ∀ j ∈ half k m, j.Coprime d)
    (hs : (A (p*q):ℚ) = (∏ j ∈ half k m, ratio (p*q) j)*(A q:ℚ))
    (hval : (∏ j ∈ half k m, ((j:ZMod d)-(p*q:ℕ))) =
      (T:ZMod d)*(∏ j ∈ half k m, (j:ZMod d))) :
    (A (p*q):ZMod d)=(T:ZMod d)*(A q:ZMod d) := by
  let s := half k m
  let J := ∏ j ∈ s,(j:ℤ)
  let U := ∏ j ∈ s,((j:ℤ)-(p*q:ℕ))
  have hn : (J:ℚ) ≠ 0 := by
    dsimp [J]
    rw [Int.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have := (mem_half.mp hj).1.1
    norm_cast; omega
  have hr : (A (p*q):ℚ)=(U:ℚ)/(J:ℚ)*(A q:ℚ) := by
    simpa only [s,U,J,ratio,prod_div_distrib,Int.cast_prod,Int.cast_sub,Int.cast_natCast] using hs
  have hint : A (p*q)*J = U*A q := by
    have h : (A (p*q):ℚ)*(J:ℚ)=(U:ℚ)*(A q:ℚ) := by rw [hr]; field_simp
    exact_mod_cast h
  have hU : (U:ZMod d)=(T:ZMod d)*(J:ZMod d) := by
    simpa only [U,J,s,Int.cast_prod,Int.cast_sub,Int.cast_natCast] using hval
  have hJ : IsUnit (J:ZMod d) := by
    dsimp only [J]
    rw [Int.cast_prod]
    apply IsUnit.prod_iff.mpr
    intro j hj
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hu j hj)
  have hc := congrArg (fun x : ℤ => (x:ZMod d)) hint
  simp only [Int.cast_mul,hU] at hc
  apply hJ.mul_left_cancel
  linear_combination hc

theorem decompose {p q r m : ℕ} (hp : p.Prime) (hr : 0<r) (hq : Odd q)
    (hm : p*q = 2*m+1) :
    (A (p*q):ℚ) = (∏ j ∈ half (p^r) m, ratio (p*q) j)*(A q:ℚ) ∧
    2*(half (p^r) m).card=q*(p-1) := by
  obtain ⟨b,hb⟩ := hq
  let s := half (p^r) m
  let v := multiples p b
  have memV (j : ℕ) : j∈v ↔ j∈Icc 1 m ∧ p∣j := multiple_range hp.pos hm hb
  have memS (j : ℕ) : j∈s ↔ j∈Icc 1 m ∧ ¬p∣j := by
    rw [mem_half,Nat.coprime_pow_right_iff hr,Nat.coprime_comm,hp.coprime_iff_not_dvd,mem_Icc]
  have sp : s ∪ v = Icc 1 m := by ext j; rw [mem_union,memS,memV]; tauto
  have dis : Disjoint s v := disjoint_left.mpr (fun j hj hv => ((memS j).mp hj).2 ((memV j).mp hv).2)
  have hc := congrArg Finset.card sp
  rw [card_union_of_disjoint dis,multiple_card hp.pos,Nat.card_Icc] at hc
  have hf := full_ratio hm
  rw [←sp,prod_union dis,multiple_ratio hp.pos hb] at hf
  refine ⟨hf.symm,?_⟩
  have one := hp.one_lt
  change 2*s.card=q*(p-1)
  rw [Nat.mul_sub_left_distrib,mul_one,mul_comm q p,hm]
  omega

/-- Deleting a single prime factor preserves the signed binomial modulo every power of it dividing n. -/
theorem delete_weak {p q r : ℕ} (hp : p.Prime) (hop : Odd p) (hq : Odd q)
    (hr : 0<r) (hd : p^r ∣ p*q) :
    (A (p*q):ZMod (p^r))=(A q:ZMod (p^r)) := by
  obtain ⟨m,hm⟩ := hop.mul hq
  have hs := (decompose hp hr hq hm).1
  have zero := (ZMod.natCast_eq_zero_iff (p*q) (p^r)).mpr hd
  have h := clear (1:ℤ) (fun j hj => (mem_half.mp hj).2) hs (by simp [zero])
  simpa only [Int.cast_one,one_mul] using h

/-- For an odd cofactor q and any prime p > 3 dividing p*q to order at least r,
delete p at precision p^(3r). The cofactor may have arbitrarily many prime factors. -/
theorem delete_cube {p q r : ℕ} (hp : p.Prime) (hl : 3<p) (hq : Odd q)
    (hr : 0<r) (hd : p^r ∣ p*q) :
    (A (p*q):ZMod ((p^r)^3))=4^(q*(p-1))*(A q:ZMod ((p^r)^3)) := by
  obtain ⟨m,hm⟩ := (hp.odd_of_ne_two (by omega)).mul hq
  obtain ⟨hs,hcard⟩ := decompose hp hr hq hm
  have h3 := ((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)).pow_right r
  have hu := CaiLocal.primitive_product hd hm h3
  rw [hcard] at hu
  have h := clear ((4:ℤ)^(q*(p-1))) (fun j hj => (mem_half.mp hj).2.pow_right 3) hs
    (by simpa only [Int.cast_pow,Int.cast_ofNat] using hu)
  simpa only [Int.cast_pow,Int.cast_ofNat] using h

theorem delete_test_iff {p q r : ℕ} (hp : p.Prime) (hl : 3<p) (hq : Odd q)
    (hr : 0<r) (hd : p^r ∣ p*q) :
    passes ((p^r)^3) (p*q) ↔ passes ((p^r)^3) q := by
  have ex : p*q-1=q*(p-1)+(q-1) := by
    obtain ⟨b,hb⟩ := hq
    have := hp.one_lt
    rw [Nat.mul_sub_left_distrib,mul_one,mul_comm q p]
    have := Nat.le_mul_of_pos_left q hp.pos
    omega
  have two := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have sq : IsUnit (2:ZMod ((p^r)^3)) := (ZMod.isUnit_iff_coprime _ _).mpr ((two.pow_right r).pow_right 3)
  have four : IsUnit (4:ZMod ((p^r)^3)) := by convert sq.pow 2 using 1; norm_num
  unfold passes
  rw [delete_cube hp hl hq hr hd,ex,pow_add]
  exact (four.pow _).mul_right_inj

/-- Exceptional prime 3: at every exponent ≥ 2 the signed coefficient is 16 modulo 27. -/
theorem three_residue (t : ℕ) : (A (3^(t+2)):ZMod 27)=16 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have odd : Odd (3^(t+2):ℕ) := (show Odd (3:ℕ) by decide).pow
    have hd : 3^3 ∣ 3*3^(t+2) := by
      rw [mul_comm,←pow_succ]; exact pow_dvd_pow _ (by omega)
    have h := delete_weak (by decide : Nat.Prime 3) (by decide) odd (by decide : 0<3) hd
    rw [show 3^(t+1+2)=3*3^(t+2) by ring]
    exact h.trans ih

theorem exclude_three_powers (t : ℕ) :
    ¬DigitProducts.MorleyMod ((3^(t+2))^3) (3^(t+2)) := by
  intro h
  have hd : 3^3 ∣ (3^(t+2))^3 := by rw [←pow_mul]; exact pow_dvd_pow 3 (by omega)
  have out := (passes_iff _ _).mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr hd))
  change (A (3^(t+2)):ZMod 27) = 4^(3^(t+2)-1) at out
  rw [three_residue] at out
  have eq : 4^(3^(t+2))=((4:ZMod 27)^9)^(3^t) := by
    rw [←pow_mul,pow_add]; congr 1; ring
  have e9 : (4:ZMod 27)^9=1 := by decide
  have pos : 0<3^(t+2) := by positivity
  have eq' : (4:ZMod 27)^((3:ℕ)^(t+2)-1)*4=1 := by
    rw [←pow_succ,show 3^(t+2)-1+1=3^(t+2) by omega,eq,e9,one_pow]
  rw [←out] at eq'
  exact (by decide : (16:ZMod 27)*4≠1) eq'

end CaiLocal

namespace CaiLocal
open CaiMorley MorleyComposite.ReciprocalCubes

theorem passes_dvd (m n : ℕ) : passes m n ↔ m ∣ D n := by
  rw [passes_iff,DigitProducts.MorleyMod,Int.modEq_iff_dvd,D,←Int.natCast_dvd_natCast,Int.dvd_natAbs]

/-- At each prime dividing an odd n, the modulus is the cube of its full power in n.
At p > 3 the smaller argument n / p suffices. -/
theorem local_criterion {n : ℕ} (ho : Odd n) :
    n^3 ∣ D n ↔ ∀ p : ℕ, p.Prime → p ∣ n →
      (p^(n.factorization p))^3 ∣ D (if p=3 then n else n/p) := by
  have hn : n≠0 := by obtain ⟨m,hm⟩ := ho; omega
  have reduce (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
      (p^(n.factorization p))^3 ∣ D n ↔
      (p^(n.factorization p))^3 ∣ D (if p=3 then n else n/p) := by
    split_ifs with h3
    · rfl
    · have eq := Nat.mul_div_cancel' hd
      have odd := ho
      rw [←eq] at odd
      have hq := (Nat.odd_mul.mp odd).2
      have hpodd := (Nat.odd_mul.mp odd).1
      have hl : 3<p := by
        obtain ⟨a,ha⟩ := hpodd
        have := hp.two_le
        omega
      have h := delete_test_iff (q:=n/p) hp hl hq (hp.factorization_pos_of_dvd hn hd)
        (eq.symm ▸ (Nat.ordProj_dvd n p))
      rw [eq,passes_dvd,passes_dvd] at h
      exact h
  constructor
  · intro h p hp hd
    exact (reduce p hp hd).mp ((pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 3).trans h)
  · intro h
    by_cases hz : D n=0
    · simp [hz]
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hn) hz).mp
    intro p hp
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases hd : p∣n
    · have u := (reduce p hp hd).mpr (h p hp hd)
      rw [←pow_mul,hp.pow_dvd_iff_le_factorization hz] at u
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end CaiLocal

namespace CaiTernary
open Finset CaiMorley CaiCorrection

private def f (k j : ℕ) : ZMod k := if ¬3∣j then ((j:ZMod k)⁻¹)^2 else 0
private def g (k j : ℕ) : ZMod k := if ¬3∣j then (j:ZMod k)^2 else 0

private theorem unit_sum (r : ℕ) :
    let k := 3^(r+1)
    ∑ j ∈ range k, f k j = ∑ j ∈ range k, g k j := by
  let k := 3^(r+1)
  let : NeZero k := ⟨by dsimp [k]; positivity⟩
  let s := (range k).filter (fun j => ¬3∣j)
  change ∑ j ∈ range k, f k j = ∑ j ∈ range k, g k j
  simp only [f,g]
  rw [←sum_filter,←sum_filter]
  change ∑ j ∈ s, ((j:ZMod k)⁻¹)^2 = ∑ j ∈ s, (j:ZMod k)^2
  let v (j : ℕ) := ((j:ZMod k)⁻¹).val
  have cop (j : ℕ) : IsUnit (j:ZMod k) ↔ ¬3∣j := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,
      (by decide : Nat.Prime 3).coprime_iff_not_dvd]
  have mv (j : ℕ) (hj : j∈s) : v j ∈ s := by
    have hu := (cop j).mpr (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (ZMod.val_lt _), (cop _).mp ?_⟩
    dsimp [v]
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_exists_inv.mpr ⟨_,ZMod.inv_mul_of_unit _ hu⟩
  have vv (j : ℕ) (hj : j∈s) : v (v j) = j := by
    have hu := (cop j).mpr (mem_filter.mp hj).2
    dsimp [v]
    rw [ZMod.natCast_zmod_val,ZMod.inv_eq_of_mul_eq_one _ _ _ (ZMod.inv_mul_of_unit _ hu)]
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)
  exact sum_bij' (fun j _ => v j) (fun j _ => v j) mv mv vv vv
    (fun j _ => by dsimp [v]; rw [ZMod.natCast_zmod_val])

private theorem blocks {R : Type*} [CommRing R] (F : ℕ → R) {k : ℕ}
    (period : ∀ u j, F (k*u+j)=F j) (u : ℕ) :
    ∑ j ∈ range (k*u), F j = (u:R)*(∑ j ∈ range k, F j) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_congr rfl (fun j _ => period u j)]
    push_cast; ring

private theorem square_sum (q k : ℕ) : ∑ j ∈ range (3*q),g k j = 6*(q:ZMod k)^3-q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,show 3*q+3=(3*q+1+1)+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    simp only [g,ite_not,if_pos (dvd_mul_right 3 q),if_neg (show ¬3∣3*q+1 by omega),
      if_neg (show ¬3∣3*q+1+1 by omega),Nat.cast_succ,Nat.cast_mul]
    ring

private theorem full_sum {n r : ℕ} (hd : 3^(r+1)∣n) (q : ℕ) (hq : n=3*q) :
    ∑ j ∈ range n, f (3^(r+1)) j = -(q:ZMod (3^(r+1))) := by
  let k := 3^(r+1)
  change ∑ j ∈ range n, f k j = -(q:ZMod k)
  obtain ⟨u,hu⟩ := hd
  have hdiv : 3∣k := dvd_pow_self 3 (by omega)
  have same (u j : ℕ) : 3∣k*u+j ↔ 3∣j := Nat.dvd_add_right (dvd_mul_of_dvd_left hdiv u)
  have pf (u j : ℕ) : f k (k*u+j)=f k j := by simp [f,same,Nat.cast_add,Nat.cast_mul]
  have pg (u j : ℕ) : g k (k*u+j)=g k j := by simp [g,same,Nat.cast_add,Nat.cast_mul]
  have cube : (6:ZMod k)*q^3=0 := by
    have hzero : (3:ZMod k)*q=0 := by
      rw [←Nat.cast_ofNat (R:=ZMod k),←Nat.cast_mul,←hq,ZMod.natCast_eq_zero_iff]
      exact ⟨u,hu⟩
    linear_combination 2*(q:ZMod k)^2*hzero
  calc
    _ = ∑ j ∈ range n, g k j := by rw [hu,blocks _ pf,blocks _ pg,unit_sum r]
    _ = _ := by rw [hq,square_sum,cube,zero_sub]

private theorem half_sum {n m r q : ℕ} (hd : 3^(r+1)∣n) (hm : n=2*m+1) (hq : n=3*q) :
    let k := 3^(r+1)
    2*(∑ j ∈ half k m, ((j:ZMod k)⁻¹)^2) = -(q:ZMod k) := by
  let k := 3^(r+1)
  have cop (j : ℕ) : j.Coprime k ↔ ¬3∣j := by
    rw [Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,(by decide : Nat.Prime 3).coprime_iff_not_dvd]
  have base : ∑ j ∈ range (m+1),f k j = ∑ j ∈ half k m,((j:ZMod k)⁻¹)^2 := by
    simp only [f,←sum_filter]
    congr 1
    ext j
    rw [mem_filter,mem_range,mem_half,cop]
    constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b⟩
  have flip {j : ℕ} (hj : j≤n) : f k (n-j)=f k j := by
    have iff : 3∣n-j ↔ 3∣j := by omega
    by_cases h : 3∣j
    · simp [f,h,iff]
    · have unit := (ZMod.isUnit_iff_coprime j k).mpr ((cop j).mpr h)
      have neg : (-(j:ZMod k))⁻¹ = -(j:ZMod k)⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        simpa using ZMod.mul_inv_of_unit _ unit
      simp [f,iff,h,Nat.cast_sub hj,(ZMod.natCast_eq_zero_iff n k).mpr hd,neg]
  have upper : ∑ j ∈ range m, f k (m+1+j) = ∑ j ∈ range (m+1),f k j := by
    rw [sum_range_succ' (f k) m,show f k 0=0 by simp [f],add_zero]
    rw [←sum_range_reflect (fun j => f k (j+1)) m]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show m+1+j=n-(m-1-j+1) by omega,flip (by omega)]
  have total := full_sum hd q hq
  rw [show n=m+1+m by omega,sum_range_add,upper,base] at total
  change 2*_ = _
  linear_combination total

/-- The correction at 3 is the closed factor 1+n³/3; its half-sum lift is n/3 modulo k. -/
theorem z_sum {n m r q : ℕ} (hd : 3^(r+1)∣n) (hm : n=2*m+1) (hq : n=3*q) :
    let k := 3^(r+1)
    ((∑ j ∈ half k m,z k j : ℤ):ZMod k)=q := by
  let k := 3^(r+1)
  let : NeZero k := ⟨by dsimp [k]; positivity⟩
  have h4 : IsUnit (4:ZMod k) := by
    have h2 := (ZMod.isUnit_iff_coprime 2 k).mpr ((by decide : Nat.Coprime 2 3).pow_right _)
    convert h2.pow 2 using 1; norm_num
  have h8 : IsUnit (8:ZMod k) := by
    have h2 := (ZMod.isUnit_iff_coprime 2 k).mpr ((by decide : Nat.Coprime 2 3).pow_right _)
    convert h2.pow 3 using 1; norm_num
  change ((∑ j ∈ half k m,z k j:ℤ):ZMod k) = q
  simp only [Int.cast_sum,z,Int.cast_natCast,ZMod.natCast_zmod_val,←mul_sum]
  have hh := half_sum hd hm hq
  have h0 : (3:ZMod k)*q=0 := by
    simpa only [hq,Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff n k).mpr hd
  apply h8.mul_left_cancel
  change (8:ZMod k)*(4⁻¹*_)=8*q
  calc
    _ = (4*(4:ZMod k)⁻¹)*(2*(∑ j ∈ half k m,((j:ZMod k)⁻¹)^2)) := by ring
    _ = _ := by rw [ZMod.mul_inv_of_unit _ h4,one_mul,hh]; linear_combination -3*h0

end CaiTernary

namespace CaiTernary
open Finset CaiMorley CaiCorrection CaiLocal

/-- Deletion at 3 has an extra factor 1+9q³, including repeated prime factors. -/
theorem delete_three {q r : ℕ} (hq : Odd q) (hr : 0<r) (hd : 3^r∣3*q) :
    (A (3*q):ZMod ((3^r)^3))=4^(2*q)*(1+9*(q:ZMod ((3^r)^3))^3)*(A q:ZMod ((3^r)^3)) := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
  let k := 3^(s+1)
  obtain ⟨m,hm⟩ := (show Odd (3:ℕ) by decide).mul hq
  obtain ⟨hs,hcard⟩ := decompose (by decide : Nat.Prime 3) (by omega : 0<s+1) hq hm
  let Z := ∑ j ∈ half k m,z k j
  have hz : (Z:ZMod k)=q := z_sum hd hm rfl
  have hh := CaiCorrection.lift_zero hd (a:=Z-(q:ℤ)) (by simp only [Int.cast_sub,Int.cast_natCast,hz,sub_self])
  have scaled : ((3*q:ℕ):ZMod (k^3))^2*(∑ j ∈ half k m,(z k j:ZMod (k^3)))=9*(q:ZMod (k^3))^3 := by
    simp only [Z,Int.cast_sub,Int.cast_natCast,Int.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    linear_combination hh
  have val := CaiCorrection.primitive_product hd hm
  change _=4^(2*(half k m).card)*_*(1+((3*q:ℕ):ZMod (k^3))^2*(∑ j ∈ half k m,(z k j:ZMod (k^3)))) at val
  rw [scaled,hcard,show q*(3-1)=2*q by omega] at val
  have h := clear ((4:ℤ)^(2*q)*(1+9*(q:ℤ)^3)) (fun j hj => (mem_half.mp hj).2.pow_right 3) hs
    (by push_cast at val ⊢; linear_combination val)
  simpa only [Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_one,Int.cast_natCast] using h

theorem three_test_iff {q r : ℕ} (hq : Odd q) (hr : 0<r) (hd : 3^r∣3*q) :
    passes ((3^r)^3) (3*q) ↔ (1+9*(q:ZMod ((3^r)^3))^3)*(A q:ZMod ((3^r)^3))=4^(q-1) := by
  obtain ⟨b,hb⟩ := hq
  have ex : 3*q-1=2*q+(q-1) := by omega
  have sq : IsUnit (2:ZMod ((3^r)^3)) := (ZMod.isUnit_iff_coprime _ _).mpr
    (((by decide : Nat.Coprime 2 3).pow_right r).pow_right 3)
  have four : IsUnit (4:ZMod ((3^r)^3)) := by convert sq.pow 2 using 1; norm_num
  unfold passes
  rw [delete_three ⟨b,hb⟩ hr hd,ex,pow_add,mul_assoc]
  exact (four.pow _).mul_right_inj

/-- Only smaller signed central binomial coefficients occur on the right, even at 3. -/
theorem all_cofactors {n : ℕ} (ho : Odd n) :
    passes (n^3) n ↔ ∀ p : ℕ, p.Prime → p∣n →
      let q := n/p
      let M := (p^(n.factorization p))^3
      (if p=3 then 1+9*(q:ZMod M)^3 else 1)*(A q:ZMod M)=4^(q-1) := by
  rw [passes_dvd,local_criterion ho]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro hd
  by_cases h : p=3
  · subst p
    have eq := Nat.mul_div_cancel' hd
    have hn : n≠0 := by obtain ⟨m,hm⟩ := ho; omega
    have odd := ho
    rw [←eq] at odd
    have result := three_test_iff (Nat.odd_mul.mp odd).2
      ((by decide : Nat.Prime 3).factorization_pos_of_dvd hn hd) (eq.symm ▸ (Nat.ordProj_dvd n 3))
    rw [eq,passes_dvd] at result
    simpa only [if_true] using result
  · simp only [if_neg h,one_mul,←passes_dvd,passes]

end CaiTernary

namespace CaiMorley

theorem higher_power_obstruction {p : ℕ} (hp : p.Prime) (hl : 3<p) (t : ℕ)
    (fails : ¬ DigitProducts.MorleyMod (p^6) p) :
    ¬ DigitProducts.MorleyMod ((p^(t+2))^3) (p^(t+2)) := by
  have descend (j : ℕ) : passes ((p^2)^3) (p^(j+1)) ↔ passes ((p^2)^3) p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : p^2∣p*p^(j+1) := by rw [mul_comm,←pow_succ]; exact pow_dvd_pow _ (by omega)
      have step := CaiLocal.delete_test_iff hp hl ((hp.odd_of_ne_two (by omega)).pow)
        (by decide : 0<2) hd
      rw [mul_comm p _,←pow_succ] at step
      exact step.trans ih
  intro full
  have hd : (p^2)^3 ∣ (p^(t+2))^3 := pow_dvd_pow_of_dvd (pow_dvd_pow _ (by omega)) 3
  have localPass := (passes_iff _ _).mpr (full.of_dvd (Int.natCast_dvd_natCast.mpr hd))
  have base := (passes_iff _ _).mp ((descend (t+1)).mp localPass)
  exact fails (by simpa only [←pow_mul] using base)
/-- The finite sixth-power screen excludes infinitely many composite powers. -/
theorem exclude_small_prime_powers {p : ℕ} (hp : p.Prime) (hl : 3<p) (hu : p≤8193) (t : ℕ) :
    ¬ DigitProducts.MorleyMod ((p^(t+2))^3) (p^(t+2)) := by
  apply higher_power_obstruction hp hl t
  intro h
  have fail := MorleyComposite.ReciprocalCubes.square_screen (hp.odd_of_ne_two (by omega)) (by omega) hu
  apply fail
  unfold DigitProducts.MorleyMod at h
  rw [Int.modEq_iff_dvd] at h
  rwa [MorleyComposite.ReciprocalCubes.D,←Int.natCast_dvd_natCast,Int.dvd_natAbs]

end CaiMorley

namespace CaiTernary
open CaiMorley CaiLocal

private def screen : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1,k,b,t =>
    decide (3 ∣ 2*k+1 ∨ 2*k+1=547 ∨
      (1+9*((2*k+1:ℕ):ZMod 27)^3)*((-1:ZMod 27)^k*(b:ZMod 27)) ≠ (t:ZMod 27)) &&
    screen fuel (k+1) (2*(2*k+1)*b/(k+1)) (16*t)

private theorem sound (fuel k : ℕ) (h : screen fuel k (k.centralBinom) (16^k)=true) :
    ∀ j, k≤j → j<k+fuel → ¬3∣2*j+1 →
    (1+9*((2*j+1:ℕ):ZMod 27)^3)*(A (2*j+1):ZMod 27)=4^((2*j+1)-1) → 2*j+1=547 := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    rw [screen,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨this,next⟩ := h
    intro j lo hi h3 hpass
    rcases eq_or_lt_of_le lo with eq|lt
    · subst j
      rcases this with div|eq|fail
      · exact (h3 div).elim
      · exact eq
      · exfalso
        apply fail
        simpa only [A,Nat.add_sub_cancel,show 2*k/2=k by omega,Nat.centralBinom,Int.cast_mul,
          Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,pow_mul,
          show (4:ZMod 27)^2=16 by decide] using hpass
    · rw [←Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _),
        mul_comm 16,←pow_succ] at next
      exact ih (k+1) next j (by omega) (by omega) h3 hpass

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small_screen : screen 4097 0 1 1=true := by decide +kernel

theorem ternary_screen {m : ℕ} (hm : Odd m) (small : m≤8193) (free : ¬3∣m)
    (test : (1+9*(m:ZMod 27)^3)*(A m:ZMod 27)=4^(m-1)) : m=547 := by
  obtain ⟨k,rfl⟩ := hm
  exact sound 4097 0 small_screen k (by omega) (by omega) free test

theorem ternary_stable {m r : ℕ} (hm : Odd m) (hr : 0<r) (t : ℕ) :
    passes ((3^r)^3) (3^(r+t)*m) ↔ passes ((3^r)^3) (3^r*m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let q := 3^(r+t)*m
    have qodd : Odd q := ((show Odd (3:ℕ) by decide).pow).mul hm
    have hd : 3^r∣q := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) m
    have zero : (q:ZMod ((3^r)^3))^3 = 0 := by
      rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow_of_dvd hd 3
    have step := three_test_iff qodd hr (dvd_mul_of_dvd_right hd 3)
    rw [zero,mul_zero,add_zero,one_mul] at step
    have ex : 3^(r+(t+1))*m=3*q := by dsimp [q]; rw [←Nat.add_assoc,pow_succ]; ring
    rw [ex]
    exact step.trans ih

private def coefficient : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*(2*k+1)*coefficient k/(k+1)

private theorem coefficient_eq (k : ℕ) : coefficient k=k.centralBinom := by
  induction k with
  | zero => rfl
  | succ k ih => rw [coefficient,ih,←Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exceptional_second :
    ¬ ((1+9*(1641:ZMod 729)^3)*(A 1641:ZMod 729)=4^1640) := by
  have hb : (1640:ℕ).choose 820=coefficient 820 := by rw [coefficient_eq,Nat.centralBinom]
  simp only [A,show (1641:ℕ)-1=1640 by decide,show (1640:ℕ)/2=820 by decide,hb,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  decide +kernel

set_option maxRecDepth 10000 in
/-- All positive ternary exponents are excluded when the odd, 3-free cofactor is at most 8193. -/
theorem exclude_ternary_family {m e : ℕ} (hm : Odd m) (small : m≤8193) (free : ¬3∣m) (he : 0<e) :
    ¬ passes ((3^e*m)^3) (3^e*m) := by
  intro full
  have weaken (r : ℕ) (hr : 0<r) (hle : r≤e) : passes ((3^r)^3) (3^r*m) := by
    have hd : (3^r)^3 ∣ (3^e*m)^3 := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) m) 3
    have smaller := (passes_iff _ _).mpr (((passes_iff _ _).mp full).of_dvd (Int.natCast_dvd_natCast.mpr hd))
    exact (ternary_stable hm hr (e-r)).mp (by rwa [show r+(e-r)=e by omega])
  have first : passes ((3^1)^3) (3*m) := by simpa only [pow_one] using weaken 1 (by decide) he
  have exc := ternary_screen hm small free ((three_test_iff hm (by decide : 0<1)
    (by simp : 3^1∣3*m)).mp first)
  subst m
  by_cases one : e=1
  · subst e
    have hd : (547^1)^3 ∣ (3^1*547)^3 := pow_dvd_pow_of_dvd (by simp) 3
    have h := (passes_iff _ _).mpr (((passes_iff _ _).mp full).of_dvd (Int.natCast_dvd_natCast.mpr hd))
    have step := delete_test_iff (by norm_num : Nat.Prime 547) (by decide) (by decide : Odd (3:ℕ))
      (by decide : 0<1) (by decide : 547^1∣547*3)
    exact (by unfold passes; decide +kernel : ¬ passes ((547^1)^3) 3) (step.mp (by simpa only [pow_one,mul_comm] using h))
  · have second := weaken 2 (by decide) (by omega)
    have step := three_test_iff (by decide : Odd (1641:ℕ)) (by decide : 0<2)
      (by decide : 3^2∣3*1641)
    exact exceptional_second (step.mp second)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- The exceptional cofactor actually passes the first ternary test. -/
theorem exceptional_first : (1+9*(547:ZMod 27)^3)*(A 547:ZMod 27)=4^546 := by
  have hb : (546:ℕ).choose 273=coefficient 273 := by rw [coefficient_eq,Nat.centralBinom]
  simp only [A,show (547:ℕ)-1=546 by decide,show (546:ℕ)/2=273 by decide,hb,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  decide +kernel

theorem ternary_bound {n : ℕ} (ho : Odd n) (full : passes (n^3) n) (hd : 3∣n) :
    8193 < n/3^(n.factorization 3) := by
  have hn : n≠0 := by obtain ⟨a,ha⟩ := ho; omega
  have eq := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
  have he := (by decide : Nat.Prime 3).factorization_pos_of_dvd hn hd
  have free := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn
  rw [←eq] at full ho
  by_contra! h
  exact exclude_ternary_family (Nat.odd_mul.mp ho).2 h free he full

end CaiTernary

namespace DigitProducts
private def value (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => p*value p ds+d
end DigitProducts

namespace MorleyWindows
open CaiMorley

private abbrev R (p : ℕ) := ZMod (p^3)

private def raw (p h : ℕ) : R p := (-1)^h*(h.centralBinom:R p)
private def amplitude (p h : ℕ) : R p := raw p h*(16:R p)⁻¹^h

private theorem unit_cast {p j : ℕ} (hp : p.Prime) (hj : ¬p∣j) : IsUnit (j:R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hj)).pow_right 3)

private theorem unit16 {p : ℕ} (hp : p.Prime) (odd : Odd p) : IsUnit (16:R p) := by
  have two := unit_cast (j:=2) hp (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    obtain ⟨a,ha⟩ := odd
    omega)
  convert two.pow 4 using 1
  norm_num

theorem amplitude_scale {p : ℕ} (hp : p.Prime) (odd : Odd p) (h : ℕ) :
    amplitude p h*(16:R p)^h=(A (2*h+1):R p) := by
  have inv := ZMod.inv_mul_of_unit _ (unit16 hp odd)
  simp only [amplitude,raw,A,Nat.add_sub_cancel,show 2*h/2=h by omega,Nat.centralBinom,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,mul_assoc,←mul_pow,inv,one_pow,mul_one]

theorem passes_index {p : ℕ} (hp : p.Prime) (odd : Odd p) (h : ℕ) :
    passes (p^3) (2*h+1) ↔ amplitude p h=1 := by
  unfold passes
  rw [←amplitude_scale hp odd h,Nat.add_sub_cancel,pow_mul,show (4:R p)^2=16 by norm_num]
  have cancel : amplitude p h*16^h=1*16^h ↔ amplitude p h=1 := ((unit16 hp odd).pow h).mul_left_inj
  simpa only [one_mul] using cancel

private def ratio (p : ℕ) (x : R p) (d : ℕ) : R p :=
  -2*(2*(x+d)+1)*(16:R p)⁻¹*(x+d+1)⁻¹

private def walk (p : ℕ) (x : R p) : ℕ → R p
  | 0 => 1
  | d+1 => walk p x d * ratio p x d

theorem succ_raw (p h : ℕ) :
    ((h:R p)+1)*raw p (h+1) = -2*(2*(h:R p)+1)*raw p h := by
  have hC := congrArg (fun a : ℕ => (a:R p)) (Nat.succ_mul_centralBinom_succ h)
  simp only [Nat.cast_mul,Nat.cast_succ] at hC
  simp only [raw,pow_succ]
  linear_combination -((-1:R p)^h)*hC

theorem walk_eq {p : ℕ} (hp : p.Prime) (h d : ℕ) (hd : d<p) :
    amplitude p (p*h+d) = amplitude p (p*h)*walk p ((p*h:ℕ):R p) d := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    let j := p*h+d
    have uj := unit_cast hp (j:=j+1) (by
      change ¬p∣p*h+d+1
      rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right p h)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hd)
    have inv := ZMod.mul_inv_of_unit _ uj
    rw [Nat.cast_succ] at inv
    have step : amplitude p (j+1)=amplitude p j*ratio p ((p*h:ℕ):R p) d := by
      have hh := succ_raw p j
      have e : (j:R p) = ((p*h:ℕ):R p)+d := by simp [j]
      unfold amplitude ratio
      simp only [←e,pow_succ (16:R p)⁻¹ j]
      calc
        _ = (((j:R p)+1)*raw p (j+1))*((j:R p)+1)⁻¹*((16:R p)⁻¹^j*16⁻¹) := by
          linear_combination -(raw p (j+1)*((16:R p)⁻¹^j*16⁻¹)) * inv
        _ = _ := by rw [hh]; ring
    change amplitude p (j+1)=_
    rw [step,walk,←mul_assoc,←ih (by omega)]

private theorem unit_walk {p : ℕ} (hp : p.Prime) (odd : Odd p) (h d : ℕ) (hd : d≤p/2) :
    IsUnit (walk p ((p*h:ℕ):R p) d) := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    apply (ih (by omega)).mul
    have h2 := unit_cast (j:=2) hp (by
      have two := hp.two_le
      obtain ⟨a,ha⟩ := odd
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have invUnit {x : R p} (hx : IsUnit x) : IsUnit x⁻¹ :=
      isUnit_iff_exists_inv.mpr ⟨x,ZMod.inv_mul_of_unit _ hx⟩
    have u1 := unit_cast (j:=2*(p*h+d)+1) hp (by
      rw [show 2*(p*h+d)+1=p*(2*h)+(2*d+1) by ring,Nat.dvd_add_right (dvd_mul_right p (2*h))]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have u2 := unit_cast (j:=p*h+d+1) hp (by
      rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right p h)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at u1 u2
    simpa only [ratio,Nat.cast_mul,Nat.cast_ofNat] using ((h2.neg.mul u1).mul (invUnit (unit16 hp odd))).mul (invUnit u2)

private def correction (p h : ℕ) : R p := if p=3 then 1+9*(2*(h:R p)+1)^3 else 1

private theorem center {p : ℕ} (hp : p.Prime) (odd : Odd p) (h : ℕ) :
    amplitude p (p*h+p/2)=correction p h*amplitude p h := by
  obtain ⟨b,hb⟩ := odd
  let q := 2*h+1
  have hq : Odd q := ⟨h,rfl⟩
  have hh : p/2=b := by omega
  have hi : p*q = 2*(p*h+p/2)+1 := by dsimp [q]; rw [hh,hb]; ring
  have step : (A (p*q):R p)=4^(q*(p-1))*correction p h*(A q:R p) := by
    by_cases three : p=3
    · rw [three]
      dsimp only [R]
      have u := CaiTernary.delete_three (q:=q) hq (by decide : 0<1) (by simp : 3^1∣3*q)
      simpa only [correction,if_true,pow_one,q,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        show (3:ℕ)-1=2 by decide,mul_comm (2*h+1) 2] using u
    · have hgt : 3<p := by have := hp.two_le; omega
      have u := CaiLocal.delete_cube hp hgt hq (by decide : 0<1) (by simp : p^1∣p*q)
      dsimp only [R]
      rw [pow_one p] at u
      simpa only [correction,if_neg three,mul_one] using u
  have pw (j : ℕ) : (16:R p)^j=4^(2*j) := by rw [pow_mul]; norm_num
  have ex : 2*(p*h+p/2)=q*(p-1)+2*h := by
    dsimp [q]; rw [hh,hb,show 2*b+1-1=2*b by omega]; ring
  apply ((unit16 hp ⟨b,hb⟩).pow (p*h+p/2)).mul_right_cancel
  rw [amplitude_scale hp ⟨b,hb⟩,←hi,step,pw,ex,pow_add,←pw h,←amplitude_scale hp ⟨b,hb⟩ h]
  ring

private def weight (p high digit : ℕ) : R p :=
  correction p high * walk p ((p*high:ℕ):R p) digit * (walk p ((p*high:ℕ):R p) (p/2))⁻¹

theorem digit_step {p : ℕ} (hp : p.Prime) (odd : Odd p) (h d : ℕ) (hd : d<p) :
    amplitude p (p*h+d) = amplitude p h*weight p h d := by
  have half_lt : p/2 < p := by have := hp.pos; omega
  have hc := center hp odd h
  rw [walk_eq hp h (p/2) half_lt] at hc
  have inv := ZMod.mul_inv_of_unit _ (unit_walk hp odd h (p/2) le_rfl)
  rw [walk_eq hp h d hd]
  unfold weight
  calc
    _ = (amplitude p (p*h)*walk p ((p*h:ℕ):R p) (p/2))*
        (walk p ((p*h:ℕ):R p) (p/2))⁻¹*walk p ((p*h:ℕ):R p) d := by
      linear_combination -(amplitude p (p*h)*walk p ((p*h:ℕ):R p) d)*inv
    _ = _ := by rw [hc]; ring

end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley

theorem periodic_weight (p h t d : ℕ) :
    weight p (h+p^2*t) d=weight p h d := by
  have zero : (p:R p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have x : ((p*(h+p^2*t):ℕ):R p)=((p*h:ℕ):R p) := by
    push_cast
    linear_combination (t:R p)*zero
  have corr : correction p (h+p^2*t)=correction p h := by
    by_cases three : p=3
    · subst p
      simp only [correction,if_true,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
      have z : (27:R 3)=0 := by decide
      linear_combination (18*(2*(h:R 3)+1)^2*(t:R 3)+324*(2*(h:R 3)+1)*(t:R 3)^2+1944*(t:R 3)^3)*z
    · simp [correction,three]
  simp only [weight,x,corr]

private def first : List ℕ → ℕ
  | [] => 0
  | a::_ => a

private def second : List ℕ → ℕ
  | _::b::_ => b
  | _ => 0

theorem local_weight (p : ℕ) (ds : List ℕ) (d : ℕ) :
    weight p (value p ds) d=weight p (p*second ds+first ds) d := by
  rcases ds with _|⟨a,bs⟩
  · simp [value,first,second]
  rcases bs with _|⟨b,cs⟩
  · simp [value,first,second]
  change weight p (p*(p*value p cs+b)+a) d=weight p (p*b+a) d
  rw [show p*(p*value p cs+b)+a=(p*b+a)+p^2*value p cs by ring,periodic_weight]
end MorleyWindows

namespace MorleyWindows
open Finset CaiMorley

private def block (p t : ℕ) := ∏ j ∈ Icc 1 (p-1), (p*t+j)
private def blocks (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => blocks p t*block p t

private theorem telescoping (x k : ℕ) :
    (x+k).factorial=x.factorial*∏ j ∈ Icc 1 k,(x+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.factorial_succ,ih,Finset.prod_Icc_succ_top (by omega : 1≤k+1)]
    ring

private theorem split_factorial {p : ℕ} (pos : 0<p) (t : ℕ) :
    (p*t).factorial=p^t*t.factorial*blocks p t := by
  induction t with
  | zero => simp [blocks]
  | succ t ih =>
    have step := telescoping (p*t) (p-1)
    rw [Nat.mul_succ,show p*t+p=p*t+(p-1)+1 by omega,Nat.factorial_succ,step,ih,
      Nat.factorial_succ,pow_succ,blocks,block]
    rw [show p*t+(p-1)+1=p*t+p by omega]
    ring

private theorem mirror {p m t : ℕ} (form : p=2*m+1) :
    block p t=∏ j ∈ Icc 1 m,(p*t+j)*(p*t+(p-j)) := by
  let lower := Icc 1 m
  let upper := lower.image (fun j => p-j)
  have covers : lower ∪ upper=Icc 1 (p-1) := by
    ext j
    simp only [lower,upper,mem_union,mem_image,mem_Icc]
    constructor
    · rintro (hj|⟨b,hb,rfl⟩) <;> omega
    · intro hj
      by_cases small : j ≤ m
      · exact Or.inl ⟨by omega,small⟩
      · exact Or.inr ⟨p-j,⟨by omega,by omega⟩,by omega⟩
  have dis : Disjoint lower upper := by
    apply disjoint_left.mpr
    intro j hj hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have := mem_Icc.mp hb
    have := mem_Icc.mp hj
    omega
  have inject : Set.InjOn (fun j : ℕ => p-j) lower := by
    intro i hi j hj eq
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    dsimp at eq
    omega
  rw [block,←covers,prod_union dis]
  dsimp only [upper]
  rw [prod_image inject,←prod_mul_distrib]

private theorem linear_product {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R) {v : R} (nil : v^2=0) :
    (∏ j ∈ s,(1+v*f j))=1+v*(∑ j ∈ s,f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,sum_insert hj,ih]; linear_combination f j*(∑ i ∈ s,f i)*nil

private theorem lift {p : ℕ} {a : ℤ} (h : (a:ZMod p)=0) :
    (p:R p)^2*(a:R p)=0 := by
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
  have z : (p:R p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [hv,Int.cast_mul,Int.cast_natCast]
  linear_combination (v:R p)*z

/-- Each complete block of units has the same product modulo p³. -/
theorem block_constant {p : ℕ} (hp : p.Prime) (gt : 3<p) (t : ℕ) :
    (block p t:R p)=(block p 0:R p) := by
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  let s := Icc 1 m
  let f (j : ℕ) : ℤ := (-((j:ZMod p)⁻¹)^2).val
  have hf (j : ℕ) : (f j:ZMod p) = -((j:ZMod p)⁻¹)^2 := by simp [f]
  have hs : CaiMorley.half p m=s := by
    ext j
    rw [mem_half,mem_Icc]
    constructor
    · exact And.left
    · intro h
      exact ⟨h,Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))⟩
  have h3 := (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
  have sum0 := CaiLocal.inverse_squares (dvd_refl p) hm h3
  rw [hs] at sum0
  have hz : ((∑ j ∈ s,f j:ℤ):ZMod p)=0 := by
    simp only [Int.cast_sum,hf,sum_neg_distrib,sum0,neg_zero]
  have sum := lift hz
  rw [Int.cast_sum] at sum
  let v : R p := (p:R p)^2*t*((t:R p)+1)
  have vanished : v*(∑ j ∈ s,(f j:R p))=0 := by
    dsimp only [v]; linear_combination (t:R p)*((t:R p)+1)*sum
  have nil : v^2=0 := by
    have z : (p:R p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
    dsimp only [v]; linear_combination (p:R p)*(t:R p)^2*((t:R p)+1)^2*z
  let b (j : ℕ) : ℤ := (j:ℤ)*(p-j:ℕ)
  have term (j : ℕ) (hj : j∈s) :
      (((p*t+j)*(p*t+(p-j)):ℕ):R p)=(b j:R p)*(1+v*(f j:R p)) := by
    have bounds := mem_Icc.mp hj
    have cop := (mem_half.mp (hs.symm ▸ hj)).2
    have prod := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime j p).mpr cop)
    have hB : (b j:ZMod p)= -(j:ZMod p)^2 := by
      simp only [b,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_sub (by omega : j≤p),ZMod.natCast_self]; ring
    have unit : ((b j*f j-1:ℤ):ZMod p)=0 := by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_one,hB,hf,neg_mul_neg,←mul_pow,prod]; norm_num
    have hh := lift unit
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_one] at hh
    have ident : (((p*t+j)*(p*t+(p-j)):ℕ):R p)=(b j:R p)+v := by
      simp only [b,v,Nat.cast_mul,Nat.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_sub (by omega : j≤p)]; ring
    rw [ident]
    dsimp only [v]
    linear_combination -((t:R p)*((t:R p)+1))*hh
  rw [mirror (t:=t) hm,mirror (t:=0) hm,Nat.cast_prod,Nat.cast_prod]
  change (∏ j ∈ s,(((p*t+j)*(p*t+(p-j)):ℕ):R p))=_
  rw [prod_congr rfl term,prod_mul_distrib,linear_product s _ nil,vanished,add_zero,mul_one]
  simp only [b,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_zero,zero_add,s]

private theorem blocks_const {p : ℕ} (hp : p.Prime) (gt : 3<p) (t : ℕ) :
    (blocks p t:R p)=(block p 0:R p)^t := by
  induction t with
  | zero => simp [blocks]
  | succ t ih => simp only [blocks,Nat.cast_mul,ih,block_constant hp gt t,pow_succ (block p 0:R p) t]

private theorem cancel_factorials {p : ℕ} (hp : p.Prime) (h : ℕ) :
    (p*h).centralBinom*(blocks p h)^2=h.centralBinom*blocks p (2*h) := by
  have eq (m : ℕ) : m.centralBinom*m.factorial^2=(2*m).factorial := by
    have t := Nat.choose_mul_factorial_mul_factorial (n:=2*m) (k:=m) (by omega)
    rw [show 2*m-m=m by omega] at t
    simpa only [Nat.centralBinom,pow_two,mul_assoc] using t
  have lhs := eq (p*h)
  rw [show 2*(p*h)=p*(2*h) by ring,split_factorial hp.pos,split_factorial hp.pos,←eq h,
    show 2*h=h+h by omega,pow_add] at lhs
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (mul_pos (pow_pos hp.pos _) (Nat.factorial_pos h)) 2 : 0<(p^h*h.factorial)^2)
  calc
    _ = (p*h).centralBinom*(p^h*h.factorial*blocks p h)^2 := by ring
    _ = _ := by rw [lhs]; rw [show h+h=2*h by omega]; ring

/-- The central case of the Jacobsthal congruence, including h divisible by p. -/
theorem central_scale {p : ℕ} (hp : p.Prime) (gt : 3<p) (h : ℕ) :
    ((p*h).centralBinom:R p)=(h.centralBinom:R p) := by
  have cu := congrArg (fun a : ℕ => (a:R p)) (cancel_factorials hp h)
  simp only [Nat.cast_mul,Nat.cast_pow,blocks_const hp gt,show 2*h=h+h by omega,pow_add,←pow_two] at cu
  have unit : IsUnit (block p 0:R p) := by
    rw [block,Nat.cast_prod]
    apply IsUnit.prod_iff.mpr
    intro j hj
    have b := mem_Icc.mp hj
    simp only [mul_zero,zero_add]
    apply (ZMod.isUnit_iff_coprime j (p^3)).mpr
    exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))).pow_right _
  exact ((unit.pow h).pow 2).mul_right_cancel cu

end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley

private def adjacent : List ℕ → ℕ
  | [] => 0
  | d::ds => d*first ds + adjacent ds

private def distanceTwo : List ℕ → ℕ
  | [] => 0
  | d::ds => d*second ds + distanceTwo ds

private def shape (p a b : ℕ) : R p :=
  1+(p:R p)*a+(p:R p)^2*((b:R p)-a+(a.choose 2:R p))

private theorem vanished (p : ℕ) : (p:R p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem vanish4 (p : ℕ) : (p:R p)^4=0 := by rw [pow_succ,vanished,zero_mul]

private theorem signed_scale {p : ℕ} (hp : p.Prime) (gt : 3<p) (h : ℕ) :
    raw p (p*h)=raw p h := by
  have odd := hp.odd_of_ne_two (by omega)
  simp only [raw,pow_mul,odd.neg_one_pow,central_scale hp gt]

private theorem append_one {p : ℕ} (hp : p.Prime) (gt : 3<p) (h : ℕ) :
    raw p (p*h+1) = -2*(1+(p:R p)*h-((p:R p)*h)^2)*raw p h := by
  have hp0 : ¬p∣p*h+1 := by rw [Nat.dvd_add_right (dvd_mul_right p h)]; exact hp.not_dvd_one
  have unit := (ZMod.isUnit_iff_coprime (p*h+1) (p^3)).mpr ((Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hp0)).pow_right 3)
  apply unit.mul_left_cancel
  have eq := succ_raw p (p*h)
  rw [signed_scale hp gt] at eq
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at eq ⊢
  linear_combination eq - 2*(h:R p)^3*raw p h*vanished p

private theorem high_cast (p : ℕ) (ds : List ℕ) :
    (p:R p)*(value p ds:R p) = (p:R p)*(first ds)+(p:R p)^2*(second ds) := by
  rcases ds with _|⟨a,bs⟩
  · simp [value,first,second]
  rcases bs with _|⟨b,cs⟩
  · simp [value,first,second]
  simp only [value,first,second,Nat.cast_add,Nat.cast_mul]
  linear_combination (value p cs:R p)*vanished p

private theorem first_bit (ds : List ℕ) (hd : ∀ d ∈ ds,d≤1) : first ds=0 ∨ first ds=1 := by
  cases ds with
  | nil => exact Or.inl rfl
  | cons d ds => have h := hd d (by simp); change d=0 ∨ d=1; omega

private theorem one_factor (p : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds,d≤1) :
    1+(p:R p)*(value p ds:R p)-((p:R p)*(value p ds:R p))^2 =
    1+(p:R p)*(first ds)+(p:R p)^2*((second ds:R p)-first ds) := by
  rw [high_cast]
  rcases first_bit ds hd with h|h <;> rw [h] <;> push_cast <;> ring_nf <;>
    simp [vanished,vanish4]

private theorem add_shape (p a b i j : ℕ) (hi : i=0 ∨ i=1) :
    (1+(p:R p)*i+(p:R p)^2*((j:R p)-i))*shape p a b=shape p (i+a) (j+b) := by
  obtain rfl|rfl := hi
  · simp only [shape,Nat.cast_zero,Nat.cast_add,zero_add]
    ring_nf
    simp [vanished,vanish4]
  · have eq : (1+a).choose 2=a+a.choose 2 := by rw [add_comm 1 a,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [shape,eq,Nat.cast_add,Nat.cast_one]
    ring_nf
    simp [vanished,vanish4]

/-- At every prime above 3 the signed binomial depends only on the digit weight, adjacent pairs
and pairs two positions apart. Includes all possible gap lengths and all binary weights. -/
theorem signed_binary {p : ℕ} (hp : p.Prime) (gt : 3<p) (ds : List ℕ)
    (hd : ∀ d ∈ ds,d≤1) :
    raw p (value p ds)=(-2:R p)^ds.sum*shape p (adjacent ds) (distanceTwo ds) := by
  induction ds with
  | nil => simp [value,raw,shape,adjacent,distanceTwo,Nat.centralBinom]
  | cons d ds ih =>
    have tail (a : ℕ) (ha : a∈ds) := hd a (by simp [ha])
    have e := ih tail
    rcases (show d=0 ∨ d=1 by have := hd d (by simp); omega) with rfl|rfl
    · simpa only [value,adjacent,distanceTwo,List.sum_cons,zero_mul,Nat.add_zero,zero_add,signed_scale hp gt] using e
    · simp only [value,adjacent,distanceTwo,one_mul,List.sum_cons,pow_add,pow_one]
      rw [append_one hp gt,one_factor p ds tail,e,←add_shape p _ _ _ _ (first_bit ds tail)]
      ring

private theorem stable16 {p : ℕ} (hp : p.Prime) (gt : 3<p) :
    ((16:R p)^(p^2))^p=(16:R p)^(p^2) := by
  have co2 := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hc : Nat.Coprime 16 (p^3) := by convert (co2.pow_left 4).pow_right 3 using 1
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  rw [Nat.totient_prime_pow_succ hp 2] at e
  push_cast at e
  have eq : p^2*p=p^2*(p-1)+p^2 := by
    conv_lhs => rhs; rw [←Nat.sub_add_cancel (by have := hp.pos; omega : 1≤p)]
    ring
  rw [←pow_mul,eq,pow_add,e,one_mul]

private theorem stable_power {p : ℕ} {u : R p} (h : u^p=u) (ds : List ℕ) :
    u^(value p ds)=u^ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [value,List.sum_cons,pow_add,pow_mul,h,ih,pow_add,mul_comm]

theorem power_binary {p : ℕ} (hp : p.Prime) (gt : 3<p) (ds : List ℕ) :
    (16:R p)^(value p ds)=16^(first ds)*(16^p)^(second ds)*(16^(p^2))^((ds.drop 2).sum) := by
  rcases ds with _|⟨a,bs⟩
  · simp [value,first,second]
  rcases bs with _|⟨b,cs⟩
  · simp [value,first,second]
  simp only [value,first,second,List.drop_succ_cons,List.drop_zero,Nat.mul_add]
  rw [show p*(p*value p cs)=p^2*value p cs by ring,pow_add,pow_add,pow_mul,pow_mul,
    stable_power (stable16 hp gt)]
  ring
end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley

theorem cofactor_binary_test {p : ℕ} (hp : p.Prime) (gt : 3<p) (ds : List ℕ)
    (hd : ∀ d ∈ ds,d≤1) :
    passes (p^3) (2*value p ds+1) ↔
      (-2:R p)^ds.sum*shape p (adjacent ds) (distanceTwo ds)=
        16^(first ds)*(16^p)^(second ds)*(16^(p^2))^((ds.drop 2).sum) := by
  simp only [passes,A,Nat.add_sub_cancel,show 2*value p ds/2=value p ds by omega,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,pow_mul,
    show (4:R p)^2=16 by norm_num]
  change raw p (value p ds)=16^(value p ds) ↔ _
  rw [signed_binary hp gt ds hd, power_binary hp gt]

private theorem fold_value (p : ℕ) (ds : List ℕ) :
    ds.foldr (fun d h => p*h+d) 0=value p ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons,value,ih]

private theorem first_head (ds : List ℕ) : first ds=ds.headD 0 := by cases ds <;> rfl
private theorem second_head (ds : List ℕ) : second ds=ds.tail.headD 0 := by
  cases ds with
  | nil => rfl
  | cons d ds => cases ds <;> rfl

private theorem adjacent_zip (ds : List ℕ) : adjacent ds=(ds.zipWith (·*·) ds.tail).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp [adjacent,first]
    | cons e es => simpa [adjacent,first,List.zipWith] using congrArg (fun x => d*e+x) ih

private theorem distance_zip (ds : List ℕ) : distanceTwo ds=(ds.zipWith (·*·) (ds.drop 2)).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases ds with
    | nil => simp [distanceTwo,second]
    | cons e es =>
      cases es with
      | nil => simp [distanceTwo,second]
      | cons f fs => simpa [distanceTwo,second,List.zipWith] using congrArg (fun x => d*f+x) ih

private def binaryGuard (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 3<p → p∣n → ∀ ds : List ℕ,
    (∀ d ∈ ds, d≤1) → n/p=2*(ds.foldr (fun d h => p*h+d) 0)+1 →
      let A : ℕ := (ds.zipWith (·*·) ds.tail).sum
      let B : ℕ := (ds.zipWith (·*·) (ds.drop 2)).sum
      (-2:ZMod (p^3))^ds.sum *
        (1+(p:ZMod (p^3))*A+(p:ZMod (p^3))^2*((B:ZMod (p^3))-A+A.choose 2)) =
        16^(ds.headD 0)*(16^p)^(ds.tail.headD 0)*(16^(p^2))^((ds.drop 2).sum)

theorem cofactor_guard {n : ℕ} (ho : Odd n) (full : passes (n^3) n) : binaryGuard n := by
  intro p hp gt hd ds binary index
  rw [fold_value] at index
  have eq := Nat.mul_div_cancel' hd
  have odd : Odd (n/p) := (Nat.odd_mul.mp (by simpa only [eq] using ho : Odd (p*(n/p)))).2
  have div : p^3 ∣ n^3 := pow_dvd_pow_of_dvd hd 3
  have localPass := (passes_iff _ _).mpr (((passes_iff _ _).mp full).of_dvd (Int.natCast_dvd_natCast.mpr div))
  have lift := CaiLocal.delete_test_iff (q:=n/p) hp gt odd (by decide : 0<1) (by simp : p^1 ∣ p*(n/p))
  simp only [pow_one,eq] at lift
  have test := lift.mp localPass
  rw [index] at test
  simpa only [shape,adjacent_zip,distance_zip,first_head,second_head] using
    (cofactor_binary_test hp gt ds binary).mp test

end MorleyWindows

namespace MorleyWindows
private abbrev Bit := Fin 2
private abbrev Table (p : ℕ) := Bit → Bit → Bit → R p
namespace Certificates
private def p3 : Table 3 := fun a b d => (if a.val=0 then (if b.val=0 then (if d.val=0 then 1 else 10) else (if d.val=0 then 19 else 10)) else (if b.val=0 then (if d.val=0 then 7 else 1) else (if d.val=0 then 25 else 1)))

set_option maxHeartbeats 0 in

set_option maxRecDepth 200000 in

theorem weights_3 : ∀ a b d : Bit, p3 a b d = weight 3 (3*b.val+a.val) d.val := by decide +kernel
end Certificates
end MorleyWindows

namespace MorleyWindows
open CaiMorley DigitProducts

theorem ternary_tower (a h : ℕ) :
    passes 27 (3^(a+1)*(2*h+1)) ↔ correction 3 h*amplitude 3 h=1 := by
  let q := 2*h+1
  have odd : Odd q := ⟨h,rfl⟩
  have stable := CaiTernary.ternary_stable odd (by decide : 0<1) a
  change passes 27 (3^(a+1)*q) ↔ _
  rw [show a+1=1+a by omega]
  constructor
  · intro test
    have low : passes 27 (3*q) := by simpa only [pow_one,show (3:ℕ)^3=27 by decide] using stable.mp test
    have eq := (CaiTernary.three_test_iff odd (by decide : 0<1) (by simp : 3^1∣3*q)).mp low
    apply ((show IsUnit (16:R 3) by decide).pow h).mul_right_cancel
    rw [mul_assoc,amplitude_scale (by decide) (by decide),one_mul]
    simpa only [correction,if_true,q,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.add_sub_cancel,
      pow_mul,show (4:R 3)^2=16 by decide] using eq
  · intro eq
    apply stable.mpr
    change passes 27 (3*q)
    apply (CaiTernary.three_test_iff odd (by decide : 0<1) (by simp : 3^1∣3*q)).mpr
    have hh := congrArg (fun x : R 3 => x*16^h) eq
    rw [mul_assoc,amplitude_scale (by decide) (by decide),one_mul] at hh
    simpa only [correction,if_true,q,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.add_sub_cancel,
      pow_mul,show (4:R 3)^2=16 by decide] using hh
end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley Certificates

private theorem scale3 (h : ℕ) : amplitude 3 h*16^h=raw 3 h := by
  simpa only [A,Nat.add_sub_cancel,show 2*h/2=h by omega,Int.cast_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.centralBinom,raw] using
    amplitude_scale (p:=3) (by decide) (by decide) h

private theorem low_exponent (ds : List ℕ) : value 3 ds=
    (3*second ds+first ds)+9*value 3 (ds.drop 2) := by
  rcases ds with _|⟨a,bs⟩
  · rfl
  rcases bs with _|⟨b,cs⟩
  · simp [value,first,second]
  simp only [value,first,second,List.drop_succ_cons,List.drop_zero]
  ring

theorem ternary_power (ds : List ℕ) : (16:R 3)^(value 3 ds)=16^(3*second ds+first ds) := by
  rw [low_exponent ds,pow_add,pow_mul,show (16:R 3)^9=1 by decide,one_pow,mul_one]

private theorem raw_table : ∀ a b d : Bit,
    p3 a b d*(16:R 3)^(2*(3*b.val+a.val)+d.val)=
    (-2:R 3)^d.val*(1+9*a.val)*
      (1+3*(d.val*a.val:ℕ)+9*((d.val*b.val:ℕ)-(d.val*a.val:ℕ):R 3)) := by decide +kernel

private theorem raw3_step (ds : List ℕ) (d : ℕ) (hd : d≤1) (binary : ∀ a∈ds, a≤1) :
    raw 3 (3*value 3 ds+d)=raw 3 (value 3 ds)*
      ((-2:R 3)^d*(1+9*first ds)*
        (1+3*(d*first ds:ℕ)+9*((d*second ds:ℕ)-(d*first ds:ℕ):R 3))) := by
  have ha : first ds≤1 := by cases ds with
    | nil => decide
    | cons a xs => exact binary a (by simp)
  have hb : second ds≤1 := by
    rcases ds with _|⟨a,xs⟩; · decide
    rcases xs with _|⟨b,ys⟩; · exact Nat.zero_le _
    exact binary b (by simp)
  let a : Bit := ⟨first ds,by omega⟩
  let b : Bit := ⟨second ds,by omega⟩
  let bit : Bit := ⟨d,by omega⟩
  have val := raw_table a b bit
  rw [weights_3] at val
  dsimp only [a,b,bit] at val
  rw [←scale3, digit_step (by decide : Nat.Prime 3) (by decide) _ d (by omega),local_weight]
  rw [show 3*value 3 ds+d=value 3 ds+(2*value 3 ds+d) by omega,pow_add]
  rw [show (16:R 3)^(2*value 3 ds+d)=16^(2*(3*second ds+first ds)+d) by
    simp only [pow_add,mul_comm 2 (value 3 ds),mul_comm 2 (3*second ds+first ds),pow_mul,ternary_power ds]]
  rw [←val,←scale3]
  ring

private theorem extend (a b i j : ℕ) (hi : i=0 ∨ i=1) :
    (1+3*(i:R 3)+9*((j:R 3)-i))*shape 3 a b=shape 3 (i+a) (j+b) := by
  have z : (27:R 3)=0 := by decide
  obtain rfl|rfl := hi
  · simp only [shape,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_add,mul_zero,add_zero,
      zero_add,sub_zero]
    linear_combination ((j:R 3)*a+3*(j:R 3)*((b:R 3)-a+a.choose 2))*z
  · have eq : (1+a).choose 2=a+a.choose 2 := by rw [add_comm 1 a,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [shape,eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linear_combination (((b:R 3)-a+a.choose 2)+((j:R 3)-1)*a+3*((j:R 3)-1)*((b:R 3)-a+a.choose 2))*z

private theorem join9 (a b : ℕ) : (1+9*(a:R 3))*(1+9*(b:R 3))=1+9*((a+b:ℕ):R 3) := by
  rw [Nat.cast_add]
  linear_combination 3*(a:R 3)*b*(by decide : (27:R 3)=0)

private theorem sum_parts (ds : List ℕ) : first ds+ds.tail.sum=ds.sum := by cases ds <;> rfl

/-- All ternary binary words, with the correction forced by complete blocks of three. -/
theorem signed_ternary (ds : List ℕ) (binary : ∀ d ∈ ds, d≤1) :
    raw 3 (value 3 ds)=(-2:R 3)^ds.sum*shape 3 (adjacent ds) (distanceTwo ds)*
      (1+9*(ds.tail.sum:R 3)) := by
  induction ds with
  | nil => simp [value,raw,shape,adjacent,distanceTwo,Nat.centralBinom]
  | cons d ds ih =>
    have hd := binary d (by simp)
    have tail (x : ℕ) (hx : x∈ds) := binary x (by simp [hx])
    have ha : first ds≤1 := by cases ds with
      | nil => decide
      | cons a xs => exact tail a (by simp)
    have hi : d*first ds=0 ∨ d*first ds=1 := by
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
      · exact Or.inl (zero_mul _)
      · rw [one_mul]; exact Nat.le_one_iff_eq_zero_or_eq_one.mp ha
    rw [value,raw3_step ds d hd tail,ih tail]
    simp only [List.sum_cons,List.tail_cons,adjacent,distanceTwo,pow_add]
    rw [←extend _ _ _ _ hi,←sum_parts ds,←join9]
    ring

theorem ternary_formula_test (a : ℕ) (ds : List ℕ) (binary : ∀ d∈ds,d≤1) :
    passes 27 (3^(a+1)*(2*value 3 ds+1)) ↔
      (1+9*(2*(first ds:R 3)+1)^3)*(-2:R 3)^ds.sum*shape 3 (adjacent ds) (distanceTwo ds)*
        (1+9*(ds.tail.sum:R 3))=16^(3*second ds+first ds) := by
  rw [ternary_tower]
  let h := value 3 ds
  have unit : IsUnit (16:R 3) := by decide
  have can : (correction 3 h*amplitude 3 h)*16^h=1*16^h ↔ correction 3 h*amplitude 3 h=1 :=
    (unit.pow h).mul_left_inj
  change correction 3 h*amplitude 3 h=1 ↔ _
  rw [←can,mul_assoc,scale3,one_mul]
  change correction 3 (value 3 ds)*raw 3 (value 3 ds)=16^(value 3 ds) ↔ _
  rw [signed_ternary ds binary,ternary_power]
  have low : correction 3 (value 3 ds)=correction 3 (first ds) := by
    cases ds with
    | nil => rfl
    | cons d ds =>
      simp only [value,first,correction,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      let x : R 3 := value 3 ds
      let y : R 3 := 2*d+1
      linear_combination (6*x*y^2+36*x^2*y+72*x^3)*(by decide : (27:R 3)=0)
  rw [low]
  simp only [correction,if_true,mul_assoc]

end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley

private theorem adjacent_le (ds : List ℕ) (binary : ∀ d ∈ ds,d≤1) : adjacent ds≤ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have tail (x : ℕ) (hx : x∈ds) := binary x (by simp [hx])
    have low : first ds≤1 := by cases ds with
      | nil => decide
      | cons x xs => exact tail x (by simp)
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left d low) (ih tail)

private theorem choose_mod (k : ℕ) : (k.choose 2:R 3)=14*(k:R 3)*((k:R 3)-1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    linear_combination -(k:R 3)*(by decide : (27:R 3)=0)

private theorem neg_two_pow (w : ℕ) : (-2:R 3)^w=1-3*(w:R 3)+9*(w.choose 2:R 3) := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    push_cast
    linear_combination -(w.choose 2:R 3)*(by decide : (27:R 3)=0)

private theorem exponent_low (a b : ℕ) (ha : a≤1) (hb : b≤1) :
    (16:R 3)^(3*b+a)=1+15*a+18*b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl|rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl <;> decide

private theorem correction_low (a : ℕ) (ha : a≤1) : 1+9*(2*(a:R 3)+1)^3=1+9*(2*(a:R 3)+1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl|rfl <;> decide

private theorem scalar (a b r u v : ℕ) (hu : u≤1) (hv : v≤1) {t : ℕ} (ht : u+t=a+r) :
    (1+9*(2*(u:R 3)+1)^3)*(-2:R 3)^(a+r)*shape 3 a b*(1+9*(t:R 3))-16^(3*v+u) =
      3*(-(r:R 3)+3*((r+1).choose 2+(b:R 3)-a+1)-2*u-6*v) := by
  have t_eq : (t:R 3)=(a:R 3)+r-u := by
    have e := congrArg (fun n : ℕ => (n:R 3)) ht
    push_cast at e
    linear_combination e
  rw [correction_low u hu,neg_two_pow,exponent_low u v hu hv,t_eq]
  simp only [shape,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,choose_mod]
  rw [←sub_eq_zero]
  simp only [R]
  ring_nf
  reduce_mod_char

private theorem cancel3 (z : ℤ) : 3*(z:R 3)=0 ↔ (9:ℤ)∣z := by
  have h : (3*(z:R 3)=0) ↔ (27:ℤ)∣3*z := by
    convert (ZMod.intCast_zmod_eq_zero_iff_dvd (3*z) 27) using 1 <;> push_cast <;> rfl
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by ring⟩

/-- The number of runs of ones equals weight minus the number of adjacent pairs. -/
private def runs (ds : List ℕ) := ds.sum-adjacent ds

/-- For ternary binary digits with a positive outer power of 3 the entire test is one
integer congruence modulo 9. -/
theorem runs_iff (ex : ℕ) (ds : List ℕ) (binary : ∀ d∈ds,d≤1) :
    passes 27 (3^(ex+1)*(2*value 3 ds+1)) ↔
      (9:ℤ)∣ -(runs ds:ℤ)+3*(((runs ds+1).choose 2:ℤ)+distanceTwo ds-adjacent ds+1)
        -2*first ds-6*second ds := by
  have le := adjacent_le ds binary
  have w : adjacent ds + runs ds=ds.sum := Nat.add_sub_of_le le
  have split : first ds+ds.tail.sum=ds.sum := by cases ds <;> rfl
  have lo : first ds≤1 := by cases ds with
    | nil => decide
    | cons d ds => exact binary d (by simp)
  have hi : second ds≤1 := by
    rcases ds with _|⟨d,ds⟩; · decide
    rcases ds with _|⟨e,ds⟩; · exact Nat.zero_le _
    exact binary e (by simp)
  rw [ternary_formula_test ex ds binary,←sub_eq_zero]
  have result := scalar (adjacent ds) (distanceTwo ds) (runs ds) (first ds) (second ds) lo hi
    (t:=ds.tail.sum) (split.trans w.symm)
  rw [w] at result
  rw [result,←cancel3]
  push_cast
  rfl

end MorleyWindows

namespace MorleyWindows
open DigitProducts CaiMorley

private def ternaryGuard (n : ℕ) : Prop :=
  ∀ ex : ℕ, ∀ ds : List ℕ, (∀ d ∈ ds, d≤1) →
    n=3^(ex+1)*(2*(ds.foldr (fun d h => 3*h+d) 0)+1) →
    let A : ℕ := (ds.zipWith (·*·) ds.tail).sum
    let B : ℕ := (ds.zipWith (·*·) (ds.drop 2)).sum
    let r := ds.sum-A
    (9:ℤ) ∣ -(r:ℤ)+3*(((r+1).choose 2:ℤ)+B-A+1)-2*ds.headD 0-6*ds.tail.headD 0

theorem ternary_guard {n : ℕ} (full : passes (n^3) n) : ternaryGuard n := by
  intro ex ds binary eq
  rw [fold_value] at eq
  subst n
  have div : 3 ∣ 3^(ex+1)*(2*value 3 ds+1) :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  have test := (passes_iff _ _).mpr (((passes_iff _ _).mp full).of_dvd
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow_of_dvd div 3)))
  simpa only [runs,adjacent_zip,distance_zip,first_head,second_head] using
    (runs_iff ex ds binary).mp test

end MorleyWindows

/-- A composite power with a large prime base would require a lift through p⁶. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8193 < p →
    ¬ ((p-1).choose ((p-1)/2) : ℤ) ≡ (-1)^((p-1)/2)*4^(p-1) [ZMOD (p:ℤ)^6]

/-- Every mixed odd input passing the digit and binary cofactor screens has a failing smaller cofactor.
The ternary prime uses its explicit correction at full precision. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n → ∀ i : ℕ,
      ((n-1)/2)/p^i%p ≤ (n-1)/p^i%p) →
    (3 ∣ n → 8193 < n/3^(n.factorization 3)) →
    (∀ p : ℕ, p.Prime → 3<p → p∣n → ∀ ds : List ℕ,
    (∀ d ∈ ds, d≤1) → n/p=2*(ds.foldr (fun d h => p*h+d) 0)+1 →
      let A : ℕ := (ds.zipWith (·*·) ds.tail).sum
      let B : ℕ := (ds.zipWith (·*·) (ds.drop 2)).sum
      (-2:ZMod (p^3))^ds.sum *
        (1+(p:ZMod (p^3))*A+(p:ZMod (p^3))^2*((B:ZMod (p^3))-A+A.choose 2)) =
        16^(ds.headD 0)*(16^p)^(ds.tail.headD 0)*(16^(p^2))^((ds.drop 2).sum)) →
    (∀ ex : ℕ, ∀ ds : List ℕ, (∀ d ∈ ds, d≤1) →
    n=3^(ex+1)*(2*(ds.foldr (fun d h => 3*h+d) 0)+1) →
    let A : ℕ := (ds.zipWith (·*·) ds.tail).sum
    let B : ℕ := (ds.zipWith (·*·) (ds.drop 2)).sum
    let r := ds.sum-A
    (9:ℤ) ∣ -(r:ℤ)+3*(((r+1).choose 2:ℤ)+B-A+1)-2*ds.headD 0-6*ds.tail.headD 0) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      let q := n/p
      let M := (p^(n.factorization p))^3
      let signed := ((-1:ℤ)^((q-1)/2)*((q-1).choose ((q-1)/2):ℤ))
      (if p=3 then 1+9*(q:ZMod M)^3 else 1)*(signed:ZMod M) ≠ 4^(q-1)

theorem main : H1 → H2 → OMA.R_mo_342353_R1.H2 := by
  intro hlift hmixed n hn ho digits h
  have full : DigitProducts.MorleyMod (n^3) n := by
    simpa only [DigitProducts.MorleyMod,Nat.cast_pow] using h
  by_cases pure : IsPrimePow n
  · obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff n).mp pure
    by_cases one : e=1
    · simpa only [one,pow_one] using hp
    obtain ⟨t,rfl⟩ : ∃ t, e=t+2 := ⟨e-2,by omega⟩
    exfalso
    by_cases even : p=2
    · subst p
      have hd : 2∣2^(t+2) := dvd_pow_self 2 (by omega)
      obtain ⟨a,ha⟩ := ho
      omega
    by_cases three : p=3
    · subst p
      exact CaiLocal.exclude_three_powers t full
    have hl : 3<p := by have := hp.two_le; omega
    by_cases small : p≤8193
    · exact CaiMorley.exclude_small_prime_powers hp hl small t full
    · apply CaiMorley.higher_power_obstruction hp hl t _ full
      simpa only [DigitProducts.MorleyMod,Nat.cast_pow] using hlift p hp (by omega)
  · exfalso
    obtain ⟨p,hp,hd,bad⟩ := hmixed n hn ho pure digits
      (CaiTernary.ternary_bound ho ((CaiMorley.passes_iff _ _).mpr full))
      (MorleyWindows.cofactor_guard ho ((CaiMorley.passes_iff _ _).mpr full))
      (MorleyWindows.ternary_guard ((CaiMorley.passes_iff _ _).mpr full))
    exact bad ((CaiTernary.all_cofactors ho).mp ((CaiMorley.passes_iff _ _).mpr full) p hp hd)

private theorem square_digits (p : ℕ) (hp : p.Prime) :
    ∀ l : ℕ, l.Prime → l ∣ p^2 → ∀ i : ℕ,
      ((p^2-1)/2)/l^i%l ≤ (p^2-1)/l^i%l := by
  intro l hl hd i
  have eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)
  subst l
  have pos := hp.pos
  have limb : p-1<p := by omega
  have split : p^2-1=(p-1)+p*(p-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,pow_two]
    have := Nat.le_mul_of_pos_right p pos
    omega
  have hmod := Nat.mod_lt (((p^2-1)/2)/p^i) pos
  rcases i with _|i
  · simp only [pow_zero,Nat.div_one] at hmod ⊢
    conv_rhs => rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt limb]
    omega
  rcases i with _|i
  · simp only [Nat.zero_add,pow_one] at hmod ⊢
    conv_rhs => rw [split,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt limb,zero_add,Nat.mod_eq_of_lt limb]
    omega
  · have hi : p^2≤p^(i+1+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hpos : 0<p^2 := pow_pos hp.pos _
    rw [Nat.div_eq_of_lt (by omega : (p^2-1)/2<p^(i+1+1))]
    simp

/-- Each outstanding hypothesis is necessary for the assigned parent. -/
theorem necessary : OMA.R_mo_342353_R1.H2 → H1 ∧ H2 := by
  intro parent
  constructor
  · intro p hp big h
    have odd := hp.odd_of_ne_two (by omega)
    have first : DigitProducts.MorleyMod ((p^2)^3) p := by
      simpa only [DigitProducts.MorleyMod,Nat.cast_pow,←pow_mul] using h
    have step := CaiLocal.delete_test_iff hp (by omega) odd (by decide : 0<2)
      (by rw [pow_two] : p^2∣p*p)
    rw [←pow_two] at step
    have full := (CaiMorley.passes_iff _ _).mp (step.mpr ((CaiMorley.passes_iff _ _).mpr first))
    apply (Nat.Prime.not_prime_pow (by decide : 2≤2) : ¬(p^2).Prime)
    apply parent (p^2) (one_lt_pow₀ hp.one_lt (by decide)) odd.pow (square_digits p hp)
    simpa only [DigitProducts.MorleyMod,Nat.cast_pow] using full
  · intro n hn ho mixed digits _rough _binary _ternary
    by_contra! every
    have localPass := (CaiTernary.all_cofactors ho).mpr (fun p hp hd => not_not.mp (every p hp hd))
    have full := (CaiMorley.passes_iff _ _).mp localPass
    have hp := parent n hn ho digits (by simpa only [DigitProducts.MorleyMod,Nat.cast_pow] using full)
    exact mixed ((isPrimePow_nat_iff n).mpr ⟨n,1,hp,by decide,pow_one n⟩)

theorem characterization : OMA.R_mo_342353_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_mo_342353_R1_H2_R2
