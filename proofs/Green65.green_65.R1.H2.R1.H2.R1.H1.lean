import OMAReductions.R_Green65_green_65_R1_H2_R1_H2_R1
/-! Port of openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (OAI.Combinatorics.SquareDifference,Apache-2.0),adapted to the pinned Mathlib. -/
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zls {F:Type} [Field F] [Fintype F]
   {χ:MulChar F ℂ} (hχ:χ ≠ 1) {ψ:AddChar F ℂ}
   (hψ:ψ.IsPrimitive) : ‖gaussSum χ ψ‖ ^ 2 = Fintype.card F := by
 have h := gaussSum_mul_gaussSum_eq_card hχ hψ
 rw [← star_gaussSum_eq] at h
 have hr := congrArg Complex.re h
 simpa [Complex.mul_conj,Complex.sq_norm] using hr
lemma zhq {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ ≠ 1) :
   ∑ a:F,ψ (a^2) =
     gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
 classical
 calc
   ∑ a:F,ψ (a^2) =
       ∑ b:F, ∑ a ∈ (univ.filter fun a:F => a^2 = b),ψ (a^2) :=
     (sum_fiberwise univ (fun a:F => a^2) (fun a => ψ (a^2))).symm
   _ = ∑ b:F,((quadraticChar F b:ℂ) + 1) * ψ b := by
     apply sum_congr rfl
     intro b _
     have hc:((univ.filter fun a:F => a^2 = b).card:ℂ) =
         (quadraticChar F b:ℂ) + 1 := by
       have hc' := quadraticChar_card_sqrts hF b
       simp only [Set.toFinset_ofPred] at hc'
       exact_mod_cast hc'
     simp_rw [sum_congr rfl (fun a ha => congrArg ψ (mem_filter.mp ha).2)]
     simp only [sum_const,nsmul_eq_mul,hc]
   _ = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
     simp [add_mul,sum_add_distrib,AddChar.sum_eq_zero_of_ne_one hψ,gaussSum]
lemma zlt {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
   ‖∑ a:F,ψ (a^2)‖ ^ 2 = Fintype.card F := by
 have hp:ψ ≠ 1 := by simpa using hψ (show (1:F) ≠ 0 from one_ne_zero)
 rw [zhq hF hp]
 apply zls _ hψ
 exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr (quadraticChar_ne_one hF)
noncomputable def zJ {F:Type} [Field F] (x:F):ℝ :=
 by
 classical
 exact if x ≠ 0 ∧ IsSquare x then 1 else 0
lemma zhr {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (x:F):zJ x =
     ((quadraticChar F x:ℝ) + 1 - if x = 0 then 1 else 0) / 2 := by
 classical
 by_cases hx:x = 0
 · simp [hx,zJ]
 by_cases hs:IsSquare x
 · simp [zJ,hx,hs,(quadraticChar_one_iff_isSquare hx).mpr hs]
 · simp [zJ,hx,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
lemma zcN {F:Type} [Field F] (x:F) :
   0 ≤ zJ x := by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zep {F:Type} [Field F] (x:F) :
   zJ x ≤ 1 := by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zlu {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) :
   ∑ x:F,zJ x = (Fintype.card F - 1:ℝ) / 2 := by
 classical
 simp_rw [zhr,sub_div,add_div,sum_sub_distrib,sum_add_distrib,
   ← sum_div]
 have hz : ∑ x:F,(quadraticChar F x:ℝ) = 0 := by
   exact_mod_cast quadraticChar_sum_zero hF
 rw [hz]
 simp only [zero_div,zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one,
   sum_ite_eq',mem_univ,ite_true]
lemma zlv {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ ≠ 1) :
   ∑ x:F,(zJ x:ℂ) * ψ x =
     (∑ x:F,ψ (x^2) - 1) / 2 := by
 classical
 rw [zhq hF hψ]
 simp_rw [zhr,Complex.ofReal_div,Complex.ofReal_sub,
   Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_ofNat]
 simp_rw [sub_div,add_div,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
 have hcast (x:F):((if x = 0 then 1 else 0:ℝ):ℂ) =
     if x = 0 then 1 else 0 := by split_ifs <;> simp
 simp_rw [hcast,div_mul_eq_mul_div, ← sum_div]
 simp [AddChar.sum_eq_zero_of_ne_one hψ,gaussSum]
lemma zlw {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
   ‖∑ x:F,(zJ x:ℂ) * ψ x‖ ≤
     (Real.sqrt (Fintype.card F) + 1) / 2 := by
 have hp:ψ ≠ 1 := by simpa using hψ (show (1:F) ≠ 0 from one_ne_zero)
 have hnorm : ‖∑ a:F,ψ (a^2)‖ = Real.sqrt (Fintype.card F) := by
   rw [← zlt hF hψ,Real.sqrt_sq (norm_nonneg _)]
 rw [zlv hF hp,norm_div]
 norm_num only [Complex.norm_ofNat]
 apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℝ) ≤ 2)
 calc
   ‖(∑ a:F,ψ (a^2)) - 1‖ ≤ ‖∑ a:F,ψ (a^2)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
   _ = Real.sqrt (Fintype.card F) + 1 := by rw [hnorm,norm_one]
lemma zlx {N:ℕ} [NeZero N] (f g:ZMod N → ℂ) :
   ∑ k:ZMod N,star (ZMod.dft f k) * ZMod.dft g k =
     (N:ℂ) * ∑ x:ZMod N,star (f x) * g x := by
 classical
 have hs (x:ZMod N):star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
   (AddChar.map_neg_eq_conj _ x).symm
 simp_rw [ZMod.dft_apply,smul_eq_mul,star_sum,star_mul,hs,neg_neg,
   sum_mul,mul_sum]
 have hprod (k x y:ZMod N) :
     star (f x) * ZMod.stdAddChar (x * k) *
         (ZMod.stdAddChar (-(y * k)) * g y) =
     ZMod.stdAddChar (k * (x - y)) * (star (f x) * g y) := by
   rw [mul_comm (star (f x)),mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
   congr 2
   ring
 simp_rw [hprod]
 rw [sum_comm]
 simp_rw [sum_comm (f := fun k y:ZMod N =>
   ZMod.stdAddChar (k * ( _ - y)) * (star (f _) * g y))]
 simp_rw [← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
 simp only [Nat.cast_ite,ZMod.card,Nat.cast_zero,ite_mul,zero_mul,
   sub_eq_zero,sum_ite_eq,mem_univ,ite_true]
lemma zhs {N:ℕ} [NeZero N] (f:ZMod N → ℂ) :
   ∑ k:ZMod N, ‖ZMod.dft f k‖ ^ 2 =
     (N:ℝ) * ∑ x:ZMod N, ‖f x‖ ^ 2 := by
 have h := zlx f f
 simp_rw [← starRingEnd_apply,Complex.conj_mul'] at h
 exact_mod_cast h
lemma zly {N:ℕ} [NeZero N] (a b:ZMod N → ℂ) (k:ZMod N) :
   ZMod.dft (fun x => ∑ y:ZMod N,a (x - y) * b y) k =
     ZMod.dft a k * ZMod.dft b k := by
 classical
 simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
 rw [sum_comm]
 have hshift (y:ZMod N) :
     ∑ x:ZMod N,ZMod.stdAddChar (-(x * k)) * (a (x - y) * b y) =
       ∑ t:ZMod N,ZMod.stdAddChar (-((t + y) * k)) * (a t * b y) := by
   apply Fintype.sum_equiv (Equiv.subRight y)
   intro x
   simp
 simp_rw [hshift,add_mul,neg_add,AddChar.map_add_eq_mul]
 apply sum_congr rfl
 intro y _
 rw [sum_mul]
 apply sum_congr rfl
 intro x _
 ring
lemma zlz {N:ℕ} [NeZero N] (a b:ZMod N → ℂ)
   {M:ℝ} (ha : ∀ k, ‖ZMod.dft a k‖ ≤ M) :
   ∑ x:ZMod N, ‖∑ y:ZMod N,a (x - y) * b y‖ ^ 2 ≤
     M^2 * ∑ y:ZMod N, ‖b y‖ ^ 2 := by
 have hm:0 ≤ M := (norm_nonneg _).trans (ha 0)
 have hbnd : ∑ k:ZMod N,
     ‖ZMod.dft (fun x => ∑ y:ZMod N,a (x - y) * b y) k‖ ^ 2 ≤
     M^2 * ∑ k:ZMod N, ‖ZMod.dft b k‖ ^ 2 := by
   rw [mul_sum]
   apply sum_le_sum
   intro k _
   rw [zly,norm_mul,mul_pow]
   exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k) 2)
     (sq_nonneg _)
 rw [zhs,zhs] at hbnd
 have hN:(0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
 nlinarith
lemma zlA {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) (k:ZMod p) :
   ‖ZMod.dft (fun x:ZMod p => (zJ x:ℂ) - 1 / 2) k‖ ≤
     (Real.sqrt p + 1) / 2 := by
 have hF:ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
 by_cases hk:k = 0
 · subst k
   rw [ZMod.dft_apply_zero,sum_sub_distrib]
   have hs : ∑ x:ZMod p,(zJ x:ℂ) = (p - 1:ℂ) / 2 := by
     have hsum := zlu hF
     rw [ZMod.card] at hsum
     exact_mod_cast hsum
   rw [hs]
   simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
   have heq:(p - 1:ℂ) / 2 - (p:ℂ) * (1 / 2) = -(1 / 2) := by ring
   rw [heq,norm_neg,norm_div,norm_one]
   norm_num only [Complex.norm_ofNat]
   linarith [Real.sqrt_nonneg (p:ℝ)]
 · let ψ:AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (-k)
   have hn:ψ ≠ 1 := ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hk)
   have hψ:ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hn
   have hdft:ZMod.dft (fun x:ZMod p => (zJ x:ℂ) - 1 / 2) k =
       ∑ x:ZMod p,(zJ x:ℂ) * ψ x := by
     simp only [ZMod.dft_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
     have heq (x:ZMod p):ZMod.stdAddChar (-(x * k)) = ψ x := by
       simp [ψ,AddChar.mulShift_apply,mul_comm]
     simp_rw [heq]
     rw [← sum_mul,AddChar.sum_eq_zero_of_ne_one hn,zero_mul,sub_zero]
     apply sum_congr rfl
     intro x _
     exact mul_comm _ _
   rw [hdft]
   simpa only [ZMod.card] using zlw hF hψ
lemma zlB {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f:ZMod p → ℝ) :
   ∑ x:ZMod p,(∑ y:ZMod p,(zJ (x - y) - 1 / 2) * f y)^2 ≤
     ((Real.sqrt p + 1) / 2)^2 * ∑ y:ZMod p,(f y)^2 := by
 have h := zlz
   (fun x:ZMod p => (zJ x:ℂ) - 1 / 2)
   (fun x:ZMod p => (f x:ℂ)) (zlA hp)
 have hsum (x:ZMod p) :
     ∑ y:ZMod p,((zJ (x - y):ℂ) - 1 / 2) * (f y:ℂ) =
       ((∑ y:ZMod p,(zJ (x - y) - 1 / 2) * f y:ℝ):ℂ) := by
   push_cast
   rfl
 simp_rw [hsum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
 exact h
lemma zlC {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) :
   |∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     ((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x:ZMod p,(f x)^2) *
       Real.sqrt (∑ y:ZMod p,(g y)^2) := by
 let c (y:ZMod p) := ∑ x:ZMod p,(zJ (y - x) - 1 / 2) * f x
 have hc := zlB hp f
 have hcs := sum_mul_sq_le_sq_mul_sq univ g c
 have hf:0 ≤ ∑ x:ZMod p,(f x)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
 have hg:0 ≤ ∑ y:ZMod p,(g y)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
 have hM:0 ≤ (Real.sqrt (p:ℝ) + 1) / 2 := by positivity
 have hbnd:(∑ y:ZMod p,g y * c y)^2 ≤
     (((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x:ZMod p,(f x)^2) *
       Real.sqrt (∑ y:ZMod p,(g y)^2))^2 := by
   simp only [mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
   calc
     _ ≤ (∑ y:ZMod p,(g y)^2) * (∑ y:ZMod p,(c y)^2) := hcs
     _ ≤ (∑ y:ZMod p,(g y)^2) *
         (((Real.sqrt p + 1) / 2)^2 * ∑ x:ZMod p,(f x)^2) :=
       mul_le_mul_of_nonneg_left hc hg
     _ = _ := by ring
 have heq:(∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)) =
     ∑ y:ZMod p,g y * c y := by
   rw [sum_comm]
   simp only [c,mul_sum]
   apply sum_congr rfl
   intro y _
   apply sum_congr rfl
   intro x _
   ring
 rw [heq]
 exact abs_le_of_sq_le_sq hbnd (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))
   (Real.sqrt_nonneg _))
lemma zlD {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
   |(∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)) / (p:ℝ)^2| ≤
     (Real.sqrt p + 1) / (2 * p) := by
 have hnp:(0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
 have hfp : ∑ x:ZMod p,(f x)^2 ≤ (p:ℝ) := by
   calc
     _ ≤ ∑ _x:ZMod p,(1:ℝ) := sum_le_sum (fun x _ => by
       have := (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).mpr (hf x)
       simpa only [sq_abs,one_pow] using this)
     _ = _ := by simp
 have hgp : ∑ x:ZMod p,(g x)^2 ≤ (p:ℝ) := by
   calc
     _ ≤ ∑ _x:ZMod p,(1:ℝ) := sum_le_sum (fun x _ => by
       have := (sq_le_sq₀ (abs_nonneg (g x)) zero_le_one).mpr (hg x)
       simpa only [sq_abs,one_pow] using this)
     _ = _ := by simp
 have h := zlC hp f g
 have hh : |∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     ((Real.sqrt p + 1) / 2) * p := by
   calc
     _ ≤ _ := h
     _ ≤ ((Real.sqrt p + 1) / 2) * Real.sqrt (p:ℝ) * Real.sqrt (p:ℝ) := by
       gcongr
     _ = _ := by rw [mul_assoc, ← pow_two,Real.sq_sqrt hnp.le]
 rw [abs_div,abs_of_pos (pow_pos hnp 2)]
 calc
   _ ≤ (((Real.sqrt p + 1) / 2) * p) / (p:ℝ)^2 :=
     div_le_div_of_nonneg_right hh (by positivity)
   _ = _ := by field_simp
lemma zht {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (u:W) (H:(W → X) → ℝ) :
   (𝔼 z:W → X,𝔼 x:X,H (Function.update z u x)) = 𝔼 z:W → X,H z := by
 let e:((W → X) × X) ≃ ((W → X) × X) :=
   { toFun := fun a => (Function.update a.1 u a.2,a.1 u)
     invFun := fun a => (Function.update a.1 u a.2,a.1 u)
     left_inv := by rintro ⟨z,x⟩; simp
     right_inv := by rintro ⟨z,x⟩; simp }
 have he := Fintype.expect_equiv e
   (fun a:(W → X) × X => H (Function.update a.1 u a.2))
   (fun a:(W → X) × X => H a.1) (fun _ => rfl)
 rw [← univ_product_univ,expect_product,expect_product] at he
 simpa only [expect_const univ_nonempty] using he
lemma zlE {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (u v:W) (H:(W → X) → ℝ) :
   (𝔼 z:W → X,𝔼 x:X,𝔼 y:X,
     H (Function.update (Function.update z u x) v y)) = 𝔼 z:W → X,H z := by
 calc
   _ = 𝔼 z:W → X,𝔼 y:X,H (Function.update z v y) :=
     zht u (fun z => 𝔼 y:X,H (Function.update z v y))
   _ = _ := zht v H
lemma zlF {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
   |𝔼 x:ZMod p,𝔼 y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     (Real.sqrt p + 1) / (2 * p) := by
 have h := zlD hp f g hf hg
 simpa only [Fintype.expect_eq_sum_div_card,ZMod.card, ← sum_div,div_div,
   ← pow_two] using h
lemma zlG {W X:Type} [DecidableEq W]
   (E:Finset (W × W)) (A:X → X → ℝ) {u v:W} (huv:u ≠ v)
   (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))
   (z:W → X) (x y:X) :
   (∏ e ∈ E,A ((Function.update (Function.update z u x) v y) e.1)
       ((Function.update (Function.update z u x) v y) e.2)) =
     (∏ e ∈ E,if e.1 = v ∨ e.2 = v then 1 else
       A ((Function.update z u x) e.1) ((Function.update z u x) e.2)) *
     (∏ e ∈ E,if e.1 = v ∨ e.2 = v then
       A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1) := by
 classical
 rw [← prod_mul_distrib]
 apply prod_congr rfl
 intro e heE
 by_cases hv:e.1 = v ∨ e.2 = v
 · have hne1:e.1 ≠ u := by
     have := he e heE
     aesop
   have hne2:e.2 ≠ u := by
     have := he e heE
     aesop
   simp [hv,Function.update_apply,hne1,hne2]
 · have hv1 := (not_or.mp hv).1
   have hv2 := (not_or.mp hv).2
   simp [Function.update_apply,hv1,hv2]
lemma zlH {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (E:Finset (W × W)) (A:X → X → ℝ)
   (hA0 : ∀ x y,0 ≤ A x y) (hA1 : ∀ x y,A x y ≤ 1)
   {δ:ℝ} (hmix : ∀ f g:X → ℝ,(∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
     |𝔼 x:X,𝔼 y:X,f x * g y * (A x y - 1 / 2)| ≤ δ)
   {u v:W} (huv:u ≠ v)
   (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) :
   |𝔼 z:W → X,(A (z u) (z v) - 1 / 2) * ∏ e ∈ E,A (z e.1) (z e.2)| ≤ δ := by
 classical
 let F (z:W → X) (x:X) := ∏ e ∈ E,if e.1 = v ∨ e.2 = v then 1 else
   A ((Function.update z u x) e.1) ((Function.update z u x) e.2)
 let G (z:W → X) (y:X) := ∏ e ∈ E,if e.1 = v ∨ e.2 = v then
   A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1
 have hF (z:W → X) (x:X) : |F z x| ≤ 1 := by
   dsimp [F]
   rw [abs_prod]
   apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
   intro e _
   split_ifs
   · norm_num
   · rw [abs_of_nonneg (hA0 _ _)]
     exact hA1 _ _
 have hG (z:W → X) (y:X) : |G z y| ≤ 1 := by
   dsimp [G]
   rw [abs_prod]
   apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
   intro e _
   split_ifs
   · rw [abs_of_nonneg (hA0 _ _)]
     exact hA1 _ _
   · norm_num
 let H (z:W → X) := (A (z u) (z v) - 1 / 2) * ∏ e ∈ E,A (z e.1) (z e.2)
 have hH (z:W → X) (x y:X) :
     H (Function.update (Function.update z u x) v y) =
       F z x * G z y * (A x y - 1 / 2) := by
   dsimp [H,F,G]
   rw [zlG E A huv he]
   simp only [Function.update_of_ne huv,Function.update_self]
   ring
 change |𝔼 z:W → X,H z| ≤ δ
 rw [← zlE u v H]
 simp_rw [hH]
 calc
   _ ≤ 𝔼 z:W → X, |𝔼 x:X,𝔼 y:X,
       F z x * G z y * (A x y - 1 / 2)| := abs_expect_le _ _
   _ ≤ δ := expect_le univ_nonempty (fun z _ => hmix (F z) (G z) (hF z) (hG z))
lemma zlI {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (E:Finset (W × W)) (A:X → X → ℝ)
   (hA0 : ∀ x y,0 ≤ A x y) (hA1 : ∀ x y,A x y ≤ 1)
   {δ:ℝ} (hδ:0 ≤ δ)
   (hmix : ∀ f g:X → ℝ,(∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
     |𝔼 x:X,𝔼 y:X,f x * g y * (A x y - 1 / 2)| ≤ δ)
   (hnoloop : ∀ e ∈ E,e.1 ≠ e.2)
   (hnoopp : ∀ e ∈ E,(e.2,e.1) ∉ E) :
   |(𝔼 z:W → X, ∏ e ∈ E,A (z e.1) (z e.2)) - (1 / 2:ℝ)^E.card| ≤
     E.card * δ := by
 classical
 induction E using Finset.induction_on with
 | empty => simp
 | @insert e E hne ih =>
   have hloop := hnoloop e (mem_insert_self e E)
   have hcross : ∀ a ∈ E, ¬ ((a.1 = e.1 ∧ a.2 = e.2) ∨
       (a.1 = e.2 ∧ a.2 = e.1)) := by
     intro a ha h
     rcases h with h | h
     · have hae:a = e := Prod.ext h.1 h.2
       exact hne (hae ▸ ha)
     · have hae:a = (e.2,e.1) := Prod.ext h.1 h.2
       exact hnoopp e (mem_insert_self e E) (mem_insert_of_mem (hae ▸ ha))
   have herr := zlH E A hA0 hA1 hmix hloop hcross
   have hind := ih (fun a ha => hnoloop a (mem_insert_of_mem ha))
     (fun a ha hop => hnoopp a (mem_insert_of_mem ha) (mem_insert_of_mem hop))
   let S:ℝ := 𝔼 z:W → X, ∏ a ∈ E,A (z a.1) (z a.2)
   let R:ℝ := 𝔼 z:W → X,
     (A (z e.1) (z e.2) - 1 / 2) * ∏ a ∈ E,A (z a.1) (z a.2)
   have heq:(𝔼 z:W → X, ∏ a ∈ insert e E,A (z a.1) (z a.2)) =
       R + (1 / 2) * S := by
     dsimp [R,S]
     simp only [prod_insert hne,sub_mul,expect_sub_distrib, ← mul_expect]
     ring
   rw [heq,card_insert_of_notMem hne,pow_succ,Nat.cast_add,Nat.cast_one]
   have hrewrite:R + 1 / 2 * S - (1 / 2:ℝ)^E.card * (1 / 2) =
       R + 1 / 2 * (S - (1 / 2:ℝ)^E.card) := by ring
   rw [hrewrite]
   calc
     _ ≤ |R| + |1 / 2 * (S - (1 / 2:ℝ)^E.card)| := abs_add_le _ _
     _ = |R| + 1 / 2 * |S - (1 / 2:ℝ)^E.card| := by
       rw [abs_mul]
       norm_num
     _ ≤ δ + 1 / 2 * (E.card * δ) := add_le_add herr (mul_le_mul_of_nonneg_left hind (by norm_num))
     _ ≤ (E.card + 1) * δ := by nlinarith [mul_nonneg (Nat.cast_nonneg E.card) hδ]
lemma zhu {W:Type} [Fintype W] [DecidableEq W]
   {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) (E:Finset (W × W))
   (hnoloop : ∀ e ∈ E,e.1 ≠ e.2) (hnoopp : ∀ e ∈ E,(e.2,e.1) ∉ E) :
   |(𝔼 z:W → ZMod p, ∏ e ∈ E,zJ (z e.2 - z e.1)) -
     (1 / 2:ℝ)^E.card| ≤ E.card * ((Real.sqrt p + 1) / (2 * p)) := by
 exact zlI E (fun x y:ZMod p => zJ (y - x))
   (fun _ _ => zcN _) (fun _ _ => zep _)
   (by positivity) (zlF hp) hnoloop hnoopp
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zhw {p:ℕ} [Fact p.Prime] :
   (Real.sqrt p + 1) / (2 * p) ≤ (p:ℝ)^(-(1:ℝ) / 2) := by
 have hp:(0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
 have hp1:(1:ℝ) ≤ p := by exact_mod_cast (Nat.Prime.one_lt Fact.out).le
 have hs:(1:ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
 rw [show -(1:ℝ) / 2 = 1 / 2 - 1 by norm_num,Real.rpow_sub hp,
   Real.rpow_one, ← Real.sqrt_eq_rpow]
 apply (div_le_div_iff₀ (by positivity) hp).mpr
 nlinarith
noncomputable def zap {I J:Type} [Fintype I] [DecidableEq J]
   (A:Matrix I I ℝ) (j k:I → J):ℝ :=
 ∑ x:I, ∑ y:I,A x y * (if j x = k y then 1 else 0)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
abbrev zu (B:Type) (h:ℕ) := B → Equiv.Perm (Fin h)
abbrev zaU (h:ℕ) := {p:Fin h × Fin h // p.1 < p.2}
def zaF {B:Type} [DecidableEq B] {h:ℕ}
   (v:zu B h) (b:B) (p:zaU h):zu B h :=
 Function.update v b (v b * Equiv.swap p.1.1 p.1.2)
def zbo {B:Type} {h:ℕ} (b:B) (α β:Fin h) (v:zu B h):Prop :=
 (v b).symm α < (v b).symm β
instance zAE {B:Type} {h:ℕ} (b:B) (α β:Fin h) :
   DecidablePred (zbo b α β) :=
 fun v => inferInstanceAs (Decidable ((v b).symm α < (v b).symm β))
noncomputable def zab {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) (δ:ℝ) (v w:zu B h):ℝ :=
 ∑ b ∈ S, ∑ p:zaU h,
   if w = zaF v b p then δ^(p.1.2.val - p.1.1.val) else 0
lemma zeq {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) {δ:ℝ} (hδ:0 ≤ δ) (v w:zu B h) :
   0 ≤ zab S δ v w := by
 unfold zab
 positivity
def zn:ℕ := 24
def zx:ℕ := 80
def zc:ℕ := 2 * zx + 1
noncomputable def zam:ℝ := 1 / (10 * (zn:ℝ)^2)
lemma zdf:0 < zam := by norm_num [zam,zn]
def zbS {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   (c:G) (T:ℕ) (u v:B → G):Prop :=
 T ≤ (univ.filter fun b => v b = u b * c).card
lemma zmp {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   {c:G} (hc:c ≠ 1) {T:ℕ} (hT:0 < T) (u:B → G) : ¬ zbS c T u u := by
 have hh (b:B):u b ≠ u b * c := by
   intro hh
   apply hc
   exact (mul_left_cancel (show u b * c = u b * 1 by simpa using hh.symm))
 simp [zbS,hh,hT.not_ge]
lemma zmq {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   {c:G} (hc:c^2 ≠ 1) {T:ℕ} (hT:Fintype.card B < 2 * T)
   {u v:B → G} (huv:zbS c T u v) : ¬ zbS c T v u := by
 classical
 intro hvu
 let s := univ.filter fun b:B => v b = u b * c
 let t := univ.filter fun b:B => u b = v b * c
 have hdis:Disjoint s t := by
   rw [disjoint_left]
   intro b hbs hbt
   have hs:v b = u b * c := (mem_filter.mp hbs).2
   have ht:u b = v b * c := (mem_filter.mp hbt).2
   apply hc
   apply mul_left_cancel (a := u b)
   calc
     u b * c^2 = (u b * c) * c := by rw [pow_two,mul_assoc]
     _ = u b := by rw [← hs, ← ht]
     _ = u b * 1 := (mul_one _).symm
 have hcard:s.card + t.card ≤ Fintype.card B := by
   rw [← card_union_of_disjoint hdis]
   exact card_le_univ _
 change T ≤ s.card at huv
 change T ≤ t.card at hvu
 omega
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zdg {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (j:I → J):ℝ := (1 / 2) * zap H j j
noncomputable def zaJ {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (j:I → J):ℝ := Real.exp (zdg H j)
lemma zmv {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (hH : ∀ x y,0 ≤ H x y) (j:I → J) :
   0 ≤ zdg H j := by
 unfold zdg zap
 apply mul_nonneg (by norm_num)
 exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hH x y) (by positivity)
lemma zfP {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (hH : ∀ x y,0 ≤ H x y) (j:I → J) :
   1 ≤ zaJ H j := Real.one_le_exp_iff.mpr (zmv H hH j)
abbrev za := zu (Fin zc) zn
abbrev zbT (S:Finset (Fin zc)) :=
 {b:Fin zc // b ∉ S} → Equiv.Perm (Fin zn)
def zbK:ℕ := Nat.factorial zn / 2
abbrev zS (S:Finset (Fin zc)) := Fin (zbK^S.card)
abbrev zag (S:Finset (Fin zc)) := zbT S × zS S
def zax (S:Finset (Fin zc)) (v:za):zbT S :=
 fun b => v b.1
def zbh:Equiv.Perm (Fin zn) := finRotate zn
def zf (j:ℕ):za := fun _ => zbh^j
lemma zfR:zbh ≠ 1 := by decide
lemma zmD:zbh^2 ≠ 1 := by decide
lemma zer:0 < zbK := by norm_num [zbK,zn]
instance zAF (S:Finset (Fin zc)):Nonempty (zS S) :=
 Fin.pos_iff_nonempty.mp (pow_pos zer _)
lemma zhF (S:Finset (Fin zc)) :
   Fintype.card {b:Fin zc // b ∉ S} = zc - S.card := by
 classical
 rw [Fintype.card_subtype]
 have heq:(univ.filter fun b:Fin zc => b ∉ S) = univ \ S := by ext; simp
 rw [heq,card_sdiff_of_subset (subset_univ S)]
 simp
noncomputable def zay (S:Finset (Fin zc)) :
   Finset (zag S × zag S) := by
 classical
 exact if S.card ≤ zx then
   univ.filter fun e => zbS zbh (zx + 1) e.1.1 e.2.1 else ∅
lemma zhG (S:Finset (Fin zc))
   (e:zag S × zag S) (he:e ∈ zay S):e.1 ≠ e.2 := by
 classical
 unfold zay at he
 split_ifs at he with hs
 · intro heq
   have hh := (mem_filter.mp he).2
   rw [heq] at hh
   exact zmp zfR (by norm_num [zx]) e.2.1 hh
 · simp at he
lemma zfS (S:Finset (Fin zc))
   (e:zag S × zag S) (he:e ∈ zay S) :
   (e.2,e.1) ∉ zay S := by
 classical
 unfold zay at he ⊢
 split_ifs at he ⊢ with hs
 · intro hop
   apply zmq zmD _ (mem_filter.mp he).2 (mem_filter.mp hop).2
   rw [zhF]
   simp only [zc,zx]
   omega
 · simp at he
noncomputable def zbu (S:Finset (Fin zc))
   (j:za → zS S):ℝ := zaJ (zab S zam) j
noncomputable def zaz {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (Y:zag S → ZMod p):ℝ :=
 ∏ e ∈ zay S,zJ (Y e.2 - Y e.1)
def zbv {p:ℕ} (S:Finset (Fin zc))
   (Y:zag S → ZMod p) (j:za → zS S) :
   za → ZMod p := fun v => Y (zax S v,j v)
noncomputable def zM {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (G:(za → ZMod p) → ℝ):ℝ :=
 𝔼 Y:zag S → ZMod p,𝔼 j:za → zS S,
   zaz S Y * zbu S j * G (zbv S Y j)
lemma zfe {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (Y:zag S → ZMod p):0 ≤ zaz S Y := by
 unfold zaz
 exact prod_nonneg fun e _ => zcN _
lemma zhH (S:Finset (Fin zc))
   (j:za → zS S):1 ≤ zbu S j :=
 zfP _ (zeq S zdf.le) j
lemma zdw {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (G:(za → ZMod p) → ℝ) (hG : ∀ z,0 ≤ G z) :
   0 ≤ zM S G := by
 apply expect_nonneg
 intro Y _
 apply expect_nonneg
 intro j _
 exact mul_nonneg (mul_nonneg (zfe S Y)
   (le_trans (by norm_num) (zhH S j))) (hG _)
lemma zhL (j:za → zS ∅):zbu ∅ j = 1 := by
 simp [zbu,zaJ,zdg,zap,zab]
lemma zmR {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) :
   |zM (p := p) ∅ (fun _ => 1) -
       (1 / 2:ℝ)^(zay ∅).card| ≤
     ((zay ∅).card:ℝ) * ((Real.sqrt p + 1) / (2 * p)) := by
 have heq:zM (p := p) ∅ (fun _ => 1) =
     𝔼 Y:zag ∅ → ZMod p,zaz ∅ Y := by
   simp [zM,zhL]
 rw [heq]
 exact zhu hp (zay ∅) (zhG ∅) (zfS ∅)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zaW (p:ℕ) (S:Finset (Fin zc)):ℝ :=
 (p:ℝ)^(-(S.card:ℝ)/16)
lemma zdh (p:ℕ) (S:Finset (Fin zc)) :
   0 ≤ zaW p S := Real.rpow_nonneg (Nat.cast_nonneg _) _
noncomputable def zaP {p:ℕ} [Fact p.Prime]
   (G:(za → ZMod p) → ℝ):ℝ :=
 ∑ S ∈ (univ:Finset (Fin zc)).powerset,
   if S.card ≤ zx + 1 then zaW p S * zM S G else 0
noncomputable def zbC {p:ℕ} [Fact p.Prime]
   (S:Finset (Fin zc)):((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
 toFun := zM S
 map_add' F G := by simp [zM,mul_add,expect_add_distrib]
 map_smul' c F := by
   simp only [zM,Pi.smul_apply,smul_eq_mul]
   simp_rw [show ∀ a b d:ℝ,a * b * (c * d) = c * (a * b * d) by intros; ring]
   simp_rw [← mul_expect]
   rfl
noncomputable def zex {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
 toFun := zaP
 map_add' F G := by
   unfold zaP
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro S _
   split_ifs with hs
   · change _ * zbC S (F+G) = _
     rw [map_add,mul_add]
     rfl
   · simp
 map_smul' c F := by
   change zaP (c • F) = c * zaP F
   unfold zaP
   rw [mul_sum]
   apply sum_congr rfl
   intro S _
   split_ifs with hs
   · change _ * zbC S (c • F) = _
     rw [map_smul,smul_eq_mul]
     change zaW p S * (c * zM S F) =
       c * (zaW p S * zM S F)
     ring
   · simp
lemma zdi {p:ℕ} [Fact p.Prime]
   (F:(za → ZMod p) → ℝ):zex F = zaP F := by
 simp only [zex,LinearMap.coe_mk,AddHom.coe_mk]
lemma zfj {p:ℕ} [Fact p.Prime]
   (F:(za → ZMod p) → ℝ) (hF : ∀ z,0 ≤ F z) :
   0 ≤ zaP F := by
 apply sum_nonneg
 intro S _
 split_ifs
 · exact mul_nonneg (zdh p S) (zdw S F hF)
 · exact le_rfl
noncomputable def zey:ℕ := (zay ∅).card
noncomputable def zdj:ℝ := (1/2:ℝ)^(zey+1)
noncomputable def zG:ℝ :=
 max 3 (((2:ℝ)^(zey+1) * zey)^2)
lemma zcn:0 < zdj := pow_pos (by norm_num) _
lemma zoa {E c p:ℝ} (hE:0 ≤ E) (hc:0 < c)
   (hp:0 < p) (h:(E/c)^2 ≤ p):E * p^(-(1:ℝ)/2) ≤ c := by
 have hh := Real.rpow_le_rpow (sq_nonneg (E/c)) h (by norm_num:0 ≤ (1:ℝ)/2)
 have he:((E/c)^2)^((1:ℝ)/2) = E/c := by
   rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hE hc.le)]
   norm_num
 rw [he] at hh
 have hh' := mul_le_mul_of_nonneg_right hh
   (mul_nonneg hc.le (Real.rpow_nonneg hp.le (-(1:ℝ)/2)))
 have hp' : p^((1:ℝ)/2) * p^(-(1:ℝ)/2) = 1 := by
   rw [← Real.rpow_add hp]
   norm_num
 calc
   _ = (E/c) * (c * p^(-(1:ℝ)/2)) := by field_simp
   _ ≤ p^((1:ℝ)/2) * (c * p^(-(1:ℝ)/2)) := hh'
   _ = c := by rw [mul_left_comm,hp',mul_one]
lemma zob (e:ℕ) {m p:ℝ}
   (hp:max 3 (((2:ℝ)^(e+1) * e)^2) ≤ p)
   (hcount : |m-(1/2:ℝ)^e| ≤ (e:ℝ)*p^(-(1:ℝ)/2)) :
   (1/2:ℝ)^(e+1) ≤ m := by
 have hp0:0 < p := lt_of_lt_of_le (by norm_num:(0:ℝ)<3) ((le_max_left _ _).trans hp)
 have hc0:0 < (1/2:ℝ)^(e+1) := pow_pos (by norm_num) _
 have he:(e:ℝ) / (1/2:ℝ)^(e+1) = (2:ℝ)^(e+1)*e := by
   rw [one_div_pow]
   field_simp
 have hc := zoa (Nat.cast_nonneg e) hc0 hp0
   (by rw [he]; exact (le_max_right _ _).trans hp)
 have hc2:(1/2:ℝ)^e = 2*(1/2:ℝ)^(e+1) := by rw [pow_succ]; ring
 have he' := hcount.trans hc
 rw [abs_le,hc2] at he'
 linarith [he'.1]
lemma zib {p:ℕ} [Fact p.Prime]
   (hp:zG ≤ (p:ℝ)) :
   zdj ≤ zM (p := p) ∅ (fun _ => 1) := by
 apply zob zey hp
 have hp3:(3:ℝ) ≤ p := (le_max_left _ _).trans hp
 have hp2:p ≠ 2 := by intro h; subst p; norm_num at hp3
 exact (zmR hp2).trans (mul_le_mul_of_nonneg_left
   (zhw (p := p)) (Nat.cast_nonneg zey))
lemma zfk {p:ℕ} [Fact p.Prime]
   (hp:zG ≤ (p:ℝ)) :
   zdj ≤ zaP (p := p) (fun _ => 1) := by
 refine (zib hp).trans ?_
 have hterm : ∀ S:Finset (Fin zc),0 ≤
     if S.card ≤ zx+1 then zaW p S * zM (p := p) S (fun _ => 1) else 0 := by
   intro S
   split_ifs
   · exact mul_nonneg (zdh p S)
       (zdw S _ (fun _ => by norm_num))
   · exact le_rfl
 have hh := single_le_sum (s := (univ:Finset (Fin zc)).powerset)
   (fun S _ => hterm S) (a := ∅) (mem_powerset.mpr (empty_subset _))
 simpa only [card_empty,Nat.zero_le,ite_true,zaW,Nat.cast_zero,
   neg_zero,zero_div,Real.rpow_zero,one_mul,zaP] using hh
noncomputable def zaj {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
 (zaP (p := p) (fun _ => 1))⁻¹ • zex
lemma zfl {p:ℕ} [Fact p.Prime]
   (hp:zG ≤ (p:ℝ)):zaj (p := p) (fun _ => 1) = 1 := by
 have hm := lt_of_lt_of_le zcn (zfk hp)
 simp only [zaj,LinearMap.smul_apply,smul_eq_mul,zdi,
   inv_mul_cancel₀ hm.ne']
lemma zfm {p:ℕ} [Fact p.Prime] (F:(za → ZMod p) → ℝ)
   (hF : ∀ z,0 ≤ F z):0 ≤ zaj F :=
 mul_nonneg (inv_nonneg.mpr (zfj _ (fun _ => by norm_num)))
   (by rw [zdi]; exact zfj F hF)
lemma zdk {X:Type} [Fintype X] [DecidableEq X]
   (L:(X → ℝ) →ₗ[ℝ] ℝ) (f:X → ℝ) :
   L f = ∑ x,L (fun y => if y = x then 1 else 0) * f x := by
 classical
 have hf:f = ∑ x,f x • (fun y => if y = x then (1:ℝ) else 0) := by
   ext y
   simp
 conv_lhs => rw [hf,map_sum]
 apply sum_congr rfl
 intro x _
 simp [mul_comm]
noncomputable def zj {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (a:V → X → ℝ):ℝ :=
 L (fun z => ∏ v,a v (z v))
noncomputable def zv {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (g:X → ℝ):ℝ :=
 zj L (fun _ => g)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zy {Ω:Type} [DecidableEq Ω]
   (L:(Ω → ℝ) →ₗ[ℝ] ℝ) (x:Ω):ℝ :=
 L (fun y => if y=x then 1 else 0)
noncomputable def zm {J V:Type} [Fintype J] [DecidableEq J]
   [Fintype V] [DecidableEq V] {X:J → Type} [∀ j,Fintype (X j)]
   [∀ j,DecidableEq (X j)]
   (L : ∀ j,((V → X j) → ℝ) →ₗ[ℝ] ℝ):((V → ∀ j,X j) → ℝ) →ₗ[ℝ] ℝ where
 toFun F := ∑ z : ∀ j,V → X j,(∏ j,zy (L j) (z j)) * F (fun v j => z j v)
 map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
 map_smul' c F := by simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm, ← mul_sum,RingHom.id_apply]
lemma zcS {J V:Type} [Fintype J] [DecidableEq J]
   [Fintype V] [DecidableEq V] {X:J → Type} [∀ j,Fintype (X j)]
   [∀ j,DecidableEq (X j)]
   (L : ∀ j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (F : ∀ j,(V → X j) → ℝ) :
   zm L (fun z => ∏ j,F j (fun v => z v j)) = ∏ j,L j (F j) := by
 change (∑ z : ∀ j,V → X j,(∏ j,zy (L j) (z j)) * ∏ j,F j (z j)) = _
 simp_rw [← prod_mul_distrib]
 rw [← Fintype.prod_sum (fun j z => zy (L j) z * F j z)]
 apply prod_congr rfl
 intro j _
 exact (zdk (L j) (F j)).symm
lemma zor {J V:Type} [Fintype J] [DecidableEq J]
   [Fintype V] [DecidableEq V] {X:J → Type} [∀ j,Fintype (X j)]
   [∀ j,DecidableEq (X j)]
   (L : ∀ j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j,L j (fun _ => 1)=1) :
   zm L (fun _ => 1) = 1 := by
 have hh := zcS L (fun _ _ => 1)
 simpa only [prod_const_one,hL] using hh
lemma zdA {J V:Type} [Fintype J] [DecidableEq J]
   [Fintype V] [DecidableEq V] {X:J → Type} [∀ j,Fintype (X j)]
   [∀ j,DecidableEq (X j)]
   (L : ∀ j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
   (hL : ∀ j F,(∀ z,0 ≤ F z) → 0 ≤ L j F)
   (F:(V → ∀ j,X j) → ℝ) (hF : ∀ z,0 ≤ F z) :
   0 ≤ zm L F := by
 apply sum_nonneg
 intro z _
 apply mul_nonneg (prod_nonneg fun j _ => ?_) (hF _)
 exact hL j _ (fun _ => by split_ifs <;> norm_num)
noncomputable def zK {J:Type} [Fintype J] [DecidableEq J]
   (p:J → ℕ) [∀ j,Fact (p j).Prime] :
   ((za → ∀ j,ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
 zm (fun j => zaj (p := p j))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
lemma zga {J:Type} [Fintype J] [DecidableEq J]
   (p:J → ℕ) [∀ j,Fact (p j).Prime] (hp : ∀ j,zG ≤ (p j:ℝ)) :
   zK p (fun _ => 1)=1 :=
 zor _ (fun j => zfl (hp j))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
instance zAH:Subsingleton (zS ∅) where
 allEq i j := by
   apply Fin.ext
   have hi := i.isLt
   have hj := j.isLt
   simp only [card_empty,pow_zero] at hi hj
   omega
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
lemma zdW {Ω:Type} (L:(Ω → ℝ) →ₗ[ℝ] ℝ)
   (hL : ∀F,(∀z,0≤F z) → 0≤L F) {f g:Ω → ℝ} (hfg : ∀z,f z≤g z) :
   L f≤L g := by
 have h := hL (g-f) (fun z => sub_nonneg.mpr (hfg z))
 rw [map_sub] at h
 exact sub_nonneg.mp h
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
noncomputable def zd (t:ℝ):ℂ := Real.fourierChar t
@[simp] lemma zqO:zd 0 = 1 := by simp [zd]
@[simp] lemma zbW (t:ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
lemma zbA (s t:ℝ):zd (s+t) = zd s * zd t := by
 simp [zd,AddChar.map_add_eq_mul]
lemma zcU (t:ℝ):zd (-t) = conj (zd t) := by
 simp only [zd,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma zdE (s t:ℝ):zd (s-t) = zd s * conj (zd t) := by
 rw [sub_eq_add_neg,zbA,zcU]
lemma zdn (t:ℝ) (n:ℕ):zd (n*t) = zd t^n := by
 simpa only [zd,nsmul_eq_mul,Circle.coe_pow] using congrArg (fun z:Circle => (z:ℂ))
   (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
lemma zdo (n:ℤ):zd n = 1 := by
 change Complex.exp (↑(2 * Real.pi * (n:ℝ)) * Complex.I) = 1
 rw [show (↑(2 * Real.pi * (n:ℝ)):ℂ) * Complex.I =
   (n:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
 exact Complex.exp_int_mul_two_pi_mul_I n
lemma zeG {p:ℕ} [NeZero p] (a:ZMod p) :
   ZMod.stdAddChar a=zd ((a.val:ℝ)/p) := by
 rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
 change Complex.exp _ = Complex.exp _
 congr 1
 push_cast
 ring
lemma zqQ {I:Type} (s:Finset I) (f:I → ℝ) :
   zd (∑ i∈s,f i)=∏ i∈s,zd (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,zbA,ih]
variable {J:Type} [Fintype J]
variable (p:J → ℕ) [∀ j,NeZero (p j)]
abbrev zb := ∀ j,ZMod (p j)
noncomputable def zq (a z:zb p):ℂ :=
 ∏ j,ZMod.stdAddChar (a j*z j)
noncomputable def zad (a:zb p):ℝ :=
 ∑ j,(a j).val/(p j:ℝ)
noncomputable def zT (a:zb p):Finset J :=
 univ.filter fun j => a j ≠ 0
noncomputable def zk (a:zb p):ℕ :=
 ∏ j∈zT p a,p j
@[simp] lemma zqR (z:zb p):zq p 0 z=1 := by
 simp [zq,AddChar.map_zero_eq_one]
lemma ziQ (a b z:zb p) :
   zq p (a+b) z=zq p a z*zq p b z := by
 simp only [zq,Pi.add_apply,add_mul,AddChar.map_add_eq_mul,prod_mul_distrib]
lemma ziR (a z w:zb p) :
   zq p a (z+w)=zq p a z*zq p a w := by
 simp only [zq,Pi.add_apply,mul_add,AddChar.map_add_eq_mul,prod_mul_distrib]
lemma zgq (a z:zb p):zq p (-a) z=conj (zq p a z) := by
 simp only [zq,Pi.neg_apply,neg_mul,AddChar.map_neg_eq_conj,map_prod]
lemma ziS (a b z:zb p) :
   zq p (a-b) z=zq p a z*conj (zq p b z) := by
 rw [sub_eq_add_neg,ziQ,zgq]
lemma zgr (a z:zb p):zq p a z=zq p z a := by
 simp only [zq,mul_comm]
lemma ziT (a z:zb p) : ‖zq p a z‖=1 := by
 simp only [zq,norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe,prod_const_one]
lemma zfu (a:zb p) (n:ℕ) :
   zq p a (fun j => (n:ZMod (p j)))=zd (n*zad p a) := by
 simp only [zq,zad,mul_sum,zqQ]
 apply prod_congr rfl; intro j _
 rw [zdn, ← zeG]
 simpa only [nsmul_eq_mul,Nat.cast_comm,mul_comm] using
   AddChar.map_nsmul_eq_pow (ZMod.stdAddChar (N := p j)) n (a j)
lemma zgs (a:zb p) :
   zq p a (fun _ => 1)=zd (zad p a) := by
 simpa using zfu p a 1
lemma zqS (a:zb p) :
   (∀ z,zq p a z=1) ↔ a=0 := by
 classical
 constructor
 · intro h
   funext j
   have hj := h (Pi.single j 1)
   have he:zq p a (Pi.single j 1)=ZMod.stdAddChar (a j) := by
     unfold zq
     rw [prod_eq_single j]
     · simp only [Pi.single_eq_same,mul_one]
     · intro i _ hij
       simp only [Pi.single_eq_of_ne hij,mul_zero,AddChar.map_zero_eq_one]
     · simp
   rw [he, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p j))] at hj
   exact ZMod.injective_stdAddChar hj
 · rintro rfl z
   exact zqR p z
lemma ziU
   (hp:Pairwise fun i j => (p i).Coprime (p j)) (a b:zb p)
   (he:zd (zad p a-zad p b)=1):a=b := by
 classical
 let:NeZero (∏ j,p j) := ⟨prod_ne_zero_iff.mpr (fun j _ => NeZero.ne (p j))⟩
 have h1:zq p (a-b) (fun j => (1:ZMod (p j)))=1 := by
   rw [ziS,zgs,zgs]
   simpa only [← zdE] using he
 apply sub_eq_zero.mp
 apply (zqS p (a-b)).mp
 intro z
 let e := ZMod.prodEquivPi p hp
 let n:ℕ := (e.symm z).val
 have hn:(fun j => (n:ZMod (p j)))=z := by
   have hz := e.apply_symm_apply z
   convert hz using 1
   funext j
   simp only [e,ZMod.prodEquivPi_apply]
   rw [← ZMod.natCast_zmod_val (e.symm z),map_natCast]
 rw [← hn,zfu]
 rw [zgs] at h1
 rw [zdn,h1,one_pow]
noncomputable def zbx (a:zb p):ℕ := by
 classical
 exact ∑ j∈zT p a,(a j).val * ∏ i∈(zT p a).erase j,p i
lemma zbX (a:zb p):0 < zk p a := by
 unfold zk
 exact prod_pos fun j _ => Nat.pos_of_ne_zero (NeZero.ne (p j))
lemma zgu (a:zb p) :
   zad p a = (zbx p a:ℝ)/zk p a := by
 classical
 have hp0 (j:J):(p j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (p j))
 have hq:(zk p a:ℝ) ≠ 0 :=
   Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
 apply (eq_div_iff hq).mpr
 have hs:zad p a = ∑ j∈zT p a,(a j).val/(p j:ℝ) := by
   unfold zad zT
   symm
   apply sum_filter_of_ne
   intro j _ hj
   contrapose! hj
   simp [hj]
 rw [hs,sum_mul]
 unfold zbx
 push_cast
 apply sum_congr rfl; intro j hj
 have he:zk p a = p j * ∏ i∈(zT p a).erase j,p i :=
   (mul_prod_erase _ _ hj).symm
 rw [he]
 push_cast
 field_simp [hp0 j]
lemma ziX (a:zb p) :
   zd (zad p a) =
     zd ((zbx p a % zk p a:ℕ)/
       (zk p a:ℝ)) := by
 rw [zgu]
 have hq:(zk p a:ℝ) ≠ 0 := by
   exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zbX p a))
 have he:(zbx p a:ℝ)/zk p a =
     (zbx p a % zk p a:ℕ)/(zk p a:ℝ)+
       (zbx p a / zk p a:ℕ) := by
   apply (div_eq_iff hq).mpr
   rw [add_mul,div_mul_cancel₀ _ hq]
   norm_cast
   simpa only [mul_comm] using (Nat.mod_add_div (zbx p a) (zk p a)).symm
 rw [he,zbA]
 have hi:zd ((zbx p a / zk p a:ℕ):ℝ)=1 := by
   exact_mod_cast zdo (zbx p a / zk p a:ℕ)
 rw [hi,mul_one]
lemma ziY
   (hp:Pairwise fun i j => (p i).Coprime (p j)) (Q:ℕ)
   (F:Finset (zb p))
   (hF : ∀ a∈F,zk p a ≤ Q):F.card ≤ Q^2 := by
 classical
 let e:F → Fin Q × Fin Q := fun a =>
   (⟨zk p a-1,by
     have := zbX p a
     have := hF a a.property
     omega⟩,
    ⟨zbx p a % zk p a,
     (Nat.mod_lt _ (zbX p a)).trans_le (hF a a.property)⟩)
 have he:Function.Injective e := by
   intro a b hab
   have hq:zk p a=zk p b := by
     have h := congrArg (fun t:Fin Q × Fin Q => t.1.val) hab
     have := zbX p a
     have := zbX p b
     change zk p a-1=zk p b-1 at h
     omega
   have hn:zbx p a % zk p a=
       zbx p b % zk p b :=
     congrArg (fun t:Fin Q × Fin Q => t.2.val) hab
   apply Subtype.ext
   apply ziU p hp
   rw [zdE,ziX,ziX,hn,hq]
   rw [Complex.mul_conj',zbW]
   norm_num
 have hcard := Fintype.card_le_of_injective e he
 simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,sq] using hcard
noncomputable def zbc (q:ℕ) (x:ZMod q):ℝ :=
 (if x=0 then (q:ℝ) else 0)-1
lemma zqY {q:ℕ} [NeZero q] (x:ZMod q) :
   (∑ a:ZMod q,if a≠0 then ZMod.stdAddChar (a*x) else 0)=
     (zbc q x:ℂ) := by
 classical
 have hs := AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)
 have he:(∑ a:ZMod q,ZMod.stdAddChar (a*x))=
     (∑ a:ZMod q,if a≠0 then ZMod.stdAddChar (a*x) else 0)+1 := by
   calc
     _ = ∑ a:ZMod q,((if a≠0 then ZMod.stdAddChar (a*x) else 0)+if a=0 then 1 else 0) := by
       apply sum_congr rfl; intro a _
       by_cases ha:a=0 <;> simp [ha,AddChar.map_zero_eq_one]
     _ = _ := by simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
 have hs' : (∑ a:ZMod q,ZMod.stdAddChar (a*x))=if x=0 then (q:ℂ) else 0 := by
   simpa only [ZMod.card,apply_ite,Nat.cast_zero] using hs
 unfold zbc
 push_cast
 rw [hs'] at he
 split_ifs at * <;> push_cast <;> linear_combination -he
omit [∀ j,NeZero (p j)] in
lemma ziZ [DecidableEq J] (U:Finset J) (a:zb p) :
   zT p a=U ↔ ∀j,(a j≠0 ↔ j∈U) := by
 simp only [Finset.ext_iff,zT,mem_filter,mem_univ,true_and]
lemma zqZ [DecidableEq J] (U:Finset J) (z:zb p) :
   (∑ a:zb p,if zT p a=U then zq p a z else 0)=
     ∏ j∈U,(zbc (p j) (z j):ℂ) := by
 classical
 let w := fun j (a:ZMod (p j)) =>
   if (if j∈U then a≠0 else a=0) then ZMod.stdAddChar (a*z j) else 0
 have he (a:zb p):(if zT p a=U then zq p a z else 0)=∏j,w j (a j) := by
   by_cases ha:zT p a=U
   · rw [if_pos ha]
     apply prod_congr rfl; intro j _
     have hj := (ziZ p U a).mp ha j
     by_cases hU:j∈U <;> simp_all [w]
   · rw [if_neg ha]
     have hn : ∃j, ¬ (a j≠0 ↔ j∈U) := by
       simpa only [ziZ,not_forall] using ha
     obtain ⟨j,hj⟩ := hn
     symm
     apply prod_eq_zero (mem_univ j)
     by_cases hU:j∈U <;> simp_all [w]
 simp only [he]
 rw [← Fintype.prod_sum]
 have hj (j:J):(∑ a:ZMod (p j),w j a)=if j∈U then (zbc (p j) (z j):ℂ) else 1 := by
   by_cases hU:j∈U
   · simp only [w,hU,ite_true]
     exact zqY (z j)
   · simp only [w,hU,ite_false,sum_ite_eq',mem_univ,ite_true,zero_mul,AddChar.map_zero_eq_one]
 simp_rw [hj]
 rw [prod_ite_mem]
 simp
noncomputable def zz [DecidableEq J] (U:Finset J) (z:zb p):ℝ :=
 ∏j∈U,zbc (p j) (z j)
lemma zra [DecidableEq J] (U:Finset J) (z:zb p) :
   (zz p U z:ℂ) = ∑a∈univ.filter (fun a => zT p a=U),zq p a z := by
 rw [sum_filter,zqZ]
 simp only [zz,Complex.ofReal_prod]
lemma zrb (a z:zb p):zq p a (-z)=conj (zq p a z) := by
 rw [zgr,zgq,zgr]
lemma zja (a z w:zb p) :
   zq p a (z-w)=zq p a z*conj (zq p a w) := by
 rw [sub_eq_add_neg,ziR,zrb]
noncomputable def zaR [DecidableEq J] (c:zb p → ℂ) (z:zb p):ℂ :=
 ∑a,c a*zq p a z
noncomputable def zbG [DecidableEq J] (L:ℕ) (f:ℕ → ℂ)
   (B:Finset J) (z a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,f n*zd (-(n:ℝ)*zad p a)*
   (zz p B (z-fun j => (n:ZMod (p j))):ℂ)
noncomputable def zaO [DecidableEq J] (W:Finset J)
   (z x:zb p):zb p := fun j => if j∈W then z j else x j
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zrm [DecidableEq J] (U W:Finset J) (z x:zb p) :
   zz p U (zaO p W z x)=
     zz p (U∩W) z*zz p (U\W) x := by
 classical
 have he:U=(U∩W)∪(U\W) := by rw [union_comm,sdiff_union_inter]
 conv_lhs => rw [he]
 rw [zz,prod_union (disjoint_sdiff_inter U W).symm]
 congr 1
 · apply prod_congr rfl; intro j hj
   simp only [zaO,(mem_inter.mp hj).2,ite_true]
 · apply prod_congr rfl; intro j hj
   simp only [zaO,(mem_sdiff.mp hj).2,ite_false]
omit [Fintype J] [∀j,NeZero (p j)] in
lemma zjd [DecidableEq J] (W:Finset J) (z x t:zb p) :
   zaO p W z x-t=zaO p W (z-t) (x-t) := by
 ext j
 by_cases hj:j∈W <;> simp [zaO,hj]
noncomputable def zah [DecidableEq J] (L:ℕ) (f:ℕ → ℝ)
   (U:Finset J) (z:zb p):ℝ :=
 (L:ℝ)⁻¹*∑n∈range L,f n*zz p U (z-fun j => (n:ZMod (p j)))
lemma zgv [DecidableEq J] (L:ℕ) (f:ℕ → ℝ)
   (U W:Finset J) (z x:zb p) :
   (zah p L f U (zaO p W z x):ℂ)=
     zaR p (fun a => if zT p a=U\W then
       zbG p L (fun n => (f n:ℂ)) (U∩W) z a else 0) x := by
 classical
 have he (n:ℕ):(zz p U (zaO p W z x-fun j => (n:ZMod (p j))):ℂ)=
     (zz p (U∩W) (z-fun j => (n:ZMod (p j))):ℂ)*
       ∑a∈univ.filter (fun a => zT p a=U\W),
         zq p a x*conj (zd ((n:ℝ)*zad p a)) := by
   rw [zjd,zrm,Complex.ofReal_mul,
     zra p (U\W)]
   simp only [zja,zfu]
 simp only [zah,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
   Complex.ofReal_sum,he]
 simp only [zaR,zbG,ite_mul,zero_mul]
 rw [← sum_filter]
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl; intro a _
 rw [sum_mul]
 apply sum_congr rfl; intro n _
 rw [show zd (-(n:ℝ)*zad p a)=
     conj (zd ((n:ℝ)*zad p a)) by rw [neg_mul,zcU]]
 ring
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open Finset
section Fiber
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Fiber
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
section FrozenAnalysis
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 {X:J → Type} [instFintypeXj : ∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
end FrozenAnalysis
end SquareDifference
namespace LiftAnalysis
namespace SquareDifference
open Finset
section ActualLift
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zcV (Q:ℕ):Finset (Finset J) :=
 univ.filter (fun U => ∏j∈U,p j≤Q)
noncomputable def zjm (L Q:ℕ) (f:ℕ → ℝ) (x:zb p):ℝ :=
 ∑U∈zcV p Q,zah p L f U x
end ActualLift
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section Projections
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 {X:J → Type} [∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
end Projections
section GroupProjection
variable {J:Type} [Fintype J] [DecidableEq J]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,AddCommGroup (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
end GroupProjection
end SquareDifference
namespace SquareDifference
open Finset
section FrozenFamily
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 (p:J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
end FrozenFamily
end SquareDifference
namespace SquareDifference
open Finset
noncomputable abbrev zU {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zcV p
noncomputable abbrev zQ {J:Type} [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zah p
noncomputable abbrev zN {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zjm p
section LiftProjection
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime]
end LiftProjection
end SquareDifference
namespace SquareDifference
open Finset
instance zAI:Nontrivial za := by
 refine ⟨⟨zf 0,zf 1,?_⟩⟩
 intro h
 apply zfR
 have he := congrFun h (⟨0,by decide⟩ : Fin zc)
 simpa only [zf,pow_zero,pow_one] using he.symm
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
section RootSieve
variable {I:Type} [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
   (ψ : ∀i,AddChar (ZMod (m i)) ℂ)
end RootSieve
section RootSieveComplete
variable {I:Type} [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
   (ψ : ∀i,AddChar (ZMod (m i)) ℂ)
end RootSieveComplete
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
noncomputable def zi (q p:ℕ):ℕ := p^(max 1 (q.factorization p))
lemma zea {q p:ℕ} (hp:p.Prime):0<zi q p := pow_pos hp.pos _
instance zAJ (q p:ℕ) [Fact p.Prime]:NeZero (zi q p) :=
 ⟨(zea (Fact.out:p.Prime)).ne'⟩
noncomputable def zd (t:ℝ):ℂ := Real.fourierChar t
section CRTRootSieve
variable {I:Type} [Fintype I] [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
end CRTRootSieve
section PrimaryCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (q:ℕ) [NeZero q]
 (hq:q∣∏i,zi q (p i))
end PrimaryCoefficient
section KernelCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀ i,Fact (p i).Prime] (hinj:Function.Injective p)
 (b:ℚ) (hb:b.den ∣ ∏ i,zi b.den (p i))
 (R:Finset I) (c : ∀ i,ZMod (p i))
end KernelCoefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
section ActualWeight
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
variable (q:ℕ) [NeZero q] (hpq : ∀i,p i∣q)
end ActualWeight
section CompleteWeight
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
variable (hinj:Function.Injective p) (b:ℚ)
 (hb:b.den∣∏i,zi b.den (p i))
end CompleteWeight
noncomputable def ze (p:ℕ):ℕ := if p=2 then 8 else p
lemma zeP {p:ℕ} (hp:p.Prime):0<ze p := by
 unfold ze
 split_ifs
 · norm_num
 · exact hp.pos
instance {p:ℕ} [Fact p.Prime]:NeZero (ze p) :=
 ⟨(zeP (Fact.out:p.Prime)).ne'⟩
section CompleteCRT
variable {I:Type} [Fintype I] [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
end CompleteCRT
@[simp] lemma zbW (t:ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
lemma zbA (s t:ℝ):zd (s+t) = zd s * zd t := by
 simp [zd,AddChar.map_add_eq_mul]
lemma zcU (t:ℝ):zd (-t) = conj (zd t) := by
 simp only [zd,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
lemma zdE (s t:ℝ):zd (s-t) = zd s * conj (zd t) := by
 rw [sub_eq_add_neg,zbA,zcU]
lemma zdn (t:ℝ) (n:ℕ):zd (n*t) = zd t^n := by
 simpa only [zd,nsmul_eq_mul,Circle.coe_pow] using congrArg (fun z:Circle => (z:ℂ))
   (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
lemma zdo (n:ℤ):zd n = 1 := by
 change Complex.exp (↑(2 * Real.pi * (n:ℝ)) * Complex.I) = 1
 rw [show (↑(2 * Real.pi * (n:ℝ)):ℂ) * Complex.I =
   (n:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
 exact Complex.exp_int_mul_two_pi_mul_I n
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open scoped Classical
section ActualKernelCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
end ActualKernelCoefficient
lemma zeG {p:ℕ} [NeZero p] (a:ZMod p) :
   ZMod.stdAddChar a=zd ((a.val:ℝ)/p) := by
 rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
 change Complex.exp _ = Complex.exp _
 congr 1
 push_cast
 ring
section ActualKernelTerms
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
end ActualKernelTerms
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open Finset
section GridModel
variable {I:Type} [Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
variable (R:Finset I) (c : ∀i,ZMod (p i))
end GridModel
end SquareDifference
namespace SquareDifference
open Finset
section SmallCoordinates
variable {I:Type} [instFintypeI:Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
variable (R:Finset I) (c : ∀i,ZMod (p i))
end SmallCoordinates
end SquareDifference
open Filter
open scoped Topology
namespace SquareDifference
open Finset
section UniformFinal
variable {I:Type} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I → ℕ) [instFactNatPrimepi : ∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
end UniformFinal
end SquareDifference
open Finset Complex
open scoped BigOperators ComplexConjugate
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open Finset
section ActualBilinear
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
end ActualBilinear
end SquareDifference
namespace SquareDifference
open Finset
section ProductDual
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)] (hcop:Pairwise fun i j => (m i).Coprime (m j))
local instance zAL:NeZero (∏i,m i) :=
 ⟨prod_ne_zero_iff.mpr (fun _ _ => NeZero.ne _)⟩
end ProductDual
end SquareDifference
namespace SquareDifference
open Finset
section SmallDual
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
local instance zAM (i:I):NeZero (ze (p i)) :=
 ⟨(zeP (Fact.out:(p i).Prime)).ne'⟩
end SmallDual
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open Finset
section PairFourier
variable {J:Type} [Fintype J] [DecidableEq J]
 (p:J → ℕ) [∀j,NeZero (p j)]
end PairFourier
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open scoped ComplexConjugate
section PairTail
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime]
end PairTail
end SquareDifference
namespace SquareDifference
open Finset
section RootModel
variable {I:Type} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)] (R:Finset I)
end RootModel
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
open scoped ComplexConjugate
section ModelPair
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)]
 (hcop:Pairwise fun i j => (m i).Coprime (m j))
local instance zAN:NeZero (∏i,m i) :=
 ⟨(prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (m i)))).ne'⟩
end ModelPair
end SquareDifference
namespace SquareDifference
open Finset
section RootCombination
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [instNeZeromi : ∀i,NeZero (m i)] (R:Finset I)
end RootCombination
section ActualRootCombination
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
end ActualRootCombination
end SquareDifference
namespace SquareDifference
open Finset
section BilinearGrid
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
end BilinearGrid
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
namespace PairBridge
open LiftAnalysis.SquareDifference
section Fourier
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ)
 [instNeZeropj : ∀j,NeZero (p j)]
lemma zwK {J:Type}
   [Fintype J]
   [DecidableEq J]
   (p:J → ℕ)
   [∀ (j:J),NeZero (p j)] (L:ℕ) (f:ℕ → ℝ) (U:Finset J) (x:zb p) :
   zQ p L f U x=zah p L f U x := rfl
lemma zwL {J:Type}
   [Fintype J]
   [DecidableEq J]
   (p:J → ℕ)
   [∀ (j:J),NeZero (p j)] (Q:ℕ) :
   zU p Q=univ.filter (fun U:Finset J => ∏j∈U,p j≤Q) := rfl
noncomputable def zaZ (L:ℕ) (f:ℕ → ℝ) (a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,(f n:ℂ)*conj (zq p a (fun j => (n:ZMod (p j))))
lemma zwM (L:ℕ) (f:ℕ → ℝ) (z a:zb p) :
   zbG p L (fun n => (f n:ℂ)) ∅ z a=zaZ p L f a := by
 simp only [zbG,zz,prod_empty,Complex.ofReal_one,mul_one,
   zaZ,zfu,neg_mul,LiftAnalysis.SquareDifference.zcU]
lemma zkx (L:ℕ) (f:ℕ → ℝ) (U:Finset J) :
   (fun x => (zQ p L f U x:ℂ))=
     zaR p (fun a => if zT p a=U then zaZ p L f a else 0) := by
 funext x
 have h := LiftAnalysis.SquareDifference.zgv p L f U ∅ (0:zb p) x
 have hc:LiftAnalysis.SquareDifference.zaO p ∅ (0:zb p) x=x := by
   funext j
   simp only [LiftAnalysis.SquareDifference.zaO,notMem_empty,ite_false]
 rw [hc] at h
 simpa only [sdiff_empty,inter_empty,zwM,zwK] using h
lemma zgY {T:Type} (s:Finset T) (c:T → zb p → ℂ) :
   (fun x => ∑t∈s,zaR p (c t) x)=
     zaR p (fun a => ∑t∈s,c t a) := by
 funext x
 simp only [zaR,sum_mul]
 rw [sum_comm]
lemma zky (L Q:ℕ) (f:ℕ → ℝ) :
   (fun x => (zN p L Q f x:ℂ))=
     zaR p (fun a => if zk p a≤Q then zaZ p L f a else 0) := by
 change (fun x => (((∑U∈zU p Q,zQ p L f U x):ℝ):ℂ))=_
 simp only [Complex.ofReal_sum]
 have he (U:Finset J) (x:zb p) := congrFun (zkx p L f U) x
 simp_rw [he]
 rw [zgY]
 congr 1
 funext a
 simp only [zwL,sum_filter]
 rw [sum_eq_single (zT p a)]
 · simp only [ite_true,LiftAnalysis.SquareDifference.zk]
   rfl
 · intro U _ hU
   by_cases h : ∏j∈U,p j≤Q
   · simp only [h,ite_true,Ne.symm hU,ite_false]
   · simp only [h,ite_false]
 · simp
lemma zwO {J:Type}
   [Fintype J]
   [DecidableEq J]
   (p:J → ℕ)
   [∀ (j:J),NeZero (p j)] (L:ℕ) (hL:0<L) (f:ℕ → ℝ) (M:ℝ)
   (hf : ∀n<L,|f n|≤M) (a:zb p) : ‖zaZ p L f a‖≤M := by
 rw [zaZ,norm_mul,norm_inv,Complex.norm_natCast]
 have hM:0≤M := (abs_nonneg (f 0)).trans (hf 0 hL)
 have hs : ‖∑n∈range L,(f n:ℂ)*conj (zq p a (fun j => (n:ZMod (p j))))‖≤L*M := by
   apply (norm_sum_le _ _).trans
   calc
     _ ≤ ∑n∈range L,M := by
       apply sum_le_sum
       intro n hn
       simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,ziT,mul_one] using hf n (mem_range.mp hn)
     _ = _ := by simp
 have hL0:(L:ℝ)≠0 := by exact_mod_cast hL.ne'
 calc
   _ ≤ (L:ℝ)⁻¹*(L*M) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg L))
   _ = M := by field_simp
lemma zwP (hp:Pairwise fun i j => (p i).Coprime (p j))
   (L Q:ℕ) (hL:0<L) (f:ℕ → ℝ) (M:ℝ) (hM:0≤M)
   (hf : ∀n<L,|f n|≤M) (x:zb p) :
   |zN p L Q f x|≤(Q:ℝ)^2*M := by
 have h := congrFun (zky p L Q f) x
 have hh : ‖zaR p (fun a => if zk p a≤Q then zaZ p L f a else 0) x‖≤(Q:ℝ)^2*M := by
   unfold zaR
   simp only [ite_mul,zero_mul]
   rw [←sum_filter]
   calc
     _ ≤ ∑a∈univ.filter (fun a => zk p a≤Q),‖zaZ p L f a*zq p a x‖ := norm_sum_le _ _
     _ ≤ ∑a∈univ.filter (fun a => zk p a≤Q),M := by
       apply sum_le_sum
       intro a _
       simpa only [norm_mul,ziT,mul_one] using zwO p L hL f M hf a
     _ = ((univ.filter (fun a => zk p a≤Q)).card:ℝ)*M := by simp
     _ ≤ (Q:ℝ)^2*M := by
       apply mul_le_mul_of_nonneg_right _ hM
       exact_mod_cast ziY p hp Q _ (fun a ha => (mem_filter.mp ha).2)
 rw [←h,Complex.norm_real,Real.norm_eq_abs] at hh
 exact hh
end Fourier
end PairBridge
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zaC (A:Finset ℕ) (n:ℕ):ℝ := if n∈A then 1 else 0
lemma zgZ (A:Finset ℕ) (n:ℕ) : |zaC A n|≤1 := by
 unfold zaC
 split_ifs <;> norm_num
section Functional
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
noncomputable def zcK (N Q:ℕ) (A:Finset ℕ):ℝ :=
 zv (zK p) (zN p N Q (zaC A))
end Functional
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section ResidueCombine
variable {J:Type} [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
 (hp:Pairwise fun i j => (p i).Coprime (p j))
 (M:ℕ) [instNeZeroM:NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
end ResidueCombine
section ActualResidueTransfer
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
 (hp:Pairwise fun i j => (p i).Coprime (p j))
 (M:ℕ) [NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
end ActualResidueTransfer
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
namespace SquareDifference
open Finset
section SupportCounting
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime] (hinj:Function.Injective p)
include hinj
end SupportCounting
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section TensorExpansion
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
end TensorExpansion
end SquareDifference
namespace SquareDifference
open Finset
section TensorFreeze
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (M L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
end TensorFreeze
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section TensorPair
variable {J V:Type} [Fintype J] [instDecidableEqJ:DecidableEq J] [Fintype V] [DecidableEq V]
 {X Ω:J → Type} [instFintypeXj : ∀j,Fintype (X j)] [∀j,DecidableEq (X j)] [∀j,Fintype (Ω j)]
 (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (u v:V)
 (a b : ∀j,Ω j → X j)
end TensorPair
section PiProduct
variable {J:Type} [Fintype J] [DecidableEq J] {X Y:J → Type}
 [∀j,Fintype (X j)] [∀j,Fintype (Y j)]
end PiProduct
section FrozenPair
variable [Fintype za] [DecidableEq za]
open LiftAnalysis.SquareDifference PairBridge
variable {J:Type} [Fintype J] [DecidableEq J]
 (p:J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,zG ≤ (p j:ℝ))
end FrozenPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Localized
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
 (hL : ∀j F,(∀z,0≤F z) → 0≤L j F) (hm : ∀j,L j (fun _ => 1)=1)
end Localized
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zao {V:Type} (u v:V) := {w:V // w≠u ∧ w≠v}
instance {V:Type} [Fintype V] [DecidableEq V] (u v:V):Fintype (zao u v) := inferInstanceAs (Fintype {w:V // w≠u ∧ w≠v})
instance {V:Type} [DecidableEq V] (u v:V):DecidableEq (zao u v) := inferInstanceAs (DecidableEq {w:V // w≠u ∧ w≠v})
section PieceBound
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J → ℕ) [∀j,Fact (p j).Prime]
end PieceBound
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section KernelPair
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (R:Finset I) (c : ∀i,ZMod (p i))
end KernelPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Reindex
variable {J K:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] [instFintypeK:Fintype K] [instDecidableEqK:DecidableEq K]
 (p:J → ℕ) (m:K → ℕ) [instNeZeropj : ∀j,NeZero (p j)] [∀k,NeZero (m k)]
 (e:K ≃ J) (hm:m=fun k => p (e k))
end Reindex
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Indexed
variable {S J:Type} [instFintypeS:Fintype S] [instDecidableEqS:DecidableEq S] [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ)
abbrev zI:S ⊕ J → ℕ := Sum.elim ps p
noncomputable def zbt (B:Finset J):Finset (S ⊕ J) := univ.disjSum B
@[simp] lemma zfH {S:Type}
   {J:Type}
   [Fintype S]
   [DecidableEq S]
   [Fintype J]
   [DecidableEq J] (B:Finset J) (s:S):Sum.inl s∈zbt (S:=S) B := by simp [zbt]
@[simp] lemma zhh {S:Type}
   {J:Type}
   [Fintype S]
   [DecidableEq S]
   [Fintype J]
   [DecidableEq J] (B:Finset J) (j:J):Sum.inr j∈zbt (S:=S) B ↔ j∈B := by simp [zbt]
instance zAO [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] :
   ∀i,Fact (zI ps p i).Prime := fun i => by cases i <;> dsimp [zI] <;> infer_instance
end Indexed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Extended
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
end Extended
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Small
variable {S:Type} [Fintype S] [instDecidableEqS:DecidableEq S] (ps:S → ℕ)
noncomputable def zl:ℕ := ∏s,ze (ps s)
lemma zkY {S:Type}
   [Fintype S]
   [DecidableEq S]
   (ps:S → ℕ) (s:S):ze (ps s)∣zl ps := dvd_prod_of_mem _ (mem_univ s)
noncomputable def zdb (s:S):ZMod (zl ps) →+* ZMod (ze (ps s)) :=
 ZMod.castHom (zkY ps s) _
@[simp] lemma zyy (s:S) (n:ℕ):zdb ps s (n:ZMod (zl ps))=(n:ZMod (ze (ps s))) := map_natCast _ _
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Roots
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [instFactNatPrimepsi : ∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Roots
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section LowPair
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end LowPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section FullPair
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end FullPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section GenericLow
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J → ℕ) [∀j,Fact (p j).Prime]
end GenericLow
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Low
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Low
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zg:ℝ := 1/100000
noncomputable def zw (N:ℕ) (a:ℝ):ℕ := ⌊(N:ℝ)^a⌋₊
lemma zeV:zg≤1 := by norm_num [zg]
lemma zcv (N:ℕ) (a:ℝ):(zw N a:ℝ)≤(N:ℝ)^a :=
 Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
lemma zek (N:ℕ) (hN:1≤N) (a:ℝ) (ha:a≤1):zw N a≤N := by
 have hh := (zcv N a).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ha)
 rw [Real.rpow_one] at hh
 exact_mod_cast hh
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Ordered
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Ordered
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Global
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Global
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zln {X:Type} (L:(X → ℝ) →ₗ[ℝ] ℝ) (c:ℝ):L (fun _ => c)=c*L (fun _ => 1) := by
 rw [show (fun _:X => c)=c • (fun _:X => (1:ℝ)) by ext; simp]
 exact L.map_smul c (fun _ => (1:ℝ))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
def zAk (P:ℕ):Finset ℕ := (range P).filter Nat.Prime
def zAl (P N:ℕ):Finset ℕ := (Icc P N).filter Nat.Prime
abbrev zfL (P:ℕ) := ↥(zAk P)
abbrev zeo (P N:ℕ) := ↥(zAl P N)
def zbE (P:ℕ):zfL P → ℕ := Subtype.val
def zcM (P N:ℕ):zeo P N → ℕ := Subtype.val
instance zAP (P:ℕ) (s:zfL P):Fact (zbE P s).Prime :=
 ⟨(mem_filter.mp s.property).2⟩
instance zAQ (P N:ℕ) (s:zeo P N):Fact (zcM P N s).Prime :=
 ⟨(mem_filter.mp s.property).2⟩
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
lemma zAt {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤L F)
   (hm:L (fun _ => 1)=1) (f:X → ℝ) (R:ℝ) (hf : ∀x,|f x|≤R) :
   zv L f≤R^(Fintype.card V) := by
 change L (fun z => ∏v,f (z v))≤_
 calc
   _ ≤ L (fun _ => R^(Fintype.card V)) := by
     apply zdW L hpos
     intro z
     calc
       _ ≤ |∏v,f (z v)| := le_abs_self _
       _ = ∏v,|f (z v)| := abs_prod _ _
       _ ≤ ∏_v:V,R := prod_le_prod (fun _ _ => abs_nonneg _) (fun v _ => hf (z v))
       _ = _ := by rw [prod_const,card_univ]
   _ = _ := by rw [zln,hm,mul_one]
lemma zAu {J:Type} [Fintype J] [DecidableEq J]
   (p:J → ℕ) [∀j,Fact (p j).Prime] (hinj:Function.Injective p)
   (hp : ∀j,zG≤(p j:ℝ)) (N:ℕ) (hN:1≤N) (A:Finset ℕ) :
   zcK p N (zw N zg) A≤(N:ℝ)^(2*Fintype.card za) := by
 have hcop:Pairwise fun i j => (p i).Coprime (p j) := by
   intro i j hij
   exact ((Fact.out:(p i).Prime).coprime_iff_not_dvd.mpr
     (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out:(p i).Prime) (Fact.out:(p j).Prime)).mp h))))
 have hpt (x:zb p) : |zN p N (zw N zg) (zaC A) x|≤(zw N zg:ℝ)^2 := by
   simpa only [mul_one] using (PairBridge.zwP p hcop N (zw N zg) (by omega) (zaC A) 1 (by norm_num) (fun n _ => zgZ A n) x)
 have hh := zAt (zK p) (zdA (fun j => zaj (p:=p j)) (fun _ => zfm))
   (zga p hp) (zN p N (zw N zg) (zaC A))
   ((zw N zg:ℝ)^2) hpt
 apply hh.trans
 rw [←pow_mul]
 exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast zek N hN zg zeV) _
end SquareDifference
end
end OAI
open Filter
open scoped Pointwise Topology

open Finset OAI.SquareDifference
lemma validity_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (Y:zag S → ZMod q) :
   zaz S Y = (∏ e ∈ (by classical exact if S.card ≤ 80 then univ.filter fun e:zag S × zag S =>
         80+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate zn).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) := by
 unfold zaz zay zbS zJ zbh zx
 congr!
lemma weight_expl (S:Finset (Fin zc)) (i:za → zS S):zbu S i = Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin 24 × Fin 24 // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*((24:ℕ):ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) := by
 unfold zbu zaJ zdg zap zab zaF zam
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma component_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (G:(za → ZMod q) → ℝ) :
   zM S G = (let H := 24; let T := 80; let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
     univ.expect fun Y:E → ZMod q => univ.expect fun i:(Fin (2*T+1) → Equiv.Perm (Fin H)) → Fin ((H.factorial/2)^S.card) =>
     (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
         T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
     Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) *
     G fun v => Y (fun b => v b.1,i v)) := by
 unfold zM
 simp only [validity_expl,weight_expl]
 rfl
lemma law_apply {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀ j,Fact (p j).Prime] (F:(za → ∀ j,ZMod (p j)) → ℝ) :
   zK p F = ∑ z : ∀ j,za → ZMod (p j),(∏ j,(zaP (p := p j) fun _ => 1)⁻¹ * zaP (p := p j) fun y => if y = z j then 1 else 0) * F (fun v j => z j v) := by
 unfold zK zm zy zaj
 simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,zdi]
open OAI.SquareDifference Finset Filter
open OAI.SquareDifference Filter Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green65_green_65_R1_H2_R1_H2_R1.H1 := by
  have he : ∀ᶠ P : ℕ in atTop, zG ≤ (P:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [he] with P hP
  intro t
  obtain ⟨K,heq⟩ : ∃ K:ℝ, (t:ℝ)^(2*Fintype.card za) = K := ⟨_,rfl⟩
  refine ⟨K,?_⟩
  intro N hN hn B hc hb ht A hA hf
  let p : B → ℕ := Subtype.val
  letI : ∀ j:B, Fact (p j).Prime := fun j => ⟨(hb j j.2).2⟩
  have hu := zAu p Subtype.val_injective (fun j => hP.trans (by exact_mod_cast (hb j j.2).1)) N hN A
  have hmono : (N:ℝ)^(2*Fintype.card za) ≤ (t:ℝ)^(2*Fintype.card za) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _
  rw [heq] at hmono
  replace hu := hu.trans hmono
  unfold zcK zv zj at hu
  rw [law_apply] at hu
  unfold zaP zaW at hu
  simp only [component_expl] at hu
  unfold zN OAI.LiftAnalysis.SquareDifference.zjm OAI.LiftAnalysis.SquareDifference.zcV OAI.LiftAnalysis.SquareDifference.zah OAI.LiftAnalysis.SquareDifference.zz OAI.LiftAnalysis.SquareDifference.zbc zaC zw zg zc zx at hu
  simp only [Nat.zero_le,and_true]
  exact hu
