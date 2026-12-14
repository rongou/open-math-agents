import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3

-- Credit: @JinhyeokYun
/-! A fixed number of ordinary-chain starts forces a uniform bound
for the binary exponent in an Euler balance. No bound on the
multiplicative order of two at a moving prime is assumed. -/
namespace Fibre257
open Finset

def starts (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ¬ ∃ p ∈ S, q + 1 = 2*p

private theorem mass {S : Finset ℕ} {X w : ℕ}
    (hx : 0 < X) (pr : ∀ p ∈ S, Nat.Prime p)
    (big : ∀ p ∈ S, X < p) (count : (starts S).card ≤ w) :
    (∑ p ∈ S, 1 / (p:ℚ)) ≤ 3*(w:ℚ)/X := by
  let T := S.filter fun q => ∃ p ∈ S, q+1 = 2*p
  have x : (0:ℚ) < X := by exact_mod_cast hx
  have small : ∑ q ∈ starts S, 1 / (q:ℚ) ≤ (w:ℚ)/X := by
    calc
      _ ≤ ∑ _q ∈ starts S, 1 / (X:ℚ) := sum_le_sum fun q hq =>
        div_le_div_of_nonneg_left (by norm_num) x
          (by exact_mod_cast (big q (mem_filter.mp hq).1).le)
      _ = ((starts S).card:ℚ)/X := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast count) x.le
  let f (q : ℕ) := (q+1)/2
  have de (q : ℕ) (h : q ∈ T) : f q ∈ S ∧ q+1 = 2*f q := by
    obtain ⟨_,p,hp,eq⟩ := mem_filter.mp h
    have : f q = p := by unfold f; omega
    rw [this]
    exact ⟨hp,eq⟩
  have inj : Set.InjOn f T := by
    intro p hp q hq e
    have := (de p hp).2
    have := (de q hq).2
    omega
  have part : (∑ q ∈ T, 1 / (q:ℚ)) ≤ (2/3:ℚ)*∑ p ∈ S, 1 / (p:ℚ) := by
    calc
      _ ≤ ∑ q ∈ T, (2/3:ℚ) * (1 / (f q:ℚ)) := sum_le_sum fun q hq => by
        have hp := (pr _ (de q hq).1).two_le
        have he := (de q hq).2
        have u : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
        have v : (0:ℚ) < f q := by exact_mod_cast (show 0 < f q by omega)
        have c : 3*(f q:ℚ) ≤ 2*q := by exact_mod_cast (show 3*f q ≤ 2*q by omega)
        field_simp
        linarith
      _ = (2/3:ℚ)*∑ p ∈ T.image f, 1 / (p:ℚ) := by rw [← mul_sum, sum_image inj]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
          exact (de q hq).1
        · intros; positivity
  have e : (∑ q ∈ T, 1 / (q:ℚ)) + (∑ q ∈ starts S, 1 / (q:ℚ)) =
      ∑ q ∈ S, 1 / (q:ℚ) := sum_filter_add_sum_filter_not _ _ _
  rw [mul_div_assoc]
  linarith

private theorem loss (S : Finset ℕ) (pr : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, ((p:ℚ)+1)) ≤ (∏ p ∈ S, (p:ℚ)) +
      (∏ p ∈ S, ((p:ℚ)+1)) * ∑ p ∈ S, 1 / (p:ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have u : (0:ℚ)<p := by exact_mod_cast pr p (mem_insert_self ..)
    have b := mul_le_mul_of_nonneg_left
      (ih (fun q hq => pr q (mem_insert_of_mem hq))) u.le
    rw [prod_insert hp,prod_insert hp,sum_insert hp]
    have c : (p:ℚ)*(1 / (p:ℚ)) = 1 := by field_simp
    have f : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * (1 / (p:ℚ)) := by positivity
    have g : 0 ≤ (∏ p ∈ S, ((p:ℚ)+1)) * ∑ q ∈ S, 1 / (q:ℚ) := by positivity
    nlinarith only [b,f,g,congrArg (fun z => (∏ p ∈ S, ((p:ℚ)+1))*z) c]

private theorem reach {S : Finset ℕ} {X w t c d : ℕ}
    (hx : 0 < X) (ht : X ≤ t) (hc : 0 < c) (pr : ∀ p ∈ S, Nat.Prime p)
    (big : ∀ p ∈ S, X < p) (count : (starts S).card ≤ w)
    (eqn : (t+1)*c*(∏ q ∈ S, (q+1)) = t*d*(∏ q ∈ S, q)) :
    X ≤ (1+3*w)*d := by
  have cd : c < d := by
    by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left t bad)
      (show (∏ q ∈ S, q) ≤ ∏ q ∈ S, (q+1) from prod_le_prod' (fun q _ => Nat.le_succ q))
    have p : 0 < ∏ q ∈ S, (q+1) := prod_pos (fun q _ => Nat.succ_pos _)
    exact not_lt_of_ge (eqn.le.trans h)
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self t) hc) p)
  let N := ∏ p ∈ S, ((p:ℚ)+1)
  let P := ∏ p ∈ S, (p:ℚ)
  have n : 0 < N := by unfold N; positivity
  have x : (0:ℚ)<X := by exact_mod_cast hx
  have h : (X:ℚ) ≤ t := by exact_mod_cast ht
  have r : (c:ℚ)+1 ≤ d := by exact_mod_cast cd
  have e : ((t:ℚ)+1)*c*N = (t:ℚ)*d*P := by
    unfold N P
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using
      congrArg (Nat.cast : ℕ → ℚ) eqn
  have b : N ≤ P + N*(3*w/X) := by
    exact (loss S (fun q hq => (pr q hq).pos)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (mass hx pr big count) n.le) _)
  have g : N*X ≤ P*X+N*(3*w) := by
    field_simp at b
    nlinarith only [b]
  have result : (X:ℚ) ≤ (1+3*w)*d := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < ((t:ℚ)+1)*N by positivity)
    have b₁ := mul_le_mul_of_nonneg_left g (show 0 ≤ (t:ℚ)*d by positivity)
    have b₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ (d:ℚ)*N by positivity)
    have b₃ := mul_le_mul_of_nonneg_right r (show 0 ≤ ((t:ℚ)+1)*N*X by positivity)
    nlinarith only [b₁,b₂,b₃,congrArg (fun z => z*(X:ℚ)) e,
      show (0:ℚ) ≤ (w:ℚ)*d*N by positivity,show (0:ℚ) ≤ (d:ℚ)*N by positivity]
  exact_mod_cast result

private theorem ancestry (S : Finset ℕ) (pr : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) :
    ∀ q ∈ S, ∃ p ∈ starts S, ∃ i < p-1, q = (p-1)*2^i+1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    have prime := (pr q hq).1
    have size := prime.two_le
    by_cases basic : ∃ y ∈ S, q+1 = 2*y
    · obtain ⟨y,hy,eq⟩ := basic
      obtain ⟨p,hp,i,hi,hform⟩ := ih y (by omega) hy
      have ep : q = (p-1)*2^(i+1)+1 := by rw [pow_succ]; nlinarith only [eq,hform]
      refine ⟨p,hp,i+1,?_,ep⟩
      by_contra! h
      have hi' : i+1 = p-1 := by omega
      obtain ⟨pp,ne⟩ := pr p (mem_filter.mp hp).1
      have pp2 := pp.two_le
      have : Fact p.Prime := ⟨pp⟩
      have two : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
        exact ne ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left pp.ne_one)
      have dvd : p ∣ q := by
        apply (ZMod.natCast_eq_zero_iff q p).mp
        rw [ep,hi',Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
          ZMod.pow_card_sub_one_eq_one two,mul_one,← Nat.cast_add,
          Nat.sub_add_cancel (by omega : 1 ≤ p),ZMod.natCast_self]
      have hpq := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
      have le := Nat.le_mul_of_pos_right (p-1) (show 0 < 2^i by positivity)
      omega
    · exact ⟨q,mem_filter.mpr ⟨hq,basic⟩,0,by omega,by rw [pow_zero,mul_one];omega⟩

theorem force (D w k : ℕ) :
    ∃ X : ℕ, 0 < X ∧ ∀ (t C : ℕ) (S : Finset ℕ), X ≤ t → 0 < C →
      (∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) → (starts S).card ≤ w →
      (t+1)*C*(∏ p ∈ S, (p+1)) = t*D*(∏ p ∈ S, p) →
      k ≤ ((starts S).filter (fun p => p ≤ X)).card := by
  induction k with
  | zero => exact ⟨1,by decide,fun _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨B,hB,old⟩ := ih
    let M := B*2^B+1
    let X := B+2*M+(1+3*w)*(D*M^(M+1))+1
    have bx : B < X := by unfold X; omega
    have mx : 2*M < X := by unfold X; omega
    have m : 0 < M := by unfold M; omega
    refine ⟨X,by omega,?_⟩
    intro t C S ht hc pr count eq
    by_contra! bad
    have small := old t C S (by omega) hc pr count eq
    have sb : (starts S).filter (fun p => p ≤ B) ⊆ (starts S).filter (fun p => p ≤ X) :=
      fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans bx.le⟩
    have same := eq_of_subset_of_card_le sb (by omega)
    let U := S.filter (fun p => p ≤ X)
    let R := S \ U
    have sub : U ⊆ S := filter_subset _ _
    have lo (p : ℕ) (hp : p ∈ U) : p ≤ M := by
      obtain ⟨h,px⟩ := mem_filter.mp hp
      obtain ⟨q,hq,j,hj,form⟩ := ancestry S pr p h
      have qp : q ≤ p := by
        have := Nat.le_mul_of_pos_right (q-1) (show 0 < 2^j by positivity)
        omega
      have hqB : q ≤ B := (mem_filter.mp (show q ∈ (starts S).filter
        (fun p => p ≤ B) by rw [same]; exact mem_filter.mpr ⟨hq,qp.trans px⟩)).2
      rw [form]
      exact Nat.add_le_add_right (Nat.mul_le_mul (by omega : q-1 ≤ B)
        (Nat.pow_le_pow_right (by decide) (by omega : j ≤ B))) _
    have high (p : ℕ) (hp : p ∈ R) : X < p := by
      obtain ⟨sp,nu⟩ := mem_sdiff.mp hp
      exact not_le.mp (fun h => nu (mem_filter.mpr ⟨sp,h⟩))
    have subR : R ⊆ S := sdiff_subset
    have few : starts R ⊆ starts S := by
      intro q hq
      obtain ⟨h,root⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨subR h, ?_⟩
      rintro ⟨p,hp,he⟩
      by_cases low : p ∈ U
      · have := lo p low
        have := high q h
        omega
      exact root ⟨p,mem_sdiff.mpr ⟨hp,low⟩,he⟩
    have tail : (t+1)*(C*∏ p ∈ U, (p+1))*(∏ p ∈ R, (p+1)) =
        t*(D*∏ p ∈ U, p)*(∏ p ∈ R, p) := by
      rw [← prod_sdiff sub (f := fun q => q+1), ← prod_sdiff sub (f := fun q => q)] at eq
      unfold R
      linear_combination (norm := ring) eq
    have h := reach (by omega : 0 < X) ht
      (Nat.mul_pos hc (prod_pos (fun q _ => Nat.succ_pos q)))
      (fun p hp => (pr p (subR hp)).1) high ((card_le_card few).trans count) tail
    have c : U.card ≤ M+1 := by
      rw [← card_range (M+1)]
      exact card_le_card (show U ⊆ range (M+1) from fun p hp => mem_range.mpr (Nat.lt_succ_of_le (lo p hp)))
    have u : (∏ p ∈ U, p) ≤ M^(M+1) := by
      apply le_trans _ (Nat.pow_le_pow_right m c)
      rw [← prod_const]
      exact prod_le_prod' lo
    exact not_le_of_gt (show (1+3*w)*(D*M^(M+1)) < X by unfold X; omega)
      (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)))

end Fibre257

namespace Fibre257
open Finset

private theorem shorten {a e b E K : ℕ} (pos : 0 < K) (cost : K ≤ 2^b)
    (paid : K ∣ 2^(a+1)*257^e) (he : e ≤ E) : K ∣ 2^b*257^E := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases h : p = 2
  · subst p
    have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd pos hpk).trans cost)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
  have cop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have lifted := ((cop.pow_left k).pow_right (a+1)).dvd_of_dvd_mul_left (hpk.trans paid)
  exact dvd_mul_of_dvd_right (lifted.trans (pow_dvd_pow _ he)) _

private theorem subset_ratio {a e : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (∏ p ∈ T, (p+1)) ≤ 2*(∏ p ∈ T,p) := by
  have pn : 0 < ∏ p ∈ P \ T, p :=
    prod_pos fun p hp => (prime p (mem_sdiff.mp hp).1).pos
  have h : (∏ p ∈ P \ T, p) ≤ ∏ p ∈ P \ T, (p+1) :=
    prod_le_prod' fun p _ => Nat.le_succ _
  rw [← prod_sdiff sub (f := fun p => p+1), ← prod_sdiff sub (f := fun p => p),
    pow_succ (2:ℕ) a] at bal
  apply le_of_mul_le_mul_left _ (show 0 < 2^a*257^e*(∏ p ∈ P \ T, p) from by positivity)
  calc
    _ ≤ (2^a+1)*(1+257^e)*((∏ p ∈ P \ T, (p+1))*(∏ p ∈ T, (p+1))) := by
      rw [mul_assoc (2^a*257^e)]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul_right _ h)
    _ = _ := by rw [bal]; ring

theorem balance {a e E b F : ℕ} {P T : Finset ℕ}
    (prime : ∀ p ∈ P, Nat.Prime p) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p))
    (he : e ≤ E) (seed : 257*F = 2^b+1) (dv : F ∣ 2^a+1)
    (cover : ∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1)
    (closed : ∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) :
    ∃ C : ℕ, 0 < C ∧ (2^b+1)*C*(∏ p ∈ T, (p+1)) =
      2^b * 257^(E+1)*(∏ p ∈ T,p) := by
  let Y := F*(∏ p ∈ T, (p+1))
  have fp : 0 < F := by
    by_contra! bad
    rw [show F = 0 by omega,mul_zero] at seed
    exact Nat.succ_ne_zero _ seed.symm
  have yp : 0 < Y := Nat.mul_pos fp (prod_pos fun _ _ => Nat.succ_pos _)
  have tp : 0 < ∏ p ∈ T,p := prod_pos fun p hp => (prime p (sub hp)).pos
  have subset : T ⊆ Y.primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨prime q (sub hq), ?_, yp.ne'⟩
    rcases cover q hq with hd|⟨p,hp,hd⟩
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun p => p+1) hp)) _
  have d : (∏ p ∈ T,p) ∣ Y := (prod_dvd_prod_of_subset _ _ (fun p => p) subset).trans
    Y.prod_primeFactors_dvd
  obtain ⟨K,hK⟩ := d
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hK; omega)
  have low : K ≤ 2^b := by
    apply le_of_mul_le_mul_left _ tp
    rw [← hK]
    exact (Nat.mul_le_mul_left F (subset_ratio prime sub bal)).trans (by
      rw [← mul_assoc, mul_comm (F*2)]
      exact Nat.mul_le_mul_left _ (by nlinarith only [seed,fp]))
  have paid : K ∣ 2^(a+1)*257^e*(∏ p ∈ P \ T,p) := by
    apply Nat.dvd_of_mul_dvd_mul_left tp
    rw [← hK,mul_left_comm, mul_comm (∏ p ∈ T,p), prod_sdiff sub, ← bal]
    exact mul_dvd_mul (dvd_mul_of_dvd_left dv _) (prod_dvd_prod_of_subset _ _ _ sub)
  have cop : Nat.Coprime K (∏ p ∈ P \ T,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨mem,out⟩ := mem_sdiff.mp hq
    apply ((prime q mem).coprime_iff_not_dvd.mpr _).symm
    intro hd
    have qy : q ∣ Y := by rw [hK]; exact dvd_mul_of_dvd_right hd _
    apply out (closed q mem ?_)
    rcases (prime q mem).dvd_mul.mp qy with h|h
    · exact Or.inl h
    · exact Or.inr (((prime q mem).prime.dvd_finsetProd_iff (fun p => p+1)).mp h)
  have short := shorten kp low (cop.dvd_of_dvd_mul_right paid) he
  obtain ⟨C,hC⟩ := short
  have cp : 0 < C := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at hC
    exact (by positivity : 0 < 2^b*257^E).ne' hC)
  refine ⟨C,cp,?_⟩
  calc
    _ = 257*Y*C := by unfold Y; rw [← seed]; ring
    _ = 257*(∏ p ∈ T,p)*(K*C) := by rw [hK]; ring
    _ = _ := by rw [← hC,pow_succ 257 E]; ring

end Fibre257

namespace Fibre257
open Finset Classical

theorem mark_count {a e : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 257) (sub : T ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p)) :
    (T.filter fun p => 257 ∣ p + 1).card ≤ e := by
  let M := T.filter fun p => 257 ∣ p+1
  have h : M ⊆ P := (filter_subset _ _).trans sub
  have pm : (257:ℕ)^M.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd (s:=M) (fun _ => 257) (fun p => p+1)
      (fun _ hp => (mem_filter.mp hp).2)).trans (prod_dvd_prod_of_subset _ _ _ h)
  have dvd : (257:ℕ)^M.card ∣ 2^(a+1)*257^e*(∏ p ∈ P,p) :=
    bal ▸ dvd_mul_of_dvd_right pm ((2^a+1)*(1+257^e))
  have hz : Nat.Prime 257 := by norm_num
  have odd : Nat.Coprime 257 2 := by decide
  have cop : Nat.Coprime 257 (∏ p ∈ P,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    exact fun p hp => hz.coprime_iff_not_dvd.mpr (fun hd =>
      (hP p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp hd).symm)
  have k := (cop.pow_left M.card).dvd_of_dvd_mul_right dvd
  have stop := ((odd.pow_left M.card).pow_right (a+1)).dvd_of_dvd_mul_left k
  exact (Nat.pow_dvd_pow_iff_le_right hz.one_lt).mp stop

theorem count {W e : ℕ} {T : Finset ℕ}
    (pr : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2)
    (closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T)
    (bases : (T.filter fun p => ¬ ∃ q ∈ T, ∃ v ≥ 1, p+1=2^v*q).card +
      (T.filter fun q => ∀ p ∈ T, ¬ q ∣ p+1).card ≤
      2*(T.filter fun p => ∀ q ∈ T, ¬ q ∣ p+1).card +
        (T.filter fun p => 257 ∣ p+1).card)
    (marked : (T.filter fun p => 257 ∣ p+1).card ≤ e)
    (wide : (T.filter fun p => 4 ∣ p+1).card ≤ W) :
    (starts T).card ≤ 3*(W+e) := by
  let L := T.filter fun p => ∀ q ∈ T, ¬ q ∣ p+1
  let H := T.filter fun p => 4 ∣ p+1
  let M := T.filter fun p => 257 ∣ p+1
  let U := T.filter fun p => ¬ ∃ q ∈ T, ∃ v ≥ 1, p+1=2^v*q
  have leaves : L ⊆ H ∪ M := by
    intro p hp
    obtain ⟨pt,leaf⟩ := mem_filter.mp hp
    by_cases w : 4 ∣ p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨pt,w⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨pt,?_⟩)
    have prp := (pr p pt).1
    have odd := prp.odd_of_ne_two (pr p pt).2
    obtain ⟨i,hi⟩ := odd
    have i0 := prp.two_le
    let q := ((p+1)/2).minFac
    have prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have d : q ∣ (p+1)/2 := Nat.minFac_dvd _
    have two : 2 ∣ p+1 := by omega
    have dq := d.trans (Nat.div_dvd_of_dvd two)
    have nq : q ≠ 2 := fun h => w (by rw [h] at d; omega)
    by_cases bad : q=257
    · rwa [← bad]
    exact False.elim (leaf q (closed q prime nq bad p pt dq) dq)
  have normal : starts T ⊆ U ∪ H := by
    intro p hp
    obtain ⟨pt,h⟩ := mem_filter.mp hp
    by_cases wide : 4 ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨pt,wide⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨pt,?_⟩)
    rintro ⟨q,hq,v,hv,form⟩
    by_cases eq : v=1
    · exact h ⟨q,hq,by simpa [eq] using form⟩
    exact wide (by rw [form]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ v)) _)
  have l := (card_le_card leaves).trans (card_union_le _ _)
  have u := (card_le_card normal).trans (card_union_le _ _)
  change M.card ≤ e at marked
  change H.card ≤ W at wide
  change U.card + _ ≤ 2*L.card + M.card at bases
  omega

theorem forest {F : ℕ} {P : Finset ℕ}
    (T : Finset ℕ)
    (eq : T = P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p) :
    (∀ q ∈ T, q ∣ F ∨ ∃ p ∈ T, q ∣ p+1) ∧
    (∀ q ∈ P, q ∣ F ∨ (∃ p ∈ T, q ∣ p+1) → q ∈ T) := by
  subst T
  constructor
  · intro q hq
    obtain ⟨_,r,rp,rd,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl rd
    | @tail p _ prev edge =>
      exact Or.inr ⟨p,mem_filter.mpr ⟨edge.1,r,rp,rd,prev⟩,edge.2.2⟩
  · intro q hq hd
    rcases hd with h|⟨p,hp,he⟩
    · exact mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
    obtain ⟨pp,r,rp,rd,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,rp,rd,path.tail ⟨pp,hq,he⟩⟩

theorem seed {a l : ℕ} (ha : a%16 = 8) (hd : l ∣ a/8) :
    257*((2^(8*l)+1)/257) = 2^(8*l)+1 ∧ ((2^(8*l)+1)/257) ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ := hd
  have odd : Odd (l*k) := ⟨a/16,by omega⟩
  obtain ⟨ol,ok⟩ := Nat.odd_mul.mp odd
  have one : 257 ∣ 2^(8*l)+1 := by
    rw [show (257 : ℕ) = 2^8+1 by decide, pow_mul (2:ℕ) 8 l]
    simpa only [one_pow] using ol.nat_add_dvd_pow_add_pow (2^8) 1
  refine ⟨Nat.mul_div_cancel' one,(Nat.div_dvd_of_dvd one).trans ?_⟩
  have split : a = 8*l*k := by rw [mul_assoc]; omega
  rw [split, pow_mul (2:ℕ) (8*l) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(8*l)) 1

end Fibre257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3 (supply_local generalized_chain_base_count)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3.H1 := by
  classical
  intro E W
  let w := 3*(W+E)
  obtain ⟨X,_,force⟩ := Fibre257.force (257^(E+1)) w (w+1)
  refine ⟨X, ?_⟩
  intro n l hn hs ha _ hE _ hl
  let P := (n.primeFactors.erase 2).erase 257
  let F := (2^(8*l)+1)/257
  let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x+1) r p
  change (T.filter fun q => 4 ∣ q+1).card ≤ W → l ≤ X
  intro wide
  by_contra! large
  have hz : Nat.Prime 257 := by norm_num
  have hPeq : P = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
    ext r
    simp only [P,mem_erase,mem_filter,mem_singleton]
    exact and_comm
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    obtain ⟨h1,h⟩ := mem_erase.mp hp
    obtain ⟨h2,h⟩ := mem_erase.mp h
    exact ⟨(Nat.mem_primeFactors.mp h).1,h2,h1⟩
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨_,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two, ← hPeq] at bal
  obtain ⟨supply,owner,square⟩ := supply_local hP bal
  obtain ⟨origin,closure⟩ := Fibre257.forest (F:=F) (P:=P) T rfl
  have sub : T ⊆ P := filter_subset _ _
  have pr : ∀ p ∈ T, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p (sub hp)).1,(hP p (sub hp)).2.1⟩
  have closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p+1 → q ∈ T :=
    fun q hq h2 h257 p hp hd =>
      closure q (supply q hq h2 h257 p (sub hp) hd) (Or.inr ⟨p,hp,hd⟩)
  have bases := generalized_chain_base_count pr closed
    (fun q hq p hp r hr => owner q (sub hq) p (sub hp) r (sub hr))
    (fun q hq h2 h257 p hp => square q hq h2 h257 p (sub hp))
  have count : (Fibre257.starts T).card ≤ w := Fibre257.count pr closed bases
    ((Fibre257.mark_count hP sub bal).trans hE) wide
  obtain ⟨seed,dv⟩ := Fibre257.seed ha hl
  obtain ⟨C,hC,eqn⟩ := Fibre257.balance (fun p hp => (hP p hp).1) sub bal hE
    seed dv origin closure
  have high : X ≤ 2^(8*l) := le_trans (by omega : X ≤ 8*l) (8*l).lt_two_pow_self.le
  have bound := force _ C T high hC pr count eqn
  exact Nat.not_succ_le_self w (bound.trans ((card_filter_le _ _).trans count))
