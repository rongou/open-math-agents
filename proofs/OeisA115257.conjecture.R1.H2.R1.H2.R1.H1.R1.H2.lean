import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
# No rational cubic factor in the degree class five modulo eight

Credit: @RGerhardt-Pressmind. This proof uses only exact 2-adic coefficient divisibility.
-/
namespace AdicExclusion

private def exponent (H m k : ℕ) := H - (m-k)/4

private theorem weightedPrefix {m H : ℕ} {a b c : ℤ} {Q : ℕ → ℤ} {Y : ℤ → ℤ}
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hc : 2 ∣ c)
    (hQ : ∀ k < m, (2:ℤ)^exponent H m k ∣ Q k)
    (hn : ∀ k<0, Y k = 0)
    (hr : ∀ k : ℕ, k < m → Y k = Q k-a*Y ((k:ℤ)-1)-b*Y ((k:ℤ)-2)-c*Y ((k:ℤ)-3)) :
    ∀ k < m, (2:ℤ)^exponent H m k ∣ Y k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have term (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3) (z : ℤ) (hz : 2 ∣ z) :
        (2:ℤ)^exponent H m k ∣ z*Y ((k:ℤ)-j) := by
      by_cases hjk : j ≤ k
      · have d := ih (k-j) (by omega) (by omega)
        have e : exponent H m k ≤ exponent H m (k-j)+1 := by unfold exponent; omega
        have dd := mul_dvd_mul hz d
        rw [← Nat.cast_sub hjk]
        exact (pow_dvd_pow (2:ℤ) e).trans (by simpa only [pow_succ'] using dd)
      · rw [hn _ (by omega),mul_zero]; exact dvd_zero _
    rw [hr k hk]
    exact dvd_sub (dvd_sub (dvd_sub (hQ k hk) (term 1 (by decide) (by decide) a ha))
      (term 2 (by decide) (by decide) b hb)) (term 3 (by decide) (by decide) c hc)

private theorem terminalFive {m H : ℕ} (hm : 8 ≤ m) {a b c : ℤ} {Q : ℕ → ℤ} {Y : ℤ → ℤ}
    (ha : 2 ∣ a) (hb : b % 4 = 2) (hc : c % 8 = 4)
    (hQ : ∀ k < m, (2:ℤ)^exponent H m k ∣ Q k) (hm1 : (2:ℤ)^(H+1) ∣ Q (m-1))
    (q0 : ∃ t:ℤ, Q m=(2:ℤ)^H*(2*t+1))
    (q1 : ∃ t:ℤ, Q (m+1)=(2:ℤ)^H*(2*(2*t+1)))
    (q2 : ∃ t:ℤ, Q (m+2)=(2:ℤ)^H*(4*t))
    (q3 : ∃ t:ℤ, Q (m+3)=(2:ℤ)^H*(4*(2*t+1)))
    (hn : ∀ k<0, Y k = 0)
    (hr : ∀ k : ℕ, k ≤ m+3 → Y k = Q k-a*Y ((k:ℤ)-1)-b*Y ((k:ℤ)-2)-c*Y ((k:ℤ)-3)) :
    Y (m+3:ℕ) ≠ 0 := by
  obtain ⟨A,hA⟩ := ha
  have hB : b= 4*(b/4)+2 := by omega
  have hC : c= 8*(c/8)+4 := by omega
  have hb2 : 2 ∣ b := ⟨2*(b/4)+1,by omega⟩
  have hc4 : 4 ∣ c := ⟨2*(c/8)+1,by omega⟩
  have pre := weightedPrefix ⟨A,hA⟩ hb2 ((by decide : (2:ℤ)∣4).trans hc4) hQ hn (fun k hk => hr k (by omega))
  have b2 := pre (m-2) (by omega);have b3 := pre (m-3) (by omega);have b4 := pre (m-4) (by omega)
  rw [show exponent H m (m-2)=H by unfold exponent;omega] at b2
  rw [show exponent H m (m-3)=H by unfold exponent;omega] at b3
  rw [show exponent H m (m-4)=H-1 by unfold exponent;omega] at b4
  rw [Nat.cast_sub (by omega)] at b2 b3 b4
  push_cast at b2 b3 b4
  obtain ⟨v,hv⟩ := b2;obtain ⟨w,hw⟩ := b3
  have d2 : (2:ℤ)^(H+1) ∣ a*Y ((m:ℤ)-2) := by
    rw [pow_succ',hA,hv]; exact ⟨A*v,by ring⟩
  have d3 : (2:ℤ)^(H+1) ∣ b*Y ((m:ℤ)-3) := by
    obtain ⟨j,hj⟩ := hb2;rw [pow_succ',hj,hw];exact ⟨j*w,by ring⟩
  have d4 : (2:ℤ)^(H+1) ∣ c*Y ((m:ℤ)-4) := by
    apply (pow_dvd_pow (2:ℤ) (show H+1 ≤ (H-1)+2 by omega)).trans
    rw [pow_add];convert mul_dvd_mul hc4 b4 using 1 <;> ring
  have b1 := hr (m-1) (by omega)
  have hmone : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := by omega
  rw [hmone] at b1
  simp only [show (m:ℤ)-1-1=m-2 by ring, show (m:ℤ)-1-2=m-3 by ring, show (m:ℤ)-1-3=m-4 by ring] at b1
  have bd1 : (2:ℤ)^(H+1) ∣ Y ((m:ℤ)-1) := b1 ▸ dvd_sub (dvd_sub (dvd_sub hm1 d2) d3) d4
  obtain ⟨u,hu⟩ := bd1; rw [pow_succ] at hu
  obtain ⟨t0,e0⟩ := q0;obtain ⟨t1,e1⟩ := q1;obtain ⟨t2,e2⟩ := q2;obtain ⟨t3,e3⟩ := q3
  let r0 := 2*t0+1-a*(2*u)-b*v-c*w
  let r1 := 2*(2*t1+1)-a*r0-b*(2*u)-c*v
  let r2 := 4*t2-a*r1-b*r0-c*(2*u)
  let r3 := 4*(2*t3+1)-a*r2-b*r1-c*r0
  have h0 : Y m=(2:ℤ)^H*r0 := by rw [hr m (by omega),e0,hu,hv,hw]; dsimp [r0];ring
  have h1 : Y ((m:ℤ)+1)=(2:ℤ)^H*r1 := by
    have z := hr (m+1) (by omega);push_cast at z
    simp only [add_sub_cancel_right,show (m:ℤ)+1-2=m-1 by ring,show (m:ℤ)+1-3=m-2 by ring] at z
    rw [z,e1,h0,hu,hv];dsimp [r1];ring
  have h2 : Y ((m:ℤ)+2)=(2:ℤ)^H*r2 := by
    have z := hr (m+2) (by omega);push_cast at z
    simp only [add_sub_cancel_right,show (m:ℤ)+2-1=m+1 by ring,show (m:ℤ)+2-3=m-1 by ring] at z
    rw [z,e2,h1,h0,hu];dsimp [r2];ring
  have h3 : Y ((m:ℤ)+3)=(2:ℤ)^H*r3 := by
    have z := hr (m+3) (by omega);push_cast at z
    simp only [add_sub_cancel_right,show (m:ℤ)+3-1=m+2 by ring,show (m:ℤ)+3-2=m+1 by ring] at z
    rw [z,e3,h2,h1,h0];dsimp [r3];ring
  intro h;push_cast at h
  have hz : r3=0 := (mul_eq_zero.mp (h3.symm.trans h)).resolve_left (pow_ne_zero _ (by decide))
  dsimp [r3,r2,r1,r0] at hz
  rw [hA,hB,hC] at hz
  ring_nf at hz
  omega

end AdicExclusion
namespace AdicExclusion
open OMA.A115257Cubic OMA.A115257Cubic.ParentLemmas
private def centralCoef (k : ℕ) : ℕ := (Nat.centralBinom k)^2/(k+1)

private theorem factorOdd {x h : ℕ} (hx : x ≠ 0) (hh : x.factorization 2 = h) :
    ∃ t:ℤ, (x:ℤ)=(2:ℤ)^h*(2*t+1) := by
  obtain ⟨q,hq⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hx).2 hh.ge
  have hnot : ¬2∣q := by
    rintro ⟨j,hj⟩
    have hp : 2^(h+1) ∣ x := ⟨j,by rw [hq,hj,pow_succ];ring⟩
    have v := (Nat.prime_two.pow_dvd_iff_le_factorization hx).1 hp
    omega
  have he : q=2*(q/2)+1 := by omega
  refine ⟨(q/2:ℕ),?_⟩
  exact_mod_cast (show x=2^h*(2*(q/2)+1) by rw [← he,hq])

private theorem excludedFive {u:ℕ} (hu : 1 ≤ u) {a b c:ℤ} {Y:ℤ→ℤ}
    (ha : 2 ∣ a) (hb : b % 4 = 2) (hc : c % 8 = 4)
    (hn : ∀ k<0, Y k = 0)
    (hr : ∀ k : ℕ, k ≤ 8*u+5 → Y k = (centralCoef k:ℤ)-a*Y ((k:ℤ)-1)-b*Y ((k:ℤ)-2)-c*Y ((k:ℤ)-3)) :
    Y (8*u+3:ℕ) ≠ 0 := by
  let H := (centralCoef (8*u)).factorization 2
  have h0 := val_eight u
  have small (s : ℕ) (hs : s < 7) : (centralCoef (8*u+s)).factorization 2 = H+(centralCoef s).factorization 2 := by
    have e := val_eight_small u s hs
    rw [←h0] at e
    simp only [val_eq_factorization] at e
    exact_mod_cast e
  have hpre (k : ℕ) (hk:k < 8*u) : (2:ℤ)^exponent H (8*u) k ∣ (centralCoef k:ℤ) := by
    have p := val_eight_prefix u k hk.le
    simp only [val_eq_factorization] at p
    change 4*((H:ℤ)-((centralCoef k).factorization 2:ℤ)) ≤ (8*u:ℕ)-(k:ℤ) at p
    have el : exponent H (8*u) k ≤ (centralCoef k).factorization 2 := by unfold exponent;omega
    exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (cQ_ne_zero k)).2 el
  have prev : (2:ℤ)^(H+1) ∣ (centralCoef (8*u-1):ℤ) := by
    have p := val_eight_seven (u-1)
    have t := pop_succ_le (u-1)
    rw [show u-1+1=u by omega] at p t
    rw [show 8*(u-1)+7=8*u-1 by omega,val_eq_factorization] at p
    rw [val_eq_factorization] at h0
    change (H:ℤ) = _ at h0
    change ((centralCoef (8*u-1)).factorization 2:ℤ) = _ at p
    have he : H+1 ≤ (centralCoef (8*u-1)).factorization 2 := by omega
    exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (cQ_ne_zero _)).2 he
  have rel0 := factorOdd (x:=centralCoef (8*u)) (cQ_ne_zero _) (show (centralCoef (8*u)).factorization 2=H from rfl)
  have el1 : (centralCoef (8*u+1)).factorization 2=H+1 := by rw [small 1 (by decide),show (centralCoef 1).factorization 2=1 by first | decide +kernel | norm_num [centralCoef, Nat.centralBinom, Nat.choose, Nat.factorization]]
  have el2 : (centralCoef (8*u+2)).factorization 2=H+2 := by rw [small 2 (by decide),show (centralCoef 2).factorization 2=2 by first | decide +kernel | norm_num [centralCoef, Nat.centralBinom, Nat.choose, Nat.factorization]]
  have el3 : (centralCoef (8*u+3)).factorization 2=H+2 := by rw [small 3 (by decide),show (centralCoef 3).factorization 2=2 by first | decide +kernel | norm_num [centralCoef, Nat.centralBinom, Nat.choose, Nat.factorization]]
  obtain ⟨r1,h1⟩ := factorOdd (x:=centralCoef (8*u+1)) (cQ_ne_zero _) el1
  obtain ⟨r2,h2⟩ := factorOdd (x:=centralCoef (8*u+2)) (cQ_ne_zero _) el2
  obtain ⟨r3,h3⟩ := factorOdd (x:=centralCoef (8*u+3)) (cQ_ne_zero _) el3
  apply terminalFive (m:=8*u) (H:=H) (Q:=fun j => (centralCoef j:ℤ)) (by omega) ha hb hc hpre prev rel0
  · exact ⟨r1,by rw [h1,pow_succ];ring⟩
  · exact ⟨2*r2+1,by rw [h2,pow_add];ring⟩
  · exact ⟨r3,by rw [h3,pow_add];ring⟩
  · exact hn
  · exact fun k hk => hr k (by omega)

end AdicExclusion

namespace AdicExclusion
open Polynomial OeisA115257
open OMA.A115257Cubic OMA.A115257Cubic.ParentLemmas
open OMA.R_OeisA115257_conjecture_R1

private theorem quotient_recurrence {n : ℕ} (hn : 3 ≤ n) {u v : ℤ[X]} (hd : u.natDegree = 3)
    (hv : v.natDegree = n-3) (hu : u.coeff 0 = 1)
    (hprod : u*v = ∑ k ∈ Finset.range (n+1), C ((((Nat.centralBinom k)^2/(k+1):ℕ):ℤ)) * X^k) :
    ∃ Y : ℤ → ℤ, (∀ k < 0, Y k = 0) ∧ (∀ k : ℤ, (n:ℤ)-3 < k → Y k = 0) ∧
      ∀ k : ℕ, k ≤ n → Y k = (((Nat.centralBinom k)^2/(k+1):ℕ):ℤ) -
        u.coeff 1 * Y ((k:ℤ)-1) - u.coeff 2 * Y ((k:ℤ)-2) - u.coeff 3 * Y ((k:ℤ)-3) := by
  let Y (j : ℤ) := if j < 0 then 0 else v.coeff j.toNat
  refine ⟨Y, fun k hk => by simp [Y,hk], ?_, ?_⟩
  · intro j hj
    by_cases h : j < 0
    · simp [Y,h]
    · simp only [Y,if_neg h]
      apply coeff_eq_zero_of_natDegree_lt
      omega
  · have term (t j : ℕ) : (C (u.coeff j) * X^j * v).coeff t = u.coeff j * Y ((t:ℤ)-(j:ℤ)) := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      by_cases h : j ≤ t
      · have ge : ¬ (t:ℤ) - (j:ℤ) < 0 := by omega
        simp only [Y, if_pos h, if_neg ge]
        congr 2
        omega
      · have lt : (t:ℤ) - (j:ℤ) < 0 := by omega
        simp [Y,h,lt]
    have expanded : u = C (u.coeff 0)*X^0+C (u.coeff 1)*X^1+C (u.coeff 2)*X^2+C (u.coeff 3)*X^3 := by
      conv_lhs => rw [u.as_sum_range_C_mul_X_pow,hd]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    intro k hk
    have he := congrArg (fun p : ℤ[X] => p.coeff k) hprod
    change (u*v).coeff k = _ at he
    rw [polyQZ_coeff, if_pos hk, expanded] at he
    simp only [add_mul,coeff_add,term] at he
    simp only [hu,one_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sub_zero] at he
    linarith only [he]

private theorem cubicModEight (z : ℤ) (h : z.natAbs.factorization 2 = 2) : z % 8 = 4 := by
  have hn : z.natAbs ≠ 0 := by intro h0; simp [h0] at h
  have h4 : 4 ∣ z.natAbs := (Nat.prime_two.pow_dvd_iff_le_factorization hn (k:=2)).mpr (by omega)
  have h8 : ¬ 8 ∣ z.natAbs := by
    intro hx
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn (k:=3)).mp hx
    omega
  have ha : (4:ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h4)
  have hb : ¬ (8:ℤ) ∣ z := fun hx => h8 (by simpa using Int.natAbs_dvd_natAbs.mpr hx)
  omega

private theorem model_from_cubic_unbounded {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ (a b c : ℤ) (Y : ℤ → ℤ), 2 ∣ a ∧ 2 ∣ b ∧ c%8=4 ∧
      (n%8=3 → b%4=0) ∧ (n%8=5 → b%4=2) ∧
      (∀ k < 0, Y k = 0) ∧ (∀ k : ℤ, (n:ℤ)-3 < k → Y k = 0) ∧
      ∀ k : ℕ, k ≤ n → Y k = (((Nat.centralBinom k)^2/(k+1):ℕ):ℤ) -
        a * Y ((k:ℤ)-1) - b * Y ((k:ℤ)-2) - c * Y ((k:ℤ)-3) := by
  obtain ⟨u,v,hprod,hu,_,hud,hvd,hm,hdr,hmap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  have hu3 := hud.trans hd
  rw [hd] at hvd
  obtain ⟨_,A,_,_,hA,hval,h3,h5⟩ := cubic_factor_restrictions_strong hn ho hg hd hdiv
  have eq : A = u.reverse := by
    ext k
    have h := congrArg (fun p : ℚ[X] => p.coeff k) (hA.trans hmap.symm)
    simp only [coeff_map, Int.coe_castRingHom] at h
    exact_mod_cast h
  subst A
  have ev := reciprocal_coeffs_even_of_cubic hg hd hdiv hmap
  simp only [coeff_reverse,hu3] at ev h3 h5 hval
  norm_num [revAt] at ev h3 h5 hval
  obtain ⟨Y,hneg,hend,hrec⟩ := quotient_recurrence (by omega : 3 ≤ n) hu3 hvd hu hprod
  exact ⟨_,_,_,Y,ev.2,ev.1,cubicModEight _ hval,fun h => Int.emod_eq_zero_of_dvd (h3 h),h5,hneg,hend,hrec⟩

end AdicExclusion
open AdicExclusion

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn _ h5 g hg hd hdiv
  have ho : Odd n := ⟨n/2, by omega⟩
  obtain ⟨a,b,c,Y,ha,_,hc,_,hb,lo,hi,hr⟩ := model_from_cubic_unbounded hn ho hg hd hdiv
  let u := n/8
  have he : n=8*u+5 := by dsimp [u];omega
  have hu : 1 ≤ u := by omega
  have H := excludedFive hu ha (hb h5) hc lo (fun k hk => hr k (by omega))
  apply H
  apply hi
  omega
