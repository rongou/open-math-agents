import OMAReductions.R_oeis_a066023_R3_H2_R3_H1_R1
import Mathlib

/-! The root-separation lemmas below are the public cyclotomic branch lemmas
of ynishi2014, open-math-agents commit 13451b63bb9d0919553a8942f99fdd8309557cb2. -/

namespace A066023.Branches

private def phi (x : ℤ) := x^6-x^5+x^4-x^3+x^2-x+1

/-- The seven residues s_j = ∑_{k<j} (−x)^k. -/
private def root (x : ℤ) : Fin 7 → ℤ :=
  ![0, 1, 1-x, x^2-x+1, -x^3+x^2-x+1,
    x^4-x^3+x^2-x+1, -x^5+x^4-x^3+x^2-x+1]

private def geom (x : ℤ) (k : ℕ) := ∑ i ∈ Finset.range k, (-x)^i

private theorem root_eq_geom (x : ℤ) (i : Fin 7) : root x i = geom x i.val := by
  fin_cases i <;> simp [root, geom, Matrix.cons_val, Finset.sum_range_succ] <;> ring

theorem separates (x : ℤ) (i j : Fin 7) (hij : i < j) :
    IsCoprime (root x j - root x i) (phi x) := by
  have base : IsCoprime (-x) (phi x) := by
    refine ⟨x^5-x^4+x^3-x^2+x-1, 1, ?_⟩
    unfold phi; ring
  have small (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 6) : IsCoprime (geom x k) (phi x) := by
    interval_cases k
    · exact ⟨1,0,by simp [geom]⟩
    · exact ⟨x^5+x^3+x,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x-x^4,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x^4+1,x,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨1-x^5-x^3,x^3+x,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
  let d := j.val - i.val
  have hi : i.val+d=j.val := by dsimp [d]; omega
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hd6 : d ≤ 6 := by dsimp [d]; omega
  have heq : geom x j.val - geom x i.val = (-x)^i.val * geom x d := by
    rw [←hi]
    simp [geom, Finset.sum_range_add, pow_add, Finset.mul_sum]
  rw [root_eq_geom, root_eq_geom, heq]
  exact base.pow_left.mul_left (small d hd1 hd6)

private theorem seven_branch (x t : ℤ) (hd : (7:ℤ) ∣ phi x) :
    ∃ i : Fin 7, (7:ℤ) ∣ t-root x i := by
  let vals (z : ZMod 7) : Fin 7 → ZMod 7 :=
    ![0,1,1-z,z^2-z+1,-z^3+z^2-z+1,z^4-z^3+z^2-z+1,-z^5+z^4-z^3+z^2-z+1]
  have hcast (i : Fin 7) : (root x i : ZMod 7) = vals (x:ZMod 7) i := by
    fin_cases i <;> simp [root, vals, Matrix.cons_val]
  have hphi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  unfold phi at hphi
  push_cast at hphi
  have hz : ∀ x t : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 →
      ∃ i : Fin 7, t=vals x i := by decide
  obtain ⟨i,hi⟩ := hz x t hphi
  refine ⟨i,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast; rw [hcast,hi,sub_self]

theorem seven_square_free (x : ℤ) : ¬ (49:ℤ) ∣ phi x := by
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  unfold phi at hz
  push_cast at hz
  exact (by decide : ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1≠0) x hz

private theorem split_root_product (x t : ℤ) :
    ((x+1)*t-1)^7+1 =
      (x+1)^7*(∏ i : Fin 7, (t-root x i)) + phi x*(
      (-1)*((x+1)*t)^6 +
      (x^5 + x^3 + x + 6)*((x+1)*t)^5 +
      (x^9 + x^7 - x^6 - 4 * x^5 - 4 * x^3 - 5 * x - 15)*((x+1)*t)^4 +
      (-x^12 - x^10 - 3 * x^9 - x^8 - 4 * x^7 + 3 * x^6 + 6 * x^5 + 6 * x^3 + 10 * x + 20)*((x+1)*t)^3 +
      (-x^14 + 2 * x^12 + 2 * x^10 + 3 * x^9 + 3 * x^8 + 6 * x^7 - 3 * x^6 - 4 * x^5 - 4 * x^3 - 10 * x - 15)*((x+1)*t)^2 +
      (x^15 + 2 * x^14 - x^12 - x^10 - x^9 - 3 * x^8 - 4 * x^7 + x^6 + x^5 + x^3 + 5 * x + 6)*((x+1)*t)^1) := by
  simp [Fin.prod_univ_succ, root, phi]
  ring

/-- Every prime power in the cyclotomic factor chooses a single exponent class. -/
theorem prime_power_branch_local {x t : ℤ} {p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi x) (hd : (p:ℤ)^e ∣ ((x+1)*t-1)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ t-root x i := by
  cases e with
  | zero => exact ⟨0,by simp⟩
  | succ e =>
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpow : (p:ℤ) ∣ (p:ℤ)^(e+1) := dvd_pow_self _ (by omega)
    have hpf := hpow.trans hf
    by_cases h7 : p=7
    · subst p
      have he : e=0 := by
        by_contra! hh
        exact seven_square_free x ((show (7:ℤ)^2 ∣ 7^(e+1) from
          pow_dvd_pow _ (by omega)).trans hf)
      subst e
      simpa using seven_branch x t hpf
    have hlin : ¬ (p:ℤ) ∣ x+1 := by
      intro hx
      have hdiv : (p:ℤ) ∣ (7:ℤ) := by
        rw [show (7:ℤ) = phi x-(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) by unfold phi; ring]
        exact dvd_sub hpf (dvd_mul_of_dvd_left hx _)
      exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hdiv))
    have hprod : (p:ℤ)^(e+1) ∣ ∏ i : Fin 7, (t-root x i) := by
      have hh := hd
      rw [split_root_product] at hh
      have hrest := (dvd_add_left (dvd_mul_of_dvd_left hf _)).mp hh
      exact pp.pow_dvd_of_dvd_mul_left _ (fun h => hlin (pp.dvd_of_dvd_pow h)) hrest
    obtain ⟨i,_,hi⟩ := (pp.dvd_finsetProd_iff _).mp (hpow.trans hprod)
    have he : ¬ (p:ℤ) ∣ ∏ j ∈ Finset.univ.erase i, (t-root x j) := by
      apply pp.not_dvd_finsetProd
      intro j hj hj'
      have hne := (Finset.mem_erase.mp hj).1
      have hn {a b : Fin 7} (hab : a<b) (ha : (p:ℤ) ∣ t-root x a)
          (hb : (p:ℤ) ∣ t-root x b) : False := by
        obtain ⟨u,v,huv⟩ := separates x a b hab
        have delta : (p:ℤ) ∣ root x b-root x a := by
          rw [show root x b-root x a=(t-root x a)-(t-root x b) by ring]
          exact dvd_sub ha hb
        apply pp.not_dvd_one
        rw [←huv]
        exact dvd_add (dvd_mul_of_dvd_right delta _) (dvd_mul_of_dvd_right hpf _)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn h hj' hi
      · exact hn h hi hj'
    refine ⟨i,pp.pow_dvd_of_dvd_mul_right _ he ?_⟩
    rwa [Finset.mul_prod_erase _ (fun j : Fin 7 => t-root x j) (Finset.mem_univ i)]


theorem prime_power_branch {x t : ℤ} {p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi x) (hd : x^7+1 ∣ ((x+1)*t-1)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ t-root x i := by
  have h : phi x ∣ x^7+1 := ⟨x+1,by unfold phi; ring⟩
  exact prime_power_branch_local hp hf ((hf.trans h).trans hd)


/-- The unshifted branches are the seven residues −(−n)^j. -/
private def rawRoot (x : ℤ) (i : Fin 7) := -(-x)^i.val

lemma raw_root_relation (x : ℤ) (i : Fin 7) :
    (x+1)*root x i = 1+rawRoot x i := by
  fin_cases i <;> simp [root,rawRoot,Matrix.cons_val] <;> ring

/-- The seven residues also describe a prime power without an integral shifted ratio. -/
theorem raw_prime_power_branch {n m p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi n) (hd : (p:ℤ)^e ∣ (m:ℤ)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ (m:ℤ)-rawRoot n i := by
  cases e with
  | zero => exact ⟨0,by simp⟩
  | succ e =>
    have pdiv : (p:ℤ) ∣ (p:ℤ)^(e+1) := dvd_pow_self _ (by omega)
    by_cases h7 : p=7
    · subst p
      have he : e=0 := by
        by_contra! h
        exact seven_square_free n ((show (7:ℤ)^2 ∣ 7^(e+1) from pow_dvd_pow _ (by omega)).trans hf)
      subst e
      refine ⟨0,?_⟩
      simp only [zero_add,pow_one] at hd ⊢
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at hz
      have hm := (by decide : ∀ x : ZMod 7, x^7+1=0 → x+1=0) m hz
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [rawRoot] using hm
    have hlin : ¬ p ∣ n+1 := by
      intro h
      have h' : (p:ℤ) ∣ (n:ℤ)+1 := by exact_mod_cast h
      have hf' := pdiv.trans hf
      have hdiv : (p:ℤ) ∣ 7 := by
        let x : ℤ := n
        rw [show (7:ℤ)=phi x-(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) by unfold phi;ring]
        exact dvd_sub hf' (dvd_mul_of_dvd_left h' _)
      exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hdiv))
    have hg : IsCoprime ((n:ℤ)+1) ((p:ℤ)^(e+1)) := by
      have h := ((hp.coprime_iff_not_dvd.mpr hlin).symm.isCoprime).pow_right (n:=e+1)
      simpa only [Nat.cast_add,Nat.cast_one] using h
    obtain ⟨a,b,hab⟩ := hg
    let t := a*((m:ℤ)+1)
    have hcon : ((n:ℤ)+1)*t-1 ≡ m [ZMOD (p:ℤ)^(e+1)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨b*((m:ℤ)+1),?_⟩
      dsimp only [t]
      linear_combination -((m:ℤ)+1)*hab
    have hlocal := Int.modEq_zero_iff_dvd.mp
      (((hcon.pow 7).add_right 1).trans (Int.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨i,k,hk⟩ := prime_power_branch_local hp hf hlocal
    obtain ⟨v,hv⟩ := hcon.dvd
    refine ⟨i, v+((n:ℤ)+1)*k, ?_⟩
    linear_combination hv + ((n:ℤ)+1)*hk + raw_root_relation n i

end A066023.Branches

namespace A066023.DominantOneSupport

open OMA.R_oeis_a066023_R3_H2_R3
open A066023.Branches

/-- The residual prime power carries a single nonprincipal label. -/
theorem other_label {n m r : ℕ} (hm : m<n^5) (hr : r.Prime)
    (hf : r∣(n^7+1)/(n+1)) (hd : ¬r∣n^5-m) (hRoot : n^7+1∣m^7+1) :
    ∃ i : Fin 7, i≠5 ∧
      (r:ℤ)^(((n^7+1)/(n+1):ℕ).factorization r)∣(m:ℤ)-rawRoot n i := by
  let F := (n^7+1)/(n+1)
  let e := F.factorization r
  have hFF : F∣n^7+1 := Nat.div_dvd_of_dvd (shifted_dvd n)
  have hC : (F:ℤ)=A066023.Branches.phi n := cyclo_cast n
  have hR : r^e∣F := Nat.ordProj_dvd F r
  have hRz : (r:ℤ)^e∣A066023.Branches.phi n := by
    rw [←hC]
    exact_mod_cast hR
  have hM : (r:ℤ)^e∣(m:ℤ)^7+1 := by exact_mod_cast hR.trans (hFF.trans hRoot)
  obtain ⟨i,hi⟩ := A066023.Branches.raw_prime_power_branch hr hRz hM
  change (r:ℤ)^e∣(m:ℤ)-rawRoot n i at hi
  refine ⟨i,?_,hi⟩
  intro h
  subst i
  have hF0 : F≠0 := by
    have hEq : (n+1)*F=n^7+1 := Nat.mul_div_cancel' (shifted_dvd n)
    by_contra! hF
    simp [hF] at hEq
  have he : e≠0 := (hr.factorization_pos_of_dvd hF0 hf).ne'
  have hDz : (r:ℤ)∣(m:ℤ)-rawRoot n 5 := (dvd_pow_self _ he).trans hi
  have hRootFive : rawRoot (n:ℤ) 5=(n:ℤ)^5 := by unfold rawRoot; norm_num; ring
  rw [hRootFive] at hDz
  apply hd
  have hv : (r:ℤ)∣((n^5-m:ℕ):ℤ) := by
    rw [Nat.cast_sub hm.le,Nat.cast_pow]
    simpa only [neg_sub] using dvd_neg.mpr hDz
  exact_mod_cast hv

end A066023.DominantOneSupport

namespace A066023.DominantSquare

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def shorter (n : ℤ) : ℤ := n^4-n^3+n^2-n+1

private def quotient (n A : ℤ) : ℤ :=
  n^4+(A-1)*n^3+(A^2-2*A+1)*n^2+(A^3-3*A^2+2*A-1)*n+
    A^4-4*A^3+4*A^2-2*A+1

/-- Polynomial reconstruction of the candidate from its companion carry
and the residual prime power. -/
theorem product_coordinates {n m A G S : ℤ} (hn : 0<n)
    (hF : G*S=cyclo n) (hM : n^2*m+1=G*A) (hSquare : S+(n-1)*A=n^2) :
    S*m=A*shorter n-1 := by
  have hId : cyclo n=n^2*shorter n-n+1 := by unfold cyclo shorter; ring
  have hN : n^2*(S*m-(A*shorter n-1))=0 := by
    linear_combination S*hM+A*hF+A*hId-hSquare
  exact sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero _ hn.ne'))

/-- Passing the cyclotomic limb of the cube family forces the parameter
to equal two. -/
theorem cube_family_residual {t : ℤ} (ht : 2≤t)
    (h : cyclo t∣(t^8-t)^7+1) : t=2 := by
  have ht7 : t^7 ≡ -1 [ZMOD cyclo t] :=
    Int.modEq_iff_dvd.mpr ⟨-(t+1),by unfold cyclo; ring⟩
  have hM : t^8-t ≡ -2*t [ZMOD cyclo t] := by
    have hm := (ht7.mul_right t).sub (Int.ModEq.refl t)
    convert hm using 1 <;> ring
  have hA := (hM.pow 7).add_right 1
  have hB : (-2*t)^7+1 ≡ 129 [ZMOD cyclo t] := by
    have hb := (ht7.mul_left ((-2:ℤ)^7)).add_right 1
    rw [mul_pow]
    convert hb using 1
    norm_num
  have h129 : cyclo t∣129 := Int.modEq_zero_iff_dvd.mp
    ((hA.trans hB).symm.trans (Int.modEq_zero_iff_dvd.mpr h))
  have hCap := Int.le_of_dvd (by decide : (0:ℤ)<129) h129
  by_contra! h
  have h3 : 3≤t := by omega
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℤ, 0≤u ∧ t=u+3 := ⟨t-3,by omega,by ring⟩
  have hLo : 547≤cyclo (u+3) := by
    unfold cyclo
    rw [←sub_nonneg]
    ring_nf
    positivity
  omega

/-- The cube family observed in the exact norm replay is excluded
uniformly by the shifted factor. -/
theorem cube_family {t m G : ℤ} (ht : 2≤t)
    (hF : G*cyclo t=cyclo (t^3))
    (hM : (t^3)^2*m+1=G*(t^2-t+1)) :
    ¬ (t^3)^7+1∣m^7+1 := by
  have hSquare : cyclo t+(t^3-1)*(t^2-t+1)=(t^3)^2 := by unfold cyclo; ring
  have hReconstruct := product_coordinates (by positivity : 0<t^3) hF hM hSquare
  have hId : cyclo t*(t^8-t)=(t^2-t+1)*shorter (t^3)-1 := by
    unfold cyclo shorter
    ring
  have hS : 0<cyclo t := by
    have hFpos : 0<(t+1)*cyclo t := by
      rw [show (t+1)*cyclo t=t^7+1 by unfold cyclo; ring]
      positivity
    exact pos_of_mul_pos_right hFpos (by omega)
  have hm : m=t^8-t :=
    mul_left_cancel₀ hS.ne' (hReconstruct.trans hId.symm)
  intro hRoot
  have hSdiv : cyclo t∣(t^3)^7+1 :=
    ⟨(t^3+1)*G,by
      rw [show (t^3)^7+1=(t^3+1)*cyclo (t^3) by unfold cyclo; ring,←hF]
      ring⟩
  have hResidual := hSdiv.trans hRoot
  rw [hm] at hResidual
  obtain rfl := cube_family_residual ht hResidual
  have hShift : (2:ℤ)^3+1∣m^7+1 := by
    apply Dvd.dvd.trans _ hRoot
    decide +kernel
  rw [hm] at hShift
  norm_num at hShift

end A066023.DominantSquare

namespace A066023.DominantSquare

/-- Cubing the fifth power gives the starting residue again. The fifth
power also satisfies the cyclotomic congruence on the full modulus. -/
theorem fifth_power_branch {n S : ℤ} (hF : S∣cyclo n) :
    S∣(n^5)^3-n ∧ S∣cyclo (n^5) := by
  have hN : S∣n^7+1 := by
    rw [show n^7+1=(n+1)*cyclo n by unfold cyclo; ring]
    exact dvd_mul_of_dvd_right hF _
  constructor
  · rw [show (n^5)^3-n=(n^7+1)*(n*(n^7-1)) by ring]
    exact dvd_mul_of_dvd_left hN _
  · let H := n^23-n^16+n^9-n^2-n^18+n^11-n^4+n^13-n^6-n^8+n+n^3
    have hH : cyclo (n^5)=cyclo n+(n^7+1)*H := by unfold H cyclo; ring
    rw [hH]
    exact dvd_add hF (dvd_mul_of_dvd_left hN _)

/-- The fifth-power residue is a cubic root whose quadratic trace is the
companion carry. -/
theorem trace_congruences {n A S : ℤ} (hSq : S+(n-1)*A=n^2) (hF : S∣cyclo n) :
    let t := n^5
    (S∣t^2-t+1-A) ∧ (S∣A*t-(n-A+1)) := by
  intro t
  let C := t^2-t+1
  have ⟨hT,hFt⟩ := fifth_power_branch hF
  change S∣t^3-n at hT
  change S∣cyclo t at hFt
  obtain ⟨v,hv⟩ := hFt
  obtain ⟨w,hw⟩ := hT
  have hId : cyclo t=t^6-(t^3-1)*C := by unfold cyclo C; ring
  have hProd : S∣(n-1)*(C-A) := by
    refine ⟨1-v+w*(t^3+n-C),?_⟩
    linear_combination -hSq-hv+hId+(t^3+n-C)*hw
  have hCo : IsCoprime S (n-1) := by
    obtain ⟨a,ha⟩ := hF
    refine ⟨a,-(n^5+n^3+n),?_⟩
    unfold cyclo at ha
    linear_combination -ha
  have hCA := hCo.dvd_of_dvd_mul_left hProd
  refine ⟨hCA,?_⟩
  obtain ⟨u,hu⟩ := hCA
  refine ⟨w-u*(t+1),?_⟩
  unfold C at hu
  linear_combination hw-(t+1)*hu

private def cubicCarry (n A : ℤ) : ℤ := 2*(A-1)*n+(A-1)^3+A

/-- The cubic trace gives a stronger divisor than the degree-six norm. -/
theorem cubic_dvd {n A S : ℤ} (hSq : S+(n-1)*A=n^2) (hF : S∣cyclo n) :
    S∣cubicCarry n A := by
  let t := n^5
  let W := n-A+1
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := trace_congruences hSq hF
  change t^2-t+1-A=S*u at hu
  change A*t-W=S*v at hv
  refine ⟨1-A^2*u+v*(W+A*t-A),?_⟩
  unfold W cubicCarry at *
  linear_combination -hSq-A^2*hu+((n-A+1)+A*t-A)*hv

/-- The trace quotient is odd for every integer carry. -/
theorem cubic_quotient_odd {n A S j : ℤ} (hj : cubicCarry n A=S*j) : ¬ 2∣j := by
  rintro ⟨k,hk⟩
  have hz := congrArg (fun x : ℤ => (x:ZMod 2)) hj
  rw [hk] at hz
  unfold cubicCarry at hz
  push_cast at hz
  simp [(by decide : (2:ZMod 2)=0)] at hz
  exact (show ∀ a : ZMod 2, (a-1)^3+a≠0 from by decide) (A:ZMod 2) hz

/-- A unit trace quotient is exactly the cube family. -/
theorem unit_quotient_is_cube {n A S : ℤ} (hn : 3≤n) (hA : 1≤A)
    (hSq : S+(n-1)*A=n^2) (hUnit : cubicCarry n A=S) :
    ∃ t : ℤ, 2≤t ∧ n=t^3 ∧ A=t^2-t+1 ∧ S=cyclo t := by
  have hParabola : n^2-(3*A-2)*n=(A-1)^3 := by
    unfold cubicCarry at hUnit
    linear_combination -hSq-hUnit
  let X := 2*n-3*A+2
  have hDisc : X^2=A^2*(4*A-3) := by
    unfold X
    linear_combination 4*hParabola
  have hDsq : A^2∣X^2 := ⟨4*A-3,hDisc⟩
  have hDsqNat : A.natAbs^2∣X.natAbs^2 := by
    have hz := Int.natAbs_dvd_natAbs.mpr hDsq
    simpa only [Int.natAbs_pow] using hz
  have hD : A∣X :=
    Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp hDsqNat)
  obtain ⟨u,hu⟩ := hD
  have huSq : u^2=4*A-3 := by
    rw [hu,mul_pow] at hDisc
    exact mul_left_cancel₀ (pow_ne_zero 2 (by omega : A≠0)) hDisc
  have hNlin : 3*A-2≤n := by
    apply le_of_mul_le_mul_left _ (show 0<n by omega)
    nlinarith only [hParabola,pow_nonneg (show 0≤A-1 by omega) 3]
  have huPos : 0<u := by
    apply pos_of_mul_pos_right (a := A) _ (by omega : 0≤A)
    unfold X at hu
    linarith only [hu,hNlin,hn]
  have huOdd : u%2=1 := by
    by_contra! h
    have huEven : 2∣u := by omega
    obtain ⟨a,ha⟩ := huEven
    rw [ha] at huSq
    have hBad : 4*(A-a^2)=3 := by linear_combination -huSq
    omega
  let t := (u+1)/2
  have huT : u=2*t-1 := by unfold t; omega
  have hA' : A=t^2-t+1 := by
    rw [huT] at huSq
    nlinarith only [huSq]
  have hn' : n=t^3 := by
    unfold X at hu
    rw [huT] at hu
    rw [hA'] at hu
    nlinarith only [hu]
  have ht : 2≤t := by
    by_contra! h
    have ht1 : t=1 := by omega
    rw [ht1] at hn'
    norm_num at hn'
    omega
  have hS : S=cyclo t := by
    rw [hn',hA'] at hSq
    unfold cyclo
    linear_combination hSq
  exact ⟨t,ht,hn',hA',hS⟩

/-- The full complement excludes the unit quotient, and parity excludes
every even quotient. The surviving cubic carry gives a stronger base cap. -/
theorem cubic_height {n m A G S : ℤ} (hn : 3≤n) (hA : 1≤A) (hS : 0<S)
    (hMass : n^2<2*S) (hSq : S+(n-1)*A=n^2) (hF : G*S=cyclo n)
    (hM : n^2*m+1=G*A) (hRoot : n^7+1∣m^7+1) :
    ∃ j : ℤ, 3≤j ∧ ¬2∣j ∧ cubicCarry n A=S*j ∧
      j*n^2-((j+2)*A-2)*n+(j-1)*A-(A-1)^3=0 ∧ 3*n^2<2*cubicCarry n A := by
  have hFdiv : S∣cyclo n := ⟨G,by rw [←hF,mul_comm]⟩
  obtain ⟨j,hj⟩ := cubic_dvd hSq hFdiv
  have hJ : 0<cubicCarry n A := by
    unfold cubicCarry
    have hA0 : 0≤A-1 := by omega
    have hn0 : 0≤n := by omega
    have hAp : 0<A := by omega
    positivity
  have hjPos : 0<j := by
    apply pos_of_mul_pos_right (a := S) _ hS.le
    simpa only [←hj] using hJ
  have hjOdd := cubic_quotient_odd hj
  have hjOne : j≠1 := by
    intro hj1
    rw [hj1,mul_one] at hj
    obtain ⟨t,ht,hnEq,hAEq,hSEq⟩ := unit_quotient_is_cube hn hA hSq hj
    rw [hnEq,hSEq] at hF
    rw [hnEq,hAEq] at hM
    rw [hnEq] at hRoot
    exact cube_family ht hF hM hRoot
  have hjMin : 3≤j := by
    by_contra! h
    have hj2 : j=2 := by omega
    exact hjOdd ⟨1,by omega⟩
  have hQuadratic : j*n^2-((j+2)*A-2)*n+(j-1)*A-(A-1)^3=0 := by
    unfold cubicCarry at hj
    linear_combination -hj-j*hSq
  have hScale := mul_le_mul_of_nonneg_left hjMin hS.le
  exact ⟨j,hjMin,hjOdd,hj,hQuadratic,by nlinarith only [hMass,hScale,hj]⟩

end A066023.DominantSquare

namespace A066023.DominantSquare

private def g0 (n A : ℤ) : ℤ := quotient n A-2*(A-3)*(A-1)^2

private def g1 (n A : ℤ) : ℤ := A^2*n-A^2-4*A*n+3*A+3*n-1

private theorem cofactor_identity (n A : ℤ) :
    cyclo n=(n^2-(n-1)*A)*g0 n A+cubicCarry n A*g1 n A := by
  unfold cyclo g0 g1 quotient cubicCarry
  ring

private theorem cofactor_exact {n A G S j : ℤ} (hS : S≠0)
    (hSquare : S+(n-1)*A=n^2) (hFG : cyclo n=G*S) (hJ : cubicCarry n A=S*j) :
    G=g0 n A+j*g1 n A := by
  apply mul_left_cancel₀ hS
  have hId := cofactor_identity n A
  have hBase : n^2-(n-1)*A=S := by linarith only [hSquare]
  rw [hJ,hBase] at hId
  linear_combination hId - hFG

private def residualSlope (t : ℤ) : ℤ := t^5-t^4-t^3-t^2+t

private theorem zmod_candidate {q : ℕ} (t j : ZMod q) (hF : t^6-t^5+t^4-t^3+t^2-t+1=0) :
    let a := t^2-t+1
    let g₀ := t^12+(a-1)*t^9+(a^2-2*a+1)*t^6+(a^3-3*a^2+2*a-1)*t^3+
      a^4-4*a^3+4*a^2-2*a+1-2*(a-3)*(a-1)^2
    let g₁ := a^2*t^3-a^2-4*a*t^3+3*a+3*t^3-1
    t*(1-(g₀+j*g₁)*a)=(j-1)*(t^5-t^4-t^3-t^2+t)-2*t := by
  dsimp only
  linear_combination (-t^9-t^8+t^4*(1-j)+t^3*(2*j-2)+t^2*(j+1)+t*(4-2*j))*hF

/-- The exact complementary factor controls the residual root after
dividing the cyclotomic value by the complementary modulus. -/
theorem residual_lift {q : ℕ} {n m A G j : ℤ} (hq : 0<q)
    (hSquare : (q:ℤ)+(n-1)*A=n^2) (hFG : cyclo n=G*q)
    (hJ : cubicCarry n A=q*j) (hGA : G*A=n^2*m+1) :
    let t := n^5
    (q:ℤ)∣m-((j-1)*residualSlope t-2*t) := by
  intro t
  have hd : (q:ℤ)∣cyclo n := ⟨G, by simpa [mul_comm] using hFG⟩
  obtain ⟨htn,hft⟩ := fifth_power_branch hd
  obtain ⟨hta,_⟩ := trace_congruences hSquare hd
  change (q:ℤ)∣t^3-n at htn
  change (q:ℤ)∣cyclo t at hft
  change (q:ℤ)∣t^2-t+1-A at hta
  have hg := cofactor_exact (by exact_mod_cast hq.ne') hSquare hFG hJ
  have znt : (t:ZMod q)^3=(n:ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 htn
    push_cast at hz
    exact sub_eq_zero.mp hz
  have zat : (t:ZMod q)^2-t+1=(A:ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hta
    push_cast at hz
    exact sub_eq_zero.mp hz
  have zft : (t:ZMod q)^6-t^5+t^4-t^3+t^2-t+1=0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hft
    unfold cyclo at hz
    push_cast at hz
    exact hz
  have z7 : (t:ZMod q)^7=-1 := by
    linear_combination ((t:ZMod q)+1)*zft
  have zg := congrArg (fun x : ℤ => (x:ZMod q)) hg
  have zm := congrArg (fun x : ℤ => (x:ZMod q)) hGA
  unfold g0 g1 quotient at zg
  push_cast at zg zm
  rw [←znt,←zat] at zg zm
  rw [zg] at zm
  have hCand := zmod_candidate (t:ZMod q) (j:ZMod q) zft
  dsimp only at hCand
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  unfold residualSlope
  push_cast
  linear_combination t * zm + m * z7 + hCand

end A066023.DominantSquare

namespace A066023.DominantSquare

/-- The seven norms of the trace difference k=j-1, indexed by the
residual seventh-root label. Each polynomial is monic of degree six. -/
private def residualNorm {R : Type*} [Ring R] (i : Fin 7) (k : R) : R :=
  match i.val with
  | 0 => k^6 - 13*k^5 + 183*k^4 + 113*k^3 + k^2 + 15*k + 43
  | 1 => k^6 + 8*k^5 + 120*k^4 + 260*k^3 + 183*k^2 - 118*k + 43
  | 2 => k^6 - 13*k^5 + 99*k^4 + 29*k^3 + 267*k^2 - 223*k + 43
  | 3 => k^6 + k^5 + 190*k^4 - 153*k^3 + 78*k^2 - 104*k + 43
  | 4 => k^6 - 6*k^5 + 29*k^4 + 36*k^3 - 48*k^2 - 48*k + 43
  | 5 => k^6 - 6*k^5 + 225*k^4 + 162*k^3 + 162*k^2 - 972*k + 729
  | _ => k^6 + k^5 + 36*k^4 - 27*k^3 + 64*k^2 - 62*k + 43

private def residue {R : Type*} [Ring R] (i : Fin 7) (t : R) : R :=
  match i.val with
  | 0 => 3*t^5 - 2*t^4 - t^3 + 4*t^2 - 5*t + 3
  | 1 => t^5 + 2*t^4 - 4*t^3 + 5*t^2 - 4*t + 1
  | 2 => 3*t^5 - 2*t^4 + t^3 + 2*t^2 - 3*t + 2
  | 3 => t^5 + 2*t^4 - 5*t^3 + 7*t^2 - 6*t + 3
  | 4 => 2*t^5 - t^4 + t^2 - 2*t + 1
  | 5 => 3*t^5 - 3*t^3 + 6*t^2 - 6*t + 3
  | _ => t^5 + t^4 - 2*t^3 + 3*t^2 - 2*t + 1

private def slopeUnit {R : Type*} [Ring R] (t : R) : R := t^4-t^3-t^2-t+1

private def slopeInverse {R : Type*} [Ring R] (t : R) : R := t^5-t^3+2*t^2-2*t+1

private theorem inverse_identity {q : ℕ} (t : ZMod q)
    (hF : t^6-t^5+t^4-t^3+t^2-t+1=0) : slopeUnit t*slopeInverse t=1 := by
  unfold slopeUnit slopeInverse
  linear_combination (t^3-3*t) * hF

private theorem reduce_label {q : ℕ} (i : Fin 7) (t : ZMod q)
    (hF : t^6-t^5+t^4-t^3+t^2-t+1=0) :
    (2+(-t^6)*(-(-(t^3))^i.val))*slopeInverse t=residue i t := by
  fin_cases i <;> norm_num [slopeInverse,residue]
  · linear_combination (t^5 + t^4 - t^3 + t^2 - 1) * hF
  · linear_combination (-t^8 - t^7 + t^6 - t^5 + t^3 - t^2 + t + 1) * hF
  · linear_combination (t^11 + t^10 - t^9 + t^8 - t^6 + t^5 - t^4 - t^3 + t^2 - t) * hF
  · linear_combination (-t^14 - t^13 + t^12 - t^11 + t^9 - t^8 + t^7 + t^6 - t^5 + t^4 - t^2 + t - 1) * hF
  · linear_combination (t^17 + t^16 - t^15 + t^14 - t^12 + t^11 - t^10 - t^9 + t^8 - t^7 + t^5 - t^4 + t^3 + t^2 - t + 1) * hF
  · linear_combination (-t^20 - t^19 + t^18 - t^17 + t^15 - t^14 + t^13 + t^12 - t^11 + t^10 - t^8 + t^7 - t^6 - t^5 + t^4 - t^3 + t - 1) * hF
  · linear_combination (t^23 + t^22 - t^21 + t^20 - t^18 + t^17 - t^16 - t^15 + t^14 - t^13 + t^11 - t^10 + t^9 + t^8 - t^7 + t^6 - t^4 + t^3 - t^2 - t + 1) * hF

private theorem evaluate_norm {q : ℕ} (i : Fin 7) (t : ZMod q)
    (hF : t^6-t^5+t^4-t^3+t^2-t+1=0) : residualNorm i (residue i t)=0 := by
  fin_cases i <;> norm_num [residualNorm,residue]
  · linear_combination (729*t^24 - 2187*t^23 + 486*t^22 + 9774*t^21 - 23463*t^20 + 12384*t^19 + 47323*t^18 - 117338*t^17 + 90816*t^16 + 100141*t^15 - 324864*t^14 + 323302*t^13 + 22055*t^12 - 484251*t^11 + 640151*t^10 - 293028*t^9 - 284771*t^8 + 632378*t^7 - 525477*t^6 + 136084*t^5 + 193143*t^4 - 281863*t^3 + 196096*t^2 - 79604*t + 15541) * hF
  · linear_combination (t^24 + 13*t^23 + 48*t^22 - 14*t^21 - 254*t^20 + 362*t^19 + 825*t^18 - 3110*t^17 + 2929*t^16 + 6514*t^15 - 26975*t^14 + 44185*t^13 - 16679*t^12 - 92994*t^11 + 287526*t^10 - 510099*t^9 + 667650*t^8 - 692205*t^7 + 581890*t^6 - 398776*t^5 + 219758*t^4 - 94878*t^3 + 30002*t^2 - 5719*t + 497) * hF
  · linear_combination (729*t^24 - 2187*t^23 + 3402*t^22 + 54*t^21 - 10503*t^20 + 19782*t^19 - 13355*t^18 - 18362*t^17 + 52026*t^16 - 48445*t^15 - 5474*t^14 + 75816*t^13 - 90491*t^12 + 32625*t^11 + 57329*t^10 - 95928*t^9 + 63147*t^8 + 8250*t^7 - 52535*t^6 + 48824*t^5 - 16955*t^4 - 7959*t^3 + 14640*t^2 - 8410*t + 2129) * hF
  · linear_combination (t^24 + 13*t^23 + 42*t^22 - 68*t^21 - 299*t^20 + 880*t^19 + 590*t^18 - 6567*t^17 + 11536*t^16 + 6510*t^15 - 72336*t^14 + 165417*t^13 - 145840*t^12 - 220265*t^11 + 1112267*t^10 - 2435777*t^9 + 3753750*t^8 - 4495384*t^7 + 4331299*t^6 - 3387048*t^5 + 2134722*t^4 - 1059688*t^3 + 394672*t^2 - 99032*t + 12664) * hF
  · linear_combination (64*t^24 - 128*t^23 + 48*t^22 + 272*t^21 - 772*t^20 + 624*t^19 + 469*t^18 - 1923*t^17 + 2342*t^16 - 242*t^15 - 2621*t^14 + 4223*t^13 - 2576*t^12 - 1637*t^11 + 4380*t^10 - 3893*t^9 + 888*t^8 + 2203*t^7 - 2974*t^6 + 1449*t^5 + 49*t^4 - 840*t^3 + 700*t^2 - 105*t + 7) * hF
  · linear_combination (729*t^24 + 729*t^23 - 4374*t^22 + 4374*t^21 + 10935*t^20 - 38637*t^19 + 32076*t^18 + 57591*t^17 - 193914*t^16 + 204849*t^15 + 100602*t^14 - 562059*t^13 + 768366*t^12 - 302535*t^11 - 684531*t^10 + 1495908*t^9 - 1433943*t^8 + 475308*t^7 + 751599*t^6 - 1506114*t^5 + 1503198*t^4 - 1016226*t^3 + 481140*t^2 - 145071*t + 21141) * hF
  · linear_combination (t^24 + 7*t^23 + 9*t^22 - 19*t^21 + 11*t^20 + 106*t^19 - 156*t^18 - 32*t^17 + 614*t^16 - 1013*t^15 + 408*t^14 + 2037*t^13 - 4472*t^12 + 4764*t^11 - 399*t^10 - 6710*t^9 + 13511*t^8 - 16269*t^7 + 14575*t^6 - 10374*t^5 + 5992*t^4 - 2828*t^3 + 1036*t^2 - 224*t + 56) * hF

private theorem norm_cast {q : ℕ} (i : Fin 7) (k : ℤ) :
    ((residualNorm i k:ℤ):ZMod q)=residualNorm i (k:ZMod q) := by
  fin_cases i <;> norm_num [residualNorm]

/-- Every labelled complementary modulus divides its monic sextic in
the cubic trace difference. The input label is for the full modulus. -/
theorem residual_norm_dvd {q : ℕ} {n m A G j : ℤ} (hq : 0<q)
    (hSquare : (q:ℤ)+(n-1)*A=n^2) (hFG : cyclo n=G*q)
    (hJ : cubicCarry n A=q*j) (hGA : G*A=n^2*m+1)
    (i : Fin 7) (hRoot : (q:ℤ)∣m-(-(-n)^i.val)) :
    (q:ℤ)∣residualNorm i (j-1) := by
  let t := n^5
  let k := j-1
  have hd : (q:ℤ)∣cyclo n := ⟨G, by simpa [mul_comm] using hFG⟩
  obtain ⟨htn,hft⟩ := fifth_power_branch hd
  change (q:ℤ)∣t^3-n at htn
  change (q:ℤ)∣cyclo t at hft
  have znt : (t:ZMod q)^3=(n:ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 htn
    push_cast at hz
    exact sub_eq_zero.mp hz
  have zft : (t:ZMod q)^6-t^5+t^4-t^3+t^2-t+1=0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hft
    unfold cyclo at hz
    push_cast at hz
    exact hz
  have z7 : (t:ZMod q)^7=-1 := by
    linear_combination ((t:ZMod q)+1)*zft
  have zlift := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (residual_lift hq hSquare hFG hJ hGA)
  change ((m-(k*residualSlope t-2*t):ℤ):ZMod q)=0 at zlift
  unfold residualSlope at zlift
  push_cast at zlift
  have hs : (k:ZMod q)*slopeUnit (t:ZMod q)=2+(-(t:ZMod q)^6)*(m:ZMod q) := by
    unfold slopeUnit
    linear_combination (t:ZMod q)^6 * zlift +
      ((k:ZMod q)*((t:ZMod q)^4-t^3-t^2-t+1)-2) * z7
  have zr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hRoot
  push_cast at zr
  have zm := sub_eq_zero.mp zr
  rw [←znt] at zm
  have hk : (k:ZMod q)=residue i (t:ZMod q) := by
    calc
      (k:ZMod q) = ((k:ZMod q)*slopeUnit (t:ZMod q))*slopeInverse (t:ZMod q) := by
        rw [mul_assoc,inverse_identity (t:ZMod q) zft,mul_one]
      _ = residue i (t:ZMod q) := by
        rw [hs,zm]
        exact reduce_label i (t:ZMod q) zft
  change (q:ℤ)∣residualNorm i k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  rw [norm_cast,hk]
  exact evaluate_norm i (t:ZMod q) zft

/-- For a nonprincipal label and k≥2, its norm is positive and bounded
by 7(k+1)⁶. The positivity and upper bounds are over the integers. -/
theorem residual_norm_bounds (i : Fin 7) (hi : i≠5) {k : ℤ} (hk : 2≤k) :
    0<residualNorm i k ∧ residualNorm i k≤7*(k+1)^6 := by
  have hx : 0≤k-2 := by omega
  have h2 := sq_nonneg (k-2)
  have h3 := pow_nonneg hx 3
  have h4 := pow_nonneg hx 4
  have h5 := pow_nonneg hx 5
  have h6 := pow_nonneg hx 6
  have hSquare := sq_nonneg ((k-2)^3-(k-2)^2)
  fin_cases i <;> norm_num [residualNorm] at hi ⊢ <;>
    constructor <;> nlinarith only [hx,h2,h3,h4,h5,h6,hSquare]

/-- The same norms are bounded by 2k⁶ for k≥20. -/
theorem residual_norm_tight (i : Fin 7) (hi : i≠5) {k : ℤ} (hk : 20≤k) :
    residualNorm i k≤2*k^6 := by
  have hx : 0≤k-20 := by omega
  have h2 := sq_nonneg (k-20)
  have h3 := pow_nonneg hx 3
  have h4 := pow_nonneg hx 4
  have h5 := pow_nonneg hx 5
  have h6 := pow_nonneg hx 6
  fin_cases i <;> norm_num [residualNorm] at hi ⊢ <;>
    nlinarith only [hx,h2,h3,h4,h5,h6]

private theorem trace_height {n A S j : ℤ} (hn : 3≤n)
    (hA : 1≤A) (hj : 3≤j) (hMass : n^2<2*S) (hJ : cubicCarry n A=S*j) :
    j*n^2<6*A^3 := by
  have hMul := mul_lt_mul_of_pos_left hMass (show 0<j by omega)
  have hCubic : 3*n^2<2*cubicCarry n A := by
    nlinarith only [hMul,hJ,mul_nonneg (show 0≤j-3 by omega) (sq_nonneg n)]
  have hA2 : 2≤A := by
    by_contra! h
    have hOne : A=1 := by omega
    rw [hOne] at hCubic
    norm_num [cubicCarry] at hCubic
    nlinarith only [hCubic,sq_nonneg (n-3),hn]
  have hn0 : 0≤n := by omega
  have hA0 : 0<A := by omega
  have hA3 : (A-1)^3+A≤A^3 := by
    nlinarith only [mul_nonneg (show 0≤A-2 by omega) hA0.le,hA2]
  have hBase : n<A^2 := by
    by_contra! h
    have hScaledA := mul_le_mul_of_nonneg_left h hA0.le
    have hScaledN := mul_le_mul_of_nonneg_right h hn0
    have hScaledNA := mul_nonneg (show 0≤A-2 by omega) (mul_nonneg hA0.le hn0)
    unfold cubicCarry at hCubic
    nlinarith only [hCubic,hScaledA,hScaledN,hScaledNA,hA3,hn0]
  have hAScale := mul_lt_mul_of_pos_left hBase hA0
  have hJUp : cubicCarry n A<3*A^3 := by
    unfold cubicCarry
    nlinarith only [hA3,hAScale,hn0]
  nlinarith only [hJ,hJUp,hMul,sq_nonneg n]

private theorem coupled_norm_bound {n A d C : ℤ} (hn : 0<n) (hC : 0<C) (hd : 0≤d)
    (hk : d*n^2<6*A^3) (hN : n^2<C*d^6) :
    n^14<(C*6^6)*A^18 := by
  have hPowN := mul_lt_mul_of_pos_right hN (show 0<(n^2)^6 by positivity)
  have hLower : 0≤d*n^2 := mul_nonneg hd (sq_nonneg n)
  have hPowK := pow_lt_pow_left₀ hk hLower (by decide : 6≠0)
  have hScale := mul_lt_mul_of_pos_left hPowK hC
  nlinarith only [hScale,hPowN]

/-- The new residual resultant makes the dominant base satisfy a
fourteenth-power bound in the original companion carry. -/
theorem residual_trace_height {n A S j : ℤ} (hn : 3≤n) (hA : 1≤A)
    (hMass : n^2<2*S) (hj : 3≤j) (hJ : cubicCarry n A=S*j)
    (i : Fin 7) (hi : i≠5) (hd : S∣residualNorm i (j-1)) :
    S≤7*j^6 ∧ n^14<(14*6^6)*A^18 ∧
      (21≤j → S≤2*(j-1)^6 ∧ n^14<(4*6^6)*A^18) := by
  obtain ⟨hPos,hUpper⟩ := residual_norm_bounds i hi (show 2≤j-1 by omega)
  have hDvd := Int.le_of_dvd hPos hd
  have hBound : S≤7*j^6 := by simpa using hDvd.trans hUpper
  have hTrace := trace_height hn hA hj hMass hJ
  have hn0 : 0<n := by omega
  refine ⟨hBound,coupled_norm_bound hn0 (by decide : (0:ℤ)<14) (by omega) hTrace (by linarith),?_⟩
  intro hJLarge
  have hTight := hDvd.trans (residual_norm_tight i hi (show 20≤j-1 by omega))
  have hTrace' : (j-1)*n^2<6*A^3 := by nlinarith only [hTrace,sq_nonneg n]
  exact ⟨hTight,coupled_norm_bound hn0 (by decide : (0:ℤ)<4) (by omega) hTrace' (by linarith)⟩

end A066023.DominantSquare

namespace OMA.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1

open OMA.R_oeis_a066023_R3_H2_R3
open A066023.DominantSquare

/-- The cubic coordinate and the full residual root constrain the companion carry. -/
private structure TraceData (n M A S : ℕ) (j : ℤ) (i : Fin 7) : Prop where
  quotientLower : 3≤j
  quotientOdd : ¬ (2:ℤ)∣j
  trace : cubicCarry n A=(S:ℤ)*j
  equation : j*(n:ℤ)^2-((j+2)*A-2)*n+(j-1)*A-((A:ℤ)-1)^3=0
  nonprincipal : i≠5
  labelledRoot : (S:ℤ)∣(M:ℤ)-(-(-(n:ℤ))^i.val)
  normDivisor : (S:ℤ)∣residualNorm i (j-1)
  residualBound : (S:ℤ)≤7*j^6
  baseBound : (n:ℤ)^14<(14*6^6)*(A:ℤ)^18
  refinedBound : 21≤j → (S:ℤ)≤2*(j-1)^6 ∧ (n:ℤ)^14<(4*6^6)*(A:ℤ)^18

/-- Each child retains the original full complement and gains the
labelled resultant and its height consequences. -/
private def Remaining (inRange : ℤ → Prop) : Prop := ∀ n p r : ℕ, 3≤n → p.Prime →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5%Q
    let F := N/(n+1)
    let G := F.gcd (n^5-M)
    let S := F/G
    let A := (n^2*M+1)/G
    Q∣F → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    r.Prime → r≠p → 7∣r-1 → r∣F → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M →
    n≤S → S=r^(F.factorization r) → 0<A → (n-1)*A<S →
    (∀ h : ℕ, 0<h → h*M<n^3 → h*n^2<(h+1)*S) →
    S<n^2 → S+(n-1)*A=n^2 →
    ∀ (j : ℤ) (i : Fin 7), TraceData n M A S j i → inRange j → ¬N/Q∣M^7+1

def H1 : Prop := Remaining (fun j => j≤1023)

def H2 : Prop := Remaining (fun j => 1023<j)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R3_H1_R1.H1 := by
  intro small large n p r hn hp N Q M F G S A hQF hQlo hQhi hMlo hMhi
    hr hrP hrOrder hrF hrShift hrRoot hrDiff hSlo hSshape hA hCarry hMass hShi hSquare hRest
  have hOrig : N∣M^7+1 := (complementary_test n p hp).2 hRest
  have hM5 : M<n^5 := hMhi.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hFmul : G*S=F := Nat.mul_div_cancel' (Nat.gcd_dvd_left F (n^5-M))
  have hFz : (G:ℤ)*(S:ℤ)=cyclo n := by
    unfold cyclo
    rw [←cyclo_cast n]
    exact_mod_cast hFmul
  have hGN : G∣N := (Nat.gcd_dvd_left F (n^5-M)).trans
    (Nat.div_dvd_of_dvd (shifted_dvd n))
  have hGD : G∣n^5-M := Nat.gcd_dvd_right F (n^5-M)
  have hIdentity : n^2*(n^5-M)+(n^2*M+1)=N := by
    have hScale := congrArg (fun x : ℕ => n^2*x) (Nat.sub_add_cancel hM5.le)
    change n^2*(n^5-M+M)=n^2*n^5 at hScale
    simp only [mul_add] at hScale
    dsimp only [N]
    nlinarith only [hScale]
  have hGA : G*A=n^2*M+1 := by
    apply Nat.mul_div_cancel'
    have hSub := Nat.dvd_sub hGN (dvd_mul_of_dvd_right hGD (n^2))
    rwa [←hIdentity,Nat.add_sub_cancel_left] at hSub
  have hMass1 := hMass 1 (by decide) (by simpa using hMhi)
  have hMassZ : (n:ℤ)^2<2*(S:ℤ) := by
    norm_num at hMass1
    exact_mod_cast hMass1
  have hSquareZ : (S:ℤ)+((n:ℤ)-1)*(A:ℤ)=(n:ℤ)^2 := by
    have hz := congrArg (fun x : ℕ => (x:ℤ)) hSquare
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hz
    exact hz
  have hN : 3≤(n:ℤ) := by exact_mod_cast hn
  have hAZ : 1≤(A:ℤ) := by exact_mod_cast (show 1≤A by omega)
  have hSZ : 0<(S:ℤ) := by exact_mod_cast (show 0<S by omega)
  have hGAZ : (G:ℤ)*(A:ℤ)=(n:ℤ)^2*(M:ℤ)+1 := by exact_mod_cast hGA
  have hRootZ : (n:ℤ)^7+1∣(M:ℤ)^7+1 := by exact_mod_cast hOrig
  obtain ⟨j,hj,hOdd,hJ,hEq,_⟩ := cubic_height hN hAZ hSZ hMassZ hSquareZ hFz hGAZ.symm hRootZ
  obtain ⟨i,hi,hLabel⟩ := A066023.DominantOneSupport.other_label hM5 hr hrF hrDiff hOrig
  have hLabelS : (S:ℤ)∣(M:ℤ)-(-(-(n:ℤ))^i.val) := by
    rw [hSshape,Nat.cast_pow]
    exact hLabel
  have hNorm := residual_norm_dvd (q:=S) (by omega) hSquareZ hFz.symm hJ hGAZ i hLabelS
  obtain ⟨hBound,hBase,hRefined⟩ := residual_trace_height hN hAZ hMassZ hj hJ i hi hNorm
  have hData : TraceData n M A S j i := ⟨hj,hOdd,hJ,hEq,hi,hLabelS,hNorm,hBound,hBase,hRefined⟩
  by_cases hRange : j≤1023
  · exact small n p r hn hp hQF hQlo hQhi hMlo hMhi hr hrP hrOrder hrF hrShift hrRoot hrDiff
      hSlo hSshape hA hCarry hMass hShi hSquare j i hData hRange hRest
  · exact large n p r hn hp hQF hQlo hQhi hMlo hMhi hr hrP hrOrder hrF hrShift hrRoot hrDiff
      hSlo hSshape hA hCarry hMass hShi hSquare j i hData (lt_of_not_ge hRange) hRest

end OMA.R_oeis_a066023_R3_H2_R3_H1_R1_H1_R1
