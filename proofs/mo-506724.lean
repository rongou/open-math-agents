import OMAStatements.S_mo_506724
import Mathlib

namespace HG
open PowerSeries OMA.S_mo_506724
open scoped BigOperators

lemma alg {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (x a b u : R)
    (ha : a^3*(1-80*x^2)=1) (hb : b^2*(1-25*x+145*x^2)=1)
    (hu : 2*u = 2*(1-18*x)*(a*(1-8*x)*b)+x*(1-9*x)*(320*x*a^4*(1-8*x)*b-48*a*b+3*a*(1-8*x)*(25-290*x)*b^3)) :
    4*u^2 = a^2*(4+3125*(x*(1-9*x))^2*(a*(1-8*x)*b)^6) := by
  let F := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  have hA := congrArg F ha
  have hB := congrArg F hb
  have hU := congrArg F hu
  change F _ = F _
  simp only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] at hA hB hU ⊢
  generalize F x = X at hA hB hU ⊢
  generalize F a = A at hA hB hU ⊢
  generalize F b = B at hA hB hU ⊢
  generalize F u = U at hU ⊢
  have h := congrArg (·^2) hU
  rw [mul_pow] at h
  norm_num1 at h
  rw [h]
  have hd : 1-80*X^2 ≠ 0 := by intro he; simp [he] at hA
  have he : 1-25*X+145*X^2 ≠ 0 := by intro hh; simp [hh] at hB
  have eA := (eq_div_iff hd).mpr hA
  have eB := (eq_div_iff he).mpr hB
  generalize hD : 1-80*X^2 = D at eA hd
  generalize hE : 1-25*X+145*X^2 = E at eB he
  have aux : 2*(1-18*X)*(A*(1-8*X)*B)+X*(1-9*X)*(320*X*A^4*(1-8*X)*B-48*A*B+3*A*(1-8*X)*(25-290*X)*B^3) = A*B*(2*(1-18*X)*(1-8*X)+X*(1-9*X)*(320*X*(1-8*X)/D-48+3*(1-8*X)*(25-290*X)/E)) := by
    rw [show A^4=A*A^3 by ring, show B^3=B*B^2 by ring,eA,eB]; ring
  rw [aux]; simp only [mul_pow, show A^6=(A^3)^2 by ring, show B^6=(B^2)^3 by ring, eA, eB]
  field_simp [hd,he]; subst D E; ring

section
variable {K : Type*} [Field K] [CharZero K]
instance psChar : CharZero (PowerSeries K) where
  cast_injective := fun m n h => Nat.cast_injective (R := K) (by simpa using congrArg constantCoeff h)
lemma conS (f s : PowerSeries K) (hf : constantCoeff f = 0) : constantCoeff (subst f s) = constantCoeff s := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hf), finsum_eq_single (a := 0)]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd; simp [coeff_zero_eq_constantCoeff_apply, hf, zero_pow hd]
lemma bpow (a : K) (n : ℕ) : (binomialSeries K a)^n = binomialSeries K ((n:K)*a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, binomialSeries_add]
lemma basic_root (k : ℕ) (hk : k ≠ 0) : (binomialSeries K (-1/(k:K)))^k*(1+X) = 1 := by
  rw [bpow, show (k:K)*(-1/k) = -1 by field_simp, ← pow_one (1+(X:PowerSeries K)), ←binomialSeries_nat (R := K) 1, ←binomialSeries_add]; simp
lemma root (k : ℕ) (hk : k ≠ 0) (f : PowerSeries K) (hf : constantCoeff f = 0) :
    let a := subst f (binomialSeries K (-1/(k:K)))
    a^k*(1+f) = 1 ∧ constantCoeff a = 1 := by
  let F := substAlgHom (R := K) (HasSubst.of_constantCoeff_zero' hf)
  constructor
  · have hh := congrArg F (basic_root k hk)
    simp only [F, map_one, map_mul, map_add, map_pow, substAlgHom_X] at hh
    simpa only [coe_substAlgHom] using hh
  · rw [conS _ _ hf]; simp
lemma primitive (S : PowerSeries K) :
    let L := PowerSeries.mk fun n => coeff n S / (6*(n:K)+1)
    L+6*X*derivative K L = S := by
  dsimp only; ext n; cases n with
  | zero => simp [mul_assoc]
  | succ n =>
    rw [map_add, mul_assoc, show (6:PowerSeries K) = C 6 by norm_cast, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
    simp only [coeff_mk, Nat.cast_succ]
    have h : (6:K)*((n:K)+1)+1 ≠ 0 := by exact_mod_cast (by omega : 6*(n+1)+1 ≠ 0)
    field_simp; ring
lemma dnum (n : ℕ) : derivative K (n:PowerSeries K) = 0 := by rw [← map_natCast (C (R := K)), derivative_C]
lemma conR (r : K) (s : PowerSeries K) : constantCoeff (rescale r s) = constantCoeff s := by simp only [←coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,one_mul,mul_one]
lemma pull (a W H U : PowerSeries K)
    (hH : constantCoeff H = 0) (h0 : constantCoeff U = 1) (ha : constantCoeff a = 1)
    (hU : U = derivative K H*W+3*H*derivative K W)
    (hsq : 4*U^2 = a^2*(4+3125*H^2*W^6)) :
    let S := rescale (25/4:K) (binomialSeries K (-1/2:K))
    let L := PowerSeries.mk fun n => coeff n S / (6*(n:K)+1)
    let V := 125*H^2*W^6
    let R := W*subst V L
    derivative K H*R+3*H*derivative K R = a := by
  intro S L V R
  have hv : constantCoeff V = 0 := by simp [V, hH]
  have hv' := HasSubst.of_constantCoeff_zero' hv
  let F := substAlgHom (R := K) hv'
  have hl : F L + 6*V*F (derivative K L) = F S := by
    have hh := congrArg F (primitive S)
    simpa only [F, map_add,map_mul,map_ofNat,substAlgHom_X,L] using hh
  have hs : S^2*(1+C (25/4:K)*X) = 1 := by
    have h := congrArg (rescale (25/4:K)) (basic_root (K := K) 2 (by decide))
    simpa [S,rescale_X] using h
  have hs' := congrArg F hs
  simp only [F,map_mul,map_pow,map_one,map_add,substAlgHom_X] at hs'
  have hC (r : K) : F (C r) = C r := F.commutes r
  change (F S)^2 * (1+F (C (25/4:K))*V) = 1 at hs'
  rw [hC] at hs'
  have hc : 4*C (25/4:K) = (25:PowerSeries K) := by simpa only [map_mul,map_ofNat] using congrArg (C (R := K)) (show 4*(25/4:K)=25 by norm_num)
  have hz : (U*F S)^2 = a^2 := by
    apply mul_left_cancel₀ (show (4:PowerSeries K) ≠ 0 by norm_num)
    calc 4*(U*F S)^2 = (4*U^2)*(F S)^2 := by ring
         _ = a^2 *((F S)^2*(1+C (25/4:K)*V))*4 := by rw [hsq]; dsimp [V]; linear_combination -125*a^2*H^2*W^6*(F S)^2*hc
         _ = _ := by rw [hs']; ring
  have hz' : U*F S = a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with he|he
    · exact he
    · have e := congrArg constantCoeff he
      simp only [map_mul,map_neg,ha,h0,one_mul,F,coe_substAlgHom,conS _ _ hv] at e
      simp [S, conR] at e
      norm_num at e
  rw [←hz', ←hl]
  simp only [R,Derivation.leibniz,smul_eq_mul,derivative_subst hv']
  simp only [hU,V,Derivation.leibniz,smul_eq_mul,derivative_pow, ← Nat.cast_ofNat (R := PowerSeries K), dnum, F,coe_substAlgHom]
  ring
lemma dH : derivative K ((X : PowerSeries K)*(1-9*X)) = 1-18*X := by
  simp only [Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_one_eq_zero,derivative_X,← Nat.cast_ofNat (R := PowerSeries K),dnum]; ring
lemma prep_alg (a b : PowerSeries K) (ha : a^3*(1-80*X^2)=1) (hb : b^2*(1-25*X+145*X^2)=1) (ha0 : constantCoeff a = 1) (hb0 : constantCoeff b = 1) :
    let H := (X : PowerSeries K)*(1-9*X)
    let W := a*(1-8*X)*b
    let U := derivative K H*W+3*H*derivative K W
    constantCoeff H = 0 ∧ constantCoeff U = 1 ∧
    2*U = 2*(1-18*X)*W+H*(320*X*a^4*(1-8*X)*b-48*a*b+3*a*(1-8*X)*(25-290*X)*b^3) := by
  intro H W U
  have eA := congrArg (derivative K) ha
  have eB := congrArg (derivative K) hb
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_add, Derivation.map_one_eq_zero, derivative_X, derivative_pow, ← Nat.cast_ofNat (R := PowerSeries K), dnum] at eA eB
  have hDa : 3*derivative K a = 160*X*a^4 := by linear_combination a*eA-3*(derivative K a)*ha
  have hDb : 2*derivative K b = (25-290*X)*b^3 := by linear_combination b*eB-2*(derivative K b)*hb
  have hDH : derivative K H = 1-18*X := dH
  refine ⟨by simp [H],by simp [U,hDH,H,W,ha0,hb0],?_⟩
  dsimp only [U]; rw [hDH]; simp only [W, Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_one_eq_zero,derivative_X, ← Nat.cast_ofNat (R := PowerSeries K),dnum]
  linear_combination 2*H*(1-8*X)*b*hDa+3*H*a*(1-8*X)*hDb
lemma recR (a r : PowerSeries K) (eqn : (1-18*X)*r+3*(X*(1-9*X))*derivative K r=a) : coeff 0 a = coeff 0 r ∧ ∀ n : ℕ, coeff (n+1) a = (3*((n:K)+1)+1)*coeff (n+1) r-9*(3*(n:K)+2)*coeff n r := by
  have eqn' : a = r - C 18*(X*r) + C 3*(X*derivative K r) - C 27*(X*(X*derivative K r)) := by rw [←eqn]; simp only [map_ofNat]; ring
  rw [eqn']; constructor
  · simp [coeff_zero_eq_constantCoeff_apply]
  intro n; simp only [map_sub,map_add,coeff_C_mul,coeff_succ_X_mul,coeff_derivative]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]; ring
  | succ n => rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
lemma coeff1 (f : PowerSeries K) (n : ℕ) :
    coeff (2*n) (subst ((-80)*X^2: PowerSeries K) f) = (-80:K)^n*coeff n f ∧
    coeff (2*n+1) (subst ((-80)*X^2:PowerSeries K) f) = 0 := by
  have h : expand 2 (by decide) (rescale (-80:K) f) = subst ((-80)*X^2: PowerSeries K) f := by
    rw [expand_apply,rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X' _) (HasSubst.X_pow (by decide : 2 ≠ 0)), subst_smul,subst_X,smul_eq_C_mul]
    · simp only [map_neg, map_ofNat]
    all_goals exact HasSubst.X_pow (by decide)
  rw [← h]; constructor
  · simp [coeff_expand, coeff_rescale]
  · rw [coeff_expand]; simp
end

def poch (a : ℚ) (n : ℕ) := ∏ j ∈ Finset.range n, (a + j)
lemma step (a : ℚ) (n : ℕ) : poch a (n+1) = poch a n * (a+n) := Finset.prod_range_succ ..
lemma double (a : ℚ) (n : ℕ) : poch a (2*n) = 4^n * poch (a/2) n * poch ((a+1)/2) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [Nat.mul_succ, show 2*n+2 = (2*n+1)+1 by omega, step, step, ih, step, step, pow_succ]; push_cast; ring
def mom (n : ℕ) := poch (1/3) n / poch (2/3) n
def evenR (n : ℕ) := poch (1/3) n / n.factorial * (80/81)^n
lemma even_term [Fact (Nat.Prime 5)] (n : ℕ) : ((mom (2*n)*evenR n : ℚ) : Padic 5) = term n := by
  have h : poch (1/3) n ≠ 0 := by unfold poch; exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ ne_of_gt (by positivity))
  have hr : mom (2*n)*evenR n = poch (1/6) n * poch (2/3) n / (poch (5/6) n * n.factorial) * (80/81)^n := by
    unfold mom evenR
    rw [double, double]
    norm_num
    field_simp
  rw [hr]
  simp [poch, term, pochhammer5, map_prod]
lemma mom_eq (n : ℕ) : mom n * ((3*n).choose n * (2*n).choose n : ℕ) = 27^n * (poch (1/3) n / n.factorial)^2 := by
  have hz (a : ℚ) (ha : 0 < a) : 0 < poch a n := Finset.prod_pos (fun j _ ↦ by positivity)
  have h3 : poch (1/3) n * poch (2/3) n * (n.factorial:ℚ) * 27^n = (3*n).factorial := by
    clear hz
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [Nat.mul_succ, show 3*n+3 = ((3*n+1)+1)+1 by omega, Nat.factorial_succ (3*n+1+1), Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n), Nat.factorial_succ n, step, step, pow_succ]
      push_cast at *
      rw [← ih]; ring
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := 3*n) (k := n) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
  simp only [show 3*n-n = 2*n by omega, show 2*n-n=n by omega] at h1 h2
  have h1' := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℚ) h2
  push_cast at h1' h2' ⊢
  unfold mom
  field_simp [ne_of_gt (hz _ (by norm_num : (0:ℚ) < 2/3))]
  apply mul_right_cancel₀ (show (n.factorial:ℚ) ≠ 0 by positivity)
  linear_combination poch (1/3) n * (h1' + ((3*n).choose n : ℚ) * n.factorial * h2' - h3)
lemma choose_poch (a : ℚ) (n : ℕ) : Ring.choose (-a) n = (-1)^n*(poch a n / n.factorial) := by
  rw [Ring.choose_eq_smul, smul_eq_mul]
  have h : (descPochhammer ℤ n).smeval (-a) = (-1)^n * poch a n := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, step, pow_succ]
      simp [Polynomial.smeval_sub, Polynomial.smeval_natCast]; ring
  rw [h]; ring

variable [Fact (Nat.Prime 5)]
abbrev K := Padic 5
abbrev P := PowerSeries K
lemma norm_nat (n : ℕ) (hn : n ≠ 0) : ‖(n:K)‖ = ((5:ℝ)^padicValNat 5 n)⁻¹ := by
  rw [← Rat.cast_natCast (α := K) n, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn)]
  simp [zpow_neg]
lemma choose_low (n k : ℕ) (hk : k ≤ n) : 1 ≤ (((n:ℝ)+1)*‖(n.choose k : K)‖) := by
  rw [norm_nat _ (Nat.choose_pos hk).ne', ← div_eq_mul_inv, one_le_div₀ (by positivity)]
  have hp := padicValNat_choose (p := 5) hk (Nat.lt_succ_self (Nat.log 5 n))
  have hh := hp.le.trans (Finset.card_filter_le ..)
  simp at hh
  rcases eq_or_ne n 0 with rfl|hn
  · simp_all
  · have := Nat.pow_log_le_self 5 hn
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 5) hh).trans (by omega : 5 ^ Nat.log 5 n ≤ n+1)
lemma hcast (r : ℚ) : (Rat.castHom K) r = (r : K) := by rfl
lemma choose_int (v : K) (hv : ‖v‖ ≤ 1) (n : ℕ) : ‖Ring.choose v n‖ ≤ 1 := by
  let z : PadicInt 5 := ⟨v,hv⟩
  have h := Ring.map_choose (PadicInt.Coe.ringHom (p := 5)) z n
  exact h ▸ (Ring.choose z n).property
lemma poch_norm (n : ℕ) : ‖((poch (1/3) n / n.factorial : ℚ) : K)‖ ≤ 1 := by
  have h := Ring.map_choose (Rat.castHom K) (-(1/3 : ℚ)) n
  simp only [hcast] at h
  have hh := choose_int _ (Padic.norm_rat_le_one (p := 5) (q := -(1/3:ℚ)) (by norm_num)) n
  rw [← h, choose_poch] at hh
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hh
lemma mom_norm (n : ℕ) : ‖(mom n : K)‖ ≤ (3*(n:ℝ)+1)*(2*n+1) := by
  have he := congrArg (fun r : ℚ => ‖(r:K)‖) (mom_eq n)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Nat.cast_mul, Rat.cast_ofNat, norm_mul, norm_pow] at he
  have h := poch_norm n
  have h27 : ‖(27:K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K 27
  have h0 : ‖(27:K)‖^n * ‖((poch (1/3) n / n.factorial : ℚ) : K)‖^2 ≤ 1*1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) h27) (pow_le_one₀ (norm_nonneg _) h) (by positivity) (by norm_num)
  rw [one_mul, ← he] at h0
  have h1 := choose_low (3*n) n (by omega)
  have h2 := choose_low (2*n) n (by omega)
  push_cast at h1 h2
  have h12 := mul_le_mul h1 h2 (by norm_num) (by positivity)
  calc
    ‖(mom n : K)‖ ≤ ‖(mom n : K)‖ * (((3*n+1)*‖((3*n).choose n:K)‖)*((2*n+1)*‖((2*n).choose n:K)‖)) := le_mul_of_one_le_right (norm_nonneg _) (by simpa using h12)
    _ = (3*(n:ℝ)+1)*(2*n+1)*(‖(mom n : K)‖ * (‖((3*n).choose n : K)‖ * ‖((2*n).choose n : K)‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h0
lemma nunit (n : ℕ) (hn : ¬(5:ℤ) ∣ n) : ‖(n:K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K n) (le_of_not_gt ?_)
  exact fun h => hn ((Padic.norm_intCast_lt_one_iff (p := 5) (k := n)).mp (by simpa using h))
lemma n5 : ‖(5:K)‖ = 1/5 := by simpa [one_div] using Padic.norm_p (p := 5)
lemma coeff_norm_L :
    let S := rescale (25/4:K) (binomialSeries K (-1/2:K))
    let L := PowerSeries.mk fun n => coeff n S / (6*(n:K)+1)
    ∀ n, ‖coeff n L‖ ≤ 1 := by
  intro S L n
  have h0 : ‖(-1/2:K)‖ ≤ 1 := by simpa using Padic.norm_rat_le_one (p := 5) (q := -1/2) (by norm_num)
  have h1 := choose_int _ h0 n
  have natlow (m : ℕ) (hm : m ≠ 0) : ‖(m:K)‖⁻¹ ≤ m := by
    rw [norm_nat _ hm, inv_inv]; exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_padicValNat_dvd (p := 5) (n := m))
  have h2 := natlow (6*n+1) (by omega)
  push_cast at h2
  have n4 : ‖(4:K)‖ = 1 := nunit 4 (by decide)
  have n25 : ‖(25/4:K)‖ = 1/25 := by rw [norm_div,n4,show (25:K)=5^2 by norm_num,norm_pow,n5]; norm_num
  simp only [L,S,coeff_mk,coeff_rescale,binomialSeries_coeff,smul_eq_mul,mul_one]
  rw [norm_div,norm_mul,norm_pow,n25,div_eq_mul_inv]
  calc _ ≤ ((1/25:ℝ)^n*1)*(6*(n:ℝ)+1) := by gcongr
       _ ≤ 1 := by
         simp only [mul_one, one_div, inv_pow, ← div_eq_inv_mul]; apply (div_le_one (by positivity)).2
         clear h1 h2; induction n with
         | zero => norm_num
         | succ n ih => push_cast; rw [pow_succ]; nlinarith

abbrev t {R : Type*} [Field R] : R := 2/3
def Bd (q : ℝ) (f : P) := ∀ n, ‖coeff n f‖ ≤ q*t^n
lemma Bd.mono {q q' f} (hf : Bd q f) (h : q ≤ q') : Bd q' f := fun n => (hf n).trans (mul_le_mul_of_nonneg_right h (by positivity))
lemma Bd.add {q q' M f g} (hf : Bd q f) (hg : Bd q' g) (h : q ≤ M) (h' : q' ≤ M) : Bd M (f+g) := by
  intro n; rw [map_add]; exact (Padic.nonarchimedean ..).trans (max_le (hf.mono h n) (hg.mono h' n))
lemma Bd.neg {q f} (hf : Bd q f) : Bd q (-f) := by intro n; simpa using hf n
lemma sum_bound {ι : Type*} (s : Finset ι) (f : ι → K) (q : ℝ) (hq : 0 ≤ q) (h : ∀ i ∈ s, ‖f i‖ ≤ q) : ‖∑ i ∈ s, f i‖ ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hq
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (Padic.nonarchimedean ..).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))
lemma Bd.mul {q q' f g} (hf : Bd q f) (hg : Bd q' g) : Bd (q*q') (f*g) := by
  have hq : 0 ≤ q := (norm_nonneg _).trans (by simpa using hf 0)
  have hq' : 0 ≤ q' := (norm_nonneg _).trans (by simpa using hg 0)
  intro n; rw [coeff_mul]
  apply sum_bound _ _ _ (by positivity)
  rintro ⟨i,j⟩ hij
  have h : i+j=n := by simpa using hij
  rw [←h, pow_add, norm_mul]
  calc _ ≤ (q*t^i)*(q'*t^j) := mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)
       _ = _ := by ring
lemma Bd.const (v : K) : Bd ‖v‖ (C v) := by intro n; cases n <;> simp <;> positivity
lemma Bd.one : Bd 1 (1:P) := by simpa using Bd.const (1:K)
lemma Bd.X : Bd (3/2) (X:P) := by
  intro n; rw [coeff_X]; split_ifs with h <;> simp_all [t] <;> positivity
lemma Bd.pow {q f} (hf : Bd q f) (n : ℕ) : Bd (q^n) (f^n) := by
  induction n with
  | zero => simpa using Bd.one
  | succ n ih => simpa only [pow_succ] using ih.mul hf
lemma Bd.subst {q f} (hf : Bd q f) {g : P} (hz : HasSubst f) (hc : ∀ d, ‖coeff d g‖*q^d ≤ 1) : Bd 1 (subst f g) := by
  intro n; rw [coeff_subst' hz]
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := (PowerSeries.coeff_subst_finite' hz g n).toFinset) (by simp)]
  apply sum_bound _ _ _ (by positivity)
  intro d hd
  rw [smul_eq_mul, norm_mul]
  calc _ ≤ ‖coeff d g‖ * (q^d*t^n) := mul_le_mul_of_nonneg_left (hf.pow d n) (norm_nonneg _)
       _ ≤ 1*t^n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc d) (by positivity)
lemma cNat (n : ℕ) : Bd 1 (n:P) := by
  have h := Bd.const (n:K)
  rw [map_natCast] at h
  exact h.mono (IsUltrametricDist.norm_natCast_le_one K n)
lemma c5Nat (n : ℕ) (hn : 5 ∣ n) : Bd (1/5) (n:P) := by
  have h := Bd.const (n:K)
  rw [map_natCast] at h
  apply h.mono
  obtain ⟨m,rfl⟩ := hn
  rw [Nat.cast_mul,norm_mul]
  norm_num only [Nat.cast_ofNat,n5]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one K m)
lemma c125 : Bd (1/125) (125:P) := by
  have h := Bd.const ((5:K)^3)
  rw [map_pow,map_ofNat,norm_pow,n5] at h
  norm_num at h; exact h
lemma bound_cert (LL : P) (Lbd : ∀ n, ‖coeff n LL‖ ≤ 1) :
    let a := subst ((-80)*X^2 : P) (binomialSeries K (-1/3:K))
    let b := subst ((-25)*X+145*X^2 : P) (binomialSeries K (-1/2:K))
    let W := a*(1-8*X)*b
    let H := (X:P)*(1-9*X)
    let V := 125*H^2*W^6
    Bd (3/2) (W*subst V LL) := by
  intro a b W H V
  have br {f : P} (hf : Bd 1 f) (hz : constantCoeff f = 0) (v : K) (hv : ‖v‖ ≤ 1) : Bd 1 (subst f (binomialSeries K v)) := hf.subst (HasSubst.of_constantCoeff_zero' hz) (by intro n; simpa using choose_int v hv n)
  have ba : Bd 1 a := by
    apply br _ (by simp) _ (by simpa using Padic.norm_rat_le_one (q := -1/3) (p := 5) (by norm_num))
    exact (((c5Nat 80 (by decide)).neg).mul (Bd.X.pow 2)).mono (by norm_num)
  have bb : Bd 1 b := by
    apply br _ (by simp) _ (by simpa using Padic.norm_rat_le_one (q := -1/2) (p := 5) (by norm_num))
    exact (((c5Nat 25 (by decide)).neg).mul Bd.X).add ((c5Nat 145 (by decide)).mul (Bd.X.pow 2)) (by norm_num) (by norm_num)
  have bdA (k : ℕ) : Bd (3/2) (1-(k:P)*X) := by
    rw [sub_eq_add_neg]; exact Bd.one.add ((cNat k).mul Bd.X).neg (by norm_num) (by norm_num)
  have bh : Bd ((3/2)*(3/2)) H := Bd.X.mul (bdA 9)
  have bw : Bd (3/2) W := ((ba.mul (bdA 8)).mul bb).mono (by norm_num)
  have bv : Bd 1 V := ((c125.mul (bh.pow 2)).mul (bw.pow 6)).mono (by norm_num)
  have bz : constantCoeff V = 0 := by simp [V,H]
  exact (bw.mul (bv.subst (HasSubst.of_constantCoeff_zero' bz) (by simpa using Lbd))).mono (by norm_num)

lemma m_eval (d : P) (cd : ∀ n, coeff (2*n) d = (-80:K)^n*coeff n (binomialSeries K (-1/3:K))) :
    let m := fun n : ℕ => (mom n : K)/9^n
    (∀ n, m (2*n)*coeff (2*n) d = term n) ∧
    (∀ n : ℕ, m (n+1)*(9*(3*(n:K)+2)) = m n*(3*(n:K)+1)) ∧
    (∀ n : ℕ, ‖m n‖ ≤ (3*(n:ℝ)+1)*(2*n+1)) := by
  intro m
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [cd, binomialSeries_coeff, smul_eq_mul, mul_one, ← even_term]
    have h := Ring.map_choose (Rat.castHom K) (-(1/3:ℚ)) n
    simp only [hcast] at h
    rw [choose_poch] at h
    push_cast at h
    rw [show (-1/3:K) = -(1/3) by ring, ← h]
    dsimp [m, evenR]; push_cast
    rw [pow_mul,show (-80:K)^n = 80^n/(-1)^n by rw [←div_pow] <;> norm_num,div_pow] <;> norm_num1 <;> field_simp <;> ring
  · intro n
    have hq : mom (n+1)*(3*(n:ℚ)+2) = mom n*(3*(n:ℚ)+1) := by
      simp only [mom, step]
      have hp : (2/3+(n:ℚ)) ≠ 0 := by positivity
      field_simp; ring
    have hh := congrArg (fun r : ℚ => (r:K)) hq
    push_cast at hh
    dsimp [m]; rw [pow_succ]; field_simp; linear_combination hh
  · intro n; have h9 : ‖(9:K)‖ = 1 := nunit 9 (by decide)
    simpa [m,norm_div,norm_pow,h9] using mom_norm n
lemma telescope {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] (a v : ℕ → G) (h : Summable v) (h0 : a 0 = v 0) (hs : ∀ n, a (n+1) = v (n+1)-v n) : HasSum a 0 := by
  have h1 := (hasSum_nat_add_iff' 1).mpr h.hasSum
  apply (hasSum_nat_add_iff' 1).mp
  simpa [hs, h0] using h1.sub h.hasSum
lemma geometric {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] (a : ℕ → G) (q : ℝ) (hq : ‖q‖ < 1) (B : ℝ) (h : ∀ n : ℕ, ‖a n‖ ≤ B*((n:ℝ)^2+1)*q^n) : Summable a := by
  apply Summable.of_norm_bounded _ h
  have ha := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := q) hq
  have hb := summable_geometric_of_norm_lt_one hq
  apply ((ha.add hb).mul_left B).congr
  intro n; ring
lemma finish (D R : P) (rb : Bd (3/2) R)
    (de : ∀ n, coeff (2*n) D = (-80:K)^n*coeff n (binomialSeries K (-1/3:K)))
    (dO : ∀ n, coeff (2*n+1) D = 0)
    (d0 : coeff 0 D = coeff 0 R)
    (ds : ∀ n : ℕ, coeff (n+1) D = (3*((n:K)+1)+1)*coeff (n+1) R-9*(3*(n:K)+2)*coeff n R) : HasSum term 0 := by
  let m (n : ℕ) := (mom n : K)/9^n
  obtain ⟨ed,ms,mb⟩ := m_eval D de
  change ∀ n, m (2*n)*coeff (2*n) D = term n at ed
  change ∀ n : ℕ, m (n+1)*(9*(3*(n:K)+2)) = m n*(3*(n:K)+1) at ms
  change ∀ n : ℕ, ‖m n‖ ≤ (3*(n:ℝ)+1)*(2*n+1) at mb
  let v (n : ℕ) := m n*(3*(n:K)+1)*coeff n R
  have hdiff (n : ℕ) : m (n+1)*coeff (n+1) D = v (n+1)-v n := by
    rw [ds]; dsimp only [v]; push_cast
    linear_combination -(coeff n R)*ms n
  apply telescope _ (fun n => v (2*n))
  · apply geometric _ (4/9) (by norm_num) 60
    intro n
    dsimp only [v]; rw [norm_mul, norm_mul]; push_cast
    have h := IsUltrametricDist.norm_natCast_le_one K (3*(2*n)+1)
    push_cast at h
    have h' := mb (2*n)
    push_cast at h'
    have hb := mul_le_mul h' h (norm_nonneg _) (by positivity)
    rw [mul_one] at hb
    have hh := mul_le_mul hb (rb (2*n)) (norm_nonneg _) (by positivity)
    apply hh.trans
    rw [pow_mul,show (t:ℝ)^2=4/9 by norm_num [t],← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  · simpa [v, d0] using (ed 0).symm
  · intro n
    have h1 := hdiff (2*n)
    have h2 := hdiff (2*n+1)
    rw [dO,mul_zero] at h1
    rw [← ed, Nat.mul_succ]
    linear_combination h2+h1
lemma result : HasSum term 0 := by
  let a : P := subst ((-80)*X^2 : P) (binomialSeries K (-1/3:K))
  let b : P := subst ((-25)*X+145*X^2 : P) (binomialSeries K (-1/2:K))
  let H := (X:P)*(1-9*X)
  let W := a*(1-8*X)*b
  let U := derivative K H*W+3*H*derivative K W
  let S := rescale (25/4:K) (binomialSeries K (-1/2:K))
  let L := PowerSeries.mk fun n => coeff n S / (6*(n:K)+1)
  let R := W*subst (125*H^2*W^6) L
  obtain ⟨ha,ha0⟩ := root 3 (by decide) ((-80)*X^2:P) (by simp)
  obtain ⟨hb,hb0⟩ := root 2 (by decide) ((-25)*X+145*X^2:P) (by simp)
  change a^3*(1+-80*X^2) = 1 at ha
  change b^2*(1+(-25*X+145*X^2)) = 1 at hb
  rw [show (1+-80*X^2:P) = 1-80*X^2 by ring] at ha
  rw [show (1+(-25*X+145*X^2):P) = 1-25*X+145*X^2 by ring] at hb
  obtain ⟨hH,hU,hu⟩ := prep_alg a b ha hb ha0 hb0
  have hsq := alg X a b U ha hb hu
  have p : derivative K H*R+3*H*derivative K R=a := pull a W H U hH hU ha0 rfl hsq
  have eqn := recR a R (by simpa only [H,dH] using p)
  exact finish a R (bound_cert L coeff_norm_L) (fun n => (coeff1 _ n).1) (fun n => (coeff1 _ n).2) eqn.1 eqn.2
end HG

theorem OMA.solution : type_of% @OMA.S_mo_506724.main := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact HG.result
