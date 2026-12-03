import OMAStatements.S_oeis_a245046
import Mathlib

namespace OMA.R_oeis_a245046_R1
open OMA.S_oeis_a245046

private theorem fib_sq_le_double (a : ℕ) : (Nat.fib a)^2 ≤ Nat.fib (2*a) := by
  rw [Nat.fib_two_mul,pow_two]
  apply Nat.mul_le_mul_left
  have h : Nat.fib a ≤ Nat.fib (a+1) := Nat.fib_le_fib_succ
  omega

private theorem signed_catalan (i a : ℕ) :
    (Nat.fib (i+a) : ℤ)^2 - (Nat.fib i : ℤ)*Nat.fib (i+2*a) =
        (-1 : ℤ)^i * (Nat.fib a : ℤ)^2 := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (i : ℤ) (a : ℤ)
  simpa only [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_mul,← Nat.cast_add,Int.fib_natCast,Int.natAbs_natCast] using h

private theorem square_gap (x k : ℕ) (h : x ≠ k) :
    (2*(x:ℤ)-1 ≤ (x:ℤ)^2-(k:ℤ)^2) ∨ (2*(x:ℤ)+1 ≤ (k:ℤ)^2-(x:ℤ)^2) := by
  rcases lt_or_gt_of_ne h with hk|hk
  · right
    have h' : (x:ℤ)+1 ≤ (k:ℤ) := by omega
    have := sq_le_sq' (by omega : - (k:ℤ) ≤ (x:ℤ)+1) h'
    nlinarith
  · left
    have h' : (k:ℤ)+1 ≤ (x:ℤ) := by omega
    have h'' : (k:ℤ) ≤ (x:ℤ)-1 := by omega
    have := sq_le_sq' (by omega : -((x:ℤ)-1) ≤ (k:ℤ)) h''
    nlinarith

/-- Any non-Fibonacci solution in the balanced even-gap region is explicitly bounded. -/
private theorem balanced_bound {n k i a : ℕ} (ha : a ≤ i)
    (hnf : ¬ ∃ m, Nat.fib m = k)
    (he : k^2+(Nat.fib n)^2=Nat.fib i * Nat.fib (i+2*a)) :
    k ≤ 2*(Nat.fib n)^2+3 := by
  let x := Nat.fib (i+a)
  have cat := signed_catalan i a
  have eq : (k:ℤ)^2+(Nat.fib n : ℤ)^2 = (Nat.fib i : ℤ)*Nat.fib (i+2*a) := by exact_mod_cast he
  have fa : (Nat.fib a : ℤ)^2 ≤ (x:ℤ) := by
    exact_mod_cast (fib_sq_le_double a).trans (Nat.fib_mono (by omega : 2*a ≤ i+a))
  have hdiff : x ≠ k := fun h => hnf ⟨i+a,h⟩
  have hcat : (x:ℤ)^2-(k:ℤ)^2 ≤ (Nat.fib n : ℤ)^2+(Nat.fib a : ℤ)^2 ∧
      (k:ℤ)^2-(x:ℤ)^2 ≤ (Nat.fib a : ℤ)^2 := by
    change (x:ℤ)^2-_=_ at cat
    rcases neg_one_pow_eq_or ℤ i with h|h <;> rw [h] at cat <;>
      constructor <;> nlinarith [sq_nonneg (Nat.fib n : ℤ),sq_nonneg (Nat.fib a : ℤ)]
  have hx : (x:ℤ) ≤ (Nat.fib n : ℤ)^2+1 := by
    rcases square_gap x k hdiff with hs|hs <;> linarith [hcat.1,hcat.2]
  have hk : k ≤ x+1 := by
    by_contra! hh
    have hl : (x:ℤ)+2 ≤ (k:ℤ) := by omega
    have := sq_le_sq' (by omega : -(k:ℤ) ≤ (x:ℤ)+2) hl
    nlinarith [hcat.2]
  exact_mod_cast (show (k:ℤ) ≤ 2*(Nat.fib n : ℤ)^2+3 by
    have hk' : (k:ℤ) ≤ (x:ℤ)+1 := by exact_mod_cast hk
    nlinarith [sq_nonneg (Nat.fib n : ℤ)])

private def luc (n : ℤ) : ℤ := 2 * Int.fib (n+1) - Int.fib n

private theorem luc_pell (n : ℤ) : (luc n)^2 - 5*(Int.fib n)^2 = 4*(-1)^n.natAbs := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq n
  have hpred : Int.fib (n-1) = Int.fib (n+1)-Int.fib n := by
    have := Int.fib_add_two (n-1)
    grind
  rw [hpred] at h
  unfold luc
  linear_combination 4*h

private theorem luc_add (h d : ℤ) : 2*luc (h+d) = luc h * luc d + 5*Int.fib h*Int.fib d := by
  have hpred : Int.fib (h-1) = Int.fib (h+1)-Int.fib h := by
    have := Int.fib_add_two (h-1)
    grind
  have hnext := Int.fib_add (h+1) d
  rw [show h+1+d=h+d+1 by ring,add_sub_cancel_right] at hnext
  unfold luc
  rw [hnext,Int.fib_add h d,hpred]
  ring

private theorem luc_double (t : ℤ) :
    luc (2*t) = 5*(Int.fib t)^2 + 2*(-1)^t.natAbs := by
  have h := luc_add t t
  have h' := luc_pell t
  rw [←two_mul] at h
  nlinarith

private theorem luc_nat_pos (d : ℕ) : 0 < luc d := by
  unfold luc
  rw [←Nat.cast_add_one,Int.fib_natCast,Int.fib_natCast]
  have h := Nat.fib_le_fib_succ (n:=d)
  have hp : 0 < Nat.fib (d+1) := Nat.fib_pos.mpr (by omega)
  omega

private def conic (L A B E : ℤ) : Set ℤ :=
  {x | ∃ y : ℤ, y^2-5*x^2=E ∧ L*y=A*x+B}

private theorem conic_finite (L A B E : ℤ) (hL : L ≠ 0) : (conic L A B E).Finite := by
  classical
  have hcoef : A^2-5*L^2 ≠ 0 := by
    intro he
    have hq : IsSquare (5:ℚ) := by
      refine ⟨(A:ℚ)/L,?_⟩
      field_simp
      exact_mod_cast (show 5*L^2 = A^2 by nlinarith)
    exact ((by norm_num : Nat.Prime 5).not_isSquare) (Rat.isSquare_natCast_iff.mp hq)
  let p : Polynomial ℤ := Polynomial.C (A^2-5*L^2)*Polynomial.X^2 +
    Polynomial.C (2*A*B)*Polynomial.X + Polynomial.C (B^2-E*L^2)
  have hp : p ≠ 0 := by
    intro h
    have hh := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    apply hcoef
    simpa only [p,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C,Polynomial.coeff_zero,if_true,if_false,OfNat.ofNat_ne_one,OfNat.zero_ne_ofNat,OfNat.ofNat_ne_zero,add_zero] using hh
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro x hx
  obtain ⟨y,h1,h2⟩ := hx
  change p.eval x=0
  simp [p]
  linear_combination L^2*h1 - (L*y+A*x+B)*h2

private theorem shift_factor (i d : ℕ) (hi : 0 < i) :
    Nat.fib (i+d) ≤ 2^d*Nat.fib i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl : Nat.fib (i+d+1) ≤ 2 * Nat.fib (i+d) := by
      obtain ⟨u,hu⟩ : ∃ u, i+d=u+1 := ⟨i+d-1, by omega⟩
      rw [hu,Nat.fib_add_two]
      have : Nat.fib u ≤ Nat.fib (u+1) := Nat.fib_le_fib_succ
      omega
    rw [←Nat.add_assoc,pow_succ]
    nlinarith

private theorem bounded_shift {n k i d : ℕ} (hi : 0 < i)
    (he : k^2+(Nat.fib n)^2=Nat.fib i * Nat.fib (i+2*(i+d))) :
    |(k:ℤ) - Nat.fib (i+(i+d))| ≤ (Nat.fib n : ℤ)^2+(2^d : ℤ)^2 := by
  let x := Nat.fib (i+(i+d))
  let a := i+d
  let z : ℤ := (2^d : ℤ)^2
  let W : ℤ := (Nat.fib n : ℤ)^2 + z
  have hp : (0:ℤ) < x := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i+(i+d))
  have hscale : (Nat.fib a : ℤ) ≤ (2^d : ℤ)*Nat.fib i := by exact_mod_cast shift_factor i d hi
  have hm : (Nat.fib i : ℤ)^2 ≤ (x:ℤ) := by
    exact_mod_cast (fib_sq_le_double i).trans (Nat.fib_mono (by omega : 2*i ≤ i+(i+d)))
  have hz : (Nat.fib a : ℤ)^2 ≤ z*(x:ℤ) := by
    calc
      _ ≤ ((2^d : ℤ)*Nat.fib i)^2 := by gcongr
      _ = z*(Nat.fib i : ℤ)^2 := mul_pow .. 
      _ ≤ _ := by gcongr
  have he' : (k:ℤ)^2+(Nat.fib n : ℤ)^2 = (Nat.fib i : ℤ)*Nat.fib (i+2*a) := by exact_mod_cast he
  have hc := signed_catalan i a
  change (x:ℤ)^2-_=_ at hc
  have hdiff : |(k:ℤ)^2-(x:ℤ)^2| ≤ (Nat.fib n : ℤ)^2+(Nat.fib a : ℤ)^2 := by
    rw [abs_le]
    rcases neg_one_pow_eq_or ℤ i with h|h <;> rw [h] at hc <;> constructor <;>
      nlinarith [sq_nonneg (Nat.fib n : ℤ),sq_nonneg (Nat.fib a : ℤ)]
  change |(k:ℤ)-x| ≤ W
  apply le_of_mul_le_mul_right (a:=(x:ℤ)) _ hp
  calc
    |(k:ℤ)-x| *(x:ℤ) ≤ |(k:ℤ)-x| *((k:ℤ)+x) := by gcongr; omega
    _ = |(k:ℤ)^2-(x:ℤ)^2| := by rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ k+x),mul_comm]
    _ ≤ _ := hdiff
    _ ≤ W*(x:ℤ) := by
      dsimp [W]
      have aux := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x by omega) (sq_nonneg (Nat.fib n : ℤ))
      nlinarith


private theorem band_finite (n d : ℕ) : {k : ℕ | ∃ i : ℕ, 0 < i ∧
    k^2+(Nat.fib n)^2=Nat.fib i*Nat.fib (i+2*(i+d))}.Finite := by
  classical
  let W : ℤ := (Nat.fib n : ℤ)^2+(2^d : ℤ)^2
  let signs : Set ℤ := {-1,1}
  let points (s e f g : ℤ) : Set ℕ := (fun x : ℤ => (x+s).toNat) ''
    conic (luc d) (-20*e*s-5*Nat.fib d) (-10*e*(s^2+(Nat.fib n : ℤ)^2)+4*f) (4*g)
  have hf : signs.Finite := Set.toFinite _
  have finitePoints (s e f g : ℤ) : (points s e f g).Finite :=
    (conic_finite _ _ _ _ (luc_nat_pos d).ne').image _
  have cover : (⋃ s ∈ Set.Icc (-W) W, ⋃ e ∈ signs, ⋃ f ∈ signs, ⋃ g ∈ signs,points s e f g).Finite :=
    (Set.finite_Icc _ _).biUnion fun s _ => hf.biUnion fun e _ => hf.biUnion fun f _ =>
      hf.biUnion fun g _ => finitePoints s e f g
  apply cover.subset
  rintro k ⟨i,hi,eq⟩
  let a := i+d
  let h := i+a
  let x : ℤ := Nat.fib h
  let s : ℤ := (k:ℤ)-x
  let e : ℤ := (-1)^i
  let f : ℤ := (-1)^a
  let g : ℤ := (-1)^h
  have memSign (t : ℕ) : (-1:ℤ)^t ∈ signs := by
    rcases neg_one_pow_eq_or ℤ t with he|he <;> simp [signs,he]
  have hs : s ∈ Set.Icc (-W) W := (abs_le.mp (bounded_shift hi eq))
  simp only [Set.mem_iUnion,exists_prop]
  refine ⟨s,hs,e,memSign i,f,memSign a,g,memSign h,x,?_,?_⟩
  · refine ⟨luc h,?_,?_⟩
    · simpa only [Int.fib_natCast,Int.natAbs_natCast] using luc_pell (h:ℤ)
    · have hAdd := luc_add (h:ℤ) (d:ℤ)
      have hDbl := luc_double (a:ℤ)
      have hIndex : (h:ℤ)+d=2*(a:ℤ) := by dsimp [h,a]; omega
      rw [hIndex,hDbl] at hAdd
      simp only [Int.fib_natCast,Int.natAbs_natCast] at hAdd
      change 2*(5*(Nat.fib a : ℤ)^2+2*f)=luc h*luc d + 5*x*(Nat.fib d : ℤ) at hAdd
      have hsCat := signed_catalan i a
      have hEq : (k:ℤ)^2+(Nat.fib n : ℤ)^2=(Nat.fib i : ℤ)*Nat.fib (i+2*a) := by exact_mod_cast eq
      change x^2-(Nat.fib i : ℤ)*Nat.fib (i+2*a)=e*(Nat.fib a : ℤ)^2 at hsCat
      rw [←hEq,show (k:ℤ) = x+s by dsimp [s];ring] at hsCat
      by_cases he : e=1
      · rw [he] at hsCat ⊢
        nlinarith only [hAdd,hsCat]
      · have hneg : e = -1 := (neg_one_pow_eq_or ℤ i).resolve_left he
        rw [hneg] at hsCat ⊢
        nlinarith only [hAdd,hsCat]
  · dsimp [s]
    simp


/-- Products with opposite-parity factor indices. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → {k : ℕ | (¬ ∃ m, Nat.fib m=k) ∧
  ∃ i j : ℕ, i ≤ j ∧ Odd (j-i) ∧ Nat.fib i ≠ Nat.fib j ∧
    k^2+(Nat.fib n)^2=Nat.fib i*Nat.fib j}.Finite

/-- For each fixed summand, it suffices to bound the excess of the larger index
over three times the smaller index in the equal-parity case. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ D : ℕ, ∀ k i a : ℕ,
  (¬ ∃ m, Nat.fib m=k) → Nat.fib i ≠ Nat.fib (i+2*a) →
  k^2+(Nat.fib n)^2=Nat.fib i*Nat.fib (i+2*a) → a ≤ i+D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245046.main := by
  classical
  intro h1 h2 n hn
  obtain ⟨D,hd⟩ := h2 n hn
  let near := Set.Iic (2*(Nat.fib n)^2+3)
  let bands := ⋃ d ∈ Set.Iic D, {k : ℕ | ∃ i : ℕ, 0 < i ∧
    k^2+(Nat.fib n)^2=Nat.fib i*Nat.fib (i+2*(i+d))}
  have hb : bands.Finite := (Set.finite_Iic _).biUnion fun d _ => band_finite n d
  apply (((h1 n hn).union (Set.finite_Iic _)).union hb).subset
  rintro k ⟨hk,⟨i,j,hne,he⟩⟩
  have ordered : ∃ i j : ℕ, i ≤ j ∧ Nat.fib i ≠ Nat.fib j ∧ k^2+(Nat.fib n)^2=Nat.fib i*Nat.fib j := by
    rcases le_total i j with hij|hji
    · exact ⟨i,j,hij,hne,he⟩
    · exact ⟨j,i,hji,hne.symm,by rwa [mul_comm]⟩
  obtain ⟨i,j,hij,hne,he⟩ := ordered
  by_cases hodd : Odd (j-i)
  · exact Or.inl (Or.inl ⟨hk,i,j,hij,hodd,hne,he⟩)
  obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hodd
  have hj : j=i+2*a := by omega
  subst j
  by_cases hai : a ≤ i
  · exact Or.inl (Or.inr (balanced_bound hai hk he))
  · right
    let d := a-i
    have hda : a=i+d := by dsimp [d]; omega
    have hdi : d ≤ D := by have := hd k i a hk hne he; dsimp [d]; omega
    have hip : 0 < i := by
      by_contra! hc
      have hzero : i=0 := by omega
      have hp := Nat.fib_pos.mpr hn
      simp [hzero] at he
      omega
    exact Set.mem_iUnion₂.mpr ⟨d,hdi,i,hip,by simpa only [←hda] using he⟩

end OMA.R_oeis_a245046_R1
