import OMAReductions.R_oeis_a186891_R1
import Mathlib

namespace OMA.Aux186891
open Polynomial OMA.S_oeis_a186891

lemma twice (n : ℕ) : stern (2*n) = X * stern n := by
  cases n with
  | zero => simp [stern]
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, stern]
    simp [show (2*n+2)%2 = 0 by omega, show (2*n+2)/2 = n+1 by omega]

lemma twice_add (n : ℕ) : stern (2*n+1) = stern n + stern (n+1) := by
  cases n with
  | zero => simp [stern]
  | succ n =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, stern]
    simp [show ¬ ((2*n+1)+2)%2 = 0 by omega, show ((2*n+1)+1)/2 = n+1 by omega,
      show ((2*n+1)+3)/2 = n+1+1 by omega]

lemma at_two (n : ℕ) : (stern n).eval 2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · simp [stern]
    · simp [stern]
    · conv_lhs => rw [stern]
      split <;> rename_i h
      · rw [eval_mul, eval_X, ih _ (by omega)]
        exact_mod_cast (show 2*((n+2)/2)=n+2 by omega)
      · rw [eval_add, ih _ (by omega), ih _ (by omega)]
        exact_mod_cast (show (n+1)/2+(n+3)/2=n+2 by omega)

lemma dyadic_form (n : ℕ) : stern (2^n) = X^n := by
  induction n with
  | zero => simp [stern]
  | succ n ih => rw [pow_succ', twice, ih, pow_succ']

lemma mersenne_form (n : ℕ) :
    stern (2^n-1) = ∑ i ∈ Finset.range n, X^i := by
  induction n with
  | zero => simp [stern]
  | succ n ih =>
    have hn : 0 < 2^n := pow_pos (by decide) _
    rw [pow_succ', show 2*2^n-1 = 2*(2^n-1)+1 by omega, twice_add, ih,
      show 2^n-1+1=2^n by omega, dyadic_form, Finset.sum_range_succ]

lemma mersenne_case (n : ℕ) (h : (2^n-1).Prime) : Irreducible (stern (2^n-1)) := by
  have hn : n.Prime := Nat.Prime.of_mersenne h
  letI : Fact n.Prime := ⟨hn⟩
  rw [mersenne_form, ← cyclotomic_prime]
  exact cyclotomic.irreducible hn.pos

lemma prod_gt (s : Multiset ℂ) (h : ∀ z ∈ s, 1 < ‖(2:ℂ)-z‖) :
    (1 ≤ ‖(s.map ((2:ℂ)-·)).prod‖) ∧ (s ≠ 0 → 1 < ‖(s.map ((2:ℂ)-·)).prod‖) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (by simp)
    have hs := (ih (fun u hu => h u (by simp [hu]))).1
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have ht := lt_of_lt_of_le hz (le_mul_of_one_le_right (norm_nonneg _) hs)
    exact ⟨ht.le, fun _ => ht⟩

lemma unit_of_disk (g : ℤ[X]) (hu : IsUnit (g.eval 2))
    (hr : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → 1 < ‖(2:ℂ)-z‖) : IsUnit g := by
  have hu' := Int.isUnit_iff_abs_eq.mp hu
  by_cases hd : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
    simpa using hu.map (C : ℤ →+* ℤ[X])
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hG : G ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    simpa [G, natDegree_map_eq_of_injective hinj,hd] using this
  have hs := IsAlgClosed.splits G
  have hc : G.roots ≠ 0 := by
    intro he
    have ht := hs.natDegree_eq_card_roots
    simp [he,G,natDegree_map_eq_of_injective hinj] at ht
    exact hd ht
  have hp := (prod_gt G.roots (fun z hz => hr z ((mem_roots hG).mp hz))).2 hc
  have hl : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) by
      simp [G,leadingCoeff_map_of_injective hinj]]
    rw [Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |g.leadingCoeff| by
      have hn : g.leadingCoeff ≠ 0 := by
        simpa using (show g ≠ 0 by intro e; simp [e] at hd)
      have := abs_pos.mpr hn
      omega)
  have H : 1 < ‖G.eval 2‖ := by
    rw [hs.eval_eq_prod_roots, norm_mul]
    exact hp.trans_le (le_mul_of_one_le_left (norm_nonneg _) hl)
  have hg : G.eval 2 = ((g.eval (2 : ℤ) : ℤ) : ℂ) := by
    simpa [G, eval_map] using (eval₂_at_apply (p := g) (Int.castRingHom ℂ) (2:ℤ))
  rw [hg, Complex.norm_intCast] at H
  have hbad : (1:ℤ) < |g.eval 2| := by exact_mod_cast H
  omega

lemma prime_disk (p : ℕ) (hp : p.Prime)
    (hr : ∀ z : ℂ, ((stern p).map (Int.castRingHom ℂ)).IsRoot z → 1 < ‖(2:ℂ)-z‖) :
    Irreducible (stern p) := by
  have hi : Irreducible ((stern p).eval 2) := by
    rw [at_two]; exact (Nat.prime_iff_prime_int.mp hp).irreducible
  refine ⟨fun h => hi.not_isUnit (h.map (evalRingHom 2)), ?_⟩
  intro a b h
  have hh := congrArg (eval 2) h
  rw [eval_mul] at hh
  rcases hi.isUnit_or_isUnit hh with ha|hb
  · left; apply unit_of_disk _ ha
    intro z hz; apply hr; rw [h,Polynomial.map_mul]; simpa [IsRoot, eval_mul, show eval z (map _ a) = 0 from hz]
  · right; apply unit_of_disk _ hb
    intro z hz; apply hr; rw [h,Polynomial.map_mul]; simpa [IsRoot, eval_mul, show eval z (map _ b) = 0 from hz]

lemma fermat_form (n : ℕ) : stern (2^n+1) = X + ∑ i ∈ Finset.range n, X^i := by
  induction n with
  | zero => simpa [stern] using twice 1
  | succ n ih =>
    rw [pow_succ', twice_add, dyadic_form, ih, Finset.sum_range_succ]
    ring

lemma disk_bound (z : ℂ) (hd : ‖2-z‖ ≤ 1) : ‖z^(2:ℕ)-z-1‖ ≤ ‖z‖^2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr hd
  rw [Complex.sq_norm] at h
  simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at h
  have ha : 1 ≤ z.re := by nlinarith [sq_nonneg (z.re-1),sq_nonneg z.im]
  have he : Complex.normSq (z^(2:ℕ)-z-1) =
      (Complex.normSq z)^2 + (3-2*z.re)*(Complex.normSq z) - 4*z.re^2+2*z.re+1 := by
    have A : (z^(2:ℕ)).re = z.re*z.re-z.im*z.im := by rw [pow_two,Complex.mul_re]
    have B : (z^(2:ℕ)).im = z.re*z.im+z.im*z.re := by rw [pow_two,Complex.mul_im]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, A, B]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm,he]
  have hq : Complex.normSq z ≤ 4*z.re-3 := by
    rw [Complex.normSq_apply]; nlinarith
  have hl : z.re^2 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
  rcases le_or_gt 0 (3-2*z.re) with hcase|hcase
  · nlinarith [mul_le_mul_of_nonneg_left hq hcase, mul_nonneg (by linarith : 0 ≤ 3*z.re-2) (by linarith : 0 ≤ z.re-1)]
  · nlinarith [mul_le_mul_of_nonpos_left hl hcase.le,
      mul_nonneg (by nlinarith [sq_nonneg z.re] : 0 ≤ 2*z.re^2+3*z.re+1) (by linarith : 0 ≤ z.re-1)]

lemma fermat_case (k : ℕ) (hk : 2 < k) (hp : (2^k+1).Prime) : Irreducible (stern (2^k+1)) := by
  apply prime_disk _ hp
  intro z hz
  by_contra! hd
  have hr : z + ∑ i ∈ Finset.range k, z^i = 0 := by
    simpa [IsRoot, fermat_form, Polynomial.map_sum, eval_finsetSum] using hz
  have hz1 : z ≠ 1 := by
    intro e; subst z; simp at hr; have hn : (1:ℕ)+k = 0 := by exact_mod_cast hr
    omega
  have hzN : 1 < ‖z‖ := by
    have h1 := norm_sub_le (2:ℂ) z
    have h2 := norm_add_le (2-z) z
    rw [sub_add_cancel] at h2
    norm_num at h2
    by_contra! h
    have ht := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr h
    have hu := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr hd
    rw [Complex.sq_norm,Complex.normSq_apply] at ht hu
    simp at hu
    apply hz1
    apply Complex.ext
    · simp; nlinarith [sq_nonneg z.im,sq_nonneg (z.re-1)]
    · simp; have : z.re = 1 := by nlinarith [sq_nonneg z.im,sq_nonneg (z.re-1)]
      nlinarith [sq_nonneg z.im]
  have H := geom_sum_mul z k
  have he : z^k = -(z^(2:ℕ)-z-1) := by
    linear_combination (z-1)*hr - H
  have Hn := congrArg norm he
  rw [norm_pow,norm_neg] at Hn
  exact (not_lt_of_ge (Hn.le.trans (disk_bound z hd))) (pow_lt_pow_right₀ hzN hk)

lemma all_fermat (k : ℕ) (hp : (2^k+1).Prime) : Irreducible (stern (2^k+1)) := by
  by_cases hk : 2 < k
  · exact fermat_case k hk hp
  interval_cases k
  · simpa [stern] using (irreducible_X : Irreducible (X : ℤ[X]))
  · apply prime_disk _ hp
    intro z hz
    have hf : stern 3 = X + 1 := by simpa using fermat_form 1
    have h : z+1 = 0 := by simpa [IsRoot,hf] using hz
    have he : z = -1 := by linear_combination h
    norm_num [he]
  · apply prime_disk _ hp
    intro z hz
    have hf : stern 5 = X + (1+X) := by simpa [Finset.sum_range_succ] using fermat_form 2
    have h : z+(1+z) = 0 := by simpa [IsRoot,hf] using hz
    have he : z = -(1/2) := by linear_combination h/2
    rw [he]
    norm_num

lemma at_one (n : ℕ) (hn : 0 < n) : 0 < (stern n).eval 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · omega
    · simp [stern]
    · conv_rhs => rw [stern]
      split <;> rename_i h
      · simpa using ih ((n+2)/2) (by omega) (by omega)
      · rw [eval_add]
        exact add_pos (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

lemma compare_products (s : Multiset ℂ)
    (h : ∀ z ∈ s, ‖(1:ℂ)-z‖ < ‖(2:ℂ)-z‖^2) :
    ‖(s.map ((1:ℂ)-·)).prod‖ ≤ ‖(s.map ((2:ℂ)-·)).prod‖^2 ∧
    (s ≠ 0 → ‖(s.map ((1:ℂ)-·)).prod‖ < ‖(s.map ((2:ℂ)-·)).prod‖^2) ∧
    0 < ‖(s.map ((2:ℂ)-·)).prod‖^2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (by simp)
    obtain ⟨hl,_,hp⟩ := ih (fun u hu => h u (by simp [hu]))
    simp only [Multiset.map_cons, Multiset.prod_cons,norm_mul,mul_pow]
    have ht := ((mul_le_mul_of_nonneg_left hl (norm_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_right hz hp)
    exact ⟨ht.le,fun _ => ht,mul_pos ((norm_nonneg _).trans_lt hz) hp⟩

lemma unit_of_lemniscate (g : ℤ[X]) (hu : IsUnit (g.eval 2)) (h1 : g.eval 1 ≠ 0)
    (hr : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → ‖1-z‖ < ‖2-z‖^2) : IsUnit g := by
  by_cases hd : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
    simpa using hu.map (C : ℤ →+* ℤ[X])
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hn : G.natDegree ≠ 0 := by simpa [G,natDegree_map_eq_of_injective hinj] using hd
  have hG : G ≠ 0 := by intro h; simp [h] at hn
  have hs := IsAlgClosed.splits G
  have hc : G.roots ≠ 0 := by intro h; exact hn (by simp [hs.natDegree_eq_card_roots,h])
  have hp := (compare_products G.roots (fun z hz => hr z ((mem_roots hG).mp hz))).2.1 hc
  have hl : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) by simp [G,leadingCoeff_map_of_injective hinj],
      Complex.norm_intCast]
    exact_mod_cast (show 1 ≤ |g.leadingCoeff| by
      have : g.leadingCoeff ≠ 0 := by simpa using (show g ≠ 0 by intro e; simp [e] at hd)
      have := abs_pos.mpr this; omega)
  have hh : ‖G.eval 1‖ < ‖G.eval 2‖^2 := by
    rw [hs.eval_eq_prod_roots,hs.eval_eq_prod_roots, norm_mul, norm_mul,mul_pow]
    exact (mul_lt_mul_of_pos_left hp (by linarith)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (norm_nonneg G.leadingCoeff)])
        (sq_nonneg _))
  have ev (t : ℤ) : G.eval (t : ℂ) = ((g.eval t : ℤ) : ℂ) := by
    simpa [G,eval_map] using (eval₂_at_apply (p := g) (Int.castRingHom ℂ) t)
  have h1' := ev 1
  have h2' := ev 2
  norm_num at h1' h2'
  rw [h1',h2',Complex.norm_intCast,Complex.norm_intCast] at hh
  have hi : |g.eval 1| < |g.eval 2|^2 := by exact_mod_cast hh
  rw [Int.isUnit_iff_abs_eq.mp hu] at hi
  have := abs_pos.mpr h1
  norm_num at hi; omega

lemma reduce_to_roots (p : ℕ) (hp : p.Prime)
    (hr : ∀ z : ℂ, ((stern p).map (Int.castRingHom ℂ)).IsRoot z → ‖1-z‖ < ‖2-z‖^2) :
    Irreducible (stern p) := by
  have hi : Irreducible ((stern p).eval 2) := by
    rw [at_two]; exact (Nat.prime_iff_prime_int.mp hp).irreducible
  refine ⟨fun h => hi.not_isUnit (h.map (evalRingHom 2)), ?_⟩
  intro a b h
  have hh := congrArg (eval 2) h
  rw [eval_mul] at hh
  have h1 := at_one p hp.pos
  rw [h,eval_mul] at h1
  rcases hi.isUnit_or_isUnit hh with ha|hb
  · left; apply unit_of_lemniscate _ ha (by intro e; simp [e] at h1)
    intro z hz; apply hr; rw [h,Polynomial.map_mul]; simp [IsRoot,show eval z (map _ a) = 0 from hz]
  · right; apply unit_of_lemniscate _ hb (by intro e; simp [e] at h1)
    intro z hz; apply hr; rw [h,Polynomial.map_mul]; simp [IsRoot,show eval z (map _ b) = 0 from hz]

abbrev V := ℂ × ℂ
abbrev M := (ℂ × ℂ) × (ℂ × ℂ)
def good (u : V) : Prop := 16 * Complex.normSq u.1 < 9 * Complex.normSq u.2
def act (m : M) (u : V) : V :=
  (m.1.1*u.1+m.1.2*u.2,m.2.1*u.1+m.2.2*u.2)
def nxt (z s : ℂ) (v : V) : V :=
  (z*v.1+s*(2-z)*v.2, -s*z*v.1+(2+z)*v.2)
def appendM (z s : ℂ) (m : M) : M :=
  let row (r : V) := (z*(r.1-s*r.2),r.1*s*(2-z)+r.2*(2+z))
  (row m.1,row m.2)
lemma act_append (z s : ℂ) (m : M) (u : V) :
    act (appendM z s m) u = act m (nxt z s u) := by
  apply Prod.ext <;> dsimp [act,appendM,nxt] <;> ring
def orbit (z : ℂ) : List Bool → V
  | [] => (z-1,z+1)
  | b::l => nxt z (if b then 1 else -1) (orbit z l)
def covers (z : ℂ) (m : M) : ℕ → Prop
  | 0 => ∀ u, good u → good (act m u)
  | n+1 => (∀ u, good u → good (act m u)) ∨
      (good (act m (z-1,z+1)) ∧ covers z (appendM z 1 m) n ∧ covers z (appendM z (-1) m) n)
lemma run_cover (z : ℂ) (m : M) (n : ℕ) (hc : covers z m n) (w : List Bool)
    (ih : ∀ u : List Bool, u.length ≤ w.length → good (orbit z u)) : good (act m (orbit z w)) := by
  induction n generalizing m w with
  | zero => exact hc _ (ih w le_rfl)
  | succ n hi =>
    rcases hc with h|⟨he,hp,hm⟩
    · exact h _ (ih w le_rfl)
    · cases w with
      | nil => exact he
      | cons b l =>
        cases b
        · rw [orbit,if_neg (by decide),← act_append]; apply hi _ hm
          intro u hu; exact ih _ (by simp; omega)
        · rw [orbit,if_pos rfl,← act_append]; apply hi _ hp
          intro u hu; exact ih _ (by simp; omega)

def eye : M := ((1,0),(0,1))
lemma act_eye (u : V) : act eye u = u := by simp [act,eye]
lemma runs (z : ℂ) (n : ℕ) (he : good (z-1,z+1))
    (hp : covers z (appendM z 1 eye) n) (hm : covers z (appendM z (-1) eye) n)
    (w : List Bool) : good (orbit z w) := by
  generalize hw : w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases w with
    | nil => exact he
    | cons b w =>
      have hh : ∀ u : List Bool, u.length ≤ w.length → good (orbit z u) := by
        intro u hu; exact ih u.length (by simp at hw; omega) u rfl
      cases b
      · simpa [orbit,act_append,act_eye] using run_cover z _ n hm w hh
      · simpa [orbit,act_append,act_eye] using run_cover z _ n hp w hh

noncomputable def ev (z : ℂ) (n : ℕ) := ((stern n).map (Int.castRingHom ℂ)).eval z
noncomputable def pair (z : ℂ) (n : ℕ) : V := (ev z (n+1)-ev z n,ev z (n+1)+ev z n)
lemma exists_word (z : ℂ) (n : ℕ) (hn : 0<n) : ∃ w : List Bool, ∃ c : ℂ, c ≠ 0 ∧
    (orbit z w).1 = c*(pair z n).1 ∧ (orbit z w).2 = c*(pair z n).2 := by
  have he (j : ℕ) : ev z (2*j) = z*ev z j := by simp [ev,twice]
  have ho (j : ℕ) : ev z (2*j+1) = ev z j + ev z (j+1) := by simp [ev,twice_add]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; refine ⟨[],1,one_ne_zero,?_,?_⟩ <;> norm_num [orbit,pair,ev,stern]
    let j := n / 2
    have hj : 0<j := by dsimp [j]; omega
    obtain ⟨w,c,hc,ha,hb⟩ := ih j (by dsimp [j]; omega) hj
    by_cases h : n = 2*j
    · rw [h]
      refine ⟨true::w,2*c,mul_ne_zero (by norm_num) hc,?_,?_⟩ <;>
        simp only [orbit,nxt,ite_true,ha,hb,pair,ho,he] <;> ring
    · have hn' : n = 2*j+1 := by dsimp [j] at *; omega
      rw [hn']
      refine ⟨false::w,2*c,mul_ne_zero (by norm_num) hc,?_,?_⟩ <;>
        simp only [orbit,nxt,Bool.false_eq_true,ite_false,ha,hb,pair,ho,
          show 2*j+1+1=2*(j+1) by omega,he] <;> ring

lemma exclude (z : ℂ) (n : ℕ) (hn : 0<n) (hr : ∀ w, good (orbit z w)) :
    ev z n ≠ 0 := by
  obtain ⟨w,c,_,ha,hb⟩ := exists_word z n hn
  intro h
  have hh := hr w
  simp only [good,ha,hb,pair,h,sub_zero,add_zero] at hh
  linarith [Complex.normSq_nonneg (c * ev z (n+1))]

def certVals (m : M) : ℝ × ℝ × ℝ × ℂ :=
  let C := 9*Complex.normSq m.2.2-16*Complex.normSq m.1.2
  let A := 9*Complex.normSq m.2.1-16*Complex.normSq m.1.1
  let B := 9*m.2.1*(star m.2.2)-16*m.1.1*(star m.1.2)
  (C,A,16*C+9*A,B)
def certOK (m : M) : Prop :=
  let (C,A,L,B) := certVals m
  0<C ∧ 0<16*C-9*A ∧ 0<L ∧ 576*Complex.normSq B < L^2

lemma matrix_good (m : M) (h : certOK m) : ∀ u, good u → good (act m u) := by
  intro u hu
  let C := (certVals m).1
  let A := (certVals m).2.1
  let L := (certVals m).2.2.1
  let B := (certVals m).2.2.2
  obtain ⟨hc,ha,hl,hs⟩ : 0<C ∧ 0<16*C-9*A ∧ 0<L ∧ 576*Complex.normSq B < L^2 := h
  have hL : L = 16*C+9*A := rfl
  rw [← Complex.sq_norm] at hs
  have hB : 24*‖B‖ < L := by nlinarith [norm_nonneg B]
  have hxy : 4*‖u.1‖ < 3*‖u.2‖ := by
    simp only [good, ← Complex.sq_norm] at hu
    nlinarith [norm_nonneg u.1,norm_nonneg u.2]
  have hv : 0 < ‖u.2‖ := by linarith [norm_nonneg u.1]
  have hh : 0 < 3*C*‖u.2‖ - (9/4:ℝ)*A*‖u.1‖ := by
    by_cases hA : A ≤ 0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hA (norm_nonneg u.1),mul_pos hc hv]
    · nlinarith [mul_pos (by linarith : 0<A) (by linarith : 0<3*‖u.2‖-4*‖u.1‖),
        mul_pos ha hv]
  have hquad : 0 < C*‖u.2‖^2+A*‖u.1‖^2-2*‖B‖*‖u.1‖*‖u.2‖ := by
    nlinarith [mul_pos (by linarith : 0<3*‖u.2‖-4*‖u.1‖) hh,
      mul_nonneg (sub_nonneg.mpr hB.le) (mul_nonneg (norm_nonneg u.1) (norm_nonneg u.2))]
  have hr := (abs_le.mp (Complex.abs_re_le_norm (B*u.1*star u.2))).1
  simp only [norm_mul,norm_star] at hr
  have he : 9*Complex.normSq (act m u).2-16*Complex.normSq (act m u).1 =
      C*Complex.normSq u.2+A*Complex.normSq u.1+2*(B*u.1*star u.2).re := by
    simp only [C,A,B,certVals,act,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im, Complex.star_def, Complex.conj_re,Complex.conj_im]
    norm_num; ring
  simp only [← Complex.sq_norm] at he
  unfold good; rw [← Complex.sq_norm,← Complex.sq_norm]; linarith

def addL {α : Type} (a : α → α → α) : List α → List α → List α
  | [],y => y
  | x,[] => x
  | x::xs,y::ys => a x y :: addL a xs ys
def mulL {α : Type} (a m : α → α → α) (z : α) : List α → List α → List α
  | [],_ => []
  | x::xs,ys => addL a (ys.map (m x)) (z::mulL a m z xs ys)
def valL {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | x::xs => f x + t * valL f t xs
lemma val_addL {α : Type} (f : α → ℝ) (t : ℝ) (a : α → α → α)
    (ha : ∀ x y, f (a x y) = f x + f y) (x y : List α) :
    valL f t (addL a x y) = valL f t x + valL f t y := by
  induction x generalizing y with
  | nil => simp [addL,valL]
  | cons h x ih => cases y <;> simp [addL,valL,ha,ih] <;> ring
lemma val_smulL {α : Type} (f : α → ℝ) (t : ℝ) (m : α → α) (k : ℝ)
    (hm : ∀ x, f (m x) = k*f x) (l : List α) :
    valL f t (l.map m) = k * valL f t l := by
  induction l <;> simp_all [valL] <;> ring
lemma val_mulL {α : Type} (f : α → ℝ) (t : ℝ) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) = f x + f y) (hm : ∀ x y, f (m x y) = f x * f y)
    (hz : f z = 0) (x y : List α) :
    valL f t (mulL a m z x y) = valL f t x * valL f t y := by
  induction x with
  | nil => simp [mulL,valL]
  | cons h x ih =>
    rw [mulL,val_addL f t a ha,val_smulL f t _ (f h) (hm h)]
    simp only [valL,hz,zero_add,ih];ring

def hor {α : Type} (f : α → ℤ) (b : ℤ) : List α → ℤ
  | [] => 0
  | x :: xs => f x + b * hor f b xs

lemma hor_add {α : Type} (f : α → ℤ) (t : ℤ) (a : α → α → α)
    (ha : ∀ x y, f (a x y) = f x + f y) (x y : List α) :
    hor f t (addL a x y) = hor f t x + hor f t y := by
  induction x generalizing y with
  | nil => simp [addL,hor]
  | cons h x ih => cases y <;> simp [addL,hor,ha,ih] <;> ring

lemma hor_map {α : Type} (f : α → ℤ) (t : ℤ) (m : α → α) (k : ℤ)
    (hm : ∀ x, f (m x) = k * f x) (l : List α) :
    hor f t (l.map m) = k * hor f t l := by
  induction l <;> simp_all [hor] <;> ring

lemma hor_mul {α : Type} (f : α → ℤ) (t : ℤ) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) = f x + f y) (hm : ∀ x y, f (m x y) = f x * f y)
    (hz : f z = 0) (x y : List α) :
    hor f t (mulL a m z x y) = hor f t x * hor f t y := by
  induction x with
  | nil => simp [mulL,hor]
  | cons h x ih =>
    rw [mulL,hor_add f t a ha,hor_map f t _ (f h) (hm h)]
    simp only [hor,hz,zero_add,ih];ring

lemma hor_add_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (a : α → α → α)
    (ha : ∀ x y, f (a x y) ≤ f x + f y) (x y : List α) :
    hor f t (addL a x y) ≤ hor f t x + hor f t y := by
  induction x generalizing y with
  | nil => simp [addL,hor]
  | cons h x ih =>
    cases y with
    | nil => simp [addL,hor]
    | cons k y =>
      simp only [addL,hor]
      linarith [ha h k,mul_le_mul_of_nonneg_left (ih y) ht]

lemma hor_map_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (m : α → α) (k : ℤ)
    (hm : ∀ x, f (m x) ≤ k * f x) (l : List α) :
    hor f t (l.map m) ≤ k * hor f t l := by
  induction l with
  | nil => simp [hor]
  | cons x l ih => simp only [List.map_cons,hor]; nlinarith [hm x,mul_le_mul_of_nonneg_left ih ht]

lemma hor_mul_le {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0 ≤ t) (a m : α → α → α) (z : α)
    (ha : ∀ x y, f (a x y) ≤ f x + f y) (hm : ∀ x y, f (m x y) ≤ f x * f y)
    (hz : f z = 0) (x y : List α) :
    hor f t (mulL a m z x y) ≤ hor f t x * hor f t y := by
  induction x with
  | nil => simp [mulL,hor]
  | cons h x ih =>
    apply le_trans (hor_add_le f ht a ha _ _)
    have hh := hor_map_le f ht _ (f h) (hm h) y
    simp only [hor,hz,zero_add]
    nlinarith [mul_le_mul_of_nonneg_left ih ht]

abbrev Grid := List (List ℤ)
def rawAdd : Grid → Grid → Grid := addL (addL (·+·))
def rawMul : Grid → Grid → Grid := mulL (addL (·+·)) (mulL (·+·) (·*·) 0) []
def rawSc (k : ℤ) (p : Grid) := p.map (fun l => l.map (k*·))
def enc (b t : ℤ) (p : Grid) := hor (hor id t) b p
def mag (t : ℤ) (p : Grid) := hor (hor (fun i : ℤ => |i|) t) 1 p

lemma enc_add (b t : ℤ) (x y : Grid) : enc b t (rawAdd x y) = enc b t x + enc b t y :=
  hor_add _ _ _ (hor_add _ _ _ (fun _ _ => rfl)) _ _
lemma enc_mul (b t : ℤ) (x y : Grid) : enc b t (rawMul x y) = enc b t x * enc b t y :=
  hor_mul (hor id t) b _ _ [] (hor_add id t _ (fun _ _ => rfl))
    (hor_mul id t (·+·) (·*·) 0 (fun _ _ => rfl) (fun _ _ => rfl) rfl) rfl x y
lemma enc_sc (b t k : ℤ) (x : Grid) : enc b t (rawSc k x) = k * enc b t x :=
  hor_map (hor id t) b _ k (hor_map id t _ k (fun _ => rfl)) x
lemma mag_add {t : ℤ} (ht : 0≤t) (x y : Grid) : mag t (rawAdd x y) ≤ mag t x + mag t y :=
  hor_add_le _ (by decide : (0:ℤ)≤1) _ (hor_add_le _ ht _ abs_add_le) _ _
lemma mag_mul {t : ℤ} (ht : 0≤t) (x y : Grid) : mag t (rawMul x y) ≤ mag t x * mag t y :=
  hor_mul_le _ (by decide : (0:ℤ)≤1) _ _ _ (hor_add_le _ ht _ abs_add_le)
    (hor_mul_le _ ht _ _ _ abs_add_le (fun _ _ => le_of_eq (abs_mul ..)) (by simp)) rfl _ _
lemma mag_sc {t : ℤ} (ht : 0≤t) (k : ℤ) (x : Grid) : mag t (rawSc k x) ≤ |k| * mag t x :=
  hor_map_le _ (by decide : (0:ℤ)≤1) _ _ (hor_map_le _ ht _ _ (fun _ => le_of_eq (abs_mul ..))) _

lemma hor_nn {α : Type} (f : α → ℤ) {t : ℤ} (ht : 0≤t) (hf : ∀ a, 0≤f a) (l : List α) :
    0 ≤ hor f t l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg (hf a) (mul_nonneg ht ih)
lemma mag_nn {t : ℤ} (ht : 0≤t) (l : Grid) : 0 ≤ mag t l :=
  hor_nn _ (by decide) (hor_nn _ ht abs_nonneg) l

lemma term_le_hor {α : Type} (f : α → ℤ) (hf : ∀ a, 0≤f a) (l : List α) :
    ∀ a ∈ l, f a ≤ hor f 1 l := by
  induction l with
  | nil => simp
  | cons h l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp only [hor,one_mul];linarith [hor_nn f (by decide : (0:ℤ)≤1) hf l]
    · simp only [hor,one_mul];linarith [ih _ ha,hf h]
lemma abs_hor_le {b : ℤ} (hb : 0≤b) (r : List ℤ) :
    |hor id b r| ≤ hor (fun i : ℤ => |i|) b r := by
  induction r with
  | nil => simp [hor]
  | cons a r ih =>
    simp only [hor,id_eq]
    calc
      _ ≤ |a| + |b * hor id b r| := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hb];gcongr

def radix : ℤ := 2^336
def block : ℤ := radix^36
lemma radix_pos : 0 < radix := by unfold radix; positivity
lemma block_pos : 0 < block := by exact pow_pos radix_pos _
structure P where
  code : ℤ
  mass : ℤ
  weighted : ℤ
  origin : ℤ
  raw : Grid
  code_ok : code = enc block radix raw
  mass_ok : mag 1 raw ≤ mass
  weighted_ok : mag radix raw ≤ weighted
  origin_ok : origin = enc 0 0 raw

def makeP (g : Grid) : P := ⟨enc block radix g, mag 1 g, mag radix g, enc 0 0 g,
  g, rfl, le_rfl, le_rfl, rfl⟩
def pa (x y : P) : P := ⟨x.code+y.code,x.mass+y.mass,x.weighted+y.weighted,
  x.origin+y.origin,rawAdd x.raw y.raw,by rw [x.code_ok,y.code_ok,enc_add],
  (mag_add (by decide) ..).trans (add_le_add x.mass_ok y.mass_ok),
  (mag_add radix_pos.le ..).trans (add_le_add x.weighted_ok y.weighted_ok),
  by rw [x.origin_ok,y.origin_ok,enc_add]⟩
def pm (x y : P) : P := ⟨x.code*y.code,x.mass*y.mass,x.weighted*y.weighted,
  x.origin*y.origin,rawMul x.raw y.raw,by rw [x.code_ok,y.code_ok,enc_mul],
  (mag_mul (by decide) ..).trans (mul_le_mul x.mass_ok y.mass_ok (mag_nn (by decide) _) ((mag_nn (by decide) _).trans x.mass_ok)),
  (mag_mul radix_pos.le ..).trans (mul_le_mul x.weighted_ok y.weighted_ok
    (mag_nn radix_pos.le _) ((mag_nn radix_pos.le _).trans x.weighted_ok)),
  by rw [x.origin_ok,y.origin_ok,enc_mul]⟩
def ps (k : ℤ) (x : P) : P := ⟨k*x.code,|k| * x.mass,|k| * x.weighted,k*x.origin,
  rawSc k x.raw,by rw [x.code_ok,enc_sc],
  (mag_sc (by decide) ..).trans (mul_le_mul_of_nonneg_left x.mass_ok (abs_nonneg k)),
  (mag_sc radix_pos.le ..).trans (mul_le_mul_of_nonneg_left x.weighted_ok (abs_nonneg k)),
  by rw [x.origin_ok,enc_sc]⟩
def pd (a b : P) := pa a (ps (-1) b)
def maskBits : ℕ → ℕ
  | 0 => 2^335
  | n+1 => maskBits n ||| (maskBits n <<< (2^n*336))
def clearBits (n : ℕ) : Prop := ∀ j : ℕ, n.testBit (j*336+335)=false

lemma mask_hits (n j : ℕ) (hj : j<2^n) : (maskBits n).testBit (j*336+335)=true := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    subst j; simp [maskBits,Nat.testBit_two_pow]
  | succ n ih =>
    rw [maskBits,Nat.testBit_or]
    by_cases h : j<2^n
    · simp [ih _ h]
    · have eq : j*336+335-2^n*336 = (j-2^n)*336+335 := by omega
      have hlow : 2^n*336 ≤ j*336+335 := by omega
      have hj' : j-2^n<2^n := by rw [pow_succ] at hj; omega
      simp [Nat.testBit_shiftLeft,hlow,eq,ih _ hj']

lemma mask_clear (z : ℕ) (hz : z<2^(2048*336)) (hm : z &&& maskBits 11 = 0) : clearBits z := by
  intro j
  by_cases hj : j < 2^11
  · have h := congrArg (fun n : ℕ => n.testBit (j*336+335)) hm
    simpa [Nat.testBit_and,mask_hits 11 j hj] using h
  · have hj' : 2048 ≤ j := by exact Nat.le_of_not_gt hj
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_of_le (by decide) (by omega)))

lemma clear_mod (z n : ℕ) (h : clearBits z) : clearBits (z % 2^(n*336)) := by
  intro j; simp [Nat.testBit_mod_two_pow,h j]
lemma clear_div (z n : ℕ) (h : clearBits z) : clearBits (z / 2^(n*336)) := by
  intro j; rw [Nat.testBit_div_two_pow]
  convert h (j+n) using 2 <;> omega
lemma clear_half (z n : ℕ) (h : clearBits z) : 2*(z % 2^((n+1)*336)) < 2^((n+1)*336) := by
  have e : (n+1)*336 = n*336+335+1 := by omega
  rw [e,pow_succ]
  have hp := Nat.two_pow_pos (n*336+335)
  by_contra! bad
  have bad' : 2^(n*336+335) ≤ z % (2^(n*336+335)*2) := by omega
  have upper := Nat.mod_lt z (show 0<2^(n*336+335)*2 by omega)
  rw [← pow_succ] at bad' upper
  have hit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt bad' upper
  simp [Nat.testBit_mod_two_pow,h n] at hit

def clearInt (z : ℤ) : Prop := ∃ n : ℕ, z = n ∧ clearBits n
lemma clear_extract (n : ℕ) (z : ℤ) (h : clearInt z) :
    let b : ℤ := 2^((n+1)*336)
    2*(z%b)<b ∧ clearInt (z%b) ∧ clearInt (z/b) := by
  obtain ⟨x,rfl,hx⟩ := h
  dsimp only
  have e : (2:ℤ)^((n+1)*336) = ((2^((n+1)*336) : ℕ) : ℤ) := by push_cast; rfl
  rw [e,← Int.natCast_emod,← Int.natCast_ediv]
  exact ⟨by exact_mod_cast clear_half x n hx,⟨_,rfl,clear_mod x (n+1) hx⟩,⟨_,rfl,clear_div x (n+1) hx⟩⟩

lemma signed_digits {α : Type} (f : α → ℤ) (b : ℤ) (hb : 0<b)
    (split : ∀ z, clearInt z → 2*(z%b)<b ∧ clearInt (z%b) ∧ clearInt (z/b))
    (l : List α) (hsmall : ∀ a ∈ l, 2*|f a| < b) (h : clearInt (hor f b l)) :
    ∀ a ∈ l, clearInt (f a) ∧ 0 ≤ f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let z := hor f b (a::l)
    have he : z = f a + b * hor f b l := rfl
    obtain ⟨hs,hm,hd⟩ := split z h
    have hmod : z % b = (f a) % b := by rw [he,Int.add_mul_emod_self_left]
    have ha := hsmall a (by simp)
    have hab := abs_le.mp (show |f a| ≤ |f a| from le_rfl)
    have lo : 0≤f a := by
      by_contra! hn
      have eq : z % b = f a+b := by
        rw [hmod,← Int.add_emod_right (f a) b]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [eq] at hs; omega
    have hi : f a<b := by omega
    have e := hmod.trans (Int.emod_eq_of_lt lo hi)
    have hdiv : z/b=hor f b l := by
      rw [he,Int.add_mul_ediv_left _ _ (ne_of_gt hb), Int.ediv_eq_zero_of_lt lo hi,zero_add]
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨e ▸ hm,lo⟩
    · exact ih (fun w hw => hsmall w (by simp [hw])) (hdiv ▸ hd) v hv
def positiveP (p : P) : Bool :=
  decide (0 < p.origin ∧ 2*p.mass < radix ∧ 2*p.weighted < block ∧ 0 ≤ p.code ∧
    p.code.toNat < 2^(2048*336) ∧ (p.code.toNat &&& maskBits 11) = 0)
lemma all_nonneg (p : P) (h : positiveP p = true) :
    0 < enc 0 0 p.raw ∧ ∀ r ∈ p.raw, ∀ k ∈ r, 0≤k := by
  simp only [positiveP,decide_eq_true_eq] at h
  refine ⟨p.origin_ok ▸ h.1,?_⟩
  have clear : clearInt (enc block radix p.raw) := ⟨p.code.toNat,
    p.code_ok.symm.trans (Int.toNat_of_nonneg h.2.2.2.1).symm,mask_clear _ h.2.2.2.2.1 h.2.2.2.2.2⟩
  intro r hr k hk
  have coeffSmall (u : List ℤ) (hu : u ∈ p.raw) (a : ℤ) (ha : a∈u) : 2*|a| < radix := by
    have small := term_le_hor (fun j : ℤ => |j|) abs_nonneg u a ha
    have sum := term_le_hor (hor (fun j : ℤ => |j|) 1) (hor_nn _ (by decide) abs_nonneg) p.raw u hu
    change _ ≤ mag 1 p.raw at sum
    linarith [p.mass_ok,h.2.1]
  have rowSmall (u : List ℤ) (hu : u ∈ p.raw) : 2 * |hor id radix u| < block := by
    have small := abs_hor_le radix_pos.le u
    have sum := term_le_hor (hor (fun j : ℤ => |j|) radix) (hor_nn _ radix_pos.le abs_nonneg) p.raw u hu
    change _ ≤ mag radix p.raw at sum
    linarith [p.weighted_ok,h.2.2.1]
  have hblock : block = (2:ℤ)^((35+1)*336) := by unfold block radix; rw [← pow_mul]
  have H := signed_digits (hor id radix) block block_pos (by rw [hblock]; exact clear_extract 35)
    p.raw rowSmall clear r hr
  exact (signed_digits id radix radix_pos (clear_extract 0) r (coeffSmall r hr) H.1 k hk).2

def pv (t u : ℝ) (p : P) := valL (valL (fun i : ℤ => (i:ℝ)) u) t p.raw
lemma pv_add (t u : ℝ) (a b : P) : pv t u (pa a b) = pv t u a + pv t u b :=
  val_addL _ _ _ (val_addL _ _ _ (fun _ _ => Int.cast_add ..)) a.raw b.raw
lemma pv_mul (t u : ℝ) (a b : P) : pv t u (pm a b) = pv t u a * pv t u b :=
  val_mulL _ _ _ _ _ (val_addL _ _ _ (fun _ _ => Int.cast_add ..))
    (val_mulL _ _ _ _ _ (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) (by simp)) rfl a.raw b.raw
lemma pv_sc (t u : ℝ) (k : ℤ) (a : P) : pv t u (ps k a) = (k:ℝ) * pv t u a :=
  val_smulL _ _ _ _ (val_smulL _ _ _ _ (fun _ => Int.cast_mul ..)) a.raw
lemma pv_sub (t u : ℝ) (a b : P) : pv t u (pd a b) = pv t u a - pv t u b := by
  simp [pd,pv_add,pv_sc];ring
lemma val_nonneg {α : Type} (f : α → ℝ) (t : ℝ) (ht : 0≤t) (l : List α)
    (h : ∀ k ∈ l, 0 ≤ f k) : 0 ≤ valL f t l := by
  induction l with
  | nil => simp [valL]
  | cons a s ih =>
    exact add_nonneg (h _ (by simp)) (mul_nonneg ht (ih (fun k hk => h k (by simp [hk]))))
lemma posP_sound (p : P) (h : positiveP p) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < pv t u p := by
  obtain ⟨hc,ha⟩ := all_nonneg p h
  unfold pv
  generalize p.raw = l at hc ha ⊢
  cases l with
  | nil => simp [enc,hor] at hc
  | cons r rs =>
    cases r with
    | nil => simp [enc,hor] at hc
    | cons k ks =>
      simp [enc,hor] at hc
      have hn (r : List ℤ) (hr : ∀ k ∈ r, (0:ℤ) ≤ k) : 0 ≤ valL (fun i : ℤ => (i:ℝ)) u r :=
        val_nonneg _ _ hu _ (fun k hk => by exact_mod_cast hr k hk)
      have htail := val_nonneg (valL (fun i : ℤ => (i:ℝ)) u) t ht rs
        (fun r hr => hn r (ha r (by simp [hr])))
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by change 0 < (k:ℝ); exact_mod_cast hc)
        (mul_nonneg hu (hn _ (fun j hj => ha (k :: ks) (by simp) j (by simp [hj]))))) (mul_nonneg ht htail)

abbrev CP := P × P
def cplus (a b : CP) : CP := (pa a.1 b.1, pa a.2 b.2)
def cminus (a b : CP) : CP := (pd a.1 b.1, pd a.2 b.2)
def cmul (a b : CP) : CP := (pd (pm a.1 b.1) (pm a.2 b.2),pa (pm a.1 b.2) (pm a.2 b.1))
def cs (k : ℤ) (a : CP) : CP := (ps k a.1,ps k a.2)
def cc (a : CP) : CP := (a.1,ps (-1) a.2)
def cn (a : CP) : P := pa (pm a.1 a.1) (pm a.2 a.2)
def cv (t u : ℝ) (a : CP) : ℂ := ⟨pv t u a.1,pv t u a.2⟩
lemma cv_add (t u : ℝ) (a b : CP) : cv t u (cplus a b) = cv t u a + cv t u b := by
  apply Complex.ext <;> simp [cv,cplus,pv_add]
lemma cv_sub (t u : ℝ) (a b : CP) : cv t u (cminus a b) = cv t u a - cv t u b := by
  apply Complex.ext <;> simp [cv,cminus,pv_sub]
lemma cv_mul (t u : ℝ) (a b : CP) : cv t u (cmul a b) = cv t u a * cv t u b := by
  apply Complex.ext <;> simp [cv,cmul,pv_add,pv_sub,pv_mul,Complex.mul_re,Complex.mul_im]
lemma cv_sc (t u : ℝ) (k : ℤ) (a : CP) : cv t u (cs k a) = (k:ℂ)*cv t u a := by
  apply Complex.ext <;> simp [cv,cs,pv_sc,Complex.mul_re,Complex.mul_im]
lemma cv_conj (t u : ℝ) (a : CP) : cv t u (cc a) = star (cv t u a) := by
  apply Complex.ext <;> simp [cv,cc,pv_sc,Complex.star_def]
lemma cv_norm (t u : ℝ) (a : CP) : pv t u (cn a) = Complex.normSq (cv t u a) := by
  simp [cn,cv,pv_add,pv_mul,Complex.normSq_apply]
abbrev MP := (CP × CP) × (CP × CP)
def cmv (x y : ℝ) (m : MP) : M := ((cv x y m.1.1,cv x y m.1.2),(cv x y m.2.1,cv x y m.2.2))
def testM (m : MP) : Bool :=
  let C := pd (ps 9 (cn m.2.2)) (ps 16 (cn m.1.2))
  let A := pd (ps 9 (cn m.2.1)) (ps 16 (cn m.1.1))
  let L := pa (ps 16 C) (ps 9 A)
  let B := cminus (cs 9 (cmul m.2.1 (cc m.2.2))) (cs 16 (cmul m.1.1 (cc m.1.2)))
  positiveP C && positiveP (pd (ps 16 C) (ps 9 A)) && positiveP L &&
    positiveP (pd (pm L L) (ps 576 (cn B)))
lemma testM_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (m : MP) (h : testM m) : certOK (cmv x y m) := by
  simp only [testM,Bool.and_eq_true] at h
  have H := posP_sound _ h.2 x y hx hy
  have I := posP_sound _ h.1.2 x y hx hy
  have J := posP_sound _ h.1.1.2 x y hx hy
  have K := posP_sound _ h.1.1.1 x y hx hy
  simp only [pv_sub,pv_mul,pv_sc,cv_norm,cv_sub,cv_sc,cv_mul,cv_conj,pv_add] at *
  change _ ∧ _ ∧ _ ∧ _ 
  dsimp [certOK,certVals,cmv]
  norm_num at H I J K ⊢
  exact ⟨K,J,I,by simpa only [mul_assoc,pow_two] using H⟩
def sm (c : ℂ) (m : M) : M := ((c*m.1.1,c*m.1.2),(c*m.2.1,c*m.2.2))
def sv (c : ℂ) (v : V) : V := (c*v.1,c*v.2)
lemma sm_act (c : ℂ) (m : M) (v : V) : act (sm c m) v = sv c (act m v) := by
  apply Prod.ext <;> simp [act,sm,sv] <;> ring
lemma good_scale (c : ℂ) (hc : c≠0) (v : V) : good (sv c v) ↔ good v := by
  simp only [good,sv,Complex.normSq_mul]
  rw [show 16*(Complex.normSq c*Complex.normSq v.1)=Complex.normSq c*(16*Complex.normSq v.1) by ring,
      show 9*(Complex.normSq c*Complex.normSq v.2)=Complex.normSq c*(9*Complex.normSq v.2) by ring]
  exact mul_lt_mul_iff_right₀ (Complex.normSq_pos.mpr hc)
lemma append_sm (z s c : ℂ) (m : M) : appendM z s (sm c m) = sm c (appendM z s m) := by
  apply Prod.ext <;> apply Prod.ext <;> dsimp [appendM,sm] <;> ring
lemma cover_sm (z c : ℂ) (hc : c ≠ 0) (m : M) (n : ℕ) :
    covers z (sm c m) n ↔ covers z m n := by
  induction n generalizing m with
  | zero => simp only [covers,sm_act,good_scale c hc]
  | succ n ih => simp only [covers,sm_act,good_scale c hc,append_sm,ih]

def packM (z d : CP) (s : ℤ) (m : MP) : MP :=
  let row (r : CP × CP) :=
    let a := cmul z (cminus r.1 (cs s r.2))
    (a,cminus (cs 2 (cmul d (cplus (cs s r.1) r.2))) (cs s a))
  (row m.1,row m.2)
lemma packM_ok (x y : ℝ) (z d : CP) (s : ℤ) (h : s=1 ∨ s= -1) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) :
    cmv x y (packM z d s m) = sm (cv x y d) (appendM t s (cmv x y m)) := by
  rcases h with rfl|rfl <;> apply Prod.ext <;> apply Prod.ext <;>
    simp [cmv,packM,sm,appendM,cv_add,cv_sub,cv_sc,cv_mul,ht] <;> ring
def baseP (z d : CP) (m : MP) : P :=
  let v := cminus z d
  let w := cplus z d
  let dot (r : CP × CP) := cplus (cmul r.1 v) (cmul r.2 w)
  pd (ps 9 (cn (dot m.2))) (ps 16 (cn (dot m.1)))
lemma baseP_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (z d : CP) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) (hd : cv x y d ≠ 0) (h : positiveP (baseP z d m)) :
    good (act (cmv x y m) (t-1,t+1)) := by
  have H := posP_sound _ h x y hx hy
  simp only [baseP,pv_sub,pv_sc,cv_norm,cv_add,cv_sub,cv_mul,ht] at H
  apply (good_scale _ hd _).mp
  dsimp [good,act,cmv,sv]
  norm_num at H
  convert! H using 1 <;> congr 3 <;> ring
inductive W where
  | leaf
  | fork (l r : W)
def wt : W → ℕ
  | .leaf => 0
  | .fork l r => max (wt l) (wt r) + 1
def testW (z d : CP) (m : MP) : W → Bool
  | .leaf => testM m
  | .fork l r => positiveP (baseP z d m) && testW z d (packM z d 1 m) l &&
      testW z d (packM z d (-1) m) r
lemma testW_ok (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (z d : CP) (m : MP) (t : ℂ)
    (ht : cv x y z=cv x y d*t) (hd : cv x y d ≠ 0) (w : W) (n : ℕ) (hn : wt w ≤ n)
    (h : testW z d m w) : covers t (cmv x y m) n := by
  induction w generalizing m n with
  | leaf =>
    have H := matrix_good _ (testM_ok x y hx hy _ h)
    cases n with
    | zero => exact H
    | succ n => exact Or.inl H
  | fork l r il ir =>
    cases n with
    | zero => simp [wt] at hn
    | succ n =>
      simp only [testW,Bool.and_eq_true] at h
      have H := il _ n (by simp [wt] at hn; omega) h.1.2
      have J := ir _ n (by simp [wt] at hn; omega) h.2
      rw [packM_ok _ _ _ _ _ (Or.inl rfl) _ _ ht] at H
      rw [packM_ok _ _ _ _ _ (Or.inr rfl) _ _ ht] at J
      push_cast at H J
      exact Or.inr ⟨baseP_ok _ _ hx hy _ _ _ _ ht hd h.1.1,
        (cover_sm _ _ hd _ _).mp H, (cover_sm _ _ hd _ _).mp J⟩
def flipW : W → W
  | .leaf => .leaf
  | .fork l r => .fork (flipW r) (flipW l)
lemma wt_flip (w : W) : wt (flipW w) = wt w := by
  induction w <;> simp_all [wt,flipW,max_comm]
def eP : MP := (((makeP [[1]],makeP []),(makeP [],makeP [])),((makeP [],makeP []),(makeP [[1]],makeP [])))
lemma eP_eval (x y : ℝ) : cmv x y eP = eye := by
  simp [cmv,eP,cv,pv,makeP,valL,eye,Complex.ext_iff]
def numP (a b c d : ℤ) : CP := (makeP [[a,a],[b,b]],makeP [[c,d],[c,d]])
def denP (q : ℤ) : CP := (makeP [[q,q],[q,q]],makeP [])
def outsideP (z d : CP) := pd (pm (cn (cminus z (cs 2 d))) (cn (cminus z (cs 2 d))))
  (pm (cn d) (cn (cminus z d)))
def insideP (z d : CP) (w : W) := positiveP (baseP z d eP) &&
  testW z d (packM z d 1 eP) w && testW z d (packM z d (-1) eP) (flipW w)
def tile (a b c d q : ℤ) (v : Option W) : Bool :=
  match v with
  | none => positiveP (outsideP (numP a b c d) (denP q))
  | some w => insideP (numP a b c d) (denP q) w
lemma tile_ok (a b c d q : ℤ) (hq : 0<q) (v : Option W) (h : tile a b c d q v)
    (z : ℂ) (h1 : a ≤ q*z.re) (h2 : q*z.re < b) (h3 : c ≤ q*z.im) (h4 : q*z.im < d)
    (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
  let x := (q*z.re-a)/(b-q*z.re)
  let y := (q*z.im-c)/(d-q*z.im)
  have hx : 0≤x := div_nonneg (by linarith) (by linarith)
  have hy : 0≤y := div_nonneg (by linarith) (by linarith)
  let D := denP q
  let N := numP a b c d
  have hx' : (b-q*z.re)*x = q*z.re-a := by
    dsimp [x];field_simp [sub_ne_zero.mpr h2.ne']
  have hy' : (d-q*z.im)*y = q*z.im-c := by
    dsimp [y];field_simp [sub_ne_zero.mpr h4.ne']
  have ht : cv x y N = cv x y D*z := by
    apply Complex.ext <;> simp [N,D,cv,numP,denP,pv,makeP,valL,Complex.mul_re,Complex.mul_im]
    · linear_combination (1+y)*hx'
    · linear_combination (1+x)*hy'
  have hd : cv x y D ≠ 0 := by
    intro e
    have h := congrArg Complex.re e
    simp [D,denP,cv,pv,makeP,valL] at h
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    nlinarith [mul_nonneg hx (mul_nonneg hq'.le hy), mul_nonneg hq'.le hx,
      mul_nonneg hq'.le hy]
  cases v with
  | none =>
    have H := posP_sound _ h x y hx hy
    change 0 < pv x y (outsideP N D) at H
    simp only [outsideP,pv_sub,pv_mul,cv_norm,cv_sub,cv_sc,ht] at H
    have h2' : cv x y D*z-(2:ℤ)*cv x y D = -cv x y D*(2-z) := by push_cast;ring
    have h1' : cv x y D*z-cv x y D = -cv x y D*(1-z) := by ring
    rw [h2',h1'] at H
    simp only [Complex.normSq_mul,Complex.normSq_neg,← Complex.sq_norm] at H
    simp only [norm_mul,norm_neg] at H
    have hk : (‖2-z‖^2)^2 ≤ ‖1-z‖^2 := (sq_le_sq₀ (sq_nonneg _) (norm_nonneg _)).mpr hz
    nlinarith [mul_nonneg (sq_nonneg (‖cv x y D‖^2)) (sub_nonneg.mpr hk)]
  | some w =>
    change insideP N D w = true at h
    simp only [insideP,Bool.and_eq_true] at h
    have he := baseP_ok x y hx hy N D eP z ht hd h.1.1
    rw [eP_eval,act_eye] at he
    apply runs _ (wt w) he
    · have H := testW_ok x y hx hy N D _ z ht hd w _ le_rfl h.1.2
      rw [packM_ok _ _ _ _ _ (Or.inl rfl) _ _ ht,eP_eval] at H
      push_cast at H
      exact (cover_sm _ _ hd _ _).mp H
    · have H := testW_ok x y hx hy N D _ z ht hd (flipW w) (wt w) (by rw [wt_flip]) h.2
      rw [packM_ok _ _ _ _ _ (Or.inr rfl) _ _ ht,eP_eval] at H
      push_cast at H
      exact (cover_sm _ _ hd _ _).mp H
def RegionCert := ∀ z : ℂ, 0 ≤ (1:ℝ)*z.re → (1:ℝ)*z.re < 4 → 0 ≤ (1:ℝ)*z.im → (1:ℝ)*z.im < 2 → ‖2-z‖^2 ≤ ‖1-z‖ → ∀ w, good (orbit z w)
lemma on_top (region : RegionCert) (z : ℂ) (hi : 0 ≤ z.im) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
  have h : ‖1-z‖ ≤ 1+‖2-z‖ := by
    have e : (1:ℂ)-z = (-1)+(2-z) := by ring
    conv_lhs => rw [e]
    simpa using norm_add_le (-1:ℂ) (2-z)
  have hlt : ‖2-z‖ < 2 := by nlinarith [norm_nonneg (2-z),sq_nonneg (‖2-z‖-2)]
  have ha := Complex.abs_re_le_norm (2-z)
  have hb := Complex.abs_im_le_norm (2-z)
  norm_num at ha hb
  have h1 := abs_le.mp (le_trans ha hlt.le)
  have h2 := lt_of_le_of_lt ha hlt
  have h3 := lt_of_le_of_lt hb hlt
  rw [abs_lt] at h2
  apply region z (by linarith) (by linarith) (by linarith) (by simpa [abs_of_nonneg hi] using h3) hz
lemma eval_star (f : ℤ[X]) (z : ℂ) :
    (f.map (Int.castRingHom ℂ)).eval (star z) = star ((f.map (Int.castRingHom ℂ)).eval z) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,eval_add,eval_add,star_add,hp,hq]
  | monomial n a => simp [Polynomial.eval_monomial]

lemma finish_from_region (region : RegionCert) : ∀ p : ℕ, p.Prime → Irreducible (OMA.S_oeis_a186891.stern p) := by
  intro p hp
  apply reduce_to_roots p hp
  intro z hz
  by_contra! he
  by_cases hi : 0≤z.im
  · exact (exclude z p hp.pos (on_top region z hi he)) hz
  · have hi' : 0 ≤ (star z).im := by simp [Complex.star_def]; linarith
    have hstar (r : ℝ) : ‖(r:ℂ)-star z‖ = ‖(r:ℂ)-z‖ := by
      calc
        _ = ‖star ((r:ℂ)-z)‖ := by rw [star_sub];simp
        _ = _ := norm_star _
    have he' : ‖2-star z‖^2 ≤ ‖1-star z‖ := by
      simpa using (show ‖((2:ℝ):ℂ)-star z‖^2 ≤ ‖((1:ℝ):ℂ)-star z‖ by
        rw [hstar,hstar];simpa using he)
    apply exclude (star z) p hp.pos (on_top region _ hi' he')
    change ((OMA.S_oeis_a186891.stern p).map _).eval (star z) = 0
    rw [eval_star,show ((OMA.S_oeis_a186891.stern p).map _).eval z = 0 from hz,star_zero]

def finiteCertificate : Prop :=
  tile 0 4 0 2 4 none = true ∧
  tile 16 20 0 2 16 none = true ∧
  tile 20 24 0 2 16 (some .leaf) = true ∧
  tile 16 20 2 4 16 none = true ∧
  tile 20 24 2 4 16 (some .leaf) = true ∧
  tile 12 16 0 2 8 (some .leaf) = true ∧
  tile 16 20 4 6 16 none = true ∧
  tile 40 44 8 10 32 none = true ∧
  tile 44 48 8 10 32 (some .leaf) = true ∧
  tile 80 84 20 22 64 none = true ∧
  tile 84 88 20 22 64 (some (.fork (.fork .leaf .leaf) .leaf)) = true ∧
  tile 80 84 22 24 64 none = true ∧
  tile 84 88 22 24 64 none = true ∧
  tile 44 48 10 12 32 (some .leaf) = true ∧
  tile 16 20 6 8 16 none = true ∧
  tile 40 44 12 14 32 none = true ∧
  tile 44 48 12 14 32 (some (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 14 16 32 none = true ∧
  tile 44 48 14 16 32 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 12 16 2 4 8 (some .leaf) = true ∧
  tile 0 4 2 4 4 none = true ∧
  tile 16 20 8 10 16 none = true ∧
  tile 40 44 16 18 32 none = true ∧
  tile 44 48 16 18 32 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 18 20 32 none = true ∧
  tile 44 48 18 20 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 10 12 16 none = true ∧
  tile 40 44 20 22 32 none = true ∧
  tile 44 48 20 22 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 22 24 32 none = true ∧
  tile 44 48 22 24 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 12 16 4 6 8 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 12 14 16 none = true ∧
  tile 40 44 24 26 32 none = true ∧
  tile 44 48 24 26 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 40 44 26 28 32 none = true ∧
  tile 44 48 26 28 32 (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 16 20 14 16 16 none = true ∧
  tile 20 24 14 16 16 none = true ∧
  tile 12 16 6 8 8 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 4 8 0 2 2 (some (.fork (.fork .leaf .leaf) .leaf)) = true ∧
  tile 0 4 4 6 4 none = true ∧
  tile 8 12 8 10 8 none = true ∧
  tile 24 28 16 18 16 (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 28 32 16 18 16 (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 48 52 36 38 32 none = true ∧
  tile 52 56 36 38 32 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 48 52 38 40 32 none = true ∧
  tile 52 56 38 40 32 none = true ∧
  tile 28 32 18 20 16 (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 8 12 10 12 8 none = true ∧
  tile 24 28 20 22 16 none = true ∧
  tile 28 32 20 22 16 (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) = true ∧
  tile 24 28 22 24 16 none = true ∧
  tile 28 32 22 24 16 none = true ∧
  tile 0 4 6 8 4 none = true ∧
  tile 4 8 6 8 4 none = true ∧
  tile 4 8 2 4 2 (some (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) = true
set_option maxHeartbeats 3000000 in
lemma finite_region (h : finiteCertificate) : RegionCert := by
  obtain ⟨cell0,cell1,cell2,cell3,cell4,cell5,cell6,cell7,cell8,cell9,cell10,cell11,cell12,cell13,cell14,cell15,cell16,cell17,cell18,cell19,cell20,cell21,cell22,cell23,cell24,cell25,cell26,cell27,cell28,cell29,cell30,cell31,cell32,cell33,cell34,cell35,cell36,cell37,cell38,cell39,cell40,cell41,cell42,cell43,cell44,cell45,cell46,cell47,cell48,cell49,cell50,cell51,cell52,cell53,cell54,cell55,cell56,cell57⟩ := h
  have tile00 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 0 ≤ 4*z.im) (h4 : 4*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 0 2 4 (by decide) none cell0 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0100 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 0 ≤ 16*z.im) (h4 : 16*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 0 2 16 (by decide) none cell1 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0101 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 0 ≤ 16*z.im) (h4 : 16*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 0 2 16 (by decide) (some .leaf) cell2 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0102 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 2 ≤ 16*z.im) (h4 : 16*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 2 4 16 (by decide) none cell3 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0103 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 2 ≤ 16*z.im) (h4 : 16*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 2 4 16 (by decide) (some .leaf) cell4 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile011 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 0 ≤ 8*z.im) (h4 : 8*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 0 2 8 (by decide) (some .leaf) cell5 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0120 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 4 ≤ 16*z.im) (h4 : 16*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 4 6 16 (by decide) none cell6 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01210 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 8 ≤ 32*z.im) (h4 : 32*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 8 10 32 (by decide) none cell7 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01211 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 8 ≤ 32*z.im) (h4 : 32*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 8 10 32 (by decide) (some .leaf) cell8 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012120 (z : ℂ) (h1 : 80 ≤ 64*z.re) (h2 : 64*z.re < 84) (h3 : 20 ≤ 64*z.im) (h4 : 64*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 80 84 20 22 64 (by decide) none cell9 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012121 (z : ℂ) (h1 : 84 ≤ 64*z.re) (h2 : 64*z.re < 88) (h3 : 20 ≤ 64*z.im) (h4 : 64*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 84 88 20 22 64 (by decide) (some (.fork (.fork .leaf .leaf) .leaf)) cell10 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012122 (z : ℂ) (h1 : 80 ≤ 64*z.re) (h2 : 64*z.re < 84) (h3 : 22 ≤ 64*z.im) (h4 : 64*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 80 84 22 24 64 (by decide) none cell11 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile012123 (z : ℂ) (h1 : 84 ≤ 64*z.re) (h2 : 64*z.re < 88) (h3 : 22 ≤ 64*z.im) (h4 : 64*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 84 88 22 24 64 (by decide) none cell12 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01213 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 10 ≤ 32*z.im) (h4 : 32*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 10 12 32 (by decide) (some .leaf) cell13 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0122 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 6 ≤ 16*z.im) (h4 : 16*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 6 8 16 (by decide) none cell14 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01230 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 12 ≤ 32*z.im) (h4 : 32*z.im < 14) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 12 14 32 (by decide) none cell15 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01231 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 12 ≤ 32*z.im) (h4 : 32*z.im < 14) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 12 14 32 (by decide) (some (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)) cell16 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01232 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 14 ≤ 32*z.im) (h4 : 32*z.im < 16) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 14 16 32 (by decide) none cell17 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile01233 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 14 ≤ 32*z.im) (h4 : 32*z.im < 16) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 14 16 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell18 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile013 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 2 ≤ 8*z.im) (h4 : 8*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 2 4 8 (by decide) (some .leaf) cell19 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile02 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 2 ≤ 4*z.im) (h4 : 4*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 2 4 4 (by decide) none cell20 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0300 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 8 ≤ 16*z.im) (h4 : 16*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 8 10 16 (by decide) none cell21 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03010 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 16 ≤ 32*z.im) (h4 : 32*z.im < 18) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 16 18 32 (by decide) none cell22 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03011 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 16 ≤ 32*z.im) (h4 : 32*z.im < 18) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 16 18 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell23 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03012 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 18 ≤ 32*z.im) (h4 : 32*z.im < 20) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 18 20 32 (by decide) none cell24 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03013 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 18 ≤ 32*z.im) (h4 : 32*z.im < 20) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 18 20 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell25 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0302 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 10 ≤ 16*z.im) (h4 : 16*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 10 12 16 (by decide) none cell26 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03030 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 20 ≤ 32*z.im) (h4 : 32*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 20 22 32 (by decide) none cell27 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03031 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 20 ≤ 32*z.im) (h4 : 32*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 20 22 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell28 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03032 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 22 ≤ 32*z.im) (h4 : 32*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 22 24 32 (by decide) none cell29 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03033 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 22 ≤ 32*z.im) (h4 : 32*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 22 24 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell30 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile031 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 4 ≤ 8*z.im) (h4 : 8*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 4 6 8 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell31 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0320 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 12 ≤ 16*z.im) (h4 : 16*z.im < 14) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 12 14 16 (by decide) none cell32 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03210 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 24 ≤ 32*z.im) (h4 : 32*z.im < 26) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 24 26 32 (by decide) none cell33 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03211 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 24 ≤ 32*z.im) (h4 : 32*z.im < 26) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 24 26 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell34 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03212 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 26 ≤ 32*z.im) (h4 : 32*z.im < 28) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 40 44 26 28 32 (by decide) none cell35 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile03213 (z : ℂ) (h1 : 44 ≤ 32*z.re) (h2 : 32*z.re < 48) (h3 : 26 ≤ 32*z.im) (h4 : 32*z.im < 28) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 44 48 26 28 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell36 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0322 (z : ℂ) (h1 : 16 ≤ 16*z.re) (h2 : 16*z.re < 20) (h3 : 14 ≤ 16*z.im) (h4 : 16*z.im < 16) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 16 20 14 16 16 (by decide) none cell37 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile0323 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 14 ≤ 16*z.im) (h4 : 16*z.im < 16) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 20 24 14 16 16 (by decide) none cell38 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile033 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 6 ≤ 8*z.im) (h4 : 8*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 12 16 6 8 8 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell39 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile1 (z : ℂ) (h1 : 4 ≤ 2*z.re) (h2 : 2*z.re < 8) (h3 : 0 ≤ 2*z.im) (h4 : 2*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 0 2 2 (by decide) (some (.fork (.fork .leaf .leaf) .leaf)) cell40 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile20 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 4 ≤ 4*z.im) (h4 : 4*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 4 6 4 (by decide) none cell41 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile210 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 8 ≤ 8*z.im) (h4 : 8*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 8 12 8 10 8 (by decide) none cell42 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2110 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 16 ≤ 16*z.im) (h4 : 16*z.im < 18) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 16 18 16 (by decide) (some (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) cell43 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2111 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 16 ≤ 16*z.im) (h4 : 16*z.im < 18) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 16 18 16 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) cell44 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21120 (z : ℂ) (h1 : 48 ≤ 32*z.re) (h2 : 32*z.re < 52) (h3 : 36 ≤ 32*z.im) (h4 : 32*z.im < 38) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 48 52 36 38 32 (by decide) none cell45 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21121 (z : ℂ) (h1 : 52 ≤ 32*z.re) (h2 : 32*z.re < 56) (h3 : 36 ≤ 32*z.im) (h4 : 32*z.im < 38) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 52 56 36 38 32 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell46 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21122 (z : ℂ) (h1 : 48 ≤ 32*z.re) (h2 : 32*z.re < 52) (h3 : 38 ≤ 32*z.im) (h4 : 32*z.im < 40) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 48 52 38 40 32 (by decide) none cell47 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile21123 (z : ℂ) (h1 : 52 ≤ 32*z.re) (h2 : 32*z.re < 56) (h3 : 38 ≤ 32*z.im) (h4 : 32*z.im < 40) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 52 56 38 40 32 (by decide) none cell48 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2113 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 18 ≤ 16*z.im) (h4 : 16*z.im < 20) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 18 20 16 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) cell49 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile212 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 10 ≤ 8*z.im) (h4 : 8*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 8 12 10 12 8 (by decide) none cell50 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2130 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 20 ≤ 16*z.im) (h4 : 16*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 20 22 16 (by decide) none cell51 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2131 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 20 ≤ 16*z.im) (h4 : 16*z.im < 22) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 20 22 16 (by decide) (some (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) cell52 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2132 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 22 ≤ 16*z.im) (h4 : 16*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 24 28 22 24 16 (by decide) none cell53 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile2133 (z : ℂ) (h1 : 28 ≤ 16*z.re) (h2 : 16*z.re < 32) (h3 : 22 ≤ 16*z.im) (h4 : 16*z.im < 24) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 28 32 22 24 16 (by decide) none cell54 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile22 (z : ℂ) (h1 : 0 ≤ 4*z.re) (h2 : 4*z.re < 4) (h3 : 6 ≤ 4*z.im) (h4 : 4*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 0 4 6 8 4 (by decide) none cell55 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile23 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 6 ≤ 4*z.im) (h4 : 4*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 6 8 4 (by decide) none cell56 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have tile3 (z : ℂ) (h1 : 4 ≤ 2*z.re) (h2 : 2*z.re < 8) (h3 : 2 ≤ 2*z.im) (h4 : 2*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    apply tile_ok 4 8 2 4 2 (by decide) (some (.fork (.fork (.fork (.fork .leaf .leaf) (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) cell57 z (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hz
  have region010 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 0 ≤ 8*z.im) (h4 : 8*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 2
    · apply tile0100 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0102 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0101 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0103 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region01212 (z : ℂ) (h1 : 40 ≤ 32*z.re) (h2 : 32*z.re < 44) (h3 : 10 ≤ 32*z.im) (h4 : 32*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 64*z.re < 84 <;> by_cases hy : 64*z.im < 22
    · apply tile012120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile012123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0121 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 4 ≤ 16*z.im) (h4 : 16*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 10
    · apply tile01210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region01212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0123 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 6 ≤ 16*z.im) (h4 : 16*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 14
    · apply tile01230 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01232 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01231 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile01233 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region012 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 2 ≤ 8*z.im) (h4 : 8*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 6
    · apply tile0120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region01 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 0 ≤ 4*z.im) (h4 : 4*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 2
    · apply region010 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region012 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile011 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile013 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0301 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 8 ≤ 16*z.im) (h4 : 16*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 18
    · apply tile03010 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03012 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03011 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03013 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0303 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 10 ≤ 16*z.im) (h4 : 16*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 22
    · apply tile03030 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03032 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03031 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03033 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region030 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 4 ≤ 8*z.im) (h4 : 8*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 10
    · apply tile0300 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0302 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0301 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0303 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0321 (z : ℂ) (h1 : 20 ≤ 16*z.re) (h2 : 16*z.re < 24) (h3 : 12 ≤ 16*z.im) (h4 : 16*z.im < 14) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 44 <;> by_cases hy : 32*z.im < 26
    · apply tile03210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile03213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region032 (z : ℂ) (h1 : 8 ≤ 8*z.re) (h2 : 8*z.re < 12) (h3 : 6 ≤ 8*z.im) (h4 : 8*z.im < 8) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 20 <;> by_cases hy : 16*z.im < 14
    · apply tile0320 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0322 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region0321 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile0323 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region03 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 2 ≤ 4*z.im) (h4 : 4*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 6
    · apply region030 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region032 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile031 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile033 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region0 (z : ℂ) (h1 : 0 ≤ 2*z.re) (h2 : 2*z.re < 4) (h3 : 0 ≤ 2*z.im) (h4 : 2*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 4*z.re < 4 <;> by_cases hy : 4*z.im < 2
    · apply tile00 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile02 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region01 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region03 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region2112 (z : ℂ) (h1 : 24 ≤ 16*z.re) (h2 : 16*z.re < 28) (h3 : 18 ≤ 16*z.im) (h4 : 16*z.im < 20) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 32*z.re < 52 <;> by_cases hy : 32*z.im < 38
    · apply tile21120 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21122 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21121 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile21123 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region211 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 8 ≤ 8*z.im) (h4 : 8*z.im < 10) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 28 <;> by_cases hy : 16*z.im < 18
    · apply tile2110 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region2112 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2111 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2113 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region213 (z : ℂ) (h1 : 12 ≤ 8*z.re) (h2 : 8*z.re < 16) (h3 : 10 ≤ 8*z.im) (h4 : 8*z.im < 12) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 16*z.re < 28 <;> by_cases hy : 16*z.im < 22
    · apply tile2130 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2132 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2131 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile2133 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region21 (z : ℂ) (h1 : 4 ≤ 4*z.re) (h2 : 4*z.re < 8) (h3 : 4 ≤ 4*z.im) (h4 : 4*z.im < 6) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 8*z.re < 12 <;> by_cases hy : 8*z.im < 10
    · apply tile210 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile212 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region211 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region213 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region2 (z : ℂ) (h1 : 0 ≤ 2*z.re) (h2 : 2*z.re < 4) (h3 : 2 ≤ 2*z.im) (h4 : 2*z.im < 4) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 4*z.re < 4 <;> by_cases hy : 4*z.im < 6
    · apply tile20 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile22 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region21 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile23 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
  have region (z : ℂ) (h1 : 0 ≤ 1*z.re) (h2 : 1*z.re < 4) (h3 : 0 ≤ 1*z.im) (h4 : 1*z.im < 2) (hz : ‖2-z‖^2 ≤ ‖1-z‖) : ∀ w, good (orbit z w) := by
    by_cases hx : 2*z.re < 4 <;> by_cases hy : 2*z.im < 2
    · apply region0 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply region2 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile1 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz
    · apply tile3 z (by linarith only [h1,h2,hx]) (by linarith only [h1,h2,hx]) (by linarith only [h3,h4,hy]) (by linarith only [h3,h4,hy]) hz

  exact region

lemma irreducibility_of_finite_certificate (h : finiteCertificate) : ∀ p : ℕ, p.Prime → Irreducible (stern p) :=
  finish_from_region (finite_region h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma certificate_ok : finiteCertificate := by
  unfold finiteCertificate
  repeat' apply And.intro
  all_goals simp only [tile,insideP,testW,flipW,Bool.and_eq_true]
  all_goals repeat' apply And.intro
  all_goals decide +kernel
end OMA.Aux186891

theorem OMA.rootMain : type_of% @OMA.S_oeis_a186891.main :=
  OMA.Aux186891.irreducibility_of_finite_certificate OMA.Aux186891.certificate_ok

-- The step oeis-a186891.R1.H2 is a component of the statement proved above. The proof above is the merged
-- proofs/oeis-a186891.lean from lefttosolve2/open-math-agents main, reused verbatim (credit to its authors);
-- only its final theorem is renamed to OMA.rootMain.
theorem OMA.solution : OMA.R_oeis_a186891_R1.H2 := by
  intro p hp _ f hf2 hf3 hdvd
  have hirr := OMA.rootMain p hp
  obtain ⟨g, hg⟩ := hdvd
  have hq0 : OMA.S_oeis_a186891.stern p ≠ 0 := hirr.ne_zero
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [zero_mul] at hg; exact hq0 hg
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at hg; exact hq0 hg
  have hdeg : (OMA.S_oeis_a186891.stern p).natDegree = f.natDegree + g.natDegree := by
    rw [hg, Polynomial.natDegree_mul hf0 hg0]
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
