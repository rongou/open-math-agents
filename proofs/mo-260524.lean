import OMAStatements.S_mo_260524
import Mathlib

open Function
namespace OMA.Laver260524
def reprN (N a : ℕ) := if a%N=0 then N else a%N
lemma repr_mod (N a : ℕ) : reprN N a % N = a%N := by by_cases h : a%N=0 <;> simp [reprN,h]
lemma repr_congr {N a b : ℕ} (h : a ≡ b [MOD N]) : reprN N a = reprN N b := by unfold reprN; change a%N=b%N at h; rw [h]
lemma repr_modEq (N a : ℕ) : reprN N a ≡ a [MOD N] := repr_mod _ _
lemma repr_small {N a : ℕ} (ha : 0 < a) (h : a ≤ N) : reprN N a=a := by
  rcases h.eq_or_lt with rfl|hlt
  · simp [reprN]
  · simp [reprN,Nat.mod_eq_of_lt hlt,ha.ne']
lemma repr_bounds {N : ℕ} (hN : 0 < N) (a : ℕ) : 0 < reprN N a ∧ reprN N a ≤ N := by
  unfold reprN; split <;> have := Nat.mod_lt a hN <;> omega
lemma repr_succ (N a : ℕ) : reprN N (reprN N a+1)=reprN N (a+1) :=
  repr_congr ((repr_modEq N a).add_right 1)
lemma repr_double (N a : ℕ) : reprN N (reprN (2*N) a)=reprN N a :=
  repr_congr ((repr_modEq (2*N) a).of_dvd (Nat.dvd_mul_left N 2))

def act (N x y : ℕ) : ℕ :=
  if hx : x < N then (fun z => if hz : x < z then act N z (x+1) else N)^[y] N else reprN N y
termination_by N-x
decreasing_by omega

def next (N x z : ℕ) := if x < z then act N z (x+1) else N
lemma act_low {N x : ℕ} (hx : x < N) (y : ℕ) : act N x y=(next N x)^[y] N := by
  rw [act, dif_pos hx]; rfl
lemma act_top {N x : ℕ} (hx : N ≤ x) (y : ℕ) : act N x y=reprN N y := by rw [act,dif_neg (by omega : ¬x < N)]
lemma act_zero (N x : ℕ) : act N x 0 = N := by
  by_cases h : x < N
  · exact act_low h 0
  · rw [act_top (by omega : N ≤ x)]; simp [reprN]
lemma act_next {N x : ℕ} (hx : x < N) (y : ℕ) : act N x (y+1)=next N x (act N x y) := by
  rw [act_low hx,act_low hx,Function.iterate_succ_apply']

lemma bounds {N x : ℕ} (hx : x < N) (y : ℕ) : x < act N x y ∧ act N x y ≤ N := by
  induction y with
  | zero => rw [act_zero]; omega
  | succ y ih =>
    rw [act_next hx,next,if_pos ih.1]
    rcases ih.2.eq_or_lt with h|h
    · rw [h,act_top le_rfl,repr_small (Nat.succ_pos _) (by omega : x+1 ≤ N)]; omega
    · have h' := bounds h (x+1); omega
termination_by N-x
decreasing_by omega

lemma act_succ_low {N x : ℕ} (hx : x < N) (y : ℕ) : act N x (y+1)=act N (act N x y) (x+1) := by
  rw [act_next hx,next,if_pos (bounds hx y).1]
lemma act_one {N x : ℕ} (hx : x < N) : act N x 1=x+1 := by
  rw [show 1=0+1 by rfl,act_succ_low hx,act_zero,act_top le_rfl,repr_small (Nat.succ_pos _) (by omega : x+1≤N)]
lemma act_bound {N : ℕ} (hN : 0 < N) (x y : ℕ) : 0 < act N x y ∧ act N x y ≤ N := by
  by_cases h : x < N
  · have := bounds h y; omega
  · rw [act_top (by omega : N≤x)]; exact repr_bounds hN _
lemma periodic_start {N x : ℕ} (hx : x < N) : ∃ k, 0 < k ∧ act N x k=N := by
  by_contra! hh
  have hg (k : ℕ) (hk : 0 < k) : act N x k < N := lt_of_le_of_ne (bounds hx k).2 (hh k hk)
  have step (k : ℕ) : act N x (k+1) < act N x (k+2) := by
    rw [act_succ_low hx (k+1)]
    exact (bounds (hg _ (Nat.succ_pos k)) _).1
  have hu (k : ℕ) : k ≤ act N x (k+1) := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (step k))
  have h := hu N
  have h' := hg (N+1) (Nat.succ_pos _)
  omega

lemma periodic_cancel {f : ℕ→ℕ} {a k N : ℕ} (hk : 0 < k) (ha : f^[k] a=a)
    (he : f^[N] (f^[N] a)=f^[N] a) : f^[N] a=a := by
  exact isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate (f := f) (n := N) (m := N) ⟨k,hk,ha⟩ he

def Ends (N : ℕ) := ∀ x, 0 < x → x ≤ N → act N x N = N

lemma congr_arg {N x : ℕ} (hN : 0 < N) (hend : Ends N) (hx : 0 < x) (hX : x ≤ N) {a b : ℕ} (h : a ≡ b [MOD N]) :
    act N x a=act N x b := by
  rcases hX.eq_or_lt with rfl|hX
  · rw [act_top le_rfl,act_top le_rfl]; exact repr_congr h
  · have hh : IsPeriodicPt (next N x) N N := (act_low hX N).symm.trans (hend _ hx hX.le)
    rw [act_low hX,act_low hX,←hh.iterate_mod_apply a,←hh.iterate_mod_apply b,h]

lemma act_one_all {N x : ℕ} (hN : 0 < N) (hX : x ≤ N) : act N x 1=reprN N (x+1) := by
  rcases hX.eq_or_lt with rfl|hlt
  · rw [act_top le_rfl]; apply repr_congr; exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm.add_right 1
  · rw [act_one hlt,repr_small (Nat.succ_pos _) (by omega : x+1 ≤ N)]

lemma act_succ {N x : ℕ} (hN : 0 < N) (hend : Ends N) (hx : x ≤ N) (y : ℕ) :
    act N x (y+1)=act N (act N x y) (x+1) := by
  rcases hx.eq_or_lt with hxt|hlt
  · subst x
    rw [act_top le_rfl,act_top le_rfl]
    have he : act N (reprN N y) (N+1)=act N (reprN N y) 1 :=
      congr_arg hN hend (repr_bounds hN y).1 (repr_bounds hN y).2 ((Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_right 1)
    rw [he,act_one_all hN (repr_bounds hN y).2,repr_succ]
  · exact act_succ_low hlt y

lemma projection {N x : ℕ} (hN : 0 < N) (hend : Ends N) (hx : x ≤ 2*N) (y : ℕ) :
    reprN N (act (2*N) x y)=act N (reprN N x) y := by
  rcases hx.eq_or_lt with rfl|hlt
  · rw [act_top le_rfl,repr_double,show reprN N (2*N)=N by simp [reprN],act_top le_rfl]
  induction y with
  | zero => rw [act_zero,act_zero]; simp [reprN]
  | succ y ih =>
    let z := act (2*N) x y
    have hz := bounds hlt y
    have hrec := projection hN hend hz.2 (x+1)
    rw [act_succ_low hlt,act_succ hN hend (repr_bounds hN x).2]
    rw [hrec,←ih]
    exact congr_arg hN hend (repr_bounds hN z).1 (repr_bounds hN z).2 ((repr_modEq N x).add_right 1).symm
termination_by 2*N-x
decreasing_by have := (bounds hlt y).1; omega

lemma repr_eq_top {N a : ℕ} (hN : 0 < N) (ha : 0 < a) (hb : a ≤ 2*N) (h : reprN N a=N) : a=N ∨ a=2*N := by
  have hz := repr_mod N a
  rw [h,Nat.mod_self] at hz
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz.symm
  by_cases h1 : k=1
  · subst k; left; simpa using hk
  by_cases h2 : k=2
  · subst k; right; simpa [mul_comm] using hk
  by_cases h0 : k=0
  · subst k; simp at hk; omega
  have : 3 ≤ k := by omega
  nlinarith

lemma ends_double {N : ℕ} (hN : 0 < N) (hend : Ends N) : Ends (2*N) := by
  intro x hx hX
  rcases hX.eq_or_lt with rfl|hlt
  · rw [act_top le_rfl,repr_small (by omega : 0 < 2*N) le_rfl]
  have hr (a : ℕ) (ha : a ≡ N [MOD N]) : act (2*N) x a=N ∨ act (2*N) x a=2*N := by
    apply repr_eq_top hN (act_bound (by omega) x a).1 (act_bound (by omega) x a).2
    rw [projection hN hend hlt.le,congr_arg hN hend (repr_bounds hN x).1 (repr_bounds hN x).2 ha,hend _ (repr_bounds hN x).1 (repr_bounds hN x).2]
  have one := hr N Nat.ModEq.rfl
  have two := hr (2*N) (by simp [Nat.ModEq])
  rw [act_low hlt] at one two ⊢
  have hdouble : (next (2*N) x)^[2*N] (2*N) =
      (next (2*N) x)^[N] ((next (2*N) x)^[N] (2*N)) := by
    rw [←Function.iterate_add_apply]; congr 2; omega
  rw [hdouble] at two ⊢
  rcases one with h|h
  · rcases two with H|H
    · obtain ⟨k,hk,hh⟩ := periodic_start hlt
      rw [act_low hlt] at hh
      have hc := periodic_cancel hk hh (H.trans h.symm)
      omega
    · exact H
  · rw [h,h]

lemma ends_pow (n : ℕ) : Ends (2^n) := by
  induction n with
  | zero =>
    intro x hx hX
    have h : x=1 := by simpa using Nat.le_antisymm hX hx
    subst x
    rw [pow_zero,act_top le_rfl,repr_small (by decide) le_rfl]
  | succ n ih => rw [pow_succ']; exact ends_double (pow_pos (by decide) _) ih

lemma distrib {N x y : ℕ} (hN : 0 < N) (E : Ends N)
    (hx : 0 < x) (hX : x ≤ N) (hy : 0 < y) (hY : y ≤ N) (z : ℕ) :
    act N x (act N y z) = act N (act N x y) (act N x z) := by
  rcases hX.eq_or_lt with h|hX
  · subst x
    rw [act_top le_rfl,act_top le_rfl,act_top le_rfl,repr_small hy hY,repr_small (act_bound hN y z).1 (act_bound hN y z).2]
    exact congr_arg hN E hy hY (repr_modEq N z).symm
  rcases hY.eq_or_lt with h|hY
  · subst y
    rw [act_top le_rfl,E x hx hX.le,act_top le_rfl,repr_small (act_bound hN x z).1 (act_bound hN x z).2]
    exact congr_arg hN E hx hX.le (repr_modEq N z)
  induction z with
  | zero => rw [act_zero,act_zero,E x hx hX.le,E _ (act_bound hN x y).1 (act_bound hN x y).2]
  | succ z ih =>
    let b := act N y z
    let c := act N x y
    let d := act N x z
    have hb := bounds hY z
    have hc := bounds hX y
    have hd := bounds hX z
    calc
      act N x (act N y (z+1)) = act N x (act N b (y+1)) := by rw [act_succ_low hY]
      _ = act N (act N x b) (act N x (y+1)) := distrib hN E hx hX.le (lt_trans hy hb.1) hb.2 _
      _ = act N (act N c d) (act N c (x+1)) := by rw [act_succ_low hX y]; change act N (act N x (act N y z)) _ = _; rw [ih]
      _ = act N c (act N d (x+1)) := (distrib hN E (lt_trans hx hc.1) hc.2 (lt_trans hx hd.1) hd.2 _).symm
      _ = act N (act N x y) (act N x (z+1)) := by rw [act_succ_low hX]
termination_by (N-x,N-y)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end OMA.Laver260524
namespace OMA.Bits260524

def flip (n a : ℕ) : ℕ := ∑ i ∈ Finset.range n, if a.testBit i then 2^(n-1-i) else 0
lemma flip_zero (a : ℕ) : flip 0 a=0 := by simp [flip]
lemma flip_succ (n a : ℕ) : flip (n+1) a=2*flip n a+(if a.testBit n then 1 else 0) := by
  rw [flip,Finset.sum_range_succ,flip,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    have h : n+1-1-i = (n-1-i)+1 := by have := Finset.mem_range.mp hi; omega
    rw [h,pow_succ']; split <;> simp
  · simp
lemma flip_lt (n a : ℕ) : flip n a < 2^n := by
  induction n with
  | zero => simp [flip_zero]
  | succ n ih => rw [flip_succ,pow_succ']; split <;> omega
lemma flip_digit (n a i : ℕ) :
    (flip n a).testBit i = (decide (i<n) && a.testBit (n-1-i)) := by
  induction n generalizing i with
  | zero => simp [flip_zero]
  | succ n ih =>
    rw [flip_succ]
    cases i with
    | zero => cases h : a.testBit n <;> simp [Nat.testBit_zero,Nat.mul_mod,h]
    | succ i =>
      rw [Nat.testBit_succ]
      have h : (2*flip n a + (if a.testBit n then 1 else 0))/2 = flip n a := by split <;> omega
      rw [h,ih]
      simp only [Nat.succ_lt_succ_iff]
      have hi : n+1-1-(i+1)=n-1-i := by omega
      rw [hi]
lemma flip_invol (n a : ℕ) : flip n (flip n a)=a%2^n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [flip_digit,flip_digit,Nat.testBit_mod_two_pow]
  by_cases hi : i<n
  · have h1 : n-1-i<n := by omega
    have h2 : n-1-(n-1-i)=i := by omega
    simp [hi,h1,h2]
  · simp [hi]
lemma flip_congr (n : ℕ) {a b : ℕ} (h : a ≡ b [MOD 2^n]) : flip n a=flip n b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [flip_digit,flip_digit]
  by_cases hi : i<n
  · have h₁ : n-1-i<n := by omega
    have H := congrArg (fun a : ℕ => a.testBit (n-1-i)) h
    change (a%2^n).testBit _=(b%2^n).testBit _ at H
    simpa [Nat.testBit_mod_two_pow,hi,h₁] using H
  · simp [hi]
lemma flip_ones (n : ℕ) : flip n (2^n-1)=2^n-1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [flip_digit,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases h : i<n <;> have h' : i<n → n-1-i<n := by omega
  all_goals simp_all
lemma flip_split (m d a : ℕ) : flip (m+d) a=2^d*flip m a+flip d (a/2^m) := by
  induction d with
  | zero => simp [flip_zero]
  | succ d ih =>
    rw [←Nat.add_assoc,flip_succ,ih,pow_succ',flip_succ,Nat.testBit_div_two_pow,Nat.add_comm d m]
    ring
lemma flip_mono (n a b : ℕ) (h : ∀i, i<n → a.testBit i=true → b.testBit i=true) : flip n a ≤ flip n b := by
  apply Finset.sum_le_sum; intro i hi
  cases ha : a.testBit i
  · simp
  · have hb := h i (Finset.mem_range.mp hi) ha; simp [hb]
end OMA.Bits260524
open OMA.S_mo_260524 OMA.Laver260524 OMA.Bits260524
namespace OMA.Bridge260524

lemma repr_successor {N : ℕ} (hN : 0<N) (a : ℕ) : reprN N (a+1)=a%N+1 := by
  have h : a ≡ a%N [MOD N] := (Nat.mod_mod _ _).symm
  rw [repr_congr (h.add_right 1),repr_small (Nat.succ_pos _) (Nat.mod_lt _ hN)]

lemma repr_dvd {M N : ℕ} (h : M ∣ N) (x : ℕ) : reprN M (reprN N x)=reprN M x :=
  repr_congr ((repr_modEq N x).of_dvd h)

lemma project_many (m d a y : ℕ) (ha : 0<a) (hA : a ≤ 2^(m+d)) :
    reprN (2^m) (act (2^(m+d)) a y) = act (2^m) (reprN (2^m) a) y := by
  induction d generalizing a with
  | zero =>
    simp only [Nat.add_zero] at *
    rw [repr_small (act_bound (pow_pos (by decide) _) _ _).1 (act_bound (pow_pos (by decide) _) _ _).2,repr_small ha hA]
  | succ d ih =>
    let N := 2^(m+d)
    have hN : 0<N := pow_pos (by decide) _
    have hd : 2^m ∣ N := by dsimp [N]; rw [pow_add]; exact dvd_mul_right _ _
    have he : 2^(m+(d+1))=2*N := by dsimp [N]; rw [←Nat.add_assoc,pow_succ']
    rw [he] at hA ⊢
    rw [←repr_dvd hd (act (2*N) a y),projection hN (ends_pow _) hA y,ih _ (repr_bounds hN a).1 (repr_bounds hN a).2,repr_dvd hd]

lemma bit_envelope (n a b i : ℕ) (ha : 0<a) (hA : a≤2^n) (hi : i<n) (hz : a.testBit i=true) :
    (act (2^n) a b - 1).testBit i=true := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤n by omega)
  let M := 2^(i+1)
  have hM : 0<M := pow_pos (by decide) _
  let c := act (2^n) a b
  have hc : 0<c := (act_bound (pow_pos (by decide) _) a b).1
  have hpr : reprN M c=act M (reprN M a) b := by dsimp [M,c]; subst n; exact project_many _ _ _ _ ha hA
  have h0 : (a%M).testBit i=true := by simp [M,Nat.testBit_mod_two_pow,hz]
  have hlow := Nat.ge_two_pow_of_testBit h0
  have hne : a%M ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hr : reprN M a = a%M := if_neg hne
  have hab := (bounds (show reprN M a < M by rw [hr]; exact Nat.mod_lt _ hM) b).1
  have hval : (c-1)%M=reprN M c-1 := by
    have hv := repr_successor hM (c-1)
    rw [Nat.sub_add_cancel hc] at hv; omega
  have hh : ((c-1)%M).testBit i=true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (by rw [hval,hpr]; have hlow' : 2^i ≤ reprN M a := hr ▸ hlow; omega) (Nat.mod_lt _ hM)
  simpa [M,Nat.testBit_mod_two_pow] using hh

lemma label_cast (n a : ℕ) : label (a : Entry n)=reprN (2^n) a := by
  unfold label reprN
  rw [ZMod.val_natCast]
  by_cases h : (a : Entry n)=0
  · have he : a%2^n=0 := by simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val h
    simp [h,he]
  · have he : a%2^n≠0 := by
      intro hh; apply h; apply ZMod.val_injective; simpa only [ZMod.val_natCast,ZMod.val_zero] using hh
    simp [h,he]

lemma cast_label {n : ℕ} (a : Entry n) : (label a : Entry n)=a := by
  by_cases h : a=0
  · subst a; simp [label]
  · simpa [label,h] using ZMod.natCast_zmod_val a
lemma label_range {n : ℕ} (a : Entry n) : 0<label a ∧ label a≤2^n := by
  have h : label a = reprN (2^n) a.val := by rw [←label_cast,ZMod.natCast_zmod_val]
  rw [h]; exact repr_bounds (pow_pos (by decide) _) _
lemma label_one (n : ℕ) : label (1 : Entry n)=1 := by
  rw [←Nat.cast_one,label_cast,repr_small (by decide : 0 < 1) (pow_pos (by decide : 0 < (2:ℕ)) n)]

def op (n : ℕ) (x y : Entry n) : Entry n := act (2^n) (label x) (label y)
lemma op_label {n : ℕ} (x y : Entry n) : label (op n x y)=act (2^n) (label x) (label y) := by
  rw [op,label_cast]; exact repr_small (act_bound (pow_pos (by decide) _) _ _).1 (act_bound (pow_pos (by decide) _) _ _).2
lemma op_laver (n : ℕ) : IsLaverTable (op n) := by
  constructor
  · intro x; rw [op,label_one,act_one_all (pow_pos (by decide) _) (label_range x).2]
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (repr_modEq (2^n) (label x+1))
    exact he.trans (by rw [Nat.cast_add,Nat.cast_one,cast_label])
  · intro x y z; change (act (2^n) (label x) (label (op n y z)) : Entry n) =
      (act (2^n) (label (op n x y)) (label (op n x z)) : Entry n)
    rw [op_label,op_label,op_label,distrib (pow_pos (by decide) _) (ends_pow n) (label_range x).1 (label_range x).2 (label_range y).1 (label_range y).2 _]

end OMA.Bridge260524

open Set
open scoped Topology
namespace OMA.Geometry260524
abbrev P := ℝ × ℝ
def rationalPoints : Set P := Set.range (fun q : ℚ×ℚ => ((q.1 : ℝ),(q.2 : ℝ)))
lemma rat_count : rationalPoints.Countable := Set.countable_range _

def triangle (m i j : ℕ) : Set P := {z |
  (i:ℝ) ≤ m*z.1 ∧ m*z.1 ≤ i+1 ∧ (j:ℝ) ≤ m*z.2 ∧ m*z.2 ≤ j+1 ∧ m*z.1-i ≤ m*z.2-j}
def band (m : ℕ) : Set P := {z | (m:ℝ)-1 ≤ m*z.1}
def region (m : ℕ) : Set P := band m ∪ ⋃ ij : Fin m × Fin m, triangle m ij.1 ij.2

lemma triangle_closed (m i j : ℕ) : IsClosed (triangle m i j) := by
  apply IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_fst))
  apply IsClosed.inter (isClosed_le (continuous_const.mul continuous_fst) continuous_const)
  apply IsClosed.inter (isClosed_le continuous_const (continuous_const.mul continuous_snd))
  apply IsClosed.inter (isClosed_le (continuous_const.mul continuous_snd) continuous_const)
  exact isClosed_le ((continuous_const.mul continuous_fst).sub continuous_const) ((continuous_const.mul continuous_snd).sub continuous_const)
lemma band_closed (m : ℕ) : IsClosed (band m) := isClosed_le continuous_const (continuous_const.mul continuous_fst)
lemma region_closed (m : ℕ) : IsClosed (region m) := (band_closed m).union (isClosed_iUnion_of_finite (fun _ => triangle_closed _ _ _))

lemma rational_of_integrals {m a b : ℕ} (hm : 0 < m) {z : P} (hx : (m:ℝ)*z.1 = a) (hy : (m:ℝ)*z.2 = b) : z ∈ rationalPoints := by
  refine ⟨((a:ℚ)/m,(b:ℚ)/m),Prod.ext ?_ ?_⟩
  · push_cast; apply (div_eq_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr; linarith
  · push_cast; apply (div_eq_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr; linarith

lemma overlap_x {m i j k l : ℕ} (hm : 0 < m) (hik : i < k) {z : P} (h : z∈triangle m i j) (q : z∈triangle m k l) :
    z∈rationalPoints := by
  obtain ⟨_,hx,_,hy,hd⟩ := h
  have h1 : (i:ℝ)+1 ≤ k := by exact_mod_cast hik
  have h2 := q.1
  apply rational_of_integrals (a := i+1) (b := j+1) hm <;> push_cast <;> linarith

lemma overlap_y {m i j k l : ℕ} (hm : 0 < m) (hjl : j < l) {z : P} (h : z∈triangle m i j) (q : z∈triangle m k l) :
    z∈rationalPoints := by
  obtain ⟨hx,_,hl,_,hd⟩ := q
  have h1 : (j:ℝ)+1 ≤ l := by exact_mod_cast hjl
  have h2 := h.2.2.2.1
  apply rational_of_integrals (a := k) (b := j+1) hm <;> push_cast <;> linarith

lemma overlap {m : ℕ} (hm : 0 < m) {a b : Fin m×Fin m} (hne : a ≠ b) {z : P}
    (ha : z∈triangle m a.1 a.2) (hb : z∈triangle m b.1 b.2) : z∈rationalPoints := by
  by_cases h₁ : a.1 = b.1
  · have h₂ : a.2 ≠ b.2 := fun h => hne (Prod.ext h₁ h)
    rcases lt_or_gt_of_ne h₂ with h|h
    · exact overlap_y hm h ha hb
    · exact overlap_y hm h hb ha
  · rcases lt_or_gt_of_ne h₁ with h|h
    · exact overlap_x hm h ha hb
    · exact overlap_x hm h hb ha

lemma cut {X : Type*} [TopologicalSpace X] {K A B : Set X} (hK : IsPreconnected K)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : K ⊆ A∪B)
    (hsep : ∀ z ∈ K, z ∈ A → z ∈ B → False) {x : X} (hx : x∈K) (hxa : x∈A) : K⊆A := by
  intro y hy
  by_contra hya
  have hopen : K⊆Bᶜ∪Aᶜ := by intro z hz; by_cases ha : z∈A; exact Or.inl (hsep z hz ha); exact Or.inr ha
  obtain ⟨p,hp,hnB,hnA⟩ := hK _ _ hB.isOpen_compl hA.isOpen_compl hopen ⟨x,hx,hsep x hx hxa⟩ ⟨y,hy,hya⟩
  exact (hcover hp).elim hnA hnB

lemma component_cell {m : ℕ} (hm : 0 < m) {K : Set P} (hK : IsPreconnected K)
    (hcov : K ⊆ region m) (hno : Disjoint K rationalPoints) {p : P} (hp : p∈K)
    (hmargin : (m:ℝ)*p.1+2 < m) :
    ∃ a : Fin m×Fin m, K⊆triangle m a.1 a.2 := by
  classical
  have hnb : p ∉ band m := by intro h; change (m:ℝ)-1 ≤ m*p.1 at h; linarith
  obtain ⟨a,ha⟩ := mem_iUnion.mp ((hcov hp).resolve_left hnb)
  let t (z : Fin m×Fin m) := triangle m z.1 z.2
  let D := band m ∪ ⋃ j : {j : Fin m × Fin m // j ≠ a}, t j.val
  have hD : IsClosed D := (band_closed m).union (isClosed_iUnion_of_finite (fun j : {j : Fin m×Fin m // j≠a} => triangle_closed m j.val.1 j.val.2))
  refine ⟨a,cut hK (triangle_closed _ _ _) hD ?_ ?_ hp ha⟩
  · intro q hq; rcases hcov hq with b|c
    · exact Or.inr (Or.inl b)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp c
      by_cases hj' : j=a
      · exact Or.inl (hj' ▸ hj)
      · exact Or.inr (Or.inr (mem_iUnion_of_mem (⟨j,hj'⟩ : {j : Fin m × Fin m // j≠a}) hj))
  · intro z hz hza hzD
    rcases hzD with hb|hc
    · have h1 := ha.1
      have h2 := hza.2.1
      change (m:ℝ)-1 ≤ m*z.1 at hb
      linarith
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      exact Set.disjoint_left.mp hno hz (overlap hm j.property hj hza)

end OMA.Geometry260524
open Set
open scoped Topology
namespace OMA.Geometry260524
lemma narrow {m : ℕ} (hm : 0 < m) {K : Set P} (hK : IsPreconnected K)
    (hcov : K ⊆ region m) (hno : Disjoint K rationalPoints) {p q : P} (hp : p∈K) (hq : q∈K)
    (hmargin : (m:ℝ)*p.1+2 < m) :
    (m:ℝ)*|p.1-q.1| ≤ 1 ∧ (m:ℝ)*|p.2-q.2| ≤ 1 := by
  obtain ⟨a,ha⟩ := component_cell hm hK hcov hno hp hmargin
  obtain ⟨px,Px,py,Py,_⟩ := ha hp
  obtain ⟨qx,Qx,qy,Qy,_⟩ := ha hq
  have H (x y i : ℝ) (hx : i ≤ m*x) (Hx : m*x ≤ i+1) (hy : i ≤ m*y) (Hy : m*y ≤ i+1) :
      (m:ℝ)*|x-y| ≤ 1 := by
    rw [←abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), ← abs_mul, abs_le]
    constructor <;> linarith
  exact ⟨H _ _ _ px Px qx Qx,H _ _ _ py Py qy Qy⟩

lemma collapse {K : Set P} (hK : IsPreconnected K) (hcov : ∀ n : ℕ, K ⊆ region (2^n))
    (hbounded : ∀ z∈K, z.1 ≤ 1) (hno : Disjoint K rationalPoints) : K.Subsingleton := by
  classical
  by_cases h : ∃ p∈K, p.1 < 1
  · obtain ⟨p,hp,ht⟩ := h
    have he (q : P) (hq : q∈K) : p=q := by
      by_contra hne
      have hd : 0 < max |p.1-q.1| |p.2-q.2| := by
        by_contra! hn
        exact hne (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hn)))
          (sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hn))))
      obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (2/(1-p.1)) (1/max |p.1-q.1| |p.2-q.2|)) (show (1:ℝ) < 2 by norm_num)
      let m : ℕ := 2^n
      have hm : (m:ℝ)=(2:ℝ)^n := by simp [m]
      rw [←hm] at hn
      have h1 := (div_lt_iff₀ (sub_pos.mpr ht)).mp ((le_max_left _ _).trans_lt hn)
      have h2 := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
      have ⟨hx,hy⟩ := narrow (m := m) (pow_pos (by decide : 0 < 2) _) hK (hcov n) hno hp hq (by linarith)
      rcases le_total |p.1-q.1| |p.2-q.2| with h|h
      · rw [max_eq_right h] at h2; linarith
      · rw [max_eq_left h] at h2; linarith
    intro a ha b hb; exact (he a ha).symm.trans (he b hb)
  · push Not at h
    have he (x : P) (hx : x∈K) : x.1=1 := le_antisymm (hbounded _ hx) (h _ hx)
    have hdiff (a b : P) (ha : a∈K) (hb : b∈K) : ¬a.2 < b.2 := by
      intro hh
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hh
      have J := (hK.image Prod.snd continuous_snd.continuousOn).ordConnected
      have hrK : (r:ℝ) ∈ Prod.snd '' K := J.out ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨hr.le,hr'.le⟩
      obtain ⟨z,hz,rz⟩ := hrK
      apply Set.disjoint_left.mp hno hz
      exact ⟨(1,r),Prod.ext (by simp [he z hz]) rz.symm⟩
    intro a ha b hb
    exact Prod.ext ((he a ha).trans (he b hb).symm) (le_antisymm (not_lt.mp (hdiff b a hb ha)) (not_lt.mp (hdiff a b ha hb)))

lemma component_dichotomy {C : Set P} (hC : IsCompact C) (hne : C.Nonempty)
    (hcov : ∀ n : ℕ, C ⊆ region (2^n)) (hbounded : ∀ z∈C, z.1 ≤ 1) :
    (∃ x : C, (interior (connectedComponent x)).Nonempty) ∨ ∃ x : C, connectedComponent x={x} := by
  classical
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  haveI : Nonempty C := hne.to_subtype
  let S : Set C := Subtype.val ⁻¹' rationalPoints
  have hc : S.Countable := rat_count.preimage Subtype.val_injective
  haveI : Countable S := hc.to_subtype
  apply or_iff_not_imp_right.mpr
  intro hsing
  push Not at hsing
  have hhit (x : C) : ∃ p : S, (p.val:C) ∈ connectedComponent x := by
    by_contra! h
    let K := Subtype.val '' connectedComponent x
    have hK : IsPreconnected K := isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hKC : K⊆C := by rintro z ⟨v,_,rfl⟩; exact v.property
    have hdis : Disjoint K rationalPoints := Set.disjoint_left.mpr (by rintro _ ⟨v,hv,rfl⟩ hz; exact h ⟨v,hz⟩ hv)
    have hh := collapse hK (fun n => hKC.trans (hcov n)) (fun _ hz => hbounded _ (hKC hz)) hdis
    apply hsing x
    apply subset_antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
    intro v hv
    exact Subtype.ext (hh ⟨v,hv,rfl⟩ ⟨x,mem_connectedComponent,rfl⟩)
  have hU : ⋃ p : S, connectedComponent (p.val:C) = univ := by
    apply eq_univ_of_forall
    intro x; obtain ⟨p,hp⟩ := hhit x
    exact mem_iUnion.mpr ⟨p,connectedComponent_eq hp ▸ mem_connectedComponent⟩
  obtain ⟨p,hp⟩ := nonempty_interior_of_iUnion_of_closed (fun p : S => @isClosed_connectedComponent C _ p.val) hU
  exact ⟨p.val,hp⟩

end OMA.Geometry260524
open OMA.S_mo_260524 OMA.Laver260524 OMA.Bits260524 OMA.Bridge260524 OMA.Geometry260524
namespace OMA.Plot260524
noncomputable def frac (n u : ℕ) : ℝ := ((flip n u : ℝ)+1)/(2:ℝ)^n

lemma frac_bounds (n u : ℕ) : 0 ≤ frac n u ∧ frac n u ≤ 1 := by
  constructor
  · unfold frac; positivity
  · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
    rw [one_mul]; exact_mod_cast flip_lt n u

lemma frac_split (m d u : ℕ) : (2:ℝ)^m*frac (m+d) u=(flip m u : ℝ)+frac d (u/2^m) := by
  unfold frac; rw [flip_split,pow_add]; push_cast; field_simp; ring

lemma rev_label {n : ℕ} (a : Entry n) : label (reverseBits a)=flip n (label a-1)+1 := by
  change label (((1+flip n (label a-1) : ℕ)) : Entry n)=_
  rw [label_cast, Nat.add_comm 1,repr_small (by omega) (flip_lt n _)]

lemma rev_invol {n : ℕ} (a : Entry n) : reverseBits (reverseBits a)=a := by
  rw [←cast_label (reverseBits (reverseBits a)),rev_label,rev_label,Nat.add_sub_cancel,flip_invol]
  have ha := label_range a
  rw [Nat.mod_eq_of_lt (by omega : label a-1 < 2^n),Nat.sub_add_cancel ha.1,cast_label]

lemma coord_rev {n : ℕ} (a : Entry n) : coordinate (reverseBits a) = frac n (label a - 1) := by
  unfold coordinate frac; rw [rev_label]; push_cast; rfl

lemma mem_plot (n : ℕ) (z : P) : z ∈ tablePlot (op n) ↔ ∃ a b : ℕ,
    0 < a ∧ a ≤ 2^n ∧ 0 < b ∧ b ≤ 2^n ∧
    z = (frac n (a-1), frac n (act (2^n) a b-1)) := by
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    let a := reverseBits x
    let b := reverseBits y
    refine ⟨label a,label b,(label_range _).1,(label_range _).2,(label_range _).1,(label_range _).2,?_⟩
    apply Prod.ext
    · exact (congrArg coordinate (rev_invol x)).symm.trans (coord_rev a)
    · exact (coord_rev (op n a b)).trans (congrArg (fun t : ℕ => frac n (t-1)) (op_label a b))
  · rintro ⟨a,b,ha,hA,hb,hB,rfl⟩
    let x : Entry n := a
    let y : Entry n := b
    refine ⟨(reverseBits x,reverseBits y),?_⟩
    have hx : label x=a := (label_cast n a).trans (repr_small ha hA)
    have hy : label y=b := (label_cast n b).trans (repr_small hb hB)
    change (coordinate (reverseBits x),coordinate (reverseBits (op n (reverseBits (reverseBits x)) (reverseBits (reverseBits y)))))=_
    rw [rev_invol,rev_invol,coord_rev,coord_rev,op_label,hx,hy]

lemma plot_region (m d : ℕ) : tablePlot (op (m+d)) ⊆ region (2^m) := by
  intro z hz
  obtain ⟨a,b,ha,hA,hb,hB,rfl⟩ := (mem_plot _ _).mp hz
  let M : ℕ := 2^m
  let n := m+d
  let u := a-1
  let c := act (2^n) a b
  let v := c-1
  let i : Fin M := ⟨flip m u,flip_lt _ _⟩
  let j : Fin M := ⟨flip m v,flip_lt _ _⟩
  have hM : (M:ℝ)=(2:ℝ)^m := by simp [M]
  have hx : (M:ℝ)*frac n u=i.val+frac d (u/M) := hM ▸ frac_split m d u
  have hy : (M:ℝ)*frac n v=j.val+frac d (v/M) := hM ▸ frac_split m d v
  have ux := frac_bounds d (u/M)
  have uy := frac_bounds d (v/M)
  change (frac n u,frac n v) ∈ region M
  by_cases hlast : M ∣ a
  · left; change (M:ℝ)-1 ≤ M*frac n u
    have hc : u%M = M-1 := by
      have hur := repr_successor (show 0<M from pow_pos (by decide) _) u
      have hus : u+1=a := Nat.sub_add_cancel ha
      rw [hus, show reprN M a=M by simp [reprN,Nat.mod_eq_zero_of_dvd hlast]] at hur
      omega
    have hcut : u ≡ M-1 [MOD M] := by
      change u%M=(M-1)%M; rw [hc,Nat.mod_eq_of_lt (by dsimp [M]; have := Nat.two_pow_pos m; omega)]
    have he : i.val=M-1 := (flip_congr m hcut).trans (flip_ones m)
    have hreal : (i.val:ℝ)=(M:ℝ)-1 := by rw [he,Nat.cast_sub (show 1≤M from Nat.two_pow_pos m)]; simp
    linarith
  · right; apply Set.mem_iUnion_of_mem (i,j)
    change (i.val:ℝ) ≤ M*frac n u ∧ M*frac n u ≤ i.val+1 ∧ (j.val:ℝ) ≤ M*frac n v ∧ M*frac n v ≤ j.val+1 ∧ M*frac n u-i.val ≤ M*frac n v-j.val
    have hus : u+1=a := Nat.sub_add_cancel ha
    have hu : a/M=u/M := hus ▸ Nat.succ_div_of_not_dvd (show ¬ M∣u+1 from hus ▸ hlast)
    have hab : flip d (u/M) ≤ flip d (v/M) := by
      apply flip_mono; intro k hk h
      rw [←hu,Nat.testBit_div_two_pow] at h
      rw [Nat.testBit_div_two_pow]
      exact bit_envelope n a b (k+m) ha hA (by dsimp [n]; omega) h
    have hfrac : frac d (u/M) ≤ frac d (v/M) := by
      unfold frac; gcongr
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end OMA.Plot260524
open Filter Set TopologicalSpace
open scoped Topology
open OMA.S_mo_260524 OMA.Laver260524 OMA.Bits260524 OMA.Bridge260524 OMA.Geometry260524 OMA.Plot260524
namespace OMA.Limit260524

noncomputable def point (n a b : ℕ) : P := (frac n (a-1),frac n (act (2^n) a b-1))
noncomputable def plots (n : ℕ) : NonemptyCompacts P where
  carrier := tablePlot (op n)
  isCompact' := (Set.finite_range _).isCompact
  nonempty' := Set.range_nonempty _

lemma repr_prefix (m a : ℕ) (ha : 0<a) : flip m (reprN (2^m) a-1)=flip m (a-1) := by
  have he := repr_successor (Nat.two_pow_pos m) (a-1)
  rw [Nat.sub_add_cancel ha] at he
  rw [he,Nat.add_sub_cancel]
  exact flip_congr m (Nat.mod_mod _ _)

lemma coord_close (m d a : ℕ) (ha : 0<a) :
    dist (frac (m+d) (a-1)) (frac m (reprN (2^m) a-1)) ≤ 1/(2:ℝ)^m := by
  have he := frac_split m d (a-1)
  have hb := frac_bounds d ((a-1)/2^m)
  have hr : (2:ℝ)^m*frac m (reprN (2^m) a-1) = flip m (a-1)+1 := by
    unfold frac; rw [repr_prefix m a ha]; field_simp
  rw [Real.dist_eq,le_div_iff₀ (by positivity),mul_comm,←abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m),←abs_mul,abs_le]
  constructor <;> linarith

lemma point_close (m d a b : ℕ) (ha : 0<a) (hA : a≤2^(m+d)) :
    dist (point (m+d) a b) (point m (reprN (2^m) a) (reprN (2^m) b)) ≤ 1/(2:ℝ)^m := by
  have he := project_many m d a b ha hA
  have hb := congr_arg (Nat.two_pow_pos m) (ends_pow m) (repr_bounds (Nat.two_pow_pos m) a).1 (repr_bounds (Nat.two_pow_pos m) a).2 (repr_modEq (2^m) b)
  rw [Prod.dist_eq]
  apply max_le (coord_close m d a ha)
  change dist (frac (m+d) (_-1)) (frac m (act (2^m) (reprN (2^m) a) (reprN (2^m) b)-1)) ≤ _
  rw [hb,←he]
  exact coord_close m d _ (act_bound (Nat.two_pow_pos _) _ _).1

lemma plot_dist (m d : ℕ) : dist (plots (m+d)) (plots m) ≤ 1/(2:ℝ)^m := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx; obtain ⟨a,b,ha,hA,hb,hB,rfl⟩ := (mem_plot _ _).mp hx
    let M : ℕ := 2^m
    refine ⟨point m (reprN M a) (reprN M b),(mem_plot _ _).mpr ⟨_,_,(repr_bounds (Nat.two_pow_pos _) _).1,
      (repr_bounds (Nat.two_pow_pos _) _).2,(repr_bounds (Nat.two_pow_pos _) _).1,(repr_bounds (Nat.two_pow_pos _) _).2,rfl⟩,point_close m d a b ha hA⟩
  · intro x hx; obtain ⟨a,b,ha,hA,hb,hB,rfl⟩ := (mem_plot _ _).mp hx
    have hpow : 2^m ≤ (2:ℕ)^(m+d) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨point (m+d) a b,(mem_plot _ _).mpr ⟨a,b,ha,hA.trans hpow,hb,hB.trans hpow,rfl⟩,?_⟩
    change dist (point m a b) (point (m+d) a b) ≤ _
    rw [dist_comm]
    simpa only [repr_small ha hA,repr_small hb hB] using point_close m d a b ha (hA.trans hpow)

lemma cauchy_plots : CauchySeq plots := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (plot_dist m d).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hm

lemma limit_exists : ∃ C : NonemptyCompacts P, Tendsto plots atTop (𝓝 C) :=
  cauchySeq_tendsto_of_complete cauchy_plots

lemma limit_subset {C : NonemptyCompacts P} (hc : Tendsto plots atTop (𝓝 C)) {F : Set P} (hF : IsClosed F)
    (h : ∀ᶠ n in atTop, (plots n : Set P) ⊆ F) : (C : Set P) ⊆ F := by
  let f : NonemptyCompacts P → Closeds P := NonemptyCompacts.toCloseds
  have hf : Continuous f := NonemptyCompacts.isometry_toCloseds.continuous
  exact (Closeds.isClosed_subsets_of_isClosed hF).mem_of_tendsto (hf.continuousAt.tendsto.comp hc) h

lemma limit_shape {C : NonemptyCompacts P} (hc : Tendsto plots atTop (𝓝 C)) (m : ℕ) : (C : Set P) ⊆ region (2^m) := by
  apply limit_subset hc (region_closed _)
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact plot_region m d

lemma limit_x {C : NonemptyCompacts P} (hc : Tendsto plots atTop (𝓝 C)) : ∀ z∈(C : Set P), z.1 ≤ 1 := by
  apply limit_subset hc (isClosed_le continuous_fst continuous_const)
  apply Filter.Eventually.of_forall
  intro n z hz
  obtain ⟨a,b,_,_,_,_,rfl⟩ := (mem_plot n z).mp hz
  exact (frac_bounds _ _).2

end OMA.Limit260524
open Filter TopologicalSpace
open scoped Topology
open OMA.Bridge260524 OMA.Geometry260524 OMA.Limit260524
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260524.main) := by
  intro h
  obtain ⟨C,hC⟩ := limit_exists
  have H : Tendsto (fun n => Metric.hausdorffEDist (OMA.S_mo_260524.tablePlot (op n)) (C : Set P)) atTop (𝓝 0) := by
    change Tendsto (fun n => edist (plots n) C) atTop (𝓝 0)
    simpa using hC.edist (tendsto_const_nhds (x := C))
  obtain ⟨_,hI,hS⟩ := h op op_laver C C.isCompact H
  rcases component_dichotomy C.isCompact C.nonempty (limit_shape hC) (limit_x hC) with ⟨x,hx⟩|⟨x,hx⟩
  · exact hx.ne_empty (hI x).1
  · exact (hS x).1 hx
