import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2
-- Credit: @SeokhunEom

/-!
A quantitative restriction on the prime bases of odd nonsquare chains.

Put T_i = min(i+1, floor(log_4 x_i)), n = 2^(mt). The weight of a high
degree term is min(n^(-1+3/m), p_i/T_i), rounded down in units of 1/n.
Exceptional cofactors have weight n^(-1+3/m). For all fixed m at least
four, the total weight must be at least a positive multiple of t cubed.

H1 is purely finite. A separate proof uses the geometric series identities,
a parity obstruction, elementary bounds on repeated prime bases and a
finite coloring of bounded-degree paths. H2 concerns cofactor sizes, H3
concerns only large degrees with small cofactors. None of the hypotheses
uses the other two.

The cubic gain comes from t disjoint time intervals [2^s, 2^(s+1)) and
t different cutoffs 2^q per interval. At each cutoff, a short interval
must either double T or contain a term of weight at least 2^(q-s-1).
The cost of doubling is at most s+2 over the entire time interval.
The elementary prime bound in narrow gives a gain proportional to q at
each cutoff. Summing over cutoffs does not lose a logarithm, by levels.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A finite obstruction. Neither infinitude of the word nor an a priori
bound on the exponents is assumed. The constants K and N work for every
polynomial cofactor bound, at the cost of adjusting R. -/
def H1 : Prop :=
  ∀ B D : ℕ, 0 < D → ∃ K N : ℕ, 0 < K ∧ ∀ a : ℕ, ∃ R : ℕ, 0 < R ∧
    ∀ Y : ℕ, 0 < Y → ∀ x c p e : ℕ → ℕ,
      let W := K * ((Nat.primesLE Y).card + 1)
      Monotone x → N < x 0 → 4^(R*Y) ≤ x 0 →
      (∀ i < W, x (i+1)+1 = σ 1 (x i)) →
      (∀ i < W, 1 < c i ∧ c i ≤ Y^a ∧ IsSquare (c i) ∧ Odd (x i) ∧
        (p i).Prime ∧ p i % 3 = 1 ∧ (c i).Coprime (p i) ∧ 0 < e i ∧
        x i = c i * p i ^ e i ∧ (e i ≤ D → c i ≤ B) ∧ (e i = 1 → c i ≤ 528)) →
      ∃ i < W, D < e i ∧ Y < p i

/-- Concentration of the square part outside a sparse exceptional set.
For each degree cutoff D only one sequence of prefixes is required. -/
def H2 : Prop :=
  ∀ x c p e : ℕ → ℕ, StrictMono x → 4 ≤ x 0 →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, IsSquare (c i) ∧ Odd (x i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ x i = c i * p i ^ e i) →
    ∀ D : ℕ, 0 < D → ∃ B a m : ℕ, 4 ≤ m ∧ ∀ L : ℕ, ∃ t ≥ L,
      let T := fun i => min (i+1) (Nat.log 4 (x i))
      ((range (2^(m*t))).filter fun i => c i ≤ 1 ∨ T i ^ a < c i ∨
          (e i ≤ D ∧ B < c i) ∨ (e i = 1 ∧ 528 < c i)).card ≤ 2^((m-3)*t) * t^2

/-- For some degree cutoff, the total truncated weight on higher
degrees with polynomially bounded cofactors is little-oh of log cubed,
after dividing by the length of the prefix. -/
def H3 : Prop :=
  ∀ x c p e : ℕ → ℕ, StrictMono x → 4 ≤ x 0 →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, IsSquare (c i) ∧ Odd (x i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ x i = c i * p i ^ e i) →
    ∃ D : ℕ, 0 < D ∧ ∀ a m : ℕ, 4 ≤ m → ∀ A : ℕ, ∃ L : ℕ, ∀ t ≥ L,
      let T := fun i => min (i+1) (Nat.log 4 (x i))
      A * (∑ i∈range (2^(m*t)), if D < e i ∧ 1 < c i ∧ c i ≤ T i ^ a then
          min (2^(3*t)) (2^(m*t)*p i / T i) else 0) < t^3 * 2^(m*t)

lemma factorial {s : Finset ℕ} (lo : ∀ p∈s, 2 ≤ p) :
    (s.card+1).factorial ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s lt ih =>
    have ne : p ∉ s := fun h => (lt _ h).false
    have a := lo p (mem_insert_self ..)
    have b : ∀ q∈s, 2 ≤ q := fun q h => lo q (mem_insert_of_mem h)
    have h : s ⊆ Icc 2 (p-1) := fun q h => mem_Icc.mpr ⟨b q h,by have := lt q h; omega⟩
    have c := card_le_card h
    rw [Nat.card_Icc] at c
    rw [card_insert_of_notMem ne,prod_insert ne,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih b)

lemma scale (Y : ℕ) : Y^((Nat.primesLE Y).card+1) ≤ 4^(2*Y) := by
  let s := Nat.primesLE Y
  have lo : ∀ p∈s, 2 ≤ p := fun p h => (Nat.mem_primesLE.mp h).2.two_le
  have sub : s ⊆ Icc 1 Y := fun p h => mem_Icc.mpr ⟨by have := lo p h; omega,
    (Nat.mem_primesLE.mp h).1⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc] at cnt
  have f : (s.card+1).factorial ≤ 4^Y := (factorial lo).trans (primorial_le_four_pow Y)
  have h := Nat.pow_succ_le_ascFactorial Y (s.card+1)
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at h
  refine h.trans (Nat.le_trans (Nat.mul_le_mul f (Nat.choose_le_two_pow _ _)) ?_)
  calc
    4^Y * 2^(Y+(s.card+1)-1) ≤ 4^Y * 2^(2*Y) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 4^(2*Y) := by rw [pow_mul,show 2^2=4 by decide,two_mul,pow_add]

lemma exponent (Y : ℕ) : Y ≤ 4^Y :=
  (Nat.lt_two_pow_self (n:=Y)).le.trans (Nat.pow_le_pow_left (by decide) _)

/- Charging a fixed-length interval to a large weight or a doubling of the scale. -/

lemma strides {a d w : ℕ} {F : ℕ → ℕ} (wp : 0<w) (mono : Monotone F)
    (pay : ∀ i, a ≤ i → i+w≤a+d → F i < F (i+w)) :
    d ≤ w * (F (a+d)+1) := by
  have h (j : ℕ) (le : w*j ≤ d) : j ≤ F (a+w*j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Nat.mul_succ] at le ⊢
      rw [← Nat.add_assoc]
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (pay _ (by omega) (by omega)))
  have le := Nat.mul_div_le d w
  have g := (h _ le).trans (mono (Nat.add_le_add_left le a))
  exact (Nat.lt_mul_div_succ d wp).le.trans (Nat.mul_le_mul_left w (by omega))

lemma cover {a d w k : ℕ} {T z : ℕ → ℕ} (wp : 0<w) (mono : Monotone T)
    (pos : 0 < T a)
    (pay : ∀ i, a ≤ i → i+w≤a+d → (∀ j∈Ico i (i+w), z j < k) → T i * 2 ≤ T (i+w)) :
    d ≤ w * (∑ j∈Ico a (a+d), (if k ≤ z j then 1 else 0 : ℕ)) + w * (Nat.log 2 (T (a+d))+1) := by
  let g := fun j => if k ≤ z j then 1 else (0 : ℕ)
  let F := fun i => (∑ j∈Ico a i, g j) + Nat.log 2 (T i)
  have fm : Monotone F := by
    intro i j ij
    exact Nat.add_le_add (sum_le_sum_of_subset (Ico_subset_Ico le_rfl ij))
      (Nat.log_mono_right (mono ij))
  have step (i : ℕ) (ai : a ≤ i) (wi : i+w≤a+d) : F i < F (i+w) := by
    have iw : i ≤ i+w := by omega
    unfold F
    rw [← sum_Ico_consecutive g ai iw]
    by_cases h : ∀ j∈Ico i (i+w), z j < k
    · have b := Nat.log_mono_right (b:=2) (pay i ai wi h)
      rw [Nat.log_mul_base (by decide) (pos.trans_le (mono ai)).ne'] at b
      omega
    push Not at h
    obtain ⟨j,hj,l⟩ := h
    have term := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) hj
    have v : g j = 1 := if_pos l
    have := Nat.log_mono_right (b:=2) (mono iw)
    omega
  have r := strides wp fm step
  simpa only [F,g,add_zero,add_assoc,mul_add] using r

/- One integer can be charged only twice its value across all dyadic cutoffs. -/

lemma tower (d n : ℕ) : (∑ q∈range n, (2:ℕ)^(d+q)) ≤ 2^(d+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ←add_assoc, pow_succ]
    omega

lemma levels (d n z : ℕ) :
    (∑ q∈range n, 2^(d+q) * (if 2^(d+q) ≤ z then 1 else 0 : ℕ)) ≤ 2*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : 2^(d+n) ≤ z
    · rw [if_pos h,mul_one]
      have l := le_trans (sum_le_sum (s:=range n)
        (f:=fun q => 2^(d+q) * (if 2^(d+q) ≤ z then 1 else 0 : ℕ))
        (g:=fun q => 2^(d+q)) (fun q _ => by split <;> simp)) (tower d n)
      omega
    simpa only [if_neg h,mul_zero,add_zero] using ih

lemma grid {d t u : ℕ} {I : Finset ℕ} {z : ℕ → ℕ} (dt : d+2*t ≤ u) (v : ℕ) :
    (∑ q∈Ico t (2*t), 2^(d+q) * ((∑ i∈I, (if 2^(d+q) ≤ z i then 1 else 0 : ℕ)) + v))
    ≤ 2 * (∑ i∈I, z i) + 2^u * v := by
  have sub : Ico t (2*t) ⊆ range (2*t) := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  simp only [mul_add,sum_add_distrib]
  apply Nat.add_le_add
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_le_sum fun i _ =>
      (sum_le_sum_of_subset sub).trans (levels d (2*t) (z i))
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sum_le_sum_of_subset sub).trans
    ((tower d (2*t)).trans (Nat.pow_le_pow_right (by decide) dt)))

/- A prime counting bound converts interval costs to a lower bound at each cutoff. -/

lemma narrow (K q : ℕ) : q * (K * ((Nat.primesLE (2^q)).card+1)) ≤ 4*K*2^q := by
  have h := scale (2^q)
  rw [← pow_mul, show 4=(2:ℕ)^2 by decide,← pow_mul] at h
  have f := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left K f).trans_eq (by ring)

lemma layer {s d K q : ℕ} {T z : ℕ → ℕ} (kp : 0<K)
    (mono : Monotone T) (pos : 0 < T (2^s)) (cap : ∀ i, T i ≤ i+1)
    (pay : ∀ i, 2^s ≤ i → i+(K * ((Nat.primesLE (2^q)).card+1)) ≤ 2^(s+1) →
      (∀ j∈Ico i (i+(K * ((Nat.primesLE (2^q)).card+1))), z j < 2^(d+q)) →
      T i * 2 ≤ T (i+(K * ((Nat.primesLE (2^q)).card+1)))) :
    q * 2^(s+1+d) ≤ 8 * K * (2^(d+q) *
      ((∑ j∈Ico (2^s) (2^(s+1)), (if 2^(d+q) ≤ z j then 1 else 0 : ℕ)) + (s+3))) := by
  have add : 2^s + 2^s = 2^(s+1) := by rw [pow_succ,mul_two]
  have p : 0 < (K * ((Nat.primesLE (2^q)).card+1)) := by positivity
  have h := cover (d:=2^s) (k:=2^(d+q)) (z:=z) p mono pos (by rw [add]; exact pay)
  rw [add,← mul_add] at h
  have c : T (2^(s+1)) ≤ 2^(s+1+1) := by
    apply (cap _).trans
    rw [pow_succ _ (s+1)]
    have : 0 < (2:ℕ)^(s+1) := by positivity
    omega
  have l := Nat.log_mono_right (b:=2) c
  rw [Nat.log_pow (by decide)] at l
  let w := ((∑ j∈Ico (2^s) (2^(s+1)), (if 2^(d+q) ≤ z j then 1 else 0 : ℕ)) + (s+3))
  have g : q * 2^s ≤ 4*K*2^q * w := by
    apply (Nat.mul_le_mul_left q h).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul (narrow K q) (Nat.add_le_add_left (by omega) _)
  rw [pow_add (2:ℕ) (s+1),pow_succ,←mul_assoc,←mul_assoc]
  exact (Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_right 2 g)).trans_eq (by
    change 4*K*2^q*w*2*2^d = 8*K*(2^(d+q)*w)
    rw [pow_add]
    ring)

/- Summing over t cutoffs yields a quadratic mass bound on each shell. -/

lemma absorb {x K m t s u v : ℕ} (big : 16*K*(m+3) ≤ t) (tp : 0<t)
    (sm : s ≤ m*t) (le : u≤v)
    (h : t^2*v ≤ 8*K*(2*x + u*(s+3))) : t^2*v ≤ 32*K*x := by
  have a : s+3 ≤ (m+3)*t := by rw [add_mul]; omega
  have b : 16*K*(u*(s+3)) ≤ t^2*v := by
    calc
      _ ≤ 16*K*(v*((m+3)*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul le a)
      _ = 16*K*(m+3)*(t*v) := by ring
      _ ≤ t*(t*v) := Nat.mul_le_mul_right _ big
      _ = _ := by ring
  linarith only [h,b]

lemma shell {s d K m t : ℕ} {T z : ℕ → ℕ}
    (kp : 0<K) (big : 16*K*(m+3) ≤ t) (tp : 0<t) (hm : 3 ≤ m)
    (eq : s+1+d = m*t) (dt : d≤t)
    (mono : Monotone T) (pos : 0 < T (2^s)) (cap : ∀ i, T i ≤ i+1)
    (pay : ∀ q∈Ico t (2*t), ∀ i, 2^s ≤ i → i+(K * ((Nat.primesLE (2^q)).card+1)) ≤ 2^(s+1) →
      (∀ j∈Ico i (i+(K * ((Nat.primesLE (2^q)).card+1))), z j < 2^(d+q)) →
      T i * 2 ≤ T (i+(K * ((Nat.primesLE (2^q)).card+1)))) :
    t^2 * 2^(m*t) ≤ 32*K*(∑ j∈Ico (2^s) (2^(s+1)), z j) := by
  have r : 3*t ≤ m*t := Nat.mul_le_mul_right _ hm
  apply absorb big tp (by omega : s ≤ m*t) (Nat.pow_le_pow_right (by decide : 0<2) r)
  let I := Ico (2^s) (2^(s+1))
  have h (q : ℕ) (hq : q∈Ico t (2*t)) :
      t * 2^(m*t) ≤ 8*K*(2^(d+q) *
        ((∑ j∈I, (if 2^(d+q) ≤ z j then 1 else 0 : ℕ)) + (s+3))) := by
    rw [← eq]
    exact (Nat.mul_le_mul_right _ (mem_Ico.mp hq).1).trans (layer kp mono pos cap (pay q hq))
  have g := sum_le_sum h
  rw [sum_const,Nat.card_Ico,show 2*t-t=t by omega,smul_eq_mul,← mul_assoc,←pow_two,
    ← Finset.mul_sum] at g
  exact g.trans (Nat.mul_le_mul_left _ (grid (d:=d) (t:=t) (u:=3*t) (I:=I)
    (z:=z) (by omega) (s+3)))

/- There are t disjoint shells after ignoring the initial segment. -/

lemma sum_shells {C M v t : ℕ} {z : ℕ → ℕ}
    (h : ∀ s, v ≤ s → s<v+t → M ≤ C * (∑ j∈Ico (2^s) (2^(s+1)), z j)) :
    t*M ≤ C * (∑ j∈range (2^(v+t)), z j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have w := h (v+t) (by omega) (by omega)
    have g := ih (fun s l r => h s l (by omega))
    rw [←Nat.add_assoc,Nat.succ_mul]
    apply (Nat.add_le_add g w).trans
    rw [← mul_add, sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : v+t ≤ v+t+1))]

theorem ledger {K m t : ℕ} {T z : ℕ → ℕ}
    (kp : 0<K) (big : 16*K*(m+3) ≤ t) (tp : 0<t) (hm : 3 ≤ m)
    (mono : Monotone T) (pos : 0 < T (2^t)) (cap : ∀ i, T i ≤ i+1)
    (pay : ∀ s d, s+1+d=m*t → d<t → ∀ q∈Ico t (2*t), ∀ i, 2^s ≤ i → i+(K * ((Nat.primesLE (2^q)).card+1)) ≤ 2^(s+1) →
      (∀ j∈Ico i (i+(K * ((Nat.primesLE (2^q)).card+1))), z j < 2^(d+q)) →
      T i * 2 ≤ T (i+(K * ((Nat.primesLE (2^q)).card+1)))) :
    t^3 * 2^(m*t) ≤ 32*K*(∑ j∈range (2^(m*t)), z j) := by
  have r : 3*t ≤ m*t := Nat.mul_le_mul_right _ hm
  let v := m*t-t
  have e : v+t=m*t := by unfold v; omega
  have h (s : ℕ) (l : v ≤ s) (u : s<v+t) :
      t^2 * 2^(m*t) ≤ 32*K*(∑ j∈Ico (2^s) (2^(s+1)), z j) := by
    have a : s+1+(m*t-(s+1))=m*t := by omega
    have b : m*t-(s+1)<t := by omega
    exact shell kp big tp hm a b.le mono
      (pos.trans_le (mono (Nat.pow_le_pow_right (by decide) (by omega)))) cap (pay s _ a b)
  have g := sum_shells h
  rw [e,← mul_assoc,show t*t^2=t^3 by ring] at g
  exact g

/- Converting a low dyadic weight to two simultaneous bounds on the base. -/

lemma price_at {s d q m t z T p R : ℕ}
    (eq : s+1+d=m*t) (cr : 4*R ≤ 2^t) (hm : 4 ≤ m)
    (dt : d<t) (ql : q<2*t) (tl : T≤2^(s+1))
    (lo : z<2^(d+q)) (h : 2^(m*t)*p < (z+1)*T) :
    p ≤ 2^q ∧ 4*R*p < T := by
  have e : 2^(d+q)*2^(s+1) = (2:ℕ)^(m*t)*2^q := by
    rw [← pow_add,←pow_add]
    congr 1
    omega
  have g : 2^(m*t)*p < 2^(d+q)*T := h.trans_le (Nat.mul_le_mul_right T lo)
  have zq : 2^(d+q) * (4*R) ≤ 2^(m*t) := by
    apply (Nat.mul_le_mul_left _ cr).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_right t hm
    omega
  refine ⟨?_,?_⟩
  · have r := g.trans_le ((Nat.mul_le_mul_left _ tl).trans_eq e)
    exact (Nat.lt_of_mul_lt_mul_left r).le
  exact Nat.lt_of_mul_lt_mul_left (by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right p zq).trans_lt g)

lemma choose_scale {R m t q A T : ℕ} (rp : 0<R) (hm : 2 ≤ m) (qt : t≤q)
    (low : R*(4*R) ≤ A) (le : T ≤ A*2) (cap : T ≤ 2^(m*t)) :
    T ≤ (min (A/R) (2^q))^m := by
  have y : 4*R ≤ A/R := (Nat.le_div_iff_mul_le rp).mpr (by rwa [mul_comm])
  rcases min_choice (A/R) (2^q) with h|h
  · rw [h]
    have b := Nat.lt_mul_div_succ A rp
    have c : A/R + 1 ≤ 2*(A/R) := by omega
    have w : A ≤ R*(2*(A/R)) := b.le.trans (Nat.mul_le_mul_left _ c)
    calc
      T ≤ A*2 := le
      _ ≤ R*(2*(A/R))*2 := Nat.mul_le_mul_right _ w
      _ = 4*R*(A/R) := by ring
      _ ≤ (A/R)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ y
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hm
  rw [h,←pow_mul]
  exact cap.trans (Nat.pow_le_pow_right (by decide) (by rw [mul_comm q]; gcongr))

/- Within a low-weight interval the alternative to a large base is a doubling. -/

lemma apply_window {K B D a m t R : ℕ} {x c p e T z : ℕ → ℕ}
    (rp : 0<R) (hm : 4 ≤ m) (cr : 4*R ≤ 2^t)
    (mono : Monotone T) (low : R*(4*R) ≤ T (2^t)) (cap : ∀ i, T i ≤ i+1)
    (exp : ∀ i, 4^(T i) ≤ x i)
    (data : ∀ j<2^(m*t), z j < 2^(3*t) →
      1 < c j ∧ c j ≤ T j^a ∧ IsSquare (c j) ∧ Odd (x j) ∧ (p j).Prime ∧
      p j % 3 = 1 ∧ (c j).Coprime (p j) ∧ 0 < e j ∧ x j = c j * p j^e j ∧
      (e j ≤ D → c j ≤ B) ∧ (e j=1 → c j ≤ 528) ∧
      (D<e j → 2^(m*t)*p j < (z j + 1)*T j))
    (force : ∀ Y : ℕ, 0 < Y → ∀ i : ℕ, 2^t ≤ i → 4^(R * Y) ≤ x i →
      (∀ j<(K * ((Nat.primesLE Y).card+1)), 1 < c (i+j) ∧ c (i+j) ≤ Y^(m*a) ∧
        IsSquare (c (i+j)) ∧ Odd (x (i+j)) ∧ (p (i+j)).Prime ∧ p (i+j) % 3 = 1 ∧
        (c (i+j)).Coprime (p (i+j)) ∧ 0 < e (i+j) ∧ x (i+j) = c (i+j) * p (i+j)^e (i+j) ∧
        (e (i+j) ≤ D → c (i+j) ≤ B) ∧ (e (i+j)=1 → c (i+j) ≤ 528)) →
      ∃ j<(K * ((Nat.primesLE Y).card+1)), D<e (i+j) ∧ Y < p (i+j)) :
    ∀ s d, s+1+d=m*t → d<t → ∀ q∈Ico t (2*t), ∀ i, 2^s ≤ i → i+(K * ((Nat.primesLE (2^q)).card+1)) ≤ 2^(s+1) →
      (∀ j∈Ico i (i+(K * ((Nat.primesLE (2^q)).card+1))), z j < 2^(d+q)) →
      T i * 2 ≤ T (i+(K * ((Nat.primesLE (2^q)).card+1))) := by
  intro s d eq dt q hq i start stop small
  obtain ⟨tq,ql⟩ := mem_Ico.mp hq
  have lb : 2^t ≤ i := by
    have := Nat.mul_le_mul_right t hm
    exact (Nat.pow_le_pow_right (by decide) (by omega : t ≤ s)).trans start
  have al := low.trans (mono lb)
  let Y := min (T i / R) (2^q)
  have yp : 0<Y :=
    lt_min (Nat.div_pos ((Nat.le_mul_of_pos_right _ (by omega : 0<4*R)).trans al) rp)
      (by positivity)
  have g : 4^(R*Y) ≤ x i :=
    (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left R (min_le_left _ _)).trans
      (Nat.mul_div_le _ R))).trans (exp i)
  have win : (K * ((Nat.primesLE Y).card+1)) ≤ (K * ((Nat.primesLE (2^q)).card+1)) :=
    Nat.mul_le_mul_left K (Nat.succ_le_succ
      (card_le_card (Nat.primesLE_mono (min_le_right _ _))))
  by_contra! h
  have row (j : ℕ) (hj : j<(K * ((Nat.primesLE Y).card+1))) :
      1 < c (i+j) ∧ c (i+j) ≤ Y^(m*a) ∧
        IsSquare (c (i+j)) ∧ Odd (x (i+j)) ∧ (p (i+j)).Prime ∧ p (i+j) % 3 = 1 ∧
        (c (i+j)).Coprime (p (i+j)) ∧ 0 < e (i+j) ∧ x (i+j) = c (i+j) * p (i+j)^e (i+j) ∧
      (e (i+j) ≤ D → c (i+j) ≤ B) ∧ (e (i+j)=1 → c (i+j) ≤ 528) ∧
      (D<e (i+j) → p (i+j) ≤ Y) := by
    have mem : i+j ∈ Ico i (i+(K * ((Nat.primesLE (2^q)).card+1))) := mem_Ico.mpr ⟨by omega,by omega⟩
    have zlo := small _ mem
    have ji : i+j < 2^(s+1) := (mem_Ico.mp mem).2.trans_le stop
    have je := ji.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : s+1 ≤ m*t))
    have u := (cap (i+j)).trans ji
    have a2 := (mono (mem_Ico.mp mem).2.le).trans h.le
    obtain ⟨lo,cl,v,o,pr,res,cp,ep,b,l,f,w⟩ :=
      data _ je (zlo.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have tr : T (i+j) ≤ Y^m := choose_scale rp (by omega : 2 ≤ m) tq al a2 ((cap _).trans je)
    have cd : c (i+j) ≤ Y^(m*a) := by rw [pow_mul]; exact cl.trans (Nat.pow_le_pow_left tr _)
    refine ⟨lo,cd,v,o,pr,res,cp,ep,b,l,f,?_⟩
    intro dlt
    obtain ⟨r,prj⟩ := price_at eq cr hm dt ql u zlo (w dlt)
    rw [mul_assoc] at prj
    refine le_min ((Nat.le_div_iff_mul_le rp).mpr ?_) r
    rw [mul_comm]
    omega
  obtain ⟨j,jh,dlt,large⟩ := force Y yp i lb g (fun j hj => by
    obtain ⟨u,c',v,o,pr,res,cp,ep,b,l,f,_⟩ := row j hj
    exact ⟨u,c',v,o,pr,res,cp,ep,b,l,f⟩)
  exact large.not_ge ((row _ jh).2.2.2.2.2.2.2.2.2.2.2 dlt)

/- A cubic logarithmic bound for all truncated integer weights along the trajectory. -/

theorem mass (h₁ : H1) (B D : ℕ) (dp : 0<D) :
    ∃ C : ℕ, 0<C ∧ ∀ a m : ℕ, 4 ≤ m → ∃ n, ∀ t≥n,
      ∀ x c p e : ℕ → ℕ, StrictMono x → 4≤x 0 →
      (∀ i, x (i+1)+1=σ 1 (x i)) →
      let T := fun i => min (i+1) (Nat.log 4 (x i))
      ∀ z : ℕ → ℕ, (∀ j<2^(m*t), z j < 2^(3*t) →
      1 < c j ∧ c j ≤ T j^a ∧ IsSquare (c j) ∧ Odd (x j) ∧ (p j).Prime ∧
      p j % 3 = 1 ∧ (c j).Coprime (p j) ∧ 0 < e j ∧ x j = c j * p j^e j ∧
      (e j ≤ D → c j ≤ B) ∧ (e j=1 → c j ≤ 528) ∧
      (D<e j → 2^(m*t)*p j < (z j + 1)*T j)) →
      t^3 * 2^(m*t) ≤ C * (∑ i∈range (2^(m*t)), z i) := by
  obtain ⟨K,N,kp,h⟩ := h₁ B D dp
  refine ⟨32*K,by omega,?_⟩
  intro a m hm
  obtain ⟨R,rp,f⟩ := h (m*a)
  refine ⟨16*K*(m+3)+N+4*R+4^(R*(4*R)),?_⟩
  intro t ht x c p e inc x4 st T z data
  have powp : 0 < (4:ℕ)^(R*(4*R)) := by positivity
  have lt : t < 2^t := Nat.lt_two_pow_self
  have ge (i : ℕ) : i ≤ x i := inc.id_le _
  have pos (i : ℕ) : 0 < x i :=
    (by omega : 0 < x 0).trans_le (inc.monotone (Nat.zero_le i))
  have cap (i : ℕ) : T i ≤ i+1 := min_le_left _ _
  have mono : Monotone T :=
    fun i j h => min_le_min (by omega) (Nat.log_mono_right (inc.monotone h))
  have exp (i : ℕ) : 4^(T i) ≤ x i :=
    (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
      (Nat.pow_log_le_self 4 (pos i).ne')
  have low : R*(4*R) ≤ T (2^t) := by
    have b := exponent (R*(4*R))
    exact le_min (by omega) (Nat.le_log_of_pow_le (by decide)
      ((by omega : 4^(R*(4*R)) ≤ 2^t).trans (ge _)))
  have force : ∀ Y : ℕ, 0 < Y → ∀ i : ℕ, 2^t ≤ i → 4^(R * Y) ≤ x i →
      (∀ j<(K * ((Nat.primesLE Y).card+1)), 1 < c (i+j) ∧ c (i+j) ≤ Y^(m*a) ∧
        IsSquare (c (i+j)) ∧ Odd (x (i+j)) ∧ (p (i+j)).Prime ∧ p (i+j) % 3 = 1 ∧
        (c (i+j)).Coprime (p (i+j)) ∧ 0 < e (i+j) ∧ x (i+j) = c (i+j) * p (i+j)^e (i+j) ∧
        (e (i+j) ≤ D → c (i+j) ≤ B) ∧ (e (i+j)=1 → c (i+j) ≤ 528)) →
      ∃ j<(K * ((Nat.primesLE Y).card+1)), D<e (i+j) ∧ Y < p (i+j) := by
    intro Y yp i il g h
    have nl : N < x i := (by omega : N < i).trans_le (ge i)
    exact f Y yp (fun j => x (i+j)) (fun j => c (i+j))
      (fun j => p (i+j)) (fun j => e (i+j))
      (fun _ _ hj => inc.monotone (Nat.add_le_add_left hj i)) nl g (fun _ _ => st _) h
  exact ledger kp (by omega) (by omega) (by omega : 3 ≤ m) mono
    ((by positivity : 0<R*(4*R)).trans_le low) cap
    (apply_window rp hm (by omega) mono low cap exp data force)

/-- Quantitative conclusion. Each exceptional cofactor is charged 2^(3t)
and each large degree with small cofactor is charged at most that much.
The constant C is independent of a, m and the sequence. -/
theorem separation (h₁ : H1) (B D : ℕ) (dp : 0<D) :
    ∃ C : ℕ, 0<C ∧ ∀ a m : ℕ, 4 ≤ m → ∃ n, ∀ t≥n,
      ∀ x c p e : ℕ → ℕ, StrictMono x → 4 ≤ x 0 →
      (∀ i, x (i+1)+1 = σ 1 (x i)) →
      (∀ i, IsSquare (c i) ∧ Odd (x i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
        (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ x i = c i * p i ^ e i) →
      let T := fun i => min (i+1) (Nat.log 4 (x i))
      let E := (range (2^(m*t))).filter fun i => c i ≤ 1 ∨ T i ^ a < c i ∨
          (e i ≤ D ∧ B < c i) ∨ (e i = 1 ∧ 528 < c i)
      let w := fun i => if D < e i ∧ 1 < c i ∧ c i ≤ T i ^ a then
          min (2^(3*t)) (2^(m*t)*p i / T i) else 0
      t^3 * 2^(m*t) ≤ C * (E.card * 2^(3*t) + ∑ i∈range (2^(m*t)), w i) := by
  obtain ⟨C,cp,f⟩ := mass h₁ B D dp
  refine ⟨C,cp,?_⟩
  intro a m hm
  obtain ⟨n,h⟩ := f a m hm
  refine ⟨n,?_⟩
  intro t tn x c p e inc x4 st rows T E w
  let z := fun i => (if i ∈ E then 2^(3*t) else 0) + w i
  have total : (∑ i∈range (2^(m*t)), z i) = E.card * 2^(3*t) +
      ∑ i∈range (2^(m*t)), w i := by
    have sub : E ⊆ range (2^(m*t)) := filter_subset _ _
    have r : (range (2^(m*t))).filter (fun i => i ∈ E) = E := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    simp only [z,sum_add_distrib,←sum_filter,r,sum_const,smul_eq_mul]
  rw [← total]
  apply h _ tn x c p e inc x4 st z
  intro i hi lo
  have ne : i ∉ E := by
    intro b
    unfold z at lo
    rw [if_pos b] at lo
    omega
  have bad : ¬ (c i ≤ 1 ∨ T i ^ a < c i ∨ (e i ≤ D ∧ B < c i) ∨ (e i = 1 ∧ 528 < c i)) :=
    fun b => ne (mem_filter.mpr ⟨mem_range.mpr hi,b⟩)
  obtain ⟨sq,o,pr,r,u,v,eq⟩ := rows i
  refine ⟨by omega, (show c i ≤ T i ^ a by omega),sq,o,pr,by omega,u,by omega,eq,by omega,by omega,?_⟩
  intro d
  have yes : D < e i ∧ 1 < c i ∧ c i ≤ T i ^ a := by omega
  have wv : z i = min (2^(3*t)) (2^(m*t)*p i / T i) := by
    simp only [z,if_neg ne,zero_add,w,if_pos yes]
  have tp : 0 < T i := lt_min (by omega) (Nat.le_log_of_pow_le (by decide)
    (by rw [pow_one]; exact x4.trans (inc.monotone (Nat.zero_le i))))
  have key : z i = 2^(m*t)*p i / T i := by omega
  change 2^(m*t)*p i < (z i + 1)*T i
  rw [key,mul_comm (_+1)]
  exact Nat.lt_mul_div_succ _ tp

lemma collision {t m W E C : ℕ} (hm : 4 ≤ m) (hc : 2*C ≤ t)
    (low : t^3*2^(m*t) ≤ C*(E*2^(3*t)+W))
    (co : E ≤ 2^((m-3)*t)*t^2) (pow : 2*C*W < t^3*2^(m*t)) : False := by
  have b : 2*C*(E*2^(3*t)) ≤ t^3*2^(m*t) := by
    calc
      _ ≤ t*(2^((m-3)*t)*t^2*2^(3*t)) := Nat.mul_le_mul hc (Nat.mul_le_mul_right _ co)
      _ = t^3*(2^((m-3)*t)*2^(3*t)) := by ring
      _ = _ := by rw [←pow_add,←add_mul,Nat.sub_add_cancel (by omega : 3 ≤ m)]
  linarith only [low,pow,b]

lemma stop (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∀ x c p e : ℕ → ℕ, StrictMono x → 4 ≤ x 0 →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, IsSquare (c i) ∧ Odd (x i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ x i = c i * p i ^ e i) →
    False := by
  intro x c p e inc big st row
  obtain ⟨D,dp,w⟩ := h₃ x c p e inc big st row
  obtain ⟨B,a,m,hm,ex⟩ := h₂ x c p e inc big st row D dp
  obtain ⟨C,_,f⟩ := separation h₁ B D dp
  obtain ⟨n,h⟩ := f a m hm
  obtain ⟨L,v⟩ := w a m hm (2*C)
  obtain ⟨t,lt,g⟩ := ex (max (2*C) (max L n))
  exact collision hm (by omega : 2*C≤t)
    (h t (by omega) x c p e inc big st row) g (v t (by omega))

-- The final conversion also appears in PR #273659.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273659
lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma proper {p u e : ℕ} (pr : p.Prime) (up : 0<u) (ep : 0<e)
    (v : 1<e ∨ 1<u) : p < p^e*u^2 := by
  rcases v with a|b
  · exact (show p < p^e by simpa using Nat.pow_lt_pow_right pr.one_lt a).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos up 2))
  exact (Nat.le_self_pow ep.ne' p).trans_lt
    (by
      simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ b (by decide : (2:ℕ)≠0))
        (pow_pos pr.pos e))

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1.H2 := by
  intro fin dense rare bad
  obtain ⟨p,e,u,z⟩ := bad
  let x := fun i => p i ^ e i * u i ^ 2
  have oe (i : ℕ) : Odd (e i) := by
    have a := (z i).2.2.1
    exact ⟨e i / 2,by omega⟩
  have lt (i : ℕ) : p i < x i := proper (z i).1 (z i).2.2.2.1.pos (oe i).pos
    (z i).2.2.2.2.2.1
  have pos (i : ℕ) : 1<x i := (z i).1.one_lt.trans (lt i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    obtain ⟨pr,_,_,_,cp,_,eq⟩ := z i
    unfold x
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left _).pow_right 2),
      sigma_one_apply_prime_pow pr]
    exact eq
  have mono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    have d : p i ∣ x i := dvd_mul_of_dvd_left (dvd_pow_self _ (oe i).pos.ne') _
    have g := divisor_gain d (z i).1.one_lt (lt i)
    rw [←st,Nat.add_sub_cancel] at g
    have pp := (z i).1.pos
    omega
  have x4 : 4 ≤ x 0 := by
    have r := (z 0).2.1
    have a := (z 0).1.one_lt
    have b := lt 0
    omega
  apply stop fin dense rare x (fun i => u i ^ 2) p e mono x4 st
  intro i
  obtain ⟨pr,r,f,o,cp,_,_⟩ := z i
  have op : Odd (p i) := ⟨p i/2,by omega⟩
  exact ⟨⟨u i,pow_two _⟩,op.pow.mul o.pow,pr,r,cp.symm.pow_left 2,f,mul_comm _ _⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R2
