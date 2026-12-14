import OMAStatements.S_arxiv_2605_01093

-- Problem: Some Results on the Central Limit Theorem for Subsequences in Banach Spaces
-- Upstream: formal-conjectures statements/arxiv-2605.01093.lean:0
-- Credit: @damred

/-!
For each space failing Rademacher cotype 2 we construct a single i.i.d. law.
Its normalized sums make large excursions at times L, but are tight along
a much later time for each block, before the next block is likely to occur.

The main finite-dimensional point is a multiplier comparison. R(x) is the
mean squared norm of a signed sum. A(x) is its largest average after random
coordinate rescaling with marginal eighth moments at most one. A cotype
inequality with A instead of R implies the original inequality: isolate
large coordinates in many independent copies, arrange disjoint supports,
and use the assumed inequality to absorb the tail. This avoids invoking
Gaussian cotype equivalence or a vector-valued central limit theorem.

A block samples an index proportionally to its squared length, with a
symmetric sign and a large probability of doing nothing. Sign invariance
and a uniform eventual eighth moment bound give a small second moment at
all sufficiently late times. For the tight subsequence we truncate to the
earlier blocks, use a compact set of sums of rapidly shrinking balls in
finite-dimensional subspaces, and pass back to the full process.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open OMA.S_arxiv_2605_01093
open scoped ENNReal

namespace SparseWalk

/-! ### Finite expectations and products -/

noncomputable section

/-- Finite expectations. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace Law
def E (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ i, P.p i * f i

variable (P : Law Ω) (Q : Law Γ)
lemma mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : P.E f ≤ P.E g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.pos i)
lemma nn {f : Ω → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ P.E f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.pos i) (h i)
@[simp] lemma const (a : ℝ) : P.E (fun _ => a) = a := by
  simp [E, ← Finset.sum_mul, P.mass]
lemma add (f g : Ω → ℝ) : P.E (fun i => f i + g i) = P.E f + P.E g := by
  simp [E, mul_add, Finset.sum_add_distrib]
lemma sub (f g : Ω → ℝ) : P.E (fun i => f i - g i) = P.E f - P.E g := by
  simp [E, mul_sub, Finset.sum_sub_distrib]
lemma mul (a : ℝ) (f : Ω → ℝ) : P.E (fun i => a * f i) = a * P.E f := by
  simp [E, Finset.mul_sum, mul_left_comm]
lemma sum {ι : Type} (s : Finset ι) (f : Ω → ι → ℝ) :
    P.E (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, P.E (fun i => f i j) := by
  simp only [E, Finset.mul_sum]
  exact Finset.sum_comm
lemma swap (f : Ω → Γ → ℝ) :
    P.E (fun i => Q.E (f i)) = Q.E (fun j => P.E (fun i => f i j)) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
lemma jensen (f : Ω → B) :
    ‖∑ i, P.p i • f i‖ ^ 2 ≤ P.E (fun i => ‖f i‖ ^ 2) := by
  have hn : ‖∑ i, P.p i • f i‖ ≤ P.E (fun i => ‖f i‖) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [E, norm_smul, Real.norm_eq_abs, abs_of_nonneg (P.pos _), le_refl]
  let a := P.E (fun i => ‖f i‖)
  have he : P.E (fun i => 2 * a * ‖f i‖ - a ^ 2) ≤ P.E (fun i => ‖f i‖ ^ 2) :=
    P.mono fun i => by nlinarith [sq_nonneg (‖f i‖ - a)]
  rw [P.sub, P.mul, P.const] at he
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).2 hn |>.trans (by
    change a ^ 2 ≤ _
    change 2 * a * a - a ^ 2 ≤ _ at he
    linarith)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def product (p : ι → Law Ω) : Law (ι → Ω) where
  p w := ∏ i, (p i).p (w i)
  pos w := Finset.prod_nonneg fun i _ => (p i).pos _
  mass := by
    rw [← Fintype.prod_sum]
    simp [Law.mass]

lemma factor (p : ι → Law Ω) (f : ι → Ω → ℝ) :
    (product p).E (fun w => ∏ i, f i (w i)) = ∏ i, (p i).E (f i) := by
  simp only [E, product, Fintype.prod_sum, Finset.prod_mul_distrib]

end Law
end

/-! ### Signed sums, convexity and contraction -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Law
lemma coord (p : ι → Law Ω) (i : ι) (f : Ω → ℝ) :
    (product p).E (fun w => f (w i)) = (p i).E f := by
  have H := factor p (fun j x => if i = j then f x else 1)
  have he (j : ι) : (p j).E (fun x => if i = j then f x else 1) =
      if i = j then (p j).E f else 1 := by by_cases h : i = j <;> simp [h]
  simpa only [Fintype.prod_ite_eq, he] using H

def fair : Law Bool where
  p _ := 1/2
  pos _ := by norm_num
  mass := by norm_num [Fintype.sum_bool]

def signs (n : ℕ) := product (fun _ : Fin n => fair)

lemma signsE {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (signs n).E f = (1 / 2 ^ n) * ∑ e, f e := by
  simp [E, signs, product, fair, Finset.mul_sum]

end Law
open Law

def sgn (b : Bool) : ℝ := if b then 1 else -1
variable {n m : ℕ}
def val (x : Fin n → B) (e : Fin n → Bool) := ∑ i, sgn (e i) • x i
def R (x : Fin n → B) := (signs n).E (fun e => ‖val x e‖ ^ 2)
lemma Rnn (x : Fin n → B) : 0 ≤ R x := Law.nn _ fun _ => sq_nonneg _
lemma Rscale (x : Fin n → B) (t : ℝ) : R (fun i => t • x i) = t^2 * R x := by
  unfold R
  rw [← Law.mul]
  simp [val, smul_comm _ t, ← Finset.smul_sum, norm_smul, mul_pow]
lemma Rflip (x : Fin n → B) (a : Fin n → Bool) :
    R (fun i => sgn (a i) • x i) = R x := by
  let E : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun i => if a i then Equiv.refl Bool else Equiv.boolNot
  unfold R
  rw [signsE, signsE]
  apply congrArg ((1 / 2 ^ n : ℝ) * ·)
  apply Fintype.sum_equiv E
  intro e
  have h (i : Fin n) : sgn (e i) * sgn (a i) = sgn (E e i) := by
    cases ha : a i <;> cases he : e i <;> simp [E, ha, he, sgn]
  simp only [val, smul_smul, h]

lemma Rjensen (P : Law Ω) (x : Ω → Fin n → B) :
    R (fun i => ∑ w, P.p w • x w i) ≤ P.E (fun w => R (x w)) := by
  unfold R
  rw [P.swap]
  apply Law.mono
  intro e
  refine le_trans ?_ (P.jensen (fun w => val (x w) e))
  simp only [val, Finset.smul_sum, smul_comm _ (P.p _)]
  rw [Finset.sum_comm]

lemma Rcontract (x : Fin n → B) (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    R (fun i => c i • x i) ≤ R x := by
  let p : Fin n → Law Bool := fun i =>
    { p := fun b => (1 + sgn b * c i)/2
      pos := fun b => by cases b <;> simp [sgn] <;> linarith [(abs_le.mp (hc i)).1,(abs_le.mp (hc i)).2]
      mass := by simp [sgn];ring }
  let P := product p
  have he (i : Fin n) : P.E (fun w => sgn (w i)) = c i := by
    rw [show P = product p from rfl, Law.coord]
    simp [E,p,sgn]
    ring
  have ht := Rjensen P (fun w i => sgn (w i) • x i)
  have hx (i : Fin n) : ∑ w, P.p w • sgn (w i) • x i = c i • x i := by
    simp only [smul_smul, ← Finset.sum_smul]
    exact congrArg (· • x i) (he i)
  simpa only [Rflip, Law.const, hx] using ht
end

/-! ### The multiplier supremum and its crude dimension bound -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}

lemma Rscaled (x : Fin n → B) {c : Fin n → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ∀ i, |c i| ≤ a) : R (fun i => c i • x i) ≤ a^2 * R x := by
  rw [← Rscale]
  have h := Rcontract (fun i => a • x i) (fun i => c i / a) (fun i => by
    simpa [abs_div, abs_of_pos ha, div_le_iff₀ ha] using hc i)
  simpa only [smul_smul, div_mul_cancel₀ _ ha.ne'] using h

lemma Rsplit (x y : Fin n → B) :
    R (fun i => x i + y i) ≤ 2 * R x + 2 * R y := by
  unfold R
  rw [← Law.mul, ← Law.mul, ← Law.add]
  apply Law.mono
  intro e
  have he : val (fun i => x i + y i) e = val x e + val y e := by
    simp [val, smul_add, Finset.sum_add_distrib]
  rw [he]
  have h := norm_add_le (val x e) (val y e)
  nlinarith [norm_nonneg (val x e + val y e), sq_nonneg (‖val x e‖ - ‖val y e‖)]

def gains (x : Fin n → B) : Set ℝ :=
  {a | ∃ (Ω : Type) (_ : Fintype Ω) (P : Law Ω) (z : Ω → Fin n → ℝ),
    (∀ i, P.E (fun w => z w i ^ 8) ≤ 1) ∧
    a = P.E (fun w => R (fun i => z w i • x i))}

def A (x : Fin n → B) := sSup (gains x)

lemma gains0 (x : Fin n → B) : 0 ∈ gains x := by
  refine ⟨Bool, inferInstance, fair, fun _ _ => 0, by simp, ?_⟩
  simp [R,val]

set_option maxHeartbeats 1500000 in
lemma crude (x : Fin n → B) {t : ℝ} (ht : 0 < t) (hn : (n : ℝ) ≤ t^8)
    {a : ℝ} (ha : a ∈ gains x) : a ≤ 2*t^2*R x := by
  obtain ⟨Ω,inst,P,z,h,rfl⟩ := ha
  have upper (u : Fin n → ℝ) :
      R (fun i => u i • x i) ≤ (t^2 + (∑ i, u i ^ 8) / t^6) * R x := by
    let L := t^2 + (∑ i, u i ^ 8) / t^6
    have hu : 0 ≤ ∑ j, u j ^ 8 := Finset.sum_nonneg fun _ _ => by positivity
    have hl : 0 < L := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hu (by positivity))
    rw [show t^2 + (∑ i, u i ^ 8) / t^6 = (Real.sqrt L)^2 by rw [Real.sq_sqrt hl.le]]
    apply Rscaled x (Real.sqrt_pos.mpr hl)
    intro i
    apply (Real.le_sqrt (abs_nonneg _) hl.le).2
    rw [sq_abs]
    have hn' : 0 ≤ ∑ j, u j ^ 8 := Finset.sum_nonneg fun _ _ => by positivity
    rcases le_total (u i ^ 2) (t ^ 2) with hu|hu
    · exact hu.trans (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg t))
    rw [le_div_iff₀ (by positivity : 0 < t ^ 6)]
    calc
      _ = u i ^ 2 * (t ^ 2)^3 := by ring
      _ ≤ u i ^ 2 * (u i ^ 2)^3 := by gcongr
      _ = u i ^ 8 := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun j => u j ^8) (fun _ _ => by positivity)
            (Finset.mem_univ _)
  have he : P.E (fun w => ∑ i, z w i ^ 8) ≤ t ^ 8 := by
    rw [Law.sum]
    refine le_trans (Finset.sum_le_sum (fun i _ => h i)) ?_
    simpa using hn
  refine le_trans (P.mono (fun w => upper (z w))) ?_
  simp only [mul_comm _ (R x), div_eq_inv_mul]
  rw [Law.mul, Law.add, Law.const, Law.mul]
  apply mul_le_mul_of_nonneg_left _ (Rnn _)
  calc
    _ ≤ t ^ 2 + (t ^ 6)⁻¹ * t ^ 8 := by gcongr
    _ = _ := by field_simp; ring

lemma gainsBdd (x : Fin n → B) : BddAbove (gains x) := by
  have h : (n : ℝ) ≤ (n + 1 : ℝ)^8 := by
    have hn := pow_le_pow_right₀ (show (1:ℝ) ≤ n+1 by simp) (show 1 ≤ 8 by decide)
    rw [pow_one] at hn
    exact le_trans (by linarith : (n:ℝ) ≤ n+1) hn
  exact ⟨_, fun _ ha => crude x (by positivity) h ha⟩

lemma Ann (x : Fin n → B) : 0 ≤ A x := le_csSup (gainsBdd x) (gains0 x)

lemma estimate (x : Fin n → B) (P : Law Ω) (z : Ω → Fin n → ℝ) {a : ℝ}
    (ha : 0 < a) (h : ∀ i, P.E (fun w => z w i ^ 8) ≤ a^8) :
    P.E (fun w => R (fun i => z w i • x i)) ≤ a^2 * A x := by
  let v (w : Ω) (i : Fin n) := (a⁻¹ * z w i)
  have he (i) : P.E (fun w => v w i ^ 8) ≤ 1 := by
    simp only [v,mul_pow,inv_pow]
    rw [Law.mul, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
    exact h i
  have hu : P.E (fun w => R (fun i => v w i • x i)) ≤ A x :=
    le_csSup (gainsBdd x) ⟨Ω,inferInstance,P,v,he,rfl⟩
  simp only [v, mul_smul, Rscale] at hu
  rw [Law.mul,inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity),mul_comm] at hu
  exact hu
end

/-! ### Independent resampling and removal of ties -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}

lemma Law.resample (P : Law Ω) (j : Fin m) (f : (Fin m → Ω) → ℝ) :
    let Q := product (fun _ : Fin m => P)
    Q.E f = P.E (fun u => Q.E (fun w => f (Function.update w j u))) := by
  intro Q
  let S : Ω × (Fin m → Ω) → Ω × (Fin m → Ω) :=
    fun p => (p.2 j, Function.update p.2 j p.1)
  have hi : Function.Involutive S := by
    intro p
    simp [S]
  let e := hi.toPerm
  have he : (∑ p : Ω × (Fin m → Ω), P.p p.1 * (Q.p p.2 * f p.2)) =
      ∑ p : Ω × (Fin m → Ω), P.p p.1 * (Q.p p.2 * f (Function.update p.2 j p.1)) := by
    apply Fintype.sum_equiv e
    rintro ⟨u,w⟩
    change P.p u * (Q.p w * f w) = P.p (w j) * (Q.p (Function.update w j u) *
      f (Function.update (Function.update w j u) j (w j)))
    have hh : Q.p (Function.update w j u) =
        P.p u * ∏ k ∈ Finset.univ.erase j, P.p (w k) := by
      change ∏ k, P.p (Function.update w j u k) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
      exact congrArg (P.p u * ·) (Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1])
    have hh' : Q.p w = P.p (w j) * ∏ k ∈ Finset.univ.erase j, P.p (w k) :=
      (Finset.mul_prod_erase _ (fun k => P.p (w k)) (Finset.mem_univ j)).symm
    rw [hh,hh']
    simp
    ring
  simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, P.mass, one_mul, E]
    using he

def tail (K y : ℝ) : ℝ := if K < |y| then y else 0
def keep (K : ℝ) (z : Ω → Fin n → ℝ) (w : Fin m → Ω) (j : Fin m) (i : Fin n) : ℝ :=
  if ∀ k, k ≠ j → |z (w k) i| ≤ K then 1 else 0

def part (K : ℝ) (z : Ω → Fin n → ℝ) (w : Fin m → Ω) (j : Fin m) (i : Fin n) : ℝ :=
  keep K z w j i * tail K (z (w j) i)

lemma stays (P : Law Ω) {z : Ω → Fin n → ℝ}
    (h : ∀ i, P.E (fun u => z u i ^ 8) ≤ 1) (j : Fin m) (i : Fin n)
    {K : ℝ} (hK : 0 < K) (hm : 2 * (m:ℝ) ≤ K^8) :
    (1/2 : ℝ) ≤ (product (fun _ : Fin m => P)).E (fun w => keep K z w j i) := by
  let Q := product (fun _ : Fin m => P)
  have he : Q.E (fun w => ∑ k, z (w k) i ^ 8) ≤ (m : ℝ) := by
    rw [Law.sum]
    calc
      _ = ∑ _ : Fin m, P.E (fun u => z u i ^ 8) := Finset.sum_congr rfl fun k _ =>
        Law.coord _ k (fun u => z u i ^ 8)
      _ ≤ ∑ _ : Fin m, (1:ℝ) := Finset.sum_le_sum fun _ _ => h i
      _ = _ := by simp
  have ht : Q.E (fun w => K^8 - K^8 * keep K z w j i) ≤
      Q.E (fun w => ∑ k, z (w k) i ^ 8) := by
    apply Q.mono
    intro w
    unfold keep
    split
    · simp only [mul_one,sub_self]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · rename_i hn
      push Not at hn
      obtain ⟨k,_,hk⟩ := hn
      rw [mul_zero,sub_zero]
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => z (w l) i ^ 8)
        (fun _ _ => by positivity) (Finset.mem_univ k))
      have ht' := pow_le_pow_left₀ hK.le hk.le 8
      simpa only [show ∀ x : ℝ, |x|^8 = x^8 from fun x => (show Even (8:ℕ) by decide).pow_abs x] using ht'
  rw [Law.sub, Law.const, Law.mul] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hK 8)
  change K^8 * (1/2) ≤ K^8 * Q.E _
  linarith

end

/-! ### Lower and upper estimates after making supports disjoint -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}

lemma tail_lower (P : Law Ω) {z : Ω → Fin n → ℝ} (x : Fin n → B)
    (h : ∀ i, P.E (fun u => z u i ^ 8) ≤ 1) (j : Fin m)
    {K : ℝ} (hK : 0 < K) (hm : 2 * (m:ℝ) ≤ K^8) :
    P.E (fun u => R (fun i => tail K (z u i) • x i)) ≤
      4 * (product (fun _ : Fin m => P)).E
        (fun w => R fun i => part K z w j i • x i) := by
  let Q := product (fun _ : Fin m => P)
  rw [P.resample j, ← Law.mul]
  apply Law.mono
  intro u
  let a i := Q.E (fun w => keep K z w j i)
  let y (i : Fin n) := tail K (z u i) • x i
  have ha (i) : 1/2 ≤ a i := stays P h j i hK hm
  have hr : R (fun i => a i • y i) ≤
      Q.E (fun w => R (fun i => part K z (Function.update w j u) j i • x i)) := by
    refine le_trans ?_ (Rjensen Q (fun w i => part K z (Function.update w j u) j i • x i))
    suffices H : ∀ i, ∑ w, Q.p w • part K z (Function.update w j u) j i • x i =
        a i • y i by simp only [H, le_refl]
    intro i
    have hh (w : Fin m → Ω) : keep K z (Function.update w j u) j i = keep K z w j i := by
      unfold keep
      suffices (∀ k, k ≠ j → |z (Function.update w j u k) i| ≤ K) ↔
          (∀ k, k ≠ j → |z (w k) i| ≤ K) by simp only [this]
      exact forall_congr' fun k => by by_cases hk : k = j <;> simp [hk]
    simp only [part,hh,Function.update_self,mul_smul,a,E,y, Finset.sum_smul]
  have hc : ∀ i, |(a i)⁻¹| ≤ 2 := by
    intro i
    rw [abs_inv, abs_of_pos (show 0 < a i by linarith [ha i]),inv_le_comm₀ (by linarith [ha i]) (by norm_num)]
    linarith [ha i]
  have hf := Rscaled (fun i => a i • y i) (by norm_num : (0:ℝ)<2) hc
  have hn (i) : a i ≠ 0 := by linarith [ha i]
  simp only [smul_smul, inv_mul_cancel₀ (hn _), one_smul] at hf
  norm_num at hf
  exact hf.trans (mul_le_mul_of_nonneg_left hr (by norm_num))

omit [Fintype Ω] in
lemma part_bound (z : Ω → Fin n → ℝ) (w : Fin m → Ω) (e : Fin m → Bool)
    (i : Fin n) (K : ℝ) : (∑ j, sgn (e j) * part K z w j i)^8 ≤ ∑ j, z (w j) i ^ 8 := by
  by_cases h : ∀ j, part K z w j i = 0
  · simp only [h, mul_zero, Finset.sum_const_zero, zero_pow (by decide : (8:ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => by positivity
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hp : ∀ k, k ≠ j → |z (w k) i| ≤ K := by
    by_contra hn
    simp [part,keep,hn] at hj
  rw [Finset.sum_eq_single j]
  · have hk : K < |z (w j) i| := by
      by_contra hn
      simp [part,tail,hn] at hj
    have hs : sgn (e j) ^ 8 = 1 := by cases h : e j <;> norm_num [sgn]
    rw [part,keep,if_pos hp,one_mul,tail,if_pos hk,mul_pow,hs,one_mul]
    exact Finset.single_le_sum (f := fun k => z (w k) i ^8)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  · intro k _ hkj
    simp [part,tail,not_lt.mpr (hp k hkj)]
  · simp

lemma array_mix (x : Fin n → B) (d : Fin m → Fin n → ℝ)
    (e : Fin m → Bool) (a : Fin n → Bool) :
    val (fun j => val (fun i => d j i • x i) a) e =
      val (fun i => (∑ j, sgn (e j) * d j i) • x i) a := by
  simp only [val, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_smul,mul_left_comm]

end

/-! ### Absorbing the tail and transferring the cotype inequality -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}

lemma block_upper (x : Fin n → B) (P : Law Ω) {z : Ω → Fin n → ℝ}
    (h : ∀ i, P.E (fun u => z u i ^ 8) ≤ 1) (K : ℝ)
    {t D : ℝ} (ht : 0 < t) (hd : 0 ≤ D)
    (htm : (m:ℝ) ≤ t^8)
    (hD : ∀ y : Fin m → B, ∑ j, ‖y j‖^2 ≤ D * R y) :
    (product (fun _ : Fin m => P)).E
        (fun w => ∑ j, R fun i => part K z w j i • x i) ≤ D * (t^2 * A x) := by
  let Q := product (fun _ : Fin m => P)
  let Y (w : Fin m → Ω) j i := part K z w j i • x i
  let b (w : Fin m → Ω) (e : Fin m → Bool) (i : Fin n) :=
    ∑ j, sgn (e j) * part K z w j i
  have h1 (e : Fin m → Bool) (i : Fin n) : Q.E (fun w => b w e i ^ 8) ≤ t^8 := by
    refine le_trans (Q.mono (fun w => part_bound z w e i K)) ?_
    rw [Law.sum]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun j _ => (Law.coord (fun _ : Fin m => P) j (fun u => z u i ^ 8)).trans_le (h i))) ?_
    simpa using htm
  have he (w : Fin m → Ω) :
      ∑ j, R (Y w j) ≤ D * (signs m).E (fun e => R (fun i => b w e i • x i)) := by
    have hu := (signs n).mono (fun a => hD (fun j => val (Y w j) a))
    rw [Law.sum, Law.mul] at hu
    unfold R at *
    rw [Law.swap (signs n) (signs m)] at hu
    simpa only [Y,array_mix,b] using hu
  refine le_trans (Q.mono he) ?_
  rw [Law.mul, Law.swap]
  apply mul_le_mul_of_nonneg_left _ hd
  refine le_trans ((signs m).mono (g := fun _ => t^2 * A x)
    (fun e => estimate x Q (fun w => b w e) ht (h1 e))) ?_
  simp

lemma sparse (x : Fin n → B) {t D K : ℝ} (ht : 0 < t) (hd : 0 ≤ D)
    (htm : (m:ℝ) ≤ t^8) (hm : 0 < (m:ℝ))
    (hD : ∀ y : Fin m → B, ∑ j, ‖y j‖^2 ≤ D * R y)
    (hK : 0 < K) (hmK : 2 * (m:ℝ) ≤ K^8) (hs : 16*D*t^2 ≤ (m:ℝ)) :
    A x ≤ 4*K^2 * R x := by
  suffices hh : A x ≤ 2*K^2*R x + A x / 2 by linarith
  apply csSup_le ⟨0,gains0 x⟩
  rintro a ⟨Ω,inst,P,z,h,rfl⟩
  let Z (u : Ω) i := tail K (z u i) • x i
  let Q := product (fun _ : Fin m => P)
  have he : (m:ℝ) * P.E (fun u => R (Z u)) ≤ 4 * (D * (t^2 * A x)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (block_upper x P h K ht hd htm hD) (by norm_num))
    rw [Law.sum, Finset.mul_sum]
    have hl := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => tail_lower P x h (j : Fin m) hK hmK)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hl
  have hh : P.E (fun u => R (Z u)) ≤ A x / 4 := by
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_right hs (Ann x)]
  have hr (u : Ω) : R (fun i => z u i • x i) ≤ 2 * (K^2 * R x) + 2 * R (Z u) := by
    let c i := z u i - tail K (z u i)
    have hc (i) : |c i| ≤ K := by
      unfold c tail
      split
      · simp [hK.le]
      · rename_i h
        simpa using not_lt.mp h
    have heq : (fun i => z u i • x i) = (fun i => c i • x i + Z u i) := by
      ext i
      simp only [c,sub_smul,Z,sub_add_cancel]
    rw [heq]
    exact (Rsplit _ _).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (Rscaled x hK hc) (by norm_num)) _)
  refine le_trans (P.mono hr) ?_
  rw [Law.add,Law.const,Law.mul]
  linarith

theorem arrays (hB : ¬ HasCotype2 B) (C : ℝ) (hc : 0 < C) :
    ∃ (n : ℕ) (x : Fin n → B), C*A x < ∑ i, ‖x i‖^2 := by
  by_contra! h
  obtain ⟨q,hq⟩ := exists_nat_gt (32*C+1)
  let t : ℝ := q
  let m := q^8
  have ht1 : 1 ≤ t := by unfold t;linarith
  have ht : 0 < t := by linarith
  have he : (m : ℝ) = t^8 := by simp [m,t]
  let D := C*(2*t^2)
  have hD (y : Fin m → B) : ∑ j, ‖y j‖^2 ≤ D * R y := by
    refine (h m y).trans ?_
    unfold D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (csSup_le ⟨0,gains0 y⟩ (fun _ => crude y ht he.le)) hc.le
  have hs : 16*D*t^2 ≤ (m:ℝ) := by
    rw [he]
    calc
      _ = 32*C*t^4 := by unfold D;ring
      _ ≤ t^4*t^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hi := pow_le_pow_right₀ ht1 (by decide : 1 ≤ 4)
        rw [pow_one] at hi
        change 32*C ≤ t^4
        exact le_trans (by change 32*C ≤ (q:ℝ);linarith) hi
      _ = _ := by ring
  apply hB
  refine ⟨C*(4*(2*t)^2), fun n x => ?_⟩
  have hK : 2 * (m:ℝ) ≤ (2*t)^8 := by
    rw [mul_pow,he]
    gcongr
    norm_num
  have ha := sparse x ht (show 0 ≤ D by unfold D;positivity) he.le
    (by rw [he]; positivity) hD (by positivity : 0 < 2*t) hK hs
  have hd := (h n x).trans (mul_le_mul_of_nonneg_left ha hc.le)
  rw [← mul_assoc] at hd
  simpa only [R,signsE,val,sgn] using hd
end

/-! ### A scalar moment inequality -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
def iid (P : Law Ω) (m : ℕ) := product (fun _ : Fin m => P)
def total (X : Ω → ℝ) (w : Fin m → Ω) := ∑ i, X (w i)
lemma iid_split (P : Law Ω) (X : Ω → ℝ) (f : ℝ → ℝ) :
    (iid P (m+1)).E (fun w => f (total X w)) =
      (iid P m).E (fun w => P.E (fun u => f (total X w + X u))) := by
  let e : (Fin (m+1) → Ω) ≃ (Fin m → Ω) × Ω :=
    { toFun := fun w => (fun i => w i.succ, w 0)
      invFun := fun a => Fin.cons a.2 a.1
      left_inv := fun w => by funext i;cases i using Fin.cases <;> simp
      right_inv := fun a => by simp }
  simp only [E,Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun w u =>
    (iid P m).p w * (P.p u * f (total X w + X u)))]
  apply Fintype.sum_equiv e
  intro w
  simp [iid,product,Fin.prod_univ_succ,total,Fin.sum_univ_succ,e,mul_comm,mul_left_comm,mul_assoc,add_comm]
lemma p8 (a b : ℝ) :
    (a+b)^8 ≤ a^8 + 8*a^7*b + 256*(a^6*b^2 + b^8) := by
  have aux (k : ℕ) (hk : k ≤ 6) : a^(6-k)*b^(k+2) ≤ a^6*b^2 + b^8 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_pow, abs_pow]
    rcases le_total |a| |b| with h|h
    · calc
        _ ≤ |b|^(6-k)*|b|^(k+2) := by gcongr
        _ = b^8 := by rw [← pow_add,show 6-k+(k+2)=8 by omega, (show Even (8:ℕ) by decide).pow_abs]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · calc
        _ = |a|^(6-k) * (|b|^k*|b|^2) := by rw [pow_add]
        _ ≤ |a|^(6-k) * (|a|^k*|b|^2) := by gcongr
        _ = a^6*b^2 := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk,
          (show Even (6:ℕ) by decide).pow_abs,sq_abs]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have a0 := aux 0 (by decide); have a1 := aux 1 (by decide)
  have a2 := aux 2 (by decide); have a3 := aux 3 (by decide)
  have a4 := aux 4 (by decide); have a5 := aux 5 (by decide)
  have a6 := aux 6 (by decide)
  norm_num at a0 a1 a2 a3 a4 a5 a6
  linarith [show 0 ≤ a^6*b^2+b^8 by positivity]

lemma young8 (a t : ℝ) (ht : 0 < t) :
    256*a^6 ≤ a^8/t + 256^4*t^3 := by
  rcases le_total (a^2) (256*t) with h|h
  · have hh := pow_le_pow_left₀ (sq_nonneg _) h 3
    linarith [show 0 ≤ a^8/t by positivity]
  · have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ a^6)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [le_div_iff₀ ht]
    linarith
end

/-! ### Uniform eventual eighth moments and averaging signs -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
lemma eventual8 (P : Law Ω) (X : Ω → ℝ)
    (h0 : P.E X = 0) (h2 : P.E (fun u => X u ^ 2) ≤ 1) :
    ∀ᶠ m : ℕ in atTop, (iid P m).E (fun w => ((Real.sqrt m)⁻¹ * total X w) ^ 8) ≤ 32^8 := by
  let c := 1 + P.E (fun u => X u ^ 8)
  have hc : 1 ≤ c := le_add_of_nonneg_right (P.nn fun _ => by positivity)
  have hc' : 0 < c := by linarith
  have inc (a t : ℝ) (ht : c ≤ t) :
      P.E (fun u => (a + X u)^8) ≤ a^8 + t⁻¹*a^8 + 5000000000*t^3 := by
    have ht1 : 1 ≤ t := le_trans hc ht
    have ht0 : 0 < t := by linarith
    have hh := P.mono (fun u => p8 a (X u))
    rw [Law.add,Law.add,Law.const,Law.mul,h0,mul_zero,add_zero,Law.mul,Law.add,Law.mul] at hh
    have hw : P.E (fun u => X u ^ 8) ≤ t^3 :=
      (show _ ≤ t from le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) ht).trans
        (by simpa using pow_le_pow_right₀ ht1 (by decide : 1 ≤ 3))
    have hj := young8 a t ht0
    rw [div_eq_inv_mul] at hj
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a^6),pow_pos ht0 3]
  have aux (k : ℕ) :
      (iid P k).E (fun w => total X w ^ 8) ≤ 5000000000 * (k + c)^4 := by
    induction k with
    | zero =>
      simp [total]
      positivity
    | succ k ih =>
      rw [iid_split P X (fun a => a ^ 8)]
      have hl : c ≤ (k:ℝ)+c := le_add_of_nonneg_left (by positivity)
      refine le_trans ((iid P k).mono (fun w => inc (total X w) _ hl)) ?_
      rw [Law.add, Law.add, Law.mul, Law.const]
      have hkp : 0 < (k:ℝ)+c := by linarith
      have hh := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hkp.le)
      rw [show ((k:ℝ)+c)⁻¹ * (5000000000 * ((k:ℝ)+c)^4) = 5000000000 * ((k:ℝ)+c)^3 by
        field_simp] at hh
      push_cast
      linarith [sq_nonneg ((k:ℝ)+c), pow_pos hkp 3]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with m hm
  have hp : (0:ℝ) < m := hc'.trans_le hm
  simp only [mul_pow, inv_pow]
  rw [Law.mul, ← div_eq_inv_mul,show Real.sqrt m ^ 8 = (m:ℝ)^4 by
    rw [show (8:ℕ) = 2*4 by decide, pow_mul,Real.sq_sqrt hp.le],div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)+c)
    (by linarith : (m:ℝ)+c ≤ 2*m) 4
  linarith [aux m,pow_pos hp 4]

lemma flip_average (P : Law Ω) (x : Fin n → B) (z : Ω → Fin n → ℝ)
    (flip : (Fin n → Bool) → Ω ≃ Ω)
    (mass : ∀ e w, P.p (flip e w) = P.p w)
    (sign : ∀ e w i, z (flip e w) i = sgn (e i) * z w i) :
    P.E (fun w => ‖∑ i, z w i • x i‖ ^ 2) =
      P.E (fun w => R fun i => z w i • x i) := by
  unfold R
  rw [Law.swap]
  conv_lhs => rw [← Law.const (signs n) (P.E _)]
  apply congrArg (signs n).E
  funext e
  apply Fintype.sum_equiv (flip e).symm
  intro w
  obtain ⟨v,rfl⟩ := (flip e).surjective w
  simp only [mass, sign, Equiv.symm_apply_apply, val, mul_smul]
end

/-! ### A finite block with a rare large jump -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
def avg (Y : Ω → B) (w : Fin m → Ω) :=
    (Real.sqrt m)⁻¹ • ∑ j, Y (w j)

abbrev Atom (n : ℕ) := Fin n × Bool × Bool

open Classical in
structure Block (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (L : ℕ) (M δ : ℝ) where
  n : ℕ
  p : Law (Atom n)
  y : Atom n → B
  range : ∀ w, y w = 0 ∨ ‖y w‖ = M
  chance : p.E (fun w => if y w = 0 then 0 else 1) = (4 * L : ℝ)⁻¹
  small : ∀ᶠ m : ℕ in atTop, (iid p m).E (fun w => ‖avg y w‖^2) ≤ δ

lemma finite_small (x : Fin n → B) (P : Law Ω) (z : Ω → Fin n → ℝ)
    (flip : (Fin n → Bool) → Ω ≃ Ω)
    (mass : ∀ e w, P.p (flip e w) = P.p w)
    (sign : ∀ e w i, z (flip e w) i = sgn (e i) * z w i)
    (h0 : ∀ i, P.E (fun w => z w i) = 0)
    (h2 : ∀ i, P.E (fun w => z w i ^ 2) ≤ 1) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, (iid P m).E (fun w =>
      ‖avg (fun a => c • ∑ i, z a i • x i) w‖^2) ≤ c^2 * (32^2 * A x) := by
  filter_upwards [eventually_all.mpr (fun i => eventual8 P (fun w => z w i) (h0 i) (h2 i))]
    with m hm
  let Z (w : Fin m → Ω) (i : Fin n) := (Real.sqrt m)⁻¹ * total (fun a => z a i) w
  let U (e : Fin n → Bool) : (Fin m → Ω) ≃ (Fin m → Ω) :=
    Equiv.piCongrRight fun _ => flip e
  have hp (e) (w) : (iid P m).p (U e w) = (iid P m).p w := by
    simp [iid,product,U,mass]
  have hs (e) (w) (i) : Z (U e w) i = sgn (e i) * Z w i := by
    simp [Z,total,U,sign,← Finset.mul_sum,mul_left_comm]
  have he (w : Fin m → Ω) : avg (fun a => c • ∑ i, z a i • x i) w =
      c • ∑ i, Z w i • x i := by
    simp only [avg,Z,total,Finset.smul_sum,mul_smul,Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [smul_comm c (Real.sqrt m)⁻¹]
  simp only [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [Law.mul,flip_average (iid P m) x Z U hp hs]
  exact mul_le_mul_of_nonneg_left (estimate x _ Z (by norm_num : (0:ℝ) < 32) hm) (sq_nonneg _)

set_option maxHeartbeats 1500000 in
lemma make_block (hB : ¬ HasCotype2 B) (L : ℕ) (hL : 0 < L)
    (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) :
    Nonempty (Block B L M δ) := by
  classical
  obtain ⟨n,x,hx⟩ := arrays hB (M^2 * 32^2 / δ) (by positivity)
  let S := ∑ i, ‖x i‖^2
  have hS : 0 < S := lt_of_le_of_lt (mul_nonneg (by positivity) (Ann x)) hx
  let D := 4 * (L:ℝ)
  have hD : 1 ≤ D := by
    unfold D
    have : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    linarith
  have hd : 0 < D := by linarith
  let r := Real.sqrt (D*S)
  have hr : r ^ 2 = D*S := Real.sq_sqrt (by positivity)
  have hr' : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let p : Atom n → ℝ := fun w =>
    (‖x w.1‖^2/S) * (if w.2.1 then D⁻¹ else 1-D⁻¹) / 2
  have hsum : ∑ i, ‖x i‖^2 / S = 1 := by rw [← Finset.sum_div];exact div_self hS.ne'
  let P : Law (Atom n) :=
    { p := p
      pos := fun w => by
        have hn : 0 ≤ 1-D⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)
        unfold p
        split <;> positivity
      mass := by
        rw [Fintype.sum_prod_type, ← hsum]
        apply Finset.sum_congr rfl
        intro i _
        simp [p,Fintype.sum_prod_type]
        ring }
  let z : Atom n → Fin n → ℝ := fun w i =>
    if w.1 = i ∧ w.2.1 then sgn w.2.2 * (r / ‖x i‖) else 0
  let flip (e : Fin n → Bool) : Atom n ≃ Atom n :=
    { toFun := fun w => (w.1,w.2.1,if e w.1 then w.2.2 else !(w.2.2))
      invFun := fun w => (w.1,w.2.1,if e w.1 then w.2.2 else !(w.2.2))
      left_inv := fun w => by cases h : e w.1 <;> simp [h]
      right_inv := fun w => by cases h : e w.1 <;> simp [h] }
  have hm (e w) : P.p (flip e w) = P.p w := rfl
  have hs (e w i) : z (flip e w) i = sgn (e i) * z w i := by
    rcases w with ⟨j,b,t⟩
    by_cases h : j = i
    · subst j
      cases b <;> cases t <;> cases he : e i <;> simp [z,flip,sgn,he]
    · simp [z,flip,h]
  have h0 (i) : P.E (fun w => z w i) = 0 := by
    simp [E,P,p,Fintype.sum_prod_type,z,sgn]
  have h2 (i) : P.E (fun w => z w i ^ 2) ≤ 1 := by
    unfold E
    rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp [P,p,Fintype.sum_prod_type,z,sgn]
      by_cases hv : ‖x i‖ = 0
      · simp [hv]
      field_simp
      nlinarith
    · intro j _ hj
      simp [z,hj]
    · simp
  let y (w : Atom n) := (M / r) • ∑ i, z w i • x i
  have yn (i : Fin n) (b t : Bool) : ‖y (i,b,t)‖ =
      if b ∧ x i ≠ 0 then M else 0 := by
    unfold y
    rw [Finset.sum_eq_single i]
    · cases b <;> simp [z,norm_smul,abs_of_pos hM,abs_of_pos hr',Real.norm_eq_abs]
      have hsg : |sgn t| = 1 := by cases t <;>simp [sgn]
      rw [hsg]
      by_cases hn : x i = 0
      · simp [hn]
      · simp [hn];field_simp
    · intro j _ hj
      simp [z,Ne.symm hj]
    · simp
  refine ⟨n,P,y,?_,?_,?_⟩
  · rintro ⟨i,b,t⟩
    rw [← norm_eq_zero,yn]
    split <;> simp
  · unfold E
    rw [Fintype.sum_prod_type]
    change _ = D⁻¹
    conv_rhs => rw [← one_mul (D⁻¹),← hsum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = 0
    · simp [P,p,h]
    · simp [P,p,Fintype.sum_prod_type,← norm_eq_zero (a := y _),yn,h,hM.ne']
  · filter_upwards [finite_small x P z flip hm hs h0 h2 (M / r)] with m h
    refine h.trans ?_
    rw [div_pow,hr,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ δ * S := by rw [div_mul_eq_mul_div,div_lt_iff₀ hδ] at hx;linarith
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ D-1 by linarith) (mul_pos hδ hS).le]
end

/-! ### Choosing the time scales and defining the process -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}

def dose (k : ℕ) := (1/2 : ℝ)^k
lemma dose_pos (k : ℕ) : 0 < dose k := by unfold dose;positivity
lemma dose_le (k : ℕ) : dose k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma dose_sum : HasSum dose 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at h
  exact h

structure Stage (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ) where
  L : ℕ
  M : ℝ
  T : ℕ
  hL : 0 < L
  hM : 0 < M
  hT : L ≤ T
  b : Block B L M ((dose k)^3)
  bound : ∀ m ≥ T, (iid b.p m).E (fun w => ‖avg b.y w‖^2) ≤ (dose k)^3

def Follows {k j : ℕ} (a : Stage B k) (b : Stage B j) : Prop :=
  a.T < b.L ∧ a.M ≤ b.M ∧ (a.T : ℝ) ≤ dose j / 64 * b.L ∧
  (b.L:ℝ) * (j*a.M+(j:ℝ)+1) ≤ b.M

lemma stages (hB : ¬ HasCotype2 B) :
    ∃ b : ∀ k, Stage B k, ∀ k, Follows (b k) (b (k+1)) := by
  have h (k t : ℕ) (u : ℝ) :
      ∃ s : Stage B k, t < s.L ∧ u ≤ s.M ∧ (t:ℝ) ≤ dose k / 64 * s.L ∧
        (s.L:ℝ)*(k*u + (k:ℝ)+1) ≤ s.M := by
    have ep := dose_pos k
    obtain ⟨L,hL⟩ := exists_nat_gt (max (t:ℝ) ((t:ℝ)/(dose k/64)))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hL
    have hlt : t < L := by exact_mod_cast ha
    have hp : 0 < L := by omega
    let M := max (|u|+1) ((L:ℝ)*(k*u + (k:ℝ)+1))
    have hm : 0 < M := lt_max_of_lt_left (by positivity)
    obtain ⟨b⟩ := make_block hB L hp M (dose k ^ 3) hm (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 b.small
    refine ⟨⟨L,M,max N L,hp,hm,le_max_right _ _,b,fun m h' =>
      hN m ((le_max_left _ _).trans h')⟩,hlt,?_,?_,le_max_right _ _⟩
    · exact le_trans (by linarith [le_abs_self u]) (le_max_left _ _)
    · rw [div_lt_iff₀ (by positivity),mul_comm] at hb
      exact hb.le
  let f (k t : ℕ) (u : ℝ) := (h k t u).choose
  let b : ∀ k, Stage B k := Nat.rec (motive := Stage B) (f 0 0 0)
    (fun k a => f (k+1) a.T a.M)
  exact ⟨b, fun k => (h (k+1) (b k).T (b k).M).choose_spec⟩

namespace Stage
variable {k : ℕ}
abbrev Space (s : Stage B k) := Atom s.b.n
abbrev Row (s : ∀ k, Stage B k) := ∀ j, (s j).Space
abbrev World (s : ∀ k, Stage B k) := ℕ → Row s

variable (s : ∀ k, Stage B k)

def trials (m j : ℕ) (w : World s) : Fin m → (s j).Space := fun i => w i.val j
def value (j i : ℕ) (w : World s) := (s j).b.y (w i j)
def sums (m j : ℕ) (w : World s) := avg (s j).b.y (trials s m j w)

def sample (v : Row s) := ∑' j, (s j).b.y (v j)
def process (i : ℕ) (w : World s) := sample s (w i)
def cut (m k : ℕ) (w : World s) := ∑ j ∈ Finset.range (k+1), sums s m j w

def spill (m j : ℕ) := {w : World s | ∃ i : Fin m, value s j i.val w ≠ 0}
def late (m k : ℕ) := ⋃ j : ℕ, spill s m (j+(k+1))

lemma agrees (m k : ℕ) (w : World s) (h : w ∉ late s m k) :
    normSum (process s) m w = cut s m k w := by
  have hw (i : Fin m) : process s i.val w =
      ∑ j ∈ Finset.range (k+1), value s j i.val w := by
    refine tsum_eq_sum (s := Finset.range (k+1)) (f := fun j => value s j i.val w) ?_
    intro j hj
    by_contra ht
    apply h
    refine Set.mem_iUnion.mpr ⟨j-(k+1),?_⟩
    rw [Nat.sub_add_cancel (by simpa using hj)]
    exact ⟨i,ht⟩
  unfold normSum cut
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [hw,Finset.smul_sum,sums,avg]
  rw [Finset.sum_comm]
  rfl
end Stage
end

/-! ### The product probability space -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
def Law.measure [MeasurableSpace Ω] (P : Law Ω) : Measure Ω :=
  (PMF.ofFintype (fun w => ENNReal.ofReal (P.p w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.pos i), P.mass, ENNReal.ofReal_one])).toMeasure
instance prob_law [MeasurableSpace Ω] (P : Law Ω) : IsProbabilityMeasure P.measure := by
  unfold Law.measure
  infer_instance
lemma Law.atom [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Law Ω) (w : Ω) :
    P.measure {w} = ENNReal.ofReal (P.p w) := by
  unfold Law.measure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

lemma finite_event [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Law Ω)
    {X : Type} [MeasurableSpace X] {μ : Measure X} {Y : X → Ω} (hY : Measurable Y)
    (he : Measure.map Y μ = P.measure) (s : Set Ω) [DecidablePred (· ∈ s)] :
    μ.real (Y ⁻¹' s) = P.E (fun w => if w ∈ s then 1 else 0) := by
  classical
  have hs : MeasurableSet s := (Set.toFinite s).measurableSet
  rw [Measure.real_def, ← Measure.map_apply hY hs, he]
  have hsum : P.measure s = ∑ w, if w ∈ s then P.measure {w} else 0 := by
    have hu : s = ⋃ w ∈ Finset.univ.filter (· ∈ s), {w} := by ext; simp
    conv_lhs => rw [hu]
    rw [← Finset.sum_filter,measure_biUnion_finset]
    · intro i _ j _ hij
      simpa using hij
    · exact fun _ _ => measurableSet_singleton _
  rw [hsum,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ s <;> simp [hw,P.atom,ENNReal.toReal_ofReal (P.pos w)]
  · intro w _
    split <;> finiteness

namespace Stage
variable (s : ∀ k, Stage B k)
def rowLaw : Measure (Row s) := Measure.infinitePi (fun j => (s j).b.p.measure)
instance row_prob : IsProbabilityMeasure (rowLaw s) := by unfold rowLaw; infer_instance
def law : Measure (World s) := Measure.infinitePi (fun _ : ℕ => rowLaw s)
instance law_prob : IsProbabilityMeasure (law s) := by unfold law; infer_instance

lemma trials_distrib (m j : ℕ) :
    Measure.map (trials s m j) (law s) = (iid (s j).b.p m).measure := by
  let g (i : ℕ) (w : World s) := w i j
  have hind : iIndepFun g (law s) := iIndepFun_infinitePi
    (X := fun _ : ℕ => fun v : Row s => v j) (fun _ => measurable_pi_apply _)
  have he (i : ℕ) : Measure.map (g i) (law s) = (s j).b.p.measure := by
    change Measure.map ((fun v : Row s => v j) ∘ (fun w : World s => w i)) (law s) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
    simp only [law, rowLaw, Measure.infinitePi_map_eval]
  have ht := hind.precomp (g := fun i : Fin m => i.val) Fin.val_injective
  have hm := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin m => ((measurable_pi_apply j).comp
      (measurable_pi_apply i.val) : Measurable (g i.val)).aemeasurable)).mp ht
  change Measure.map (trials s m j) (law s) = Measure.pi (fun i : Fin m => Measure.map (g i.val) (law s)) at hm
  simp only [he] at hm
  refine hm.trans ?_
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.pi_singleton, Law.atom]
  simp only [Law.atom,iid,product]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (s j).b.p.pos _)]

lemma trials_meas (m j : ℕ) : Measurable (trials s m j) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply i.val)
lemma event (m j : ℕ) (U : Set (Fin m → (s j).Space)) [DecidablePred (· ∈ U)] :
    (law s).real (trials s m j ⁻¹' U) = (iid (s j).b.p m).E (fun w => if w ∈ U then 1 else 0) :=
  finite_event _ (trials_meas s m j) (trials_distrib s m j) U

variable [CompleteSpace B] [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
lemma sample_meas : Measurable (sample s) :=
  Measurable.tsum (fun j => (measurable_of_finite (s j).b.y).comp (measurable_pi_apply j))
lemma proc_meas (i : ℕ) : Measurable (process s i) :=
  (sample_meas s).comp (measurable_pi_apply i)
lemma proc_iid : iIndepFun (process s) (law s) :=
  iIndepFun_infinitePi (X := fun _ : ℕ => sample s) (fun _ => sample_meas s)
lemma proc_eq (i : ℕ) : IdentDistrib (process s i) (process s 0) (law s) (law s) where
  aemeasurable_fst := (proc_meas s i).aemeasurable
  aemeasurable_snd := (proc_meas s 0).aemeasurable
  map_eq := by
    change Measure.map (sample s ∘ (fun w : World s => w i)) (law s) =
      Measure.map (sample s ∘ (fun w : World s => w 0)) (law s)
    rw [← Measure.map_map (sample_meas s) (measurable_pi_apply i),
        ← Measure.map_map (sample_meas s) (measurable_pi_apply (0:ℕ))]
    simp only [law, Measure.infinitePi_map_eval]
end Stage
end

/-! ### Exactly one large jump has probability at least 3/16 -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
open Classical
def hit (Y : Ω → B) (w : Fin m → Ω) : Finset (Fin m) :=
  Finset.univ.filter fun i => Y (w i) ≠ 0

def coin (Y : Ω → B) (u : Ω) : ℝ := if Y u = 0 then 0 else 1

set_option maxHeartbeats 600000 in
omit [NormedSpace ℝ B] in
lemma one_hit (P : Law Ω) (Y : Ω → B) (hm : 0 < m)
    (hp : P.E (coin Y) = (4 * m : ℝ)⁻¹) :
    3/16 ≤ (iid P m).E (fun w => if (hit Y w).card = 1 then 1 else 0) := by
  let p := (4*m:ℝ)⁻¹
  let cost (w : Fin m → Ω) (j : Fin m) :=
    ∏ k, if k = j then coin Y (w k) else 1 - coin Y (w k)
  have he (j : Fin m) : (iid P m).E (fun w => cost w j) = p * (1-p)^(m-1) := by
    have hu := Law.factor (fun _ : Fin m => P)
      (fun k a => if k = j then coin Y a else 1 - coin Y a)
    refine hu.trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [ite_true,hp]
    apply congrArg (p * ·)
    have h : ∀ k ∈ Finset.univ.erase j,
        P.E (fun a => if k = j then coin Y a else 1 - coin Y a) = 1-p := by
      intro k hk
      simp only [if_neg (Finset.mem_erase.mp hk).1,Law.sub,Law.const,hp,p]
    rw [Finset.prod_congr rfl h]
    simp
  have hc (w : Fin m → Ω) : ∑ j, cost w j ≤ if (hit Y w).card = 1 then 1 else 0 := by
    have h0 (j : Fin m) (hj : hit Y w ≠ {j}) : cost w j = 0 := by
      by_cases h : Y (w j) = 0
      · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coin,h])
      obtain ⟨k,hk,hkj⟩ : ∃ k ∈ hit Y w, k ≠ j := by
        by_contra! hh
        exact hj (Finset.ext fun i => by
          rw [Finset.mem_singleton]
          exact ⟨hh i,fun e => by subst i;simp [hit,h]⟩)
      simp only [hit,Finset.mem_filter] at hk
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [coin,hkj,hk.2])
    split
    · rename_i h
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
      rw [Finset.sum_eq_single j]
      · apply le_of_eq
        apply Finset.prod_eq_one
        intro k _
        by_cases hkj : k = j
        · subst k
          have ht : j ∈ hit Y w := by simp [hj]
          simp only [hit,Finset.mem_filter] at ht
          simp [coin,ht.2]
        · have ht : k ∉ hit Y w := by simp [hj,hkj]
          simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at ht
          simp [coin,hkj,ht]
      · intro k _ hkj
        exact h0 k (by simp [hj,Ne.symm hkj])
      · simp
    · rename_i h
      exact le_of_eq (Finset.sum_eq_zero fun j _ => h0 j
        (fun hj => h (Finset.card_eq_one.mpr ⟨j,hj⟩)))
  refine le_trans ?_ ((iid P m).mono hc)
  rw [Law.sum]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : 0 < p := by unfold p;positivity
  have hp1 : (m:ℝ)*p = 1/4 := by unfold p;field_simp
  have hpt : p ≤ 1/4 := by nlinarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) (m-1)
  have ht : ((m-1:ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  rw [← mul_assoc,hp1]
  rw [← sub_eq_add_neg] at hb
  nlinarith
end

/-! ### Later blocks are unlikely to appear too soon -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
namespace Stage
open Classical
variable (s : ∀ k, Stage B k)
variable (hs : ∀ k, Follows (s k) (s (k+1)))
lemma spill_prob (m j : ℕ) :
    (law s).real (spill s m j) ≤ m * (4*(s j).L:ℝ)⁻¹ := by
  let Y := (s j).b.y
  let U := {a : Fin m → (s j).Space | ∃ i : Fin m, Y (a i) ≠ 0}
  change (law s).real (trials s m j ⁻¹' U) ≤ _
  rw [event]
  have hl (a : Fin m → (s j).Space) :
      (if a ∈ U then (1:ℝ) else 0) ≤ ∑ i, coin Y (a i) := by
    have hn (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ coin Y (a i) := by
      unfold coin;split <;>norm_num
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      exact le_trans (by simp [coin,hi]) (Finset.single_le_sum hn (Finset.mem_univ i))
    · exact Finset.sum_nonneg hn
  refine le_trans (Law.mono _ hl) ?_
  rw [Law.sum]
  have he (i : Fin m) : (iid (s j).b.p m).E (fun w => coin Y (w i)) =
      (4*(s j).L:ℝ)⁻¹ := (Law.coord (fun _ : Fin m => (s j).b.p) i _).trans (s j).b.chance
  simp [he]

include hs in
lemma times : StrictMono (fun j => (s j).T) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact lt_of_lt_of_le (hs i).1 (s (i+1)).hT

include hs in
lemma sizes : StrictMono (fun j => (s j).L) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact lt_of_le_of_lt (s i).hT (hs i).1

include hs in
lemma mags : Monotone (fun j => (s j).M) := by
  apply monotone_nat_of_le_succ
  exact fun i => (hs i).2.1

include hs in
lemma late_prob (k : ℕ) (hm : m ≤ (s k).T) :
    (law s).real (late s m k) ≤ dose k / 64 := by
  have hh (j : ℕ) : (law s).real (spill s m (j+(k+1))) ≤ dose j*(dose k / 128) := by
    refine le_trans (spill_prob s _ _) ?_
    have hl := (s (j+(k+1))).hL
    have hv : (m:ℝ) ≤ ((s (j+k)).T:ℝ) := by
      exact_mod_cast hm.trans ((times s hs).monotone (show k ≤ j+k by omega))
    have hr := (hs (j+k)).2.2.1
    have hq : j + (k+1) = j+k+1 := by omega
    rw [hq]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    refine (hv.trans hr).trans ?_
    rw [show dose (j+k+1) = dose j * dose k * (1/2) by simp [dose,pow_add,pow_succ]]
    have hp := dose_pos j
    have hk := dose_pos k
    nlinarith [show 0 ≤ dose j * dose k * ((s (j+k+1)).L : ℝ) by positivity]
  have hsum : HasSum (fun j => dose j * (dose k / 128)) (dose k / 64) := by
    simpa only [show (2:ℝ) * (dose k /128) = dose k /64 by ring] using
      dose_sum.mul_right (dose k /128)
  have he : law s (late s m k) ≤ ENNReal.ofReal (dose k / 64) := by
    refine le_trans (measure_iUnion_le _) ?_
    conv_rhs => rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (dose_pos j).le (by have := dose_pos k;positivity)) hsum.summable]
    apply ENNReal.tsum_le_tsum
    intro j
    exact (ENNReal.le_ofReal_iff_toReal_le (by finiteness)
      (mul_nonneg (dose_pos j).le (by have := dose_pos k;positivity))).mpr (hh j)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by have := dose_pos k;positivity))
end Stage
end

/-! ### The normalized sums escape every ball at the early times -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
namespace Stage
open Classical
variable (s : ∀ k, Stage B k)
variable (hs : ∀ k, Follows (s k) (s (k+1)))
lemma spike_size (j : ℕ) (w : World s)
    (h : (hit (s j).b.y (trials s (s j).L j w)).card = 1) :
    ‖sums s (s j).L j w‖ = (Real.sqrt (s j).L)⁻¹ * (s j).M := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have hn : (s j).b.y (trials s (s j).L j w i) ≠ 0 := by
    have hi' : i ∈ hit (s j).b.y (trials s (s j).L j w) := by simp [hi]
    simpa [hit] using hi'
  unfold sums avg
  rw [norm_smul,Real.norm_of_nonneg (by positivity),Finset.sum_eq_single i]
  · rw [((s j).b.range _).resolve_left hn]
  · intro l _ hl
    have hh : l ∉ hit (s j).b.y (trials s (s j).L j w) := by simp [hi,hl]
    simpa [hit] using hh
  · simp

include hs in
lemma spike (k : ℕ) (w : World s)
    (hh : (hit (s (k+1)).b.y (trials s (s (k+1)).L (k+1) w)).card = 1) :
    (k:ℝ) + 1 ≤ ‖cut s (s (k+1)).L (k+1) w‖ := by
  let L := (s (k+1)).L
  let c := (Real.sqrt L)⁻¹
  have hp : 0 < L := (s (k+1)).hL
  have hc : 0 < c := by unfold c;positivity
  have hl (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      ‖sums s L j w‖ ≤ c * (L * (s k).M) := by
    unfold sums avg
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine le_trans (norm_sum_le _ _) ?_
    have he (a : (s j).Space) : ‖(s j).b.y a‖ ≤ (s k).M := by
      rcases (s j).b.range a with h|h
      · simpa [h] using (s k).hM.le
      · rw [h];exact mags s hs (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact (Finset.sum_le_sum (fun i _ => he (trials s L j w i))).trans_eq (by simp)
  have he := (norm_sum_le _ _).trans (Finset.sum_le_sum hl)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at he
  unfold cut
  rw [Finset.sum_range_succ]
  let a := ∑ j ∈ Finset.range (k+1), sums s L j w
  let b := sums s L (k+1) w
  have hb : ‖b‖ = c * (s (k+1)).M := spike_size s _ w hh
  have hdiff : ‖b‖ ≤ ‖a+b‖ + ‖a‖ := by simpa using norm_sub_le (a+b) a
  have hbig := (hs k).2.2.2
  push_cast at hbig
  have hnorm : 1 ≤ c * (L:ℝ) := by
    unfold c
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul]
    have hL : (1:ℝ) ≤ L := by exact_mod_cast hp
    exact (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith⟩
  have hb' : (L:ℝ)*(((k:ℝ)+1)*(s k).M + (k:ℝ)+1 + 1) ≤ (s (k+1)).M := by
    change (L:ℝ)*(((k:ℝ)+1)*(s k).M + ((k:ℝ)+1) + 1) ≤ _ at hbig
    linarith
  change ‖a‖ ≤ _ at he
  change _ ≤ ‖a + b‖
  linarith [mul_le_mul_of_nonneg_left hb' hc.le,
    mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (k:ℝ)+2 by positivity)]

include hs in
lemma bad (k : ℕ) :
    1/8 ≤ (law s).real {w | (k : ℝ)+1 ≤ ‖normSum (process s) (s (k+1)).L w‖} := by
  let L := (s (k+1)).L
  let U := {a : Fin L → (s (k+1)).Space | (hit (s (k+1)).b.y a).card = 1}
  have h0 : 3/16 ≤ (law s).real (trials s L (k+1) ⁻¹' U) := by
    rw [event]
    exact one_hit _ _ (s (k+1)).hL (s (k+1)).b.chance
  let V := {w : World s | (k : ℝ)+1 ≤ ‖normSum (process s) L w‖}
  have hi : trials s L (k+1) ⁻¹' U ⊆ V ∪ late s L (k+1) := by
    intro w hw
    by_cases h : w ∈ late s L (k+1)
    · exact Or.inr h
    · left
      change _ ≤ ‖normSum (process s) L w‖
      rw [agrees s _ _ w h]
      exact spike s hs k w hw
  have hh := h0.trans ((measureReal_mono hi).trans (measureReal_union_le _ _))
  have hl := late_prob s hs (k+1) (s (k+1)).hT
  change (law s).real (late s L (k+1)) ≤ _ at hl
  change _ ≤ (law s).real V
  linarith [dose_le (k+1)]
end Stage
end

/-! ### Compact containment at the late times after truncation -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
namespace Stage
open Classical
variable (s : ∀ k, Stage B k)
variable (hs : ∀ k, Follows (s k) (s (k+1)))
lemma local_bound (j m : ℕ) (hm : (s j).T ≤ m) {R : ℝ} (hr : 0 < R) :
    (law s).real {w | R * dose j < ‖sums s m j w‖} ≤ dose j / R^2 := by
  let U := {a : Fin m → (s j).Space | R*dose j < ‖avg (s j).b.y a‖}
  change (law s).real (trials s m j ⁻¹' U) ≤ _
  rw [event]
  have hp := dose_pos j
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hr hp))
  rw [← Law.mul]
  have h (a : Fin m → (s j).Space) :
      (R*dose j)^2*(if a ∈ U then (1:ℝ) else 0) ≤ ‖avg (s j).b.y a‖^2 := by
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt h) _
    · rw [mul_zero];exact sq_nonneg _
  refine ((Law.mono _ h).trans ((s j).bound m hm)).trans_eq ?_
  field_simp

include hs in
lemma cut_bound (k : ℕ) {R : ℝ} (hr : 0 < R) :
    (law s).real (⋃ j ∈ Finset.range (k+1), {w | R * dose j < ‖sums s (s k).T j w‖}) ≤
      2 / R^2 := by
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun j hj => local_bound s j (s k).T
    ((times s hs).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hr)) ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    ((dose_sum.summable.sum_le_tsum _ (fun j _ => (dose_pos j).le)).trans_eq dose_sum.tsum_eq)
      (sq_nonneg _)

lemma box [CompleteSpace B] {R : ℝ} (hr : 0 < R) :
    ∃ K : Set B, IsCompact K ∧ ∀ k, {w | cut s (s k).T k w ∉ K} ⊆
      ⋃ j ∈ Finset.range (k+1), {w | R * dose j < ‖sums s (s k).T j w‖} := by
  let W (j : ℕ) := Submodule.span ℝ (Set.range (s j).b.y)
  have hD (j : ℕ) : FiniteDimensional ℝ (W j) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let _ : ∀ j, ProperSpace (W j) := fun j => FiniteDimensional.proper_real _
  let D (j : ℕ) := Metric.closedBall (0 : W j) (R * dose j)
  let _ : ∀ j, CompactSpace (D j) := fun j =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (j : ℕ) (x : ∀ j, D j) : B := ((x j).val : W j)
  have hc : Continuous (fun x => ∑' j, F j x) := by
    apply continuous_tsum (u := fun j => R*dose j)
    · intro j
      exact continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply j))
    · exact dose_sum.summable.mul_left _
    · intro j x
      have h := (x j).property
      unfold D at h
      rw [Metric.mem_closedBall,dist_zero_right] at h
      exact h
  refine ⟨_,isCompact_range hc,?_⟩
  intro k w hw
  by_contra hb
  have hn (j) (hj : j ∈ Finset.range (k+1)) :
      ‖sums s (s k).T j w‖ ≤ R*dose j :=
    le_of_not_gt fun h => hb (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
  let v (j) : B := if j ∈ Finset.range (k+1) then sums s (s k).T j w else 0
  have hv (j) : v j ∈ W j := by
    unfold v
    split
    · exact (W j).smul_mem _ (Submodule.sum_mem _ (fun i _ =>
        Submodule.subset_span (Set.mem_range_self _)))
    · exact (W j).zero_mem
  have he (j) : (⟨v j,hv j⟩ : W j) ∈ D j := by
    unfold D
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖v j‖ ≤ _
    unfold v
    split
    · exact hn j (by assumption)
    · simpa using (mul_pos hr (dose_pos j)).le
  apply hw
  refine ⟨fun j => ⟨⟨v j,hv j⟩,he j⟩,?_⟩
  change ∑' j, v j = _
  rw [tsum_eq_sum (s := Finset.range (k+1)) (fun j hj => by simp only [v, if_neg hj])]
  exact Finset.sum_congr rfl fun j hj => if_pos hj
end Stage
end

/-! ### Two consequences of Prokhorov’s theorem -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
variable [CompleteSpace B] [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def laws {Z : ℕ → X → B} (h : ∀ i, Measurable (Z i)) (μ : Measure X) [IsProbabilityMeasure μ]
    (k : ℕ) : ProbabilityMeasure B :=
  ⟨Measure.map (Z k) μ,Measure.isProbabilityMeasure_map (h k).aemeasurable⟩

omit [NormedSpace ℝ B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B] in
lemma law_int {Z : ℕ → X → B} (h : ∀ i, Measurable (Z i)) (k : ℕ)
    (f : BoundedContinuousFunction B ℝ) :
    (∫ x, f x ∂(laws h μ k : Measure B)) = ∫ w, f (Z k w) ∂μ :=
  integral_map (h k).aemeasurable f.continuous.aestronglyMeasurable

omit [NormedSpace ℝ B] in
lemma escape {Z : ℕ → X → B} (h : ∀ i, Measurable (Z i))
    (hbad : ∀ k : ℕ, ∃ n, 1/8 ≤ μ.real {x | (k:ℝ)+1 ≤ ‖Z n x‖}) :
    ¬ ConvergesWeakly μ Z := by
  rintro ⟨ν,hν⟩
  have ht : Tendsto (laws h μ) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [law_int] using hν f
  have hc : IsCompact (closure (Set.range (laws h μ))) :=
    (ht.isCompact_insert_range.closure).of_isClosed_subset isClosed_closure
      (closure_mono (Set.subset_insert _ _))
  obtain ⟨K,hK,he⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_isCompact_closure hc) (ENNReal.ofReal (1/16))
      (ENNReal.ofReal_pos.mpr (by norm_num))
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨n,hn⟩ := hbad k
  have hi : {x | (k:ℝ)+1 ≤ ‖Z n x‖} ⊆ Z n ⁻¹' Kᶜ := by
    intro x hx hh
    change (k:ℝ)+1 ≤ ‖Z n x‖ at hx
    linarith [hC (Z n x) hh]
  have hb : (Measure.map (Z n) μ) Kᶜ ≤ ENNReal.ofReal (1/16) :=
    he _ ⟨laws h μ n,Set.mem_range_self _,rfl⟩
  rw [Measure.map_apply (h n) hK.measurableSet.compl] at hb
  have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by norm_num)] at hc'
  have := (hn.trans (measureReal_mono hi)).trans hc'
  norm_num at this

omit [NormedSpace ℝ B] [CompleteSpace B] in
lemma capture {Z : ℕ → X → B} (h : ∀ i, Measurable (Z i))
    (hgood : ∀ R : ℝ, 0 < R → ∃ K : Set B, IsCompact K ∧
      ∀ k, μ.real {x | Z k x ∉ K} ≤ 2 / R^2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesWeakly μ (Z ∘ φ) := by
  have ht : IsTightMeasureSet {x | ∃ ν ∈ Set.range (laws h μ), (ν : Measure B) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε he
    by_cases htop : ε = ⊤
    · exact ⟨∅,isCompact_empty,fun _ _ => htop.symm ▸ le_top⟩
    have ep := ENNReal.toReal_pos he.ne' htop
    let R := 1 + 2 / ε.toReal
    have hr : 0 < R := by unfold R;positivity
    obtain ⟨K,hK,hb⟩ := hgood R hr
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    change (Measure.map (Z k) μ) Kᶜ ≤ ε
    rw [Measure.map_apply (h k) hK.measurableSet.compl]
    apply (ENNReal.toReal_le_toReal (by finiteness) htop).mp
    refine (hb k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hh : 1 ≤ R := le_add_of_nonneg_right (by positivity)
    have h1 : 2 ≤ ε.toReal*R := by unfold R;field_simp;linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) ep.le)
  obtain ⟨ν,_,φ,hφ,hν⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨φ,hφ,ν,fun f => ?_⟩
  simpa only [Function.comp_apply,law_int] using
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
end

/-! ### Removing the truncation and concluding -/

noncomputable section
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Law
variable {n m q : ℕ}
variable [CompleteSpace B] [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
omit [NormedSpace ℝ B] in
lemma transfer {Z Y : ℕ → X → B} (hz : ∀ i, Measurable (Z i)) (hy : ∀ i, Measurable (Y i))
    (h : ConvergesWeakly μ Z) (he : Tendsto (fun k => μ.real {x | Y k x ≠ Z k x}) atTop (𝓝 0)) :
    ConvergesWeakly μ Y := by
  obtain ⟨ν,hν⟩ := h
  refine ⟨ν,fun f => ?_⟩
  let D (k : ℕ) := {x | Y k x ≠ Z k x}
  have integrable (g : X → B) (hg : Measurable g) : Integrable (fun x => f (g x)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hg).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm _)
  have he' : Tendsto (fun k => ‖(∫ x, f (Y k x) ∂μ) - ∫ x, f (Z k x) ∂μ‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _)
      (g := fun k => μ.real (D k) * (2*‖f‖)) ?_ (by simpa only [zero_mul] using he.mul_const (2*‖f‖))
    intro k
    rw [← integral_sub (integrable _ (hy k)) (integrable _ (hz k))]
    have hd : MeasurableSet (D k) := (measurableSet_eq_fun (hy k) (hz k)).compl
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hbound (x : X) :
        ‖f (Y k x) - f (Z k x)‖ ≤ (D k).indicator (fun _ => 2 * ‖f‖) x := by
      by_cases hx : x ∈ D k
      · rw [Set.indicator_of_mem hx]
        exact (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm _)
          (f.norm_coe_le_norm _)).trans_eq (two_mul _).symm)
      · have hh : Y k x = Z k x := not_not.mp hx
        simp [Set.indicator_of_notMem hx,hh]
    have hi := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_const _).indicator hd) (ae_of_all _ hbound)
    rw [integral_indicator hd,setIntegral_const,smul_eq_mul] at hi
    exact hi
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mpr he').add (hν f)
  simpa only [sub_add_cancel,zero_add] using ht

namespace Stage
open Classical
variable (s : ∀ k, Stage B k)
variable (hs : ∀ k, Follows (s k) (s (k+1)))

lemma cut_meas (k : ℕ) : Measurable (cut s (s k).T k) := by
  apply Finset.measurable_sum
  intro j _
  exact (measurable_of_finite (fun a : Fin (s k).T → (s j).Space => avg (s j).b.y a)).comp
    (trials_meas s _ _)

lemma full_meas (m : ℕ) : Measurable (normSum (process s) m) := by
  unfold normSum
  exact (Finset.measurable_sum _ fun i _ => proc_meas s i).const_smul _

include hs in
lemma good :
    ∃ m : ℕ → ℕ, StrictMono m ∧ 0 < m 0 ∧
      ConvergesWeakly (law s) (fun k => normSum (process s) (m k)) := by
  obtain ⟨φ,hφ,hν⟩ := capture (μ := law s) (cut_meas s) (fun R hr => by
    obtain ⟨K,hK,hi⟩ := box s hr
    exact ⟨K,hK,fun k => (measureReal_mono (hi k) (measure_ne_top _ _)).trans (cut_bound s hs k hr)⟩)
  refine ⟨fun k => (s (φ k)).T,(times s hs).comp hφ,
    (s _).hL.trans_le (s _).hT,transfer (fun k => cut_meas s (φ k))
      (fun k => full_meas s (s (φ k)).T) hν ?_⟩
  have ht : Tendsto dose atTop (𝓝 0) := dose_sum.summable.tendsto_atTop_zero
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (g := fun k => dose (φ k) / 64) ?_ (by
      simpa only [Function.comp_def,zero_div] using (ht.comp hφ.tendsto_atTop).div_const 64)
  intro k
  refine le_trans (measureReal_mono ?_) (late_prob s hs (φ k) le_rfl)
  intro w hw
  by_contra hb
  exact hw (agrees s _ _ w hb)

include hs in
lemma fails : ¬ ConvergesWeakly (law s) (fun n => normSum (process s) (n+1)) := by
  apply escape (fun n => full_meas s (n+1))
  intro k
  refine ⟨(s (k+1)).L-1,?_⟩
  rw [Nat.sub_add_cancel (s (k+1)).hL]
  exact bad s hs k

end Stage
end
end SparseWalk

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_01093.main := by
  intro B _ _ _ _ _ _ h
  obtain ⟨s,hs⟩ := SparseWalk.stages h
  obtain ⟨m,hm,hp,hg⟩ := SparseWalk.Stage.good s hs
  exact ⟨SparseWalk.Stage.World s,inferInstance,SparseWalk.Stage.law s,inferInstance,
    SparseWalk.Stage.process s,m,SparseWalk.Stage.proc_meas s,SparseWalk.Stage.proc_iid s,
    SparseWalk.Stage.proc_eq s,hm,hp,hg,SparseWalk.Stage.fails s hs⟩
