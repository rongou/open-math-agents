import OMAStatements.S_itp_relay_channel

/-!
# A two-use disproof for the three-constraint relay rate

The physical channel K has source (B,M), relay input R, destination (B+R,M+N),
and relay observation (B,N). The first sum is integer addition and the second is
addition of bits with an independent fair mask N. L is a finite memoryless channel
whose relay alphabet consists of four two-use strategies. Its second input can
depend on the first observed source bit.

Based on the refutation by @YOHSUKE-TAKAHASHI (PR #40259) and
the shorter proof by @hafidh561. Simplification by Umberto Perna with Codex.
Use L directly in the universal equality. Only its four strategies
need a causal implementation. This avoids enlarging the relay alphabet,
transporting the witness and bounding the enlarged rate separately.
-/

/-! Scalar entropy inequalities for the masked binary-adder relay counterexample.
All entropies in the analytic lemmas are in nats. -/

namespace RelayAdderCertificate
open Real

/-- A pointwise form of the cross-entropy bound, valid for zero observed mass. -/
private lemma q45 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x ≤ -x * log y + y - x := by
  by_cases h : x = 0
  · simp [h, hy.le]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx')) hx
  rw [log_div hy.ne' h, mul_sub, mul_sub, mul_div_cancel₀ _ h, mul_one] at hh
  unfold negMulLog
  linarith

/-- A quantitative bound below the maximum of binary entropy. -/
private lemma q27 (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    binEntropy t ≤ log 2 + t * (1 - t) - 1 / 4 := by
  let a := sqrt t
  let b := sqrt (1 - t)
  have ha : 0 < a := Real.sqrt_pos.2 ht
  have hb : 0 < b := Real.sqrt_pos.2 (sub_pos.2 ht')
  have hab : 0 < a + b := add_pos ha hb
  have h1 := q45 t (a / (a+b)) ht.le (div_pos ha hab)
  have h2 := q45 (1-t) (b / (a+b)) (by linarith) (div_pos hb hab)
  rw [log_div ha.ne' hab.ne', show log a = log t / 2 from log_sqrt ht.le] at h1
  rw [log_div hb.ne' hab.ne', show log b = log (1-t) / 2 from log_sqrt (by linarith)] at h2
  have hmass : a/(a+b) + b/(a+b) = 1 := by rw [← add_div, div_self hab.ne']
  have hent : binEntropy t ≤ 2 * log (a+b) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog at *
    linarith
  have hlog := log_le_sub_one_of_pos (show 0 < (a+b)^2 / 2 by positivity)
  rw [log_div (by positivity) (by norm_num), log_pow] at hlog
  have ha2 : a^2 = t := sq_sqrt ht.le
  have hb2 : b^2 = 1-t := sq_sqrt (by linarith)
  have hab2 : (a*b)^2 = t*(1-t) := by rw [mul_pow,ha2,hb2]
  nlinarith [sq_nonneg (a*b-1/2)]

/-- Entropy of the ordinary sum of two independent bits of arbitrary biases. -/
theorem q2 (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    negMulLog ((1-p)*(1-q)) + negMulLog (p*(1-q)+(1-p)*q) + negMulLog (p*q)
      ≤ 3 / 2 * log 2 := by
  let t := (p+q)/2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hlt : 0 < log 2 := log_pos (by norm_num)
  rcases eq_or_lt_of_le ht0 with hz | ht
  · have hpz : p=0 := by dsimp [t] at hz; linarith
    have hqz : q=0 := by dsimp [t] at hz; linarith
    simp [hpz,hqz]; linarith
  rcases eq_or_lt_of_le ht1 with ho | ht'
  · have hpo : p=1 := by dsimp [t] at ho; linarith
    have hqo : q=1 := by dsimp [t] at ho; linarith
    simp [hpo,hqo]; linarith
  have hs : 0 < 1-t := sub_pos.mpr ht'
  let a := (1-p)*(1-q)
  let b := p*(1-q)+(1-p)*q
  let c := p*q
  have h0 := q45 a ((1-t)^2) (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have h1 := q45 b (2*t*(1-t))
    (add_nonneg (mul_nonneg hp (by linarith)) (mul_nonneg (by linarith) hq)) (by positivity)
  have h2 := q45 c (t^2) (mul_nonneg hp hq) (by positivity)
  rw [log_pow] at h0 h2
  rw [log_mul (by positivity) hs.ne', log_mul (by norm_num) ht.ne'] at h1
  have hc : negMulLog a + negMulLog b + negMulLog c ≤ 2*binEntropy t - b*log 2 := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [negMulLog] at h0 h1 h2 ⊢
    dsimp [a,b,c,t] at *
    linarith only [h0,h1,h2]
  have hw : 2*t*(1-t) ≤ b := by dsimp [t,b]; nlinarith [sq_nonneg (p-q)]
  have hvar : 0 ≤ 1/4 - t*(1-t) := by nlinarith [sq_nonneg (t-1/2)]
  have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hproduct := mul_nonneg hvar (sub_nonneg.mpr hlog)
  change negMulLog a + negMulLog b + negMulLog c ≤ _
  nlinarith only [hc,q27 t ht ht',mul_le_mul_of_nonneg_right hw hlt.le,hproduct]

/-- Strict separation in bits follows from an integer comparison. -/
theorem strict_gap : (3 : ℝ) < 11/6 + 3/4 * logb 2 3 := by
  have h : (2 : ℝ)^14 < 3^9 := by norm_num
  have hh := log_lt_log (by positivity) h
  rw [log_pow, log_pow] at hh
  have hp : 0 < log 2 := log_pos (by norm_num)
  norm_num at hh
  unfold logb
  field_simp
  linarith only [hh]


open OMA.S_itp_relay_channel

abbrev Bit := Fin 2
abbrev q41 := Bit × Bit

def q53 (b r : Bit) : Fin 3 := ⟨b.val + r.val, by omega⟩

def q47 (firstRelay coin : Bit) (observation : q41) : Bit :=
  if observation.1 ≠ firstRelay then observation.1 else coin

def q54 : Fin 3 → Fin 3 → ℕ := ![![2,3,1], ![4,4,4], ![1,3,2]]

/-- Entropy of the actual ternary outputs in the catalogue's bit units. -/
theorem q12 :
    ent (fun o : Fin 3 × Fin 3 => (q54 o.1 o.2 : ℝ) / 24) = 11/6 + 3/4 * logb 2 3 := by
  simp only [ent, Fintype.sum_prod_type, Fin.sum_univ_succ, q54]
  norm_num [Real.negMulLog, Real.logb, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have l24 : log 24 = 3 * log 2 + log 3 := by
    rw [show (24 : ℝ) = 2^3 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have l12 : log 12 = 2 * log 2 + log 3 := by
    rw [show (12 : ℝ) = 2^2 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have l8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  have l6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  simp only [one_div, Real.log_inv, l6, l8, l12, l24]
  field_simp [show log 2 ≠ 0 from (log_pos (by norm_num)).ne']
  ring

/-- The one-use adder bound in the entropy convention of the catalogue problem. -/
theorem q1 (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ent ![(1-p)*(1-q), p*(1-q)+(1-p)*q, p*q] ≤ 3/2 := by
  simp [ent, Fin.sum_univ_succ]
  rw [← add_div, ← add_div]
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith only [q2 p q hp hp' hq hq']

end RelayAdderCertificate

/-! Finite pushforward and entropy identities in the conventions of the relay catalogue. -/
namespace RelayEntropy
open OMA.S_itp_relay_channel
open scoped BigOperators Classical

variable {Ω X Y Z W : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

noncomputable def H (p : Ω → ℝ) (f : Ω → X) := ent (push f p)

lemma q83 (p : Ω → ℝ) (f : Ω → X) (g : X → ℝ) :
    ∑ x, push f p x * g x = ∑ i, p i * g (f i) := by
  simp only [push, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [Fintype Y] in
lemma q70 (p : Ω → ℝ) (f : Ω → X) (g : X → Y) :
    push g (push f p) = push (fun i => g (f i)) p := by
  funext y
  calc
    _ = ∑ x, push f p x * (if g x = y then 1 else 0) := by simp [push, mul_ite]
    _ = _ := by rw [q83]; simp [push, mul_ite]

lemma q96 (p : Ω → ℝ) (f : Ω → X) (g : X → Y) :
    H (push f p) g = H p (fun i => g (f i)) := by simp [H,q70]

lemma q76 (p : Ω → ℝ) (f : Ω → X) :
    H p f = ∑ i, p i * (-Real.log (push f p (f i)) / Real.log 2) := by
  rw [← q83 p f (fun x => -Real.log (push f p x) / Real.log 2)]
  unfold H ent
  apply Finset.sum_congr rfl
  intro x _
  unfold Real.negMulLog
  ring

lemma q40 (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y)
    (h : ∀ i j, f i = f j ↔ g i = g j) : H p f = H p g := by
  simp only [q76, push, h]

lemma q79 (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y) (h : Ω → Z) :
    cmi (push (fun i => (f i,g i,h i)) p) =
    H p (fun i => (f i,h i)) + H p (fun i => (g i,h i))
      - H p (fun i => (f i,g i,h i)) - H p h := by
  simp only [cmi, q70, H]

lemma q93 (p : X → ℝ) : push id p = p := by ext; simp [push]

lemma q30 (p : X → ℝ) (k : X → Y → ℝ) (hk : ∀ x, ∑ y, k x y = 1) :
    ent (fun xy : X × Y => p xy.1 * k xy.1 xy.2) = ent p + ∑ x, p x * ent (k x) := by
  simp only [ent, Fintype.sum_prod_type, Real.negMulLog_mul, add_div, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    simp_rw [mul_div_assoc]
    rw [← Finset.sum_mul,hk,one_mul]
  · apply Finset.sum_congr rfl
    intro x _
    simp [Finset.mul_sum, mul_div_assoc]

lemma q56 (p : Ω → ℝ) (f : Ω → X) : ∑ x, push f p x = ∑ i, p i := by
  simpa using q83 p f (fun _ => 1)

/-- A normalized next-step kernel appends its mean entropy to the entropy of the prefix. -/
lemma q75 (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y) (k : X → Y → ℝ)
    (hk : ∀ x, ∑ y, k x y = 1)
    (h : ∀ x y, push (fun i => (f i,g i)) p (x,y) = push f p x * k x y) :
    H p (fun i => (f i,g i)) = H p f + ∑ x, push f p x * ent (k x) := by
  have he : push (fun i => (f i,g i)) p = fun xy => push f p xy.1 * k xy.1 xy.2 :=
    funext fun ⟨x,y⟩ => h x y
  rw [H, he, q30 _ _ hk, H]

end RelayEntropy

namespace RelayEntropy
open OMA.S_itp_relay_channel
open scoped BigOperators Classical
variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

noncomputable def extend (p : Ω → ℝ) (k : Ω → X → ℝ) (t : Ω × X) := p t.1 * k t.1 t.2
noncomputable def CE (p : Ω → ℝ) (x : Ω → X) (g : Ω → Y) :=
  H p (fun i => (g i,x i)) - H p g
noncomputable def MI (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (g : Ω → Z) :=
  cmi (push (fun i => (x i,y i,g i)) p)

lemma q104 (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (g : Ω → Z) :
    MI p x y g = CE p y g - CE p y (fun i => (g i,x i)) := by
  rw [MI,q79,CE,CE]
  have h1 := q40 p (fun i => (x i,g i)) (fun i => (g i,x i))
    (fun i j => by simp only [Prod.mk.injEq]; tauto)
  have h2 := q40 p (fun i => (y i,g i)) (fun i => (g i,y i))
    (fun i j => by simp only [Prod.mk.injEq]; tauto)
  have h3 := q40 p (fun i => (x i,y i,g i)) (fun i => ((g i,x i),y i))
    (fun i j => by simp only [Prod.mk.injEq]; tauto)
  linarith

lemma q49 {W : Type} [Fintype W] (p : Ω → ℝ) (x : Ω → X)
    (f : Ω → Y) (g : Ω → W) (h : ∀ i j, f i = f j ↔ g i = g j) :
    CE p x f = CE p x g := by
  unfold CE
  rw [q40 p (fun i => (f i,x i)) (fun i => (g i,x i))
    (fun i j => by simp only [Prod.mk.injEq,h]), q40 p f g h]

lemma q17 (p : Ω → ℝ) (x : Ω → X) (f : Ω → Y)
    (h : ∀ i j, f i = f j → x i = x j) : CE p x f = 0 := by
  unfold CE
  rw [q40 p _ f (fun i j => by simp only [Prod.mk.injEq]; exact ⟨And.left,fun h' => ⟨h',h i j h'⟩⟩)]
  exact sub_self _

lemma q74 (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (g : Ω → Z) :
    CE p (fun i => (x i,y i)) g = CE p x g + CE p y (fun i => (g i,x i)) := by
  unfold CE
  rw [q40 p (fun i => (g i,x i,y i)) (fun i => ((g i,x i),y i))
    (fun i j => by simp only [Prod.mk.injEq]; tauto)]
  ring

omit [Fintype Y] in
lemma q46 (p : Ω → ℝ) (k : Ω → X → ℝ) (hk : ∀ i, ∑ x, k i x = 1) (f : Ω → Y) :
    push (fun t : Ω × X => f t.1) (extend p k) = push f p := by
  funext y
  simp only [push, extend, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i = y <;> simp [hi,← Finset.mul_sum,hk]

lemma q84 (p : Ω → ℝ) (k : Ω → X → ℝ) (hk : ∀ i, ∑ x, k i x = 1)
    (y : Ω → Y) (g : Ω → Z) :
    CE (extend p k) (fun t => y t.1) (fun t => g t.1) = CE p y g := by
  unfold CE H
  rw [q46 p k hk (fun i => (g i, y i)),q46 p k hk]

lemma q85 (p : Ω → ℝ) (k : Ω → X → ℝ) (hk : ∀ i, ∑ x, k i x = 1)
    (g : Ω → Y) (f : Ω → X → Z) (l : Y → Z → ℝ)
    (hl : ∀ y, ∑ z, l y z = 1) (h : ∀ i, push (f i) (k i) = l (g i)) :
    CE (extend p k) (fun t => f t.1 t.2) (fun t => g t.1) = ∑ i, p i * ent (l (g i)) := by
  unfold CE
  rw [q75 _ _ _ l hl]
  · rw [add_sub_cancel_left, q46 p k hk, q83]
  · intro y z
    rw [q46 p k hk]
    simp only [push, extend, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : g i = y
    · simp only [Prod.mk.injEq,hi,true_and,ite_true]
      -- Pull the fixed prefix mass outside this fibre.
      calc
        _ = p i * push (f i) (k i) z := by
          simp only [push,Finset.mul_sum,mul_ite,mul_zero]
        _ = _ := by rw [h,hi]
    · simp [hi]

end RelayEntropy

namespace RelayEntropy
open OMA.S_itp_relay_channel
open scoped BigOperators Classical
variable {Ω Q A U X R Y Z V : Type} [Fintype Ω] [Fintype Q] [Fintype A] [Fintype U]
  [Fintype X] [Fintype R] [Fintype Y] [Fintype Z] [Fintype V]

abbrev q39 := ℝ × ℝ × ℝ

def q92 (c : q39) := min c.1 (min c.2.1 c.2.2)

noncomputable def three (p : Ω → ℝ) (q : Ω → Q) (a : Ω → A) (u : Ω → U) (x : Ω → X)
    (r : Ω → R) (y : Ω → Y) (z : Ω → Z) (v : Ω → V) : q39 :=
    let c₁ := MI p (fun i => (x i,r i)) y q - MI p z v (fun i => (u i,x i,r i,y i,q i))
    let c₂ := MI p x (fun i => (v i,y i)) (fun i => (u i,r i,q i)) +
      MI p u z (fun i => (a i,r i,q i))
    let c₃ := c₂ + MI p r y (fun i => (a i,q i)) - MI p z v (fun i => (u i,r i,y i,q i))
    (c₁,c₂,c₃)

noncomputable def q82 (p : Q × A × U × X × R × Y × Z × V → ℝ) : q39 :=
  three p Prod.fst (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2.1)
    (fun t => t.2.2.2.2.1) (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.1)
    (fun t => t.2.2.2.2.2.2.2)

lemma q5 (p : Q × A × U × X × R × Y × Z × V → ℝ) :
    thm7MinRate p = q92 (q82 p) := rfl

lemma q58 (p : Ω → ℝ) (q : Ω → Q) (a : Ω → A) (u : Ω → U) (x : Ω → X)
    (r : Ω → R) (y : Ω → Y) (z : Ω → Z) (v : Ω → V) :
    q82 (push (fun i => (q i,a i,u i,x i,r i,y i,z i,v i)) p) =
      three p q a u x r y z v := by
  simp only [q82,three,MI,q70]

lemma q18 (p : Ω → ℝ) (v : Ω → V) (y : Ω → Y) (g : Ω → Q) :
    CE p (fun i => (v i,y i)) g = CE p y g + CE p v (fun i => (g i,y i)) := by
  rw [← q74]
  unfold CE
  rw [q40 p (fun i => (g i,v i,y i)) (fun i => (g i,y i,v i))
    (fun i j => by simp only [Prod.mk.injEq]; tauto)]

/-- Recoverability of the two descriptions cancels the compression term for
    every compressor. This includes stochastic compressors. -/
lemma q3 (p : Ω → ℝ) (q : Ω → Q) (a : Ω → A) (u : Ω → U)
    (x : Ω → X) (r : Ω → R) (y : Ω → Y) (z : Ω → Z) (v : Ω → V)
    (recov : ∀ i j, r i = r j → y i = y j → (x i = x j ↔ z i = z j)) :
    let margin := MI p z v (fun i => (u i,r i,y i,q i))
    let dest := MI p (fun i => (x i,r i)) y q
    let source := MI p x y (fun i => (u i,r i,q i)) + MI p u z (fun i => (a i,r i,q i))
    let link := MI p r y (fun i => (a i,q i))
    q82 (push (fun i => (q i,a i,u i,x i,r i,y i,z i,v i)) p) =
    (dest,source + margin,source + link) := by
  dsimp only
  rw [q58]
  unfold three
  dsimp only
  have penalty : MI p z v (fun i => (u i,x i,r i,y i,q i)) = 0 := by
    rw [q104,sub_eq_zero]
    apply q49
    intro i j
    simp only [Prod.mk.injEq]
    have h := recov i j
    tauto
  have gain : MI p x (fun i => (v i,y i)) (fun i => (u i,r i,q i)) =
      MI p x y (fun i => (u i,r i,q i)) + MI p z v (fun i => (u i,r i,y i,q i)) := by
    rw [q104,q104,q104,q18,q18]
    have h1 := q49 p v (fun i => ((u i,r i,q i),y i)) (fun i => (u i,r i,y i,q i))
      (fun i j => by simp only [Prod.mk.injEq]; tauto)
    have h2 := q49 p v (fun i => (((u i,r i,q i),x i),y i))
      (fun i => ((u i,r i,y i,q i),z i)) (fun i j => by
        simp only [Prod.mk.injEq]
        have h := recov i j
        tauto)
    linarith
  rw [penalty,sub_zero,gain]
  congr 2 <;> ring

end RelayEntropy

namespace RelayMaskedLaw
open OMA.S_itp_relay_channel RelayEntropy
open scoped BigOperators Classical

abbrev q98 (Q A U R : Type) := ((Q × A) × U) × R
abbrev Base (Q A U R X : Type) := q98 Q A U R × X
abbrev q99 (Q A U R X N V : Type) := (Base Q A U R X × N) × V
abbrev Row (Q A U X R Y Z V : Type) := Q × A × U × X × R × Y × Z × V

variable {Q A U X R Y Z N V : Type} [Fintype Q] [Fintype A] [Fintype U] [Fintype X]
  [Fintype R] [Fintype Y] [Fintype Z] [Fintype N] [Fintype V]

noncomputable def q69 (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (pr : A × Q → R → ℝ) (i : q98 Q A U R) :=
  pq i.1.1.1 * pa i.1.1.1 i.1.1.2 * pu (i.1.1.2,i.1.1.1) i.1.2 * pr (i.1.1.2,i.1.1.1) i.2

noncomputable def q88 (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → X → ℝ) (pr : A × Q → R → ℝ) :=
  extend (q69 pq pa pu pr) (fun i => px (i.1.2,i.1.1.1))

def pack (out : X → R → N → Y × Z) (s : q99 Q A U R X N V) : Row Q A U X R Y Z V :=
  let i := s.1.1.1
  let x := s.1.1.2
  let o := out x i.2 s.1.2
  (i.1.1.1,i.1.1.2,i.1.2,x,i.2,o.1,o.2,s.2)

noncomputable def q71 (out : X → R → N → Y × Z) (noise : N → ℝ)
    (p : Base Q A U R X → ℝ) (pv : U × R × Z × Q → V → ℝ) :=
  extend (extend p (fun _ => noise)) (fun j =>
    let i := j.1.1
    pv (i.1.2,i.2,(out j.1.2 i.2 j.2).2,i.1.1.1))

set_option maxHeartbeats 1200000 in
/-- Exact equality of the catalogue joint mass function with the distribution
    obtained by sampling the noise and then the compression kernel. -/
lemma q33 (out : X → R → N → Y × Z) (noise : N → ℝ)
    (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → X → ℝ) (pr : A × Q → R → ℝ) (pv : U × R × Z × Q → V → ℝ) :
    thm7Joint (fun i => push (out i.1 i.2) noise) pq pa pu px pr pv =
    push (pack out) (q71 out noise (q88 pq pa pu px pr) pv) := by
  let J := thm7Joint (fun i => push (out i.1 i.2) noise) pq pa pu px pr pv
  let μ := q71 out noise (q88 pq pa pu px pr) pv
  have expect (g : Row Q A U X R Y Z V → ℝ) :
      ∑ i, J i * g i = ∑ i, μ i * g (pack out i) := by
    simp only [J,μ, thm7Joint, Fintype.sum_prod_type, pack, q71, extend,q88,q69]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro x _
    have h := q83 noise (out x r) (fun o => ∑ v, pq q * pa q a * pu (a,q) u *
      pr (a,q) r * px (u,q) x * pv (u,r,o.2,q) v * g (q,a,u,x,r,o.1,o.2,v))
    simp only [Fintype.sum_prod_type, Finset.mul_sum] at h
    refine Eq.trans ?_ (h.trans ?_)
    · apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro v _
      ac_rfl
    · apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro v _
      ac_rfl
  funext t
  have h := expect (fun s => if s = t then 1 else 0)
  simp [mul_ite] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases he : pack out i = t <;> simp [he,μ]

lemma q51 (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → X → ℝ) (pr : A × Q → R → ℝ)
    (hq : IsPmf pq) (ha : IsKernel pa) (hu : IsKernel pu) (hx : IsKernel px)
    (hr : IsKernel pr) : ∑ i, q88 pq pa pu px pr i = 1 := by
  simp [q88, extend, q69, Fintype.sum_prod_type,← Finset.mul_sum,
    hx.2, hr.2, hu.2, ha.2, hq.2]

section Noise
variable {Ω B C G E : Type} [Fintype Ω] [Fintype B] [Fintype C] [Fintype G] [Fintype E]

noncomputable def q95 (G : Type) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

lemma q25 [Nonempty G] : ∑ n : G, q95 G n = 1 := by
  simp [q95, Fintype.card_ne_zero]

lemma q38 (e : G ≃ G) : push e (q95 G) = q95 G := by
  funext n
  simp [push,q95,← e.eq_symm_apply]

/-- A fresh q95 coordinate, permuted by the past, adds the same entropy for
    every conditioning variable measured before that coordinate. -/
lemma q65 (p : Ω → ℝ) (hp : ∑ i, p i = 1) [Nonempty G]
    (kv : Ω × G → V → ℝ) (hv : IsKernel kv) (t : Ω → B) (ctx : Ω → C)
    (perm : Ω → G ≃ G) :
    CE (extend (extend p (fun _ => q95 G)) kv)
      (fun s => (t s.1.1,perm s.1.1 s.1.2)) (fun s => ctx s.1.1) =
    CE p t ctx + ent (q95 G) := by
  rw [q84 _ kv hv.2 (fun j => (t j.1,perm j.1 j.2)) (fun j => ctx j.1)]
  rw [q74, q84 _ _ (fun _ => q25) t ctx,
    q85 p (fun _ => q95 G) (fun _ => q25) (fun i => (ctx i,t i))
      (fun i => (perm i : G → G)) (fun _ => q95 G) (fun _ => q25)
      (fun i => q38 (perm i))]
  rw [← Finset.sum_mul,hp,one_mul]

lemma q66 (p : Ω → ℝ) (hp : ∑ i, p i = 1) [Nonempty G]
    (kv : Ω × G → V → ℝ) (hv : IsKernel kv) (e : Ω → E) (t : Ω → B) (ctx : Ω → C)
    (perm : Ω → G ≃ G) :
    MI (extend (extend p (fun _ => q95 G)) kv)
      (fun s => e s.1.1) (fun s => (t s.1.1,perm s.1.1 s.1.2)) (fun s => ctx s.1.1) =
    MI p e t ctx := by
  rw [q104, q104, q65 p hp kv hv t ctx perm,
    q65 p hp kv hv t (fun i => (ctx i,e i)) perm]
  ring

end Noise
end RelayMaskedLaw

namespace RelayMaskedLaw
open OMA.S_itp_relay_channel RelayEntropy
open scoped BigOperators Classical
variable {Q A U B R T G V : Type}
variable [Fintype Q] [Fintype A] [Fintype U] [Fintype B] [Fintype R] [Fintype T]
  [Fintype G] [Fintype V] [AddGroup G]

abbrev q105 (Q A U B G R : Type) := Base Q A U R (B × G)

def q108 (i : q105 Q A U B G R) := i.1.1.1.1
def q107 (i : q105 Q A U B G R) := i.1.1.1.2
def q110 (i : q105 Q A U B G R) := i.1.1.2
def q109 (i : q105 Q A U B G R) := i.1.2
def q111 (i : q105 Q A U B G R) := i.2

def q64 (adder : B → R → T) (x : B × G) (r : R) (n : G) :=
  ((adder x.1 r,x.2+n),(x.1,n))

noncomputable def q91 (adder : B → R → T) (i : (B × G) × R) :=
  push (q64 adder i.1 i.2) (q95 G)

omit [AddGroup G] in
lemma q24 (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → B × G → ℝ) (pr : A × Q → R → ℝ) (hx : IsKernel px) :
    let p := q88 pq pa pu px pr
    CE p (fun i => (q111 i).1) (fun i => (q110 i,q109 i,q108 i)) =
    CE p (fun i => (q111 i).1) (fun i => ((q107 i,q109 i,q108 i),q110 i)) := by
  let l (uq : U × Q) := push Prod.fst (px uq)
  have hl (uq) : ∑ b, l uq b = 1 := (q56 _ _).trans (hx.2 _)
  dsimp only
  unfold q88 q111 q110 q109 q108 q107
  rw [q85 _ _ (fun i => hx.2 _) (fun i : q98 Q A U R => (i.1.2,i.2,i.1.1.1))
    (fun _ x => x.1) (fun c => l (c.1,c.2.2)) (fun c => hl _) (fun _ => rfl)]
  rw [q85 _ _ (fun i => hx.2 _) (fun i : q98 Q A U R => ((i.1.1.2,i.2,i.1.1.1),i.1.2))
    (fun _ x => x.1) (fun c => l (c.2,c.1.2.2)) (fun c => hl _) (fun _ => rfl)]

section
variable {Ω C : Type} [Fintype Ω] [Fintype C]

omit [Fintype R] in
lemma q6 (p : Ω → ℝ) (b : Ω → B) (r : Ω → R) (c : Ω → C)
    (adder : B → R → T) (hinj : ∀ r, Function.Injective (fun b => adder b r))
    (hc : ∀ i j, c i = c j → r i = r j) :
    CE p (fun i => adder (b i) (r i)) c = CE p b c := by
  unfold CE
  congr 1
  apply q40
  intro i j
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h,e⟩
    rw [hc i j h] at e
    exact ⟨h,hinj _ e⟩
  · rintro ⟨h,e⟩
    exact ⟨h,by rw [e,hc i j h]⟩
end

omit [Fintype B] [Fintype G] in
/-- Once the masked destination components agree, equality of source inputs
    is equivalent to equality of relay observations. -/
lemma q11 {x x' : B × G} {n n' : G} (hm : x.2 + n = x'.2 + n') :
    x = x' ↔ (x.1,n) = (x'.1,n') := by
  constructor
  · rintro rfl
    exact Prod.ext rfl (add_left_cancel hm)
  · intro h
    obtain ⟨hb,rfl⟩ := Prod.mk.inj h
    exact Prod.ext hb (add_right_cancel hm)

set_option maxHeartbeats 1500000 in
theorem q4 (adder : B → R → T) (hinj : ∀ r, Function.Injective (fun b => adder b r))
    (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → B × G → ℝ) (pr : A × Q → R → ℝ)
    (pv : U × R × (B × G) × Q → V → ℝ)
    (hq : IsPmf pq) (ha : IsKernel pa) (hu : IsKernel pu)
    (hx : IsKernel px) (hr : IsKernel pr) (hV : IsKernel pv) :
    let p := q88 pq pa pu px pr
    let t (i : q105 Q A U B G R) := adder (q111 i).1 (q109 i)
    let μ := q71 (q64 adder) (q95 G) p pv
    let margin := MI μ (fun s => ((q111 s.1.1).1,s.1.2)) Prod.snd
      (fun s => (q110 s.1.1,q109 s.1.1,(t s.1.1,(q111 s.1.1).2+s.1.2),q108 s.1.1))
    q82 (thm7Joint (q91 adder) pq pa pu px pr pv) =
    (CE p t q108,CE p t (fun i => (q107 i,q109 i,q108 i)) + margin,
      CE p t (fun i => (q107 i,q108 i))) := by
  dsimp only
  let p := q88 pq pa pu px pr
  let t (i : q105 Q A U B G R) := adder (q111 i).1 (q109 i)
  let b (i : q105 Q A U B G R) := (q111 i).1
  let m (i : q105 Q A U B G R) := (q111 i).2
  let k (j : q105 Q A U B G R × G) := pv (q110 j.1,q109 j.1,(b j.1,j.2),q108 j.1)
  let μ := extend (extend p (fun _ => q95 G)) k
  have hp : ∑ i, p i = 1 := q51 _ _ _ _ _ hq ha hu hx hr
  have hk : IsKernel k := ⟨fun i v => hV.1 _ _, fun i => hV.2 _⟩
  let y (s : (q105 Q A U B G R × G) × V) := (t s.1.1,m s.1.1+s.1.2)
  let z (s : (q105 Q A U B G R × G) × V) := (b s.1.1,s.1.2)
  let margin := MI μ z Prod.snd (fun s => (q110 s.1.1,q109 s.1.1,y s,q108 s.1.1))
  have recov (i j : (q105 Q A U B G R × G) × V) (_ : q109 i.1.1 = q109 j.1.1)
      (ey : y i = y j) : q111 i.1.1 = q111 j.1.1 ↔ z i = z j := by
    exact q11 (congrArg Prod.snd ey)
  have red := q3 μ (fun s => q108 s.1.1) (fun s => q107 s.1.1)
    (fun s => q110 s.1.1) (fun s => q111 s.1.1) (fun s => q109 s.1.1) y z Prod.snd recov
  rw [show thm7Joint (q91 adder) pq pa pu px pr pv = _ from q33 (q64 adder) (q95 G) pq pa pu px pr pv]
  refine red.trans ?_
  have my {E C : Type} [Fintype E] [Fintype C] (e : q105 Q A U B G R → E) (c : q105 Q A U B G R → C) :
      MI μ (fun s => e s.1.1) y (fun s => c s.1.1) = MI p e t c :=
    q66 p hp k hk e t c (fun i => Equiv.addLeft (m i))
  have mz {E C : Type} [Fintype E] [Fintype C] (e : q105 Q A U B G R → E) (c : q105 Q A U B G R → C) :
      MI μ (fun s => e s.1.1) z (fun s => c s.1.1) = MI p e b c :=
    q66 p hp k hk e b c (fun _ => Equiv.refl G)
  rw [my (fun i => (q111 i,q109 i)) q108,
    my q111 (fun i => (q110 i,q109 i,q108 i)),
    mz q110 (fun i => (q107 i,q109 i,q108 i)),my q109 (fun i => (q107 i,q108 i))]
  have dst : MI p (fun i => (q111 i,q109 i)) t q108 = CE p t q108 := by
    rw [q104,q17 p t (fun i => (q108 i,q111 i,q109 i)),sub_zero]
    intro i j h
    change adder _ _ = adder _ _
    rw [show q111 i = q111 j from congrArg (fun s => s.2.1) h,
      show q109 i = q109 j from congrArg (fun s => s.2.2) h]
  have src : MI p q111 t (fun i => (q110 i,q109 i,q108 i)) +
      MI p q110 b (fun i => (q107 i,q109 i,q108 i)) =
      CE p t (fun i => (q107 i,q109 i,q108 i)) := by
    rw [q104, q104,q17 p t (fun i => ((q110 i,q109 i,q108 i),q111 i)),sub_zero]
    · rw [q6 p b q109 _ adder hinj (fun _ _ h => congrArg (fun s => s.2.1) h),
        q6 p b q109 _ adder hinj (fun _ _ h => congrArg (fun s => s.2.1) h),
        q24 pq pa pu px pr hx]
      ring
    · intro i j h
      change adder (q111 i).1 (q109 i) = adder (q111 j).1 (q109 j)
      rw [show q111 i = q111 j from congrArg (fun s : (U × R × Q) × (B × G) => s.2) h,
        show q109 i = q109 j from congrArg (fun s => s.1.2.1) h]
  rw [dst,src,q104 p q109 t (fun i => (q107 i,q108 i))]
  have reorder := q49 p t (fun i => ((q107 i,q108 i),q109 i))
    (fun i => (q107 i,q109 i,q108 i)) (fun i j => by simp only [Prod.mk.injEq]; tauto)
  rw [reorder,add_sub_cancel _ _]
  rfl

end RelayMaskedLaw

namespace RelayAdderUpper
open RelayEntropy RelayMaskedLaw OMA.S_itp_relay_channel RelayAdderCertificate
open scoped Classical BigOperators
variable {Q A U B G R T : Type} [Fintype Q] [Fintype A] [Fintype U] [Fintype B]
  [Fintype G] [Fintype R] [Fintype T]

noncomputable def q103 (pu : A × Q → U → ℝ) (px : U × Q → B × G → ℝ)
    (aq : A × Q) (b : B) := ∑ u, pu aq u * ∑ m, px (u,aq.2) (b,m)

omit [Fintype Q] [Fintype A] in
lemma q52 (pu : A × Q → U → ℝ) (px : U × Q → B × G → ℝ)
    (hu : IsKernel pu) (hx : IsKernel px) (aq : A × Q) : IsPmf (q103 pu px aq) := by
  constructor
  · intro b
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hu.1 _ _) (Finset.sum_nonneg fun m _ => hx.1 _ _)
  · unfold q103
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Fintype.sum_prod_type, hx.2, mul_one]
    exact hu.2 _

noncomputable def q100 (adder : B → R → T) (pb : B → ℝ) (pr : R → ℝ) :=
  push (fun br : B × R => adder br.1 br.2) (fun br => pb br.1 * pr br.2)

lemma q26 (adder : B → R → T) (pb : B → ℝ) (pr : R → ℝ)
    (hb : ∑ b, pb b = 1) (hr : ∑ r, pr r = 1) :
    ∑ t, q100 adder pb pr t = 1 := by
  simp [q100,q56,Fintype.sum_prod_type,← Finset.mul_sum,hr,hb]

lemma q61 (adder : B → R → T) (pq : Q → ℝ) (pa : Q → A → ℝ)
    (pu : A × Q → U → ℝ) (px : U × Q → B × G → ℝ) (pr : A × Q → R → ℝ)
    (hu : IsKernel pu) (hx : IsKernel px) (hr : IsKernel pr) :
    CE (q88 pq pa pu px pr) (fun i => adder (q111 i).1 (q109 i)) (fun i => (q107 i,q108 i)) =
      ∑ q, ∑ a, pq q * pa q a * ent (q100 adder (q103 pu px (a,q)) (pr (a,q))) := by
  let p := q88 pq pa pu px pr
  let ctx (i : q105 Q A U B G R) := (q107 i,q108 i)
  let t (i : q105 Q A U B G R) := adder (q111 i).1 (q109 i)
  let k (aq : A × Q) := q100 adder (q103 pu px aq) (pr aq)
  have hctx (q : Q) (a : A) : push ctx p (a,q) = pq q * pa q a := by
    unfold ctx p q107 q108 q88 q69 extend push
    simp only [Fintype.sum_prod_type, Prod.mk.injEq]
    simp [← Finset.mul_sum,hx.2,hr.2,hu.2,eq_comm, and_comm,
      ite_and, ← Fintype.sum_prod_type]
  have hj (aq : A × Q) (o : T) : push (fun i => (ctx i,t i)) p (aq,o) = push ctx p aq * k aq o := by
    obtain ⟨a,q⟩ := aq
    rw [hctx]
    unfold p ctx t q107 q108 q111 q109 q88 q69 extend push k q100 q103
    simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ← Finset.ite_sum_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [push,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,mul_ite,mul_zero]
    -- Align the source-mixture, relay, and mask summations.
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : adder b r = o
    · simp only [he,ite_true]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro m _
      ring
    · simp [he]
  change H p (fun i => (ctx i,t i)) - H p ctx = _
  rw [q75 p ctx t k (fun aq => q26 _ _ _ (q52 pu px hu hx aq).2 (hr.2 aq)) hj,
    add_sub_cancel_left,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [hctx,k]

lemma q19 (r : Bit) : Function.Injective fun b => q53 b r := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change a.val+r.val=b.val+r.val at he
  omega

lemma q8 (p q : Bit → ℝ) (hp : IsPmf p) (hq : IsPmf q) :
    ent (q100 q53 p q) ≤ 3/2 := by
  have hp2 := hp.2
  have hq2 := hq.2
  rw [Fin.sum_univ_two] at hp2 hq2
  have hp0 : p 0 = 1 - p 1 := by linarith
  have hq0 : q 0 = 1 - q 1 := by linarith
  have he : q100 q53 p q = ![(1-p 1)*(1-q 1),p 1*(1-q 1)+(1-p 1)*q 1,p 1*q 1] := by
    funext o
    fin_cases o <;> norm_num [q100,push,Fintype.sum_prod_type,Fin.sum_univ_two,q53,hp0,hq0]
    ring
  rw [he]
  exact q1 _ _ (hp.1 _) (by linarith [hp.1 0]) (hq.1 _) (by linarith [hq.1 0])

lemma q48 (pq : Q → ℝ) (pa : Q → A → ℝ) (g : Q → A → ℝ) (c : ℝ)
    (hq : IsPmf pq) (ha : IsKernel pa) (hg : ∀ q a, g q a ≤ c) :
    ∑ q, ∑ a, pq q * pa q a * g q a ≤ c := by
  calc
    _ ≤ ∑ q, ∑ a, pq q * pa q a * c := Finset.sum_le_sum (fun q _ => Finset.sum_le_sum
      (fun a _ => mul_le_mul_of_nonneg_left (hg q a) (mul_nonneg (hq.1 _) (ha.1 _ _))))
    _ = c := by simp [← Finset.sum_mul,← Finset.mul_sum,ha.2,hq.2]

theorem q22 : coverElGamalTheorem7Rate (q91 (G := Bit) q53) ≤ 3/2 := by
  unfold coverElGamalTheorem7Rate
  apply Real.sSup_le
  · rintro r ⟨_,_,_,_,pq,pa,pu,px,pr,pv,hq,ha,hu,hx,hr,hv,rfl⟩
    rw [q5,q4 q53 q19 pq pa pu px pr pv hq ha hu hx hr hv]
    apply le_trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [q61 q53 pq pa pu px pr hu hx hr]
    exact q48 _ _ _ _ hq ha (fun q a => q8 _ _ (q52 _ _ hu hx _) ⟨hr.1 _,hr.2 _⟩)
  · norm_num

end RelayAdderUpper

namespace RelayFullObservation
open RelayEntropy RelayMaskedLaw RelayAdderUpper OMA.S_itp_relay_channel
open scoped Classical BigOperators
variable {Ω B G R T V C E : Type} [Fintype Ω] [Fintype B] [Fintype G] [Fintype R] [Fintype T]
  [Fintype V] [Fintype C] [Fintype E]

lemma q87 (p : Ω → ℝ) (x : Ω → B) (y : Ω → V) (c : Ω → C) :
    MI p x y c = CE p x c - CE p x (fun i => (c i,y i)) := by
  have h : MI p x y c = MI p y x c := by
    unfold MI
    rw [q79,q79]
    rw [q40 p (fun i => (x i,y i,c i)) (fun i => (y i,x i,c i))
      (fun i j => by simp only [Prod.mk.injEq]; tauto)]
    ring
  rw [h,q104]

noncomputable def point (x : B) (y : B) : ℝ := if y=x then 1 else 0

omit [Fintype E] in
lemma q36 (f : E → B) : IsKernel (fun i => point (f i)) := by
  exact ⟨fun i b => by change 0 ≤ (if b=f i then (1:ℝ) else 0); positivity, fun i => by simp [point]⟩

omit [Fintype B] in
lemma q31 (p : Ω → ℝ) (f : Ω → B) :
    extend p (fun i => point (f i)) = push (fun i => (i,f i)) p := by
  funext ⟨i,b⟩
  simp [extend,point,push,Prod.mk.injEq,ite_and,eq_comm,mul_ite]

lemma q86 (p : Ω → ℝ) (f : Ω → B) (x : B → V) (c : B → C) :
    CE (push f p) x c = CE p (fun i => x (f i)) (fun i => c (f i)) := by
  simp only [CE,q96]

abbrev Tiny := Fin 1

noncomputable def single (_ : Tiny) : ℝ := 1
lemma single_pmf : IsPmf single := by simp [IsPmf,single]
lemma q23 {I : Type} : IsKernel (fun _ : I => single) :=
  ⟨fun _ => single_pmf.1,fun _ => single_pmf.2⟩

noncomputable def q10 [AddGroup G] (adder : B → R → T) (px : B × G → ℝ) (pr : R → ℝ)
    (e : B × G ≃ V) :=
  q82 (thm7Joint (q91 adder) single (fun _ => single) (fun _ => single)
    (fun _ => px) (fun _ => pr) (fun i v => point (e i.2.2.1) v))

set_option maxHeartbeats 1500000 in
theorem q7 [AddGroup G] (adder : B → R → T) (hinj : ∀ r, Function.Injective (fun b => adder b r))
    (px : B × G → ℝ) (pr : R → ℝ) (hx : IsPmf px) (hr : IsPmf pr) (e : B × G ≃ V) :
    q10 adder px pr e = (ent (q100 adder (push Prod.fst px) pr),ent px,
      ent (q100 adder (push Prod.fst px) pr)) := by
  let p := q88 single (fun _ => single) (fun _ => single) (fun _ => px) (fun _ => pr)
  let t (i : q105 Tiny Tiny Tiny B G R) := adder (q111 i).1 (q109 i)
  let q := @q108 Tiny Tiny Tiny B R G
  let a := @q107 Tiny Tiny Tiny B R G
  let r := @q109 Tiny Tiny Tiny B R G
  let x := @q111 Tiny Tiny Tiny B R G
  let u := @q110 Tiny Tiny Tiny B R G
  let y (s : (q105 Tiny Tiny Tiny B G R × G) × V) := (t s.1.1,(q111 s.1.1).2+s.1.2)
  let z (s : (q105 Tiny Tiny Tiny B G R × G) × V) := ((q111 s.1.1).1,s.1.2)
  let f (j : q105 Tiny Tiny Tiny B G R × G) := e ((q111 j.1).1,j.2)
  let k (j : q105 Tiny Tiny Tiny B G R × G) := point (f j)
  let pN := extend p (fun _ => q95 G)
  let μ := extend pN k
  let c (s : (q105 Tiny Tiny Tiny B G R × G) × V) := (r s.1.1,y s)
  have hxk : IsKernel (fun _ : Tiny × Tiny => px) := ⟨fun _ => hx.1,fun _ => hx.2⟩
  have hrk : IsKernel (fun _ : Tiny × Tiny => pr) := ⟨fun _ => hr.1,fun _ => hr.2⟩
  have hv := q36 (fun i : Tiny × R × (B × G) × Tiny => e i.2.2.1)
  have hk : IsKernel k := q36 f
  have hp : ∑ i, p i = 1 := q51 _ _ _ _ _ single_pmf q23 q23 hxk hrk
  have re : ∀ i j, c i = c j → (x i.1.1 = x j.1.1 ↔ z i = z j) := by
    intro i j h
    exact q11 (congrArg (fun t => t.2.2) h)
  have hmargin : MI μ z Prod.snd (fun s => (u s.1.1,r s.1.1,y s,q s.1.1)) =
      CE μ (fun s => x s.1.1) c := by
    rw [q87]
    have hz : CE μ z (fun i => ((u i.1.1,r i.1.1,y i,q i.1.1),i.2)) = 0 := by
      change CE (extend pN (fun i => point (f i))) z _ = 0
      rw [q31,q86]
      apply q17
      intro i j h
      apply e.injective
      exact congrArg (fun w : (Tiny × R × (T × G) × Tiny) × V => w.2) h
    rw [hz,sub_zero, q49 μ z _ c (fun i j => by simp [c,Prod.mk.injEq,Subsingleton.elim (u i.1.1) (u j.1.1),Subsingleton.elim (q i.1.1) (q j.1.1)])]
    unfold CE
    congr 1
    apply q40
    intro i j
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,(re i j h.1).2 h.2⟩,fun h => ⟨h.1,(re i j h.1).1 h.2⟩⟩
  have mi : MI μ (fun s => x s.1.1) y (fun s => r s.1.1) = CE p t r := by
    have h := q66 p hp k hk x t r (fun i => Equiv.addLeft (x i).2)
    refine h.trans ?_
    rw [q104, q17 p t (fun i => (r i,x i)),sub_zero]
    intro i j h
    change adder (x i).1 (r i) = adder (x j).1 (r j)
    rw [show x i = x j from congrArg (fun w : R × (B × G) => w.2) h,
      show r i = r j from congrArg (fun w : R × (B × G) => w.1) h]
  rw [q87] at mi
  have hxR : CE μ (fun s => x s.1.1) (fun s => r s.1.1) = ent px := by
    rw [q84 _ k hk.2 (fun j => x j.1) (fun j => r j.1),
      q84 _ _ (fun _ => q25) x r]
    let pref := q69 single (fun _ => single) (fun _ => single) (fun _ => pr)
    change CE (extend pref (fun _ => px)) (fun s => s.2) (fun s => s.1.2) = ent px
    refine (q85 pref (fun _ => px) (fun _ => hx.2) Prod.snd (fun _ => id) (fun _ => px)
      (fun _ => hx.2) (fun _ => q93 px)).trans ?_
    rw [← Finset.sum_mul]
    have hs : ∑ i, q69 single (fun _ => single) (fun _ => single) (fun _ => pr) i = 1 := by
      simp [q69,Fintype.sum_prod_type,single,hr.2]
    change (∑ i, pref i) * ent px = ent px
    rw [show (∑ i, pref i) = 1 from hs,one_mul]
  have hm : CE p t (fun i => (a i,r i,q i)) +
      MI μ z Prod.snd (fun s => (u s.1.1,r s.1.1,y s,q s.1.1)) = ent px := by
    rw [q49 p t _ r (fun i j => by simp [Subsingleton.elim (a i) (a j),Subsingleton.elim (q i) (q j)]),hmargin]
    change CE μ (fun s => x s.1.1) (fun s => r s.1.1) - CE μ (fun s => x s.1.1) c = CE p t r at mi
    linarith
  have hd : CE p t (fun i => (a i,q i)) = ent (q100 adder (push Prod.fst px) pr) := by
    rw [q61 adder single (fun _ => single) (fun _ => single) (fun _ => px)
      (fun _ => pr) q23 hxk hrk]
    simp only [Fin.sum_univ_one,single,one_mul,mul_one]
    congr 2
    funext b
    simp [q103,single,push,Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun (x : B) (m : G) => if x=b then px (x,m) else 0)]
    simp
  have hq : CE p t q = CE p t (fun i => (a i,q i)) :=
    q49 _ _ _ _ (fun _ _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  unfold q10
  rw [q4 adder hinj _ _ _ _ _ _ single_pmf q23 q23 hxk hrk hv]
  change (CE p t q, CE p t (fun i => (a i,r i,q i)) + MI μ z Prod.snd
    (fun s => (u s.1.1,r s.1.1,y s,q s.1.1)), CE p t (fun i => (a i,q i))) = _
  rw [hm,hq,hd]


end RelayFullObservation

namespace RelayCodeSimulation
open OMA.S_itp_relay_channel
open scoped BigOperators Classical

structure Code (X R Y Z : Type) (n M : ℕ) where
  enc : Fin M → Fin n → X
  relay : (i : Fin n) → (Fin i.val → Z) → R
  dec : (Fin n → Y) → Fin M

variable {X R Y Z : Type} {n M : ℕ}

def past (z : Fin n → Z) (i : Fin n) (j : Fin i.val) := z ⟨j.val, j.isLt.trans i.isLt⟩

noncomputable def path (K : X × R → Y × Z → ℝ) (c : Code X R Y Z n M)
    (m : Fin M) (z : Fin n → Z) (y : Fin n → Y) :=
  ∏ i, K (c.enc m i,c.relay i (past z i)) (y i,z i)

noncomputable def loss [Fintype Y] [Fintype Z] (K : X × R → Y × Z → ℝ) (c : Code X R Y Z n M)
    (m : Fin M) := ∑ z, ∑ y, if c.dec y ≠ m then path K c m z y else 0

noncomputable def err [Fintype Y] [Fintype Z] (K : X × R → Y × Z → ℝ) (c : Code X R Y Z n M) :=
  (1 / (M:ℝ)) * ∑ m, loss K c m

def idx (i : Fin n) (b : Fin 2) : Fin (n*2) := finProdFinEquiv (i,b)

def words {S T : Type} (e : T ≃ S × S) (n : ℕ) : (Fin (n*2) → S) ≃ (Fin n → T) where
  toFun w i := e.symm (w (idx i 0),w (idx i 1))
  invFun w k := let ib := finProdFinEquiv.symm k
                if ib.2 = 0 then (e (w ib.1)).1 else (e (w ib.1)).2
  left_inv w := by
    funext k
    obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective k
    fin_cases b <;> simp [idx]
  right_inv w := by
    funext i
    simp [idx]

structure PairSim {X' R' Y' Z' : Type} (K : X × R → Y × Z → ℝ) (L : X' × R' → Y' × Z' → ℝ) where
  src : X' ≃ X × X
  dest : Y' ≃ Y × Y
  obs : Z' ≃ Z × Z
  first : R' → R
  next : R' → Z → R
  factor : ∀ x s y z, L (x,s) (y,z) =
    K ((src x).1,first s) ((dest y).1,(obs z).1) *
    K ((src x).2,next s (obs z).1) ((dest y).2,(obs z).2)

namespace PairSim
variable {X' R' Y' Z' : Type} {K : X × R → Y × Z → ℝ} {L : X' × R' → Y' × Z' → ℝ}

def act (d : PairSim K L) (c : Code X' R' Y' Z' n M)
    (i : Fin n) (b : Fin 2) (h : Fin (idx i b).val → Z) : R := by
  let old : Fin i.val → Z' := fun j => d.obs.symm
    (h ⟨2*j.val, by change _ < b.val + 2*i.val; omega⟩,
     h ⟨2*j.val+1, by change _ < b.val + 2*i.val; omega⟩)
  let s := c.relay i old
  exact if hb : b=0 then d.first s else d.next s
    (h ⟨2*i.val,by change _ < b.val + 2*i.val; have := b.isLt; have : b.val ≠ 0 := fun he => hb (Fin.ext he); omega⟩)

def run (d : PairSim K L) (c : Code X' R' Y' Z' n M) : Code X R Y Z (n*2) M where
  enc m := (words d.src n).symm (c.enc m)
  relay := Equiv.piCongrLeft (fun k : Fin (n*2) => (Fin k.val → Z) → R) finProdFinEquiv
    (fun t => d.act c t.1 t.2)
  dec w := c.dec (words d.dest n w)

lemma run_enc (d : PairSim K L) (c : Code X' R' Y' Z' n M) (m : Fin M) (i : Fin n) :
    ((d.run c).enc m (idx i 0),(d.run c).enc m (idx i 1)) = d.src (c.enc m i) := by
  change ( (if (finProdFinEquiv.symm (idx i 0)).2 = 0 then _ else _),
    (if (finProdFinEquiv.symm (idx i 1)).2 = 0 then _ else _)) = _
  simp only [idx,Equiv.symm_apply_apply, if_true, (by decide : (1 : Fin 2) ≠ 0), if_false]

lemma run_relay (d : PairSim K L) (c : Code X' R' Y' Z' n M) (z : Fin (n*2) → Z) (i : Fin n) :
    let s := c.relay i (past (words d.obs n z) i)
    ((d.run c).relay (idx i 0) (past z (idx i 0)), (d.run c).relay (idx i 1) (past z (idx i 1))) =
      (d.first s, d.next s (z (idx i 0))) := by
  have hact (b : Fin 2) : (d.run c).relay (idx i b) = d.act c i b := by
    exact Equiv.piCongrLeft_apply_apply _ _ _ (i,b)
  rw [hact,hact]
  simp only [act, dite_true, dif_neg (by decide : (1 : Fin 2) ≠ 0)]
  congr 1 <;> congr 1 <;> try congr 1
  all_goals first
    | rfl
    | (apply congrArg z; apply Fin.ext; simp [idx])
    | (funext j; apply congrArg; apply Prod.ext <;> apply congrArg z <;> apply Fin.ext <;> simp [idx, Nat.add_comm])

lemma path_pair (d : PairSim K L) (c : Code X' R' Y' Z' n M)
    (m : Fin M) (z : Fin (n*2) → Z) (y : Fin (n*2) → Y) :
    path K (d.run c) m z y = path L c m (words d.obs n z) (words d.dest n y) := by
  unfold path
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two,d.factor]
  have he := d.run_enc c m i
  have hr := d.run_relay c z i
  dsimp only at hr
  change K (_,_) (_,_) * K (_,_) (_,_) = _
  simp only [words,Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have h0 : (d.run c).relay (idx i 0) (past z (idx i 0)) = _ := congrArg Prod.fst hr
  have h1 : (d.run c).relay (idx i 1) (past z (idx i 1)) = _ := congrArg Prod.snd hr
  dsimp only at h0 h1
  rw [← he]
  change K (_, (d.run c).relay (idx i 0) _) _ * K (_, (d.run c).relay (idx i 1) _) _ = _
  unfold idx at h0 h1 ⊢
  rw [h0,h1]
  rfl

lemma err_pair [Fintype Y] [Fintype Z] [Fintype Y'] [Fintype Z']
    (d : PairSim K L) (c : Code X' R' Y' Z' n M) : err K (d.run c) = err L c := by
  unfold err loss
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Fintype.sum_equiv (words d.obs n)
  intro z
  apply Fintype.sum_equiv (words d.dest n)
  intro y
  rw [d.path_pair c m z y]
  rfl

end PairSim
end RelayCodeSimulation

namespace RelayCodeSimulation
open OMA.S_itp_relay_channel
open scoped BigOperators Classical
variable {X R Y Z : Type} [Fintype Y] [Fintype Z] {n M : ℕ}
variable {K : X × R → Y × Z → ℝ}

def Code.pad (c : Code X R Y Z n M) (x : X) (r : R) : Code X R Y Z (n+1) M where
  enc m := Fin.snoc (c.enc m) x
  relay := Fin.lastCases (motive := fun k : Fin (n+1) => (Fin k.val → Z) → R)
    (fun _ => r) (fun i => c.relay i)
  dec y := c.dec (Fin.init y)

omit [Fintype Y] [Fintype Z] in
lemma q81 (c : Code X R Y Z n M) (x : X) (r : R) (m : Fin M)
    (z : Fin n → Z) (y : Fin n → Y) (z' : Z) (y' : Y) :
    path K (c.pad x r) m (Fin.snoc z z') (Fin.snoc y y') = path K c m z y * K (x,r) (y',z') := by
  simp only [path, Fin.prod_univ_castSucc, Code.pad, Fin.snoc_castSucc,Fin.snoc_last,
    Fin.lastCases_last,Fin.lastCases_castSucc]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have he : past (Fin.snoc z z') i.castSucc = past z i := by
    funext j
    exact @Fin.snoc_castSucc n (fun _ => Z) z' z ⟨j.val,j.isLt.trans i.isLt⟩
  rw [he]

lemma q89 (hK : IsKernel K) (c : Code X R Y Z n M) (x : X) (r : R) :
    err K (c.pad x r) = err K c := by
  unfold err loss
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Z)).sum_comp,Fintype.sum_prod_type]
  simp_rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Y)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ z', ∑ z, ∑ y', ∑ y, if (c.pad x r).dec (Fin.snoc y y') ≠ m then
    path K (c.pad x r) m (Fin.snoc z z') (Fin.snoc y y') else 0) = _
  simp_rw [q81]
  simp only [Code.pad,Fin.init_snoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  conv_lhs => enter [2,z',2,y']; rw [Finset.sum_congr rfl (fun y _ =>
    show (if c.dec y ≠ m then path K c m z y * K (x,r) (y',z') else 0) =
      (if c.dec y ≠ m then path K c m z y else 0) * K (x,r) (y',z') by split_ifs <;> simp)]
  simp_rw [← Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm,← Fintype.sum_prod_type,hK.2,mul_one]

lemma q78 {M' : ℕ} (hM' : 0 < M') (hM : M' ≤ M) (hK : IsKernel K)
    (c : Code X R Y Z n M) : ∃ d : Code X R Y Z n M', err K d ≤ err K c := by
  have hpos := hM'.trans_le hM
  let : NeZero M := ⟨hpos.ne'⟩
  let : NeZero M' := ⟨hM'.ne'⟩
  let f (a : Fin M) (i : Fin M') := a + Fin.castLE hM i
  let sumloss a := ∑ i, loss K c (f a i)
  have ht : ∑ a, sumloss a = (M':ℝ) * ∑ m, loss K c m := by
    unfold sumloss
    rw [Finset.sum_comm]
    have he (i : Fin M') : (∑ a, loss K c (f a i)) = ∑ m, loss K c m :=
      Equiv.sum_comp (Equiv.addRight (Fin.castLE hM i)) (loss K c)
    simp [he]
  have hav : ∃ a, (M:ℝ) * sumloss a ≤ (M':ℝ) * ∑ m, loss K c m := by
    by_contra! h
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin M)) (fun a _ => h a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,ht] at hs
    exact lt_irrefl _ hs
  obtain ⟨a,ha⟩ := hav
  have hi : Function.Injective (f a) := fun i j h => Fin.ext (congrArg (fun t : Fin M => t.val) (show Fin.castLE hM i = Fin.castLE hM j from add_left_cancel h))
  let d : Code X R Y Z n M' := ⟨fun i => c.enc (f a i),c.relay,fun y => Function.invFun (f a) (c.dec y)⟩
  refine ⟨d,?_⟩
  have hl (i : Fin M') : loss K d i ≤ loss K c (f a i) := by
    apply Finset.sum_le_sum
    intro z _
    apply Finset.sum_le_sum
    intro y _
    have hn : 0 ≤ path K c (f a i) z y := Finset.prod_nonneg (fun _ _ => hK.1 _ _)
    by_cases he : c.dec y = f a i
    · simp [d,he,Function.leftInverse_invFun hi i]
    · simp only [he,ne_eq,not_false_eq_true,ite_true]
      split_ifs
      · exact hn
      · exact le_rfl
  have hi' := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hl i)
  unfold err
  rw [one_div,one_div,← div_eq_inv_mul,← div_eq_inv_mul]
  apply (div_le_div_iff₀ (by exact_mod_cast hM') (by exact_mod_cast hpos)).2
  change (∑ i, loss K d i) * M ≤ _ 
  have h' := mul_le_mul_of_nonneg_left hi' (by positivity : (0:ℝ) ≤ M)
  change (M:ℝ) * _ ≤ (M:ℝ) * sumloss a at h'
  linarith

noncomputable def q80 (n : ℕ) (v : ℝ) := max 1 ⌊(2:ℝ) ^ ((n:ℝ)*v)⌋₊

lemma q13 [Fintype X] [Fintype R] (v : ℝ) : IsRelayAchievable K v ↔
    0 ≤ v ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ c : Code X R Y Z n (q80 n v), err K c ≤ ε := by
  constructor
  · rintro ⟨hv,hh⟩
    refine ⟨hv,fun ε he => ?_⟩
    obtain ⟨N,hN⟩ := hh ε he
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨e,r,d,h⟩ := hN n hn
    exact ⟨⟨e,r,d⟩,h⟩
  · rintro ⟨hv,hh⟩
    refine ⟨hv,fun ε he => ?_⟩
    obtain ⟨N,hN⟩ := hh ε he
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨c,h⟩ := hN n hn
    exact ⟨c.enc,c.relay,c.dec,h⟩

variable {X' R' Y' Z' : Type} [Fintype X] [Fintype R] [Fintype X'] [Fintype R']
  [Fintype Y'] [Fintype Z'] {L : X' × R' → Y' × Z' → ℝ}

/-- Every strictly smaller per-use rate runs at every sufficiently large physical length. -/
theorem PairSim.achievable (d : PairSim K L) (hK : IsKernel K) (x₀ : X) (r₀ : R)
    {s v : ℝ} (hs : IsRelayAchievable L s) (hv : 0 ≤ v) (hvs : 2*v < s) :
    IsRelayAchievable K v := by
  rw [q13] at hs ⊢
  refine ⟨hv,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := hs.2 ε he
  obtain ⟨D,hD⟩ := exists_nat_gt (v/(s-2*v))
  have hgap := (div_lt_iff₀ (by linarith : 0 < s-2*v)).1 hD
  refine ⟨2*(max N D),fun n hn => ?_⟩
  let k := n/2
  have hkN : N ≤ k := by dsimp [k]; omega
  have hkD : D ≤ k := by dsimp [k]; omega
  have hlen : n=k*2 ∨ n=k*2+1 := by dsimp [k]; omega
  have he' : (n:ℝ)*v ≤ (k:ℝ)*s := by
    have hkDr : (D:ℝ) ≤ k := by exact_mod_cast hkD
    have h := mul_le_mul_of_nonneg_right hkDr (by linarith : 0 ≤ s-2*v)
    rcases hlen with hlen | hlen <;> rw [hlen] <;> push_cast <;> nlinarith
  have hcount : q80 n v ≤ q80 k s := max_le_max_left _ (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he'))
  obtain ⟨c,hc⟩ := hN k hkN
  obtain ⟨c',hc'⟩ := q78 (M' := q80 n v) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    hcount hK (d.run c)
  have hε := hc'.trans ((d.err_pair c).le.trans hc)
  have transport {j : ℕ} (h : j=n) (c : Code X R Y Z j (q80 n v)) (hc : err K c ≤ ε) :
      ∃ c : Code X R Y Z n (q80 n v), err K c ≤ ε := by
    subst j
    exact ⟨c,hc⟩
  rcases hlen with hlen | hlen
  · exact transport hlen.symm c' hε
  · exact transport hlen.symm (c'.pad x₀ r₀) ((q89 hK c' _ _).le.trans hε)

end RelayCodeSimulation

namespace RelayRelabel
open RelayEntropy RelayCodeSimulation OMA.S_itp_relay_channel
open scoped BigOperators Classical
variable {X R Y Z X' R' Y' Z' : Type}
variable [Fintype X] [Fintype R] [Fintype Y] [Fintype Z]
  [Fintype X'] [Fintype R'] [Fintype Y'] [Fintype Z']
variable {K : X × R → Y × Z → ℝ} {L : X' × R' → Y' × Z' → ℝ}

structure Iso (K : X × R → Y × Z → ℝ) (L : X' × R' → Y' × Z' → ℝ) where
  x : X ≃ X'
  r : R ≃ R'
  y : Y ≃ Y'
  z : Z ≃ Z'
  law : ∀ x₀ r₀ y₀ z₀, L (x x₀,r r₀) (y y₀,z z₀) = K (x₀,r₀) (y₀,z₀)

def Iso.symm (d : Iso K L) : Iso L K where
  x := d.x.symm
  r := d.r.symm
  y := d.y.symm
  z := d.z.symm
  law x r y z := by simpa using (d.law (d.x.symm x) (d.r.symm r) (d.y.symm y) (d.z.symm z)).symm

omit [Fintype X] [Fintype R] [Fintype X'] [Fintype R'] in
lemma Iso.kernel (d : Iso K L) (hk : IsKernel K) : IsKernel L := by
  constructor
  · rintro ⟨x,r⟩ ⟨y,z⟩
    rw [d.symm.law x r y z |>.symm]
    exact hk.1 _ _
  · rintro ⟨x,r⟩
    rw [← (d.y.prodCongr d.z).sum_comp]
    refine Eq.trans (Finset.sum_congr rfl (fun o _ => ?_)) (hk.2 (d.x.symm x,d.r.symm r))
    obtain ⟨y,z⟩ := o
    simpa using d.law (d.x.symm x) (d.r.symm r) y z

def Iso.code (d : Iso K L) {n M} (c : Code X R Y Z n M) : Code X' R' Y' Z' n M where
  enc m i := d.x (c.enc m i)
  relay i h := d.r (c.relay i fun j => d.z.symm (h j))
  dec y := c.dec fun i => d.y.symm (y i)

omit [Fintype X] [Fintype R] [Fintype X'] [Fintype R'] in
lemma Iso.err (d : Iso K L) {n M} (c : Code X R Y Z n M) : err L (d.code c) = err K c := by
  unfold RelayCodeSimulation.err loss
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) d.z)
  intro z
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) d.y)
  intro y
  simp [code,path,past,d.law]
  rfl

lemma Iso.ach (d : Iso K L) {v} (h : IsRelayAchievable K v) : IsRelayAchievable L v := by
  refine ⟨h.1,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h.2 ε he
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨ee,rr,dd,hh⟩ := hN n hn
  let c : Code X R Y Z n _ := ⟨ee,rr,dd⟩
  exact ⟨(d.code c).enc,(d.code c).relay,(d.code c).dec,(d.err c).le.trans hh⟩

lemma Iso.cap (d : Iso K L) : relayCapacity K = relayCapacity L := by
  unfold relayCapacity
  congr 1
  ext v
  exact ⟨d.ach,d.symm.ach⟩

variable {Q A U V : Type} [Fintype Q] [Fintype A] [Fintype U] [Fintype V]

lemma q77 {Ω X₁ X₂ Y₁ Y₂ C₁ C₂ : Type} [Fintype Ω] [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] [Fintype C₁] [Fintype C₂] (p : Ω → ℝ) (x₁ : Ω → X₁) (x₂ : Ω → X₂)
    (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) (c₁ : Ω → C₁) (c₂ : Ω → C₂)
    (hx : ∀ i j, x₁ i = x₁ j ↔ x₂ i = x₂ j)
    (hy : ∀ i j, y₁ i = y₁ j ↔ y₂ i = y₂ j)
    (hc : ∀ i j, c₁ i = c₁ j ↔ c₂ i = c₂ j) :
    MI p x₁ y₁ c₁ = MI p x₂ y₂ c₂ := by
  unfold MI
  rw [q79,q79]
  congr 1
  · congr 1
    · congr 1 <;> apply q40 <;> intro i j <;> simp only [Prod.mk.injEq,hx,hy,hc]
    · apply q40; intro i j; simp only [Prod.mk.injEq,hx,hy,hc]
  · exact q40 p _ _ hc

abbrev Row (Q A U X R Y Z V : Type) := Q × A × U × X × R × Y × Z × V

def Iso.row (d : Iso K L) : Row Q A U X R Y Z V ≃ Row Q A U X' R' Y' Z' V :=
  (Equiv.refl Q).prodCongr ((Equiv.refl A).prodCongr ((Equiv.refl U).prodCongr
    (d.x.prodCongr (d.r.prodCongr (d.y.prodCongr (d.z.prodCongr (Equiv.refl V)))))))

omit [Fintype X'] [Fintype R'] [Fintype Y'] [Fintype Z'] in
lemma Iso.joint (d : Iso K L) (pq : Q → ℝ) (pa : Q → A → ℝ) (pu : A × Q → U → ℝ)
    (px : U × Q → X → ℝ) (pr : A × Q → R → ℝ) (pv : U × R × Z × Q → V → ℝ) :
    thm7Joint L pq pa pu (fun i x => px i (d.x.symm x)) (fun i r => pr i (d.r.symm r))
      (fun i => pv (i.1,d.r.symm i.2.1,d.z.symm i.2.2.1,i.2.2.2)) =
      push d.row (thm7Joint K pq pa pu px pr pv) := by
  funext t
  obtain ⟨⟨q,a,u,x,r,y,z,v⟩,rfl⟩ := d.row.surjective t
  simp only [push,Equiv.apply_eq_iff_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [row,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,thm7Joint,Equiv.symm_apply_apply,d.law]

set_option maxHeartbeats 800000 in
lemma Iso.minRate (d : Iso K L) (p : Row Q A U X R Y Z V → ℝ) :
    thm7MinRate (push d.row p) = thm7MinRate p := by
  rw [q5,q5]
  apply congrArg q92
  change q82 (push (fun t : Row Q A U X R Y Z V => (t.1,t.2.1,t.2.2.1,d.x t.2.2.2.1,
    d.r t.2.2.2.2.1,d.y t.2.2.2.2.2.1,d.z t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2)) p) = _
  rw [q58]
  unfold q82 three
  repeat' first
    | (apply q77 <;> intro i j <;> solve | simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq])
    | apply congrArg₂ Prod.mk
    | apply congrArg₂ HSub.hSub
    | apply congrArg₂ HAdd.hAdd

/-- Rates before taking the supremum in the catalogue definition. -/
def q14 (W : X × R → Y × Z → ℝ) : Set ℝ :=
  {s | ∃ q a u v pq pa pu px pr pv, IsPmf pq ∧ IsKernel pa ∧ IsKernel pu ∧
    IsKernel px ∧ IsKernel pr ∧ IsKernel pv ∧
    s = thm7MinRate (@thm7Joint X R Y Z (Fin q) (Fin a) (Fin u) (Fin v) W pq pa pu px pr pv)}

lemma Iso.candidates (e : Iso K L) : q14 K ⊆ q14 L := by
  rintro s ⟨q,a,u,v',pq,pa,pu,px,pr,pv,hq,ha,hu,hx,hr,hv,he⟩
  refine ⟨q,a,u,v',pq,pa,pu,fun i x => px i (e.x.symm x),fun i r => pr i (e.r.symm r),
    fun i => pv (i.1,e.r.symm i.2.1,e.z.symm i.2.2.1,i.2.2.2),hq,ha,hu,
    ⟨fun _ _ => hx.1 _ _,fun i => (Equiv.sum_comp e.x.symm (px i)).trans (hx.2 _)⟩,
    ⟨fun _ _ => hr.1 _ _,fun i => (Equiv.sum_comp e.r.symm (pr i)).trans (hr.2 _)⟩,
    ⟨fun _ _ => hv.1 _ _,fun _ => hv.2 _⟩,?_⟩
  rw [e.joint,e.minRate,he]

lemma Iso.rate (d : Iso K L) : coverElGamalTheorem7Rate K = coverElGamalTheorem7Rate L :=
  congrArg sSup (Set.Subset.antisymm d.candidates d.symm.candidates)

/-- Transfer the universally quantified catalogue hypothesis to arbitrary named finite alphabets. -/
lemma q35 (hyp : type_of% @OMA.S_itp_relay_channel.main) (hK : IsKernel K) :
    relayCapacity K = coverElGamalTheorem7Rate K := by
  let ex := Fintype.equivFin X
  let er := Fintype.equivFin R
  let ey := Fintype.equivFin Y
  let ez := Fintype.equivFin Z
  let L (i : Fin (Fintype.card X) × Fin (Fintype.card R)) (o : Fin (Fintype.card Y) × Fin (Fintype.card Z)) :=
    K (ex.symm i.1,er.symm i.2) (ey.symm o.1,ez.symm o.2)
  let d : Iso K L := ⟨ex,er,ey,ez,fun x r y z => by simp [L]⟩
  exact d.cap.trans ((hyp _ _ _ _ L (d.kernel hK)).trans d.rate.symm)

end RelayRelabel

namespace RelayConcrete
open RelayEntropy RelayMaskedLaw RelayAdderUpper RelayCodeSimulation RelayAdderCertificate OMA.S_itp_relay_channel
open scoped BigOperators Classical
abbrev BB := Bit × Bit
abbrev TT := Fin 3 × Fin 3

def q101 (b s : BB) : TT :=
  (q53 b.1 s.1,q53 b.2 (q47 s.1 s.2 (b.1,0)))

theorem q50 (s : BB) : Function.Injective (fun b => q101 b s) := by
  intro i j h
  have h1 := q19 s.1 (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  change q53 i.2 (q47 _ _ (i.1,0)) = q53 j.2 (q47 _ _ (j.1,0)) at h2
  rw [h1] at h2
  exact Prod.ext h1 (q19 _ h2)

noncomputable abbrev K := q91 (G := Bit) q53
noncomputable abbrev L := q91 (G := BB) q101

lemma q21 {B R T G : Type} [Fintype B] [Fintype T] [Fintype G] [AddGroup G]
    (adder : B → R → T) : IsKernel (q91 (G := G) adder) := by
  refine ⟨fun i o => Finset.sum_nonneg fun n _ => ?_,fun i => (q56 _ _).trans q25⟩
  split_ifs
  · unfold q95; positivity
  · exact le_rfl

lemma q34 {B R T G : Type} [Fintype G] [AddGroup G] (a : B → R → T)
    (x : B × G) (r : R) (y : T × G) (z : B × G) :
    q91 a (x,r) (y,z) = if q64 a x r z.2 = (y,z) then q95 G z.2 else 0 := by
  unfold q91 push
  calc
    _ = _ := Finset.sum_eq_single z.2 (fun n _ hn => if_neg (fun h => hn
      (congrArg (fun o : (T × G) × (B × G) => o.2.2) h))) (by simp)
    _ = _ := by by_cases h : q64 a x r z.2 = (y,z) <;> simp [h]

def q72 {A B : Type} : (A × A) × (B × B) ≃ (A × B) × (A × B) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def q106 (b : BB) : ℝ := if b.1=b.2 then 1/3 else 1/6
noncomputable def pmask {B G : Type} [Fintype G] (p : B → ℝ) (x : B × G) := p x.1 * q95 G x.2

lemma uniform_pmf {G : Type} [Fintype G] [Nonempty G] : IsPmf (q95 G) :=
  ⟨fun _ => by unfold q95; positivity,q25⟩

lemma q68 {B G : Type} [Fintype B] [Fintype G] [Nonempty G]
    (p : B → ℝ) (hp : IsPmf p) : IsPmf (pmask (G := G) p) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) (uniform_pmf.1 _),?_⟩
  simp [pmask,Fintype.sum_prod_type,← Finset.mul_sum,q25,hp.2]

lemma unmask {B G : Type} [Fintype B] [Fintype G] [Nonempty G] (p : B → ℝ) :
    push Prod.fst (pmask (G := G) p) = p := by
  funext b
  simp [push,pmask,Fintype.sum_prod_type,← Finset.mul_sum,q25]

lemma q60 : IsPmf q106 := by
  refine ⟨fun _ => by unfold q106; positivity,?_⟩
  norm_num [q106,Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The pushforward of the source and strategy pmfs is the exact nine-cell histogram. -/
lemma q28 : q100 q101 q106 (q95 BB) = fun o : Fin 3 × Fin 3 => (q54 o.1 o.2 : ℝ) / 24 := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [q100,push,Fintype.sum_prod_type,Fin.sum_univ_two,
    q106,q95,q101,q53,q47,q54, Matrix.vecHead,Matrix.vecTail]

lemma q55 : ent (q100 q53 (q95 Bit) (q95 Bit)) = 3/2 := by
  have he : q100 q53 (q95 Bit) (q95 Bit) = ![1/4,1/2,1/4] := by
    funext i
    fin_cases i <;> norm_num [q100,push,q95,Fintype.sum_prod_type,Fin.sum_univ_two,q53]
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [he]
  norm_num [ent,Fin.sum_univ_succ,Real.negMulLog,Matrix.vecHead,Matrix.vecTail]
  simp only [one_div,Real.log_inv,h4]
  field_simp [show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']
  ring

lemma q67 : ent (pmask (G := Bit) (q95 Bit)) = 2 := by
  have h4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  norm_num [ent,pmask,q95,Fintype.sum_prod_type,Fin.sum_univ_two,Real.negMulLog]
  simp only [one_div,Real.log_inv,h4]
  field_simp [show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']

lemma q42 : ent (pmask (G := BB) q106) = 7/3 + Real.logb 2 3 := by
  have h12 : Real.log 12 = 2*Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ)=2^2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have h24 : Real.log 24 = 3*Real.log 2 + Real.log 3 := by
    rw [show (24:ℝ)=2^3*3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  norm_num [ent,pmask,q106,q95,Fintype.sum_prod_type,Fin.sum_univ_two,Real.negMulLog,Real.logb]
  simp only [one_div,Real.log_inv,h12,h24]
  field_simp [show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']
  ring

end RelayConcrete

namespace RelayDisproof
open RelayEntropy RelayMaskedLaw RelayAdderUpper RelayAdderCertificate RelayConcrete RelayFullObservation
  RelayCodeSimulation RelayRelabel OMA.S_itp_relay_channel
open scoped BigOperators Classical

variable {B G R T : Type} [Fintype B] [Fintype G] [Fintype R] [Fintype T] [AddGroup G]

lemma q62 (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) :
    ent p ≤ Fintype.card T / Real.log 2 := by
  unfold ent
  calc
    _ ≤ ∑ _ : T, 1 / Real.log 2 := Finset.sum_le_sum (fun t _ =>
      div_le_div_of_nonneg_right ((Real.negMulLog_le_one_sub_self (hp t)).trans (by linarith [hp t]))
        (Real.log_pos (by norm_num)).le)
    _ = _ := by simp [div_eq_mul_inv]

lemma q32 (adder : B → R → T) (hinj : ∀ r, Function.Injective (fun b => adder b r))
    (px : B × G → ℝ) (pr : R → ℝ) (hx : IsPmf px) (hr : IsPmf pr) :
    q92 (q10 adder px pr (Fintype.equivFin (B × G))) ≤
      coverElGamalTheorem7Rate (q91 (G := G) adder) := by
  let e := Fintype.equivFin (B × G)
  unfold coverElGamalTheorem7Rate
  apply le_csSup
  · refine ⟨(Fintype.card T : ℝ) / Real.log 2,?_⟩
    rintro s ⟨_,_,_,_,pq,pa,pu,pX,pR,pV,hq,ha,hu,hX,hR,hV,rfl⟩
    rw [q5,q4 adder hinj _ _ _ _ _ _ hq ha hu hX hR hV]
    apply le_trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [q61 adder _ _ _ _ _ hu hX hR]
    apply q48 _ _ _ _ hq ha
    intro q a
    apply q62
    intro t
    unfold q100 push
    exact Finset.sum_nonneg (fun br _ => by
      split_ifs
      · exact mul_nonneg ((q52 _ _ hu hX _).1 _) (hR.1 _ _)
      · exact le_rfl)
  · exact ⟨1,1,1,Fintype.card (B × G),single,fun _ => single,fun _ => single,fun _ => px,
      fun _ => pr,fun i => point (e i.2.2.1),single_pmf,q23,q23,
      ⟨fun _ => hx.1,fun _ => hx.2⟩,⟨fun _ => hr.1,fun _ => hr.2⟩,q36 _,rfl⟩

theorem q16 :
    q10 q53 (pmask (G := Bit) (q95 Bit)) (q95 Bit)
      (Fintype.equivFin (Bit × Bit)) = (3/2,2,3/2) := by
  rw [q7 q53 q19 _ _ (q68 _ uniform_pmf) uniform_pmf,
    unmask,q55,q67]

/-- All three constraints at the four-strategy witness, in bits per pair. -/
theorem q20 :
    q10 q101 (pmask (G := BB) q106) (q95 BB) (Fintype.equivFin (BB × BB)) =
    (11/6 + 3/4 * Real.logb 2 3, 7/3 + Real.logb 2 3, 11/6 + 3/4 * Real.logb 2 3) := by
  rw [q7 q101 q50 _ _ (q68 _ q60) uniform_pmf,
    unmask,q28,q12,q42]

theorem q37 : coverElGamalTheorem7Rate K = 3/2 := by
  apply le_antisymm q22
  have h := q32 q53 q19 (pmask (G := Bit) (q95 Bit)) (q95 Bit)
    (q68 _ uniform_pmf) uniform_pmf
  rw [q16] at h
  norm_num [q92] at h
  exact h

theorem q43 : 11/6 + 3/4 * Real.logb 2 3 ≤ coverElGamalTheorem7Rate L := by
  have h := q32 q101 q50 (pmask (G := BB) q106) (q95 BB)
    (q68 _ q60) uniform_pmf
  rw [q20] at h
  simpa only [q92,min_eq_right (by linarith only [strict_gap] : 11/6 + 3/4 * Real.logb 2 3 ≤ 7/3 + Real.logb 2 3),min_self] using h

theorem q29 : 3 < coverElGamalTheorem7Rate L := strict_gap.trans_le q43

theorem two_use_separation : 2 * coverElGamalTheorem7Rate K < coverElGamalTheorem7Rate L := by
  rw [q37]
  norm_num
  exact q29

lemma incompatible {X' R' Y' Z' : Type} [Fintype X'] [Fintype R'] [Fintype Y'] [Fintype Z']
    {W : X' × R' → Y' × Z' → ℝ} (sim : PairSim K W) (hW : IsKernel W)
    (h3W : 3 < coverElGamalTheorem7Rate W) (hyp : type_of% @OMA.S_itp_relay_channel.main) : False := by
  have cK : relayCapacity K = 3/2 := (q35 hyp (q21 (G := Bit) q53)).trans q37
  have cL : 3 < relayCapacity W := by
    rw [q35 hyp hW]
    exact h3W
  have hbound : BddAbove {s : ℝ | IsRelayAchievable K s} := by
    by_contra hb
    rw [relayCapacity,csSup_of_not_bddAbove hb,Real.sSup_empty] at cK
    norm_num at cK
  have hne : Set.Nonempty {s : ℝ | IsRelayAchievable W s} := by
    by_contra he
    rw [relayCapacity,Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty] at cL
    norm_num at cL
  obtain ⟨s,hs,h3⟩ := exists_lt_of_lt_csSup hne cL
  let v := (s+3)/4
  have hv : IsRelayAchievable K v := sim.achievable (q21 (G := Bit) q53) (0,0) 0
    hs (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  have hup : v ≤ relayCapacity K := le_csSup hbound hv
  rw [cK] at hup
  dsimp [v] at hup
  linarith

end RelayDisproof

namespace RelayPolicies
open RelayConcrete RelayAdderCertificate RelayMaskedLaw

/-- The second relay action only reads the first observed source bit.
    The second coordinate of the observation is irrelevant to q47. -/
def fourSim : RelayCodeSimulation.PairSim K L where
  src := q72
  dest := q72
  obs := q72
  first := Prod.fst
  next := fun s z => q47 s.1 s.2 z
  factor := by
    rintro ⟨⟨b₁,b₂⟩,⟨m₁,m₂⟩⟩ ⟨r,h⟩ ⟨⟨t₁,t₂⟩,⟨d₁,d₂⟩⟩ ⟨⟨o₁,o₂⟩,⟨n₁,n₂⟩⟩
    simp only [K,L,q101,q47,q34,q64,q72,Equiv.coe_fn_mk,Prod.mk.injEq]
    by_cases he : b₁=o₁
    · subst o₁
      by_cases hb : b₂=o₂
      · subst o₂
        simp only [and_true,q95,Fintype.card_prod,Fintype.card_fin]
        split_ifs <;> simp_all <;> norm_num
      · simp [hb]
    · simp [he]

end RelayPolicies

theorem OMA.disproof : ¬ (type_of% @OMA.S_itp_relay_channel.main) :=
  RelayDisproof.incompatible RelayPolicies.fourSim
    (RelayConcrete.q21 RelayConcrete.q101) RelayDisproof.q29
