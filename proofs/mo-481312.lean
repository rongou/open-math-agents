import OMAStatements.S_mo_481312

-- Credit: @AgenticEdge-CA
/-
At level n the two side towers A, B have height L n and the middle tower C
has height H n. At the next level they are stacked in the following order.

    A' = C (AA)^(Q n)       B' = C (BB)^(Q n)       C' = C (AB)^(R n)

All towers start with C, which gives a continuous successor on the path
space. Every tower contains every type from two levels below.

The choice L n ≪ H n ≪ L (n+1) matters twice. The first inequality makes
the last unfinished AB pair negligible along the middle path. The second
lets the side towers retain a fixed bias in opposite directions even though
both contain the middle tower.

The generic set consists exactly of the forward orbit of the middle path
together with the paths that eventually reach it. The proof uses a single
continuous observable for necessity and all continuous tests for sufficiency.
-/
open MeasureTheory Filter Topology Set
open OMA.S_mo_481312
open scoped ENNReal

namespace Towers481312
noncomputable section

abbrev Tag := Option Bool
abbrev Cell := Tag × ℕ
local instance : TopologicalSpace Tag := ⊥
local instance : DiscreteTopology Tag := ⟨rfl⟩

def sizes : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let l := (sizes n).1
    let h := (sizes n).2
    let s := h + ((n+2)*(n+3)*h)*(l+l)
    (s, h + ((n+2)*s)*(l+l))

def L (n : ℕ) := (sizes n).1
def H (n : ℕ) := (sizes n).2
def P (n : ℕ) := L n + L n
def Q (n : ℕ) := (n+2)*(n+3)*H n
def R (n : ℕ) := (n+2)*L (n+1)
def ht (n : ℕ) : Tag → ℕ
  | none => H n
  | some _ => L n
def reps (n : ℕ) : Tag → ℕ
  | none => R n
  | some _ => Q n
def col (t : Tag) (b : Bool) : Bool := t.getD b

theorem Ls (n : ℕ) : L (n+1) = H n + Q n * P n := by rfl
theorem Hs (n : ℕ) : H (n+1) = H n + R n * P n := by rfl
theorem hts (n : ℕ) (t : Tag) :
    ht (n+1) t = H n + reps n t * P n := by cases t <;> rfl

theorem hp (n : ℕ) : 0 < H n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [Hs]; omega

theorem lp (n : ℕ) : 0 < L n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => rw [Ls]; have := hp n; omega

theorem pp (n : ℕ) : 0 < P n := Nat.add_pos_left (lp n) _
theorem rp (n : ℕ) (t : Tag) : 0 < reps n t := by
  have := hp n
  have := lp (n+1)
  cases t <;> simp only [reps, Q, R] <;> positivity

theorem bigH (n : ℕ) : (n+1) * L n ≤ H n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [Hs]
    exact le_trans (Nat.le_mul_of_pos_right (R n) (pp n)) (Nat.le_add_left _ _)

theorem bigL (n : ℕ) : (n+2)*(n+3)*H n ≤ Q n * P n :=
  Nat.le_mul_of_pos_right (Q n) (pp n)

theorem growL (n : ℕ) : n < L n := by
  cases n with
  | zero => exact lp 0
  | succ n =>
    rw [Ls]
    have := (Nat.le_mul_of_pos_right (n+2) (show 0 < n+3 by omega)).trans
      ((Nat.le_mul_of_pos_right _ (hp n)).trans (bigL n))
    omega

theorem growH (n : ℕ) : n < H n :=
  (growL n).trans_le ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (bigH n))

def down (n : ℕ) (u : Cell) : Cell :=
  if u.2 < H n then (none,u.2)
  else
    let i := (u.2 - H n) % P n
    if i < L n then (some (col u.1 false), i)
    else (some (col u.1 true), i - L n)

theorem prefixCell (n : ℕ) (t : Tag) {i : ℕ} (hi : i < H n) :
    down n (t,i) = (none,i) := by simp [down, hi]

theorem tailCell (n : ℕ) (t : Tag) (j i : ℕ) (hi : i < P n) :
    down n (t, H n + j * P n + i) =
      if i < L n then (some (col t false), i) else (some (col t true), i - L n) := by
  have h : H n + j * P n + i - H n = i + j * P n := by omega
  simp only [down, if_neg (show ¬ H n + j * P n + i < H n by omega), h,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem splitPos (n i : ℕ) (hi : H n ≤ i) :
    ∃ j r : ℕ, r < P n ∧ i = H n + j * P n + r := by
  refine ⟨(i-H n) / P n, (i-H n) % P n, Nat.mod_lt _ (pp n), ?_⟩
  have := Nat.mod_add_div (i-H n) (P n)
  rw [Nat.mul_comm]
  omega

-- A coordinate records the tower tag and the position counted from zero.
-- The projection down locates the containing subtower and the offset in it.
def paths : Set (ℕ → Cell) :=
  {x | (∀ n, (x n).2 < ht n (x n).1) ∧ (∀ n, down n (x (n+1)) = x n)}
abbrev X := ↥paths

def atL (x : X) (n : ℕ) := x.val n
theorem bound (x : X) (n : ℕ) : (atL x n).2 < ht n (atL x n).1 := x.property.1 n
theorem link (x : X) (n : ℕ) : down n (atL x (n+1)) = atL x n := x.property.2 n

instance compactX : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  let K (n : ℕ) := {s : Cell | s.2 < ht n s.1}
  have hk (n : ℕ) : IsCompact (K n) := by
    apply Set.Finite.isCompact
    apply ((finite_univ : (univ : Set Tag).Finite).prod
      (finite_lt_nat (H n + L n))).subset
    rintro ⟨t,i⟩ hi
    refine ⟨mem_univ _, ?_⟩
    change i < ht n t at hi
    change i < H n + L n
    cases t <;> simp only [ht] at hi <;> omega
  have hc : IsClosed {x : ℕ → Cell | ∀ n, down n (x (n+1)) = x n} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_eq
      ((continuous_of_discreteTopology (f := down n)).comp (continuous_apply (n+1)))
      (continuous_apply n)
  exact (isCompact_pi_infinite hk).inter_right hc

def root : X := ⟨fun _ => (none,0), fun n => hp n, fun n => prefixCell n _ (hp n)⟩
instance : Nonempty X := ⟨root⟩

theorem agree {x y : X} {k n : ℕ} (h : k ≤ n) (e : atL x n = atL y n) :
    atL x k = atL y k := by
  induction h with
  | refl => exact e
  | step h ih => exact ih (by rw [← link x _, ← link y _, e])

def tick (n : ℕ) (s : Cell) : Cell :=
  if s.2+1 < ht n s.1 then (s.1,s.2+1) else (none,0)

def Adv (n : ℕ) (s u : Cell) : Prop :=
  if s.2+1 < ht n s.1 then u = (s.1,s.2+1) else u.2 = 0

theorem first (n : ℕ) (t : Tag) (j : ℕ) :
    down n (t, H n + j * P n) = (some (col t false),0) := by
  simpa [lp n] using tailCell n t j 0 (pp n)

theorem after (n : ℕ) (t : Tag) (i : ℕ) :
    Adv n (down n (t,i)) (down n (t,i+1)) := by
  by_cases hi : i < H n
  · rw [prefixCell _ _ hi]
    by_cases h : i+1 < H n
    · rw [prefixCell _ _ h]
      simp [Adv, ht, h]
    · have eq : i+1 = H n + 0 * P n := by simp; omega
      rw [eq, first]
      simp [Adv, ht, h]
  obtain ⟨j,r,hr,rfl⟩ := splitPos n i (by omega)
  rw [tailCell _ _ _ _ hr]
  unfold P at hr
  by_cases h : r+1 < P n
  · rw [add_assoc _ r 1, tailCell _ _ _ _ h]
    unfold P at h
    have := lp n
    split_ifs <;> simp only [Adv, ht, Prod.mk.injEq, true_and] <;> split <;>
      first | trivial | omega
  · have e : H n + j * P n + r + 1 = H n + (j+1) * P n := by
      rw [Nat.succ_mul]; unfold P at *; omega
    have := lp n
    unfold P at h
    rw [e, first, if_neg (show ¬r < L n by omega)]
    simp [Adv, ht, show ¬r - L n + 1 < L n by omega]

theorem downTick (n : ℕ) (s : Cell) (hs : s.2 < ht (n+1) s.1) :
    Adv n (down n s) (down n (tick (n+1) s)) := by
  rcases s with ⟨t,i⟩
  change i < ht (n+1) t at hs
  have h := after n t i
  by_cases hi : i+1 < ht (n+1) t
  · simpa [tick, hi] using h
  have e : i+1 = H n + reps n t * P n := by rw [← hts]; omega
  rw [e, first] at h
  simp only [Adv] at h
  simp only [tick, if_neg hi, prefixCell n none (hp n), Adv]
  split
  · split at h
    · have := congrArg Prod.snd h
      simp at this
    · contradiction
  · trivial

-- Looking one level higher resolves every carry. At the end of the
-- higher tower every possible successor projects to the same lower cell.
def step (x : X) (n : ℕ) : Cell := down n (tick (n+1) (atL x (n+1)))

theorem stepAdv (x : X) (n : ℕ) : Adv n (atL x n) (step x n) := by
  rw [← link x n]
  exact downTick n _ (bound x (n+1))

theorem validStep (x : X) : step x ∈ paths := by
  constructor
  · intro n
    have h := stepAdv x n
    unfold Adv at h
    split at h
    · rw [h]; assumption
    · rw [h]
      cases (step x n).1
      · exact hp n
      · exact lp n
  intro n
  have h := stepAdv x (n+1)
  change down n (step x (n+1)) = down n (tick (n+1) (atL x (n+1)))
  unfold Adv at h
  unfold tick
  split
  · split at h
    · rw [h]
    · contradiction
  · split at h
    · contradiction
    · have e : step x (n+1) = ((step x (n+1)).1,0) := Prod.ext rfl h
      rw [e, prefixCell n _ (hp n), prefixCell n _ (hp n)]

def T (x : X) : X := ⟨step x, validStep x⟩

theorem cAt (n : ℕ) : Continuous (fun x : X => atL x n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem cT : Continuous T := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := fun s => down n (tick (n+1) s))).comp
    (cAt (n+1))

theorem walk {n : ℕ} {t : Tag} {i : ℕ} {x : X} (e : atL x n = (t,i))
    (k : ℕ) (hk : i + k < ht n t) : atL (T^[k] x) n = (t,i+k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h : Adv n (atL (T^[k] x) n) (atL (T (T^[k] x)) n) := stepAdv _ _
    rw [ih (by omega)] at h
    rw [← Nat.add_assoc] at hk ⊢
    simpa only [Adv, if_pos hk] using h

theorem walk0 {n : ℕ} {t : Tag} {x : X} (e : atL x n = (t,0))
    {k : ℕ} (hk : k < ht n t) : atL (T^[k] x) n = (t,k) := by
  simpa using walk e k (by omega)

theorem restart (x : X) (n : ℕ) :
    (atL (T^[ht n (atL x n).1 - (atL x n).2] x) n).2 = 0 := by
  obtain ⟨t,i,e⟩ : ∃ t i, atL x n = (t,i) := ⟨_,_,rfl⟩
  have b := bound x n
  rw [e] at b ⊢
  change i < ht n t at b
  obtain ⟨k,hk⟩ : ∃ k, ht n t - i = k+1 := ⟨ht n t-i-1, by omega⟩
  change (atL (T^[ht n t-i] x) n).2 = 0
  rw [hk, Function.iterate_succ_apply']
  have h : Adv n (atL (T^[k] x) n) (atL (T (T^[k] x)) n) := stepAdv _ _
  rw [walk e k (by omega)] at h
  simpa only [Adv, if_neg (show ¬ i+k+1 < ht n t by omega)] using h

theorem lowerStart {n : ℕ} {t : Tag} {x : X} (e : atL x (n+1) = (t,0)) :
    atL x n = (none,0) := by
  rw [← link x n, e, prefixCell n _ (hp n)]

theorem pairStarts {n j : ℕ} {t : Tag} {x : X}
    (e : atL x (n+1) = (t,H n + j*P n)) (hj : j < reps n t) :
    atL x n = (some (col t false),0) ∧
    atL (T^[L n] x) n = (some (col t true),0) := by
  constructor
  · rw [← link x n, e, first]
  have h := Nat.mul_le_mul_right (P n) (show j+1 ≤ reps n t from hj)
  rw [Nat.succ_mul] at h
  have hl : L n < P n := Nat.lt_add_of_pos_right (lp n)
  rw [← link _ n, walk e (L n) (by rw [hts]; omega), tailCell _ _ _ _ hl]
  simp

theorem startAt {n : ℕ} {t : Tag} {x : X} (e : atL x (n+1) = (t,0))
    {j : ℕ} (hj : j < reps n t) :
    atL (T^[H n + j*P n] x) (n+1) = (t,H n + j*P n) := by
  apply walk0 e
  rw [hts]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (pp n)) _

theorem reach (x : X) (n : ℕ) (t : Tag) : ∃ k, atL (T^[k] x) n = (t,0) := by
  let d := ht (n+2) (atL x (n+2)).1 - (atL x (n+2)).2
  have e : atL (T^[d] x) (n+1) = (none,0) :=
    lowerStart (t := (atL (T^[d] x) (n+2)).1) (Prod.ext rfl (restart x (n+2)))
  have h := pairStarts (startAt e (rp n none)) (rp n none)
  match t with
  | none => exact ⟨d, lowerStart e⟩
  | some false =>
    refine ⟨(H n + 0 * P n) + d, ?_⟩
    rw [Function.iterate_add_apply]
    exact h.1
  | some true =>
    refine ⟨L n + ((H n + 0 * P n) + d), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact h.2

theorem denseOf {s : Set X} (hs : s.Nonempty) (hm : MapsTo T s s) : Dense s := by
  obtain ⟨x,hx⟩ := hs
  intro y
  have hit (n : ℕ) : ∃ z ∈ s, atL z n = atL y n := by
    obtain ⟨k,e⟩ := reach x n (atL y n).1
    exact ⟨T^[(atL y n).2] (T^[k] x), hm.iterate _ (hm.iterate k hx), walk0 e (bound y n)⟩
  choose z hz he using hit
  have hzlim : Tendsto z atTop (𝓝 y) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (agree hn (he n)).symm
  exact isClosed_closure.mem_of_tendsto hzlim (Eventually.of_forall fun n => subset_closure (hz n))

theorem minimal : IsMinimalSystem T := by
  intro s hc hs ht'
  have hd := denseOf hs (fun x hx => ht' ⟨x,hx,rfl⟩)
  exact hc.closure_eq.symm.trans hd.closure_eq

-- Uniform control of orbit sums within a single tower.
abbrev S (f : X → ℝ) (m : ℕ) (x : X) := birkhoffSum T f m x

theorem Sadd (f : X → ℝ) (a b : ℕ) (x : X) :
    S f (a+b) x = S f a x + S f b (T^[a] x) := birkhoffSum_add _ _ _ _ _

theorem sumBound {f : X → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) (m : ℕ) (x : X) :
    |S f m x| ≤ (m:ℝ)*M := by
  unfold S birkhoffSum
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simpa using (Finset.sum_le_sum (s := Finset.range m)
    (f := fun i => |f (T^[i] x)|) (g := fun _ => M) (fun i _ => h _))

theorem osc (f : C(X,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ x y, atL x n = atL y n → |f x - f y| ≤ δ := by
  by_contra! h
  choose x y he hd' using h
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq x
  have hy : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    refine (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hz) i).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop i] with k hk
    exact agree hk (he (φ k))
  have hlim := ((f.continuous.continuousAt.tendsto.comp hz).sub
    (f.continuous.continuousAt.tendsto.comp hy)).abs
  have hle : δ ≤ |f z - f z| :=
    ge_of_tendsto hlim (Eventually.of_forall fun k => (hd' (φ k)).le)
  simp [hd.not_ge] at hle

theorem sumDiff (f : X → ℝ) {k n : ℕ} {δ : ℝ}
    (ho : ∀ x y, atL x k = atL y k → |f x - f y| ≤ δ)
    (hn : k ≤ n) {t : Tag} {x y : X} (hx : atL x n = (t,0)) (hy : atL y n = (t,0)) :
    |S f (ht n t) x - S f (ht n t) y| ≤ (ht n t : ℝ)*δ := by
  unfold S birkhoffSum
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hh (i : ℕ) (hi : i ∈ Finset.range (ht n t)) :
      |f (T^[i] x) - f (T^[i] y)| ≤ δ :=
    ho _ _ (agree hn ((walk0 hx (Finset.mem_range.mp hi)).trans
      (walk0 hy (Finset.mem_range.mp hi)).symm))
  simpa using Finset.sum_le_sum hh

theorem repeatPairs {n : ℕ} {t : Tag} {f : X → ℝ} {a E : ℝ}
    (h : ∀ y z, atL y n = (some (col t false),0) →
      atL z n = (some (col t true),0) → |S f (L n) y + S f (L n) z - a| ≤ E)
    {x : X} (e : atL x (n+1) = (t,H n)) (j : ℕ) (hj : j ≤ reps n t) :
    |S f (j * P n) x - (j:ℝ)*a| ≤ (j:ℝ)*E := by
  induction j with
  | zero => simp [S, birkhoffSum_zero]
  | succ j ih =>
    have hl : H n + j * P n < ht (n+1) t := by
      rw [hts]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (pp n)) _
    obtain ⟨hy,hz⟩ := pairStarts (walk e _ hl) hj
    have he := h _ _ hy hz
    have hi := ih (by omega)
    rw [Nat.succ_mul, Sadd]
    have hP (w : X) : S f (P n) w = S f (L n) w + S f (L n) (T^[L n] w) :=
      birkhoffSum_add _ _ _ _ _
    rw [hP, Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp he, abs_le.mp hi]

-- After subtracting a suitable constant from the observable, control
-- the normalized sums over C and over any pair consisting of one A and
-- one B. Both bounds propagate together without increasing the error.
def Mid (f : X → ℝ) (n : ℕ) (u : ℝ) :=
  ∀ x, atL x n = (none,0) → |S f (H n) x| ≤ (H n : ℝ) * u

def Pair (f : X → ℝ) (n : ℕ) (v : ℝ) :=
  ∀ y z, atL y n = (some false,0) → atL z n = (some true,0) →
    |S f (L n) y + S f (L n) z| ≤ (P n : ℝ) * v

theorem pairRun {n : ℕ} {f : X → ℝ} {v : ℝ} (h : Pair f n v)
    {x : X} (e : atL x (n+1) = (none,H n)) (j : ℕ) (hj : j ≤ R n) :
    |S f (j * P n) x| ≤ (j * P n : ℕ) * v := by
  have q := repeatPairs (f := f) (a := 0) (E := (P n : ℝ)*v)
    (fun y z hy hz => by simpa using h y z hy hz) e j hj
  simpa [mul_assoc] using q

theorem parallelRun {n : ℕ} {f : X → ℝ} {v : ℝ} (h : Pair f n v)
    {x y : X} (ex : atL x (n+1) = (some false,H n))
    (ey : atL y (n+1) = (some true,H n)) (j : ℕ) (hj : j ≤ Q n) :
    |S f (j * P n) x + S f (j * P n) y| ≤ 2 * ((j * P n : ℕ):ℝ) * v := by
  induction j with
  | zero => simp [S, birkhoffSum_zero]
  | succ j ih =>
    have hlt (b : Bool) : H n + j * P n < ht (n+1) (some b) := by
      rw [hts]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (pp n)) _
    obtain ⟨hx,hx'⟩ := pairStarts (walk ex _ (hlt false)) hj
    obtain ⟨hy,hy'⟩ := pairStarts (walk ey _ (hlt true)) hj
    have h1 := h _ _ hx hy
    have h2 := h _ _ hx' hy'
    have hi := ih (by omega)
    have hP (w : X) : S f (P n) w = S f (L n) w + S f (L n) (T^[L n] w) :=
      Sadd _ _ _ _
    rw [Nat.succ_mul, Sadd, Sadd f _ _ y, hP, hP, Nat.cast_add]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, abs_le.mp hi]

theorem atTail {n : ℕ} {t : Tag} {x : X} (h : atL x (n+1) = (t,0)) :
    atL (T^[H n] x) (n+1) = (t,H n) := by
  simpa using startAt h (rp n t)

theorem promote {n : ℕ} {f : X → ℝ} {u v w : ℝ}
    (hm : Mid f n u) (hp' : Pair f n v)
    (hc : (H n:ℝ)*u + ((R n * P n : ℕ):ℝ)*v ≤ (H (n+1):ℝ)*w)
    (hs : (H n:ℝ)*u + ((Q n * P n : ℕ):ℝ)*v ≤ (L (n+1):ℝ)*w) :
    Mid f (n+1) w ∧ Pair f (n+1) w := by
  constructor
  · intro x hx
    have h1 := hm x (lowerStart hx)
    have h2 := pairRun hp' (atTail hx) (R n) le_rfl
    apply le_trans _ hc
    rw [Hs, Sadd]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro x y hx hy
    have h1 := hm x (lowerStart hx)
    have h2 := hm y (lowerStart hy)
    have h3 := parallelRun hp' (atTail hx) (atTail hy) (Q n) le_rfl
    have he : (P (n+1) : ℝ) * w = 2 * ((L (n+1):ℝ)*w) := by
      rw [P, Nat.cast_add]; ring
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    rw [Ls, Sadd, Sadd f _ _ y]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, abs_le.mp h3]

theorem propagate {n : ℕ} {f : X → ℝ} {v : ℝ}
    (h : Mid f n v ∧ Pair f n v) (m : ℕ) (hm : n ≤ m) : Mid f m v ∧ Pair f m v := by
  induction hm with
  | refl => exact h
  | @step k _ ih =>
    apply promote ih.1 ih.2
    · rw [Hs, Nat.cast_add, add_mul]
    · rw [Ls, Nat.cast_add, add_mul]

def center (f : X → ℝ) (a : ℝ) (x : X) : ℝ := f x - a

theorem centerS (f : X → ℝ) (a : ℝ) (m : ℕ) (x : X) :
    S (center f a) m x = S f m x - (m:ℝ)*a := by
  simp [S, birkhoffSum, center, Finset.sum_sub_distrib]

theorem centeredPair (f : C(X,ℝ)) {n k : ℕ} {v : ℝ}
    (ho : ∀ x y, atL x k = atL y k → |f x - f y| ≤ v) (hn : k ≤ n) :
    ∃ a : ℝ, (∀ x, |center f a x| ≤ 2 * ‖f‖) ∧ Pair (center f a) n v := by
  obtain ⟨i,hi⟩ := reach root n (some false)
  obtain ⟨j,hj⟩ := reach root n (some true)
  let y := T^[i] root
  let z := T^[j] root
  let a := (S f (L n) y + S f (L n) z) / (P n:ℝ)
  have hP : (0:ℝ) < P n := by exact_mod_cast pp n
  have hL : (P n:ℝ) = (L n:ℝ) + (L n:ℝ) := Nat.cast_add _ _
  have ha : (P n:ℝ)*a = S f (L n) y + S f (L n) z := mul_div_cancel₀ _ hP.ne'
  have hf (x : X) : |f x| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm x
  have hab : |a| ≤ ‖f‖ := by
    apply le_of_mul_le_mul_left _ hP
    rw [← abs_of_pos hP, ← abs_mul, ha, abs_of_pos hP, hL, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (sumBound hf _ _) (sumBound hf _ _))
  refine ⟨a, fun x => (abs_sub _ _).trans ?_, ?_⟩
  · linarith [hf x]
  intro x w hx hw
  have h1 : |S f (L n) x - S f (L n) y| ≤ (L n:ℝ)*v := sumDiff f ho hn hx hi
  have h2 : |S f (L n) w - S f (L n) z| ≤ (L n:ℝ)*v := sumDiff f ho hn hw hj
  rw [centerS, centerS]
  rw [hL] at ha ⊢
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, ha]

theorem tall (n : ℕ) (t : Tag) : n * H n ≤ reps n t * P n := by
  cases t with
  | none =>
    have e : H n ≤ L (n+1) := by rw [Ls]; omega
    exact (Nat.mul_le_mul (show n ≤ n+2 by omega) e).trans
      (Nat.le_mul_of_pos_right (R n) (pp n))
  | some b =>
    have e : n ≤ (n+2)*(n+3) :=
      le_trans (by omega : n ≤ n+2) (Nat.le_mul_of_pos_right _ (by omega))
    exact (Nat.mul_le_mul_right (H n) e).trans (bigL n)

theorem dilute {n : ℕ} {u v : ℝ} (hv : 0 < v) (hu : u ≤ (n:ℝ)*v) (t : Tag) :
    (H n:ℝ)*u + ((reps n t * P n : ℕ):ℝ)*v ≤ (ht (n+1) t:ℝ)*(2*v) := by
  have h : (n:ℝ) * (H n:ℝ) ≤ ((reps n t * P n : ℕ):ℝ) := by exact_mod_cast tall n t
  rw [hts, Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (H n)),
    mul_le_mul_of_nonneg_right h hv.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (H n)) hv.le]

theorem seed (f : C(X,ℝ)) {v : ℝ} (hv : 0 < v) :
    ∃ (k : ℕ) (a : ℝ), (∀ x, |center f a x| ≤ 2 * ‖f‖) ∧
      4 * ‖f‖ ≤ (k:ℝ)*v ∧ Mid (center f a) (k+1) (2*v) ∧ Pair (center f a) (k+1) (2*v) := by
  obtain ⟨i,ho⟩ := osc f hv
  obtain ⟨j,hj⟩ := exists_nat_gt (4 * ‖f‖ / v)
  let k := max i j
  have hk : 4 * ‖f‖ ≤ (k:ℝ)*v := by
    apply (div_le_iff₀ hv).mp
    exact hj.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨a,hab,hpair⟩ := centeredPair f ho (le_max_left i j)
  have hu : 2 * ‖f‖ ≤ (k:ℝ)*v := by linarith [norm_nonneg f]
  have hm : Mid (center f a) k (2 * ‖f‖) := fun x _ => sumBound hab _ x
  exact ⟨k,a,hab,hk,promote hm hpair (dilute hv hu none) (dilute hv hu (some false))⟩

theorem level {k m : ℕ} (h : H k ≤ m) : ∃ n ≥ k, H n ≤ m ∧ m < H (n+1) := by
  have he : ∃ i : ℕ, m < H (k+i) := ⟨m, (Nat.le_add_left _ _).trans_lt (growH _)⟩
  have hm := Nat.find_spec he
  cases e : Nat.find he with
  | zero => rw [e, Nat.add_zero] at hm; omega
  | succ j =>
    have hj := Nat.find_min he (m := j) (by omega)
    rw [e] at hm
    exact ⟨k+j, Nat.le_add_right _ _, le_of_not_gt hj, hm⟩

theorem remSmall {v M : ℝ} (hv : 0 < v) (hM : 0 ≤ M)
    {k n r : ℕ} (hk : 4*M ≤ (k:ℝ)*v) (hn : k ≤ n) (hr : r < P n) :
    (r:ℝ) * (2*M) ≤ (H n:ℝ)*v := by
  have hL : (k:ℝ) * L n ≤ (H n:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (L n) (show k ≤ n+1 by omega)).trans (bigH n)
  have hr' : (r:ℝ) ≤ (L n:ℝ) + L n := by exact_mod_cast hr.le
  linarith only [mul_le_mul_of_nonneg_right hL hv.le,
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (L n)),
    mul_le_mul_of_nonneg_right hr' hM]

-- Cut the prefix into C, a whole number of AB pairs, and a remainder
-- shorter than one pair. This controls every time between H n and H (n+1).
theorem rootBound (f : C(X,ℝ)) {v a : ℝ} {k : ℕ} (hv : 0 < v)
    (hab : ∀ x, |center f a x| ≤ 2 * ‖f‖) (hk : 4 * ‖f‖ ≤ (k:ℝ)*v)
    (hs : Mid (center f a) (k+1) (2*v) ∧ Pair (center f a) (k+1) (2*v))
    (m : ℕ) (hm : H (k+1) ≤ m) :
    |S (center f a) m root| ≤ (m:ℝ)*(3*v) := by
  obtain ⟨n,hn,hlo,hup⟩ := level hm
  obtain ⟨j,r,hr,he⟩ := splitPos n m hlo
  have hj : j ≤ R n := by
    rw [Hs] at hup
    by_contra! h
    have := Nat.mul_le_mul_right (P n) h.le
    omega
  obtain ⟨h1,hp'⟩ := propagate hs n hn
  have hmid := h1 root rfl
  have he' : atL root (n+1) = (none,0) := rfl
  have hpair := pairRun hp' (atTail he') j hj
  have htail := (sumBound hab r (T^[H n + j * P n] root)).trans
    (remSmall hv (norm_nonneg f) hk (by omega) hr)
  rw [he, Sadd, Sadd, Nat.cast_add, Nat.cast_add]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hmid, abs_le.mp hpair, abs_le.mp htail,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (j * P n)) hv.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hv.le]

theorem avgMul {f : X → ℝ} {x : X} {m : ℕ} (hm : 0 < m) :
    (m:ℝ) * birkhoffAverage ℝ T f m x = S f m x := by
  have h : (m:ℝ) ≠ 0 := by positivity
  rw [birkhoffAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem approximates (f : C(X,ℝ)) {v : ℝ} (hv : 0 < v) :
    ∃ (N : ℕ) (a : ℝ), ∀ m ≥ N, |birkhoffAverage ℝ T f m root - a| ≤ 3*v := by
  obtain ⟨k,a,ha,hk,hs⟩ := seed f hv
  refine ⟨H (k+1),a,fun m hm => ?_⟩
  have hm' := (hp _).trans_le hm
  have hpos : (0:ℝ) < m := by exact_mod_cast hm'
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, mul_sub, avgMul hm', abs_of_pos hpos, ← centerS]
  exact rootBound f hv ha hk hs m hm

theorem converges (f : C(X,ℝ)) :
    ∃ a : ℝ, Tendsto (fun m => birkhoffAverage ℝ T f m root) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,a,h⟩ := approximates f (show 0 < ε / 7 by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith only [hε, abs_le.mp (h m hm), abs_le.mp (h n hn)]

-- Obtain the measure from the empirical distributions on the middle path.
local instance measurableX : MeasurableSpace X := borel X
local instance borelX : BorelSpace X := ⟨rfl⟩

def empirical (n : ℕ) : ProbabilityMeasure X :=
  ⟨((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (n+1), Measure.dirac (T^[i] root), by
    constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem empiricalInt (f : C(X,ℝ)) (n : ℕ) :
    (∫ y, f y ∂(empirical n : Measure X)) = birkhoffAverage ℝ T f (n+1) root := by
  change (∫ y, f y ∂((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n+1), Measure.dirac (T^[i] root))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, birkhoffAverage, birkhoffSum, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  · intro i _
    exact integrable_dirac (by simp)

theorem genericRoot :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ root ∈ genericPoints T μ := by
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq empirical
  refine ⟨μ, inferInstance, ?_⟩
  intro f
  obtain ⟨a,ha⟩ := converges f
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.mkOfCompact f)
  change Tendsto (fun i => ∫ y, f y ∂(empirical (φ i) : Measure X)) atTop
    (𝓝 (∫ y, f y ∂(μ : Measure X))) at h
  simp only [empiricalInt] at h
  have he : a = ∫ y, f y ∂(μ : Measure X) :=
    tendsto_nhds_unique (ha.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)) h
  rw [he] at ha
  exact ha

theorem shift (μ : Measure X) (x : X) :
    T x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  have dh (f : C(X,ℝ)) := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
    (isCompact_range f.continuous).isBounded T x
  constructor
  · intro hx f
    simpa only [sub_sub_cancel, sub_zero] using (hx f).sub (dh f)
  · intro hx f
    simpa only [add_sub_cancel, add_sub_cancel_left, add_zero] using (hx f).add (dh f)

theorem invariant (μ : Measure X) [IsProbabilityMeasure μ]
    (hr : root ∈ genericPoints T μ) : μ.map T = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map cT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have h := hr ⟨fun x => f (T x), f.continuous.comp cT⟩
  apply tendsto_nhds_unique h
  have h' := (shift μ root).mpr hr f.toContinuousMap
  refine h'.congr' (Eventually.of_forall fun m => ?_)
  change birkhoffAverage ℝ T (fun x => f x) m (T root) =
    birkhoffAverage ℝ T (fun x => f (T x)) m root
  unfold birkhoffAverage birkhoffSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

-- A single observable detects the long runs in either side tower.
def sgn (b : Bool) : ℝ := if b then -1 else 1

def readCell (s : Cell) : ℝ :=
  match s.1 with
  | none => 0
  | some b => sgn b

def test : C(X,ℝ) :=
  ⟨fun x => readCell (atL x 0), (continuous_of_discreteTopology (f := readCell)).comp (cAt 0)⟩

theorem testSmall (x : X) : |test x| ≤ 1 := by
  change |readCell (atL x 0)| ≤ 1
  unfold readCell
  cases (atL x 0).1 with
  | none => simp
  | some b => cases b <;> norm_num [sgn]

def mass : ℕ → ℝ
  | 0 => 1
  | n+1 => (Q n:ℝ) * (mass n + mass n)

theorem massTail {n : ℕ} (h : ∀ (b : Bool) (x : X), atL x n = (some b,0) →
    S test (L n) x = sgn b * mass n)
    {x : X} {t : Tag} (e : atL x (n+1) = (t,H n)) :
    S test (reps n t * P n) x =
      (reps n t:ℝ) * (sgn (col t false)*mass n + sgn (col t true)*mass n) := by
  have hh := repeatPairs (f := test)
    (a := sgn (col t false)*mass n + sgn (col t true)*mass n) (E := 0)
    (fun y z hy hz => by rw [h _ _ hy, h _ _ hz, sub_self, abs_zero]) e (reps n t) le_rfl
  simpa [sub_eq_zero] using hh

theorem massFormula (n : ℕ) :
    (∀ x, atL x n = (none,0) → S test (H n) x = 0) ∧
    (∀ (b : Bool) (x : X), atL x n = (some b,0) → S test (L n) x = sgn b * mass n) := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      change birkhoffSum T test 1 x = 0
      rw [birkhoffSum_one]
      change readCell (atL x 0) = 0
      rw [hx]; rfl
    · intro b x hx
      change birkhoffSum T test 1 x = sgn b * 1
      rw [birkhoffSum_one, mul_one]
      change readCell (atL x 0) = _
      rw [hx]; rfl
  | succ n ih =>
    constructor
    · intro x hx
      have ht' := massTail ih.2 (atTail hx)
      rw [Hs, Sadd, ih.1 x (lowerStart hx), zero_add]
      simpa [reps, col, sgn] using ht'
    · intro b x hx
      have ht' := massTail ih.2 (atTail hx)
      change S test (Q n * P n) (T^[H n] x) =
        (Q n:ℝ)*(sgn b*mass n + sgn b*mass n) at ht'
      rw [Ls, Sadd, ih.1 x (lowerStart hx), zero_add, ht', mass]
      ring

theorem massStep {a b h r : ℝ} (ha : 2 ≤ a) (hh : 0 ≤ h)
    (hr : a * (a+1) * h ≤ b) (he : b * (1/2 + 1/a) ≤ r) :
    (h + b) * (1/2 + 1/(a+1)) ≤ r := by
  have ha' : 0 < a := by linarith
  have h1 : 1/2 + 1/(a+1) ≤ (1:ℝ) := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith
  have h2 : h ≤ b * (1/a - 1/(a+1)) := by
    rw [show 1/a - 1/(a+1) = 1/(a*(a+1)) by field_simp; ring, ← mul_div_assoc,
      mul_one, le_div_iff₀ (by positivity)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left h1 hh, h2, he]

theorem massBig (n : ℕ) : (L n:ℝ) * (1/2 + 1/((n:ℝ)+2)) ≤ mass n := by
  induction n with
  | zero => norm_num [L, sizes, mass]
  | succ n ih =>
    rw [Ls, Nat.cast_add, Nat.cast_succ, show (n:ℝ)+1+2 = (n:ℝ)+2+1 by ring]
    apply massStep (by simp) (by positivity)
    · have h : (((n+2)*(n+3)*H n:ℕ):ℝ) ≤ ((Q n * P n : ℕ):ℝ) := by
        exact_mod_cast bigL n
      push_cast at h ⊢
      linarith
    · rw [mass, P, Nat.cast_mul, Nat.cast_add]
      linarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) (Q n))]

theorem sideBig {x : X} {n : ℕ} {b : Bool} (hx : atL x n = (some b,0)) :
    (L n:ℝ)/2 ≤ |S test (L n) x| := by
  rw [(massFormula n).2 b x hx, abs_mul, show |sgn b| = 1 by cases b <;> norm_num [sgn],
    one_mul]
  have h : (0:ℝ) ≤ (L n:ℝ) * (1/((n:ℝ)+2)) := by positivity
  linarith [massBig n, le_abs_self (mass n)]

theorem tailBig {x : X} {n : ℕ} {b : Bool}
    (hx : atL x (n+1) = (some b,H n)) :
    ((Q n * P n : ℕ):ℝ)/2 ≤ |S test (Q n * P n) x| := by
  have he := massTail (massFormula n).2 hx
  change S test (Q n * P n) x = (Q n:ℝ) * (sgn b * mass n + sgn b * mass n) at he
  have hm : S test (Q n * P n) x = sgn b * mass (n+1) := by
    rw [he, mass]
    ring
  obtain ⟨k,hk⟩ := reach root (n+1) (some b)
  have h := sideBig hk
  rw [(massFormula (n+1)).2 b _ hk] at h
  rw [hm]
  apply le_trans _ h
  rw [Ls, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) (H n)]

theorem zeroTest {μ : Measure X} (hr : root ∈ genericPoints T μ) :
    (∫ y, test y ∂μ) = 0 := by
  have ht' : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun n => (growH n).le) tendsto_id
  apply tendsto_nhds_unique ((hr test).comp ht')
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun n => ?_
  change 0 = birkhoffAverage ℝ T test (H n) root
  rw [birkhoffAverage, ← show S test (H n) root = birkhoffSum T test (H n) root from rfl,
    (massFormula n).1 root rfl, smul_zero]

-- A point with test average zero cannot see a long biased interval
-- whose starting time is at most its length.
def Quiet (x : X) (N : ℕ) : Prop :=
  ∀ m ≥ N, ∀ d ≤ m, |S test m (T^[d] x)| < (m:ℝ)/2

theorem quiet {μ : Measure X} (hr : root ∈ genericPoints T μ)
    {x : X} (hx : x ∈ genericPoints T μ) : ∃ N, Quiet x N := by
  have h := hx test
  rw [zeroTest hr] at h
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp h (1/10) (by norm_num)
  have hs (i : ℕ) (hi : k+1 ≤ i) : |S test i x| ≤ (i:ℝ)/10 := by
    have ha : |birkhoffAverage ℝ T test i x| < 1/10 := by
      simpa only [Real.dist_eq, sub_zero] using hk i (by omega)
    have hp' : (0:ℝ) ≤ i := by positivity
    rw [← avgMul (show 0 < i by omega), abs_mul, abs_of_nonneg hp']
    linarith only [mul_le_mul_of_nonneg_left ha.le hp']
  refine ⟨10*(k+1), ?_⟩
  intro m hm d hd
  have h1 := hs (d+m) (by omega)
  rw [Sadd, Nat.cast_add] at h1
  have hd' : (d:ℝ) ≤ m := by exact_mod_cast hd
  have h2 : |S test d x| ≤ (m:ℝ)/10 := by
    by_cases hb : k+1 ≤ d
    · exact (hs d hb).trans (by linarith)
    have hle : 10*(d:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 10*d ≤ m)
    exact (sumBound testSmall d x).trans (by linarith)
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply abs_lt.mpr
  constructor <;> linarith only [hm', hd', abs_le.mp h1, abs_le.mp h2]

-- A middle cell in a generic path must persist unchanged at higher levels.
theorem persists {x : X} {N n i : ℕ} (hq : Quiet x N) (hn : N ≤ n)
    (hx : atL x n = (none,i)) : atL x (n+1) = (none,i) := by
  obtain ⟨t,j,e⟩ : ∃ t j, atL x (n+1) = (t,j) := ⟨_,_,rfl⟩
  have h := link x n
  rw [e,hx] at h
  have hj : j < H n := by
    by_contra! hge
    obtain ⟨a,r,hr,he⟩ := splitPos n j hge
    rw [he, tailCell _ _ _ _ hr] at h
    split at h <;> simp at h
  rw [prefixCell _ _ hj] at h
  have hji : j = i := congrArg Prod.snd h
  cases t with
  | none => rw [e,hji]
  | some b =>
    have hle : H n ≤ Q n * P n :=
      (Nat.le_mul_of_pos_left (H n) (by positivity : 0 < (n+2)*(n+3))).trans (bigL n)
    have hb : H n < ht (n+1) (some b) := by
      rw [hts]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (rp _ _) (pp _))
    have hw := walk e (H n-j) (by omega)
    rw [Nat.add_sub_of_le hj.le] at hw
    exact False.elim (not_lt_of_ge (tailBig hw)
      (hq _ (hn.trans ((growH n).le.trans hle)) _ (by omega)))

def waitTime (x : X) (n : ℕ) := ht n (atL x n).1 - (atL x n).2

theorem noNextSide {x : X} {N n : ℕ} (hq : Quiet x N) (hn : N ≤ n)
    (d : ℕ) (hd : d ≤ L n) (b : Bool) (he : atL (T^[d] x) n = (some b,0)) : False :=
  not_lt_of_ge (sideBig he) (hq _ (hn.trans (growL n).le) d hd)

-- In a side cell only the last copy in its parent can survive the test.
theorem lastSide {x : X} {N n : ℕ} (hq : Quiet x N) (hn : N ≤ n)
    (hx : (atL x n).1 ≠ none) : waitTime x (n+1) = waitTime x n := by
  obtain ⟨t,i,e⟩ : ∃ t i, atL x (n+1) = (t,i) := ⟨_,_,rfl⟩
  have h := link x n
  rw [e] at h
  have hi : H n ≤ i := by
    by_contra! he
    rw [prefixCell _ _ he] at h
    exact hx (congrArg Prod.fst h.symm)
  obtain ⟨j,r,hr,he⟩ := splitPos n i hi
  subst i
  have hb := bound x (n+1)
  rw [e] at hb
  change H n + j * P n + r < ht (n+1) t at hb
  rw [hts] at hb
  have hj : j < reps n t := by
    by_contra! hge
    have := Nat.mul_le_mul_right (P n) hge
    omega
  have hj' := Nat.mul_le_mul_right (P n) (show j+1 ≤ reps n t from hj)
  rw [Nat.succ_mul] at hj'
  have hl : L n < P n := Nat.lt_add_of_pos_right (lp n)
  rw [tailCell _ _ _ _ hr] at h
  by_cases hs : r < L n
  · have hw := walk e (L n-r) (by rw [hts]; omega)
    rw [show H n + j * P n + r + (L n - r) = H n + j * P n + L n by omega] at hw
    exfalso
    apply noNextSide hq hn (L n-r) (by omega) (col t true)
    rw [← link _ n, hw, tailCell _ _ _ _ hl]
    simp
  have hend : j * P n + P n = reps n t * P n := by
    by_contra hne
    have hw := walk e (P n-r) (by rw [hts]; omega)
    rw [show H n + j * P n + r + (P n-r) = H n + (j+1)*P n by
      rw [Nat.succ_mul]; omega] at hw
    have heq : atL (T^[P n-r] x) n = (some (col t false),0) := by
      rw [← link _ n, hw, first]
    exact noNextSide hq hn _ (by unfold P; omega) _ heq
  rw [if_neg hs] at h
  unfold waitTime
  rw [e, ← h]
  change ht (n+1) t - (H n + j * P n + r) = L n - (r - L n)
  rw [hts]
  unfold P at *
  omega

theorem agreeHigh {x y : X} (N : ℕ) (h : ∀ n ≥ N, atL x n = atL y n) : x = y := by
  apply Subtype.ext
  funext i
  exact agree (le_max_right N i) (h _ (le_max_left _ _))

-- These closed pieces have empty interior because every tail of the
-- forward orbit is dense and the orbit has no repetitions.
def piece (d : ℕ) : Set X := {x | T^[d] x = root} ∪ {T^[d] root}

theorem classify {x : X} {N : ℕ} (hq : Quiet x N) :
    ∃ d, x ∈ piece d := by
  by_cases h : ∃ n ≥ N, (atL x n).1 = none
  · obtain ⟨n,hn,he⟩ := h
    let i := (atL x n).2
    have hall (m : ℕ) (hm : n ≤ m) : atL x m = (none,i) := by
      induction hm with
      | refl => exact Prod.ext he rfl
      | step h ih => exact persists hq (hn.trans h) ih
    refine ⟨i, Or.inr (show x = T^[i] root from agreeHigh n ?_)⟩
    intro m hm
    have hi' := bound x m
    rw [hall m hm] at hi' ⊢
    exact (walk0 (x := root) (n := m) (t := none) rfl (k := i) hi').symm
  · have hn (n : ℕ) (hn : N ≤ n) : (atL x n).1 ≠ none := fun e => h ⟨n,hn,e⟩
    have hall (m : ℕ) (hm : N ≤ m) : waitTime x m = waitTime x N := by
      induction hm with
      | refl => rfl
      | step h ih => exact (lastSide hq h (hn _ h)).trans ih
    refine ⟨waitTime x N, Or.inl (show T^[waitTime x N] x = root from agreeHigh N ?_)⟩
    intro m hm
    rw [← hall (m+1) (by omega)]
    exact lowerStart (t := (atL (T^[waitTime x (m+1)] x) (m+1)).1)
      (Prod.ext rfl (restart x (m+1)))

theorem shiftMany (μ : Measure X) (x : X) (n : ℕ) :
    T^[n] x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', shift, ih]

theorem description {μ : Measure X} (hr : root ∈ genericPoints T μ) :
    genericPoints T μ = ⋃ d, piece d := by
  ext x
  constructor
  · intro hx
    obtain ⟨N,hN⟩ := quiet hr hx
    exact mem_iUnion.mpr (classify hN)
  · intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    rcases hd with h | h
    · apply (shiftMany μ x d).mp
      rwa [show T^[d] x = root from h]
    · rw [show x = T^[d] root from h]
      exact (shiftMany μ root d).mpr hr

theorem closedPiece (d : ℕ) : IsClosed (piece d) :=
  (isClosed_eq (cT.iterate d) continuous_const).union isClosed_singleton

theorem distinct : Function.Injective (fun k : ℕ => T^[k] root) := by
  intro i j he
  let n := i+j
  have hr : atL root n = (none,0) := rfl
  have h : n < ht n none := growH n
  have hi := walk0 hr (k := i) (by unfold n at *; omega)
  have hj := walk0 hr (k := j) (by unfold n at *; omega)
  change T^[i] root = T^[j] root at he
  rw [he,hj] at hi
  exact congrArg Prod.snd hi.symm

theorem emptyInside (d : ℕ) : interior (piece d) = ∅ := by
  let U := {x : X | ∃ k > d, T^[k] root = x}
  have hd : Dense U := by
    refine denseOf (s := U) ⟨T^[d+1] root,d+1,by omega,rfl⟩ ?_
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k+1,by omega,Function.iterate_succ_apply' _ _ _⟩
  by_contra h
  obtain ⟨x,⟨k,hk,rfl⟩,hx⟩ := hd.exists_mem_open isOpen_interior (nonempty_iff_ne_empty.mpr h)
  rcases interior_subset hx with he | he
  · have e : T^[d+k] root = T^[0] root := by rw [Function.iterate_add_apply]; exact he
    have eq : d+k = 0 := distinct e
    omega
  · have eq : k = d := distinct (show T^[k] root = T^[d] root from he)
    omega

theorem notGdelta {μ : Measure X} (hr : root ∈ genericPoints T μ) :
    ¬ IsGδ (genericPoints T μ) := by
  intro h
  have hd : Dense (genericPoints T μ) :=
    denseOf ⟨root,hr⟩ (fun x hx => (shift μ x).mpr hx)
  have hs := h.dense_iUnion_interior_of_closed hd closedPiece (description hr).subset
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨d,he⟩ := mem_iUnion.mp hx
  rw [emptyInside] at he
  exact he

theorem construction :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X), Continuous T ∧ IsMinimalSystem T ∧
        IsProbabilityMeasure μ ∧ μ.map T = μ ∧ IsFSigma (genericPoints T μ) ∧
          ¬ IsGδ (genericPoints T μ) := by
  obtain ⟨μ,hp',hr⟩ := genericRoot
  let _ : IsProbabilityMeasure μ := hp'
  exact ⟨X, TopologicalSpace.metrizableSpaceMetric X, compactX, measurableX, borelX,
    T, μ, cT, minimal, hp', invariant μ hr, ⟨piece, closedPiece, description hr⟩, notGdelta hr⟩

end
end Towers481312

theorem OMA.solution : type_of% @OMA.S_mo_481312.main := by
  exact Towers481312.construction
