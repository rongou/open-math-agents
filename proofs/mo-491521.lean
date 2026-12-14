import OMAStatements.S_mo_491521

-- Hailin Wang's Hamming-ball inequality with at most k changes.
-- Credit: @mariebks (original full proof, PR #260296, Apache-2.0).
-- Adapted by @lee-young-jik. New Pascal induction for the boundary prefix
-- replaces the binomial ratio argument. Original priority belongs to @mariebks.
-- The gap has nonnegative alternating differences of order l on n+l >= 2d+1.
-- At equality a symmetric distance band gives a shorter-radius comparison.
-- The remaining binomial inequality follows from discrete concavity.

namespace Wang

/-- Sum over subsets of an n-element set, using their size as argument. -/
def av : ℕ → (ℤ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => av n f + av n (fun i => f (i+1))

theorem congrAv (n : ℕ) {f g : ℤ → ℤ} (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = g i) :
    av n f = av n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by omega) (by omega)
  | succ n ih =>
    rw [av, av]
    exact congrArg₂ (· + ·) (ih (fun i hi hj => h i hi (by omega)))
      (ih (fun i hi hj => h (i+1) (by omega) (by omega)))

theorem avNonneg (n : ℕ) {f : ℤ → ℤ} (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 ≤ f i) :
    0 ≤ av n f := by
  induction n generalizing f with
  | zero => exact h 0 (by omega) (by omega)
  | succ n ih =>
    rw [av]
    exact add_nonneg (ih (fun i hi hj => h i hi (by omega)))
      (ih (fun i hi hj => h (i+1) (by omega) (by omega)))

theorem avAdd (n : ℕ) (f g : ℤ → ℤ) :
    av n (fun i => f i + g i) = av n f + av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [av, ih]
    omega

theorem avSub (n : ℕ) (f g : ℤ → ℤ) :
    av n (fun i => f i - g i) = av n f - av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [av, ih]
    omega

@[simp] theorem avZero (n : ℕ) : av n (fun _ => 0) = 0 := by
  induction n <;> simp_all [av]

theorem avFlip (n : ℕ) (f : ℤ → ℤ) : av n (fun i => f (n-i)) = av n f := by
  induction n generalizing f with
  | zero => simp [av]
  | succ n ih =>
    rw [av, av, add_comm (av n f)]
    congr 1
    · refine Eq.trans ?_ (ih (fun i => f (i+1)))
      apply congrAv
      intro i _ _
      exact congrArg f (by omega)
    · refine Eq.trans ?_ (ih f)
      apply congrAv
      intro i _ _
      exact congrArg f (by omega)

theorem avComm (n m : ℕ) (f : ℤ → ℤ → ℤ) :
    av n (fun i => av m (f i)) = av m (fun j => av n (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [av, avAdd]
    rw [ih f, ih (fun i => f (i+1))]

theorem avJoin (n m : ℕ) (f : ℤ → ℤ) :
    av (n+m) f = av n (fun i => av m (fun j => f (i+j))) := by
  induction m generalizing f with
  | zero => simp [av]
  | succ m ih =>
    change av ((n+m)+1) f = _
    rw [av, ih, ih]
    simp only [av, avAdd, add_assoc]

def wt (n : ℕ) (k : ℤ) := av n (fun i => if i = k then 1 else 0)

def Nice (f : ℤ → ℤ) : Prop :=
  (∀ i, f (-i) = -f i) ∧ (∀ i, 0 < i → f (i+1) + f (i-1) ≤ 2 * f i)

theorem Nice.zero {f : ℤ → ℤ} (h : Nice f) : f 0 = 0 := by
  have a := h.1 0
  simp only [neg_zero] at a
  omega

theorem Nice.smooth {f : ℤ → ℤ} (h : Nice f) :
    Nice (fun i => f (i+1) + f (i-1)) := by
  constructor
  · intro i
    dsimp only
    rw [show -i+1 = -(i-1) by omega, show -i-1 = -(i+1) by omega, h.1, h.1]
    omega
  · intro i hi
    dsimp only
    have a := h.2 (i+1) (by omega)
    have b : f (i-1+1) + f (i-1-1) ≤ 2 * f (i-1) := by
      by_cases e : i = 1
      · subst i
        norm_num [h.zero, h.1]
      · exact h.2 _ (by omega)
    rw [show i+1-1=i by omega, show i-1+1=i by omega] at *
    omega

def pref (l : ℕ) (q : ℤ) (f : ℤ → ℤ) :=
  av l (fun t => (if t ≤ q then f t else 0) - (if t < q then f (↑l-t) else 0))

theorem prefFlip (l : ℕ) (q : ℤ) (f : ℤ → ℤ) : pref l (↑l-q) f = pref l q f := by
  have aux (r : ℤ) : pref l r f = av l (fun t =>
      (if t ≤ r then f t else 0) - (if ↑l-t < r then f t else 0)) := by
    unfold pref
    rw [avSub, avSub, ← avFlip l (fun t => if t < r then f (↑l-t) else 0)]
    simp only [sub_sub_cancel]
  rw [aux, aux]
  apply congrAv
  intro i _ _
  split_ifs <;> omega

/-- Slopes decrease on the nonnegative half-line. -/
theorem Nice.slopes {f : ℤ → ℤ} (h : Nice f) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) :
    f (j+1) - f j ≤ f (i+1) - f i := by
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h.2 (i + ↑n + 1) (by omega)
    rw [add_sub_cancel_right] at e
    rw [Nat.cast_succ, ← add_assoc]
    omega

/-- Pascal expansion leaves only differences of slopes. -/
theorem prefGood (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (h : Nice f) : 0 ≤ pref l q f := by
  induction l generalizing q with
  | zero =>
    simp only [pref, av, Nat.cast_zero, h.zero, ite_self, sub_self, le_refl]
  | succ l ih =>
    suffices low : ∀ p : ℤ, 2*p ≤ ↑l+1 → 0 ≤ pref (l+1) p f by
      by_cases e : 2*q ≤ ↑l+1
      · exact low q e
      rw [← prefFlip]
      exact low _ (by omega)
    intro p hp
    apply le_trans (add_nonneg (ih p) (ih (p-1)))
    apply sub_nonneg.mp
    unfold pref
    rw [av, ← avAdd, ← avAdd, ← avSub]
    apply avNonneg
    intro i hi _
    rw [Nat.cast_succ, show (l:ℤ)+1-(i+1) = ↑l-i by omega,
        show (l:ℤ)+1-i = ↑l-i+1 by omega]
    by_cases e : i < p
    · have w := h.slopes hi (show i ≤ ↑l-i by omega)
      split_ifs <;> omega
    · split_ifs <;> omega

end Wang

namespace Wang

def sg (x : ℤ) : ℤ := if x < 0 then -1 else if x=0 then 0 else 1

theorem niceSg : Nice sg := by
  constructor
  · intro i; unfold sg; split_ifs <;> omega
  · intro i hi; unfold sg; split_ifs <;> omega

def middle (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (x y : ℤ) :=
  pref l (q-x-y) (fun u => f (x-y+u))

theorem middleStep (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (x y : ℤ) :
    middle l q f (x+1) y + middle l q f x (y+1) =
    middle l (q-1) (fun i => f (i+1) + f (i-1)) x y := by
  unfold middle pref
  rw [← avAdd]
  apply congrAv
  intro i _ _
  dsimp only
  rw [show q-(x+1)-y=q-1-x-y by omega, show q-x-(y+1)=q-1-x-y by omega,
    show x+1-y+i=x-y+i+1 by omega, show x-(y+1)+i=x-y+i-1 by omega,
    show x+1-y+(↑l-i)=x-y+(↑l-i)+1 by omega,
    show x-(y+1)+(↑l-i)=x-y+(↑l-i)-1 by omega]
  split_ifs <;> omega

theorem bothGood (a l : ℕ) (q : ℤ) (f : ℤ → ℤ) (h : Nice f) :
    0 ≤ av a (fun x => av a (middle l q f x)) := by
  induction a generalizing q f with
  | zero => simpa [av, middle] using prefGood l q f h
  | succ a ih =>
    have e : av (a+1) (fun x => av (a+1) (middle l q f x)) =
        av a (fun x => av a (middle l q f x)) +
        av a (fun x => av a (middle l (q-2) f x)) +
        av a (fun x => av a (middle l (q-1) (fun i => f (i+1) + f (i-1)) x)) := by
      rw [av, ← avAdd, ← avAdd, ← avAdd]
      apply congrAv
      intro x _ _
      rw [av, av, ← avAdd, ← avAdd, ← avAdd, ← avAdd, ← avAdd]
      apply congrAv
      intro y _ _
      have both : middle l q f (x+1) (y+1) = middle l (q-2) f x y := by
        unfold middle
        rw [show q-(x+1)-(y+1)=q-2-x-y by omega, show x+1-(y+1)=x-y by omega]
      rw [both, ← middleStep]
      omega
    rw [e]
    exact add_nonneg (add_nonneg (ih q f h) (ih _ f h)) (ih _ _ h.smooth)

/-- The length-differenced constant count with d available ones and b other sites. -/
def formula (d b l : ℕ) (k : ℤ) :=
  av d (fun x => av b (fun y =>
    if x+y+↑l ≤ k then 1 + sg (x-y-↑l) else 0))

theorem formulaNonneg (d b l : ℕ) (k : ℤ) :
    0 ≤ formula d b l k := by
  apply avNonneg
  intro x _ _
  apply avNonneg
  intro y _ _
  unfold sg
  split_ifs <;> omega

theorem formulaDiff (d b l : ℕ) (k : ℤ) :
    formula d (b+1) l k - formula d b l k = formula d b (l+1) k := by
  unfold formula
  rw [← avSub]
  apply congrAv
  intro x _ _
  rw [av, add_sub_cancel_left]
  apply congrAv
  intro y _ _
  rw [show x+(y+1)+↑l=x+y+↑(l+1) by omega, show x-(y+1)-↑l=x-y-↑(l+1) by omega]

theorem boundary (a l : ℕ) (k : ℤ) :
    formula (a+l) a l k + wt (a+(a+l)) (k-↑l+1) ≥ formula a (a+l) 0 (k-↑l+1) := by
  let p := k-↑l+1
  let A (x y t : ℤ) := if y+t+x+↑l ≤ k then 1+sg (y+t-x-↑l) else 0
  let B (x y t : ℤ) := if y+(x+t)+(↑(0:ℕ):ℤ) ≤ p then
    1+sg (y-(x+t)-(↑(0:ℕ):ℤ)) else 0
  let W (x y t : ℤ) : ℤ := if x+(y+t) = p then 1 else 0
  have hx : formula (a+l) a l k = av a (fun x => av a (fun y => av l (A x y))) := by
    unfold formula
    rw [avComm (a+l) a]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have hw : wt (a+(a+l)) p = av a (fun x => av a (fun y => av l (W x y))) := by
    unfold wt
    rw [avJoin]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have hb : formula a (a+l) 0 p = av a (fun x => av a (fun y => av l (B x y))) := by
    unfold formula
    rw [avComm a a (fun x y => av l (B x y))]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have he : formula (a+l) a l k + wt (a+(a+l)) p - formula a (a+l) 0 p =
      av a (fun x => av a (middle l p sg x)) := by
    rw [hx, hw, hb, ← avAdd, ← avSub]
    apply congrAv
    intro x _ _
    rw [← avAdd, ← avSub]
    apply congrAv
    intro y _ _
    unfold middle pref
    rw [← avAdd, ← avSub]
    apply congrAv
    intro t _ _
    dsimp only [A, B, W]
    rw [show y+t-x-↑l= -(x-y+(↑l-t)) by omega, niceSg.1,
        show y-(x+t)-(↑(0:ℕ):ℤ)= -(x-y+t) by omega, niceSg.1]
    dsimp only [p]
    split_ifs <;> omega
  exact sub_nonneg.mp (he.symm ▸ bothGood a l p sg niceSg : 0 ≤
    formula (a+l) a l k + wt (a+(a+l)) p - formula a (a+l) 0 p)

end Wang

namespace Wang
abbrev State := Bool → ℤ → ℤ → ℤ

def push (c : Bool) (E : State) : State := fun i k d =>
  E i k (d - if i = c then 0 else 1) + E (!i) (k-1) (d - if i = c then 0 else 1)

def V (E : State) (k d : ℤ) : ℤ := E false k d + E true k d

def total (m : ℕ) (k : ℤ) : ℤ := av m (fun i => if i ≤ k then 1 else 0)

theorem totalSucc (m : ℕ) (k : ℤ) : total (m+1) k = total m k + total m (k-1) := by
  unfold total
  rw [av]
  congr 1
  apply congrAv
  intro i _ _
  simp only [show i+1≤k ↔ i≤k-1 by omega]

theorem totalDiff (m : ℕ) (k : ℤ) : total m k - total m (k-1) = wt m k := by
  unfold total wt
  rw [← avSub]
  apply congrAv
  intro i _ _
  split_ifs <;> omega

def start (c : Bool) : State := fun i k d =>
  if 0 ≤ k ∧ (if i=c then 0 else 1) ≤ d then 1 else 0

/-- m counts edges in the word, so there are m+1 letters. -/
inductive Valid : ℕ → State → Prop where
  | single (c : Bool) : Valid 0 (start c)
  | extend {m : ℕ} {E : State} (c : Bool) : Valid m E → Valid (m+1) (push c E)

theorem Valid.flip {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ) :
    E b k d + E (!b) k (m-d) = total m k := by
  induction h generalizing b k d with
  | single c =>
    cases b <;> cases c <;> simp [start, total, av] <;> split_ifs <;> omega
  | @extend m E c h ih =>
    rw [totalSucc]
    have a := ih b k (d - if b = c then 0 else 1)
    have e := ih (!b) (k-1) (d - if b = c then 0 else 1)
    cases b <;> cases c <;> simp only [push, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, sub_zero, Nat.cast_succ,
      show (m:ℤ)+1-d=m-(d-1) by omega, show (m:ℤ)-(d-1)-1=m-d by omega] at a e ⊢ <;> omega

theorem Valid.neg {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ)
    (hd : d < 0) : E b k d = 0 := by
  induction h generalizing b k d with
  | single c => unfold start; split_ifs <;> omega
  | extend c h ih =>
    unfold push
    rw [ih _ _ _ (by split <;> omega), ih _ _ _ (by split <;> omega), add_zero]

theorem Valid.mono {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ) :
    E b (k-1) d ≤ E b k d := by
  induction h generalizing b k d with
  | single c => unfold start; split_ifs <;> omega
  | extend c h ih =>
    unfold push
    exact add_le_add (ih _ _ _) (ih _ _ _)

def H (l : ℕ) (b : Bool) (E : State) (k d : ℤ) : ℤ :=
  E b (k-l) (d-l) + E (!b) (k-l) d + E (!b) (k-l+1) (d-l) - E (!b) (k-l+1) d

theorem Hzero (b : Bool) (E : State) (k d : ℤ) : H 0 b E k d = V E k d := by
  cases b <;> simp [H, V, add_comm]

theorem Hdiff (l : ℕ) (b : Bool) (E : State) (k d : ℤ) :
    H l (!b) (push b E) k d - H l (!b) E k d = H (l+1) b E k d := by
  simp only [H, push, Bool.not_not, Bool.not_eq_self, if_false, if_true, sub_zero,
    Nat.cast_succ, add_sub_cancel_right]
  rw [show k-(↑l+1)=k-↑l-1 by omega, show d-(↑l+1)=d-↑l-1 by omega,
    show k-↑l-1+1=k-↑l by omega]
  omega

theorem Hrepeat (l : ℕ) (b : Bool) (E : State) (k d : ℤ) :
    H (l+1) b (push b E) k d = H (l+1) b E k (d-1) + H l (!b) E (k-2) (d-1) := by
  simp only [H, push, Bool.not_not, Bool.not_eq_self, if_false, if_true, sub_zero,
    Nat.cast_succ, add_sub_cancel_right]
  rw [show k-2-↑l=k-(↑l+1)-1 by omega, show d-1-↑l=d-(↑l+1) by omega,
      show d-1-(↑l+1)=d-(↑l+1)-1 by omega, show k-(↑l+1)-1+1=k-(↑l+1) by omega]
  omega

theorem Hbound {m : ℕ} {E : State} (h : Valid m E) (l : ℕ) (b : Bool) (k d : ℤ)
    (hm : (m:ℤ) = 2*d-l) :
    H l b E k d = V E (k-↑l+1) (d-l) - wt m (k-↑l+1) := by
  rw [← totalDiff, show k-↑l+1-1=k-↑l by omega]
  have e := h.flip b (k-↑l+1) (d-l)
  have f := h.flip b (k-↑l) (d-l)
  rw [show (m:ℤ)-(d-l)=d by omega] at e f
  unfold V H
  cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega

theorem Hlarge {m : ℕ} {E : State} (h : Valid m E) (l : ℕ) (b : Bool) (k d : ℤ)
    (hd : d < l) : H l b E k d ≤ 0 := by
  unfold H
  rw [h.neg b _ _ (by omega), h.neg (!b) (k-↑l+1) (d-↑l) (by omega)]
  have a := h.mono (!b) (k-↑l+1) d
  rw [add_sub_cancel_right] at a
  omega

end Wang

namespace Wang

def flat : ℕ → State
  | 0 => start false
  | m+1 => push false (flat m)

theorem validFlat (m : ℕ) : Valid m (flat m) := by
  induction m with
  | zero => exact .single false
  | succ m ih => exact .extend false ih

theorem Vflip {m : ℕ} {E : State} (h : Valid m E) (k d : ℤ) :
    V E k d + V E k (m-d) = 2 * total m k := by
  have a := h.flip false k d
  have b := h.flip true k d
  simp only [Bool.not_false, Bool.not_true] at *
  unfold V
  omega

theorem flatLow (m : ℕ) (k : ℤ) :
    V (flat m) k 0 = if 0 ≤ k then 1 else 0 := by
  have h (n : ℕ) (p : ℤ) : flat n true p 0 = 0 := by
    cases n with
    | zero => simp [flat, start]
    | succ n =>
      simp only [flat, push, Bool.true_eq_false, if_false]
      rw [(validFlat n).neg _ _ _ (by omega), (validFlat n).neg _ _ _ (by omega), add_zero]
  induction m with
  | zero => simp [V, flat, start]
  | succ m ih =>
    unfold V at *
    rw [h] at ih
    rw [h, flat]
    simp only [push, if_true, sub_zero, Bool.not_false, h, add_zero] at *
    exact ih

theorem baseLow (b : ℕ) (k : ℤ) :
    formula 0 b 0 k = if 0 ≤ k then 1 else 0 := by
  induction b with
  | zero => simp [formula, av, sg]
  | succ b ih =>
    unfold formula at *
    simp only [av] at *
    rw [ih]
    have h : av b (fun y => if (0:ℤ)+(y+1)+↑(0:ℕ) ≤ k then
        1 + sg (0-(y+1)-↑(0:ℕ)) else 0) = 0 := by
      refine Eq.trans ?_ (avZero b)
      apply congrAv
      intro i hi _
      unfold sg
      split_ifs <;> omega
    rw [h, add_zero]

theorem baseHigh (d : ℕ) (k : ℤ) :
    formula d 0 0 k + formula 0 d 0 k = 2 * total d k := by
  unfold formula total
  simp only [av]
  rw [two_mul, ← avAdd, ← avAdd]
  apply congrAv
  intro i _ _
  unfold sg
  split_ifs <;> omega

theorem formulaMatch (d b l : ℕ) (k : ℤ) :
    formula (d+1) b (l+1) k =
      formula d b (l+1) k + formula d b l (k-2) := by
  unfold formula
  rw [av]
  congr 1
  apply congrAv
  intro x _ _
  apply congrAv
  intro y _ _
  rw [show x+1-y-↑(l+1)=x-y-↑l by omega]
  simp only [show x+1+y+↑(l+1) ≤ k ↔ x+y+↑l ≤ k-2 by omega]

theorem flatRec (m : ℕ) (k d : ℤ) :
    V (flat (m+2)) k (d+1) - V (flat (m+1)) k (d+1) =
      V (flat (m+1)) k d - V (flat m) k d + V (flat m) (k-2) d := by
  have s := Hrepeat 0 false (flat m) k (d+1)
  rw [← Hdiff, ← Hdiff, Hzero, Hzero, Hzero, Hzero, Hzero, add_sub_cancel_right] at s
  exact s

theorem flatFormula (d b : ℕ) (k : ℤ) :
    V (flat (d+b)) k d = formula d b 0 k := by
  induction d generalizing b k with
  | zero => simp [flatLow, baseLow]
  | succ d ih =>
    induction b with
    | zero =>
      rw [Nat.add_zero]
      have h := Vflip (validFlat (d+1)) k (↑(d+1))
      rw [sub_self, flatLow] at h
      have e := baseHigh (d+1) k
      rw [baseLow] at e
      omega
    | succ b hb =>
      have r := flatRec (d+b) k d
      rw [show d+b+1=d+(b+1) by omega, ih (b+1) k, ih b k, ih b (k-2)] at r
      rw [show d+1+b=d+(b+1) by omega, Nat.cast_succ] at hb
      rw [show d+1+(b+1)=d+b+2 by omega, Nat.cast_succ]
      have r1 := formulaDiff (d+1) b 0 k
      have r2 := formulaDiff d b 0 k
      have r3 := formulaMatch d b 0 k
      omega

end Wang

namespace Wang

theorem Valid.peel {m : ℕ} {E : State} (h : Valid (m+1) E) :
    ∃ c F, E = push c F ∧ Valid m F := by
  cases h with
  | extend c h => exact ⟨c, _, rfl, h⟩

/-- The induction is simultaneous over every difference order and both initial bits. -/
theorem tower (s d r l : ℕ) (b : Bool) (E : State) (k : ℤ)
    (hs : d + r + d = s) (h : Valid (d+r) E) (hr : d ≤ r+l) :
    H l b E k d ≤ formula d r l k := by
  induction s using Nat.strong_induction_on generalizing d r l b E k with
  | h s ih =>
    by_cases hd : d < l
    · exact (Hlarge h l b k d (by omega)).trans (formulaNonneg d r l k)
    by_cases eq : d = r+l
    · subst d
      have he := Hbound h l b k (↑(r+l)) (by omega)
      rw [he]
      have e : r+l+r = r+(r+l) := by omega
      rw [e] at h ⊢
      have major : V E (k-↑l+1) r ≤ formula r (r+l) 0 (k-↑l+1) := by
        by_cases hl : l = 0
        · subst l
          rw [← flatFormula]
          have a := Vflip h (k-↑(0:ℕ)+1) r
          have c := Vflip (validFlat (r+(r+0))) (k-↑(0:ℕ)+1) r
          rw [show (↑(r+(r+0)) : ℤ) - ↑r = ↑r by omega] at a c
          omega
        · rw [← Hzero false]
          exact ih (r+(r+l)+r) (by omega) r (r+l) 0 false E _ rfl h (by omega)
      have m := boundary r l k
      rw [show (↑(r+l) : ℤ) - ↑l = ↑r by omega]
      omega
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨c, F, rfl, hf⟩ := Valid.peel (m:=d+r) h
      cases l with
      | zero =>
        rw [Hzero, ← Hzero (!c)]
        have x := ih (d+r+d) (by omega) d r 0 (!c) F k rfl hf (by omega)
        have y := ih (d+r+d) (by omega) d r 1 c F k rfl hf (by omega)
        have diff := Hdiff 0 c F k d
        have diff' := formulaDiff d r 0 k
        simp only [Nat.zero_add] at diff diff'
        omega
      | succ l =>
        by_cases bc : c=b
        · subst c
          cases d with
          | zero => omega
          | succ d =>
            rw [Hrepeat, formulaMatch, Nat.cast_succ, add_sub_cancel_right]
            rw [show d+1+r=d+(r+1) by omega] at hf
            apply add_le_add
            · exact ih (d+(r+1)+d) (by omega) d (r+1) (l+1) b F k rfl hf (by omega)
            · exact ih (d+(r+1)+d) (by omega) d (r+1) l (!b) F (k-2) rfl hf (by omega)
        · have x := ih (d+r+d) (by omega) d r (l+1) b F k rfl hf (by omega)
          have y := ih (d+r+d) (by omega) d r (l+1+1) c F k rfl hf (by omega)
          have diff := Hdiff (l+1) c F k d
          have diff' := formulaDiff d r (l+1) k
          rw [show (!c) = b by cases b <;> cases c <;> simp_all] at diff
          omega

theorem mainBound (m : ℕ) (E : State) (k : ℤ) (d : ℕ)
    (h : Valid m E) (hd : 2*d ≤ m) : V E k d ≤ V (flat m) k d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ m by omega)
  rw [flatFormula, ← Hzero false]
  exact tower (d+r+d) d r 0 false E k rfl h (by omega)

end Wang

namespace Wang

open OMA.S_mo_491521

abbrev Word (n : ℕ) := Fin n → Fin 2
def bit (b : Bool) : Fin 2 := if b then 0 else 1
def addBit {m : ℕ} (b : Bool) (x : Word m) : Word (m+1) := Fin.cons (bit b) x

@[simp] theorem firstBit {m : ℕ} (b : Bool) (x : Word m) :
    addBit b x 0 = bit b := rfl

@[simp] theorem nextBit {m : ℕ} (b : Bool) (x : Word m) (i : Fin m) :
    addBit b x i.succ = x i := by simp [addBit]

theorem existsBit {m : ℕ} (x : Word (m+1)) : ∃ b y, x = addBit b y := by
  have hb : ∃ b, bit b = x 0 := by
    by_cases e : x 0 = 0
    · exact ⟨true, e.symm⟩
    · exact ⟨false, show (1 : Fin 2) = x 0 by omega⟩
  obtain ⟨b,h⟩ := hb
  exact ⟨b, Fin.tail x, by rw [addBit, h, Fin.cons_self_tail]⟩

theorem sumWords (m : ℕ) (b : Bool) (f : Word (m+1) → ℤ) :
    (∑ x, f x) = (∑ y : Word m, f (addBit b y)) + ∑ y : Word m, f (addBit (!b) y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)) f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  cases b <;> first | rfl | exact add_comm _ _

theorem jumpHead {m : ℕ} (x : Word (m+1)) (b : Bool) :
    jumps (addBit b x) = (if bit b = x 0 then 0 else 1) + jumps x := by
  unfold jumps
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  congr 1
  · have h : (∃ j : Fin (m+2), j.val = (0 : Fin (m+2)).val + 1 ∧
        addBit b x 0 ≠ addBit b x j) ↔ bit b ≠ x 0 := by
      constructor
      · rintro ⟨j,hj,hne⟩
        have e : j = (0 : Fin (m+1)).succ := Fin.ext hj
        simpa only [e, firstBit, nextBit] using hne
      · exact fun h => ⟨(0 : Fin (m+1)).succ,rfl,by simpa only [firstBit, nextBit] using h⟩
    simp only [h]
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro i _
    have h : (∃ j : Fin (m+2), j.val = i.succ.val+1 ∧
        addBit b x i.succ ≠ addBit b x j) ↔
        ∃ j : Fin (m+1), j.val = i.val+1 ∧ x i ≠ x j := by
      constructor
      · rintro ⟨j,hj,hne⟩
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by intro e; subst j; simp at hj)
        exact ⟨j, by simp only [Fin.val_succ] at hj; omega, by simpa only [nextBit] using hne⟩
      · rintro ⟨j,hj,hne⟩
        exact ⟨j.succ, by simp only [Fin.val_succ]; omega, by simpa only [nextBit] using hne⟩
    simp only [h]

theorem distHead {m : ℕ} (x y : Word m) (b c : Bool) :
    hammingDist (addBit b x) (addBit c y) =
      (if b = c then 0 else 1) + hammingDist x y := by
  unfold hammingDist
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  cases b <;> cases c <;> simp [bit]

def count {m : ℕ} (y : Word (m+1)) : State := fun b k d =>
  ∑ x : Word m, if (jumps (addBit b x) : ℤ) ≤ k ∧
    (hammingDist (addBit b x) y : ℤ) ≤ d then 1 else 0

theorem countOne (c : Bool) (y : Word 0) : count (addBit c y) = start c := by
  funext b k d
  have z (x : Word 0) : jumps (addBit b x) = 0 := by
    simp [jumps]
  have e (x : Word 0) : hammingDist x y = 0 := by simp [hammingDist]
  simp [count, start, distHead, z, e, apply_ite (Nat.cast : ℕ → ℤ)]

theorem countPush {m : ℕ} (c : Bool) (y : Word (m+1)) :
    count (addBit c y) = push c (count y) := by
  funext b k d
  unfold push count
  rw [sumWords m b]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;>
    rw [jumpHead, firstBit, distHead] <;>
    cases b <;> cases c <;> simp [bit] <;> split_ifs <;> omega

theorem countValid {m : ℕ} (y : Word (m+1)) : Valid m (count y) := by
  induction m with
  | zero =>
    obtain ⟨c,y,rfl⟩ := existsBit y
    rw [countOne]
    exact .single c
  | succ m ih =>
    obtain ⟨c,y,rfl⟩ := existsBit y
    rw [countPush]
    exact .extend c (ih _)

theorem countConst (m : ℕ) : count (fun _ : Fin (m+1) => 1) = flat m := by
  have c (n : ℕ) : (fun _ : Fin (n+1) => (1 : Fin 2)) =
      addBit false (fun _ : Fin n => 1) := by
    funext i
    cases i using Fin.cases <;> simp [bit]
  induction m with
  | zero => rw [c, countOne, flat]
  | succ m ih => rw [c, countPush, ih, flat]

theorem volCount {m : ℕ} (y : Word (m+1)) (k d : ℕ) :
    (volume (m+1) k d y : ℤ) = V (count y) k d := by
  unfold volume V count
  rw [Finset.card_filter, Nat.cast_sum, sumWords m false]
  simp [apply_ite (Nat.cast : ℕ → ℤ)]

theorem solve : ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d < n →
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  intro n k d y _ hd
  cases n with
  | zero => omega
  | succ m =>
    have h := mainBound m _ k d (countValid y) (by omega)
    rw [← countConst, ← volCount, ← volCount] at h
    exact_mod_cast h

end Wang

theorem OMA.solution : type_of% @OMA.S_mo_491521.main := Wang.solve

