import OMAStatements.S_mo_338730

/-!
# Counting the low-rank words

Adjacent pairs force all entries to vanish. Conversely, rank zero in the
unsigned matrix forbids either endpoint of another letter inside any pair,
which forces the adjacent-pair decomposition. A prefix on a letters can put
the first occurrences in order and the second occurrences in any of a!
orders. Padding it with adjacent pairs leaves every nonzero row and column
in that prefix, so a disjoint nonsingular minor uses at most floor(a/2) rows.

For the upper bound, a nested chain of length 2s gives a triangular s by s
minor with diagonal entries 2 by selecting alternate letters for the rows
and columns. Grouping the letters by nesting depth then makes the endpoint
orders agree within each group. The list of openings and closings marked
with their depths reconstructs the canonical word.
-/

open scoped Classical
noncomputable section
open OMA.S_mo_338730
namespace WordRank

theorem row_nonzero {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} (h : A.det ≠ 0) (i : Fin k) :
    ∃ j, A i j ≠ 0 := by
  by_contra! zero
  exact h (Matrix.det_eq_zero_of_row_eq_zero i zero)

def adjacent {n : ℕ} (p : Equiv.Perm (Fin n)) : Word n where
  left i := ⟨2*(p i).val,by have := (p i).isLt; omega⟩
  right i := ⟨2*(p i).val+1,by have := (p i).isLt; omega⟩
  ordered i := by change 2*(p i).val < 2*(p i).val+1; omega
  left_inj := by intro i j h; apply p.injective; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
  right_inj := by intro i j h; apply p.injective; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
  separate := by intro i j h; have := congrArg Fin.val h; dsimp at this; omega

theorem adjacent_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : rankAtMost (adjacent p) 0 := by
  intro k r c _ h
  by_contra! hk
  obtain ⟨j,hj⟩ := row_nonzero h (⟨0,hk⟩ : Fin k)
  have no (i : Fin n) (x : Fin (2*n)) : inside (adjacent p) i x = 0 := by
    unfold inside
    rw [if_neg]
    change ¬ (2*(p i).val < x.val ∧ x.val < 2*(p i).val+1)
    omega
  simpa [minor,entry,no] using hj

theorem labeled_lower (n : ℕ) : n.factorial ≤ labeledCount n 0 := by
  let f (p : Equiv.Perm (Fin n)) : {w : Word n // rankAtMost w 0} := ⟨adjacent p,adjacent_zero p⟩
  have inj : Function.Injective f := by
    intro p q h
    ext i
    have he := congrArg (fun z : {w : Word n // rankAtMost w 0} => (z.val.left i).val) h
    change 2*(p i).val = 2*(q i).val at he
    omega
  simpa [labeledCount,Fintype.card_perm] using Fintype.card_le_of_injective f inj

def beginPos (a i : ℕ) : ℕ := if i < a then i else 2*i

def endPos {a : ℕ} (p : Equiv.Perm (Fin a)) (i : ℕ) : ℕ :=
  if hi : i < a then a+(p ⟨i,hi⟩).val else 2*i+1

theorem begin_mono (a : ℕ) : StrictMono (beginPos a) := by
  intro i j h
  unfold beginPos
  split <;> split <;> omega

theorem end_injective {a : ℕ} (p : Equiv.Perm (Fin a)) : Function.Injective (endPos p) := by
  intro i j h
  by_cases hi : i < a <;> by_cases hj : j < a
  · simp only [endPos,hi,hj,dif_pos, Nat.add_left_cancel_iff] at h
    exact congrArg Fin.val (p.injective (Fin.ext h))
  · have := (p ⟨i,hi⟩).isLt
    simp [endPos,hi,hj] at h
    omega
  · have := (p ⟨j,hj⟩).isLt
    simp [endPos,hi,hj] at h
    omega
  · simp [endPos,hi,hj] at h
    omega

def prefixWord {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) : Word n where
  left i := ⟨beginPos a i.val,by have := i.isLt; unfold beginPos; split <;> omega⟩
  right i := ⟨endPos p i.val,by
    have := i.isLt
    unfold endPos
    split
    next h => have := (p ⟨i.val,h⟩).isLt; omega
    next => omega⟩
  ordered i := by
    change beginPos a i.val < endPos p i.val
    by_cases h : i.val < a <;> simp [beginPos,endPos,h] <;> omega
  left_inj := by intro i j h; exact Fin.ext ((begin_mono a).injective (congrArg Fin.val h))
  right_inj := by intro i j h; exact Fin.ext (end_injective p (congrArg Fin.val h))
  separate i j h := by
    have he := congrArg Fin.val h
    change beginPos a i.val = endPos p j.val at he
    by_cases h1 : i.val < a <;> by_cases h2 : j.val < a
    · simp [beginPos,endPos,h1,h2] at he <;> omega
    · simp [beginPos,endPos,h1,h2] at he <;> omega
    · have := (p ⟨j.val,h2⟩).isLt
      simp [beginPos,endPos,h1,h2] at he <;> omega
    · simp [beginPos,endPos,h1,h2] at he <;> omega

theorem prefix_canonical {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) :
    canonical (prefixWord ha p) := by
  intro i j hij
  exact begin_mono a hij

theorem prefix_inj {a n : ℕ} (ha : a ≤ n) : Function.Injective (prefixWord ha) := by
  intro p q h
  ext t
  let i : Fin n := ⟨t.val,lt_of_lt_of_le t.isLt ha⟩
  have he := congrArg (fun w : Word n => (w.right i).val) h
  change endPos p t.val = endPos q t.val at he
  simpa [endPos,t.isLt] using he

theorem entry_support {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) (i j : Fin n)
    (h : entry (prefixWord ha p) i j ≠ 0) : i.val < a ∧ j.val < a := by
  have hit (x : Fin (2*n)) (hx : inside (prefixWord ha p) i x ≠ 0) :
      beginPos a i.val < x.val ∧ x.val < endPos p i.val := by
    unfold inside at hx
    split at hx
    next hh => exact hh
    next => contradiction
  have alt : inside (prefixWord ha p) i ((prefixWord ha p).left j) ≠ 0 ∨
      inside (prefixWord ha p) i ((prefixWord ha p).right j) ≠ 0 := by
    by_contra! zero
    exact h (by simp [entry,zero])
  have hi : i.val < a := by
    by_contra hn
    rcases alt with hl|hr
    · have ht := hit _ hl; simp [beginPos,endPos,hn] at ht; omega
    · have ht := hit _ hr; simp [beginPos,endPos,hn] at ht; omega
  refine ⟨hi,?_⟩
  by_contra hn
  have lim := (p ⟨i.val,hi⟩).isLt
  rcases alt with hl|hr
  · have ht := (hit _ hl).2
    change beginPos a j.val < endPos p i.val at ht
    simp [beginPos,endPos,hi,hn] at ht; omega
  · have ht := (hit _ hr).2
    change endPos p j.val < endPos p i.val at ht
    simp [endPos,hi,hn] at ht; omega

theorem prefix_rank {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) :
    rankAtMost (prefixWord ha p) (a/2) := by
  intro k r c hd h
  have hr (i : Fin k) : (r i).val < a := by
    obtain ⟨j,hj⟩ := row_nonzero h i
    exact (entry_support ha p _ _ hj).1
  have hc (j : Fin k) : (c j).val < a := by
    by_contra hn
    apply h
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => by
      by_contra he
      exact hn (entry_support ha p _ _ he).2)
  let f : Fin k ⊕ Fin k → Fin a := Sum.elim (fun i => ⟨(r i).val,hr i⟩) (fun j => ⟨(c j).val,hc j⟩)
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h'
    · exact congrArg Sum.inl (r.injective (Fin.ext (congrArg (fun z : Fin a => z.val) h')))
    · exact False.elim (hd i j (Fin.ext (congrArg (fun z : Fin a => z.val) h')))
    · exact False.elim (hd j i (Fin.ext (congrArg (fun z : Fin a => z.val) h'.symm)))
    · exact congrArg Sum.inr (c.injective (Fin.ext (congrArg (fun z : Fin a => z.val) h')))
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum,Fintype.card_fin] at count
  omega

theorem prefix_lower {a n : ℕ} (ha : a ≤ n) : a.factorial ≤ canonicalCount n (a/2) := by
  let f (p : Equiv.Perm (Fin a)) : {w : Word n // canonical w ∧ rankAtMost w (a/2)} :=
    ⟨prefixWord ha p,prefix_canonical ha p,prefix_rank ha p⟩
  have inj : Function.Injective f := fun _ _ h => prefix_inj ha (congrArg Subtype.val h)
  simpa [canonicalCount,Fintype.card_perm] using Fintype.card_le_of_injective f inj

theorem pow_le_fac_double (t : ℕ) : t^t ≤ (2*t).factorial := by
  have h := @Nat.factorial_mul_pow_le_factorial t t
  rw [two_mul]
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) t)).trans h)

theorem no_uniform_bound (C R N : ℕ) :
    ∃ n k, N < n ∧ R*k ≤ n ∧ C^n < canonicalCount n k := by
  let b := C^(2*(R+1))
  let t := b+N+1
  let n := (2*(R+1))*t
  have ht : b < t := by dsimp [t]; omega
  have hp : 0 < t := by omega
  have hn : n = 2*t + 2*(R*t) := by dsimp [n]; ring
  have hn1 : N < n := by dsimp [t] at hn ⊢; omega
  have hle : 2*t ≤ n := by omega
  have hk := prefix_lower hle
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hk
  refine ⟨n,t,hn1,by omega,?_⟩
  calc
    C^n = b^t := by dsimp [n,b]; rw [pow_mul]
    _ < t^t := Nat.pow_lt_pow_left ht hp.ne'
    _ ≤ _ := (pow_le_fac_double t).trans hk

theorem many_at_tenth (t : ℕ) (ht : 200 ≤ t) :
    (10*t).factorial ≤ (canonicalCount (10*t) t)^10 := by
  have ten : 10^t ≤ t.factorial := by
    have grow (j : ℕ) (hj : 200 ≤ j) : 10^j ≤ j.factorial := by
      induction j, hj using Nat.le_induction with
      | base =>
        calc
          10^200 = (100:ℕ)^100 := by norm_num1
          _ ≤ (200:ℕ).factorial := pow_le_fac_double 100
      | succ j hj ih =>
        rw [pow_succ,Nat.factorial_succ,Nat.mul_comm (j+1)]
        exact Nat.mul_le_mul ih (by omega)
    exact grow t ht
  have gap : (10*t)^t ≤ (2*t).factorial := by
    rw [mul_pow,two_mul]
    exact (Nat.mul_le_mul_right _ ten).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) t)).trans (@Nat.factorial_mul_pow_le_factorial t t))
  have hk := prefix_lower (show 2*t ≤ 10*t by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hk
  calc
    (10*t).factorial ≤ (10*t)^(10*t) := Nat.factorial_le_pow _
    _ = ((10*t)^t)^10 := by rw [← pow_mul,Nat.mul_comm 10 t]
    _ ≤ _ := Nat.pow_le_pow_left (gap.trans hk) _

def nests {n : ℕ} (w : Word n) (i j : Fin n) : Prop :=
  w.left i < w.left j ∧ w.right j < w.right i

def chain {n t : ℕ} (w : Word n) (f : Fin t → Fin n) : Prop :=
  ∀ {i j}, i < j → nests w (f i) (f j)

theorem nests_trans {n : ℕ} {w : Word n} {i j k : Fin n}
    (a : nests w i j) (b : nests w j k) : nests w i k :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem chain_inj {n t : ℕ} {w : Word n} {f : Fin t → Fin n}
    (h : chain w f) : Function.Injective f :=
  fun i j eq => (show StrictMono (w.left ∘ f) from fun _ _ hlt => (h hlt).1).injective
    (congrArg w.left eq)

theorem outer_entry {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    entry w i j = 2 := by
  simp [entry,inside,h.1,h.2,(w.ordered j).trans h.2,h.1.trans (w.ordered j)]

theorem inner_entry {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    entry w j i = 0 := by
  simp [entry,inside,not_lt.mpr h.1.le,not_lt.mpr h.2.le]

theorem chain_bound {n t m : ℕ} {w : Word n} {f : Fin t → Fin n}
    (h : chain w f) (hb : rankAtMost w m) : t ≤ 2*m+1 := by
  let k := t/2
  let ev (i : Fin k) : Fin t := ⟨2*i.val,by have hh : i.val < t/2 := i.isLt; omega⟩
  let od (i : Fin k) : Fin t := ⟨2*i.val+1,by have hh : i.val < t/2 := i.isLt; omega⟩
  let r : Fin k ↪ Fin n := ⟨f ∘ ev, (chain_inj h).comp (by
    intro i j e; apply Fin.ext; have := congrArg Fin.val e; dsimp [ev] at this; omega)⟩
  let c : Fin k ↪ Fin n := ⟨f ∘ od, (chain_inj h).comp (by
    intro i j e; apply Fin.ext; have := congrArg Fin.val e; dsimp [od] at this; omega)⟩
  have disjoint (i j : Fin k) : r i ≠ c j := by
    intro e
    have en : ev i = od j := chain_inj h e
    have := congrArg Fin.val en; dsimp [ev,od] at this; omega
  have tri : (minor w r c).IsUpperTriangular := by
    intro i j hij
    apply inner_entry (h (i:=od j) (j:=ev i) ?_)
    change j.val < i.val at hij
    change 2*j.val+1 < 2*i.val
    omega
  have diag (i : Fin k) : minor w r c i i = 2 :=
    outer_entry (h (i:=ev i) (j:=od i) (by change 2*i.val < 2*i.val+1; omega))
  have nn : (minor w r c).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    simp [diag]
  have := hb k r c disjoint nn
  dsimp [k] at this
  omega

def below {n : ℕ} (w : Word n) (i : Fin n) (t : ℕ) : Prop :=
  ∃ f : Fin t → Fin n, chain w f ∧ ∀ j, nests w i (f j)

def depth {n : ℕ} (w : Word n) (i : Fin n) : ℕ := Nat.findGreatest (below w i) n

theorem depth_attained {n : ℕ} (w : Word n) (i : Fin n) : below w i (depth w i) := by
  apply Nat.findGreatest_spec (m:=0) (Nat.zero_le n)
  exact ⟨Fin.elim0,fun {j} => j.elim0,fun j => j.elim0⟩

theorem depth_lt {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    depth w j < depth w i := by
  obtain ⟨f,hf,hj⟩ := depth_attained w j
  let g : Fin (depth w j+1) → Fin n := Fin.cons j f
  have hg : chain w g := by
    intro x y hxy
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact (lt_irrefl _ hxy).elim
      | succ y => simpa [g] using hj y
    | succ x =>
      induction y using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hxy).elim
      | succ y => simpa [g] using hf (Fin.succ_lt_succ_iff.mp hxy)
  have count := Fintype.card_le_of_injective g (chain_inj hg)
  simp only [Fintype.card_fin] at count
  apply Nat.le_findGreatest count
  refine ⟨g,hg,?_⟩
  intro y
  induction y using Fin.cases with
  | zero => simpa [g] using h
  | succ y => simpa [g] using nests_trans h (hj y)

theorem depth_bound {n m : ℕ} {w : Word n} (hb : rankAtMost w m) (i : Fin n) :
    depth w i ≤ 2*m+1 := by
  obtain ⟨f,hf,_⟩ := depth_attained w i
  exact chain_bound hf hb

def positions {n : ℕ} (w : Word n) : (Fin n ⊕ Fin n) ≃ Fin (2*n) :=
  Equiv.ofBijective (Sum.elim w.left w.right) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [two_mul]⟩
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (w.left_inj e)
    · exact False.elim (w.separate i j e)
    · exact False.elim (w.separate j i e.symm)
    · exact congrArg Sum.inr (w.right_inj e))

def layer {n m : ℕ} {w : Word n} (h : rankAtMost w m) (i : Fin n) : Fin (2*m+2) :=
  ⟨depth w i,Nat.lt_succ_of_le (depth_bound h i)⟩

def record {n m : ℕ} (w : Word n) (h : rankAtMost w m) (x : Fin (2*n)) :
    Fin (2*m+2) ⊕ Fin (2*m+2) :=
  Sum.map (layer h) (layer h) ((positions w).symm x)

theorem record_left {n m : ℕ} (w : Word n) (h : rankAtMost w m) (i : Fin n) :
    record w h (w.left i) = Sum.inl (layer h i) := by
  change Sum.map _ _ ((positions w).symm (positions w (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem record_right {n m : ℕ} (w : Word n) (h : rankAtMost w m) (i : Fin n) :
    record w h (w.right i) = Sum.inr (layer h i) := by
  change Sum.map _ _ ((positions w).symm (positions w (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem record_left_match {n m : ℕ} (w : Word n) (h : rankAtMost w m)
    {x : Fin (2*n)} {b : Fin (2*m+2)} (hx : record w h x = Sum.inl b) :
    ∃ i, w.left i = x ∧ layer h i = b := by
  obtain ⟨i|i,he⟩ := (positions w).surjective x
  · change w.left i = x at he
    rw [← he,record_left] at hx
    exact ⟨i,he,Sum.inl.inj hx⟩
  · change w.right i = x at he
    rw [← he,record_right] at hx
    contradiction

theorem record_right_match {n m : ℕ} (w : Word n) (h : rankAtMost w m)
    {x : Fin (2*n)} {b : Fin (2*m+2)} (hx : record w h x = Sum.inr b) :
    ∃ i, w.right i = x ∧ layer h i = b := by
  obtain ⟨i|i,he⟩ := (positions w).surjective x
  · change w.left i = x at he
    rw [← he,record_left] at hx
    contradiction
  · change w.right i = x at he
    rw [← he,record_right] at hx
    exact ⟨i,he,Sum.inr.inj hx⟩

theorem right_mono_on_layer {n m : ℕ} (w : Word n) (hc : canonical w) (h : rankAtMost w m)
    {i j : Fin n} (hij : i < j) (col : layer h i = layer h j) : w.right i < w.right j := by
  have ne := fun e => (ne_of_lt hij) (w.right_inj e)
  by_contra! hn
  have nested : nests w i j := ⟨hc hij,lt_of_le_of_ne hn (Ne.symm ne)⟩
  have := depth_lt nested
  exact (Nat.ne_of_lt this) (congrArg Fin.val col.symm)

theorem record_inj {n m : ℕ} (w v : Word n) (cw : canonical w) (cv : canonical v)
    (hw : rankAtMost w m) (hv : rankAtMost v m) (e : record w hw = record v hv) : w = v := by
  have lefts (u z : Word n) (hu : rankAtMost u m) (hz : rankAtMost z m)
      (he : record u hu = record z hz) : Set.range u.left ⊆ Set.range z.left := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,_⟩ := record_left_match z hz ((congrFun he _).symm.trans (record_left u hu i))
    exact ⟨j,hj⟩
  have hl := (cw.range_inj cv).mp (Set.Subset.antisymm (lefts w v hw hv e) (lefts v w hv hw e.symm))
  have col (i : Fin n) : layer hw i = layer hv i := by
    apply Sum.inl.inj (β:=Fin (2*m+2))
    rw [← record_left w hw i,← record_left v hv i,e,hl]
  have right (i : Fin n) : w.right i = v.right i := by
    let T := {j : Fin n // layer hw j = layer hw i}
    let wr : T → Fin (2*n) := fun j => w.right j.val
    let vr : T → Fin (2*n) := fun j => v.right j.val
    have wmono : StrictMono wr := fun j k hj => right_mono_on_layer w cw hw hj (j.property.trans k.property.symm)
    have vmono : StrictMono vr := fun j k hj => right_mono_on_layer v cv hv hj
      ((col j.val).symm.trans ((j.property.trans k.property.symm).trans (col k.val)))
    have ranges : Set.range wr = Set.range vr := by
      apply Set.Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        obtain ⟨t,ht,bt⟩ := record_right_match v hv ((congrFun e _).symm.trans (record_right w hw j.val))
        exact ⟨⟨t,(col t).trans (bt.trans j.property)⟩,ht⟩
      · rintro _ ⟨j,rfl⟩
        obtain ⟨t,ht,bt⟩ := record_right_match w hw ((congrFun e _).trans (record_right v hv j.val))
        exact ⟨⟨t,bt.trans ((col j.val).symm.trans j.property)⟩,ht⟩
    exact congrFun ((wmono.range_inj vmono).mp ranges) (⟨i,rfl⟩ : T)
  have hr : w.right = v.right := funext right
  cases w
  cases v
  congr

theorem canonical_upper (n m : ℕ) : canonicalCount n m ≤ (4*m+4)^(2*n) := by
  let f (w : {w : Word n // canonical w ∧ rankAtMost w m}) := record w.val w.property.2
  have inj : Function.Injective f := fun u v eq => Subtype.ext
    (record_inj _ _ u.property.1 v.property.1 u.property.2 v.property.2 eq)
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin] at h
  simpa only [canonicalCount, show 2*m+2+(2*m+2) = 4*m+4 by omega] using h

theorem gap_one {n : ℕ} {w : Word n} (hw : rankAtMost w 0) (i : Fin n) :
    (w.right i).val = (w.left i).val + 1 := by
  have hi := w.ordered i
  change (w.left i).val < (w.right i).val at hi
  by_contra h
  let x : Fin (2*n) := ⟨(w.left i).val+1,by have := (w.right i).isLt; omega⟩
  have interior : w.left i < x ∧ x < w.right i := by
    change (w.left i).val < (w.left i).val+1 ∧ (w.left i).val+1 < (w.right i).val
    omega
  have zero (j : Fin n) (hne : i ≠ j) : entry w i j = 0 := by
    by_contra hn
    let r : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    let c : Fin 1 ↪ Fin n := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
    have bound := hw 1 r c (fun _ _ => hne)
      (by rw [Matrix.det_fin_one]; exact hn)
    omega
  have pos : inside w i x = 1 := by simp [inside,interior]
  have nonneg (y : Fin (2*n)) : 0 ≤ inside w i y := by unfold inside; split <;> decide
  obtain ⟨j|j,hj⟩ := (positions w).surjective x
  · change w.left j = x at hj
    have hz := zero j (fun eq => by subst j; exact ne_of_lt interior.1 hj)
    unfold entry at hz
    rw [hj,pos] at hz
    linarith [nonneg (w.right j)]
  · change w.right j = x at hj
    have hz := zero j (fun eq => by subst j; exact ne_of_gt interior.2 hj)
    unfold entry at hz
    rw [hj,pos] at hz
    linarith [nonneg (w.left j)]

theorem even_start {n : ℕ} {w : Word n} (hw : rankAtMost w 0) (i : Fin n) :
    (w.left i).val % 2 = 0 := by
  have even_is_left (s : ℕ) (hs : 2*s < 2*n) : ∃ j, (w.left j).val = 2*s := by
    induction s with
    | zero =>
      obtain ⟨j|j,hj⟩ := (positions w).surjective (⟨0,hs⟩ : Fin (2*n))
      · exact ⟨j,congrArg Fin.val hj⟩
      · change w.right j = _ at hj
        have h := congrArg Fin.val hj
        change (w.right j).val = 0 at h
        have := gap_one hw j; omega
    | succ s ih =>
      obtain ⟨j,hj⟩ := ih (by omega)
      obtain ⟨k|k,hk⟩ := (positions w).surjective (⟨2*(s+1),hs⟩ : Fin (2*n))
      · exact ⟨k,congrArg Fin.val hk⟩
      · change w.right k = _ at hk
        have he := congrArg Fin.val hk
        change (w.right k).val = 2*(s+1) at he
        have h1 := gap_one hw j
        have h2 := gap_one hw k
        exact False.elim (w.separate k j (Fin.ext (by omega)))
  let s := (w.left i).val/2
  have hs : 2*s < 2*n := by dsimp [s]; have := (w.left i).isLt; omega
  obtain ⟨j,hj⟩ := even_is_left s hs
  have hgap := gap_one hw j
  by_contra hn
  apply w.separate i j
  apply Fin.ext
  dsimp [s] at hj
  omega

theorem paired_rep {n : ℕ} {w : Word n} (hw : rankAtMost w 0) :
    ∃ p : Equiv.Perm (Fin n), w = adjacent p := by
  let f : Fin n → Fin n := fun i => ⟨(w.left i).val/2,by have := (w.left i).isLt; omega⟩
  have recover (i : Fin n) : 2*(f i).val = (w.left i).val := by
    have := even_start hw i
    dsimp [f]; omega
  have inf : Function.Injective f := by
    intro i j h
    apply w.left_inj
    apply Fin.ext
    rw [← recover i,← recover j,h]
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inf)
  have left : w.left = (adjacent p).left := by
    funext i
    exact Fin.ext (recover i).symm
  have right : w.right = (adjacent p).right := by
    funext i
    apply Fin.ext
    change (w.right i).val = 2*(f i).val+1
    rw [recover,gap_one hw]
  exact ⟨p,by cases w; generalize adjacent p = z at *; cases z; congr⟩

theorem labeled_zero_exact (n : ℕ) : labeledCount n 0 = n.factorial := by
  apply Nat.le_antisymm _ (labeled_lower n)
  let f (p : Equiv.Perm (Fin n)) : {w : Word n // rankAtMost w 0} := ⟨adjacent p,adjacent_zero p⟩
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨p,hp⟩ := paired_rep w.property
    exact ⟨p,Subtype.ext hp.symm⟩
  simpa [labeledCount,Fintype.card_perm] using Fintype.card_le_of_surjective f sur

theorem adjacent_signed {n : ℕ} (p : Equiv.Perm (Fin n)) (o : Fin n → Bool) :
    signedRankAtMost (adjacent p) o 0 := by
  intro k r c _ h
  by_contra! hk
  obtain ⟨j,hj⟩ := row_nonzero h (⟨0,hk⟩ : Fin k)
  have no (i : Fin n) (x : Fin (2*n)) : inside (adjacent p) i x = 0 := by
    unfold inside
    rw [if_neg]
    change ¬ (2*(p i).val < x.val ∧ x.val < 2*(p i).val+1)
    omega
  simpa [signedEntry,no] using hj

theorem signed_lower (n : ℕ) : n.factorial * 2^n ≤ signedCount n 0 := by
  let f (z : Equiv.Perm (Fin n) × (Fin n → Bool)) :
      {z : Word n × (Fin n → Bool) // signedRankAtMost z.1 z.2 0} :=
    ⟨(adjacent z.1,z.2),adjacent_signed z.1 z.2⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Prod.ext
    · ext i
      have eq := congrArg (fun z : {z : Word n × (Fin n → Bool) // signedRankAtMost z.1 z.2 0} =>
        (z.val.1.left i).val) h
      change 2*(x.1 i).val = 2*(y.1 i).val at eq
      omega
    · exact congrArg (fun z : {z : Word n × (Fin n → Bool) // signedRankAtMost z.1 z.2 0} => z.val.2) h
  simpa [signedCount,Fintype.card_perm] using Fintype.card_le_of_injective f inj

theorem adjacent_canonical_unique {n : ℕ} (p : Equiv.Perm (Fin n)) (hc : canonical (adjacent p)) :
    p = Equiv.refl _ := by
  have inc : StrictMono p := by
    intro i j hij
    have e := hc hij
    change 2*(p i).val < 2*(p j).val at e
    change (p i).val < (p j).val
    omega
  have rid : Set.range (fun i : Fin n => p i) = Set.range id :=
    (Set.range_eq_univ.mpr p.surjective).trans Set.range_id.symm
  have eq := (inc.range_inj strictMono_id).mp rid
  exact Equiv.ext (fun i => congrFun eq i)

theorem canonical_zero_exact (n : ℕ) : canonicalCount n 0 = 1 := by
  let z : Word n := adjacent (Equiv.refl _)
  have hz : canonical z ∧ rankAtMost z 0 := ⟨by
    intro i j h
    change 2*i.val < 2*j.val
    change i.val < j.val at h
    omega,adjacent_zero _⟩
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨z,hz⟩,?_⟩
  intro y
  obtain ⟨p,h⟩ := paired_rep y.property.2
  have eq := adjacent_canonical_unique p (h ▸ y.property.1)
  exact Subtype.ext (by simpa [z,eq] using h)

theorem sort_letters {n : ℕ} (w : Word n) : ∃! p : Equiv.Perm (Fin n), canonical (relabel w p) := by
  let s := Finset.univ.image w.left
  have hs : s.card = n := by simp [s,Finset.card_image_of_injective _ w.left_inj]
  let order := s.orderIsoOfFin hs
  let f : Fin n → ↥s := fun i => ⟨w.left i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have bi : Function.Bijective f := by
    constructor
    · intro i j h
      exact w.left_inj (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective f bi
  let p := order.toEquiv.trans e.symm
  have value (i : Fin n) : w.left (p i) = (order i).val := by
    exact congrArg Subtype.val (e.apply_symm_apply (order i))
  have sorted : canonical (relabel w p) := by
    intro i j h
    change w.left (p i) < w.left (p j)
    rw [value,value]
    exact order.strictMono h
  refine ⟨p,sorted,?_⟩
  intro q hq
  have same (a : Equiv.Perm (Fin n)) : Set.range (relabel w a).left = Set.range w.left := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨a i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨a.symm i,congrArg w.left (a.apply_symm_apply i)⟩
  have eq := (hq.range_inj sorted).mp ((same q).trans (same p).symm)
  exact Equiv.ext (fun i => w.left_inj (congrFun eq i))

theorem sequence_bad :
    ∃ n k : ℕ → ℕ, StrictMono n ∧
      ∀ j, (j+1)*k j ≤ n j ∧ (j+1)^(n j) < canonicalCount (n j) (k j) := by
  choose sz bound h using no_uniform_bound
  let n : ℕ → ℕ := Nat.rec (sz 1 1 0) (fun j prev => sz (j+2) (j+2) prev)
  let k : ℕ → ℕ := fun j => match j with
    | 0 => bound 1 1 0
    | t+1 => bound (t+2) (t+2) (n t)
  refine ⟨n,k,strictMono_nat_of_lt_succ (fun j => (h (j+2) (j+2) (n j)).1),?_⟩
  intro j
  cases j with
  | zero => exact (h 1 1 0).2
  | succ j => exact (h (j+2) (j+2) (n j)).2

end WordRank

open WordRank

theorem OMA.solution : type_of% @OMA.S_mo_338730.main := by
  exact ⟨fun n => ⟨labeled_zero_exact n,signed_lower n,canonical_zero_exact n⟩,
    fun _ w => sort_letters w,canonical_upper,fun _ _ h => prefix_lower h,
    sequence_bad,many_at_tenth⟩
