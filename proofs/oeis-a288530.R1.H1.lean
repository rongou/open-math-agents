import OMAReductions.R_oeis_a288530_R1


-- Step oeis-a288530.R1.H1: hypothesis H1 of reduction oeis-a288530.R1.
-- The body below is the merged root proof proofs/oeis-a288530.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_oeis_a288530_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H1 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.1.
/-!
Pol's right-to-left triangle in quadrant coordinates.

The harmonic shadow-cover argument below is adapted from the existing proof of
the positive-valued companion triangle A288531, by Nicholas P. Nelson,
https://github.com/lefttosolve2/open-math-agents/pull/84922 (Apache 2.0).
The new adapter interprets each cell as one plus the nonnegative mex value,
checks its history and all attack-line predicates, and transports the exact
bijections to the present statement. An absent value in a fixed
column would force two sets of attacked cells to cover all sufficiently large
heights. Reciprocal weights bound their combined contribution by five sixths
of the harmonic sum. On each fixed diagonal only finitely many earlier rows
can obstruct a missing value.
-/

namespace OMA.A288530.Grid

open OMA.S_oeis_a288530

/-- Quadrant coordinates: increasing row sum followed by increasing second coordinate. -/
def Before (u v x y : ℕ) : Prop := u + v < x + y ∨ u + v = x + y ∧ v < y

def Aligned (u v x y : ℕ) : Prop :=
  u = x ∨ v = y ∨ u + v = x + y ∨ 2*u + v = 2*x + y

noncomputable def cell (x y : ℕ) : ℕ := T (x+y) x + 1

private def tri (s : ℕ) := s*(s+1)/2

private theorem tri_succ (s : ℕ) : tri (s+1) = tri s + s + 1 := by
  unfold tri
  rw [show (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) by ring]
  omega

private def index (x y : ℕ) := tri (x+y) + y

private theorem index_lt {u v x y : ℕ} (h : Before u v x y) : index u v < index x y := by
  obtain hs | ⟨hs,hv⟩ := h
  · have mono : Monotone tri := (strictMono_nat_of_lt_succ (fun s => by rw [tri_succ]; omega)).monotone
    have bound := mono (show u+v+1 ≤ x+y by omega)
    rw [tri_succ] at bound
    unfold index
    omega
  · unfold index
    rw [hs]
    omega

theorem before_cases {u v x y : ℕ} (ne : (u,v) ≠ (x,y)) :
    Before u v x y ∨ Before x y u v := by
  have apart : ¬ (u=x ∧ v=y) := by rintro ⟨rfl,rfl⟩; exact ne rfl
  unfold Before
  omega

private theorem index_lt_iff {u v x y : ℕ} : index u v < index x y ↔ Before u v x y := by
  refine ⟨fun h => ?_, index_lt⟩
  have ne : (u,v) ≠ (x,y) := by rintro e; cases e; omega
  rcases before_cases ne with yes | no
  · exact yes
  · exact (not_lt_of_ge (index_lt no).le h).elim

private theorem row_pos (s : ℕ) : ∀ j ≤ s, pos (tri s+j) = (s,s-j) := by
  induction s with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl
  | succ s ih =>
    have start : pos (tri (s+1)) = (s+1,s+1) := by
      rw [tri_succ, pos, ih s le_rfl]
      simp
    intro j hj
    induction j with
    | zero => simpa using start
    | succ j rec =>
      rw [show tri (s+1)+(j+1) = (tri (s+1)+j)+1 by omega, pos, rec (by omega)]
      simp [show 0 < s+1-j by omega]
      omega

private theorem pos_index (x y : ℕ) : pos (index x y) = (x+y,x) := by
  simpa only [index,show x+y-y = x by omega] using row_pos (x+y) y (by omega)

private theorem exists_index (t : ℕ) : ∃ u v, index u v = t := by
  induction t with
  | zero => exact ⟨0,0,rfl⟩
  | succ t ih =>
    obtain ⟨u,v,rfl⟩ := ih
    cases u with
    | zero => exact ⟨v+1,0,by simp [index,tri_succ]⟩
    | succ u =>
      refine ⟨u,v+1,?_⟩
      unfold index
      rw [show u+(v+1) = (u+1)+v by omega]
      omega

private theorem cell_val (x y : ℕ) : cell x y = a (index x y) + 1 := by
  unfold cell T index tri
  rw [show x+y-x=y by omega]

private theorem aligned_iff (u v x y : ℕ) :
    Aligned u v x y ↔ onLine (pos (index u v)) (pos (index x y)) := by
  rw [pos_index, pos_index]
  unfold Aligned onLine
  dsimp
  omega

private theorem mem_history {e : (ℕ × ℕ) × ℕ} {t : ℕ} :
    e ∈ terms t ↔ ∃ k < t, e = (pos k, a k) := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    rw [terms, List.mem_cons, ih]
    change (e = (pos t,a t) ∨ _) ↔ _
    constructor
    · rintro (eq | ⟨k,hk,eq⟩)
      · exact ⟨t,by omega,eq⟩
      · exact ⟨k,by omega,eq⟩
    · rintro ⟨k,hk,eq⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
      · exact Or.inl eq
      · exact Or.inr ⟨k,lt,eq⟩

private theorem next_spec (l : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) :
    ∀ e ∈ l, onLine e.1 p → e.2 ≠ next l p := by
  intro e he hl eq
  let B := ((l.filter fun e => onLine e.1 p).map Prod.snd).toFinset
  have hn : next l p ∉ B := Nat.find_spec (Infinite.exists_notMem_finset B)
  apply hn
  rw [←eq]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨e,List.mem_filter.mpr ⟨he,by simpa using hl⟩,rfl⟩

theorem cell_pos (x y : ℕ) : 0 < cell x y := by
  rw [cell_val]
  omega

theorem cell_ne {u v x y : ℕ} (h : Before u v x y) (line : Aligned u v x y) :
    cell u v ≠ cell x y := by
  rw [cell_val, cell_val]
  intro he
  have hne := next_spec (terms (index x y)) (pos (index x y))
    (pos (index u v),a (index u v)) (mem_history.mpr ⟨_,index_lt h,rfl⟩)
    ((aligned_iff ..).mp line)
  apply hne
  change a (index u v) = a (index x y)
  omega

theorem cell_ne_of_aligned {u v x y : ℕ} (ne : (u,v) ≠ (x,y)) (line : Aligned u v x y) :
    cell u v ≠ cell x y := by
  rcases before_cases ne with h | h
  · exact cell_ne h line
  · exact (cell_ne h (by unfold Aligned at *; omega)).symm

theorem blocked {x y m : ℕ} (positive : 0 < m) (small : m < cell x y) :
    ∃ u v, Before u v x y ∧ Aligned u v x y ∧ cell u v = m := by
  let B := (((terms (index x y)).filter fun e => onLine e.1 (pos (index x y))).map Prod.snd).toFinset
  have hb : m-1 ∈ B := by
    by_contra he
    have hle := Nat.find_min' (Infinite.exists_notMem_finset B) he
    change a (index x y) ≤ m-1 at hle
    rw [cell_val] at small
    omega
  obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨hl,hline⟩ := List.mem_filter.mp he
  obtain ⟨k,hk,rfl⟩ := mem_history.mp hl
  obtain ⟨u,v,rfl⟩ := exists_index k
  refine ⟨u,v,index_lt_iff.mp hk,(aligned_iff ..).mpr (by simpa using hline),?_⟩
  rw [cell_val]
  change a (index u v) = m-1 at heq
  omega

end OMA.A288530.Grid

namespace OMA.A288530
open Finset

private noncomputable def w (i : ℕ) : ℝ := 1 / i
private noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, w i

private theorem H_unbounded : Filter.Tendsto H Filter.atTop Filter.atTop := by
  have he (n : ℕ) : H n = ∑ i ∈ range n, (1 : ℝ) / (i+1) := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      change ∑ i ∈ Icc 1 (n+1), w i = _
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ← ih]
      simp [H, w]
  simpa only [funext he] using Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem wnn (i : ℕ) : 0 ≤ w i := by unfold w; positivity

private theorem image_bound {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) :
    ∑ k ∈ s.image g, w k ≤ ∑ p ∈ s, w (g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.image_insert, Finset.sum_insert hi]
    by_cases hg : g i ∈ s.image g
    · rw [Finset.insert_eq_of_mem hg]; linarith [wnn (g i)]
    · rw [Finset.sum_insert hg]; linarith

private theorem harmonic_pair (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    w (u+v) + w (2*u+v) ≤ (17/36 : ℝ) * w u + (13/36 : ℝ) * w v := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  have hq : (0:ℝ) < v := by exact_mod_cast hv
  have h1 : 1 / ((u:ℝ)+v) ≤ ((1:ℝ)/u+1/v)/4 := by
    field_simp
    nlinarith [sq_nonneg ((u:ℝ)-v)]
  have h2 : 1 / (2*(u:ℝ)+v) ≤ ((2:ℝ)/u+1/v)/9 := by
    field_simp
    nlinarith [sq_nonneg ((u:ℝ)-v)]
  rw [show (2:ℝ)/u = 2*(1/u) by ring] at h2
  simp only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem not_shadow_cover (P : Set (ℕ × ℕ)) (hpos : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2)
    (h₁ : Set.InjOn Prod.fst P) (h₂ : Set.InjOn Prod.snd P) (C : ℕ) :
    ¬ ∀ y, C ≤ y → ∃ p ∈ P, y = p.1 + p.2 ∨ y = 2*p.1+p.2 := by
  classical
  intro cover
  obtain ⟨N,hN⟩ := (H_unbounded.eventually_ge_atTop (6 * H C + 1)).exists
  let s := ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p ∈ P)
  let f (p : ℕ × ℕ) := p.1+p.2
  let g (p : ℕ × ℕ) := 2*p.1+p.2
  have hsub : (↑s : Set (ℕ×ℕ)) ⊆ P := fun i hi => (mem_filter.mp hi).2
  have pr {p : ℕ×ℕ} (hp : p ∈ s) : p.1 ∈ Icc 1 N ∧ p.2 ∈ Icc 1 N :=
    mem_product.mp (mem_filter.mp hp).1
  have hcover : Icc 1 N ⊆ (Icc 1 C) ∪ ((s.image f) ∪ (s.image g)) := by
    intro y hy
    obtain ⟨hy1,hyN⟩ := mem_Icc.mp hy
    by_cases hc : y ≤ C
    · exact mem_union_left _ (mem_Icc.mpr ⟨hy1,hc⟩)
    obtain ⟨p,hp,he⟩ := cover y (by omega)
    obtain ⟨hp1,hp2⟩ := hpos p hp
    have hin : p ∈ s := mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp1,by omega⟩,
       mem_Icc.mpr ⟨hp2,by omega⟩⟩, hp⟩
    apply mem_union_right
    rcases he with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨p,hin,he.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,hin,he.symm⟩)
  have union_bound (a b : Finset ℕ) : ∑ i ∈ a ∪ b, w i ≤ (∑ i ∈ a,w i)+(∑ i ∈ b,w i) := by
    have e := Finset.sum_union_inter (s₁:=a) (s₂:=b) (f:=w)
    have non : 0 ≤ ∑ i ∈ a ∩ b,w i := sum_nonneg fun i _ => wnn i
    linarith
  have upper : H N ≤ H C + ((∑ p ∈ s, w (f p)) + ∑ p ∈ s, w (g p)) := by
    calc
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun i _ _ => wnn i)
      _ ≤ _ := (union_bound _ _).trans (add_le_add le_rfl (union_bound _ _))
      _ ≤ _ := add_le_add le_rfl (add_le_add (image_bound s f) (image_bound s g))
  have proj (j : ℕ × ℕ → ℕ) (inj : Set.InjOn j P) (bound : ∀ p ∈ s,j p ∈ Icc 1 N) :
      ∑ p ∈ s, w (j p) ≤ H N := by
    rw [← Finset.sum_image (inj.mono hsub)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact (Finset.image_subset_iff.mpr bound)
    · exact fun i _ _ => wnn i
  have hp := proj _ h₁ (fun _ he => (pr he).1)
  have hq := proj _ h₂ (fun _ he => (pr he).2)
  have hh : ∑ p ∈ s, (w (f p) + w (g p)) ≤
      ∑ p ∈ s, ((17/36 : ℝ)*w p.1 + (13/36 : ℝ)*w p.2) :=
    sum_le_sum fun p h => harmonic_pair _ _ (hpos _ (hsub h)).1 (hpos _ (hsub h)).2
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith

end OMA.A288530

namespace OMA.A288530

private theorem bound_singletons (R : ℕ → ℕ → Prop)
    (unique : ∀ i a b, R i a → R i b → a=b) (k : ℕ) :
    ∃ M : ℕ, ∀ i<k, ∀ y, R i y → y<M := by
  induction k with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨M,hm⟩ := ih
    by_cases e : ∃ y, R k y
    · obtain ⟨w,hw⟩ := e
      refine ⟨max M (w+1),?_⟩
      intro i hi y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with il|rfl
      · exact (hm i il y hy).trans_le (le_max_left ..)
      · have := unique _ y w hy hw
        omega
    · refine ⟨M,?_⟩
      intro i hi y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with il|rfl
      · exact hm i il y hy
      · exact (e ⟨y,hy⟩).elim

theorem column_injective (a : ℕ) : Function.Injective (Grid.cell a) := by
  intro u v h
  rcases lt_trichotomy u v with huv|huv|hvu
  · exact (Grid.cell_ne (show Grid.Before a u a v from Or.inl (by omega))
      (show Grid.Aligned a u a v from Or.inl rfl) h).elim
  · exact huv
  · exact (Grid.cell_ne (show Grid.Before a v a u from Or.inl (by omega))
      (show Grid.Aligned a v a u from Or.inl rfl) h.symm).elim

theorem row_injective (b : ℕ) : Function.Injective (fun a => Grid.cell a b) := by
  intro u v h
  rcases lt_trichotomy u v with huv|huv|hvu
  · exact (Grid.cell_ne (show Grid.Before u b v b from Or.inl (by omega))
      (show Grid.Aligned u b v b from Or.inr (Or.inl rfl)) h).elim
  · exact huv
  · exact (Grid.cell_ne (show Grid.Before v b u b from Or.inl (by omega))
      (show Grid.Aligned v b u b from Or.inr (Or.inl rfl)) h.symm).elim

/-- A missing color in a column forces two affine images of a partial matching to cover a tail. -/
theorem column_coverage_of (noCover : ∀ (P : Set (ℕ × ℕ)),
    (∀ p ∈ P, 0 < p.1 ∧ 0 < p.2) → Set.InjOn Prod.fst P → Set.InjOn Prod.snd P →
    ∀ C : ℕ, ¬ ∀ y, C ≤ y → ∃ p ∈ P, y = p.1+p.2 ∨ y = 2*p.1+p.2)
    (a j : ℕ) (hj : 0 < j) : ∃ y, Grid.cell a y=j := by
  by_contra absent
  obtain ⟨B,hB⟩ := bound_singletons (fun b y => Grid.cell b y=j)
    (fun b _ _ h₁ h₂ => column_injective b (h₁.trans h₂.symm)) a
  obtain ⟨D,hD⟩ := bound_singletons (fun i y => Grid.cell a y=i)
    (fun _ _ _ h₁ h₂ => column_injective a (h₁.trans h₂.symm)) (j+1)
  let P : Set (ℕ × ℕ) :=
    {p | 0 < p.1 ∧ 0 < p.2 ∧ Grid.cell (a+p.1) (p.2-1)=j}
  have positive : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 := fun _ hp => ⟨hp.1,hp.2.1⟩
  have first : Set.InjOn Prod.fst P := by
    rintro ⟨u,v⟩ hu ⟨s,t⟩ hs h
    change u=s at h
    subst s
    have h₁ : Grid.cell (a+u) (v-1)=j := hu.2.2
    have h₂ : Grid.cell (a+u) (t-1)=j := hs.2.2
    have hv := column_injective _ (h₁.trans h₂.symm)
    have vpos : 0<v := hu.2.1
    have tpos : 0<t := hs.2.1
    have : v=t := by omega
    simp [this]
  have second : Set.InjOn Prod.snd P := by
    rintro ⟨u,v⟩ hu ⟨s,t⟩ hs h
    change v=t at h
    subst t
    have h₁ : Grid.cell (a+u) (v-1)=j := hu.2.2
    have h₂ : Grid.cell (a+s) (v-1)=j := hs.2.2
    have h₃ := row_injective (v-1) (h₁.trans h₂.symm)
    have : u=s := by omega
    simp [this]
  apply noCover P positive first second (max B D + 2)
  intro Y hY
  let y := Y-1
  have yb : B≤y := by dsimp [y]; omega
  have yd : D≤y := by dsimp [y]; omega
  have sc : j < Grid.cell a y := by
    by_contra! h
    exact (hD _ (by omega) y rfl).not_ge yd
  obtain ⟨u,v,bef,al,hit⟩ := Grid.blocked hj sc
  have after : a<u := by
    rcases lt_trichotomy u a with ua|rfl|au
    · have small := hB u ua v hit
      rcases al with h|h|h|h <;> omega
    · exact (absent ⟨v,hit⟩).elim
    · exact au
  have hnotrow : v≠y := by rcases bef with h|⟨h,_⟩ <;> omega
  obtain eqn|eqn|eqn|eqn := al
  · omega
  · contradiction
  all_goals
    refine ⟨(u-a,v+1),⟨by omega,by omega,?_⟩,?_⟩
    · simp only [Nat.add_sub_cancel] 
      simpa [Nat.add_sub_of_le after.le] using hit
    · dsimp [y] at *
      omega

theorem Grid.fixed_x_surj (x : ℕ) {m : ℕ} (hm : 0 < m) : ∃ y, Grid.cell x y = m :=
  column_coverage_of not_shadow_cover x m hm

end OMA.A288530

namespace OMA.A288530.Grid

open Finset OMA.S_oeis_a288530

theorem fixed_y_inj (y : ℕ) : Function.Injective (fun x => cell x y) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (cell_ne (Or.inl (by omega) : Before i y j y) (Or.inr (Or.inl rfl)) eq).elim
  · exact h
  · exact (cell_ne (Or.inl (by omega) : Before j y i y) (Or.inr (Or.inl rfl)) eq.symm).elim

theorem fixed_y_surj (y : ℕ) {m : ℕ} (hm : 0 < m) : ∃ x, cell x y=m := by
  classical
  have rowBound (v k : ℕ) : ∃ b : ℕ, ∀ u, cell u v=k → u≤b := by
    by_cases h : ∃ u, cell u v=k
    · obtain ⟨b,hb⟩ := h
      exact ⟨b, fun u hu => (fixed_y_inj v (hu.trans hb.symm)).le⟩
    · exact ⟨0, fun u hu => (h ⟨u,hu⟩).elim⟩
  choose b hb using rowBound
  let B := ∑ v ∈ range (y+1), ∑ k ∈ range (m+1), b v k
  have bounded {v k u : ℕ} (hv : v ≤ y) (hk : k ≤ m) (eq : cell u v=k) : u ≤ B := by
    refine (hb v k u eq).trans ?_
    apply (Finset.single_le_sum (f := b v) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k < m+1))).trans
    exact Finset.single_le_sum (f := fun w => ∑ k ∈ range (m+1), b w k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : v<y+1))
  let x := 2*B+y+1
  have small : m < cell x y := by
    by_contra! h
    have := bounded le_rfl h (rfl : cell x y=cell x y)
    omega
  obtain ⟨u,v,bef,line,eq⟩ := blocked hm small
  by_cases h : v=y
  · exact ⟨u,h ▸ eq⟩
  have vl : v<y := by unfold Before at bef; unfold Aligned at line; omega
  have bound := bounded vl.le le_rfl eq
  unfold Before at bef
  unfold Aligned at line
  omega

theorem border (x : ℕ) : cell x 0=x+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    apply le_antisymm
    · by_contra! high
      obtain ⟨u,v,bef,line,eq⟩ := blocked (Nat.zero_lt_succ x) high
      unfold Before at bef
      unfold Aligned at line
      have hv : v=0 := by omega
      subst v
      have hu : u<x := by omega
      rw [ih u hu] at eq
      omega
    · by_contra! low
      have hp := cell_pos x 0
      let u := cell x 0 - 1
      have hu : u<x := by dsimp [u]; omega
      have eq := ih u hu
      have line : Aligned u 0 x 0 := Or.inr (Or.inl rfl)
      have no := cell_ne (Or.inl (by omega) : Before u 0 x 0) line
      dsimp [u] at *
      omega

private theorem fixed_x_injective (x : ℕ) : Function.Injective (fun y => cell x y) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact (cell_ne (Or.inl (by omega) : Before x i x j) (Or.inl rfl) eq).elim
  · exact h
  · exact (cell_ne (Or.inl (by omega) : Before x j x i) (Or.inl rfl) eq.symm).elim

theorem final_bijections
    (surj : ∀ x m : ℕ, 0 < m → ∃ y, cell x y=m) :
    (∀ k : ℕ, Function.Bijective fun j : ℕ => T (k+j) k) ∧
    (∀ n : ℕ, T n n = n) ∧
    (∀ d : ℕ, ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ ∀ j : ℕ, T (d+j) j = T (σ j) (σ j)) := by
  have col (k j : ℕ) : T (k+j) k + 1 = cell k j := rfl
  have diag (d j : ℕ) : T (d+j) j + 1 = cell j d := by rw [Nat.add_comm d j]; rfl
  have hborder : ∀ n : ℕ, T n n=n := by
    intro n
    have h := border n
    unfold cell at h
    simp only [Nat.add_zero] at h
    omega
  refine ⟨?_,hborder,?_⟩
  · intro k
    constructor
    · intro i j hij
      apply fixed_x_injective k
      change cell k i = cell k j
      change T (k+i) k = T (k+j) k at hij
      rw [←col,←col,hij]
    · intro m
      obtain ⟨y,hy⟩ := surj k (m+1) (by omega)
      refine ⟨y,?_⟩
      rw [←col] at hy
      change T (k+y) k = m
      omega
  · intro d
    refine ⟨fun j => T (d+j) j,⟨?_,?_⟩,?_⟩
    · intro i j hij
      apply fixed_y_inj d
      change cell i d = cell j d
      change T (d+i) i=T (d+j) j at hij
      rw [←diag,←diag,hij]
    · intro m
      obtain ⟨j,hj⟩ := fixed_y_surj d (show 0 < m+1 by omega)
      refine ⟨j,?_⟩
      rw [←diag] at hj
      change T (d+j) j = m
      omega
    · intro j
      exact (hborder _).symm

end OMA.A288530.Grid

theorem OMA.root : type_of% @OMA.S_oeis_a288530.main := by
  exact OMA.A288530.Grid.final_bijections (fun x _ hm => OMA.A288530.Grid.fixed_x_surj x hm)

/-- Step H1: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_oeis_a288530_R1.H1 := OMA.root.1
