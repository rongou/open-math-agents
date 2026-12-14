import OMAStatements.S_oeis_a282901

/-!
# The inversion bound for odd labelled chip-firing

Projected convex tails, discrete conjugates, odometer layers and moving cuts.
The input is an arbitrary finite legal history; no choice of a canonical
order of firing is assumed.
-/

/- Statement -/
section
namespace OMA.S_oeis_a282901

def Goal : Prop := ∀ n : ℕ, ∀ a : Fin (2 * n + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) a →
    Function.Injective a → inversionCount a ≤ n
end OMA.S_oeis_a282901
end

/- Base -/
section
/-! Elementary definitions for the original problem. All chip indices are zero-based.
A mathematical threshold t means exactly the first t chips of Fin N. -/

open Finset OMA.S_oeis_a282901

namespace A282901

abbrev Config (N : ℕ) := Fin N → ℤ

variable {N : ℕ}

def Reach (p : Config N) : Prop := Relation.ReflTransGen Fires (fun _ => 0) p

def U (p : Config N) (X : Finset (Fin N)) (x : ℤ) : ℤ :=
  ∑ i ∈ X, max 0 (p i - x)

def V (p : Config N) (X : Finset (Fin N)) (x : ℤ) : ℤ :=
  ∑ i ∈ X, max 0 (-p i - x)

def low (N t : ℕ) : Finset (Fin N) :=
  univ.filter fun i => i.val < t

def tri (x : ℤ) : ℤ := max 0 x * (max 0 x + 1) / 2

def cnt (p : Config N) (x : ℤ) : ℤ :=
  ((univ.filter fun i => p i = x).card : ℤ)

/-- Number of firings at x, computed by right-tail displacement. -/
def fired (p : Config N) (x : ℤ) : ℤ :=
  U p univ x - (N : ℤ) * max 0 (-x)

def height (m : ℕ) (x : ℤ) : ℤ := max 0 ((m : ℤ) - |x|)

def target (m : ℕ) (x : ℤ) : ℤ := tri (height m x)

def remF (m : ℕ) (p : Config (2*m+1)) (x : ℤ) : ℤ := target m x - fired p x

@[simp] theorem mem_low {i : Fin N} {t : ℕ} : i ∈ low N t ↔ i.val < t := by simp [low]

@[simp] theorem tri_nonpos {z : ℤ} (hz : z ≤ 0) : tri z = 0 := by
  simp [tri, max_eq_left hz]

theorem tri_succ {z : ℤ} (hz : 0 ≤ z) : tri (z+1) = tri z + z+1 := by
  unfold tri
  rw [max_eq_right (show 0 ≤ z+1 by omega), max_eq_right hz,
    show (z+1)*(z+1+1) = z*(z+1) + 2*(z+1) by ring]
  omega

theorem tri_sub {z : ℤ} (hz : 0 ≤ z) : tri (z-1) = tri z - z := by
  by_cases h : z = 0
  · subst z; simp [tri]
  have he := tri_succ (z:=z-1) (by omega)
  rw [sub_add_cancel] at he
  omega

theorem tri_nonneg (z : ℤ) : 0 ≤ tri z := by
  apply Int.ediv_nonneg
  · exact mul_nonneg (le_max_left ..) (by omega)
  · omega

theorem U_lap (p : Config N) (X : Finset (Fin N)) (x : ℤ) :
    U p X (x-1) + U p X (x+1) - 2 * U p X x =
    ((X.filter fun i => p i = x).card : ℤ) := by
  unfold U
  rw [Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Finset.natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem V_lap (p : Config N) (X : Finset (Fin N)) (x : ℤ) :
    V p X (x-1) + V p X (x+1) - 2 * V p X x =
    ((X.filter fun i => -p i = x).card : ℤ) :=
  U_lap (fun i => -p i) X x

/-- Exact contribution formula with an arbitrary subset of labels. -/
theorem sum_change {p q : Config N} {i j : Fin N}
    (hij : i < j) (rest : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (X : Finset (Fin N)) (g : ℤ → ℤ) :
    (∑ k ∈ X, g (q k)) - (∑ k ∈ X, g (p k)) =
      (if i ∈ X then g (q i) - g (p i) else 0) +
      (if j ∈ X then g (q j) - g (p j) else 0) := by
  rw [← sum_sub_distrib]
  have aux : ∀ k, g (q k) - g (p k) =
      (if i = k then g (q i) - g (p i) else 0) +
      (if j = k then g (q j) - g (p j) else 0) := by
    intro k
    by_cases h : k = i
    · subst k; simp [ne_of_gt hij]
    by_cases h' : k = j
    · subst k; simp [ne_of_lt hij]
    simp [Ne.symm h, Ne.symm h', rest k h h']
  rw [sum_congr rfl (fun k _ => aux k)]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]

theorem cnt_ge_two {p : Config N} {i j : Fin N}
    (hij : i < j) (he : p i = p j) : 2 ≤ cnt p (p i) := by
  have hh : 1 < (univ.filter fun k => p k = p i).card := by
    apply one_lt_card.mpr
    exact ⟨i, by simp, j, by simp [he], ne_of_lt hij⟩
  unfold cnt
  omega

theorem fired_step {p q : Config N} {i j : Fin N}
    (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → q k = p k) (x : ℤ) :
    fired q x = fired p x + if x = p i then 1 else 0 := by
  have h := sum_change hij hr univ (fun z => max 0 (z-x))
  simp only [mem_univ, ite_true, hi, hj, ← he] at h
  unfold fired U
  split_ifs <;> omega

@[simp] theorem fired_init (N : ℕ) (x : ℤ) : fired (N:=N) (fun _ => 0) x = 0 := by
  simp [fired, U]

theorem fired_lap (p : Config N) (x : ℤ) :
    cnt p x = (if x = 0 then (N:ℤ) else 0) +
    fired p (x-1) + fired p (x+1) - 2*fired p x := by
  have h : max 0 (-(x-1)) + max 0 (-(x+1)) - 2*max 0 (-x) =
           if x = 0 then 1 else 0 := by split_ifs <;> omega
  have h' := congrArg (fun k => (N:ℤ)*k) h
  unfold cnt fired
  have e := U_lap p univ x
  split_ifs at h' ⊢ <;> linarith

theorem sum_pos_step {p q : Config N} (hf : Fires p q) :
    ∑ i, q i = ∑ i, p i := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have h := sum_change hij hr univ id
  simp only [id_eq, mem_univ, ite_true, hi, hj] at h
  omega

theorem sum_pos_eq_zero {p : Config N} (hp : Reach p) :
    ∑ i, p i = 0 := by
  induction hp with
  | refl => simp
  | tail _ hf ih => exact (sum_pos_step hf).trans ih

end A282901
end

/- Odometer -/
section
/-! Unlabelled projection, exact terminal shape and odometer. -/
open OMA.S_oeis_a282901 Finset
namespace A282901

variable {m N : ℕ}

theorem tri_lap (z : ℤ) :
    tri (z-1) + tri (z+1) - 2*tri z = if 0 ≤ z then 1 else 0 := by
  by_cases h : 0 ≤ z
  · rw [tri_sub h, tri_succ h, if_pos h]; omega
  · rw [tri_nonpos (z:=z-1) (by omega), tri_nonpos (z:=z+1) (by omega),
      tri_nonpos (z:=z) (by omega), if_neg h]; omega

theorem target_eq (m : ℕ) (x : ℤ) : target m x = tri ((m:ℤ)-|x|) := by
  simp [target, height, tri]

theorem target_nonneg (m : ℕ) (x : ℤ) : 0 ≤ target m x := tri_nonneg _

theorem target_zero {x : ℤ} (hx : (m:ℤ) ≤ |x|) : target m x = 0 := by
  rw [target_eq, tri_nonpos (by omega)]

theorem target_lap (m : ℕ) (x : ℤ) :
    (if x = 0 then ((2*m+1:ℕ):ℤ) else 0) + target m (x-1) +
      target m (x+1) - 2*target m x =
      if |x| ≤ (m:ℤ) then 1 else 0 := by
  simp only [target_eq]
  by_cases hz : x = 0
  · subst x
    rw [show |(0:ℤ)-1| = 1 by decide, show |(0:ℤ)+1| = 1 by decide, abs_zero,
        sub_zero, tri_sub (by omega)]
    split_ifs <;> omega
  rw [if_neg hz]
  have e := tri_lap ((m:ℤ)-|x|)
  by_cases h : 0 < x
  · rw [abs_of_nonneg (show 0 ≤ x-1 by omega), abs_of_nonneg (show 0 ≤ x+1 by omega),
      abs_of_pos h, show (m:ℤ)-(x-1) = (m:ℤ)-x+1 by omega,
      show (m:ℤ)-(x+1) = (m:ℤ)-x-1 by omega]
    rw [abs_of_pos h] at e
    split_ifs at e ⊢ <;> omega
  · have hn : x < 0 := by omega
    rw [abs_of_neg (show x-1 < 0 by omega), abs_of_nonpos (show x+1 ≤ 0 by omega),
      abs_of_neg hn, show (m:ℤ)- -(x-1) = (m:ℤ)- -x-1 by omega,
      show (m:ℤ)- -(x+1) = (m:ℤ)- -x+1 by omega]
    rw [abs_of_neg hn] at e
    split_ifs at e ⊢ <;> omega

theorem cnt_remF (p : Config (2*m+1)) (x : ℤ) :
    cnt p x = (if |x| ≤ (m:ℤ) then 1 else 0) +
               2*remF m p x - remF m p (x-1) - remF m p (x+1) := by
  have h := target_lap m x
  unfold remF
  linarith [fired_lap p x]

theorem fired_nonneg {p : Config N} (hp : Reach p) (x : ℤ) : 0 ≤ fired p x := by
  induction hp with
  | refl => simp
  | tail _ hs ih =>
    obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hs
    rw [fired_step hij he hi hj hr]
    split_ifs <;> omega

theorem remF_step {p q : Config (2*m+1)} {i j : Fin (2*m+1)}
    (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → q k = p k) (x : ℤ) :
    remF m q x = remF m p x - if x = p i then 1 else 0 := by
  unfold remF
  rw [fired_step hij he hi hj hr]; ring

theorem remF_nonneg {p : Config (2*m+1)} (hp : Reach p) (x : ℤ) : 0 ≤ remF m p x := by
  induction hp generalizing x with
  | refl =>
    simp only [remF, fired_init, sub_zero]; exact target_nonneg _ _
  | @tail p q _ hs ih =>
    obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hs
    rw [remF_step hij he hi hj hr]
    by_cases h : x = p i
    · subst x; rw [if_pos rfl]
      have hcnt := cnt_ge_two hij he
      have hr1 := ih (p i-1); have hr2 := ih (p i+1)
      rw [cnt_remF (m:=m)] at hcnt
      split_ifs at hcnt <;> omega
    · rw [if_neg h,sub_zero]; exact ih _

theorem fired_le_target {p : Config (2*m+1)} (hp : Reach p) (x : ℤ) :
    fired p x ≤ target m x := sub_nonneg.mp (remF_nonneg hp x)

theorem remF_zero {p : Config (2*m+1)} (hp : Reach p) {x : ℤ}
    (hx : (m:ℤ) ≤ |x|) : remF m p x = 0 := by
  have h := remF_nonneg hp x
  have a := fired_nonneg hp x
  unfold remF at *
  rw [target_zero hx] at *
  omega

theorem cnt_pos (p : Config N) (i : Fin N) : 0 < cnt p (p i) := by
  have e : 0 < (univ.filter fun k => p k = p i).card := card_pos.mpr ⟨i,by simp⟩
  unfold cnt; omega

theorem support {p : Config (2*m+1)} (hp : Reach p) (i : Fin (2*m+1)) :
    |p i| ≤ (m:ℤ) := by
  by_contra! he
  have h := cnt_pos p i
  have a := remF_nonneg hp (p i-1)
  have b := remF_nonneg hp (p i+1)
  rw [cnt_remF (m:=m), remF_zero hp (le_of_lt he), if_neg (not_le_of_gt he)] at h
  omega

theorem stable_image {p : Config (2*m+1)} (hp : Reach p) (hi : Function.Injective p) :
    univ.image p = Icc (-(m:ℤ)) (m:ℤ) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr (abs_le.mp (support hp i))
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, Int.card_Icc]
    omega

theorem stable_cnt {p : Config (2*m+1)} (hp : Reach p) (hi : Function.Injective p)
    (x : ℤ) : cnt p x = (if |x| ≤ (m:ℤ) then 1 else 0) := by
  unfold cnt
  by_cases h : |x| ≤ (m:ℤ)
  · have hx : x ∈ univ.image p := by
      rw [stable_image hp hi]; exact mem_Icc.mpr (abs_le.mp h)
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hh : (univ.filter fun k => p k = p i) = {i} := by
      ext k; simp [hi.eq_iff]
    simp [hh,h]
  · have hh : (univ.filter fun k => p k = x) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i _ he
      exact h (he ▸ support hp i)
    simp [hh,h]

theorem stable_remF {p : Config (2*m+1)} (hp : Reach p) (hi : Function.Injective p)
    (x : ℤ) : remF m p x = 0 := by
  have lap (y : ℤ) : 2*remF m p y = remF m p (y-1) + remF m p (y+1) := by
    have a := stable_cnt hp hi y
    rw [cnt_remF (m:=m)] at a; omega
  have descent (k : ℕ) :
      remF m p ((m:ℤ)-k) = 0 ∧ remF m p ((m:ℤ)-k+1) = 0 := by
    induction k with
    | zero =>
      constructor <;> apply remF_zero hp <;> apply le_trans _ (le_abs_self _) <;> omega
    | succ k ih =>
      have he := lap ((m:ℤ)-k)
      rw [show (m:ℤ)-↑(k+1) = (m:ℤ)-k-1 by omega, sub_add_cancel]
      omega
  by_cases h : (m:ℤ) ≤ x
  · exact remF_zero hp (le_trans h (le_abs_self x))
  have hh := (descent ((m:ℤ)-x).toNat).1
  rwa [show (m:ℤ)-↑((m:ℤ)-x).toNat = x by omega] at hh

theorem stable_fired {p : Config (2*m+1)} (hp : Reach p) (hi : Function.Injective p)
    (x : ℤ) : fired p x = target m x :=
  (sub_eq_zero.mp (stable_remF hp hi x)).symm


def leftCount (p : Config N) (x : ℤ) : ℤ :=
  ((univ.filter fun i => p i ≤ x).card : ℤ)

theorem U_leftCount (p : Config N) (x : ℤ) :
    U p univ x - U p univ (x+1) + leftCount p x = (N:ℤ) := by
  unfold U leftCount
  rw [Finset.natCast_card_filter, ←sum_sub_distrib, ←sum_add_distrib]
  have h : (N:ℤ) = ∑ _ : Fin N, (1:ℤ) := by simp
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem target_slope {x : ℤ} (hx : |x| ≤ (m:ℤ)) :
    target m x - target m (x+1) = (m:ℤ)-x - (if x<0 then ((2*m+1:ℕ):ℤ) else 0) := by
  rw [target_eq, target_eq]
  by_cases h : x < 0
  · rw [abs_of_neg h, abs_of_nonpos (show x+1 ≤ 0 by omega),
      show (m:ℤ)- -(x+1) = (m:ℤ)- -x+1 by omega, if_pos h,
      tri_succ (by rw [abs_of_neg h] at hx; omega)]
    omega
  · have hx' : 0 ≤ x := by omega
    rw [abs_of_nonneg hx', abs_of_nonneg (show 0 ≤ x+1 by omega),
      show (m:ℤ)-(x+1) = (m:ℤ)-x-1 by omega, if_neg h,
      tri_sub (by rw [abs_of_nonneg hx'] at hx; omega)]
    omega

theorem leftCount_remF (p : Config (2*m+1)) {x : ℤ} (hx : |x| ≤ (m:ℤ)) :
    leftCount p x = (m:ℤ)+x+1 + remF m p x - remF m p (x+1) := by
  have h := U_leftCount p x
  have h1 := target_slope hx
  have d : max 0 (-x) - max 0 (-(x+1)) = if x<0 then 1 else 0 := by split_ifs <;> omega
  have d' := congrArg (fun k => ((2*m+1:ℕ):ℤ)*k) d
  unfold remF fired
  have c : ((2*m+1:ℕ):ℤ) = 2*(m:ℤ)+1 := by omega
  split_ifs at h1 d' <;> linarith

theorem cnt_inside (p : Config (2*m+1)) {x : ℤ} (hx : |x| ≤ (m:ℤ)) :
    cnt p x = 1 + 2*remF m p x - remF m p (x-1) - remF m p (x+1) := by
  rw [cnt_remF (m:=m),if_pos hx]

theorem position_firable {p : Config (2*m+1)} (hp : Reach p) {x : ℤ}
    (hc : 2 ≤ cnt p x) : 0 < remF m p x ∧ |x| < (m:ℤ) := by
  have a := remF_nonneg hp (x-1)
  have b := remF_nonneg hp (x+1)
  rw [cnt_remF (m:=m)] at hc
  have h : 0 < remF m p x := by split_ifs at hc <;> omega
  refine ⟨h, ?_⟩
  by_contra! he
  have := remF_zero hp he
  omega

theorem fires_source {p q : Config N} (hf : Fires p q) :
    ∃ x : ℤ, 2 ≤ cnt p x ∧ ∀ y, fired q y = fired p y + if y=x then 1 else 0 := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  exact ⟨p i,cnt_ge_two hij he, fired_step hij he hi hj hr⟩

theorem remF_source {p q : Config (2*m+1)} (hp : Reach p) (hf : Fires p q) :
    ∃ x : ℤ, |x| < (m:ℤ) ∧ 2 ≤ cnt p x ∧ 0 < remF m p x ∧
      ∀ y, remF m q y = remF m p y - if y=x then 1 else 0 := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have hc := cnt_ge_two hij he
  have h := position_firable hp hc
  exact ⟨p i,h.2,hc,h.1, remF_step hij he hi hj hr⟩

end A282901
end

/- Trace -/
section
/-! Finite budgets, projections to selected labels and sites, and stabilization. -/
open OMA.S_oeis_a282901 Finset
namespace A282901

variable {N m : ℕ}

noncomputable def budget (p : Config (2*m+1)) : ℕ :=
  (∑ x ∈ Icc (-(m:ℤ)) (m:ℤ), remF m p x).toNat

theorem budget_cast {p : Config (2*m+1)} (hp : Reach p) :
    (budget p : ℤ) = ∑ x ∈ Icc (-(m:ℤ)) (m:ℤ), remF m p x := by
  unfold budget
  exact Int.toNat_of_nonneg (sum_nonneg fun x _ => remF_nonneg hp x)

theorem budget_step {p q : Config (2*m+1)} (hp : Reach p) (hf : Fires p q) :
    budget q + 1 = budget p := by
  obtain ⟨x,hx,_,_,hs⟩ := remF_source hp hf
  have hq : Reach q := Relation.ReflTransGen.tail hp hf
  have hmem : x ∈ Icc (-(m:ℤ)) (m:ℤ) := mem_Icc.mpr (abs_le.mp hx.le)
  have h := budget_cast hq
  simp_rw [hs] at h
  rw [Finset.sum_sub_distrib, sum_ite_eq',if_pos hmem,←budget_cast hp] at h
  omega

theorem stable_budget {p : Config (2*m+1)} (hp : Reach p) (hi : Function.Injective p) :
    budget p = 0 := by
  simp [budget,stable_remF hp hi]

/-- Only selected chips at selected sites may be fired.
The chips that arrive outside D remain present, but cannot be fired there. -/
def SubsetFire (X : Finset (Fin N)) (D : Set ℤ) (p q : Config N) : Prop :=
  ∃ i ∈ X, ∃ j ∈ X, i < j ∧ p i ∈ D ∧ p i = p j ∧ q i = p i - 1 ∧ q j = p j + 1 ∧
    ∀ k : Fin N, k ≠ i → k ≠ j → q k = p k

theorem SubsetFire.fires {p q : Config N} {X : Finset (Fin N)} {D : Set ℤ}
    (h : SubsetFire X D p q) : Fires p q := by
  obtain ⟨i,_,j,_,hij,_,he,hi,hj,hr⟩ := h
  exact ⟨i,j,hij,he,hi,hj,hr⟩

theorem SubsetFire.reach {p q : Config N} {X : Finset (Fin N)} {D : Set ℤ}
    (h : SubsetFire X D p q) (hp : Reach p) : Reach q :=
  Relation.ReflTransGen.tail hp h.fires

theorem SubsetFire.outside {p q : Config N} {X : Finset (Fin N)} {D : Set ℤ}
    (h : SubsetFire X D p q) (k : Fin N) (hk : k ∉ X) : q k = p k := by
  obtain ⟨i,hi,j,hj,_,_,_,_,_,hr⟩ := h
  exact hr k (fun e => hk (e.symm ▸ hi)) (fun e => hk (e.symm ▸ hj))

def stepPair (p : Config N) (i j : Fin N) : Config N :=
  fun k => if k = i then p i - 1 else if k = j then p j + 1 else p k

theorem subset_stepPair {p : Config N} {X : Finset (Fin N)} {D : Set ℤ}
    {i j : Fin N} (hi : i ∈ X) (hj : j ∈ X)
    (hij : i < j) (he : p i = p j) (hd : p i ∈ D) :
    SubsetFire X D p (stepPair p i j) := by
  refine ⟨i,hi,j,hj,hij,hd,he,by simp [stepPair],by simp [stepPair,ne_of_gt hij],?_⟩
  intro k hki hkj
  simp [stepPair,hki,hkj]

theorem subsetFire_of_two (p : Config N) (X : Finset (Fin N)) (D : Set ℤ)
    {x : ℤ} (hd : x ∈ D) (he : 1 < (X.filter fun i => p i = x).card) :
    ∃ q, SubsetFire X D p q := by
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp he
  obtain ⟨hi,ei⟩ := mem_filter.mp hi
  obtain ⟨hj,ej⟩ := mem_filter.mp hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,subset_stepPair hi hj h (ei.trans ej.symm) (ei.symm ▸ hd)⟩
  · exact ⟨_,subset_stepPair hj hi h (ej.trans ei.symm) (ej.symm ▸ hd)⟩

theorem stabilize_subset {p : Config (2*m+1)} (hp : Reach p)
    (X : Finset (Fin (2*m+1))) (D : Set ℤ) :
    ∃ p', Reach p' ∧ Relation.ReflTransGen (SubsetFire X D) p p' ∧
      ∀ z ∈ D, (X.filter fun i => p' i = z).card ≤ 1 := by
  by_cases h : ∀ z ∈ D, (X.filter fun i => p i = z).card ≤ 1
  · exact ⟨p,hp,.refl,h⟩
  push Not at h
  obtain ⟨x,hx,h2⟩ := h
  obtain ⟨q,hs⟩ := subsetFire_of_two p X D hx h2
  obtain ⟨v,hv,ht,he⟩ := stabilize_subset (hs.reach hp) X D
  exact ⟨v,hv,Relation.ReflTransGen.head hs ht,he⟩
termination_by budget p
decreasing_by have h := budget_step hp hs.fires; omega

theorem SubsetFire.run {p q : Config N} {X : Finset (Fin N)} {D : Set ℤ}
    (h : Relation.ReflTransGen (SubsetFire X D) p q) : Relation.ReflTransGen Fires p q := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.fires

theorem stabilize {p : Config (2*m+1)} (hp : Reach p) :
    ∃ p', Reach p' ∧ Relation.ReflTransGen Fires p p' ∧ Function.Injective p' := by
  obtain ⟨q,hq,ht,he⟩ := stabilize_subset hp univ Set.univ
  refine ⟨q,hq,?_,?_⟩
  · exact SubsetFire.run ht
  · intro i j hij
    by_contra hne
    have h' : 1 < (univ.filter fun k => q k = q i).card :=
      one_lt_card.mpr ⟨i,by simp,j,by simp [hij],hne⟩
    exact (not_lt.mpr (he (q i) (Set.mem_univ _))) h'

end A282901
end

/- History -/
section
/-! Recover a finite indexed history from the official reflexive-transitive closure.
Values at indices past the end are not part of the history. -/

open OMA.S_oeis_a282901 Finset
namespace A282901

variable {N m : ℕ}

def FiresAt (p q : Config N) (x : ℤ) : Prop :=
  ∃ i j : Fin N, i < j ∧ p i = x ∧ p j = x ∧ q i = x - 1 ∧ q j = x + 1 ∧
    ∀ k : Fin N, k ≠ i → k ≠ j → q k = p k

theorem fires_iff_site {p q : Config N} : Fires p q ↔ ∃ x, FiresAt p q x := by
  constructor
  · rintro ⟨i,j,hij,he,hi,hj,hr⟩
    exact ⟨p i,i,j,hij,rfl,he.symm,hi,by rw [he]; exact hj,hr⟩
  · rintro ⟨_,i,j,hij,rfl,he,hi,hj,hr⟩
    exact ⟨i,j,hij,he.symm,hi,by rw [he]; exact hj,hr⟩

theorem FiresAt.fires {p q : Config N} {x : ℤ} (h : FiresAt p q x) : Fires p q :=
  fires_iff_site.mpr ⟨x,h⟩

theorem FiresAt.two {p q : Config N} {x : ℤ} (h : FiresAt p q x) : 2 ≤ cnt p x := by
  obtain ⟨i,j,hij,rfl,he,_⟩ := h
  exact cnt_ge_two hij he.symm

theorem FiresAt.odometer {p q : Config N} {x : ℤ} (h : FiresAt p q x) (y : ℤ) :
    fired q y = fired p y + if y = x then 1 else 0 := by
  obtain ⟨i,j,hij,rfl,he,hi,hj,hr⟩ := h
  exact fired_step hij he.symm hi (by rw [he]; exact hj) hr y

theorem FiresAt.rem {p q : Config (2*m+1)} {x : ℤ} (h : FiresAt p q x) (y : ℤ) :
    remF m q y = remF m p y - if y = x then 1 else 0 := by
  unfold remF
  rw [h.odometer y]; ring

theorem history_of_reach {a : Config N} (ha : Reach a) :
    ∃ (T : ℕ) (p : ℕ → Config N) (site : ℕ → ℤ),
      p 0 = (fun _ => 0) ∧ p T = a ∧ ∀ i, i < T → FiresAt (p i) (p (i+1)) (site i) := by
  induction ha with
  | refl => exact ⟨0,fun _ _ => 0,fun _ => 0,rfl,rfl,fun i hi => by omega⟩
  | @tail a b _ hf ih =>
    obtain ⟨T,p,s,h0,hT,hs⟩ := ih
    obtain ⟨x,hx⟩ := fires_iff_site.mp hf
    refine ⟨T+1,fun i => if i ≤ T then p i else b,fun i => if i < T then s i else x,
      by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases e : i = T
    · subst i; simpa [hT]
    · have h : i < T := by omega
      simp only [if_pos h.le, if_pos (show i+1 ≤ T by omega), if_pos h]
      exact hs i h

/-- The projected unlabelled schedule `site` and the physical positions just before each step. -/
structure Run (N : ℕ) where
  T : ℕ
  p : ℕ → Config N
  site : ℕ → ℤ
  start : p 0 = (fun _ => 0)
  move : ∀ i, i < T → FiresAt (p i) (p (i+1)) (site i)
  stable : Function.Injective (p T)

theorem run_of_stable {a : Config N} (ha : Reach a) (hi : Function.Injective a) :
    ∃ R : Run N, R.p R.T = a := by
  obtain ⟨T,p,s,h0,hT,hs⟩ := history_of_reach ha
  exact ⟨⟨T,p,s,h0,hs,hT.symm ▸ hi⟩, hT⟩

namespace Run

theorem segment (R : Run N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.T) :
    Relation.ReflTransGen Fires (R.p i) (R.p j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact (ih (by omega)).tail (R.move j hj).fires

theorem reach (R : Run N) {i : ℕ} (hi : i ≤ R.T) : Reach (R.p i) := by
  simpa only [R.start, Reach] using R.segment (Nat.zero_le _) hi

theorem count (R : Run N) {i : ℕ} (hi : i ≤ R.T) (x : ℤ) :
    fired (R.p i) x = (((range i).filter fun k => R.site k = x).card : ℤ) := by
  rw [natCast_card_filter]
  induction i with
  | zero => simp [R.start]
  | succ i ih =>
    rw [(R.move i hi).odometer,ih (by omega),sum_range_succ]
    simp [eq_comm]

theorem duration (R : Run (2*m+1)) {i : ℕ} (hi : i ≤ R.T) :
    budget (R.p i) + i = budget (m:=m) (fun _ => 0) := by
  induction i with
  | zero => simp [R.start]
  | succ i ih =>
    have h := budget_step (R.reach (i:=i) (by omega)) (R.move i hi).fires
    have := ih (by omega)
    omega

theorem length_eq (R : Run (2*m+1)) : R.T = budget (m:=m) (fun _ => 0) := by
  simpa [stable_budget (R.reach le_rfl) R.stable] using R.duration le_rfl

theorem site_count (R : Run (2*m+1)) (x : ℤ) :
    (((range R.T).filter fun k => R.site k = x).card : ℤ) = target m x := by
  rw [← R.count le_rfl,stable_fired (R.reach le_rfl) R.stable]

theorem antitone (R : Run (2*m+1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.T) (x : ℤ) :
    remF m (R.p j) x ≤ remF m (R.p i) x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := ih (by omega)
    rw [(R.move j hj).rem]; split_ifs <;> omega

def Event (R : Run (2*m+1)) (x H : ℤ) (i : ℕ) : Prop :=
  i < R.T ∧ R.site i = x ∧ remF m (R.p i) x = H

variable {R : Run (2*m+1)} {x y H K : ℤ} {i j : ℕ}

theorem Event.after (h : R.Event x H i) : remF m (R.p (i+1)) x = H-1 := by
  rw [(R.move i h.1).rem, h.2.1,h.2.2,if_pos rfl]

theorem Event.before_iff (h : R.Event x H i) (hj : j ≤ R.T) :
    j ≤ i ↔ H ≤ remF m (R.p j) x := by
  constructor
  · intro hji
    have := R.antitone hji h.1.le x
    rw [h.2.2] at this; exact this
  · intro hr
    by_contra! he
    have hv := R.antitone (show i+1 ≤ j by omega) hj x
    rw [h.after] at hv; omega

theorem Event.unique (hi : R.Event x H i) (hj : R.Event x H j) : i = j := by
  exact le_antisymm ((hj.before_iff hi.1.le).mpr hi.2.2.ge)
    ((hi.before_iff hj.1.le).mpr hj.2.2.ge)

theorem Event.ne (hi : R.Event x H i) (hj : R.Event y K j) (h : x ≠ y) : i ≠ j := by
  rintro rfl; exact h (hi.2.1.symm.trans hj.2.1)

theorem exists_event (R : Run (2*m+1)) (x H : ℤ) (hp : 0 < H) (hb : H ≤ target m x) :
    ∃ i, R.Event x H i := by
  have hex : ∃ i, remF m (R.p i) x < H :=
    ⟨R.T,by rw [stable_remF (R.reach le_rfl) R.stable]; exact hp⟩
  have hle : Nat.find hex ≤ R.T :=
    Nat.find_min' hex (by rw [stable_remF (R.reach le_rfl) R.stable]; exact hp)
  have hlt : remF m (R.p (Nat.find hex)) x < H := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex → H ≤ remF m (R.p i) x :=
    fun i hi => le_of_not_gt (Nat.find_min hex hi)
  cases e : Nat.find hex with
  | zero =>
    rw [e, R.start,remF,fired_init,sub_zero] at hlt; omega
  | succ i =>
    have hge := hmin i (by omega)
    have hi : i < R.T := by omega
    rw [e,(R.move i hi).rem] at hlt
    refine ⟨i,hi,?_⟩
    split_ifs at hlt with h
    · exact ⟨h.symm,by omega⟩
    · omega

theorem event_iff (R : Run (2*m+1)) (x H : ℤ) :
    (∃! i, R.Event x H i) ↔ 0 < H ∧ H ≤ target m x := by
  constructor
  · rintro ⟨i,hi,_⟩
    have hn := remF_nonneg (R.reach (i:=i+1) hi.1) x
    rw [hi.after] at hn
    have hp := fired_nonneg (R.reach hi.1.le) x
    have he := hi.2.2
    unfold remF at he
    omega
  · rintro ⟨hp,hb⟩
    obtain ⟨i,hi⟩ := R.exists_event x H hp hb
    exact ⟨i,hi,fun _ hj => hj.unique hi⟩

end Run

/-- Equivalent restatement, not an additional hypothesis. -/
theorem goal_iff_runs : Goal ↔ ∀ m : ℕ, ∀ R : Run (2*m+1), inversionCount (R.p R.T) ≤ m := by
  constructor
  · exact fun h m R => h m _ (R.reach le_rfl) R.stable
  · intro h m p hp hi
    obtain ⟨R,rfl⟩ := run_of_stable hp hi
    exact h m R

end A282901
end

/- Layers -/
section
/-! Geometry of truncated remaining odometers, with no rearrangement of the history. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {m : ℕ} {x y H : ℤ}

theorem height_nonneg (m : ℕ) (x : ℤ) : 0 ≤ height m x := le_max_left ..

theorem height_le_target (m : ℕ) (x : ℤ) : height m x ≤ target m x := by
  have h := tri_nonneg (height m x-1)
  rw [tri_sub (height_nonneg ..)] at h
  exact sub_nonneg.mp h

def Neighbor (x y : ℤ) : Prop := y = x-1 ∨ y = x+1

theorem Neighbor.symm (h : Neighbor x y) : Neighbor y x := by
  unfold Neighbor at *; omega

theorem Neighbor.ne (h : Neighbor x y) : y ≠ x := by
  unfold Neighbor at *; omega

theorem height_neighbor (m : ℕ) (h : Neighbor x y) : height m y ≤ height m x + 1 := by
  have : |x| ≤ |y|+1 := by
    apply abs_le.mpr
    have a := abs_le.mp (le_refl |y|)
    unfold Neighbor at h; omega
  unfold height; omega

def clip (m : ℕ) (p : Config (2*m+1)) (x : ℤ) : ℤ :=
  min (remF m p x) (height m x)

def Smooth (m : ℕ) (p : Config (2*m+1)) : Prop :=
  ∀ x y, Neighbor x y → clip m p y ≤ clip m p x + 1

@[simp] theorem clip_init (m : ℕ) (x : ℤ) :
    clip m (fun _ => 0) x = height m x := by
  simp only [clip,remF,fired_init,sub_zero,min_eq_right (height_le_target m x)]

theorem clip_nonneg {p : Config (2*m+1)} (hp : Reach p) (x : ℤ) : 0 ≤ clip m p x :=
  le_min (remF_nonneg hp x) (height_nonneg m x)

theorem inner_neighbors_aux {p : Config (2*m+1)} (h : Smooth m p)
    (hc : 2 ≤ cnt p x) (hI : remF m p x ≤ height m x) :
    remF m p x - 1 ≤ remF m p (x-1) ∧ remF m p (x-1) ≤ remF m p x ∧
    remF m p x - 1 ≤ remF m p (x+1) ∧ remF m p (x+1) ≤ remF m p x ∧
    (remF m p (x-1) = remF m p x-1 ∨ remF m p (x+1) = remF m p x-1) := by
  have l := h (x-1) x (Or.inr (by omega))
  have r := h (x+1) x (Or.inl (by omega))
  unfold clip at *
  rw [cnt_remF (m:=m)] at hc
  split_ifs at hc <;> omega

theorem Smooth.next {p q : Config (2*m+1)} (h : Smooth m p) (hf : Fires p q) :
    Smooth m q := by
  obtain ⟨z,hs⟩ := fires_iff_site.mp hf
  intro x y hy
  have hxy := h x y hy
  by_cases hz : x = z
  · subst z
    unfold clip at *
    rw [hs.rem,hs.rem,if_neg hy.ne,if_pos rfl]
    by_cases hi : remF m p x ≤ height m x
    · have h' := inner_neighbors_aux h hs.two hi
      rcases hy with rfl|rfl <;> omega
    · omega
  · unfold clip at *
    rw [hs.rem,hs.rem,if_neg hz]
    split_ifs <;> omega

theorem smooth {p : Config (2*m+1)} (hp : Reach p) : Smooth m p := by
  induction hp with
  | refl =>
    intro x y h
    simpa only [clip_init] using height_neighbor m h
  | tail _ hs ih => exact ih.next hs

theorem clip_dist {p : Config (2*m+1)} (hp : Reach p) (x y : ℤ) :
    clip m p x ≤ clip m p y + |y-x| := by
  have h := smooth hp
  obtain h'|h' := le_total x y
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    have hh (k : ℕ) : clip m p x ≤ clip m p (x+k) + k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have ht := h (x+↑(k+1)) (x+k) (Or.inl (by omega))
        omega
    have a := hh (y-x).toNat
    rwa [show x+↑(y-x).toNat = y by omega,Int.toNat_of_nonneg (by omega)] at a
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    have hh (k : ℕ) : clip m p x ≤ clip m p (x-k) + k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have ht := h (x-↑(k+1)) (x-k) (Or.inr (by omega))
        omega
    have a := hh (x-y).toNat
    rw [show x-↑(x-y).toNat = y by omega] at a
    omega

/-- No station strictly farther out has fired inside if this station has not.
This follows directly from the Lipschitz bound, without reordering events. -/
theorem outer_fresh {p : Config (2*m+1)} (hp : Reach p)
    (hf : height m x ≤ remF m p x) (hy : |y| = |x| + |y-x|) :
    height m y ≤ remF m p y := by
  have hd := clip_dist hp x y
  have h := remF_nonneg hp y
  unfold clip height at *
  omega

theorem outer_fresh_right {p : Config (2*m+1)} (hp : Reach p)
    (hx : 0 ≤ x) (hf : height m x ≤ remF m p x) (hy : x ≤ y) :
    height m y ≤ remF m p y := by
  apply outer_fresh hp hf
  rw [abs_of_nonneg hx, abs_of_nonneg (show 0 ≤ y by omega),
      abs_of_nonneg (show 0 ≤ y-x by omega)]; omega

theorem outer_fresh_left {p : Config (2*m+1)} (hp : Reach p)
    (hx : x ≤ 0) (hf : height m x ≤ remF m p x) (hy : y ≤ x) :
    height m y ≤ remF m p y := by
  apply outer_fresh hp hf
  rw [abs_of_nonpos hx, abs_of_nonpos (show y ≤ 0 by omega),
      abs_of_nonpos (show y-x ≤ 0 by omega)]; omega

def OnLayer (m : ℕ) (H x : ℤ) : Prop := 0 < H ∧ H ≤ height m x

theorem onLayer_iff : OnLayer m H x ↔ 0 < H ∧ |x| ≤ (m:ℤ)-H := by
  unfold OnLayer height; omega

/-- A non-old firing is either a two-chip comparison or a three-chip peak. -/
theorem inner_shape {p : Config (2*m+1)} (hp : Reach p) (hc : 2 ≤ cnt p x)
    (hl : OnLayer m H x) (he : remF m p x = H) :
    (remF m p (x-1) = H-1 ∧ remF m p (x+1) = H ∧ cnt p x = 2) ∨
    (remF m p (x-1) = H ∧ remF m p (x+1) = H-1 ∧ cnt p x = 2) ∨
    (remF m p (x-1) = H-1 ∧ remF m p (x+1) = H-1 ∧ cnt p x = 3) := by
  have h := inner_neighbors_aux (smooth hp) hc (he.symm ▸ hl.2)
  have hh := cnt_inside p (position_firable hp hc).2.le
  omega

theorem onLayer_bounds : OnLayer m H x ↔ 0 < H ∧ H-m ≤ x ∧ x ≤ (m:ℤ)-H := by
  rw [onLayer_iff,abs_le]; omega

private theorem uphill {a b p : ℤ} (T : ℤ → ℕ) (hmax : ∀ x, a ≤ x → x ≤ b → T x ≤ T p)
    (hne : ∀ x, a ≤ x → x < b → T x ≠ T (x+1))
    (hnv : ∀ x, a < x → x < b → T (x-1) < T x ∨ T (x+1) < T x)
    (hp : p ≤ b) {z : ℤ} (ha : a ≤ z) (hz : z < p) : T z < T (z+1) := by
  by_contra! h
  have h0 := hne z ha (by omega)
  have h' (k : ℤ) (hk : z+1 ≤ k) (hkp : k ≤ p) : T k < T (k-1) ∧ T k < T z := by
    induction k, hk using Int.leInduction with
    | base => rw [add_sub_cancel_right]; omega
    | succ k hk ih =>
      have h1 := ih (by omega)
      have h2 := hnv k (by omega) (by omega)
      rw [add_sub_cancel_right]; omega
  exact (not_le.mpr (h' p hz le_rfl).2) (hmax z ha (by omega))

namespace Run

variable {R : Run (2*m+1)} {i j : ℕ}

theorem Event.shape (hi : R.Event x H i) (hl : OnLayer m H x) :
    (remF m (R.p i) (x-1) = H-1 ∧ remF m (R.p i) (x+1) = H ∧ cnt (R.p i) x = 2) ∨
    (remF m (R.p i) (x-1) = H ∧ remF m (R.p i) (x+1) = H-1 ∧ cnt (R.p i) x = 2) ∨
    (remF m (R.p i) (x-1) = H-1 ∧ remF m (R.p i) (x+1) = H-1 ∧ cnt (R.p i) x = 3) := by
  have hc := (R.move i hi.1).two
  rw [hi.2.1] at hc
  exact inner_shape (R.reach hi.1.le) hc hl hi.2.2

noncomputable def time (R : Run (2*m+1)) (H x : ℤ) : ℕ := by
  classical
  exact if hl : 0 < H ∧ H ≤ target m x then
    Classical.choose (R.exists_event x H hl.1 hl.2) else 0

theorem time_full (R : Run (2*m+1)) (hl : 0 < H ∧ H ≤ target m x) :
    R.Event x H (R.time H x) := by
  classical
  rw [time,dif_pos hl]
  exact Classical.choose_spec _

theorem time_event (R : Run (2*m+1)) (hl : OnLayer m H x) :
    R.Event x H (R.time H x) := R.time_full ⟨hl.1,hl.2.trans (height_le_target ..)⟩

theorem time_ne (R : Run (2*m+1)) (hx : OnLayer m H x) (hy : OnLayer m H y)
    (hne : x ≠ y) : R.time H x ≠ R.time H y := (R.time_event hx).ne (R.time_event hy) hne

theorem time_valley (R : Run (2*m+1)) (hH : 0 < H) (ha : H-m < x) (hb : x < (m:ℤ)-H) :
    R.time H (x-1) < R.time H x ∨ R.time H (x+1) < R.time H x := by
  have h := R.time_event (x:=x) (H:=H) (onLayer_bounds.mpr (by omega))
  have h1 := (R.time_event (x:=x-1) (H:=H) (onLayer_bounds.mpr (by omega))).before_iff h.1.le
  have h2 := (R.time_event (x:=x+1) (H:=H) (onLayer_bounds.mpr (by omega))).before_iff h.1.le
  have h3 := h.shape (onLayer_bounds.mpr (by omega))
  omega

/-- The last firing of a nonempty layer is its unique turning point. -/
theorem layer_peak (R : Run (2*m+1)) (hH : 0 < H) (hm : H ≤ (m:ℤ)) :
    ∃ p, OnLayer m H p ∧ (∀ x, OnLayer m H x → R.time H x ≤ R.time H p) ∧
      (∀ x, H-m ≤ x → x < p → R.time H x < R.time H (x+1)) ∧
      (∀ x, p < x → x ≤ (m:ℤ)-H → R.time H x < R.time H (x-1)) := by
  have hn : (Icc (H-m) ((m:ℤ)-H)).Nonempty := ⟨0,mem_Icc.mpr (by omega)⟩
  obtain ⟨p,hp,he⟩ := exists_max_image _ (R.time H) hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp hp
  have hbnd (x) (hx : H-m ≤ x) (hy : x ≤ (m:ℤ)-H) := he x (mem_Icc.mpr ⟨hx,hy⟩)
  have hne (x) (hx : H-m ≤ x) (hy : x < (m:ℤ)-H) : R.time H x ≠ R.time H (x+1) :=
    R.time_ne (onLayer_bounds.mpr (by omega)) (onLayer_bounds.mpr (by omega)) (by omega)
  refine ⟨p,onLayer_bounds.mpr (by omega),?_,?_,?_⟩
  · intro x hx
    rw [onLayer_bounds] at hx; exact hbnd _ hx.2.1 hx.2.2
  · intro z hz hzp
    exact uphill (R.time H) hbnd hne (fun _ ha hb => R.time_valley hH ha hb) hb hz hzp
  · intro z hz hzb
    have rev := uphill (a:=H-m) (b:=(m:ℤ)-H) (p:= -p) (z:= -z)
      (fun j => R.time H (-j)) (by
        intro j hj hk; rw [neg_neg]; exact hbnd _ (by omega) (by omega))
      (by
        intro j hj hk; rw [show -(j+1) = -j-1 by omega]
        exact R.time_ne (onLayer_bounds.mpr (by omega)) (onLayer_bounds.mpr (by omega)) (by omega))
      (by
        intro j hj hk
        rw [show -(j-1) = -j+1 by omega,show -(j+1) = -j-1 by omega]
        exact Or.symm (R.time_valley hH (by omega) (by omega)))
      (by omega) (by omega) (by omega)
    rwa [neg_neg,show -(-z+1) = z-1 by omega] at rev

/-- The peak point is defined only for 1 ≤ H ≤ m. -/
structure Turning (R : Run (2*m+1)) (H z : ℤ) : Prop where
  layer : OnLayer m H z
  last : ∀ x, OnLayer m H x → R.time H x ≤ R.time H z
  left : ∀ x, H-m ≤ x → x < z → R.time H x < R.time H (x+1)
  right : ∀ x, z < x → x ≤ (m:ℤ)-H → R.time H x < R.time H (x-1)

theorem turning_exists (R : Run (2*m+1)) (hH : 0 < H) (hm : H ≤ (m:ℤ)) :
    ∃! z, R.Turning H z := by
  obtain ⟨p,hp,he,hl,hr⟩ := R.layer_peak hH hm
  refine ⟨p,⟨hp,he,hl,hr⟩,?_⟩
  intro z hz
  by_contra h
  exact R.time_ne hz.layer hp h (le_antisymm (he z hz.layer) (hz.last p hp))

variable {z : ℤ}

theorem Turning.left_shape (hz : R.Turning H z) (hx : OnLayer m H x) (h : x < z) :
    remF m (R.p (R.time H x)) (x-1) = H-1 ∧
    remF m (R.p (R.time H x)) (x+1) = H ∧ cnt (R.p (R.time H x)) x = 2 := by
  have e := R.time_event hx
  have hs := e.shape hx
  have hb := onLayer_bounds.mp hz.layer
  have ha := onLayer_bounds.mp hx
  have h' := R.time_event (x:=x+1) (H:=H) (onLayer_bounds.mpr (by omega))
  have hr := (h'.before_iff e.1.le).mp (hz.left _ ha.2.1 h).le
  omega

theorem Turning.right_shape (hz : R.Turning H z) (hx : OnLayer m H x) (h : z < x) :
    remF m (R.p (R.time H x)) (x-1) = H ∧
    remF m (R.p (R.time H x)) (x+1) = H-1 ∧ cnt (R.p (R.time H x)) x = 2 := by
  have e := R.time_event hx
  have hs := e.shape hx
  have hb := onLayer_bounds.mp hz.layer
  have ha := onLayer_bounds.mp hx
  have h' := R.time_event (x:=x-1) (H:=H) (onLayer_bounds.mpr (by omega))
  have hr := (h'.before_iff e.1.le).mp (hz.right _ h ha.2.2).le
  omega

theorem Turning.outside (hz : R.Turning H z) (h : Neighbor z y)
    (he : remF m (R.p (R.time H z)) y = H) : ¬ OnLayer m H y := by
  intro hy
  have ha := R.time_event hz.layer
  have hb := R.time_event hy
  exact R.time_ne hy hz.layer h.ne <| le_antisymm (hz.last _ hy)
    ((hb.before_iff ha.1.le).mpr he.ge)

/-- Either a triple, or a missing peak at the left/right endpoint.
In particular a missing peak is impossible at height one. -/
theorem Turning.shape (hz : R.Turning H z) :
    (remF m (R.p (R.time H z)) (z-1) = H-1 ∧ remF m (R.p (R.time H z)) (z+1) = H-1 ∧
      cnt (R.p (R.time H z)) z = 3) ∨
    (1 < H ∧ z = (m:ℤ)-H ∧ remF m (R.p (R.time H z)) (z-1) = H-1 ∧
      remF m (R.p (R.time H z)) (z+1) = H ∧ cnt (R.p (R.time H z)) z = 2) ∨
    (1 < H ∧ z = H-m ∧ remF m (R.p (R.time H z)) (z-1) = H ∧
      remF m (R.p (R.time H z)) (z+1) = H-1 ∧ cnt (R.p (R.time H z)) z = 2) := by
  have hb := onLayer_bounds.mp hz.layer
  have e := R.time_event hz.layer
  rcases e.shape hz.layer with a|a|a
  · have h := hz.outside (Or.inr rfl) a.2.1
    rw [onLayer_bounds] at h
    refine Or.inr <| Or.inl ⟨?_,by omega,a⟩
    by_contra! he
    have h' := remF_zero (R.reach e.1.le) (x:=z+1) (le_trans (by omega) (le_abs_self _))
    omega
  · have h := hz.outside (Or.inl rfl) a.1
    rw [onLayer_bounds] at h
    refine Or.inr <| Or.inr ⟨?_,by omega,a⟩
    by_contra! he
    have h' := remF_zero (R.reach e.1.le) (x:=z-1) (le_trans (by omega) (neg_le_abs _))
    omega
  · exact Or.inl a

theorem Turning.last_layer (hz : R.Turning 1 z) :
    cnt (R.p (R.time 1 z)) z = 3 := by
  have := hz.shape; omega

end Run
end A282901
end

/- Virtual -/
section
/-! A legal continuation completing only old firings on one open half-line.
The continuation need not be the actual future of the history under study. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {N m : ℕ} {x y z : ℤ} {p q : Config (2*m+1)}

theorem can_fire {a : Config N} (hc : 2 ≤ cnt a x) : ∃ b, FiresAt a b x := by
  unfold cnt at hc
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp
    (show 1 < (univ.filter fun k => a k = x).card by omega)
  have ei := (mem_filter.mp hi).2
  have ej := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨stepPair a i j,i,j,h,ei,ej,by simp [stepPair,ei],by simp [stepPair,ej,hne.symm],
      fun k hki hkj => by simp [stepPair,hki,hkj]⟩
  · exact ⟨stepPair a j i,j,i,h,ej,ei,by simp [stepPair,ej],by simp [stepPair,ei,hne],
      fun k hkj hki => by simp [stepPair,hki,hkj]⟩

/-- The excess can be negative at a site already involved in an inner event. -/
def oldRem (p : Config (2*m+1)) (x : ℤ) := remF m p x - height m x

theorem oldRem_zero (hp : Reach p) (hx : (m:ℤ) ≤ x) : oldRem p x = 0 := by
  have he := le_trans hx (le_abs_self x)
  simp [oldRem, remF_zero hp he, height, max_eq_left (show (m:ℤ) - |x| ≤ 0 by omega)]

theorem oldRem_cnt (p : Config (2*m+1)) (hx : 0 < x) (hm : x < (m:ℤ)) :
    cnt p x = 1 + 2*oldRem p x - oldRem p (x-1) - oldRem p (x+1) := by
  rw [cnt_inside _ (by rw [abs_of_pos hx]; exact hm.le)]
  unfold oldRem height
  rw [abs_of_pos hx,abs_of_nonneg (show 0 ≤ x-1 by omega),abs_of_pos (show 0 < x+1 by omega)]
  omega

def OldRight (x : ℤ) (p q : Config (2*m+1)) : Prop :=
  ∃ z, x < z ∧ 0 < oldRem p z ∧ FiresAt p q z

theorem OldRight.fires (h : OldRight x p q) : Fires p q := by
  obtain ⟨_,_,_,hs⟩ := h
  exact hs.fires

theorem OldRight.unchanged (h : OldRight x p q) (hy : y ≤ x) :
    remF m q y = remF m p y := by
  obtain ⟨z,hz,_,hf⟩ := h
  rw [hf.rem,if_neg (show y ≠ z by omega),sub_zero]

theorem oldRight_ready (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x)
    (hc : ¬ ∀ z, x ≤ z → remF m p z = height m z) : ∃ q, OldRight x p q := by
  have hn (z) (hz : x ≤ z) : 0 ≤ oldRem p z :=
    sub_nonneg.mpr (outer_fresh_right hp hx he.ge hz)
  by_contra! h
  have h1 (z) (hz : x ≤ z) : oldRem p z ≤ oldRem p (z+1) := by
    induction z, hz using Int.leInduction with
    | base =>
      have h0 : oldRem p x = 0 := sub_eq_zero.mpr he
      rw [h0]; exact hn _ (by omega)
    | succ z hz ih =>
      by_contra! hneg
      have hp' := hn (z+1+1) (by omega)
      have hm : z+1 < (m:ℤ) := by
        by_contra! he'
        have := oldRem_zero hp he'; omega
      have eq := oldRem_cnt p (x:=z+1) (by omega) hm
      rw [add_sub_cancel_right] at eq
      obtain ⟨q,hq⟩ := can_fire (a:=p) (x:=z+1) (by omega)
      exact h q ⟨z+1,by omega,by omega,hq⟩
  apply hc
  intro z hz
  have hh (k : ℤ) (hk : z ≤ k) : oldRem p z ≤ oldRem p k := by
    induction k, hk using Int.leInduction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (h1 _ (by omega))
  have a := hh (max z m) (le_max_left ..)
  rw [oldRem_zero hp (le_max_right ..)] at a
  exact sub_eq_zero.mp (le_antisymm a (hn z hz))

theorem complete_right {p : Config (2*m+1)} (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (OldRight x) p q ∧
      ∀ z, x ≤ z → remF m q z = height m z := by
  by_cases h : ∀ z, x ≤ z → remF m p z = height m z
  · exact ⟨p,hp,.refl,h⟩
  obtain ⟨u,hu⟩ := oldRight_ready hp hx he h
  have hu' : Reach u := Relation.ReflTransGen.tail hp hu.fires
  obtain ⟨q,hq,hr,hc⟩ := complete_right hu' hx ((hu.unchanged le_rfl).trans he)
  exact ⟨q,hq,Relation.ReflTransGen.head hu hr,hc⟩
termination_by budget p
decreasing_by have := budget_step hp hu.fires; omega

theorem OldRight.reachable (h : Relation.ReflTransGen (OldRight x) p q) :
    Relation.ReflTransGen Fires p q := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.fires

theorem OldRight.eq_of_le (h : Relation.ReflTransGen (OldRight x) p q) (hy : y ≤ x) :
    remF m q y = remF m p y := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (hs.unchanged hy).trans ih

theorem OldRight.fixed (h : Relation.ReflTransGen (OldRight x) p q)
    {i : Fin (2*m+1)} (hi : p i ≤ x) : q i = p i := by
  induction h with
  | refl => rfl
  | @tail a b _ hs ih =>
    obtain ⟨z,hz,_,u,v,_,hu,hv,_,_,hr⟩ := hs
    exact (hr i (by rintro rfl; omega) (by rintro rfl; omega)).trans ih

theorem OldRight.separates (h : Relation.ReflTransGen (OldRight x) p q)
    (he : remF m p (x+1) = height m (x+1)) :
    remF m q (x+1) = height m (x+1) ∧ (∀ i, x < q i ↔ x < p i) := by
  induction h with
  | refl => exact ⟨he,fun _ => Iff.rfl⟩
  | @tail a b _ hs ih =>
    obtain ⟨z,hz,ho,hf⟩ := hs
    unfold oldRem at ho
    have hd : x+1 ≠ z := by rintro rfl; have := ih.1; omega
    constructor
    · rw [hf.rem,if_neg hd,sub_zero]; exact ih.1
    · intro i
      rw [← ih.2]
      obtain ⟨u,v,_,hu,hv,hl,hr,hrest⟩ := hf
      by_cases hi : i = u
      · subst i; omega
      by_cases hj : i = v
      · subst i; omega
      rw [hrest i hi hj]

theorem old_of_right (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x)
    (hz : x < z) (hf : FiresAt p q z) : OldRight x p q := by
  have hq : Reach q := Relation.ReflTransGen.tail hp hf.fires
  have ha : remF m q x = height m x := by
    rw [hf.rem,if_neg (ne_of_lt hz),sub_zero,he]
  have hh := outer_fresh_right hq hx ha.ge hz.le
  rw [hf.rem,if_pos rfl] at hh
  exact ⟨z,hz,by unfold oldRem; omega,hf⟩

/-- At an ordinary entrance the right-hand chips can be fired internally
in any order without a chip ever entering x. -/
theorem subset_right (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x)
    (he' : remF m p (x+1) = height m (x+1)) {X : Finset (Fin (2*m+1))} {D : Set ℤ}
    (hr : ∀ i ∈ X, x < p i)
    (ht : Relation.ReflTransGen (SubsetFire X D) p q) :
    Relation.ReflTransGen (OldRight x) p q ∧ (∀ i, x < q i ↔ x < p i) := by
  induction ht with
  | refl => exact ⟨.refl,fun _ => Iff.rfl⟩
  | @tail a b _ hs ih =>
    have ha : Reach a := Relation.ReflTransGen.trans hp (OldRight.reachable ih.1)
    have heq := (OldRight.eq_of_le ih.1 le_rfl).trans he
    obtain ⟨u,hu,v,_,huv,_,hev,hl,hv,hrest⟩ := hs
    have hf : FiresAt a b (a u) :=
      ⟨u,v,huv,rfl,hev.symm,hl,by rw [hev]; exact hv,hrest⟩
    have hstep := old_of_right ha hx heq ((ih.2 u).mpr (hr u hu)) hf
    have hall := ih.1.tail hstep
    exact ⟨hall,(OldRight.separates hall he').2⟩

theorem complete_right_count (hp : Reach p) (hx : 0 ≤ x) (hx' : x < (m:ℤ))
    (he : ∀ z, x ≤ z → remF m p z = height m z) (hy : x < y) :
    cnt p y = if y < (m:ℤ) then 1 else 0 := by
  by_cases hm : y < (m:ℤ)
  · rw [if_pos hm,oldRem_cnt _ (by omega) hm]
    unfold oldRem
    rw [he _ (by omega),he _ (by omega),he _ (by omega)]
    omega
  by_cases hy' : y = (m:ℤ)
  · subst y
    rw [if_neg hm,cnt_inside _ (by rw [abs_of_nonneg (by omega)]),
      he _ (by omega),he _ (by omega),he _ (by omega)]
    unfold height
    rw [abs_of_nonneg (show 0 ≤ (m:ℤ) by omega),
        abs_of_nonneg (show 0 ≤ (m:ℤ)-1 by omega),
        abs_of_nonneg (show 0 ≤ (m:ℤ)+1 by omega)]
    omega
  have hh : ¬ |y| ≤ (m:ℤ) := by have := le_abs_self y; omega
  rw [if_neg hm,cnt_remF (m:=m),if_neg hh,remF_zero hp (by omega),
      remF_zero hp (le_trans (by omega) (le_abs_self _)),
      remF_zero hp (le_trans (by omega) (le_abs_self _))]
  omega

theorem complete_right_double (hx : 0 < x) (hx' : x < (m:ℤ))
    (he : ∀ z, x ≤ z → remF m p z = height m z)
    (hl : remF m p (x-1) = height m x) : cnt p x = 2 := by
  rw [cnt_inside _ (by rw [abs_of_pos hx]; omega),
    he _ (by omega),hl,he _ (by omega)]
  unfold height; rw [abs_of_pos hx,abs_of_pos (show 0 < x+1 by omega)]; omega

end A282901
end

/- Entrance -/
section
/-! Time-ordered interface at an outer entrance. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {N m : ℕ} {p q : Config (2*m+1)} {x y H : ℤ}

/-- Number of selected chips weakly to the left of a physical cut. -/
def below (a : Config N) (X : Finset (Fin N)) (x : ℤ) : ℤ :=
  ((X.filter fun i => a i ≤ x).card : ℤ)

theorem below_step {a b : Config N} {i j : Fin N}
    (hij : i < j) (he : a i = a j)
    (hi : b i = a i - 1) (hj : b j = a j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → b k = a k)
    (X : Finset (Fin N)) (x : ℤ) :
    below b X x = below a X x + (if a i = x+1 ∧ i ∈ X then 1 else 0)
                                - (if a i = x ∧ j ∈ X then 1 else 0) := by
  have hc := sum_change hij hr X (fun z => if z ≤ x then 1 else 0)
  simp only [hi,hj,←he] at hc
  unfold below
  rw [natCast_card_filter,natCast_card_filter]
  by_cases h : i ∈ X <;> by_cases h' : j ∈ X <;>
    simp only [h,h',and_true,and_false,if_true,if_false] at hc ⊢ <;>
    (try split_ifs at hc ⊢) <;> omega

theorem restricted_right {X : Finset (Fin (2*m+1))}
    (ht : Relation.ReflTransGen (SubsetFire X (Set.Ioi x)) p q) :
    remF m q x = remF m p x ∧
    below q X x + remF m q (x+1) = below p X x + remF m p (x+1) := by
  induction ht with
  | refl => exact ⟨rfl,rfl⟩
  | @tail a b _ hs ih =>
    obtain ⟨i,hi,j,hj,hij,hx,he,hl,hr,hrest⟩ := hs
    change x < a i at hx
    have hb := below_step hij he hl hr hrest X x
    have hh := remF_step hij he hl hr hrest
    simp only [hi,hj,and_true,if_neg (ne_of_gt hx)] at hb
    rw [hh x,if_neg (ne_of_lt hx),hh (x+1),hb]
    split_ifs <;> omega

theorem subset_right_stable (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x)
    (hb : remF m p (x+1) ≤ height m (x+1)+1)
    {X : Finset (Fin (2*m+1))} (hr : ∀ i ∈ X, x < p i) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (SubsetFire X (Set.Ioi x)) p q ∧
      (∀ z, (X.filter fun i => q i = z).card ≤ 1) ∧ below q X x ≤ 1 := by
  obtain ⟨q,hq,ht,hf⟩ := stabilize_subset hp X (Set.Ioi x)
  have ha := restricted_right ht
  have hc := outer_fresh_right hq hx (ha.1.trans he).ge (show x ≤ x+1 by omega)
  have hd : below p X x = 0 := by
    have h' : (X.filter fun i => p i ≤ x) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi => not_le.mpr (hr i hi))
    simp [below,h']
  have ht' : below q X x ≤ 1 := by omega
  refine ⟨q,hq,ht,?_,ht'⟩
  intro z
  by_cases hz : x < z
  · exact hf z hz
  have hh : (X.filter fun i => q i = z) ⊆ X.filter fun i => q i ≤ x := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by omega⟩
  have := card_le_card hh
  unfold below at ht'; omega

namespace Run

variable {R : Run (2*m+1)} {i j k : ℕ}

noncomputable def enter (R : Run (2*m+1)) (x : ℤ) : ℕ := R.time (height m x) x

/-- Only used in the missing-right branch. -/
noncomputable def outlet (R : Run (2*m+1)) (x : ℤ) : ℕ := R.time (height m x) (x+1)

theorem entry (R : Run (2*m+1)) (hx : |x| < (m:ℤ)) :
    R.Event x (height m x) (R.enter x) :=
  R.time_event ⟨by unfold height; omega,le_rfl⟩

theorem entry_right (R : Run (2*m+1)) (hx : 0 ≤ x) (hm : x < (m:ℤ)) :
    R.Event x (height m x) (R.enter x) :=
  R.entry (by rw [abs_of_nonneg hx]; exact hm)

theorem right_at_entry (R : Run (2*m+1)) (hx : 0 ≤ x) (hm : x < (m:ℤ)) :
    remF m (R.p (R.enter x)) (x+1) = height m (x+1) ∨
    remF m (R.p (R.enter x)) (x+1) = height m x := by
  have e := R.entry_right hx hm
  have hh : height m (x+1) = height m x-1 := by
    unfold height
    rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)]; omega
  have sh := e.shape ⟨by unfold height; rw [abs_of_nonneg hx]; omega, le_rfl⟩
  omega

theorem enter_lt (R : Run (2*m+1)) (hx : 0 ≤ x) (hxy : x < y) (hm : y < (m:ℤ)) :
    R.enter x < R.enter y := by
  have e := R.entry_right hx (show x < (m:ℤ) by omega)
  have e' := R.entry_right (show 0 ≤ y by omega) hm
  have hf := outer_fresh_right (R.reach e.1.le) hx e.2.2.ge hxy.le
  exact lt_of_le_of_ne ((e'.before_iff e.1.le).mpr hf) (e.ne e' (ne_of_lt hxy))

theorem fixed_site (R : Run (2*m+1)) (hik : i ≤ k) (hkj : k < j) (hj : j ≤ R.T)
    (he : remF m (R.p i) x = remF m (R.p j) x) : R.site k ≠ x := by
  rintro h
  have a := R.antitone hik (by omega) x
  have b := R.antitone (i:=k+1) hkj hj x
  rw [(R.move _ (by omega)).rem, h,if_pos rfl] at b
  omega

theorem event_time (he : R.Event x H i) : R.time H x = i := by
  have h := (R.event_iff x H).mp ⟨i,he,fun _ hj => hj.unique he⟩
  exact (R.time_full h).unique he

structure Regular (R : Run (2*m+1)) (x : ℤ) : Prop where
  entry : R.Event x (height m x) (R.enter x)
  value : remF m (R.p (R.enter x)) (x+1) = height m (x+1)
  ordered : R.enter x < R.enter (x+1)
  quiet : ∀ k, R.enter x ≤ k → k < R.enter (x+1) → R.site k ≠ x+1

structure Missing (R : Run (2*m+1)) (x : ℤ) : Prop where
  entry : R.Event x (height m x) (R.enter x)
  value : remF m (R.p (R.enter x)) (x+1) = height m x
  back : R.Event (x+1) (height m x) (R.outlet x)
  first : R.enter x < R.outlet x
  last : R.outlet x < R.enter (x+1)
  quiet : ∀ k, R.enter x < k → k ≤ R.outlet x → R.site k ≠ x
  unique : ∀ k, R.enter x ≤ k → k < R.enter (x+1) → R.site k = x+1 → k = R.outlet x
  old_left : remF m (R.p (R.outlet x+1)) x = height m (x+1)
  old_right : remF m (R.p (R.outlet x+1)) (x+1) = height m (x+1)

theorem enter_cases (R : Run (2*m+1)) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) :
    R.Regular x ∨ R.Missing x := by
  have he := R.entry_right hx (show x < (m:ℤ) by omega)
  have hn := R.entry_right (show 0 ≤ x+1 by omega) hm
  have hd : height m (x+1) = height m x-1 := by
    unfold height
    rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)]
    omega
  rcases R.right_at_entry hx (show x < (m:ℤ) by omega) with h|h
  · exact Or.inl ⟨he,h,R.enter_lt hx (by omega) hm,fun k h1 h2 =>
      R.fixed_site h1 h2 hn.1.le (h.trans hn.2.2.symm)⟩
  have hp : 0 < height m x := by unfold height; rw [abs_of_nonneg hx]; omega
  have hf := fired_nonneg (R.reach he.1.le) (x+1)
  have ht : height m x ≤ target m (x+1) := by unfold remF at h; omega
  have hb : R.Event (x+1) (height m x) (R.outlet x) := R.time_full ⟨hp,ht⟩
  have h1 : R.enter x < R.outlet x :=
    lt_of_le_of_ne ((hb.before_iff he.1.le).mpr h.ge) (he.ne hb (by omega))
  have h2 : R.outlet x < R.enter (x+1) := by
    by_contra! hne
    have hh := (hb.before_iff hn.1.le).mp hne
    rw [hn.2.2,hd] at hh; omega
  have ha : remF m (R.p (R.outlet x+1)) (x+1) = height m (x+1) := hb.after.trans hd.symm
  have hold (k : ℕ) (hei : R.enter x+1 ≤ k) (hki : k ≤ R.outlet x+1) :
      remF m (R.p k) x = height m x-1 := by
    induction k, hei using Nat.le_induction with
    | base => exact he.after
    | succ k hle ih =>
      have hh := ih (by omega)
      have hkt : k < R.T := by have := hb.1; omega
      have hr := (hb.before_iff hkt.le).mp (by omega)
      have hne : R.site k ≠ x := by
        intro e
        have hc := (R.move k hkt).two
        rw [e] at hc
        have hn' := inner_neighbors_aux (smooth (R.reach hkt.le)) hc (by omega)
        omega
      rw [(R.move k hkt).rem,if_neg hne.symm,sub_zero,hh]
  have hlast := hold (R.outlet x+1) (by omega) le_rfl
  refine Or.inr ⟨he,h,hb,h1,h2,?_,?_,hlast.trans hd.symm,ha⟩
  · intro k h3 h4
    exact R.fixed_site (i:=R.enter x+1) (j:=R.outlet x+1) h3 (by omega)
      hb.1 (he.after.trans hlast.symm)
  · intro k h3 h4 h5
    rcases lt_trichotomy k (R.outlet x) with e|e|e
    · exact False.elim <| R.fixed_site h3 e hb.1.le (h.trans hb.2.2.symm) h5
    · exact e
    · exact False.elim <| R.fixed_site e h4 hn.1.le (ha.trans hn.2.2.symm) h5

end Run
end A282901
end

/- Tail -/
section
namespace A282901
open OMA.S_oeis_a282901 Finset
variable {N : ℕ} {p q : Config N}
def tailCap (t : ℕ) (x : ℤ) := tri (↑(t/2) - |x|) + (t:ℤ) * max 0 (-x)
theorem tailCap_pos (t : ℕ) {x : ℤ} (hx : 0 ≤ x) : tailCap t x = tri (↑(t/2) - x) := by
  simp [tailCap, abs_of_nonneg hx, max_eq_left (by omega : -x ≤ 0)]
theorem tailCap_neg (t : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    tailCap t (-x) = tri (↑(t/2) - x) + (t:ℤ)*x := by
  simp [tailCap, abs_of_nonneg hx, max_eq_right hx]

theorem tri_prev (x : ℤ) : tri x - tri (x-1) = max 0 x := by
  by_cases h : 0 ≤ x
  · rw [tri_sub h]; omega
  · rw [tri_nonpos (show x ≤ 0 by omega), tri_nonpos (show x-1 ≤ 0 by omega)]
    omega

theorem tri_diff2 (x : ℤ) : tri (x+1) + tri (x-1) - 2*tri x = if 0 ≤ x then 1 else 0 := by
  have f := tri_prev (x+1)
  rw [show x+1-1 = x by omega] at f
  have g := tri_prev x
  split <;> omega

theorem tailCap_diff2 (t : ℕ) (x : ℤ) :
    tailCap t (x-1) + tailCap t (x+1) - 2*tailCap t x ≤ 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · let z := -x
    have hz : 1 ≤ z := by unfold z; omega
    rw [show x-1 = -(z+1) by unfold z; omega, show x+1 = -(z-1) by unfold z; omega,
      show x = -z by unfold z; omega, tailCap_neg t (by omega : 0 ≤ z+1),
      tailCap_neg t (by omega : 0 ≤ z-1), tailCap_neg t (by omega : 0 ≤ z)]
    have h2 := tri_diff2 (↑(t/2)-z)
    rw [show (↑(t/2):ℤ)-(z+1) = ↑(t/2)-z-1 by omega,
        show (↑(t/2):ℤ)-(z-1) = ↑(t/2)-z+1 by omega, mul_add, mul_sub, mul_one]
    split at h2 <;> omega
  · subst x
    rw [show (0:ℤ)-1 = -1 by decide, zero_add, tailCap_neg t (by decide : 0 ≤ (1:ℤ)),
      tailCap_pos t (by decide : 0 ≤ (1:ℤ)), tailCap_pos t le_rfl, sub_zero, mul_one]
    have e := tri_prev (↑(t/2))
    omega
  · rw [tailCap_pos t (by omega : 0 ≤ x-1), tailCap_pos t (by omega : 0 ≤ x+1),
      tailCap_pos t (by omega : 0 ≤ x)]
    have h2 := tri_diff2 (↑(t/2)-x)
    rw [show (↑(t/2):ℤ)-(x+1) = ↑(t/2)-x-1 by omega,
        show (↑(t/2):ℤ)-(x-1) = ↑(t/2)-x+1 by omega]
    split at h2 <;> omega

/-- A projected firing on a lower set, also used after reflection. -/
inductive TailStep (f g : ℤ → ℤ) : Prop
  | same (h : ∀ x, g x = f x)
  | mixed (z : ℤ) (h : ∀ x, g x = f x - if x < z then 1 else 0)
  | pair (z : ℤ) (h : ∀ x, g x = f x + if x = z then 1 else 0)
      (hz : 2 ≤ f (z-1) + f (z+1) - 2*f z)

theorem U_low_step (hf : Fires p q) (t : ℕ) :
    TailStep (U p (low N t)) (U q (low N t)) := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have change (x : ℤ) := sum_change hij hr (low N t) (fun z => max 0 (z-x))
  simp only [hi,hj,←he,mem_low] at change
  by_cases h : j.val < t
  · have h' : i.val < t := by omega
    apply TailStep.pair (p i)
    · intro x
      have eq := change x
      rw [if_pos h', if_pos h] at eq
      unfold U
      split_ifs <;> omega
    · rw [U_lap]
      have a : 1 < ((low N t).filter fun k => p k = p i).card := by
        apply one_lt_card.mpr
        exact ⟨i,by simp [h'],j,by simp [h,he],ne_of_lt hij⟩
      omega
  · by_cases h' : i.val < t
    · apply TailStep.mixed (p i)
      intro x
      have eq := change x
      rw [if_pos h', if_neg h] at eq
      unfold U
      split_ifs <;> omega
    · apply TailStep.same
      intro x
      have eq := change x
      rw [if_neg h', if_neg h] at eq
      unfold U
      omega

theorem TailStep.preserve_cap {t : ℕ} {f g : ℤ → ℤ} (step : TailStep f g)
    (hf : ∀ x, f x ≤ tailCap t x) (x : ℤ) : g x ≤ tailCap t x := by
  cases step with
  | same h => exact (h x).trans_le (hf x)
  | mixed z h => rw [h]; have := hf x; split <;> omega
  | pair z h hz =>
    rw [h]
    by_cases e : x = z
    · subst x
      rw [if_pos rfl]
      have a := hf (z-1)
      have b := hf (z+1)
      have c := tailCap_diff2 t z
      omega
    · rw [if_neg e,add_zero]; exact hf x

theorem low_card_le (N t : ℕ) : #(low N t) ≤ t := by
  have h : #(low N t) ≤ #(range t) :=
    card_le_card_of_injOn Fin.val (fun _ hi => mem_range.mpr (mem_low.mp hi))
      Fin.val_injective.injOn
  simpa using h

theorem U_low_init (N t : ℕ) (x : ℤ) :
    U (fun _ => 0) (low N t) x ≤ tailCap t x := by
  simp only [U,zero_sub,sum_const,nsmul_eq_mul,tailCap]
  have a : (#(low N t) : ℤ) ≤ (t:ℤ) := by exact_mod_cast low_card_le N t
  exact (mul_le_mul_of_nonneg_right a (le_max_left _ _)).trans
    (le_add_of_nonneg_left (tri_nonneg _))

theorem U_low_cap (hp : Reach p) (t : ℕ) (x : ℤ) :
    U p (low N t) x ≤ tailCap t x := by
  induction hp generalizing x with
  | refl => exact U_low_init N t x
  | tail _ hf ih => exact (U_low_step hf t).preserve_cap ih x

theorem U_low_le_tri (hp : Reach p) (t : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    U p (low N t) x ≤ tri (↑(t/2)-x) :=
  (U_low_cap hp t x).trans_eq (tailCap_pos t hx)

theorem low_bound (hp : Reach p) {t : ℕ} {i : Fin N} (h : i ∈ low N t) :
    p i ≤ ↑(t/2) := by
  let x : ℤ := ↑(t/2)
  have a := U_low_le_tri hp t (show 0 ≤ x by unfold x; omega)
  rw [show (↑(t/2):ℤ)-x = 0 by unfold x; omega,tri_nonpos le_rfl] at a
  have b : max 0 (p i - x) ≤ U p (low N t) x :=
    single_le_sum (f:=fun k => max 0 (p k-x)) (fun _ _ => le_max_left _ _) h
  change p i ≤ x
  omega

def high (N t : ℕ) : Finset (Fin N) := univ.filter fun i => N-t ≤ i.val
def mirror (p : Config N) : Config N := fun i => - p i.rev

@[simp] theorem mem_high {i : Fin N} {t : ℕ} : i ∈ high N t ↔ N-t ≤ i.val := by
  simp [high]
@[simp] theorem rev_low {i : Fin N} {t : ℕ} : i.rev ∈ low N t ↔ i ∈ high N t := by
  rw [mem_low,mem_high,Fin.val_rev]
  omega
@[simp] theorem rev_high {i : Fin N} {t : ℕ} : i.rev ∈ high N t ↔ i ∈ low N t := by
  rw [mem_low,mem_high,Fin.val_rev]
  omega
@[simp] theorem mirror_mirror (p : Config N) : mirror (mirror p) = p := by
  funext i; simp [mirror]

theorem fires_mirror (hf : Fires p q) : Fires (mirror p) (mirror q) := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  refine ⟨j.rev,i.rev,Fin.rev_lt_rev.mpr hij,?_,?_,?_,?_⟩
  · simp [mirror,he]
  · simp only [mirror,Fin.rev_rev]; omega
  · simp only [mirror,Fin.rev_rev]; omega
  · intro k kj ki
    have a : k.rev ≠ i := mt Fin.rev_eq_iff.mp ki
    have b : k.rev ≠ j := mt Fin.rev_eq_iff.mp kj
    simp [mirror, hr k.rev a b]

theorem Reach.mirror {p : Config N} (hp : Reach p) : Reach (A282901.mirror p) := by
  induction hp with
  | refl =>
    have e : A282901.mirror (N:=N) (fun _ => 0) = fun _ => 0 := by
      funext i; simp [A282901.mirror]
    rw [e]
    exact .refl
  | tail _ hf ih => exact Relation.ReflTransGen.tail ih (fires_mirror hf)

theorem U_mirror (p : Config N) (t : ℕ) :
    U (mirror p) (low N t) = V p (high N t) := by
  funext x
  refine sum_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => rev_high.mpr hi
  · exact fun i hi => rev_low.mpr hi
  · exact fun i _ => Fin.rev_rev i
  · exact fun i _ => Fin.rev_rev i
  · exact fun _ _ => rfl

theorem V_high_step (hf : Fires p q) (t : ℕ) :
    TailStep (V p (high N t)) (V q (high N t)) := by
  rw [← U_mirror,← U_mirror]
  exact U_low_step (fires_mirror hf) t

theorem V_high_cap (hp : Reach p) (t : ℕ) (x : ℤ) :
    V p (high N t) x ≤ tailCap t x := by
  rw [← U_mirror]
  exact U_low_cap hp.mirror t x
theorem V_high_le_tri (hp : Reach p) (t : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    V p (high N t) x ≤ tri (↑(t/2)-x) :=
  (V_high_cap hp t x).trans_eq (tailCap_pos t hx)
theorem high_bound (hp : Reach p) {t : ℕ} {i : Fin N} (h : i ∈ high N t) :
    -(↑(t/2):ℤ) ≤ p i := by
  have hv := low_bound hp.mirror (rev_low.mpr h)
  rw [mirror, Fin.rev_rev] at hv
  omega

theorem low_extreme (hp : Reach p) {s : ℕ} {i : Fin N} (h : i ∈ low N (2*s))
    (hx : p i = s) : i.val+1 = 2*s := by
  have hi := mem_low.mp h
  by_contra ne
  have hv := low_bound hp (i:=i) (t:=2*s-1) (mem_low.mpr (by omega))
  omega
theorem high_extreme (hp : Reach p) {s : ℕ} {i : Fin N} (h : i ∈ high N (2*s))
    (hx : p i = -(s:ℤ)) : i.val+2*s = N := by
  have hv := low_extreme hp.mirror (rev_low.mpr h) (by simp [mirror,hx])
  rw [Fin.val_rev] at hv
  omega

end A282901
end

/- Slope -/
section
namespace A282901
open Finset OMA.S_oeis_a282901
variable {N s : ℕ} {p : Config N} {f g : ℤ → ℤ}

def Dpos (s : ℕ) (f : ℤ → ℤ) (j : ℤ) : ℤ := f j - tri (↑s-j-1)
def Dneg (s : ℕ) (f : ℤ → ℤ) (j : ℤ) : ℤ := f (-j) - 2*(s:ℤ)*j - tri (↑s-j-1)

structure Slope (s : ℕ) (f : ℤ → ℤ) : Prop where
  neg : ∀ j : ℤ, 0 ≤ j → j < s → Dneg s f (j+1) ≤ max 0 (Dneg s f j)
  pos : ∀ j : ℤ, 0 ≤ j → j < s → Dpos s f j ≤ max 0 (Dpos s f (j+1)+1)

theorem Dneg_zero (s : ℕ) (f : ℤ → ℤ) : Dneg s f 0 = Dpos s f 0 := by
  simp [Dneg,Dpos]

theorem Dpos_lap (f : ℤ → ℤ) {j : ℤ} (hj : j < s) :
    f (j-1) + f (j+1) - 2*f j =
      1 + Dpos s f (j-1) + Dpos s f (j+1) - 2*Dpos s f j := by
  have h := tri_diff2 (↑s-j-1)
  rw [if_pos (by omega : 0 ≤ (s:ℤ)-j-1)] at h
  unfold Dpos
  rw [show (s:ℤ)-(j-1)-1 = ↑s-j-1+1 by omega,
      show (s:ℤ)-(j+1)-1 = ↑s-j-1-1 by omega]
  omega

theorem Dneg_lap (f : ℤ → ℤ) {j : ℤ} (hj : j < s) :
    f (-j-1) + f (-j+1) - 2*f (-j) =
      1 + Dneg s f (j-1) + Dneg s f (j+1) - 2*Dneg s f j := by
  have h := tri_diff2 (↑s-j-1)
  rw [if_pos (by omega : 0 ≤ (s:ℤ)-j-1)] at h
  unfold Dneg
  rw [show (s:ℤ)-(j-1)-1 = ↑s-j-1+1 by omega,
      show (s:ℤ)-(j+1)-1 = ↑s-j-1-1 by omega,
      show -(j-1) = -j+1 by omega,show -(j+1) = -j-1 by omega, mul_sub, mul_add, mul_one]
  omega

theorem Dcenter_lap (f : ℤ → ℤ) (hs : 0 < s) :
    f (-1) + f 1 - 2*f 0 =
      2 + Dneg s f 1 + Dpos s f 1 - 2*Dpos s f 0 := by
  have h := tri_prev ((s:ℤ)-1)
  unfold Dneg Dpos
  rw [mul_one, sub_zero]
  omega

theorem Slope.neg_room (sl : Slope s f) {j : ℤ} (hj : 0 ≤ j) (ht : j+1 < s)
    (live : 2 ≤ f (-(j+1)-1) + f (-(j+1)+1) - 2 * f (-(j+1))) :
    Dneg s f (j+1) + 1 ≤ max 0 (Dneg s f j) := by
  rw [Dneg_lap f ht, add_sub_cancel_right] at live
  have h := sl.neg (j+1) (by omega) ht
  have t := sl.neg j hj (by omega)
  omega

theorem Slope.pos_room (sl : Slope s f) {j : ℤ} (hj : 0 ≤ j) (ht : j < s)
    (live : 2 ≤ f (j-1) + f (j+1) - 2 * f j) :
    Dpos s f j + 1 ≤ max 0 (Dpos s f (j+1)+1) := by
  have t := sl.pos j hj ht
  by_cases e : j = 0
  · subst j
    rw [zero_add] at t ⊢
    have h := sl.neg 0 le_rfl ht
    rw [zero_add,Dneg_zero] at h
    rw [zero_sub,zero_add,Dcenter_lap f (by omega : 0 < s)] at live
    omega
  · have h := sl.pos (j-1) (by omega) (by omega)
    rw [sub_add_cancel] at h
    rw [Dpos_lap f ht] at live
    omega

theorem Dneg_cap (h : ∀ x, g x ≤ tailCap (2*s) x) : Dneg s g (s:ℤ) ≤ 0 := by
  have b := h (-(s:ℤ))
  rw [tailCap_neg _ (by omega),show (2*s)/2 = s by omega,sub_self,
    tri_nonpos le_rfl,Nat.cast_mul,Nat.cast_ofNat] at b
  rw [Dneg,sub_self,tri_nonpos (by omega)]
  omega

theorem TailStep.preserve_slope (step : TailStep f g) (sl : Slope s f)
    (cap : ∀ x, g x ≤ tailCap (2*s) x) : Slope s g := by
  cases step with
  | same h => rwa [funext h]
  | mixed z h =>
    constructor
    · intro j hj ht
      have a := sl.neg j hj ht
      unfold Dneg at *
      rw [h,h]
      split_ifs <;> omega
    · intro j hj ht
      have a := sl.pos j hj ht
      unfold Dpos at *
      rw [h,h]
      split_ifs <;> omega
  | pair z h live =>
    constructor
    · intro j hj ht
      by_cases e : j+1 = s
      · rw [e]
        exact (Dneg_cap cap).trans (le_max_left ..)
      by_cases atz : -(j+1) = z
      · subst z
        have a := sl.neg_room hj (by omega) live
        unfold Dneg at *
        rw [h,h]
        split_ifs <;> omega
      · have a := sl.neg j hj ht
        unfold Dneg at *
        rw [h,h]
        split_ifs <;> omega
    · intro j hj ht
      by_cases atz : j = z
      · subst z
        have a := sl.pos_room hj ht live
        unfold Dpos at *
        rw [h,h]
        split_ifs <;> omega
      · have a := sl.pos j hj ht
        unfold Dpos at *
        rw [h,h]
        split_ifs <;> omega

theorem slope_init (N s : ℕ) : Slope s (U (fun _ => 0) (low N (2*s))) := by
  constructor
  · intro j hj _
    apply le_trans _ (le_max_left ..)
    unfold Dneg
    simp only [U,zero_sub,neg_neg,max_eq_right (show 0 ≤ j+1 by omega), sum_const,
      nsmul_eq_mul]
    have a : (#(low N (2*s)) : ℤ) ≤ 2*(s:ℤ) := by
      exact_mod_cast low_card_le N (2*s)
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ j+1 by omega)
    have c := tri_nonneg ((s:ℤ)-(j+1)-1)
    omega
  · intro j hj _
    apply le_trans _ (le_max_left ..)
    unfold Dpos
    simp only [U,zero_sub,max_eq_left (show -j ≤ 0 by omega),sum_const_zero]
    exact neg_nonpos.mpr (tri_nonneg _)

theorem U_slope (hp : Reach p) (s : ℕ) : Slope s (U p (low N (2*s))) := by
  induction hp with
  | refl => exact slope_init N s
  | tail hx hf ih =>
    exact (U_low_step hf (2*s)).preserve_slope ih
      (U_low_cap (Relation.ReflTransGen.tail hx hf) _)
theorem V_slope (hp : Reach p) (s : ℕ) : Slope s (V p (high N (2*s))) := by
  rw [← U_mirror]
  exact U_slope hp.mirror s

theorem U_low_slope (hp : Reach p) (s : ℕ) {j : ℤ} (hj : 0 ≤ j) (hj' : j < s) :
    let F := U p (low N (2*s))
    Dneg s F (j+1) ≤ max 0 (Dneg s F j) ∧ Dpos s F j ≤ max 0 (Dpos s F (j+1)+1) :=
  ⟨(U_slope hp s).neg j hj hj',(U_slope hp s).pos j hj hj'⟩

theorem Slope.extend (sl : Slope s f) (lo : ∀ x, 0 ≤ f x)
    (hi : ∀ x, 0 ≤ x → f x ≤ tri ((s:ℤ)-x)) {j : ℤ} (hj : 0 ≤ j)
    (eq : f j = tri ((s:ℤ)-j)) (x : ℤ) (hx : j ≤ x) :
    f x = tri ((s:ℤ)-x) := by
  induction x, hx using Int.leInduction with
  | base => exact eq
  | succ x e ih =>
    have b := hi (x+1) (by omega)
    by_cases h : x < s
    · have a := sl.pos x (by omega) h
      unfold Dpos at a
      rw [ih, tri_sub (by omega : 0 ≤ (s:ℤ)-x),
          tri_sub (by omega : 0 ≤ (s:ℤ)-(x+1))] at a
      omega
    · have a := lo (x+1)
      rw [tri_nonpos (by omega : (s:ℤ)-(x+1) ≤ 0)] at b ⊢
      omega

theorem Slope.cell (sl : Slope s f) (lo : ∀ x, 0 ≤ f x)
    (hi : ∀ x, 0 ≤ x → f x ≤ tri ((s:ℤ)-x)) {j : ℤ} (hj : 0 ≤ j)
    (eq : f j = tri ((s:ℤ)-j)) {x : ℤ} (hx : j < x) (hs : x ≤ s) :
    f (x-1) + f (x+1) - 2*f x = 1 := by
  have a := sl.extend lo hi hj eq
  rw [a _ (by omega : j ≤ x-1), a _ (by omega : j ≤ x+1), a _ (by omega : j ≤ x),
      show (s:ℤ)-(x-1) = ↑s-x+1 by omega, show (s:ℤ)-(x+1) = ↑s-x-1 by omega,
      tri_diff2,if_pos (by omega)]

theorem U_low_even_le (hp : Reach p) (s : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    U p (low N (2*s)) x ≤ tri ((s:ℤ)-x) := by
  have h := U_low_le_tri hp (2*s) hx
  rwa [show 2*s/2 = s by omega] at h

theorem V_high_even_le (hp : Reach p) (s : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    V p (high N (2*s)) x ≤ tri ((s:ℤ)-x) := by
  rw [← U_mirror]
  exact U_low_even_le hp.mirror _ hx

theorem U_low_saturated (hp : Reach p) {s : ℕ} {j : ℤ} (hj : 0 ≤ j)
    (eq : U p (low N (2*s)) j = tri ((s:ℤ)-j)) {x : ℤ} (hx : j < x) (hs : x ≤ s) :
    #((low N (2*s)).filter (fun i => p i = x)) = 1 := by
  have cell := (U_slope hp s).cell
    (fun _ => sum_nonneg fun _ _ => le_max_left ..)
    (fun _ => U_low_even_le hp s) hj eq hx hs
  rw [U_lap] at cell
  omega

theorem V_high_saturated (hp : Reach p) {s : ℕ} {j : ℤ} (hj : 0 ≤ j)
    (eq : V p (high N (2*s)) j = tri ((s:ℤ)-j)) {x : ℤ} (hx : j < x) (hs : x ≤ s) :
    #((high N (2*s)).filter (fun i => -p i = x)) = 1 := by
  have cell := (V_slope hp s).cell
    (fun _ => sum_nonneg fun _ _ => le_max_left ..)
    (fun _ => V_high_even_le hp s) hj eq hx hs
  rw [V_lap] at cell
  omega

end A282901
end

/- Dual -/
section
/-! Discrete conjugacy for chip firing. The same formulas work on the integer line
and on the half line with an absorbing endpoint. For the dual score at slope i
an internal firing never creates a new maximum. Differences of successive dual
maxima number the holes independently of any chosen stabilization. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Holes
variable {N : ℕ}

def Area : Option ℤ → ℤ → Prop
| none, _ => True
| some a, z => a ≤ z

theorem Area.mono {d : Option ℤ} {z y : ℤ} (h : Area d z) (hy : z ≤ y) : Area d y := by
  cases d with
  | none => trivial
  | some a => exact le_trans (show a ≤ z from h) hy

def parab (z : ℤ) := z*(z-1)/2

theorem parab_step (z : ℤ) : parab (z+1) = parab z + z := by
  unfold parab
  rw [show (z+1)*(z+1-1) = z*(z-1) + 2*z by ring]
  omega

def tail (p : Config N) (X : Finset (Fin N)) (z : ℤ) : ℤ :=
  ((X.filter fun i => z < p i).card : ℤ)

def occ (p : Config N) (X : Finset (Fin N)) (z : ℤ) : ℤ :=
  ((X.filter fun i => p i = z).card : ℤ)

def score (p : Config N) (X : Finset (Fin N)) (i z : ℤ) : ℤ :=
  U p X z - parab z + i*z

theorem U_step (p : Config N) (X : Finset (Fin N)) (z : ℤ) :
    U p X z - U p X (z+1) = tail p X z := by
  unfold U tail
  rw [← sum_sub_distrib, Finset.natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem score_step (p : Config N) (X : Finset (Fin N)) (i z : ℤ) :
    score p X i (z+1) - score p X i z = i-z-tail p X z := by
  unfold score
  rw [parab_step, mul_add, mul_one]
  have := U_step p X z
  omega

theorem score_lap (p : Config N) (X : Finset (Fin N)) (i z : ℤ) :
    score p X i (z-1) + score p X i (z+1) - 2*score p X i z = occ p X z - 1 := by
  have ht := parab_step (z-1)
  rw [sub_add_cancel] at ht
  unfold score occ
  rw [parab_step, mul_add, mul_one, mul_sub, mul_one]
  have := U_lap p X z
  omega

theorem score_incr (p : Config N) (X : Finset (Fin N)) (i z : ℤ) :
    score p X (i+1) z = score p X i z + z := by
  simp only [score, add_mul, one_mul, add_assoc]

theorem score_bdd (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    ∃ c, ∀ z : ℤ, score p X i z ≤ c := by
  refine ⟨U p X 0 + (i+1)^2 + (i-X.card)^2, fun z => ?_⟩
  have h : U p X z ≤ U p X 0 + (X.card:ℤ) * max 0 (-z) := by
    unfold U
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  have hh : z*(z-1) ≤ 2 * parab z + 1 := by unfold parab; omega
  unfold score
  by_cases hz : 0 ≤ z
  · rw [max_eq_left (by omega : -z ≤ 0), mul_zero] at h
    nlinarith [sq_nonneg (z-(i+1)), sq_nonneg ((i:ℤ)-X.card), sq_nonneg (i+1)]
  · rw [max_eq_right (by omega : 0 ≤ -z)] at h
    nlinarith [sq_nonneg (z-(i-X.card)), sq_nonneg ((i:ℤ)-X.card), sq_nonneg (i+1)]

noncomputable def F (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) : ℤ :=
  sSup (score p X i '' {z | Area d z})

noncomputable def hole (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) : ℤ :=
  F d p X i - F d p X (i-1)

theorem score_set_bdd (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    BddAbove (score p X i '' {z | Area d z}) := by
  obtain ⟨c,hc⟩ := score_bdd p X i
  refine ⟨c,?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact hc z

theorem score_le {d : Option ℤ} (p : Config N) (X : Finset (Fin N)) (i : ℤ)
    {z : ℤ} (h : Area d z) : score p X i z ≤ F d p X i :=
  le_csSup (score_set_bdd d p X i) ⟨z,h,rfl⟩

theorem attains (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    ∃ z, Area d z ∧ score p X i z = F d p X i := by
  have h : ({z | Area d z} : Set ℤ).Nonempty := by
    cases d with
    | none => exact ⟨0,trivial⟩
    | some a => exact ⟨a,show a ≤ a from le_rfl⟩
  exact Int.csSup_mem (h.image (score p X i)) (score_set_bdd d p X i)

variable {d : Option ℤ} {p q : Config N} {X : Finset (Fin N)} {i z x : ℤ}

theorem bracket (hz : Area d z) (h : score p X i z = F d p X i) :
    hole d p X i ≤ z ∧ z ≤ hole d p X (i+1) := by
  have a := score_le p X (i-1) hz
  have b := score_le p X (i+1) hz
  have c := score_incr p X (i-1) z
  rw [sub_add_cancel] at c
  rw [score_incr] at b
  unfold hole
  rw [add_sub_cancel_right]
  omega

theorem hole_area (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    Area d (hole d p X i) := by
  obtain ⟨z,hz,he⟩ := attains d p X (i-1)
  have hb := (bracket hz he).2
  rw [sub_add_cancel] at hb
  exact hz.mono hb

theorem hole_mono (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    hole d p X i ≤ hole d p X (i+1) := by
  obtain ⟨z,hz,he⟩ := attains d p X i
  exact le_trans (bracket hz he).1 (bracket hz he).2


theorem tail_mono (p : Config N) (X : Finset (Fin N)) {s t : ℤ} (hst : s ≤ t) :
    tail p X t ≤ tail p X s := by
  unfold tail
  apply Int.ofNat_le.mpr
  refine card_le_card (fun j hj => ?_)
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,lt_of_le_of_lt hst h⟩

theorem tail_bounds (p : Config N) (X : Finset (Fin N)) (z : ℤ) :
    0 ≤ tail p X z ∧ tail p X z ≤ X.card := by
  unfold tail
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (card_filter_le X _)⟩

theorem peak_right (hz : Area d z) (h : score p X i z = F d p X i) :
    i + 1 - tail p X z ≤ hole d p X (i+1) := by
  have a := score_le p X (i+1) (hz.mono (show z ≤ z+1 by omega))
  rw [score_incr] at a
  have b := score_step p X i z
  unfold hole
  rw [add_sub_cancel_right]
  omega

theorem peak_left (hz : Area d (z-1)) (h : score p X i z = F d p X i) :
    hole d p X i ≤ i - tail p X (z-1) := by
  have a := score_le p X (i-1) hz
  have b := score_step p X i (z-1)
  have c := score_incr p X (i-1) (z-1)
  rw [sub_add_cancel] at b c
  unfold hole
  omega

theorem hole_lb (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    i - (X.card : ℤ) ≤ hole d p X i := by
  obtain ⟨z,hz,he⟩ := attains d p X (i-1)
  have hb := peak_right hz he
  rw [sub_add_cancel] at hb
  have := tail_bounds p X z
  omega

theorem hole_ub (p : Config N) (X : Finset (Fin N)) (hi : Area d i) :
    hole d p X i ≤ i := by
  obtain ⟨z,hz,he⟩ := attains d p X i
  by_cases h : i < z
  · have h1 := peak_left (hi.mono (show i ≤ z-1 by omega)) he
    have := tail_bounds p X (z-1)
    omega
  exact le_trans (bracket hz he).1 (not_lt.mp h)

theorem hole_strict (h : Area d (hole d p X i - 1)) :
    hole d p X i < hole d p X (i+1) := by
  obtain ⟨z,hz,he⟩ := attains d p X i
  have hb := bracket hz he
  have h1 := peak_left (h.mono (show hole d p X i - 1 ≤ z-1 by omega)) he
  have h2 := peak_right hz he
  have := tail_mono p X (show z-1 ≤ z by omega)
  omega

theorem hole_restrict {a b : Option ℤ} (h : ∀ z, Area b z → Area a z)
    (p : Config N) (X : Finset (Fin N)) (i : ℤ) : hole a p X i ≤ hole b p X i := by
  obtain ⟨z,hz,he⟩ := attains a p X i
  by_cases hb : Area b z
  · obtain ⟨w,hw,e⟩ := attains b p X (i-1)
    have f := score_le p X i hb
    have g := score_le p X (i-1) (h w hw)
    unfold hole
    omega
  · have f := (bracket hz he).1
    by_contra! ht
    exact hb ((hole_area b p X i).mono (by omega))

theorem peak_mono {j w : ℤ} (hij : i < j)
    (hz : Area d z) (he : score p X i z = F d p X i)
    (hw : Area d w) (hf : score p X j w = F d p X j) : z ≤ w := by
  have h1 := score_le p X i hw
  have h2 := score_le p X j hz
  by_contra! h
  unfold score at he hf h1 h2
  nlinarith [mul_pos (sub_pos.mpr hij) (sub_pos.mpr h)]

theorem peak_hi {y : ℤ} (hy : Area d y) (hi : i < y)
    (he : score p X i z = F d p X i) : z ≤ y := by
  by_contra! h
  have h1 := score_le p X i (hy.mono (show y ≤ z-1 by omega))
  have h2 := score_step p X i (z-1)
  rw [sub_add_cancel] at h2
  have := tail_bounds p X (z-1)
  omega

theorem peak_lo (hz : Area d z) (he : score p X i z = F d p X i) :
    i - (X.card:ℤ) ≤ z := le_trans (hole_lb d p X i) (bracket hz he).1

theorem peak_neighbors (hx : Area d (x-1)) (ho : 1 ≤ occ p X x)
    (he : score p X i x = F d p X i) :
    score p X i (x-1) = F d p X i ∧ score p X i (x+1) = F d p X i := by
  have h1 := score_le p X i hx
  have h2 := score_le p X i (hx.mono (show x-1 ≤ x+1 by omega))
  have := score_lap p X i x
  omega

theorem F_internal (hx : Area d (x-1)) (ho : 2 ≤ occ p X x)
    (hu : ∀ z, U q X z = U p X z + if z=x then 1 else 0) (i : ℤ) :
    F d q X i = F d p X i := by
  obtain ⟨z,hz,hqe⟩ := attains d q X i
  obtain ⟨w,hw,hpe⟩ := attains d p X i
  have h1 := score_le p X i hz
  have h2 := score_le q X i hw
  have h3 := score_le p X i hx
  have h4 := score_le p X i (hx.mono (show x-1 ≤ x+1 by omega))
  have h5 := score_lap p X i x
  have hs : score p X i x < F d p X i := by omega
  have hf : ∀ a, score q X i a = score p X i a + if a=x then 1 else 0 := by
    intro a
    unfold score
    rw [hu]
    omega
  rw [hf] at hqe h2
  split_ifs at hqe h2 <;> subst_vars <;> omega

end A282901.Holes
end

/- Boundary -/
section
/-! Right-boundary estimates and saturation. Chip counts are integers. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m : ℕ} {x y z : ℤ} {p q : Config (2*m+1)}

theorem tail_below (a : Config N) (X : Finset (Fin N)) (x : ℤ) :
    tail a X x + below a X x = (X.card:ℤ) := by
  unfold tail below
  rw [natCast_card_filter,natCast_card_filter,←sum_add_distrib]
  have hc : (X.card:ℤ) = ∑ _i ∈ X, (1:ℤ) := by simp
  rw [hc]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

theorem tail_drop (a : Config N) (X : Finset (Fin N)) (x : ℤ) :
    tail a X x - tail a X (x+1) ≤ cnt a (x+1) := by
  have h := U_lap a X (x+1)
  have e : ((X.filter fun i => a i = x+1).card : ℤ) ≤ cnt a (x+1) := by
    unfold cnt
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ X))
  rw [add_sub_cancel_right] at h
  linarith [U_step a X x,U_step a X (x+1)]

theorem U_of_simple_tail (a : Config N) (X : Finset (Fin N)) {k : ℕ}
    (hs : ∀ y, x < y → cnt a y ≤ 1) (hb : (k:ℤ) ≤ tail a X x) :
    tri k ≤ U a X x := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero,tri_nonpos le_rfl]; exact sum_nonneg fun _ _ => le_max_left ..
  | succ k ih =>
    have hd := tail_drop a X x
    have h1 := hs (x+1) (by omega)
    have hh := ih (x:=x+1) (fun y hy => hs y (by omega)) (by omega)
    have hi := U_step a X x
    rw [Nat.cast_succ,tri_succ (by omega : 0 ≤ (k:ℤ))]; omega

theorem U_of_many_right (a : Config N) (X : Finset (Fin N)) {s : ℤ}
    (hs : ∀ y, x < y → cnt a y ≤ 1) (hb : s-x ≤ tail a X x) :
    tri (s-x) ≤ U a X x := by
  by_cases h : 0 ≤ s-x
  · have e := U_of_simple_tail a X (k:=(s-x).toNat) hs (by omega)
    rwa [Int.toNat_of_nonneg h] at e
  rw [tri_nonpos (by omega : s-x ≤ 0)]
  exact sum_nonneg fun _ _ => le_max_left ..

theorem U_of_double (a : Config N) (X : Finset (Fin N)) {s : ℤ} (hx : x < s)
    (h : cnt a (x+1) ≤ 2) (hs : ∀ y, x+1 < y → cnt a y ≤ 1)
    (hb : s-x < tail a X x) : tri (s-x) < U a X x := by
  have e := tail_drop a X x
  have hr := U_of_many_right a X (s:=s) hs (by omega)
  rw [show s-(x+1) = s-x-1 by omega,tri_sub (by omega : 0 ≤ s-x)] at hr
  have hu := U_step a X x
  omega

theorem tail_of_low_left {a : Config N} (hp : Reach a) (t : ℕ) (hs : (↑(t/2):ℤ) ≤ x) :
    tail a (low N t) x = 0 := by
  have h : ((low N t).filter fun i => x < a i) = ∅ :=
    filter_eq_empty_iff.mpr (fun i hi => not_lt.mpr ((low_bound hp hi).trans hs))
  simp [tail,h]

theorem tail_of_simple (hp : Reach p) (t : ℕ) (hx : 0 ≤ x)
    (hs : ∀ y, x < y → cnt p y ≤ 1) :
    tail p (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) := by
  have h := U_low_le_tri hp t hx
  by_contra! hh
  have ht := U_of_many_right p (low _ t) (s:=(↑(t/2):ℤ)+1) hs (by omega)
  by_cases hx' : (↑(t/2):ℤ) ≤ x
  · rw [tail_of_low_left hp _ hx'] at hh; omega
  rw [show (↑(t/2):ℤ)+1-x = ↑(t/2)-x+1 by omega,tri_succ (by omega : 0 ≤ (↑(t/2):ℤ)-x)]
    at ht
  omega

theorem tail_of_double (hp : Reach p) (t : ℕ) (hx : 0 ≤ x)
    (h : cnt p (x+1) ≤ 2) (hs : ∀ y, x+1 < y → cnt p y ≤ 1) :
    tail p (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) := by
  by_cases hx' : (↑(t/2):ℤ) ≤ x
  · rw [tail_of_low_left hp _ hx']; exact le_max_left ..
  have hu := U_low_le_tri hp t hx
  by_contra! hh
  exact not_lt.mpr hu (U_of_double p (low _ t) (by omega) h hs (by omega))

theorem OldRight.U_mono (h : Relation.ReflTransGen (OldRight x) p q) (t : ℕ) :
    U q (low _ t) x ≤ U p (low _ t) x := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ hs ih =>
    obtain ⟨z,hz,_,i,j,hij,hi,hj,hl,hr,hrest⟩ := hs
    have e := sum_change hij hrest (low _ t) (fun w => max 0 (w-x))
    simp only [hi,hj,hl,hr,mem_low] at e
    unfold U at *
    split_ifs at e <;> omega

theorem OldRight.tail_range (h : Relation.ReflTransGen (OldRight x) p q)
    (X : Finset (Fin (2*m+1))) :
    tail q X x ≤ tail p X x ∧
    tail p X x ≤ tail q X x + remF m p (x+1) - remF m q (x+1) := by
  induction h with
  | refl => omega
  | @tail a b _ hs ih =>
    obtain ⟨z,hz,_,hf⟩ := hs
    rw [hf.rem]
    obtain ⟨i,j,hij,hi,hj,hl,hr,hrest⟩ := hf
    have hb := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi])) (hr.trans (by rw [hj])) hrest X x
    rw [hi] at hb
    have ha := tail_below a X x
    have hc := tail_below b X x
    split_ifs at hb ⊢ <;> omega

theorem boundary_raw (hp : Reach p) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (he : remF m p x = height m x) (t : ℕ) :
    tail p (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) + oldRem p (x+1) := by
  obtain ⟨q,hq,ht,hs⟩ := complete_right hp hx he
  have ht' := (OldRight.tail_range ht (low _ t)).2
  rw [hs _ (by omega)] at ht'
  have hu := tail_of_simple hq t hx (fun y hy => by
    rw [complete_right_count hq hx hm hs hy]; split <;> omega)
  unfold oldRem
  omega

theorem boundary_regular (hp : Reach p) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (he : remF m p x = height m x) (hy : remF m p (x+1) = height m (x+1)) (t : ℕ) :
    tail p (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) := by
  simpa only [oldRem,hy,sub_self,add_zero] using boundary_raw hp hx hm he t

theorem boundary_saturated (hp : Reach p) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (he : remF m p x = height m x) {s : ℕ}
    (hb : (s:ℤ)-x + oldRem p (x+1) ≤ tail p (low _ (2*s)) x) :
    U p (low _ (2*s)) x = tri ((s:ℤ)-x) := by
  obtain ⟨q,hq,ht,hs⟩ := complete_right hp hx he
  have ht' := (OldRight.tail_range ht (low _ (2*s))).2
  rw [hs _ (by omega)] at ht'
  unfold oldRem at hb
  have hu := U_of_many_right q (low _ (2*s)) (s:=s) (x:=x) (fun y hy => by
    rw [complete_right_count hq hx hm hs hy]; split <;> omega) (by omega)
  exact le_antisymm (U_low_even_le hp s hx) (hu.trans (OldRight.U_mono ht _))

theorem tail_even_saturated {a : Config N} (hp : Reach a) (hx : 0 ≤ x) {s : ℕ}
    (he : U a (low _ (2*s)) x = tri ((s:ℤ)-x)) :
    tail a (low _ (2*s)) x = max 0 ((s:ℤ)-x) := by
  have h := (U_slope hp s).extend (fun _ => sum_nonneg fun _ _ => le_max_left ..)
    (fun _ => U_low_even_le hp s) hx he (x+1) (by omega)
  rw [← U_step,he,h,show (s:ℤ)-(x+1) = (s:ℤ)-x-1 by omega]
  exact tri_prev _

theorem boundary_even (hp : Reach p) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (he : remF m p x = height m x) (hy : remF m p (x+1) ≤ height m (x+1)+1) (s : ℕ) :
    tail p (low _ (2*s)) x ≤ max 0 ((s:ℤ)-x) := by
  by_contra! h
  have e := boundary_saturated hp hx hm he (s:=s) (by unfold oldRem; omega)
  rw [tail_even_saturated hp hx e] at h; omega

theorem boundary_return (hp : Reach p) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (he : remF m p (x+1) = height m (x+1))
    (hy : remF m p x = height m (x+1)) (t : ℕ) :
    tail p (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) := by
  obtain ⟨q,hq,ht,hs⟩ := complete_right hp (by omega : 0 ≤ x+1) he
  have hd : cnt q (x+1) = 2 := complete_right_double (by omega) hm hs (by
    rw [add_sub_cancel_right, OldRight.eq_of_le ht (by omega),hy])
  have hu := tail_of_double hq t hx hd.le (fun y hy => by
    rw [complete_right_count hq (by omega) hm hs hy]; split <;> omega)
  have hh : ∀ i, x < q i ↔ x < p i := by
    intro i
    by_cases h : p i ≤ x+1
    · rw [OldRight.fixed ht h]
    by_contra a
    have e : q i ≤ x := by omega
    have aux {b : Config (2*m+1)} (hr : Relation.ReflTransGen (OldRight (x+1)) p b) :
        x < b i := by
      induction hr with
      | refl => omega
      | tail _ hs ih =>
        obtain ⟨z,hz,_,u,v,_,_,_,hl,hr,hrest⟩ := hs
        by_cases h1 : i = u
        · subst i; omega
        by_cases h2 : i = v
        · subst i; omega
        rw [hrest _ h1 h2]; exact ih
    exact (not_lt.mpr e) (aux ht)
  have hset : ((low _ t).filter fun i => x < p i) = ((low _ t).filter fun i => x < q i) := by
    ext i; simp [hh]
  unfold tail at *
  rwa [hset]

theorem saturated_next {a : Config N} (hp : Reach a) (hx : 0 ≤ x) {s : ℕ}
    (he : U a (low _ (2*s)) x = tri ((s:ℤ)-x))
    {i : Fin N} (hi : i.val = 2*s) : a i ≤ x := by
  have hh := U_low_le_tri hp (2*s+1) hx
  rw [show (2*s+1)/2=s by omega] at hh
  have hf : low N (2*s+1) = insert i (low N (2*s)) := by
    ext j; simp only [mem_low,mem_insert,Fin.ext_iff]; omega
  unfold U at hh he
  rw [hf, sum_insert (by rw [mem_low,hi]; omega),he] at hh
  omega

theorem saturated_label {a : Config N} (hp : Reach a) (hx : 0 ≤ x) {s : ℕ}
    (hs : x < s) (he : U a (low _ (2*s)) x = tri ((s:ℤ)-x)) :
    ∃ i : Fin N, i.val+1 = 2*s ∧ a i = s := by
  have hc := U_low_saturated hp hx he hs le_rfl
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [hc]; omega : 0 < #((low N (2*s)).filter fun i => a i = s))
  obtain ⟨hl,hp'⟩ := mem_filter.mp hi
  exact ⟨i,low_extreme hp hl hp',hp'⟩

theorem boundary_lt (hp : Reach p) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (he : remF m p x = height m x) {s : ℕ} (hs : x < s)
    (hb : (s:ℤ)-x + oldRem p (x+1) ≤ tail p (low _ (2*s)) x) : s < m := by
  obtain ⟨q,hq,ht,hc⟩ := complete_right hp hx he
  have ht' := (OldRight.tail_range ht (low _ (2*s))).2
  rw [hc _ (by omega)] at ht'
  unfold oldRem at hb
  have hu := U_of_many_right q (low _ (2*s)) (s:=s) (x:=x) (fun y hy => by
    rw [complete_right_count hq hx hm hc hy]; split <;> omega) (by omega)
  obtain ⟨i,_,hi⟩ := saturated_label hq hx hs (le_antisymm (U_low_even_le hq s hx) hu)
  have ht'' := cnt_pos q i
  rw [hi,complete_right_count hq hx hm hc hs] at ht''
  split at ht'' <;> omega

namespace Run

/-- A regular right mark. The parameter x is the layer radius.
Its colour threshold is 2*s; indices of chips themselves start at zero. -/
structure RightMark (R : Run (2*m+1)) (s : ℕ) (x : ℤ) : Prop where
  nonneg : 0 ≤ x
  bound : x < (m:ℤ)
  active : x < s
  value : remF m (R.p (R.enter x)) (x+1) = height m (x+1)
  many : tail (R.p (R.enter x)) (low _ (2*s)) x = (s:ℤ)-x

variable {R : Run (2*m+1)} {s : ℕ}

theorem RightMark.saturated (h : R.RightMark s x) :
    U (R.p (R.enter x)) (low _ (2*s)) x = tri ((s:ℤ)-x) := by
  have e := R.entry_right h.nonneg h.bound
  exact boundary_saturated (R.reach e.1.le) h.nonneg h.bound e.2.2
    (by rw [oldRem,h.value,h.many]; omega)

theorem RightMark.lt (h : R.RightMark s x) : s < m := by
  have e := R.entry_right h.nonneg h.bound
  exact boundary_lt (R.reach e.1.le) h.nonneg h.bound e.2.2 h.active
    (by rw [oldRem,h.value,h.many]; omega)

theorem RightMark.label (h : R.RightMark s x) :
    ∃ i : Fin (2*m+1), i.val+1 = 2*s ∧ R.p (R.enter x) i = s :=
  saturated_label (R.reach (R.entry_right h.nonneg h.bound).1.le) h.nonneg h.active h.saturated

theorem RightMark.next (h : R.RightMark s x) {i : Fin (2*m+1)} (hi : i.val = 2*s) :
    R.p (R.enter x) i ≤ x :=
  saturated_next (R.reach (R.entry_right h.nonneg h.bound).1.le) h.nonneg h.saturated hi

end Run

end A282901
end

/- Mirror -/
section
/-! Reflection of configurations, counts, event times and cuts. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m : ℕ} {a b : Config N} {x : ℤ}

theorem FiresAt.reflect (hf : FiresAt a b x) : FiresAt (mirror a) (mirror b) (-x) := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,hs⟩ := hf
  refine ⟨j.rev,i.rev,Fin.rev_lt_rev.mpr hij,?_,?_,?_,?_,?_⟩
  · simp [mirror,hj]
  · simp [mirror,hi]
  · simp only [mirror,Fin.rev_rev]; omega
  · simp only [mirror,Fin.rev_rev]; omega
  · intro k hk hj'
    have a : k.rev ≠ i := mt Fin.rev_eq_iff.mp hj'
    have b : k.rev ≠ j := mt Fin.rev_eq_iff.mp hk
    simp [mirror, hs k.rev a b]

@[simp] theorem height_neg (m : ℕ) (x : ℤ) : height m (-x) = height m x := by
  simp [height]

theorem fired_mirror (ha : Reach a) (x : ℤ) : fired (mirror a) x = fired a (-x) := by
  induction ha with
  | refl =>
    have e : mirror (N:=N) (fun _ => 0) = (fun _ => 0) := by funext i; simp [mirror]
    simp [e]
  | tail _ hf ih =>
    obtain ⟨z,hz⟩ := fires_iff_site.mp hf
    rw [hz.reflect.odometer,hz.odometer,ih]
    split_ifs <;> omega

theorem remF_mirror {p : Config (2*m+1)} (hp : Reach p) (x : ℤ) :
    remF m (mirror p) x = remF m p (-x) := by
  simp [remF,target,fired_mirror hp]

theorem mirror_injective (hi : Function.Injective a) : Function.Injective (mirror a) := by
  intro i j hij
  simp only [mirror,neg_inj] at hij
  exact Fin.rev_injective (hi hij)

theorem mirror_inversions (a : Config N) : inversionCount (mirror a) = inversionCount a := by
  unfold inversionCount
  refine card_bij' (fun ij _ => (ij.2.rev,ij.1.rev)) (fun ij _ => (ij.2.rev,ij.1.rev))
    ?_ ?_ ?_ ?_
  · intro ij h
    simp only [mem_filter,mem_univ,true_and,mirror,neg_lt_neg_iff,Fin.rev_lt_rev] at *
    exact h
  · intro ij h
    simp only [mem_filter,mem_univ,true_and,mirror,Fin.rev_rev,neg_lt_neg_iff,Fin.rev_lt_rev] at *
    exact h
  · intro ij _; simp
  · intro ij _; simp

theorem mirror_tail (a : Config N) {t : ℕ} (ht : t ≤ N) (x : ℤ) :
    tail (mirror a) (low N (N-t)) x + below a (low N t) (-x-1) =
      leftCount a (-x-1) := by
  have e : tail (mirror a) (low N (N-t)) x = below a (high N (N-t)) (-x-1) := by
    unfold tail below
    apply congrArg (fun n : ℕ => (n:ℤ))
    refine card_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      change x < -a i.rev at h2
      exact mem_filter.mpr ⟨rev_high.mpr h1,by omega⟩
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨rev_low.mpr h1,by rw [mirror,Fin.rev_rev]; omega⟩
    · intro i _; simp
    · intro i _; simp
  rw [e]
  unfold below leftCount high low
  rw [filter_filter,filter_filter, natCast_card_filter,natCast_card_filter,natCast_card_filter,
      ←sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

theorem boundary_left {p : Config (2*m+1)} (hp : Reach p)
    (hx : 0 ≤ x) (hm : x < (m:ℤ)) (he : remF m p (-x) = height m x)
    (hy : remF m p (-x-1) = height m (x+1)) {t : ℕ} (ht : t ≤ 2*m+1) :
    (m:ℤ)-x-1-max 0 ((↑((2*m+1-t)/2):ℤ)-x) ≤ below p (low _ t) (-x-1) := by
  have hu := boundary_regular hp.mirror hx hm (by rw [remF_mirror hp,he])
    (by rw [remF_mirror hp,show -(x+1) = -x-1 by omega,hy]) (2*m+1-t)
  have hb := mirror_tail p ht x
  rw [leftCount_remF _ (by rw [abs_of_nonpos (show -x-1 ≤ 0 by omega)];omega),
      hy,sub_add_cancel,he] at hb
  unfold height at hb
  rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)] at hb
  omega

namespace Run

def reflect (R : Run N) : Run N where
  T := R.T
  p := fun i => mirror (R.p i)
  site := fun i => -R.site i
  start := by rw [R.start]; funext i; simp [mirror]
  move i hi := (R.move i hi).reflect
  stable := mirror_injective R.stable

@[simp] theorem reflect_p (R : Run N) (i : ℕ) : R.reflect.p i = mirror (R.p i) := rfl
@[simp] theorem reflect_site (R : Run N) (i : ℕ) : R.reflect.site i = -R.site i := rfl
@[simp] theorem reflect_T (R : Run N) : R.reflect.T = R.T := rfl

theorem Event.reflect {R : Run (2*m+1)} {i : ℕ} {H : ℤ} (h : R.Event x H i) :
    R.reflect.Event (-x) H i := by
  refine ⟨h.1, by simp [h.2.1], ?_⟩
  rw [reflect_p,remF_mirror (R.reach h.1.le),neg_neg,h.2.2]

theorem reflect_time (R : Run (2*m+1)) {H : ℤ} (h : OnLayer m H x) :
    R.reflect.time H (-x) = R.time H x :=
  event_time (R.time_event h).reflect

theorem reflect_enter (R : Run (2*m+1)) (hx : |x| < (m:ℤ)) :
    R.reflect.enter (-x) = R.enter x := by
  unfold enter
  rw [height_neg]
  exact event_time (R.entry hx).reflect

end Run
end A282901
end

/- Cuts -/
section
/-! Transport of chips and cut counts between adjacent events.
The proof does not commute or reschedule any firing. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {N m : ℕ} {a b : Config N} {x y H : ℤ} {t : ℕ}

theorem below_lap (a : Config N) (X : Finset (Fin N)) (x : ℤ) :
    below a X x - below a X (x-1) = ((X.filter fun i => a i = x).card : ℤ) := by
  unfold below
  rw [natCast_card_filter,natCast_card_filter,natCast_card_filter,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

/-- Every chip currently at the station belongs to the lower colour. -/
def AllLow (a : Config N) (t : ℕ) (x : ℤ) : Prop := ∀ i, a i = x → i ∈ low N t

theorem AllLow.below (h : AllLow a t x) :
    A282901.below a (low N t) x = A282901.below a (low N t) (x-1) + cnt a x := by
  have he : ((low N t).filter fun i => a i = x) = (univ.filter fun i => a i = x) := by
    ext i
    constructor
    · exact fun hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro hi
      have hx := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨h i hx,hx⟩
  have hb := below_lap a (low N t) x
  rw [he] at hb
  unfold cnt; omega

theorem AllLow.step (h : AllLow a t x) (hf : FiresAt a b x) :
    A282901.below b (low N t) x = A282901.below a (low N t) x - 1 := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,hs⟩ := hf
  rw [below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi])) (hr.trans (by rw [hj])) hs,
    hi, if_pos (And.intro rfl (h _ hj)), if_neg (by omega)]
  omega

theorem pair_iff {i j : Fin N} (hc : cnt a x = 2) (hij : i < j)
    (hi : a i = x) (hj : a j = x) (k : Fin N) :
    a k = x ↔ k = i ∨ k = j := by
  have e : ({i,j} : Finset (Fin N)) = (univ.filter fun r => a r = x) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      exact mem_filter.mpr ⟨mem_univ _,by rcases hz with rfl|rfl <;> assumption⟩
    · have a' : (#{i,j} : ℕ) = 2 := by simp [ne_of_lt hij]
      unfold cnt at hc; omega
  have h := Finset.ext_iff.mp e k
  simpa using h.symm

theorem allLow_of_right {i : Fin N} (hf : FiresAt a b x) (hc : cnt a x = 2)
    (h : i ∈ low N t) (hi : a i = x) (hi' : b i = x+1) : AllLow a t x := by
  obtain ⟨u,v,huv,hu,hv,hl,hr,hrest⟩ := hf
  have h' : i = v := by
    rcases (pair_iff hc huv hu hv i).mp hi with h'|h'
    · subst i; omega
    · exact h'
  subst i
  intro k hk
  rcases (pair_iff hc huv hu hv k).mp hk with hk|hk
  · subst k; rw [mem_low] at h ⊢; omega
  · subst k; exact h

namespace Run
variable {R : Run (2*m+1)} {i j : ℕ}

theorem fixed_chip (R : Run (2*m+1)) (hij : i ≤ j) (hj : j ≤ R.T)
    {a : Fin (2*m+1)} (ha : R.p i a = x) (he : remF m (R.p i) x = remF m (R.p j) x) :
    R.p j a = x := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j hle ih =>
    have hne := R.fixed_site hle (lt_add_one j) hj he
    have hf := R.move j hj
    rw [hf.rem,if_neg hne.symm,sub_zero] at he
    have hi := ih (by omega) he
    obtain ⟨u,v,_,hu,hv,_,_,hr⟩ := hf
    rw [hr a (by rintro rfl; omega) (by rintro rfl; omega),hi]

theorem fixed_cut (R : Run (2*m+1)) (hij : i ≤ j) (hj : j ≤ R.T)
    (h1 : remF m (R.p i) x = remF m (R.p j) x)
    (h2 : remF m (R.p i) (x+1) = remF m (R.p j) (x+1))
    (X : Finset (Fin (2*m+1))) : below (R.p j) X x = below (R.p i) X x := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hle ih =>
    have hne := R.fixed_site hle (lt_add_one j) hj h1
    have hne' := R.fixed_site hle (lt_add_one j) hj h2
    have hf := R.move j hj
    rw [hf.rem,if_neg hne.symm,sub_zero] at h1
    rw [hf.rem,if_neg hne'.symm,sub_zero] at h2
    have hi := ih (by omega) h1 h2
    obtain ⟨u,v,huv,hu,hv,hl,hr,hs⟩ := hf
    rw [below_step huv (hu.trans hv.symm) (hl.trans (by rw [hu])) (hr.trans (by rw [hv])) hs,
      hu, if_neg (by omega),if_neg (by omega),hi]; omega

theorem Event.step (he : R.Event x H i) :
    FiresAt (R.p i) (R.p (i+1)) x := by
  simpa only [he.2.1] using R.move i he.1

/-- When x fires earlier than x+1 in a layer, the right output of x
is still present at x+1 at the latter's firing time. -/
theorem along_right (a : R.Event x H i) (b : R.Event (x+1) H j) (hij : i < j)
    (h1 : remF m (R.p i) (x+1) = H) (h2 : remF m (R.p j) x = H-1)
    (hc : cnt (R.p i) x = 2) (hc' : cnt (R.p j) (x+1) = 2)
    (hl : AllLow (R.p j) t (x+1)) :
    AllLow (R.p i) t x ∧
    below (R.p j) (low _ t) (x+1) = below (R.p i) (low _ t) x + 1 := by
  have hy : remF m (R.p (i+1)) (x+1) = remF m (R.p j) (x+1) := by
    rw [a.step.rem,if_neg (by omega),sub_zero,h1,b.2.2]
  have he := R.fixed_cut (i:=i+1) hij b.1.le (a.after.trans h2.symm) hy (low _ t)
  obtain ⟨u,v,huv,hu,hv,hleft,hright,hrest⟩ := a.step
  have hv' := R.fixed_chip (i:=i+1) hij b.1.le hright hy
  have ht := allLow_of_right a.step hc (hl _ hv') hv hright
  have hh := hl.below
  rw [add_sub_cancel_right,he,ht.step a.step,hc'] at hh
  exact ⟨ht,by omega⟩

end Run
end A282901
end

/- Terminal -/
section
/-! The terminal diagonal counts each inversion once, assuming the diagonal
bound and the two forbidden adjacent slants.  Chip names and final ranks
are zero-based; the internal cuts have numbers 1 to 2*m. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {m : ℕ} {p : Config (2*m+1)}

def endQ (p : Config (2*m+1)) (i t : ℕ) : ℤ :=
  below p (low _ t) ((i:ℤ)-m-1)

def endM (p : Config (2*m+1)) (i t : ℕ) : ℤ :=
  (i:ℤ) + t - 2*endQ p i t

namespace Terminal

def rank (p : Config (2*m+1)) (j : Fin (2*m+1)) : ℕ := (p j + m).toNat

def pre (p : Config (2*m+1)) (i : ℕ) := univ.filter (fun j => p j ≤ (i:ℤ)-m-1)

theorem low_exact {N i : ℕ} (hi : i ≤ N) : (low N i).card = i := by
  have h : (low N i).image Fin.val = range i := by
    ext k
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_low.mp hj)
    · intro h
      have hk := mem_range.mp h
      exact mem_image.mpr ⟨⟨k,by omega⟩,mem_low.mpr hk,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,h,card_range]

theorem rank_eq (hp : Reach p) (j : Fin (2*m+1)) : (rank p j : ℤ) = p j + m := by
  have := abs_le.mp (support hp j)
  unfold rank; omega

theorem rank_le (hp : Reach p) (j : Fin (2*m+1)) : rank p j ≤ 2*m := by
  have := abs_le.mp (support hp j)
  have := rank_eq hp j
  omega

theorem mem_pre (hp : Reach p) {i : ℕ} {j : Fin (2*m+1)} :
    j ∈ pre p i ↔ rank p j < i := by
  have := rank_eq hp j
  simp only [pre,mem_filter,mem_univ,true_and]; omega

theorem pre_card (hp : Reach p) (hi : Function.Injective p) {i : ℕ} (h : i ≤ 2*m+1) :
    (pre p i).card = i := by
  by_cases hz : i = 0
  · subst i
    rw [show pre p 0 = ∅ by ext; simp [mem_pre hp],card_empty]
  have hh := leftCount_remF p (x:=(i:ℤ)-m-1) (abs_le.mpr (by omega))
  rw [stable_remF hp hi,stable_remF hp hi] at hh
  change ((pre p i).card : ℤ) = _ at hh
  omega

theorem endQ_eq (p : Config (2*m+1)) (i t : ℕ) :
    endQ p i t = ((low _ t ∩ pre p i).card : ℤ) := by
  have h : (low _ t).filter (fun j => p j ≤ (i:ℤ)-m-1) = low _ t ∩ pre p i := by
    ext j; simp [pre]
  rw [endQ,below,h]

theorem pre_succ (hp : Reach p) (hi : Function.Injective p) (j : Fin (2*m+1)) :
    pre p (rank p j+1) = insert j (pre p (rank p j)) := by
  ext x
  rw [mem_pre hp,mem_insert,mem_pre hp]
  have e : rank p x = rank p j ↔ x = j := by
    constructor
    · intro h; apply hi
      have := rank_eq hp j; have := rank_eq hp x; omega
    · rintro rfl; rfl
  rw [← e]; omega

theorem low_succ {N : ℕ} (j : Fin N) :
    low N (j.val+1) = insert j (low N j.val) := by
  ext x; rw [mem_low,mem_insert,mem_low,Fin.ext_iff]; omega

theorem diag_miss
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    {i : ℕ} (hl : 1 ≤ i) (hr : i ≤ 2*m) :
    (low _ i \ pre p i).card ≤ 1 := by
  have h := hd i hl hr
  rw [endM,endQ_eq] at h
  have a := card_sdiff_add_card_inter (low _ i) (pre p i)
  rw [low_exact (by omega)] at a
  omega

theorem no_both (hp : Reach p) (hi : Function.Injective p)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    (hfree : ∀ i : ℕ, 1 ≤ i → i < 2*m → endM p i i = 2 →
      endM p (i+1) (i+1) = 2 → endM p i (i+1) ≤ 1 ∨ endM p (i+1) i ≤ 1)
    (j : Fin (2*m+1)) :
    (low _ j.val ∩ pre p (rank p j)).card = min j.val (rank p j) := by
  have hle := rank_le hp j
  have hl := low_exact (N:=2*m+1) (i:=j.val) (by omega)
  have hr := pre_card hp hi (i:=rank p j) (by omega)
  have h1 : j ∉ pre p (rank p j) := by rw [mem_pre hp]; omega
  have h2 : j ∉ low (2*m+1) j.val := by simp
  rcases lt_trichotomy (rank p j) j.val with h|h|h
  · have hh := hd (rank p j+1) (by omega) (by omega)
    rw [endM,endQ_eq,pre_succ hp hi,
      inter_insert_of_notMem (show j ∉ low (2*m+1) (rank p j+1) by rw [mem_low]; omega)] at hh
    have hc : low (2*m+1) (rank p j+1) ∩ pre p (rank p j) ⊆
        low (2*m+1) j.val ∩ pre p (rank p j) := by
      intro x hx; simp only [mem_inter,mem_low] at hx ⊢; exact ⟨by omega,hx.2⟩
    have a := card_le_card hc
    have b : (low _ j.val ∩ pre p (rank p j)).card ≤ (pre p (rank p j)).card := card_le_card inter_subset_right
    omega
  · rw [h] at hr h1 ⊢
    rw [min_self]
    have a : (low _ j.val ∩ pre p j.val).card ≤ (low (2*m+1) j.val).card := card_le_card inter_subset_left
    by_contra bad
    have hb : j.val ≥ 1 := by omega
    have hp' := pre_succ hp hi j
    rw [h] at hp'
    have hq : endQ p (j.val+1) (j.val+1) = endQ p j.val j.val + 1 := by
      rw [endQ_eq,endQ_eq,hp',low_succ,← insert_inter_distrib,
        card_insert_of_notMem (by simp [h2])]
      simp
    have hq₁ : endQ p j.val (j.val+1) = endQ p j.val j.val := by
      rw [endQ_eq,endQ_eq,low_succ,insert_inter_of_notMem h1]
    have hq₂ : endQ p (j.val+1) j.val = endQ p j.val j.val := by
      rw [endQ_eq,endQ_eq,hp',inter_insert_of_notMem h2]
    have he := endQ_eq p j.val j.val
    have hb' : j.val < 2*m := by
      by_contra h'
      have hu : pre p (j.val+1) = univ := by
        ext x; rw [mem_pre hp]; have := rank_le hp x; simp; omega
      have hl' := endQ_eq p (j.val+1) (j.val+1)
      rw [hu,inter_univ,low_exact (by omega)] at hl'
      omega
    have hv := hd j.val hb hb'.le
    specialize hfree j.val hb hb'
    unfold endM at hv hfree
    omega
  · have hc := card_le_one.mp (diag_miss hd (i:=rank p j) (by omega) hle)
    have hh : j ∈ low _ (rank p j) \ pre p (rank p j) :=
      mem_sdiff.mpr ⟨mem_low.mpr h,h1⟩
    have hs : low _ j.val ⊆ pre p (rank p j) := by
      intro x hx
      by_contra he
      have h' := mem_low.mp hx
      have h'' := hc _ hh x (mem_sdiff.mpr ⟨mem_low.mpr (by omega),he⟩)
      subst x; omega
    rw [inter_eq_left.mpr hs,hl,min_eq_left h.le]

theorem row (hp : Reach p) (hi : Function.Injective p)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    (hfree : ∀ i : ℕ, 1 ≤ i → i < 2*m → endM p i i = 2 →
      endM p (i+1) (i+1) = 2 → endM p i (i+1) ≤ 1 ∨ endM p (i+1) i ≤ 1)
    (j : Fin (2*m+1)) :
    (univ.filter fun x => j < x ∧ p x < p j).card =
      ((Icc 1 (2*m)).filter fun i => j ∈ low _ i \ pre p i).card := by
  have hset : (univ.filter fun x => j < x ∧ p x < p j) =
      pre p (rank p j) \ low _ j.val := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Fin.lt_def,mem_sdiff,mem_pre hp,mem_low]
    have hx := rank_eq hp x
    have hj := rank_eq hp j
    have he : x.val = j.val → p x = p j := fun e => congrArg p (Fin.ext e)
    omega
  have cuts : ((Icc 1 (2*m)).filter fun i => j ∈ low _ i \ pre p i) =
      Ioc j.val (rank p j) := by
    ext i
    simp only [mem_filter,mem_Icc,mem_sdiff,mem_low,mem_pre hp,mem_Ioc]
    have := rank_le hp j
    omega
  rw [hset,cuts,Nat.card_Ioc,card_sdiff,no_both hp hi hd hfree,
    pre_card hp hi (show rank p j ≤ 2*m+1 by have := rank_le hp j; omega)]
  omega

theorem col (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    (i : ℕ) (h : i ∈ Icc 1 (2*m)) :
    (∑ j, if j ∈ low _ i \ pre p i then (1:ℕ) else 0) =
    if endM p i i = 2 then 1 else 0 := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp h
  rw [← card_filter,show univ.filter (fun j => j ∈ low _ i \ pre p i) =
      low _ i \ pre p i by ext; simp]
  have ha := card_sdiff_add_card_inter (low _ i) (pre p i)
  rw [low_exact (by omega)] at ha
  have hh := diag_miss hd hl hr
  rw [endM,endQ_eq]
  split_ifs <;> omega

end Terminal

theorem terminal (hp : Reach p) (hi : Function.Injective p)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    (hfree : ∀ i : ℕ, 1 ≤ i → i < 2*m → endM p i i = 2 →
      endM p (i+1) (i+1) = 2 → endM p i (i+1) ≤ 1 ∨ endM p (i+1) i ≤ 1) :
    inversionCount p = ((Finset.Icc 1 (2*m)).filter fun i => endM p i i = 2).card := by
  unfold inversionCount
  rw [card_filter,← univ_product_univ,sum_product]
  calc
    _ = ∑ j, ∑ i ∈ Icc 1 (2*m), if j ∈ low _ i \ Terminal.pre p i then (1:ℕ) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      exact (card_filter _ _).symm.trans ((Terminal.row hp hi hd hfree j).trans (card_filter _ _))
    _ = _ := by
      rw [sum_comm, card_filter]
      exact sum_congr rfl (Terminal.col hd)

end A282901
end

/- Logical -/
section
/-! A logical cut is read when the remaining counts at its two sites agree.
The set of chips across the cut is invariant throughout this interval. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m : ℕ} {H i x : ℤ}

def CutCross (m : ℕ) (H x : ℤ) : Prop := 0 ≤ H ∧ H-m ≤ x ∧ x < (m:ℤ)-H
def Internal (m : ℕ) (H i : ℤ) : Prop := 0 ≤ H ∧ H < i ∧ i < 2*(m:ℤ)+1-H

theorem cross_iff : CutCross m H x ↔ Internal m H ((m:ℤ)+x+1) := by
  unfold CutCross Internal; omega

theorem internal_iff : Internal m H i ↔ CutCross m H (i-m-1) := by
  unfold CutCross Internal; omega

theorem below_bound (a : Config N) (t : ℕ) (x : ℤ) :
    below a (low N t) x ≤ leftCount a x ∧ below a (low N t) x ≤ t := by
  have h1 := card_le_card (filter_subset_filter (fun i => a i ≤ x) (subset_univ (low N t)))
  have h2 := le_trans (card_le_card (filter_subset (fun i => a i ≤ x) (low N t))) (low_card_le N t)
  unfold below leftCount; omega

theorem below_complement (a : Config N) {t : ℕ} (ht : t ≤ N) (x : ℤ) :
    below (mirror a) (low N (N-t)) (-x-1) =
      (N:ℤ)-t-leftCount a x+below a (low N t) x := by
  have h := mirror_tail a ht (-x-1)
  rw [show -(-x-1)-1=x by omega] at h
  have e := tail_below (mirror a) (low N (N-t)) (-x-1)
  rw [Terminal.low_exact (by omega)] at e
  omega

namespace Run
variable {R : Run (2*m+1)} {k : ℕ}

noncomputable def read (R : Run (2*m+1)) (H x : ℤ) : ℕ :=
  if H = 0 then R.T else min (R.time H x) (R.time H (x+1))

noncomputable def layerQ (R : Run (2*m+1)) (H i : ℤ) (t : ℕ) : ℤ :=
  below (R.p (R.read H (i-m-1))) (low _ t) (i-m-1)

noncomputable def layerM (R : Run (2*m+1)) (H i : ℤ) (t : ℕ) : ℤ :=
  i+t-2*R.layerQ H i t

@[simp] theorem endQ_eq (R : Run (2*m+1)) (i t : ℕ) :
    R.layerQ 0 i t = endQ (R.p R.T) i t := rfl

@[simp] theorem endM_eq (R : Run (2*m+1)) (i t : ℕ) :
    R.layerM 0 i t = endM (R.p R.T) i t := rfl

theorem read_correct (R : Run (2*m+1)) (hc : CutCross m H x) :
    R.read H x ≤ R.T ∧ remF m (R.p (R.read H x)) x = H ∧
    remF m (R.p (R.read H x)) (x+1) = H := by
  unfold read
  by_cases hh : H = 0
  · subst H; simp [stable_remF (R.reach le_rfl) R.stable]
  rw [if_neg hh]
  unfold CutCross at hc
  have h1 : OnLayer m H x := onLayer_bounds.mpr (by omega)
  have h2 : OnLayer m H (x+1) := onLayer_bounds.mpr (by omega)
  have e1 := R.time_event h1
  have e2 := R.time_event h2
  rcases le_total (R.time H x) (R.time H (x+1)) with h|h
  · rw [min_eq_left h]
    have hb := (e2.before_iff e1.1.le).mp h
    have hs := e1.shape h1
    exact ⟨e1.1.le,e1.2.2,by omega⟩
  · rw [min_eq_right h]
    have hb := (e1.before_iff e2.1.le).mp h
    have hs := e2.shape h2
    rw [add_sub_cancel_right] at hs
    exact ⟨e2.1.le,by omega,e2.2.2⟩

theorem read_eq (R : Run (2*m+1)) (hc : CutCross m H x) (hk : k ≤ R.T)
    (h1 : remF m (R.p k) x = H) (h2 : remF m (R.p k) (x+1) = H)
    (X : Finset (Fin (2*m+1))) :
    below (R.p (R.read H x)) X x = below (R.p k) X x := by
  obtain ⟨hn,he,he'⟩ := R.read_correct hc
  rcases le_total k (R.read H x) with h|h
  · exact R.fixed_cut h hn (h1.trans he.symm) (h2.trans he'.symm) X
  · exact (R.fixed_cut h hk (he.trans h1.symm) (he'.trans h2.symm) X).symm

theorem layerQ_eq (R : Run (2*m+1)) (hc : CutCross m H x) (hk : k ≤ R.T)
    (h1 : remF m (R.p k) x = H) (h2 : remF m (R.p k) (x+1) = H)
    (t : ℕ) : R.layerQ H ((m:ℤ)+x+1) t = below (R.p k) (low _ t) x := by
  unfold layerQ
  rw [show (m:ℤ)+x+1-m-1=x by omega]
  exact R.read_eq hc hk h1 h2 _

theorem layerQ_at (R : Run (2*m+1)) (hc : Internal m H i) (hk : k ≤ R.T)
    (ho : i = (m:ℤ)+x+1)
    (h1 : remF m (R.p k) x = H) (h2 : remF m (R.p k) (x+1) = H)
    (t : ℕ) : R.layerQ H i t = below (R.p k) (low _ t) x := by
  subst i; exact R.layerQ_eq (cross_iff.mpr hc) hk h1 h2 t

theorem cut_size (R : Run (2*m+1)) (hc : Internal m H i) :
    leftCount (R.p (R.read H (i-m-1))) (i-m-1) = i := by
  have h := R.read_correct (internal_iff.mp hc)
  unfold Internal at hc
  rw [leftCount_remF _ (abs_le.mpr (by omega)),h.2.2,h.2.1]; omega

theorem layerM_lb (R : Run (2*m+1)) (hc : Internal m H i) (t : ℕ) :
    |i-t| ≤ R.layerM H i t := by
  have h := below_bound (R.p (R.read H (i-m-1))) t (i-m-1)
  rw [R.cut_size hc] at h
  unfold layerM layerQ
  exact abs_le.mpr (by omega)

theorem layerQ_reflect (R : Run (2*m+1)) (hc : Internal m H i) {t : ℕ} (ht : t ≤ 2*m+1) :
    R.reflect.layerQ H (2*(m:ℤ)+1-i) (2*m+1-t) =
    (2*(m:ℤ)+1)-t-i+R.layerQ H i t := by
  have he := R.read_correct (internal_iff.mp hc)
  have hr := R.reach he.1
  have hy := R.reflect.layerQ_at (x:= -(i-m-1)-1) (i:=2*(m:ℤ)+1-i)
    (k:=R.read H (i-m-1)) (H:=H)
    (by unfold Internal at *; omega) he.1 (by omega)
    (by rw [reflect_p,remF_mirror hr,show -(-(i-m-1)-1) = i-m-1+1 by omega,he.2.2])
    (by rw [reflect_p,remF_mirror hr,sub_add_cancel,neg_neg,he.2.1]) (2*m+1-t)
  rw [hy,reflect_p,below_complement _ ht,R.cut_size hc]
  unfold layerQ; omega

theorem layerM_reflect (R : Run (2*m+1)) (hc : Internal m H i) {t : ℕ} (ht : t ≤ 2*m+1) :
    R.reflect.layerM H (2*(m:ℤ)+1-i) (2*m+1-t) = R.layerM H i t := by
  unfold layerM
  rw [R.layerQ_reflect hc ht]; omega

end Run
end A282901
end

/- Sweep -/
section
/-! The exact left sweep recurrence obtained directly from physical events. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m t : ℕ} {a b : Config N} {x H z : ℤ}

theorem below_mono (p : Config N) (X : Finset (Fin N)) (x : ℤ) :
    below p X (x-1) ≤ below p X x := by
  have e := below_lap p X x; omega

theorem below_cap (p : Config N) (X : Finset (Fin N)) (x : ℤ) :
    below p X x - below p X (x-1) ≤ cnt p x := by
  rw [below_lap]
  unfold cnt
  exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ X))

theorem allLow_cap (p : Config N) (t : ℕ) (x : ℤ) (hl : ¬ AllLow p t x) :
    below p (low N t) x - below p (low N t) (x-1) < cnt p x := by
  rw [below_lap]
  unfold cnt
  apply Int.ofNat_lt.mpr
  apply card_lt_card
  refine ⟨filter_subset_filter _ (subset_univ _),?_⟩
  intro h
  apply hl
  intro i hi
  exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).1

/-- A comparison sends the smaller chip left and the larger chip right.
The new cut carries all available lows up to capacity A+1. -/
theorem pair_transport (hf : FiresAt a b x) (hc : cnt a x = 2)
    {A : ℤ} (hp : below a (low N t) (x-1) ≤ A)
    (hh : below a (low N t) (x-1) < A → ¬ AllLow a t x) :
    below b (low N t) (x-1) = below b (low N t) x ∧
    below b (low N t) x = min (A+1) (below a (low N t) x) ∧
    (below b (low N t) x < A+1 → ∃ j, b j = x+1 ∧ j ∉ low N t) := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,hs⟩ := hf
  have step (y : ℤ) := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
    (hr.trans (by rw [hj])) hs (low N t) y
  have h1 := step (x-1)
  have h2 := step x
  rw [hi,sub_add_cancel] at h1
  rw [hi] at h2
  have hn := below_mono a (low N t) x
  have hx := below_cap a (low N t) x
  by_cases h : j ∈ low N t
  · have hlo := allLow_of_right (i:=j) (a:=a) (b:=b) (x:=x)
      ⟨i,j,hij,hi,hj,hl,hr,hs⟩ hc h hj hr
    have hd := hlo.below
    have he : below a (low N t) (x-1) = A := by by_contra! hne; exact hh (by omega) hlo
    have hi' := hlo i hi
    simp only [h,hi',and_true] at h1 h2
    split_ifs at h1 h2 <;> omega
  have hz : ¬ AllLow a t x := fun ha => h (ha _ hj)
  have hle := allLow_cap a t x hz
  refine ⟨?_,?_,fun _ => ⟨j,hr,h⟩⟩
  · by_cases h' : i ∈ low N t
    · have he : 0 < below a (low N t) x - below a (low N t) (x-1) := by
        rw [below_lap]
        exact_mod_cast (card_pos.mpr ⟨i,mem_filter.mpr ⟨h',hi⟩⟩ : 0 < #((low N t).filter fun k => a k = x))
      simp only [h,h',and_true,and_false,if_false] at h1 h2
      split_ifs at h1 <;> omega
    · have he : ((low N t).filter fun k => a k = x) = ∅ := by
        refine filter_eq_empty_iff.mpr ?_
        intro k hk hke
        rcases (pair_iff hc hij hi hj k).mp hke with rfl|rfl <;> contradiction
      have hd := below_lap a (low N t) x
      rw [he,card_empty] at hd
      simp only [h,h',and_false,if_false] at h1 h2
      omega
  · simp only [h,and_false,if_false] at h2
    split_ifs at h2 <;> omega

namespace Run
variable {R : Run (2*m+1)}

noncomputable def lowIn (R : Run (2*m+1)) (H x : ℤ) (t : ℕ) : ℤ :=
  below (R.p (R.time H x)) (low _ t) (x-1)

noncomputable def leftQ (R : Run (2*m+1)) (H : ℤ) (t : ℕ) : ℤ :=
  R.lowIn H (H-m) t

noncomputable def leftM (R : Run (2*m+1)) (H : ℤ) (t : ℕ) : ℤ :=
  H-1+t-2*R.leftQ H t

noncomputable def capLeft (R : Run (2*m+1)) (H x : ℤ) (t : ℕ) :=
  R.leftQ H t + (x-(H-m))

structure Fed (R : Run (2*m+1)) (H x : ℤ) (t : ℕ) : Prop where
  cap : R.lowIn H x t ≤ R.capLeft H x t
  held : R.lowIn H x t < R.capLeft H x t → ¬ AllLow (R.p (R.time H x)) t x
  exactIn : H-m < x → R.lowIn H x t =
    min (R.capLeft H x t) (R.layerQ H ((m:ℤ)+x) t)

theorem fed_initial (R : Run (2*m+1)) (H : ℤ) (t : ℕ) : R.Fed H (H-m) t := by
  constructor
  · simp [capLeft,leftQ]
  · simp [capLeft,leftQ]
  · intro h; omega

theorem Turning.fed (hz : R.Turning H z) (t : ℕ) (hl : H-m ≤ x) (hr : x ≤ z) :
    R.Fed H x t := by
  have bz := onLayer_bounds.mp hz.layer
  induction x, hl using Int.leInduction with
  | base => exact R.fed_initial H t
  | succ x hx ih =>
    have hfed := ih (by omega)
    have ha : OnLayer m H x := onLayer_bounds.mpr (by omega)
    have hb : OnLayer m H (x+1) := onLayer_bounds.mpr (by omega)
    have ea := R.time_event ha
    have eb := R.time_event hb
    have hs := hz.left_shape ha (by omega)
    have ho := hz.left x hx (by omega)
    have hy : remF m (R.p (R.time H x+1)) (x+1) = H := by
      rw [ea.step.rem,if_neg (by omega),sub_zero,hs.2.1]
    have hhold : remF m (R.p (R.time H (x+1))) x = H-1 := by
      have hc := (ea.before_iff eb.1.le).not.mp (not_le.mpr ho)
      have hc' := eb.shape hb
      rw [add_sub_cancel_right] at hc'; omega
    have hbelow : R.lowIn H (x+1) t = below (R.p (R.time H x+1)) (low _ t) x := by
      unfold lowIn
      rw [add_sub_cancel_right]
      exact R.fixed_cut (i:=R.time H x+1) ho eb.1.le (ea.after.trans hhold.symm)
        (hy.trans eb.2.2.symm) _
    have hsweep := pair_transport ea.step hs.2.2 hfed.cap hfed.held
    have he : R.capLeft H (x+1) t = R.capLeft H x t+1 := by unfold capLeft; omega
    constructor
    · rw [hbelow,he,hsweep.2.1]; exact min_le_left ..
    · intro h
      rw [hbelow,he] at h
      obtain ⟨j,hj,hne⟩ := hsweep.2.2 h
      have hh := R.fixed_chip (i:=R.time H x+1) ho eb.1.le hj (hy.trans eb.2.2.symm)
      exact fun hl => hne (hl j hh)
    · intro _
      rw [hbelow,he,hsweep.2.1,show (m:ℤ)+(x+1) = m+x+1 by omega,
        R.layerQ_eq (by unfold CutCross; omega) ea.1.le ea.2.2 hs.2.1]

/-- Output of a physical two-chip comparison at x. This includes
the inner compensating cut of a right-missing layer. -/
theorem Turning.compare_Q (hz : R.Turning H z) (hx : OnLayer m H x)
    (hxz : x ≤ z) (hc : cnt (R.p (R.time H x)) x = 2)
    (hl : remF m (R.p (R.time H x)) (x-1) = H-1) (t : ℕ) :
    R.layerQ (H-1) ((m:ℤ)+x) t =
      min (R.capLeft H x t + 1) (below (R.p (R.time H x)) (low _ t) x) := by
  have h := onLayer_bounds.mp hx
  have e := R.time_event hx
  have hf := hz.fed t h.2.1 hxz
  have hp := pair_transport e.step hc hf.cap hf.held
  rw [R.layerQ_at (k:=R.time H x+1) (x:=x-1) (by unfold Internal;omega) e.1
    (by omega) (by rw [e.step.rem,if_neg (by omega),sub_zero,hl])
    (by rw [sub_add_cancel,e.after]),hp.1,hp.2.1]

theorem Turning.left_sweep (hz : R.Turning H z) (hl : H-m ≤ x) (hr : x < z) (t : ℕ) :
    R.layerM (H-1) ((m:ℤ)+x) t =
      max (R.leftM H t - ((m:ℤ)+x-(H-1))) (R.layerM H ((m:ℤ)+x+1) t - 1) := by
  have h := onLayer_bounds.mp hz.layer
  have hx : OnLayer m H x := onLayer_bounds.mpr (by omega)
  have e := R.time_event hx
  have hs := hz.left_shape hx hr
  unfold layerM
  rw [hz.compare_Q hx hr.le hs.2.2 hs.1,
      R.layerQ_eq (by unfold CutCross; omega) e.1.le e.2.2 hs.2.1]
  unfold capLeft leftM
  omega

theorem Turning.reflect (hz : R.Turning H z) : R.reflect.Turning H (-z) := by
  have hb := onLayer_bounds.mp hz.layer
  refine ⟨onLayer_bounds.mpr (by omega),?_,?_,?_⟩
  · intro x hx
    have hx' : OnLayer m H (-x) := by
      have := onLayer_bounds.mp hx; exact onLayer_bounds.mpr (by omega)
    have e := R.reflect_time hx'
    rw [neg_neg] at e
    rw [e,R.reflect_time hz.layer]
    exact hz.last _ hx'
  · intro x hx h
    have h1 := R.reflect_time (x:= -x) (H:=H) (onLayer_bounds.mpr (by omega))
    have h2 := R.reflect_time (x:= -x-1) (H:=H) (onLayer_bounds.mpr (by omega))
    rw [neg_neg] at h1
    rw [show -(-x-1)=x+1 by omega] at h2
    rw [h1,h2]; exact hz.right _ (by omega) (by omega)
  · intro x h hx
    have h1 := R.reflect_time (x:= -x) (H:=H) (onLayer_bounds.mpr (by omega))
    have h2 := R.reflect_time (x:= -x+1) (H:=H) (onLayer_bounds.mpr (by omega))
    rw [neg_neg] at h1
    rw [show -(-x+1)=x-1 by omega] at h2
    rw [h1,h2]; exact hz.left _ (by omega) (by omega)

@[simp] theorem reflect_reflect (R : Run N) : R.reflect.reflect = R := by
  cases R
  simp [reflect]

noncomputable def rightM (R : Run (2*m+1)) (H : ℤ) (t : ℕ) : ℤ :=
  R.reflect.leftM H (2*m+1-t)

theorem Turning.right_sweep (hz : R.Turning H z) (hl : z < x) (hr : x ≤ (m:ℤ)-H)
    (ht : t ≤ 2*m+1) :
    R.layerM (H-1) ((m:ℤ)+x+1) t =
      max (R.rightM H t - (2*(m:ℤ)+1-(H-1)-((m:ℤ)+x+1)))
          (R.layerM H ((m:ℤ)+x) t - 1) := by
  have hb := onLayer_bounds.mp hz.layer
  have h1 := R.layerM_reflect (i:=(m:ℤ)+x+1) (H:=H-1) (by unfold Internal; omega) ht
  have h2 := R.layerM_reflect (i:=(m:ℤ)+x) (H:=H) (by unfold Internal; omega) ht
  rw [show 2*(m:ℤ)+1-(m+x+1) = (m:ℤ)+ -x by omega] at h1
  rw [show 2*(m:ℤ)+1-(m+x) = (m:ℤ)+ -x+1 by omega] at h2
  rw [←h1,hz.reflect.left_sweep (by omega) (by omega),h2]
  unfold rightM
  omega

end Run
end A282901
end

/- Peak -/
section
/-! One peak cut obeys the perfect-comparison formula at every threshold;
the other is adjacent to it. -/
open Finset OMA.S_oeis_a282901
namespace A282901
variable {N m t : ℕ} {x H z : ℤ} {a b : Config N}

/-- The least label at the firing station was sent to the left. -/
def MinSent (a b : Config N) (x : ℤ) :=
  ∃ i, a i = x ∧ b i = x-1 ∧ ∀ j, a j = x → i ≤ j

theorem min_or_max_sent (hf : FiresAt a b x) (hc : cnt a x = 3) :
    MinSent a b x ∨ MinSent (mirror a) (mirror b) (-x) := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,hs⟩ := hf
  by_cases h : ∀ k, a k = x → i ≤ k
  · exact Or.inl ⟨i,hi,hl,h⟩
  push Not at h
  obtain ⟨k,hk,hki⟩ := h
  refine Or.inr ⟨j.rev,by simp [mirror,hj],by simp [mirror,hr]; omega,?_⟩
  intro l he
  rw [mirror,neg_inj] at he
  by_contra! hlt
  have hjl : j < l.rev := by simpa using Fin.rev_lt_rev.mpr hlt
  have hsub : ({k,i,j,l.rev} : Finset (Fin N)) ⊆ (univ.filter fun v => a v = x) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    exact mem_filter.mpr ⟨mem_univ _,by rcases hv with rfl|rfl|rfl|rfl <;> assumption⟩
  have hs' : (#{k,i,j,l.rev} : ℕ) = 4 := by
    simp [ne_of_lt hki,ne_of_lt hij,ne_of_lt hjl,ne_of_lt (hki.trans hij),
      ne_of_lt (hij.trans hjl),ne_of_lt (hki.trans (hij.trans hjl))]
  have hd := card_le_card hsub
  unfold cnt at hc; omega

theorem min_sent_Q (hf : FiresAt a b x) (hs : MinSent a b x) {B : ℤ}
    (hb : below a (low _ t) x ≤ B)
    (hh : below a (low _ t) x < B → ∃ j, a j = x ∧ j ∈ low N t) :
    below b (low _ t) (x-1) = min (below a (low _ t) (x-1)+1) B := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,hrest⟩ := hf
  obtain ⟨k,hk,hk',hle⟩ := hs
  have hki : k = i := by
    by_contra hne
    have hkj : k ≠ j := by rintro rfl; omega
    rw [hrest _ hne hkj,hk] at hk'; omega
  subst k
  have he := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
    (hr.trans (by rw [hj])) hrest (low _ t) (x-1)
  rw [hi, sub_add_cancel] at he
  by_cases hc : i ∈ low N t
  · have hpos : 0 < below a (low _ t) x - below a (low _ t) (x-1) := by
      rw [below_lap]
      exact_mod_cast (card_pos.mpr ⟨i,mem_filter.mpr ⟨hc,hi⟩⟩ :
        0 < #((low N t).filter fun z => a z = x))
    rw [if_pos ⟨rfl,hc⟩,if_neg (by omega)] at he
    omega
  · have empty : ∀ j, a j = x → j ∉ low N t := by
      intro j he hj'
      have := hle j he
      rw [mem_low] at hj' hc
      omega
    have e : ((low N t).filter fun k => a k = x) = ∅ :=
      filter_eq_empty_iff.mpr (fun j hj' hjx => empty j hjx hj')
    have h0 := below_lap a (low _ t) x
    rw [e,card_empty] at h0
    have hn : below a (low _ t) x = B := by
      by_contra! hne; obtain ⟨j,he',hj'⟩ := hh (by omega); exact empty j he' hj'
    rw [if_neg (fun h => hc h.2),if_neg (by omega)] at he
    omega

namespace Run
variable {R : Run (2*m+1)}

noncomputable def rightQ (R : Run (2*m+1)) (H : ℤ) (t : ℕ) :=
  R.reflect.leftQ H (2*m+1-t) + t + 1 - H

theorem rightM_eq (R : Run (2*m+1)) (H : ℤ) (t : ℕ) (ht : t ≤ 2*m+1) :
    R.rightM H t = (2*(m:ℤ)+1-(H-1))+t - 2*R.rightQ H t := by
  unfold rightM rightQ leftM; omega

def Peak (R : Run (2*m+1)) (H z : ℤ) : Prop :=
  R.Turning H z ∧ cnt (R.p (R.time H z)) z = 3

theorem Peak.shape (h : R.Peak H z) :
    remF m (R.p (R.time H z)) (z-1) = H-1 ∧
    remF m (R.p (R.time H z)) (z+1) = H-1 := by
  have hs := h.1.shape
  have := h.2; omega

theorem Peak.reflect (h : R.Peak H z) : R.reflect.Peak H (-z) := by
  refine ⟨h.1.reflect,?_⟩
  have e := R.time_event h.1.layer
  have hv := abs_le.mp (show |z| ≤ (m:ℤ) by
    have := onLayer_iff.mp h.1.layer; omega)
  rw [cnt_inside _ (by rw [abs_neg];exact abs_le.mpr hv),R.reflect_time h.1.layer,reflect_p]
  simp only [remF_mirror (R.reach e.1.le),neg_neg,show -(-z-1)=z+1 by omega,
    show -(-z+1)=z-1 by omega,e.2.2,h.shape.1,h.shape.2]
  omega

theorem Peak.received_right (h : R.Peak H z) (ht : t ≤ 2*m+1) :
    below (R.p (R.time H z)) (low _ t) z ≤ R.rightQ H t ∧
    (below (R.p (R.time H z)) (low _ t) z < R.rightQ H t →
      ∃ j, R.p (R.time H z) j = z ∧ j ∈ low _ t) := by
  have e := R.time_event h.1.layer
  have he : leftCount (R.p (R.time H z)) z = (m:ℤ)+z+2 := by
    rw [leftCount_remF _ (by have := onLayer_iff.mp h.1.layer; omega),e.2.2,h.shape.2]
    omega
  have hb := onLayer_bounds.mp h.1.layer
  have hf := h.1.reflect.fed (2*m+1-t) (x:=-z) (by omega) le_rfl
  have heq : R.reflect.lowIn H (-z) (2*m+1-t) =
      ((2*m+1:ℕ):ℤ)-t-((m:ℤ)+z+2)+below (R.p (R.time H z)) (low _ t) z := by
    rw [lowIn, R.reflect_time h.1.layer,reflect_p,below_complement _ ht,he]
  have hc := hf.cap
  rw [heq,capLeft] at hc
  unfold rightQ
  refine ⟨by omega,?_⟩
  intro hh
  have hh' := hf.held (by rw [heq,capLeft]; omega)
  rw [R.reflect_time h.1.layer,reflect_p] at hh'
  unfold AllLow at hh'
  push Not at hh'
  obtain ⟨j,hj,hj'⟩ := hh'
  rw [mirror,neg_inj] at hj
  rw [mem_low] at hj'
  exact ⟨j.rev,hj,by rw [mem_low,Fin.val_rev]; omega⟩

theorem Peak.leftQ (h : R.Peak H z) (ht : t ≤ 2*m+1)
    (hg : MinSent (R.p (R.time H z)) (R.p (R.time H z+1)) z) :
    R.layerQ (H-1) ((m:ℤ)+z) t = min (R.lowIn H z t+1) (R.rightQ H t) := by
  have e := R.time_event h.1.layer
  have hb := onLayer_bounds.mp h.1.layer
  have hc := h.received_right ht
  rw [R.layerQ_at (k:=R.time H z+1) (x:=z-1) (by unfold Internal; omega) e.1
    (by omega) (by rw [e.step.rem,if_neg (by omega),sub_zero,h.shape.1])
    (by rw [sub_add_cancel,e.after])]
  exact min_sent_Q e.step hg hc.1 hc.2

/-- The exact maximum for a sorted peak port at input height H. -/
noncomputable def formula (R : Run (2*m+1)) (H i : ℤ) (t : ℕ) : ℤ :=
  let fromEnds := max (R.leftM H t - (i-(H-1)))
                     (R.rightM H t - ((2*(m:ℤ)+1-(H-1))-i))
  if H < i ∧ i < 2*(m:ℤ)+1-H then max fromEnds (R.layerM H i t-2) else fromEnds

theorem formula_reflect (R : Run (2*m+1)) {i : ℤ} (hH : 0 ≤ H) (ht : t ≤ 2*m+1) :
    R.reflect.formula H (2*(m:ℤ)+1-i) (2*m+1-t) = R.formula H i t := by
  have he : R.reflect.rightM H (2*m+1-t) = R.leftM H t := by
    rw [rightM,reflect_reflect,Nat.sub_sub_self ht]
  unfold formula
  rw [he,← show R.rightM H t = R.reflect.leftM H (2*m+1-t) from rfl]
  by_cases hc : H < i ∧ i < 2*(m:ℤ)+1-H
  · have hu := R.layerM_reflect (i:=i) (H:=H) ⟨hH,hc⟩ ht
    dsimp only
    rw [hu,if_pos (by omega),if_pos hc]; omega
  dsimp only
  rw [if_neg (by omega),if_neg hc]; omega

theorem Peak.left_formula (h : R.Peak H z) (ht : t ≤ 2*m+1)
    (hg : MinSent (R.p (R.time H z)) (R.p (R.time H z+1)) z) :
    R.layerM (H-1) ((m:ℤ)+z) t = R.formula H ((m:ℤ)+z) t := by
  have hb := onLayer_bounds.mp h.1.layer
  have hf := h.1.fed t hb.2.1 le_rfl
  rw [layerM,h.leftQ ht hg,formula]
  rw [rightM_eq _ _ _ ht,leftM]
  rcases hb.2.1.eq_or_lt with h0|h0
  · have he : R.lowIn H z t = R.leftQ H t := by rw [Run.leftQ,h0]
    rw [if_neg (by omega),he]; omega
  · rw [if_pos (by omega),hf.exactIn h0,capLeft,layerM]
    omega

theorem Peak.right_formula (h : R.Peak H z) (ht : t ≤ 2*m+1)
    (hg : MinSent (mirror (R.p (R.time H z))) (mirror (R.p (R.time H z+1))) (-z)) :
    R.layerM (H-1) ((m:ℤ)+z+1) t = R.formula H ((m:ℤ)+z+1) t := by
  have hb := onLayer_bounds.mp h.1.layer
  have hf := h.reflect.left_formula (t:=2*m+1-t) (by omega) (by
    rw [R.reflect_time h.1.layer,reflect_p,reflect_p]; exact hg)
  rw [show (m:ℤ)+ -z = 2*(m:ℤ)+1-(m+z+1) by omega, R.formula_reflect (by omega) ht,
      R.layerM_reflect (by unfold Internal; omega) ht] at hf
  exact hf

theorem Peak.one_perfect (h : R.Peak H z) :
    (∀ t, t ≤ 2*m+1 → R.layerM (H-1) ((m:ℤ)+z) t = R.formula H ((m:ℤ)+z) t) ∨
    (∀ t, t ≤ 2*m+1 → R.layerM (H-1) ((m:ℤ)+z+1) t = R.formula H ((m:ℤ)+z+1) t) := by
  rcases min_or_max_sent (R.time_event h.1.layer).step h.2 with hg|hg
  · exact Or.inl (fun _ ht => h.left_formula ht hg)
  · exact Or.inr (fun _ ht => h.right_formula ht hg)

theorem Peak.gap (h : R.Peak H z) (t : ℕ) :
    |R.layerM (H-1) ((m:ℤ)+z+1) t - R.layerM (H-1) ((m:ℤ)+z) t| = 1 := by
  have e := R.time_event h.1.layer
  have hb := onLayer_bounds.mp h.1.layer
  have hl : remF m (R.p (R.time H z+1)) (z-1) = H-1 := by
    rw [e.step.rem,if_neg (by omega),sub_zero,h.shape.1]
  have hr : remF m (R.p (R.time H z+1)) (z+1) = H-1 := by
    rw [e.step.rem,if_neg (by omega),sub_zero,h.shape.2]
  have hc : cnt (R.p (R.time H z+1)) z = 1 := by
    rw [cnt_inside _ (abs_le.mpr (by omega)),hl,hr,e.after]; omega
  have ha := below_cap (R.p (R.time H z+1)) (low _ t) z
  have hd := below_mono (R.p (R.time H z+1)) (low _ t) z
  rw [hc] at ha
  unfold layerM
  rw [R.layerQ_eq (by unfold CutCross;omega) e.1 e.after hr,
      R.layerQ_at (k:=R.time H z+1) (x:=z-1) (by unfold Internal;omega) e.1
        (by omega) hl (by rw [sub_add_cancel,e.after])]
  generalize below (R.p (R.time H z+1)) (low _ t) z = a at *
  generalize below (R.p (R.time H z+1)) (low _ t) (z-1) = b at *
  rw [abs_eq (by omega)]; omega

end Run
end A282901
end

/- Chain -/
section
/-! Terminal counting by non-peak descendants (I.7, II.2).
For each output height H only the two consecutive cuts P H and P H + 1 are new.
For all other cuts their terminal descendants are fixed independent of the colour.
An active cut is only ever needed at the threshold of its terminal descendant.
This version permits excluding arbitrary levels from the count. -/

open OMA.S_oeis_a282901 Finset
namespace A282901.Chain
variable {m : ℕ} {p : Config (2*m+1)}

abbrev Pivot := ℤ → ℤ

/-- Transport a cut from input height H+1 to output height H. -/
def slide (P : Pivot) (H i : ℤ) := if i ≤ P H then i-1 else i+1

/-- Final descendant of a cut at height h. -/
def finish (P : Pivot) : ℕ → ℤ → ℤ
  | 0, i => i
  | h+1, i => finish P h (slide P h i)

variable {P : Pivot} {H i j : ℤ} {h t u : ℕ}

@[simp] theorem finish_zero (P : Pivot) (i : ℤ) : finish P 0 i = i := rfl

theorem finish_succ (P : Pivot) (h : ℕ) (i : ℤ) :
    finish P (h+1) i = finish P h (slide P h i) := rfl

theorem finish_left (hl : i < P h) :
    finish P (h+1) (i+1) = finish P h i := by
  rw [finish_succ,slide,if_pos (by omega),add_sub_cancel_right]

theorem finish_right (hr : P h + 1 < i) :
    finish P (h+1) (i-1) = finish P h i := by
  rw [finish_succ,slide,if_neg (by omega),sub_add_cancel]

theorem slide_gap (P : Pivot) (H : ℤ) (hij : i ≤ j) :
    j-i ≤ slide P H j - slide P H i := by
  unfold slide; split_ifs <;> omega

theorem finish_gap (P : Pivot) (h : ℕ) (hij : i ≤ j) :
    j-i ≤ finish P h j - finish P h i := by
  induction h generalizing i j with
  | zero => exact le_rfl
  | succ h ih =>
    have hx := slide_gap P h hij
    rw [finish_succ,finish_succ]
    exact hx.trans (ih (by omega))

theorem finish_mono (P : Pivot) (h : ℕ) : StrictMono (finish P h) := by
  intro i j hij
  have := finish_gap P h hij.le
  omega

theorem finish_lt : finish P h i < finish P h j ↔ i < j :=
  (finish_mono _ _).lt_iff_lt

theorem finish_band (P : Pivot) (h : ℕ) (i : ℤ) :
    |finish P h i - i| ≤ (h:ℤ) := by
  induction h generalizing i with
  | zero => simp
  | succ h ih =>
    have hx := abs_le.mp (ih (slide P h i))
    rw [finish_succ,abs_le]
    unfold slide at *
    split_ifs at * <;> omega

theorem trace_bounds (hi : (h:ℤ) < i) (hj : i < (2*m+1:ℤ)-h)
    (he : finish P h i = t) : 1 ≤ t ∧ t ≤ 2*m ∧ |i-(t:ℤ)| ≤ (h:ℤ) := by
  have hb := abs_le.mp (finish_band P h i)
  rw [abs_le]; omega

/-- A right barrier ending strictly to the right of t protects the traced cut. -/
theorem barrier_right (he : finish P h i = t) (hz : (t:ℤ) < finish P h j) :
    i < j := finish_lt.mp (he ▸ hz : finish P h i < finish P h j)

theorem barrier_left (he : finish P h i = t) (hz : finish P h j < (t:ℤ)) :
    j < i := finish_lt.mp (he ▸ hz : finish P h j < finish P h i)

/-- Two barriers born at unequal heights separate by at least their initial
gap minus the time available to the older one before the second birth. -/
theorem finish_separation (P : Pivot) (hh : h ≤ t)
    (hi : i ≤ j - ((t:ℤ)-h)) :
    j-i-((t:ℤ)-h) ≤ finish P t j - finish P h i := by
  induction t, hh using Nat.le_induction generalizing j with
  | base =>
    have a := finish_gap P h (i:=i) (j:=j) (by omega)
    omega
  | succ t ht ih =>
    have a : j-1 ≤ slide P t j := by unfold slide; split <;> omega
    specialize ih (j:=slide P t j) (by omega)
    rw [finish_succ]
    omega

/-- The two fresh cuts can have arbitrary data.  We require only that they
cannot both be active at their own final descendants.  An exception at any
other threshold does not enter this interface. -/
structure Data (m : ℕ) where
  pivot : Pivot
  active : ℤ → ℤ → ℕ → Prop
  inner : ∀ {H i : ℤ} {t : ℕ}, active H i t → H < i ∧ i < (2*m+1:ℤ)-H
  left : ∀ {h : ℕ} {i : ℤ} {t : ℕ}, h < m → finish pivot h i = t →
    active h i t → i < pivot h → active ((h:ℤ)+1) (i+1) t
  right : ∀ {h : ℕ} {i : ℤ} {t : ℕ}, h < m → finish pivot h i = t →
    active h i t → pivot h + 1 < i → active ((h:ℤ)+1) (i-1) t
  anti : ∀ {h t u : ℕ}, h < m → finish pivot h (pivot h) = t →
    finish pivot h (pivot h+1) = u → active h (pivot h) t →
    active h (pivot h+1) u → False

namespace Data

variable {B : Data m} {D L : Finset ℕ}

def Trace (B : Data m) (h : ℕ) (i : ℤ) (t : ℕ) : Prop :=
  finish B.pivot h i = t ∧ B.active h i t

def Born (B : Data m) (h t : ℕ) : Prop :=
  ∃ i, B.Trace h i t ∧ (i = B.pivot h ∨ i = B.pivot h + 1)

theorem trace_strict (ht : B.Trace h i t) (hu : B.Trace h j u) (hij : i < j) :
    t < u := by
  have a := (finish_lt (P:=B.pivot) (h:=h)).mpr hij
  rw [ht.1,hu.1] at a
  omega

theorem born_unique (hh : h < m) (ht : B.Born h t) (hu : B.Born h u) : t = u := by
  obtain ⟨i,⟨hit,hait⟩,hi⟩ := ht
  obtain ⟨j,⟨hju,haju⟩,hj⟩ := hu
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · omega
  · exact False.elim (B.anti hh hit hju hait haju)
  · exact False.elim (B.anti hh hju hit haju hait)
  · omega

theorem exists_born (ht : B.active 0 t t) : ∃ h, h < m ∧ B.Born h t := by
  by_contra hx
  have step (h : ℕ) (hh : h ≤ m) : ∃ i, B.Trace h i t := by
    induction h with
    | zero => exact ⟨t,rfl,by simpa using ht⟩
    | succ h ih =>
      obtain ⟨i,he,ha⟩ := ih (by omega)
      by_cases h1 : i < B.pivot h
      · exact ⟨i+1, (finish_left h1).trans he, by
          simpa using B.left (by omega) he ha h1⟩
      by_cases h2 : B.pivot h + 1 < i
      · exact ⟨i-1, (finish_right h2).trans he, by
          simpa using B.right (by omega) he ha h2⟩
      exact False.elim (hx ⟨h,by omega,i,⟨he,ha⟩,by omega⟩)
  obtain ⟨i,_,ha⟩ := step m le_rfl
  have := B.inner ha
  omega

theorem card_le (B : Data m)
    (hd : ∀ t ∈ D, B.active 0 t t)
    (hl : ∀ h < m, ∀ t ∈ D, B.Born h t → h ∈ L) : D.card ≤ L.card := by
  classical
  have ex (t : ℕ) : ∃ h : ℕ, t ∈ D → h < m ∧ B.Born h t := by
    by_cases ht : t ∈ D
    · obtain ⟨h,hh,ha⟩ := exists_born (hd t ht)
      exact ⟨h,fun _ => ⟨hh,ha⟩⟩
    · exact ⟨0,fun h => False.elim (ht h)⟩
  let f : ℕ → ℕ := fun t => Classical.choose (ex t)
  have hf (t : ℕ) (ht : t ∈ D) : f t < m ∧ B.Born (f t) t :=
    Classical.choose_spec (ex t) ht
  refine card_le_card_of_injOn f (fun t ht => hl _ (hf t ht).1 _ ht (hf t ht).2) ?_
  intro t ht u hu he
  have ha := hf t ht
  rw [he] at ha
  exact born_unique ha.1 ha.2 (hf u hu).2

theorem card_le_m (B : Data m)
    (hd : ∀ t ∈ D, B.active 0 t t) : D.card ≤ m := by
  simpa using B.card_le (L:=range m) hd (fun _ hh _ _ _ => mem_range.mpr hh)

theorem terminal_le (B : Data m)
    (hp : Reach p) (hi : Function.Injective p)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ 2*m → endM p i i ≤ 2)
    (hfree : ∀ i : ℕ, 1 ≤ i → i < 2*m → endM p i i = 2 →
      endM p (i+1) (i+1) = 2 → endM p i (i+1) ≤ 1 ∨ endM p (i+1) i ≤ 1)
    (ha : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → endM p t t = 2 → B.active 0 t t)
    (hl : ∀ h < m, ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → endM p t t = 2 →
      B.Born h t → h ∈ L) : inversionCount p ≤ L.card := by
  rw [terminal hp hi hd hfree]
  apply B.card_le
  · intro t ht
    simp only [mem_filter,mem_Icc] at ht
    exact ha t ht.1.1 ht.1.2 ht.2
  · intro h hh t ht
    simp only [mem_filter,mem_Icc] at ht
    exact hl h hh t ht.1.1 ht.1.2 ht.2

end Data
end A282901.Chain
end

/- Band -/
section
/-! A guarded version of the last part of the diagonal-count argument.
Only the lines which reach their own threshold and the two final slants
are read.  In particular this interface does not ask for a false global
bound at an uncorrected exceptional threshold. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Chain
variable {m : ℕ} {R : Run (2*m+1)} {P : Pivot}

/-- A valid pivot has two adjacent new cuts inside the output domain. -/
def Valid (m : ℕ) (P : Pivot) : Prop :=
  ∀ h : ℕ, h < m → (h:ℤ) < P h ∧ P h + 1 < 2*(m:ℤ)+1-h

/-- Entry from a diagonal descendant or one of the two slants needed to
rule out 321 at the last layer. -/
def LNeed (P : Pivot) (h : ℕ) (i : ℤ) (t : ℕ) : Prop :=
  finish P h i = t ∨ h = 0 ∧ i+1 = t

def RNeed (P : Pivot) (h : ℕ) (i : ℤ) (t : ℕ) : Prop :=
  finish P h i = t ∨ h = 0 ∧ i-1 = t

/-- These diagonal and adjacent-diagonal bounds, plus the two pure sweep
bounds and the two-port obstruction, suffice for an inversion bound.
No condition is placed here on off-diagonal protected thresholds. -/
structure Control (R : Run (2*m+1)) (P : Pivot) : Prop where
  valid : Valid m P
  upper : ∀ {h : ℕ} {i : ℤ} {t : ℕ}, Internal m h i →
    (finish P h i = t ∨ h = 1 ∧ i = t) → R.layerM h i t ≤ (h:ℤ)+2
  left : ∀ {h : ℕ} {i : ℤ} {t : ℕ}, Internal m h i → i < P h → LNeed P h i t →
    R.layerM h i t ≤ max ((h:ℤ)+1) (R.layerM ((h:ℤ)+1) (i+1) t - 1)
  right : ∀ {h : ℕ} {i : ℤ} {t : ℕ}, Internal m h i → P h + 1 < i → RNeed P h i t →
    R.layerM h i t ≤ max ((h:ℤ)+1) (R.layerM ((h:ℤ)+1) (i-1) t - 1)
  anti : ∀ {h t u : ℕ}, h < m → finish P h (P h) = t →
    finish P h (P h+1) = u → R.layerM h (P h) t = (h:ℤ)+2 →
    R.layerM h (P h+1) u = (h:ℤ)+2 → False

variable {h t u : ℕ} {i : ℤ}
theorem internal_bound (hi : Internal m h i) : h < m := by
  unfold Internal at hi; omega

theorem Valid.left_input (hv : Valid m P) (hi : Internal m h i) (hl : i < P h) :
    Internal m ((h:ℤ)+1) (i+1) := by
  have := hv h (internal_bound hi)
  unfold Internal at *; omega

theorem Valid.right_input (hv : Valid m P) (hi : Internal m h i) (hr : P h + 1 < i) :
    Internal m ((h:ℤ)+1) (i-1) := by
  have := hv h (internal_bound hi)
  unfold Internal at *; omega

namespace Control
variable (B : Control R P)

include B in
theorem diagonal (ht : 1 ≤ t) (hu : t ≤ 2*m) : endM (R.p R.T) t t ≤ 2 := by
  have h := B.upper (h:=0) (i:=t) (t:=t) (by unfold Internal; omega) (.inl rfl)
  simpa using h

include B in
theorem penultimate (ht : Internal m 1 t) : R.layerM 1 t t ≤ 2 := by
  have h := B.upper (h:=1) (i:=t) (t:=t) (by simpa using ht) (.inr ⟨rfl,rfl⟩)
  simp only [Nat.cast_one] at h
  unfold Run.layerM at h ⊢; omega

include B in
theorem free (ht : 1 ≤ t) (hu : t < 2*m)
    (h₁ : endM (R.p R.T) t t = 2) (h₂ : endM (R.p R.T) (t+1) (t+1) = 2) :
    endM (R.p R.T) t (t+1) ≤ 1 ∨ endM (R.p R.T) (t+1) t ≤ 1 := by
  have hv := B.valid 0 (by omega)
  rw [Nat.cast_zero] at hv
  by_cases hl : (t:ℤ) < P 0
  · left
    have hi : Internal m 0 t := by unfold Internal; omega
    have h := B.left (h:=0) (i:=t) (t:=t+1) (by simpa using hi) (by simpa using hl)
      (.inr ⟨rfl,by omega⟩)
    have he := B.penultimate (t:=t+1) (by unfold Internal; omega)
    simp only [Nat.cast_zero,zero_add,Run.endM_eq] at h
    rw [Nat.cast_add,Nat.cast_one] at he
    omega
  by_cases hr : P 0 + 1 < (t:ℤ)+1
  · right
    have h := B.right (h:=0) (i:=(↑(t+1):ℤ)) (t:=t) (by unfold Internal; omega)
      (by simp; omega) (.inr ⟨rfl,by omega⟩)
    have he := B.penultimate (t:=t) (by unfold Internal; omega)
    simp only [Nat.cast_zero,zero_add,Run.endM_eq] at h
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
    omega
  have hs : P 0 = t := by omega
  exfalso
  apply B.anti (h:=0) (t:=t) (u:=t+1) (by omega) (by simp [hs]) (by simp [hs])
  · simpa [hs] using h₁
  · rw [show P ((0:ℕ):ℤ)+1 = (↑(t+1):ℤ) by simp [hs]]
    exact h₂

include B in
theorem inherited_left (hi : Internal m h i) (he : finish P h i = t)
    (ha : R.layerM h i t = (h:ℤ)+2) (hl : i < P h) :
    Internal m ((h:ℤ)+1) (i+1) ∧ R.layerM ((h:ℤ)+1) (i+1) t = (h:ℤ)+1+2 := by
  have h' := B.valid.left_input hi hl
  have hx := B.left hi hl (.inl he)
  have hu := B.upper (h:=h+1) (i:=i+1) (by simpa using h') (.inl ((finish_left hl).trans he))
  rw [Nat.cast_add,Nat.cast_one] at hu
  exact ⟨h',by omega⟩

include B in
theorem inherited_right (hi : Internal m h i) (he : finish P h i = t)
    (ha : R.layerM h i t = (h:ℤ)+2) (hr : P h + 1 < i) :
    Internal m ((h:ℤ)+1) (i-1) ∧ R.layerM ((h:ℤ)+1) (i-1) t = (h:ℤ)+1+2 := by
  have h' := B.valid.right_input hi hr
  have hx := B.right hi hr (.inl he)
  have hu := B.upper (h:=h+1) (i:=i-1) (by simpa using h') (.inl ((finish_right hr).trans he))
  rw [Nat.cast_add,Nat.cast_one] at hu
  exact ⟨h',by omega⟩

def data (B : Control R P) : Data m where
  pivot := P
  active H i t := Internal m H i ∧ R.layerM H i t = H+2
  inner := fun h => h.1.2
  left := fun _ h g => B.inherited_left g.1 h g.2
  right := fun _ h g => B.inherited_right g.1 h g.2
  anti := fun h a b x y => B.anti h a b x.2 y.2

/- An abstract set of allowed heights lets us charge zero, one or two
discarded layers without repeating the chain proof. -/
include B in
theorem count {L : Finset ℕ}
    (hl : ∀ h < m, ∀ i : ℤ, (i = P h ∨ i = P h + 1) →
      ∀ t : ℕ, finish P h i = t → R.layerM h i t = (h:ℤ)+2 → h ∈ L) :
    inversionCount (R.p R.T) ≤ L.card := by
  apply B.data.terminal_le (R.reach le_rfl) R.stable
    (fun _ => B.diagonal) (fun _ => B.free)
  · intro t ht hu ha
    exact ⟨by unfold Internal; omega,ha⟩
  · intro h hh t _ _ _ hb
    obtain ⟨i,⟨he,_,ha⟩,hi⟩ := hb
    exact hl _ hh i hi _ he ha

include B in
theorem count_all : inversionCount (R.p R.T) ≤ m := by
  simpa using B.count (L:=range m) (fun _ hh _ _ _ _ _ => mem_range.mpr hh)

include B in
theorem count_except {S : Finset ℕ} (hs : S ⊆ range m)
    (hl : ∀ h ∈ S, ∀ i : ℤ, (i = P h ∨ i = P h + 1) →
      ∀ t : ℕ, finish P h i = t → R.layerM h i t ≠ (h:ℤ)+2) :
    inversionCount (R.p R.T) + S.card ≤ m := by
  have ha := B.count (L:=range m \ S) (by
    intro h hh i hi t he hM
    exact mem_sdiff.mpr ⟨mem_range.mpr hh,fun h' => hl h h' i hi t he hM⟩)
  have hb := card_sdiff_add_card_eq_card hs
  rw [card_range] at hb
  omega

end Control
end A282901.Chain
end

/- Ports -/
section
/-! Arithmetic contract for the output cuts at the last site in a layer.
Throughout h denotes the output height; i and i+1 are the new cuts. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Chain
variable {m : ℕ}

def Reg (R : Run (2*m+1)) (h : ℤ) : Prop :=
  let x := (m:ℤ)-h-1
  remF m (R.p (R.enter x)) (x+1) = height m (x+1)

def Mark (R : Run (2*m+1)) (h : ℤ) (t : ℕ) : Prop :=
  ∃ s : ℕ, t = 2*s ∧ R.RightMark s ((m:ℤ)-h-1)

noncomputable def Lin (R : Run (2*m+1)) (h i : ℤ) (t : ℕ) : ℤ :=
  R.leftM (h+1) t - (i-h)

noncomputable def Rin (R : Run (2*m+1)) (h i : ℤ) (t : ℕ) : ℤ :=
  R.rightM (h+1) t - (2*(m:ℤ)+1-h-i)

def ExactPeak (R : Run (2*m+1)) (h i : ℤ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → R.layerM h i t =
    max (max (Lin R h i t) (Rin R h i t))
      (if h+1 < i ∧ i < 2*(m:ℤ)+1-(h+1)
        then R.layerM (h+1) i t - 2 else Lin R h i t)

structure Soft (h i : ℤ) (A B : ℕ → ℤ) (m : ℕ) : Prop where
  left : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → |i-t| ≤ h → A t ≤ h+2
  right : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → |i+1-t| ≤ h → B t ≤ h+2
  anti : ∀ t u : ℕ, 1 ≤ t → t ≤ 2*m → 1 ≤ u → u ≤ 2*m →
    |i-t| ≤ h → |i+1-u| ≤ h → A t = h+2 → B u = h+2 → u ≤ t

inductive GoodPorts (R : Run (2*m+1)) (h i : ℤ) : Prop
  | triple (left : Reg R.reflect h) (right : Reg R h)
      (exactAt : ExactPeak R h i ∨ ExactPeak R h (i+1))
      (adjacent : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m →
        |R.layerM h i t - R.layerM h (i+1) t| ≤ 1)
  | missingRight (left : Reg R.reflect h) (edge : i = 2*(m:ℤ)-h-1)
      (A B : ℕ → ℤ) (bound : Soft h i A B m)
      (eqL : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → R.layerM h i t = max (Lin R h i t) (A t))
      (eqR : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → R.layerM h (i+1) t = B t)
  | missingLeft (right : Reg R h) (edge : i = h+1)
      (A B : ℕ → ℤ) (bound : Soft h i A B m)
      (eqL : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → R.layerM h i t = A t)
      (eqR : ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → R.layerM h (i+1) t = max (Rin R h (i+1) t) (B t))

end A282901.Chain
end

/- Exchange -/
section
/-! The two exchange formulas. Every move of one chip moves exactly one stable
hole; its former two neighbours straddle the physical source. The boundary case
in right_exchange includes injection at a sink. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Holes

theorem threshold {P : ℤ → Prop} (mon : ∀ ⦃i j⦄, i < j → P j → P i)
    {a b : ℤ} (l : P a) (r : ¬P b) :
    ∃ k : ℤ, ∀ i : ℤ, P i ↔ i < k := by
  let S := {i | ¬P i}
  have h : S.Nonempty := ⟨b,r⟩
  have hb : BddBelow S := by
    refine ⟨a, ?_⟩
    intro j hj
    exact le_of_not_gt fun h' => hj (mon h' l)
  have hm : ¬P (sInf S) := Int.csInf_mem h hb
  refine ⟨sInf S, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rcases lt_trichotomy i (sInf S) with ht|ht|ht
    · exact ht
    · exact (hm (ht ▸ hi)).elim
    · exact (hm (mon ht hi)).elim
  · by_contra hn
    exact not_le.mpr hi (csInf_le hb (show i ∈ S from hn))

variable {N : ℕ} {d : Option ℤ} {p q : Config N} {X : Finset (Fin N)} {x : ℤ}

theorem left_exchange (hx : Area d (x-1)) (ho : 1 ≤ occ p X x)
    (hu : ∀ z, U q X z = U p X z - if z < x then 1 else 0) :
    ∃ k : ℤ, hole d p X (k-1) < x ∧ x < hole d p X (k+1) ∧
      (∀ i, F d q X i = F d p X i - if i < k then 1 else 0) ∧
      (∀ i, hole d q X i = hole d p X i + if i=k then 1 else 0) := by
  classical
  let P (i : ℤ) := ∀ z : ℤ, Area d z → score p X i z = F d p X i → z < x
  have hm : ∀ ⦃i j⦄, i < j → P j → P i := by
    intro i j hij hj z hz he
    obtain ⟨w,hw,hf⟩ := attains d p X j
    exact lt_of_le_of_lt (peak_mono hij hz he hw hf) (hj w hw hf)
  have hl : P (x-2) := by
    intro z _ he
    have := peak_hi hx (by omega : x-2 < x-1) he
    omega
  have hr : ¬P (x+X.card) := by
    intro hi
    obtain ⟨z,hz,he⟩ := attains d p X (x + X.card)
    have := hi z hz he
    have := peak_lo hz he
    omega
  obtain ⟨k,hk⟩ := threshold hm hl hr
  have hF : ∀ i, F d q X i = F d p X i - if i < k then 1 else 0 := by
    intro i
    have hs : ∀ z, score q X i z = score p X i z - if z < x then 1 else 0 := by
      intro z
      unfold score
      rw [hu]
      omega
    obtain ⟨z,hz,hzq⟩ := attains d q X i
    have hzp := score_le p X i hz
    rw [hs] at hzq
    split_ifs with hi
    · obtain ⟨w,hw,hwp⟩ := attains d p X i
      have hwq := score_le q X i hw
      rw [hs] at hwq
      by_cases hzt : z < x
      · rw [if_pos hzt] at hzq
        split_ifs at hwq <;> omega
      · rw [if_neg hzt] at hzq
        have hn : score p X i z ≠ F d p X i := fun he => hzt ((hk _).mpr hi z hz he)
        split_ifs at hwq <;> omega
    · have hp : ¬P i := mt (hk _).mp hi
      unfold P at hp
      push Not at hp
      obtain ⟨w,hw,hwp,hwt⟩ := hp
      have hwq := score_le q X i hw
      rw [hs,if_neg (not_lt.mpr hwt)] at hwq
      split_ifs at hzq <;> omega
  refine ⟨k,?_,?_,hF,?_⟩
  · obtain ⟨z,hz,he⟩ := attains d p X (k-1)
    exact lt_of_le_of_lt (bracket hz he).1 ((hk _).mpr (by omega) z hz he)
  · have hn : ¬P k := mt (hk _).mp (lt_irrefl _)
    unfold P at hn
    push Not at hn
    obtain ⟨z,hz,he,ht⟩ := hn
    rcases ht.eq_or_lt with heq|hlt
    · subst z
      have hb := (bracket (hx.mono (show x-1 ≤ x+1 by omega)) (peak_neighbors hx ho he).2).2
      omega
    exact lt_of_lt_of_le hlt (bracket hz he).2
  · intro i
    unfold hole
    rw [hF,hF]
    split_ifs <;> omega

theorem right_exchange (hx : Area d x) (ho : Area d (x-1) → 1 ≤ occ p X x)
    (hu : ∀ z, U q X z = U p X z + if z ≤ x then 1 else 0) :
    ∃ k : ℤ, hole d p X (k-1) ≤ x ∧ (Area d (x-1) → hole d p X (k-1) < x) ∧
      x < hole d p X (k+1) ∧
      (∀ i, F d q X i = F d p X i + if i < k then 1 else 0) ∧
      (∀ i, hole d q X i = hole d p X i - if i=k then 1 else 0) := by
  classical
  let P (i : ℤ) := ∃ z : ℤ, Area d z ∧ score p X i z = F d p X i ∧ z ≤ x
  have hm : ∀ ⦃i j⦄, i < j → P j → P i := by
    intro i j hij hj
    obtain ⟨w,hw,hf,ht⟩ := hj
    obtain ⟨z,hz,he⟩ := attains d p X i
    exact ⟨z,hz,he,le_trans (peak_mono hij hz he hw hf) ht⟩
  have hl : P (x-1) := by
    obtain ⟨z,hz,he⟩ := attains d p X (x-1)
    exact ⟨z,hz,he,peak_hi hx (by omega : x-1 < x) he⟩
  have hr : ¬P (x+X.card+1) := by
    rintro ⟨z,hz,he,ht⟩
    have := peak_lo hz he
    omega
  obtain ⟨k,hk⟩ := threshold hm hl hr
  have hF : ∀ i, F d q X i = F d p X i + if i < k then 1 else 0 := by
    intro i
    have hs : ∀ z, score q X i z = score p X i z + if z ≤ x then 1 else 0 := by
      intro z
      unfold score
      rw [hu]
      omega
    obtain ⟨z,hz,hzq⟩ := attains d q X i
    have hzp := score_le p X i hz
    rw [hs] at hzq
    split_ifs with hi
    · obtain ⟨w,hw,hwp,hwt⟩ := (hk _).mpr hi
      have hwq := score_le q X i hw
      rw [hs,if_pos hwt] at hwq
      split_ifs at hzq <;> omega
    · obtain ⟨w,hw,hwp⟩ := attains d p X i
      have hwq := score_le q X i hw
      rw [hs] at hwq
      by_cases hzt : z ≤ x
      · rw [if_pos hzt] at hzq
        have hn : score p X i z ≠ F d p X i := fun he => hi ((hk _).mp ⟨z,hz,he,hzt⟩)
        split_ifs at hwq <;> omega
      · rw [if_neg hzt] at hzq
        split_ifs at hwq <;> omega
  obtain ⟨w,hw,he,ht⟩ := (hk (k-1)).mpr (by omega)
  refine ⟨k,le_trans (bracket hw he).1 ht,?_,?_,hF,?_⟩
  · intro hx'
    rcases ht.eq_or_lt with heq|hlt
    · subst w
      have hb := (bracket hx' (peak_neighbors hx' (ho hx') he).1).1
      omega
    exact lt_of_le_of_lt (bracket hw he).1 hlt
  · obtain ⟨z,hz,hev⟩ := attains d p X k
    have hzt : ¬z ≤ x := fun h => lt_irrefl _ ((hk k).mp ⟨z,hz,hev,h⟩)
    exact lt_of_lt_of_le (lt_of_not_ge hzt) (bracket hz hev).2
  · intro i
    unfold hole
    rw [hF,hF]
    split_ifs <;> omega

end A282901.Holes
end

/- Gaps -/
section
/-! The active hole of an even lower colour. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Holes
variable {N : ℕ} {p q : Config N} {X : Finset (Fin N)} {d : Option ℤ}

theorem F_congr (h : ∀ z, Area d z → U q X z = U p X z) (i : ℤ) :
    F d q X i = F d p X i := by
  obtain ⟨z,hz,hqe⟩ := attains d q X i
  obtain ⟨w,hw,hpe⟩ := attains d p X i
  have hz' := score_le p X i hz
  have hw' := score_le q X i hw
  unfold score at hqe hpe hz' hw'
  rw [h _ hz] at hqe
  rw [h _ hw] at hw'
  omega

theorem F_subset {D : Set ℤ} (h : SubsetFire X D p q)
    (hd : ∀ x ∈ D, Area d (x-1)) (i : ℤ) :
    F d q X i = F d p X i := by
  obtain ⟨a,ha,b,hb,hab,hD,he,hi,hj,hr⟩ := h
  have hh : 1 < (X.filter fun k => p k = p a).card :=
    one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,mem_filter.mpr ⟨hb,he.symm⟩,ne_of_lt hab⟩
  apply F_internal (hd _ hD) (by unfold occ; omega)
  intro z
  have hc := sum_change hab hr X (fun t => max 0 (t-z))
  simp only [ha,hb,ite_true,hi,hj,←he] at hc
  unfold U
  split_ifs <;> omega

theorem F_run' {D : Set ℤ} (h : Relation.ReflTransGen (SubsetFire X D) p q)
    (hd : ∀ x ∈ D, Area d (x-1)) (i : ℤ) :
    F d q X i = F d p X i := by
  induction h with
  | refl => rfl
  | tail _ hf ih => exact (F_subset hf hd i).trans ih

theorem F_run {D : Set ℤ} (h : Relation.ReflTransGen (SubsetFire X D) p q) (i : ℤ) :
    F none q X i = F none p X i := F_run' h (by intros; trivial) i

theorem hole_monotone (d : Option ℤ) (p : Config N) (X : Finset (Fin N)) :
    Monotone (hole d p X) := by
  intro i j h
  induction j, h using Int.leInduction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (hole_mono _ _ _ _)

theorem twice_parab (z : ℤ) : 2 * parab z = z * (z-1) := by
  unfold parab
  rcases Int.even_or_odd z with ⟨k,h⟩|⟨k,h⟩
  · rw [h,show (k+k)*(k+k-1) = 2*(k*(k+k-1)) by ring]
    omega
  · rw [h,show (2*k+1)*(2*k+1-1) = 2*(k*(2*k+1)) by ring]
    omega

theorem twice_tri {i : ℤ} (hi : 0 ≤ i) : 2 * tri i = i*(i+1) := by
  unfold tri
  rw [max_eq_right hi]
  simpa only [parab, add_sub_cancel_right, mul_comm (i+1) i] using twice_parab (i+1)

theorem parab_nonneg (x : ℤ) : 0 ≤ parab x := by
  have a := twice_parab x
  by_cases h : x ≤ 0
  · have := mul_nonneg_of_nonpos_of_nonpos h (by omega : x-1 ≤ 0)
    omega
  have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
  omega

theorem peak_identity {i : ℤ} (hi : 0 ≤ i) (z : ℤ) :
    i*z-parab z = tri i - parab (z-i) := by
  nlinarith [twice_tri hi,twice_parab (z-i),twice_parab z]

theorem F_ge_tri (p : Config N) (X : Finset (Fin N)) {i : ℤ} (hi : 0 ≤ i) :
    tri i ≤ F none p X i := by
  have h := score_le (d:=none) p X i (z:=i) trivial
  have hp : 0 ≤ U p X i := sum_nonneg fun _ _ => le_max_left ..
  have he := peak_identity hi i
  rw [sub_self, show parab 0 = 0 by decide] at he
  unfold score at h
  omega

theorem F_init_upper {s : ℕ} (hc : X.card ≤ 2*s) {i : ℤ} (hi : (s:ℤ)-1 ≤ i)
    (hu : i ≤ s) :
    F none (fun _ => 0) X i ≤ tri (s:ℤ) := by
  obtain ⟨z,_,he⟩ := attains none (fun _ => 0) X i
  rw [←he]
  simp only [score,U,zero_sub,sum_const,nsmul_eq_mul]
  by_cases hz : 0 ≤ z
  · rw [max_eq_left (by omega : -z ≤ 0),mul_zero]
    have hh := mul_le_mul_of_nonneg_right hu hz
    have := peak_identity (show 0 ≤ (s:ℤ) by omega) z
    have := parab_nonneg (z-(s:ℤ))
    omega
  · rw [max_eq_right (by omega : 0 ≤ -z)]
    have hh := mul_le_mul_of_nonneg_right (by omega : (X.card:ℤ)-i-1 ≤ s) (by omega : 0 ≤ -z)
    have ht : parab (-z) = parab z + z := by nlinarith [twice_parab (-z),twice_parab z]
    have := peak_identity (show 0 ≤ (s:ℤ) by omega) (-z)
    nlinarith [parab_nonneg (-z-(s:ℤ))]

theorem F_init_far {s : ℕ} (hc : X.card ≤ 2*s+1) {i : ℤ} (hi : (s:ℤ) ≤ i) :
    F none (fun _ => 0) X i = tri i := by
  have h0 : 0 ≤ i := by omega
  apply le_antisymm _ (F_ge_tri _ _ h0)
  obtain ⟨z,_,he⟩ := attains none (fun _ => 0) X i
  rw [←he]
  simp only [score,U,zero_sub,sum_const,nsmul_eq_mul]
  by_cases hz : 0 ≤ z
  · rw [max_eq_left (by omega : -z ≤ 0),mul_zero]
    have := peak_identity h0 z
    have := parab_nonneg (z-i)
    omega
  · rw [max_eq_right (by omega : 0 ≤ -z)]
    have hh := mul_le_mul_of_nonneg_right (by omega : (X.card:ℤ)-i-1 ≤ i) (by omega : 0 ≤ -z)
    have ht : parab (-z) = parab z + z := by nlinarith [twice_parab (-z),twice_parab z]
    have := peak_identity h0 (-z)
    nlinarith [parab_nonneg (-z-i)]

theorem exchange_low (hf : Fires p q) (t : ℕ) :
    (∀ i, F none q (low N t) i = F none p (low N t) i)
    ∨ ∃ k : ℤ, (∀ i, F none q (low N t) i = F none p (low N t) i - if i < k then 1 else 0) ∧
       (∀ i, hole none q (low N t) i = hole none p (low N t) i + if i=k then 1 else 0) := by
  obtain ⟨a,b,hab,he,hi,hj,hr⟩ := hf
  have hx : Area none (p a-1) := trivial
  by_cases hb : b ∈ low N t
  · have ha : a ∈ low N t := mem_low.mpr (lt_trans hab (mem_low.mp hb))
    left
    exact F_subset (D:={p a}) ⟨a,ha,b,hb,hab,rfl,he,hi,hj,hr⟩ (by rintro _ rfl; exact hx)
  by_cases ha : a ∈ low N t
  · have hor : 1 ≤ occ p (low N t) (p a) := by
      have h' : 0 < ((low N t).filter fun k => p k = p a).card :=
        card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
      unfold occ; omega
    have hu : ∀ z, U q (low N t) z = U p (low N t) z - if z < p a then 1 else 0 := by
      intro z
      have hc := sum_change hab hr (low N t) (fun u => max 0 (u-z))
      rw [if_pos ha,if_neg hb,hi] at hc
      unfold U
      split_ifs <;> omega
    obtain ⟨k,_,_,hk,hh⟩ := left_exchange hx hor hu
    exact Or.inr ⟨k,hk,hh⟩
  left
  apply F_congr
  intro z _
  have hc := sum_change hab hr (low N t) (fun u => max 0 (u-z))
  rw [if_neg ha,if_neg hb] at hc
  unfold U; omega

noncomputable def g (s : ℕ) (p : Config N) : ℤ := hole none p (low N (2*s)) s

theorem F_low_le (hf : Fires p q) (t : ℕ) (i : ℤ) :
    F none q (low N t) i ≤ F none p (low N t) i := by
  rcases exchange_low hf t with h|⟨k,h,_⟩
  · exact (h i).le
  · rw [h]; split_ifs <;> omega

theorem F_low (hp : Reach p) {s : ℕ} {i : ℤ} (hi : (s:ℤ) ≤ i) :
    F none p (low N (2*s)) i = tri i := by
  induction hp with
  | refl => exact F_init_far (s:=s) (by have := low_card_le N (2*s); omega) hi
  | tail _ hf ih =>
    exact le_antisymm ((F_low_le hf _ _).trans ih.le) (F_ge_tri _ _ (by omega))

theorem hole_low (hp : Reach p) {s : ℕ} {i : ℤ} (hi : (s:ℤ) < i) :
    hole none p (low N (2*s)) i = i := by
  unfold hole
  rw [F_low hp hi.le,F_low hp (by omega : (s:ℤ) ≤ i-1),tri_sub (by omega : 0 ≤ i)]
  omega

theorem g_mono (_hp : Reach p) (hf : Fires p q) (s : ℕ) : g s p ≤ g s q := by
  unfold g hole
  have a := F_low _hp (le_refl (s:ℤ))
  have b := F_low (Relation.ReflTransGen.tail _hp hf) (le_refl (s:ℤ))
  have := F_low_le hf (2*s) (s-1)
  omega

theorem g_nonneg (hp : Reach p) (s : ℕ) : 0 ≤ g s p := by
  induction hp with
  | refl =>
    have h : Reach (N:=N) (fun _ => 0) := .refl
    have a := F_low h (le_refl (s:ℤ))
    have b := F_init_upper (low_card_le N (2*s)) (le_refl ((s:ℤ)-1)) (by omega)
    unfold g hole
    omega
  | tail ht hf ih => exact ih.trans (g_mono ht hf _)

theorem g_run {D : Set ℤ} {s : ℕ}
    (h : Relation.ReflTransGen (SubsetFire (low N (2*s)) D) p q) : g s q = g s p := by
  unfold g hole
  rw [F_run h,F_run h]

theorem g_pay (hp : Reach p) {s : ℕ} {i j : Fin N} (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (rest : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (h1 : i ∈ low N (2*s)) (h2 : j ∉ low N (2*s)) (h3 : g s p ≤ p i) : g s p < g s q := by
  have hor : 1 ≤ occ p (low N (2*s)) (p i) := by
    have h' : 0 < ((low N (2*s)).filter fun k => p k = p i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨h1,rfl⟩⟩
    unfold occ; omega
  have hu : ∀ z, U q (low N (2*s)) z = U p (low N (2*s)) z - if z < p i then 1 else 0 := by
    intro z
    have hc := sum_change hij rest (low N (2*s)) (fun u => max 0 (u-z))
    rw [if_pos h1,if_neg h2,hi] at hc
    unfold U
    split_ifs <;> omega
  obtain ⟨k,_,hgt,_,hh⟩ := left_exchange (d:=none) (x:=p i) trivial hor hu
  have ha : (s:ℤ) ≤ k := by
    by_contra! h
    have hlt := hole_monotone none p (low N (2*s)) (show k+1 ≤ (s:ℤ) by omega)
    unfold g at h3
    omega
  have hb : k ≤ (s:ℤ) := by
    by_contra! h
    have hv := hole_ub q (low N (2*s)) (d:=none) (i:=k) trivial
    rw [hh,hole_low hp h,if_pos rfl] at hv
    omega
  unfold g
  rw [hh,if_pos (le_antisymm ha hb)]
  omega

end A282901.Holes
end

/- Debt -/
section
/-! Excess of the integer dual function above its free parabola. A long row
of missing vacancies gives a product-sized lower bound on this excess. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Holes
variable {N : ℕ} {p q : Config N} {X Y : Finset (Fin N)}

noncomputable def debt (p : Config N) (X : Finset (Fin N)) (i : ℤ) : ℤ :=
  F none p X i - parab (i+1)

theorem debt_identity (i z : ℤ) :
    i*z - parab z = parab (i+1) - parab (z-i) := by
  nlinarith [twice_parab (i+1),twice_parab (z-i),twice_parab z]

theorem debt_cover (p : Config N) (X : Finset (Fin N)) (i z : ℤ) :
    U p X z - parab (z-i) ≤ debt p X i := by
  have a := score_le (d:=none) p X i (z:=z) trivial
  unfold debt
  unfold score at a
  have := debt_identity i z
  omega

theorem debt_ge_U (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    U p X i ≤ debt p X i := by
  have a := debt_cover p X i i
  rwa [sub_self,show parab 0 = 0 by decide,sub_zero] at a

theorem debt_nn (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    0 ≤ debt p X i :=
  le_trans (show 0 ≤ U p X i from sum_nonneg fun _ _ => le_max_left ..) (debt_ge_U p X i)

theorem debt_witness (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    ∃ z, U p X z - parab (z-i) = debt p X i := by
  obtain ⟨z,_,h⟩ := attains none p X i
  refine ⟨z,?_⟩
  unfold score at h
  unfold debt
  have := debt_identity i z
  omega

theorem debt_init {n i : ℤ} (hc : (X.card:ℤ) ≤ n) (_hn : 0 ≤ n) :
    debt (fun _ => 0) X i ≤ max 0 (parab (n-i) - parab (i+1)) := by
  obtain ⟨z,h⟩ := debt_witness (fun _ => 0) X i
  rw [←h]
  simp only [U,zero_sub,sum_const,nsmul_eq_mul]
  by_cases hz : 0 ≤ z
  · rw [max_eq_left (by omega : -z ≤ 0),mul_zero]
    have := parab_nonneg (z-i)
    omega
  · rw [max_eq_right (by omega : 0 ≤ -z)]
    have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ -z by omega)
    have h2 : n * (-z) - parab (z-i) =
        parab (n-i) - parab (i+1) - parab (z+n-i) := by
      nlinarith [twice_parab (z-i),twice_parab (n-i),twice_parab (i+1),twice_parab (z+n-i)]
    have := parab_nonneg (z+n-i)
    omega

theorem debt_init_odd {s : ℕ} (hc : X.card ≤ 2*s+1) {i : ℤ} :
    debt (fun _ => 0) X i ≤ max 0 (((s:ℤ)-i)*(2*s+1)) := by
  have e : parab (2*(s:ℤ)+1-i)-parab (i+1) = ((s:ℤ)-i)*(2*s+1) := by
    nlinarith [twice_parab (2*(s:ℤ)+1-i),twice_parab (i+1)]
  rw [←e]
  apply debt_init <;> omega

theorem debt_zero_of_subset (hp : Reach p) {s : ℕ} {i : ℤ} (hi : (s:ℤ) ≤ i)
    (h : X ⊆ low N (2*s)) : debt p X i = 0 := by
  obtain ⟨z,e⟩ := debt_witness p X i
  have a : U p X z ≤ U p (low N (2*s)) z :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_left ..)
  have b := debt_cover p (low N (2*s)) i z
  unfold debt at b
  rw [F_low hp hi,show parab (i+1) = tri i by
    nlinarith [twice_parab (i+1),twice_tri (show 0 ≤ i by omega)]] at b
  have := debt_nn p X i
  omega

theorem debt_step (p : Config N) (X : Finset (Fin N)) (i : ℤ) :
    debt p X (i-1) - debt p X i = i - hole none p X i := by
  unfold debt hole
  rw [sub_add_cancel,parab_step]
  omega

theorem hole_space (p : Config N) (X : Finset (Fin N)) {i j : ℤ} (h : i ≤ j) :
    hole none p X i + (j-i) ≤ hole none p X j := by
  induction j, h using Int.leInduction with
  | base => omega
  | succ j _ ih =>
    have a := hole_strict (d:=none) (p:=p) (X:=X) (i:=j) trivial
    omega

theorem debt_bound (p : Config N) (X : Finset (Fin N)) {i j : ℤ} (h : i ≤ j) :
    (j-i) * (j - hole none p X j) ≤ debt p X i := by
  have h' : ∀ k : ℤ, i ≤ k → k ≤ j →
      (k-i)*(j-hole none p X j) ≤ debt p X i - debt p X k := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base => simp
    | succ k _ ih =>
      intro hl
      have a := ih (by omega)
      have b := hole_space p X hl
      have c := debt_step p X (k+1)
      rw [add_sub_cancel_right] at c
      linarith
  have := h' j h le_rfl
  have := debt_nn p X j
  omega

theorem hole_exact_later {i j : ℤ} (h : hole none p X i = i) (hij : i ≤ j) :
    hole none p X j = j := by
  have a := hole_space p X hij
  have b := hole_ub (d:=none) p X (i:=j) trivial
  omega

theorem hole_hit_impossible {i : ℤ} (h : hole none p X i = i)
    (hd : debt p X i = 0) {j : Fin N} (hj : j ∈ X) : p j < i := by
  have a := debt_step p X i
  have b := debt_ge_U p X (i-1)
  have c : max 0 (p j - (i-1)) ≤ U p X (i-1) :=
    single_le_sum (f:=fun k => max 0 (p k - (i-1))) (fun _ _ => le_max_left ..) hj
  omega

structure Lower (p q : Config N) (X : Finset (Fin N)) : Prop where
  dec : ∀ i, debt q X i ≤ debt p X i
  inc : ∀ i, hole none p X i ≤ hole none q X i

theorem lowers (hf : Fires p q) (t : ℕ) : Lower p q (low N t) := by
  refine ⟨fun i => by unfold debt; have := F_low_le hf t i; omega,fun i => ?_⟩
  rcases exchange_low hf t with h|⟨k,_,h⟩
  · unfold hole; rw [h,h]
  · rw [h]; split_ifs <;> omega

structure Rise (p q : Config N) (X : Finset (Fin N)) (x k : ℤ) : Prop where
  lo : hole none p X (k-1) < x
  hi : x < hole none p X (k+1)
  cost : ∀ i, debt q X i = debt p X i + if i < k then 1 else 0
  act : ∀ i, hole none q X i = hole none p X i - if i=k then 1 else 0

structure Fall (p q : Config N) (X : Finset (Fin N)) (x k : ℤ) : Prop where
  lo : hole none p X (k-1) < x
  hi : x < hole none p X (k+1)
  cost : ∀ i, debt q X i = debt p X i - if i < k then 1 else 0
  act : ∀ i, hole none q X i = hole none p X i + if i=k then 1 else 0

theorem occ_pos {i : Fin N} (p : Config N) (hi : i ∈ X) :
    1 ≤ occ p X (p i) := by
  have h : 0 < (X.filter fun k => p k = p i).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  unfold occ; omega

theorem fall_of_pair {i j : Fin N} (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (rest : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (h1 : i ∈ X) (h2 : j ∉ X) : ∃ k, Fall p q X (p i) k := by
  have h : ∀ z, U q X z = U p X z - if z < p i then 1 else 0 := by
    intro z
    have hc := sum_change hij rest X (fun u => max 0 (u-z))
    rw [if_pos h1, if_neg h2, hi] at hc
    unfold U
    split_ifs <;> omega
  obtain ⟨k,ha,hb,hs,hh⟩ := left_exchange (d:=none) trivial (occ_pos p h1) h
  refine ⟨k,ha,hb,fun i => ?_,hh⟩
  unfold debt
  rw [hs]
  omega

theorem rise_of_pair {i j : Fin N} (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (rest : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (h1 : i ∉ X) (h2 : j ∈ X) : ∃ k, Rise p q X (p i) k := by
  have h : ∀ z, U q X z = U p X z + if z ≤ p i then 1 else 0 := by
    intro z
    have hc := sum_change hij rest X (fun u => max 0 (u-z))
    rw [if_neg h1, if_pos h2, hj, ← he] at hc
    unfold U
    split_ifs <;> omega
  have ho : 1 ≤ occ p X (p i) := by rw [he]; exact occ_pos p h2
  obtain ⟨k,_,ha,hb,hs,hh⟩ := right_exchange (d:=none) trivial (fun _ => ho) h
  refine ⟨k,ha trivial,hb,fun i => ?_,hh⟩
  unfold debt
  rw [hs]
  omega

theorem lower_of_pair {i j : Fin N} (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (rest : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (h0 : j ∈ X → i ∈ X) : Lower p q X := by
  suffices h : (∀ k, F none q X k = F none p X k) ∨ ∃ k, Fall p q X (p i) k by
    rcases h with h|⟨k,h⟩
    · constructor
      · intro i; unfold debt; rw [h]
      · intro i; unfold hole; rw [h,h]
    · constructor
      · intro i; rw [h.cost]; split_ifs <;> omega
      · intro i; rw [h.act]; split_ifs <;> omega
  by_cases hb : j ∈ X
  · left
    exact F_subset (d:=none) (D:={p i}) ⟨i,h0 hb,j,hb,hij,rfl,he,hi,hj,rest⟩ (by intros; trivial)
  by_cases ha : i ∈ X
  · exact Or.inr (fall_of_pair hij he hi hj rest ha hb)
  left
  apply F_congr
  intro z _
  have h := sum_change hij rest X (fun u => max 0 (u-z))
  rw [if_neg ha,if_neg hb] at h
  unfold U
  omega

end A282901.Holes
end

/- Odd -/
section
namespace A282901.Holes
open Finset OMA.S_oeis_a282901
variable {N u d : ℕ} {p q : Config N} {X : Finset (Fin N)}

def oddBand (N u d : ℕ) := low N (2*(u+d)) \ low N (2*u+1)
@[simp] theorem mem_oddBand {i : Fin N} :
    i ∈ oddBand N u d ↔ 2*u+1 ≤ i.val ∧ i.val < 2*(u+d) := by
  rw [oddBand,mem_sdiff,mem_low,mem_low]; omega

theorem oddBand_card (N u d : ℕ) : #(oddBand N u d) ≤ 2*d-1 := by
  have h : #(oddBand N u d) ≤ #(range (2*d-1)) := by
    apply card_le_card_of_injOn (fun i : Fin N => i.val-(2*u+1))
    · intro i hi
      have := mem_oddBand.mp hi
      exact mem_range.mpr (show i.val-(2*u+1) < 2*d-1 by omega)
    · intro i hi j hj e
      have a := mem_oddBand.mp hi
      have b := mem_oddBand.mp hj
      dsimp only at e
      exact Fin.ext (by omega)
  simpa using h

noncomputable def offset (u : ℕ) (p : Config N) :=
  hole none p (low N (2*u+1)) u + (u:ℤ) + 1

theorem offset_nn (p : Config N) (u : ℕ) : 0 ≤ offset u p := by
  have c := low_card_le N (2*u+1)
  have b := hole_lb none p (low N (2*u+1)) u
  unfold offset; omega

theorem offset_mono (hf : Fires p q) (u : ℕ) : offset u p ≤ offset u q := by
  have h := (lowers hf (2*u+1)).inc u
  unfold offset; omega

theorem debt_antitone (p : Config N) (X : Finset (Fin N)) {i j : ℤ} (h : i ≤ j) :
    debt p X j ≤ debt p X i := by
  induction j,h using Int.leInduction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := debt_step p X (j+1)
    rw [add_sub_cancel_right] at h
    have hu := hole_ub (d:=none) p X (i:=j+1) trivial
    omega

theorem debt_zero_up {i j : ℤ} (e : debt p X i = 0) (h : i ≤ j) :
    debt p X j = 0 := by
  have := debt_antitone p X h
  have := debt_nn p X j
  omega

theorem debt_odd_low (hp : Reach p) (u : ℕ) : debt p (low N (2*u+1)) u = 0 := by
  induction hp with
  | refl =>
    have h := debt_init_odd (s:=u) (i:=u) (low_card_le N (2*u+1))
    rw [sub_self,zero_mul,max_self] at h
    exact le_antisymm h (debt_nn _ _ _)
  | tail _ hf ih =>
    exact le_antisymm (((lowers hf _).dec _).trans ih.le) (debt_nn _ _ _)

/-- The opposite shifts are coupled. A left shift that borrows one unit
at the right edge of the second block repays one at the first block. -/
structure OddInv (u d : ℕ) (p : Config N) : Prop where
  paid : debt p (low N (2*u+1)) (u-d) + debt p (oddBand N u d) (d-1) ≤ (d:ℤ)*(2*u+1)
  wall : debt p (oddBand N u d) ((d:ℤ)-1 + offset u p) = 0

theorem odd_init (N u : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    OddInv u d (N:=N) (fun _ => 0) := by
  have a := debt_init_odd (s:=u) (i:=(u:ℤ)-d) (low_card_le N (2*u+1))
  rw [sub_sub_cancel, max_eq_right (by
    exact mul_nonneg (Int.natCast_nonneg d) (show 0 ≤ 2*(u:ℤ)+1 by omega))] at a
  have b : debt (fun _ => 0) (oddBand N u d) (d-1) = 0 := by
    have c := oddBand_card N u d
    have h := debt_init_odd (s:=d-1) (i:=(d:ℤ)-1) (X:=oddBand N u d) (by omega)
    rw [show (↑(d-1):ℤ) = (d:ℤ)-1 by omega,sub_self,zero_mul,max_self] at h
    exact le_antisymm h (debt_nn _ _ _)
  constructor
  · rw [b,add_zero]; exact a
  · exact debt_zero_up b (le_add_of_nonneg_right (offset_nn _ u))

theorem OddInv.wall_bound (inv : OddInv u d p) (hpos : 0 < offset u p) :
    offset u p - 1 ≤ hole none p (oddBand N u d) (d-1+offset u p) := by
  have ha := debt_bound p (low N (2*u+1)) (show (u:ℤ)-d ≤ u by omega)
  have hb := debt_bound p (oddBand N u d) (show (d:ℤ)-1 ≤ d-1+offset u p by omega)
  have hc := inv.paid
  rw [sub_sub_cancel] at ha
  rw [show (d:ℤ)-1+offset u p-(d-1) = offset u p by omega] at hb
  have he : hole none p (low N (2*u+1)) u = offset u p - u - 1 := by unfold offset; omega
  rw [he] at ha
  by_contra! hx
  have hp := mul_pos hpos (sub_pos.mpr hx)
  linarith

theorem rise_limit {i x k : ℤ} (h : Rise p q X x k) (e : debt p X i = 0) :
    k ≤ i+1 := by
  by_contra! ht
  have hm := debt_zero_up e (show i ≤ k-2 by omega)
  have hv := debt_zero_up e (show i ≤ k-1 by omega)
  have hs := debt_step p X (k-1)
  have hq := hole_strict (d:=none) (p:=q) (X:=X) (i:=k-1) trivial
  rw [sub_add_cancel,h.act,h.act,if_neg (by omega : k-1 ≠ k),if_pos rfl] at hq
  have hu := hole_ub (d:=none) p X (i:=k) trivial
  rw [show k-1-1 = k-2 by omega] at hs
  omega

theorem fall_left_of_center {x k : ℤ} (h : Fall p q (low N (2*u+1)) x k)
    (hk : k < u) : 0 < offset u p := by
  have lb := hole_lb none p (low N (2*u+1)) k
  have hc := low_card_le N (2*u+1)
  have hi := hole_space p (low N (2*u+1)) (show k+1 ≤ u by omega)
  have hq := hole_strict (d:=none) (p:=q) (X:=low N (2*u+1)) (i:=k) trivial
  rw [h.act,h.act,if_pos rfl,if_neg (by omega : k+1 ≠ k)] at hq
  unfold offset
  omega

theorem OddInv.move {x ka kb : ℤ} (inv : OddInv u d p) (hp : Reach p)
    (hcut : offset u p ≤ u) (fa : Fall p q (low N (2*u+1)) x ka)
    (rb : Rise p q (oddBand N u d) x kb) (hd : 1 ≤ d) : OddInv u d q := by
  have ka_le : ka ≤ u := by
    have h := fa.cost u
    rw [debt_odd_low hp] at h
    have := debt_nn q (low N (2*u+1)) u
    split_ifs at h <;> omega
  have c := oddBand_card N u d
  have blo := hole_lb none p (oddBand N u d) (kb-1)
  have ax := fa.hi
  have bx := rb.lo
  constructor
  · rw [fa.cost,rb.cost]
    have paid := inv.paid
    have claim : (d:ℤ)-1 < kb → (u:ℤ)-d < ka := by
      intro e
      by_contra! hh
      have a := hole_space p (low N (2*u+1)) (show ka+1 ≤ u by omega)
      unfold offset at hcut
      omega
    split_ifs <;> omega
  · have ef : offset u q = offset u p + if (u:ℤ) = ka then 1 else 0 := by
      unfold offset
      rw [fa.act]
      omega
    have kb_le : kb ≤ d-1+offset u q := by
      by_cases e : (u:ℤ) = ka
      · rw [ef,if_pos e]
        have h := rise_limit rb inv.wall
        omega
      · have klt : ka < u := by omega
        have hpos := fall_left_of_center fa klt
        have a := hole_monotone none p (low N (2*u+1)) (show ka+1 ≤ u by omega)
        have aw : hole none p (low N (2*u+1)) u = offset u p-u-1 := by unfold offset; omega
        rw [ef,if_neg e]
        by_contra! h
        have b := hole_monotone none p (oddBand N u d)
          (show (d:ℤ)-1+offset u p ≤ kb-1 by omega)
        have w := inv.wall_bound hpos
        omega
    rw [rb.cost,if_neg (by omega : ¬ (d:ℤ)-1+offset u q < kb),add_zero]
    exact debt_zero_up inv.wall (by split_ifs at ef <;> omega)

theorem OddInv.step (inv : OddInv u d p) (hp : Reach p) (hf : Fires p q)
    (hd : 1 ≤ d) (hcut : offset u q ≤ u) : OddInv u d q := by
  have he := offset_mono hf u
  have a := lowers hf (2*u+1)
  obtain ⟨i,j,hij,eq,hi,hj,rest⟩ := hf
  by_cases pair : j ∈ oddBand N u d ∧ i ∉ oddBand N u d
  · have im : i ∈ low N (2*u+1) := by
      simp only [mem_oddBand] at pair
      rw [mem_low]
      omega
    have jm : j ∉ low N (2*u+1) := by
      have := mem_oddBand.mp pair.1
      rw [mem_low]
      omega
    obtain ⟨ka,fa⟩ := fall_of_pair hij eq hi hj rest im jm
    obtain ⟨kb,rb⟩ := rise_of_pair hij eq hi hj rest pair.2 pair.1
    exact inv.move hp (by omega) fa rb hd
  · have b := lower_of_pair (X:=oddBand N u d) hij eq hi hj rest
      (fun t => by_contra fun e => pair ⟨t,e⟩)
    constructor
    · exact (add_le_add (a.dec _) (b.dec _)).trans inv.paid
    · apply le_antisymm _ (debt_nn _ _ _)
      exact (b.dec _).trans (debt_zero_up inv.wall (by omega)).le

theorem odd_all (hp : Reach p) (hd : 1 ≤ d) (hcut : offset u p ≤ u) : OddInv u d p := by
  induction hp with
  | refl => exact odd_init N u hd
  | tail ht hf ih => exact (ih ((offset_mono hf u).trans hcut)).step ht hf hd hcut

theorem offset_earlier (h : Relation.ReflTransGen Fires p q) (u : ℕ) :
    offset u p ≤ offset u q := by
  induction h with
  | refl => exact le_rfl
  | tail _ hf ih => exact ih.trans (offset_mono hf _)

theorem offset_saturated (hp : Reach p)
    (he : U p (low N (2*u+1)) (-1) = tri ((u:ℤ)+1)) : offset u p ≤ u := by
  have e := debt_step p (low N (2*u+1)) u
  rw [debt_odd_low hp] at e
  have h := debt_cover p (low N (2*u+1)) (u-1) (-1)
  rw [he,show (-1:ℤ)-(u-1) = -(u:ℤ) by omega] at h
  have a : parab (-(u:ℤ)) = tri u := by
    nlinarith [twice_parab (-(u:ℤ)), twice_tri (Int.natCast_nonneg u)]
  rw [a,tri_succ (Int.natCast_nonneg u)] at h
  unfold offset
  omega

theorem same_side_odd (hp : Reach p) (hd : 1 ≤ d) (hcut : offset u p ≤ u)
    {i : Fin N} (hi : i ∈ low N (2*(u+d))) : p i < (u:ℤ)+d := by
  by_cases h : i ∈ low N (2*u+1)
  · have := low_bound hp h
    omega
  have a : i ∈ oddBand N u d := mem_sdiff.mpr ⟨hi,h⟩
  let x : ℤ := d-1+offset u p
  have e : debt p (oddBand N u d) x = 0 := (odd_all hp hd hcut).wall
  have b := debt_ge_U p (oddBand N u d) x
  have c : max 0 (p i - x) ≤ U p (oddBand N u d) x :=
    single_le_sum (f:=fun k => max 0 (p k - x)) (fun _ _ => le_max_left ..) a
  unfold x at *
  omega

theorem odd_future (hp : Reach p) (pq : Relation.ReflTransGen Fires p q)
    (hd : 1 ≤ d) (hs : U q (low N (2*u+1)) (-1) = tri ((u:ℤ)+1))
    {i : Fin N} (hi : i ∈ low N (2*(u+d))) : p i < (u:ℤ)+d :=
  same_side_odd hp hd ((offset_earlier pq u).trans
    (offset_saturated (Relation.ReflTransGen.trans hp pq) hs)) hi

end A282901.Holes
end

/- Exterior -/
section
/-! Right-exterior low labels, and a dual description of the top occupied
site after stabilizing just these labels. -/
open Finset OMA.S_oeis_a282901
namespace A282901
open Holes

variable {N t u : ℕ} {p q : Config N} {x y : ℤ} {i : Fin N}

def exterior (p : Config N) (t : ℕ) (x : ℤ) : Finset (Fin N) :=
  (low N t).filter (fun i => x < p i)

def Eta (p : Config N) (u : ℕ) (x : ℤ) : Prop :=
  0 < debt p (exterior p (2*u) x) ((u:ℤ)-1)

@[simp] theorem mem_exterior : i ∈ exterior p t x ↔ i.val < t ∧ x < p i := by
  simp [exterior]

theorem exterior_le (p : Config N) (t : ℕ) (x : ℤ) : exterior p t x ⊆ low N t :=
  filter_subset ..

theorem exterior_mono (p : Config N) {t t' : ℕ} (ht : t ≤ t') (h : x ≤ y) :
    exterior p t y ⊆ exterior p t' x := by
  intro i hi; simp only [mem_exterior] at *; omega

theorem exterior_eq_of_lt (p q : Config N) (t : ℕ) (x : ℤ) (h : ∀ i, x < p i ↔ x < q i) :
    exterior p t x = exterior q t x := by
  ext i; simp [h]

theorem U_exterior (p : Config N) (t : ℕ) (h : x ≤ y) :
    U p (exterior p t x) y = U p (low N t) y := by
  apply sum_subset (exterior_le p t x)
  intro i hi hn
  simp only [mem_low,mem_exterior] at *
  omega

theorem exterior_below (p : Config N) (t : ℕ) (x : ℤ) :
    (#(exterior p t x) : ℤ) + below p (low N t) x = #(low N t) := by
  have h := card_filter_add_card_filter_not (s:=low N t) (fun i => x < p i)
  simp only [not_lt] at h
  unfold exterior below
  omega

end A282901
end

/- Shadow -/
section
namespace A282901.Holes
open Finset OMA.S_oeis_a282901
variable {N m r s : ℕ} {p q : Config N} {X : Finset (Fin N)}

/-- An integer concave function reaching the same height to the right
cannot be strictly below that height after the slope-one barrier. -/
theorem concave_extend (f : ℤ → ℤ) (h : ∀ i, f (i-1)+f (i+1) ≤ 2*f i)
    {a j b : ℤ} (ha : a ≤ j) (hb : j ≤ b) (eq : f b - (j-a) ≤ f a) :
    f b ≤ f j := by
  by_contra! lt
  have next : f j < f (j+1) := by
    by_contra! weak
    have aux (i : ℤ) (hi : j ≤ i) : f i ≤ f j ∧ f (i+1) ≤ f i := by
      induction i, hi using Int.leInduction with
      | base => exact ⟨le_rfl,weak⟩
      | succ i _ ih =>
        have d := h (i+1)
        rw [add_sub_cancel_right] at d
        omega
    exact lt.not_ge (aux b hb).1
  have aux (i : ℤ) (hi : i ≤ j) : f i ≤ f j - (j-i) ∧ f i < f (i+1) := by
    induction i,hi using Int.leInductionDown with
    | base => exact ⟨by omega,next⟩
    | pred i _ ih =>
      have d := h i
      rw [sub_add_cancel]
      omega
  have := aux a ha
  omega

theorem score_from_cap (p : Config N) (X : Finset (Fin N)) (r : ℕ)
    {j : ℤ} (_hj : 0 ≤ j) (h : j ≤ r) :
    score p X r j = tri ↑r + U p X j - tri ((r:ℤ)-j) := by
  unfold score
  linarith [twice_tri (show 0 ≤ (r:ℤ) by omega), twice_tri (show 0 ≤ (r:ℤ)-j by omega),
    twice_parab j]

theorem stable_low_tail (hp : Reach p) {r : ℕ}
    (st : ∀ z : ℤ, #((low N (2*r)).filter fun i => p i = z) ≤ 1)
    {j : ℤ} (hj : 0 ≤ j)
    (h : hole none p (low N (2*r)) r ≤ j) :
    U p (low N (2*r)) j = tri ((r:ℤ)-j) := by
  let A := low N (2*r)
  have cap := U_low_even_le hp r hj
  have nonneg (z : ℤ) : 0 ≤ U p A z := sum_nonneg fun _ _ => le_max_left ..
  by_cases hr : j ≤ r
  · obtain ⟨z,hz,e⟩ := attains none p A (r-1)
    have le := (bracket hz e).2
    rw [sub_add_cancel] at le
    have eq := score_incr p A (r-1) z
    rw [sub_add_cancel] at eq
    have lower := score_le (d:=none) p A r (z:=r) trivial
    have zle : z ≤ j := le.trans h
    have inc : score p A r r - (j-z) ≤ score p A r z := by
      have hj' : F none p A r - F none p A (r-1) ≤ j := h
      omega
    have lap (i : ℤ) :
        score p A r (i-1) + score p A r (i+1) ≤ 2 * score p A r i := by
      have h1 := score_lap p A r i
      have h2 : occ p A i ≤ 1 := by
        unfold occ A
        have := st i
        omega
      omega
    have q := concave_extend (score p A r) lap zle hr inc
    rw [score_from_cap p A r (by omega) le_rfl, sub_self,tri_nonpos le_rfl,
        score_from_cap p A r hj hr] at q
    exact le_antisymm cap (show tri ((r:ℤ)-j) ≤ U p A j by have := nonneg r; omega)
  · rw [tri_nonpos (by omega : (r:ℤ)-j ≤ 0)] at cap ⊢
    exact le_antisymm cap (nonneg j)

/-- At a strict cut to the right of the central hole of the first
2r labels, their stabilized contribution equals the full triangular tail. -/
def middleBand (N r s : ℕ) : Finset (Fin N) := low N (2*s) \ low N (2*r)
@[simp] theorem mem_middleBand {i : Fin N} :
    i ∈ middleBand N r s ↔ 2*r ≤ i.val ∧ i.val < 2*s := by
  rw [middleBand,mem_sdiff,mem_low,mem_low]
  omega
def shadow (p : Config N) (r s : ℕ) (j : ℤ) := tri ((r:ℤ)-j) + U p (middleBand N r s) j
def shadowD (p : Config N) (r s : ℕ) (j : ℤ) := Dpos s (shadow p r s) j
def shadowInv (p : Config N) (r s : ℕ) (a : ℤ) :=
  ∀ j : ℤ, a < j → j ≤ s → shadowD p r s j ≤ 0

theorem U_split (p : Config N) (hrs : r < s) (j : ℤ) :
    U p (low N (2*s)) j = U p (low N (2*r)) j + U p (middleBand N r s) j := by
  have sub : low N (2*r) ⊆ low N (2*s) := by
    intro i hi
    rw [mem_low] at hi ⊢
    omega
  unfold U middleBand
  exact (add_comm _ _).trans (sum_sdiff sub) |>.symm

theorem U_unchanged {Y : Finset (Fin N)} {D : Set ℤ}
    (h : Relation.ReflTransGen (SubsetFire X D) p q) (hdis : Disjoint X Y) :
    U q Y = U p Y := by
  induction h with
  | refl => rfl
  | tail _ hf ih =>
    refine Eq.trans ?_ ih
    funext j
    exact sum_congr rfl fun k hk => by rw [hf.outside k (disjoint_right.mp hdis hk)]

theorem shadowD_lap (p : Config N) (hrs : r < s) {j : ℤ} (hj : j ≤ r) :
    shadowD p r s (j-1) + shadowD p r s (j+1) - 2*shadowD p r s j =
    occ p (middleBand N r s) j := by
  have e := Dpos_lap (shadow p r s) (s:=s) (show j < s by omega)
  have u := U_lap p (middleBand N r s) j
  have v := tri_diff2 ((r:ℤ)-j)
  rw [if_pos (by omega : 0 ≤ (r:ℤ)-j)] at v
  change _ = occ _ _ _ at u
  unfold shadowD
  generalize a : Dpos s (shadow p r s) (j-1) = x at e ⊢
  generalize b : Dpos s (shadow p r s) (j+1) = y at e ⊢
  generalize c : Dpos s (shadow p r s) j = z at e ⊢
  unfold shadow at e
  rw [show (r:ℤ)-(j-1)=↑r-j+1 by omega, show (r:ℤ)-(j+1)=↑r-j-1 by omega] at e
  omega

theorem occ_pair {i j : Fin N} (hij : i < j) (he : p i = p j) (hi : i ∈ X) (hj : j ∈ X) :
    2 ≤ occ p X (p i) := by
  have h : 1 < #(X.filter fun k => p k = p i) := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,he.symm⟩,ne_of_lt hij⟩
  unfold occ
  omega
theorem occ_single {i : Fin N} (p : Config N) (hi : i ∈ X) : 1 ≤ occ p X (p i) := by
  have h : 0 < #(X.filter fun k => p k = p i) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  unfold occ
  omega

/-- Two middle chips at the same site require one unit of slack.
At the first site above the hole the left neighbour is bounded by the slope. -/
theorem shadow_pair {a j : ℤ} (hrs : r < s) (har : a < r)
    (inv : shadowInv p r s a) (bd : shadowD p r s a ≤ 1)
    (hj : a < j) (ht : j < s) (hot : 2 ≤ occ p (middleBand N r s) j) :
    shadowD p r s j < 0 := by
  have hi := inv (j+1) (by omega) (by omega)
  by_cases e : j ≤ r
  · have h := shadowD_lap p hrs e
    by_cases b : a = j-1
    · subst a; omega
    · have lo := inv (j-1) (by omega) (by omega)
      omega
  · have lo := inv (j-1) (by omega) (by omega)
    have he : shadowD p r s (j-1) + shadowD p r s (j+1) - 2*shadowD p r s j =
        occ p (middleBand N r s) j - 1 := by
      have h := Dpos_lap (shadow p r s) ht
      have u := U_lap p (middleBand N r s) j
      change _ = occ _ _ _ at u
      unfold shadowD shadow at *
      rw [tri_nonpos (by omega : (r:ℤ)-(j-1) ≤ 0),tri_nonpos (by omega : (r:ℤ)-(j+1) ≤ 0),
        tri_nonpos (by omega : (r:ℤ)-j ≤ 0)] at h
      simp only [Dpos,tri_nonpos (by omega : (r:ℤ)-(j-1) ≤ 0),
        tri_nonpos (by omega : (r:ℤ)-(j+1) ≤ 0),
        tri_nonpos (by omega : (r:ℤ)-j ≤ 0)] at h ⊢
      omega
    omega

/-- Convexity between the hole and r forces strict slack to the left
of any occupied middle site, once we keep one cell away from the hole. -/
theorem shadow_mixed {a x : ℤ} (hrs : r < s) (inv : shadowInv p r s a)
    (hx : x ≤ r) (hot : 1 ≤ occ p (middleBand N r s) x)
    (j : ℤ) (hj : j ≤ x) (ha : a+1 < j) : shadowD p r s j < 0 := by
  induction j,hj using Int.leInductionDown with
  | base =>
    have h := shadowD_lap p hrs hx
    have lo := inv (x-1) (by omega) (by omega)
    have hi := inv (x+1) (by omega) (by omega)
    omega
  | pred j h ih =>
    have lap := shadowD_lap p hrs (show j-1 ≤ r by omega)
    have nz : 0 ≤ occ p (middleBand N r s) (j-1) := Int.natCast_nonneg _
    have lo := inv (j-1-1) (by omega) (by omega)
    rw [sub_add_cancel] at lap
    have hi := ih (by omega)
    omega

theorem shadow_boundary {p : Config (2*m+1)} (hp : Reach p) (hrs : r < s)
    (har : g r p < r) (inv : shadowInv p r s (g r p)) :
    shadowD p r s (g r p) ≤ 1 := by
  obtain ⟨q,hq,path,stable⟩ := stabilize_subset hp (low _ (2*r)) Set.univ
  have fix : U q (middleBand _ r s) = U p (middleBand _ r s) := by
    apply U_unchanged path
    exact disjoint_left.mpr fun i hi hh => (mem_sdiff.mp hh).2 hi
  have link (j : ℤ) (hj : g r p ≤ j) :
      Dpos s (U q (low _ (2*s))) j = shadowD p r s j := by
    have lb := g_nonneg hp r
    have gh : g r q ≤ j := by rwa [g_run path]
    have eq := stable_low_tail hq (r:=r) (fun z => stable z (Set.mem_univ _))
      (show 0 ≤ j by omega) gh
    unfold shadowD Dpos shadow
    rw [U_split q hrs,fix,eq]
  have b := (U_slope hq s).pos (g r p) (g_nonneg hp r) (by omega)
  rw [link _ le_rfl, link _ (by omega)] at b
  have c := inv (g r p+1) (by omega) (by omega)
  omega

theorem shadow_step {p q : Config (2*m+1)} (hp : Reach p) (hf : Fires p q)
    (hrs : r < s) (hbr : g r q < r) (inv : shadowInv p r s (g r p)) :
    shadowInv q r s (g r q) := by
  have hab := g_mono hp hf r
  have har : g r p < r := by omega
  have bd := shadow_boundary hp hrs har inv
  have hq : Reach q := Relation.ReflTransGen.tail hp hf
  obtain ⟨i,j,hij,he,hi,hj,rest⟩ := hf
  intro z hz ht
  have old := inv z (by omega) ht
  have eq :
      shadowD q r s z - shadowD p r s z =
      (if i ∈ middleBand _ r s then max 0 (p i-1-z) - max 0 (p i-z) else 0) +
      (if j ∈ middleBand _ r s then max 0 (p i+1-z) - max 0 (p i-z) else 0) := by
    have h := sum_change hij rest (middleBand _ r s) (fun x => max 0 (x-z))
    rw [hi,hj,←he] at h
    unfold shadowD Dpos shadow U
    omega
  by_cases c : j ∈ middleBand _ r s
  · rw [if_pos c] at eq
    by_cases d : i ∈ middleBand _ r s
    · rw [if_pos d] at eq
      by_cases e : z = p i
      · have jle := low_bound hq (t:=2*s) (i:=j) (mem_low.mpr (mem_middleBand.mp c).2)
        have hh := occ_pair hij he d c
        have sl := shadow_pair hrs har inv bd (show g r p < p i by omega) (by omega) hh
        rw [e] at eq ⊢; omega
      · omega
    · rw [if_neg d] at eq
      by_cases e : z ≤ p i
      · have im : i ∈ low _ (2*r) := by
          rw [mem_middleBand] at d c
          rw [mem_low]
          omega
        have jm : j ∉ low _ (2*r) := by rw [mem_low]; have := mem_middleBand.mp c; omega
        have pay := g_pay hp hij he hi hj rest im jm (by omega)
        have xle := low_bound hp im
        have hot := occ_single p c
        rw [← he] at hot
        have sl := shadow_mixed hrs inv (show p i ≤ r by omega) hot z e (by omega)
        omega
      · omega
  · rw [if_neg c] at eq
    split_ifs at eq <;> omega

theorem shadow_all {p : Config (2*m+1)} (hp : Reach p) (hrs : r < s)
    (hg : g r p < r) : shadowInv p r s (g r p) := by
  induction hp with
  | refl =>
    intro j hj _
    have h := g_nonneg (N:=2*m+1) (p:=fun _ => 0) .refl r
    have hz : (0:ℤ) ≤ j := by omega
    have mono (x y : ℤ) (hxy : x ≤ y) : tri x ≤ tri y := by
      induction y,hxy using Int.leInduction with
      | base => exact le_rfl
      | succ y _ ih =>
        have ht := tri_prev (y+1)
        rw [add_sub_cancel_right] at ht
        omega
    unfold shadowD Dpos shadow
    have ha : U (fun _ => 0) (middleBand (2*m+1) r s) j = 0 := by
      simp [U,max_eq_left (by omega : -j ≤ 0)]
    rw [ha, add_zero]
    exact sub_nonpos.mpr (mono _ _ (by omega))
  | tail hp hf ih =>
    exact shadow_step hp hf hrs hg (ih ((g_mono hp hf r).trans_lt hg))

theorem same_side_even {p : Config (2*m+1)} (hp : Reach p) (hrs : r < s)
    (hg : g r p < r) {i : Fin (2*m+1)} (hi : i ∈ low _ (2*s)) :
    p i < s := by
  by_cases h : i ∈ low _ (2*r)
  · have h' := low_bound hp h
    omega
  have mid : i ∈ middleBand _ r s := mem_sdiff.mpr ⟨hi,h⟩
  have inv := shadow_all hp hrs hg
  have h' := inv (s-1) (by omega) (by omega)
  unfold shadowD Dpos shadow at h'
  rw [tri_nonpos (by omega : (r:ℤ)-(s-1) ≤ 0),
      tri_nonpos (by omega : (s:ℤ)-(s-1)-1 ≤ 0)] at h'
  have a : max 0 (p i - (s-1)) ≤ U p (middleBand _ r s) (s-1) :=
    single_le_sum (f:=fun k => max 0 (p k - (s-1))) (fun _ _ => le_max_left _ _) mid
  omega

theorem g_le_saturated (hp : Reach p) {j : ℤ} (hj : 0 ≤ j) (hjr : j ≤ r)
    (sat : U p (low N (2*r)) j = tri ((r:ℤ)-j)) : g r p ≤ j := by
  have h := score_le (d:=none) p (low N (2*r)) (r-1) (z:=j) trivial
  have h1 := score_incr p (low N (2*r)) (r-1) j
  rw [sub_add_cancel, score_from_cap p _ r hj hjr, sat] at h1
  unfold g hole
  rw [F_low hp le_rfl]
  omega

theorem g_lt_extreme (hp : Reach p) {i : Fin N} (hi : i ∈ low N (2*r))
    (he : p i = (r:ℤ)) : g r p < r := by
  have hir := mem_low.mp hi
  have hr : 0 ≤ (r:ℤ)-1 := by omega
  have lo : max 0 (p i - ((r:ℤ)-1)) ≤ U p (low N (2*r)) (r-1) :=
    single_le_sum (f:=fun k => max 0 (p k - ((r:ℤ)-1))) (fun _ _ => le_max_left _ _) hi
  have b := U_low_even_le hp r hr
  have eq : tri ((r:ℤ)-(r-1)) = 1 := by rw [show (r:ℤ)-(r-1)=1 by omega]; decide
  have h := g_le_saturated hp hr (by omega : (r:ℤ)-1 ≤ r) (by omega)
  omega

theorem g_earlier (hp : Reach p) (h : Relation.ReflTransGen Fires p q) (r : ℕ) :
    g r p ≤ g r q := by
  induction h with
  | refl => exact le_rfl
  | tail ht hf ih => exact ih.trans (g_mono (Relation.ReflTransGen.trans hp ht) hf r)

/-- If an earlier prefix can still reach its rightmost position, then no
larger prefix has a chip at its own rightmost position now. -/
theorem same_side_future {p q : Config (2*m+1)} (hp : Reach p)
    (pq : Relation.ReflTransGen Fires p q) (hrs : r < s)
    {i j : Fin (2*m+1)} (hi : i ∈ low _ (2*r)) (he : q i = (r:ℤ))
    (hj : j ∈ low _ (2*s)) : p j < s :=
  same_side_even hp hrs ((g_earlier hp pq r).trans_lt
    (g_lt_extreme (Relation.ReflTransGen.trans hp pq) hi he)) hj

end A282901.Holes
end

/- Eta -/
section
/-! An occupied right endpoint is detected by positive dual excess at the
preceding site. For an exterior subset, the excess can only drop along a
history avoiding the cut, or when the exterior is too small for a new chip
at the cut to increase the stabilized maximum. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes

variable {N m u t : ℕ} {p q : Config N} {X Y : Finset (Fin N)} {x y z a : ℤ}

theorem Holes.debt_subset (p : Config N) (h : X ⊆ Y) (a : ℤ) :
    debt p X a ≤ debt p Y a := by
  obtain ⟨z,e⟩ := debt_witness p X a
  have sub : U p X z ≤ U p Y z :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_left ..)
  have := debt_cover p Y a z
  omega

theorem Holes.debt_stable
    (st : ∀ z : ℤ, #(X.filter fun i => p i = z) ≤ 1) :
    0 < debt p X a ↔ ∃ i ∈ X, a < p i := by
  constructor
  · intro pos
    by_contra! no
    have top {z : ℤ} (hz : a ≤ z) : U p X z = 0 := by
      apply sum_eq_zero
      intro i hi
      have := no i hi
      omega
    have hi : score p X a a = parab (a+1) := by
      unfold score
      rw [top le_rfl]
      have h := debt_identity a a
      rw [sub_self,show parab 0 = 0 by decide] at h
      omega
    have left (z : ℤ) (hz : z ≤ a) :
        score p X a z ≤ score p X a a ∧ score p X a z ≤ score p X a (z+1) := by
      induction z,hz using Int.leInductionDown with
      | base =>
        have h := score_step p X a a
        have h' := U_step p X a
        rw [top le_rfl,top (by omega)] at h'
        omega
      | pred i _ ih =>
        have h := score_lap p X a i
        have h' : occ p X i ≤ 1 := by unfold occ; have := st i; omega
        rw [sub_add_cancel]
        omega
    obtain ⟨z,hz,eq⟩ := attains none p X a
    unfold debt at pos
    by_cases h : z ≤ a
    · have := left z h
      omega
    · unfold score at eq
      rw [top (by omega)] at eq
      have := debt_identity a z
      have := parab_nonneg (z-a)
      omega
  · rintro ⟨i,hi,h⟩
    have h1 : max 0 (p i-a) ≤ U p X a :=
      single_le_sum (f:=fun j => max 0 (p j-a)) (fun _ _ => le_max_left ..) hi
    have := debt_ge_U p X a
    omega

theorem Eta.of_saturated (hx : x < (u:ℤ))
    (sat : U p (low N (2*u)) x = tri ((u:ℤ)-x)) : Eta p u x := by
  have h := debt_cover p (exterior p (2*u) x) ((u:ℤ)-1) x
  rw [U_exterior p _ le_rfl,sat] at h
  unfold Eta
  nlinarith [twice_parab (x-((u:ℤ)-1)),twice_tri (show 0 ≤ (u:ℤ)-x by omega)]

theorem Eta.label (h : Eta p u x) (hp : Reach p) (hu : 1 ≤ u) :
    ∃ i : Fin N, i.val+1 = 2*u ∧ x < p i := by
  by_contra! no
  have sub : exterior p (2*u) x ⊆ low N (2*(u-1)+1) := by
    intro i hi
    simp only [mem_exterior,mem_low] at *
    by_contra hn
    exact not_lt_of_ge (no i (by omega)) hi.2
  have b := debt_subset p sub ((u:ℤ)-1)
  rw [show (u:ℤ)-1 = ((u-1:ℕ):ℤ) by omega,debt_odd_low hp] at b
  unfold Eta at h
  rw [show (u:ℤ)-1 = ((u-1:ℕ):ℤ) by omega] at h
  omega

theorem Eta.realize {p : Config (2*m+1)} (h : Eta p u x)
    (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x)
    (he' : remF m p (x+1) = height m (x+1)) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (OldRight x) p q ∧
      (∀ i, x < q i ↔ x < p i) ∧ ∃ i ∈ low (2*m+1) (2*u), q i = (u:ℤ) := by
  let X := exterior p (2*u) x
  obtain ⟨q,hq,ht,hf⟩ := stabilize_subset hp X Set.univ
  obtain ⟨ho,hs⟩ := subset_right hp hx he he' (fun _ hi => (mem_exterior.mp hi).2) ht
  have pos : 0 < debt q X ((u:ℤ)-1) := by
    unfold debt
    rw [F_run ht]
    exact h
  obtain ⟨i,hi,e⟩ := (debt_stable (fun z => hf z trivial)).mp pos
  have hi' := exterior_le p (2*u) x hi
  have := low_bound hq hi'
  exact ⟨q,hq,ho,hs,i,hi',by omega⟩

theorem exterior_away (h : FiresAt p q y) (hxy : y ≠ x) (t : ℕ) (a : ℤ) :
    debt q (exterior q t x) a ≤ debt p (exterior p t x) a := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,rest⟩ := h
  have sub : exterior q t x ⊆ exterior p t x := by
    intro k hk
    simp only [mem_exterior] at hk ⊢
    by_cases hki : k = i
    · subst k; omega
    by_cases hkj : k = j
    · subst k; omega
    rw [rest _ hki hkj] at hk
    exact hk
  have l := lower_of_pair (p:=p) (q:=q) (X:=exterior p t x)
    hij (hi.trans hj.symm) (hl.trans (by rw [hi])) (hr.trans (by rw [hj])) rest (by
      simp only [mem_exterior]
      omega)
  exact (debt_subset q sub a).trans (l.dec a)

theorem Holes.debt_of_small_add
    (h : ∀ z, U q Y z = U p X z + max 0 (y-z)) (small : (#X:ℤ) ≤ a-y) :
    debt q Y a ≤ debt p X a := by
  obtain ⟨z,eq⟩ := debt_witness q Y a
  rw [h] at eq
  by_cases hz : y ≤ z
  · have := debt_cover p X a z
    omega
  have cov := debt_cover p X a (z+1)
  rw [show z+1-a=z-a+1 by omega, parab_step] at cov
  have := U_step p X z
  have := tail_bounds p X z
  omega

theorem exterior_cut (h : FiresAt p q x)
    (small : ∀ j ∈ low N t, q j = x+1 → p j = x →
      (#(exterior p t x):ℤ) ≤ a-(x+1)) :
    debt q (exterior q t x) a ≤ debt p (exterior p t x) a := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,rest⟩ := h
  have same (z : ℤ) : U q (exterior p t x) z = U p (exterior p t x) z := by
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_exterior.mp hk).2
    rw [rest k (by rintro rfl;omega) (by rintro rfl;omega)]
  have left (k) (hk : k ≠ j) : k ∈ exterior q t x ↔ k ∈ exterior p t x := by
    simp only [mem_exterior]
    by_cases hki : k = i
    · subst k; omega
    rw [rest k hki hk]
  by_cases h : j ∈ low N t
  · have add : exterior q t x = insert j (exterior p t x) := by
      ext k
      by_cases hk : k = j
      · subst k
        simp [hr,mem_low.mp h]
      simpa only [mem_insert, hk, false_or] using left k hk
    refine debt_of_small_add (y:=x+1) ?_ (small j h hr hj)
    intro z
    rw [add,←same z]
    unfold U
    rw [sum_insert (by simp [hj]),hr, add_comm]
  · have eq : exterior q t x = exterior p t x := by
      ext k
      by_cases hk : k = j
      · subst k
        simp [show ¬j.val < t by rwa [mem_low] at h]
      exact left k hk
    rw [eq]
    obtain ⟨z,e⟩ := debt_witness q (exterior p t x) a
    rw [same] at e
    exact e ▸ debt_cover p (exterior p t x) a z

theorem Run.exterior_segment (R : Run N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.T)
    (quiet : ∀ k, i ≤ k → k < j → R.site k ≠ x) (t : ℕ) (a : ℤ) :
    debt (R.p j) (exterior (R.p j) t x) a ≤ debt (R.p i) (exterior (R.p i) t x) a := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (exterior_away (R.move k hj) (quiet k hk (by omega)) _ _).trans
      (ih (by omega) (fun l hl hl' => quiet l hl (by omega)))

end A282901
end

/- Markers -/
section
/-! Backwards propagation from right marks, and uniqueness of their threshold. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Holes
variable {m s u : ℕ} {R : Run (2*m+1)} {x y : ℤ}

/-- The upper bound used only when the right carrier is a low label,
and only at a noncentral missing entrance. -/
def CarrierBound (R : Run (2*m+1)) : Prop :=
  ∀ {x : ℤ} {u : ℕ}, R.Missing x → 1 ≤ x → x+1 < (u:ℤ) → u < m →
    ∀ j ∈ low (2*m+1) (2*u), R.p (R.enter x+1) j = x+1 → R.p (R.enter x) j = x →
      (#(exterior (R.p (R.enter x)) (2*u) x):ℤ) ≤ (u:ℤ)-x-2

theorem RightMark.eta (h : R.RightMark s x) : Eta (R.p (R.enter x)) s x :=
  Eta.of_saturated h.active h.saturated

theorem eta_pred (bound : R.CarrierBound) (hx : 0 ≤ x) (hu : x+1 < (u:ℤ)) (hm : u < m)
    (ok : 1 ≤ x ∨ remF m (R.p (R.enter x)) (x+1) = height m (x+1))
    (h : Eta (R.p (R.enter (x+1))) u (x+1)) : Eta (R.p (R.enter x)) u x := by
  have en := R.entry_right (show 0 ≤ x+1 by omega) (show x+1 < (m:ℤ) by omega)
  rcases R.enter_cases hx (show x+1 < (m:ℤ) by omega) with reg|mis
  · have a := R.exterior_segment reg.ordered.le en.1.le reg.quiet (2*u) ((u:ℤ)-1)
    have b := debt_subset (R.p (R.enter x))
      (exterior_mono (R.p (R.enter x)) (le_refl (2*u)) (show x ≤ x+1 by omega)) ((u:ℤ)-1)
    exact lt_of_lt_of_le h (a.trans b)
  · have hx' : 1 ≤ x := by
      rcases ok with e|e
      · exact e
      have ei := mis.value
      unfold height at e ei
      rw [abs_of_nonneg hx] at ei
      rw [abs_of_nonneg (by omega : 0 ≤ x+1)] at e
      omega
    have event := R.move _ mis.entry.1
    rw [mis.entry.2.1] at event
    have c := exterior_cut (a:=(u:ℤ)-1) (t:=2*u) event (by
      intro j hj h1 h2
      have := bound mis hx' hu hm j hj h1 h2
      omega)
    have first := R.exterior_segment (i:=R.enter x+1) (j:=R.outlet x+1) (x:=x)
      (by have := mis.first; omega) mis.back.1
      (fun k hk hk' => mis.quiet k hk (by omega)) (2*u) ((u:ℤ)-1)
    have middle := debt_subset (R.p (R.outlet x+1))
      (exterior_mono (R.p (R.outlet x+1)) (le_refl (2*u)) (show x ≤ x+1 by omega)) ((u:ℤ)-1)
    have last := R.exterior_segment (i:=R.outlet x+1) (j:=R.enter (x+1)) (x:=x+1)
      mis.last en.1.le (fun k hk hk' he => by
        have := mis.unique k (by have := mis.first; omega) hk' he
        omega) (2*u) ((u:ℤ)-1)
    exact lt_of_lt_of_le h (last.trans (middle.trans (first.trans c)))

theorem eta_earlier (bound : R.CarrierBound) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hu : y < (u:ℤ)) (hm : u < m)
    (ok : 1 ≤ x ∨ remF m (R.p (R.enter x)) (x+1) = height m (x+1))
    (h : Eta (R.p (R.enter y)) u y) : Eta (R.p (R.enter x)) u x := by
  induction x,hxy using Int.leInductionDown with
  | base => exact h
  | pred z hz ih =>
    apply eta_pred bound hx (by omega) hm ok
    rw [sub_add_cancel]
    exact ih (by omega) (Or.inl (by omega))

theorem RightMark.eta_le (h : R.RightMark s x) (hu : Eta (R.p (R.enter x)) u x) :
    u ≤ s := by
  by_contra! lt
  have e := R.entry_right h.nonneg h.bound
  obtain ⟨q,hq,ht,hs,i,hi,he⟩ := hu.realize (R.reach e.1.le) h.nonneg e.2.2 h.value
  have heq := (OldRight.eq_of_le ht le_rfl).trans e.2.2
  have eq : tail q (low _ (2*s)) x = (s:ℤ)-x := by
    change (#(exterior q (2*s) x):ℤ) = _
    rw [exterior_eq_of_lt q _ _ x hs]
    exact h.many
  have sat := boundary_saturated hq h.nonneg h.bound heq (s:=s) (by
    rw [oldRem,(OldRight.separates ht h.value).1,eq]; omega)
  have hg := g_le_saturated hq h.nonneg h.active.le sat
  exact (same_side_even hq lt (hg.trans_lt h.active) hi).ne he

theorem RightMark.unique_of_le (h : R.RightMark s x) (h' : R.RightMark u y)
    (bound : R.CarrierBound) (hxy : x ≤ y) : s = u := by
  have a := h.eta_le (eta_earlier bound h.nonneg hxy h'.active h'.lt (Or.inr h.value) h'.eta)
  apply le_antisymm _ a
  by_contra! lt
  have en := R.entry_right h.nonneg h.bound
  have en' := R.entry_right h'.nonneg h'.bound
  have htime : R.enter x ≤ R.enter y := by
    rcases hxy.eq_or_lt with eq|hle
    · rw [eq]
    exact (R.enter_lt h.nonneg hle h'.bound).le
  obtain ⟨i,hi,he⟩ := h'.label
  obtain ⟨j,hj,hf⟩ := h.label
  exact (same_side_future (R.reach en.1.le) (R.segment htime en'.1.le) lt
    (mem_low.mpr (by omega : i.val < 2*u)) he (mem_low.mpr (by omega : j.val < 2*s))).ne hf

theorem RightMark.unique_of_bound (h : R.RightMark s x) (h' : R.RightMark u y)
    (bound : R.CarrierBound) : s = u := by
  rcases le_total x y with hxy|hxy
  · exact h.unique_of_le h' bound hxy
  exact (h'.unique_of_le h bound hxy).symm

end A282901.Run
end

/- Carrier -/
section
/-! A low right carrier forces every comparison on the missing layer to be low.
This proves the backward-propagation bound, not just an implication using it. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Holes

variable {m : ℕ} {R : Run (2*m+1)} {x z : ℤ} {s u t : ℕ}

theorem Missing.turning (h : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ)) :
    R.Turning (height m x) x := by
  have hh : height m x = (m:ℤ)-x := by unfold height; rw [abs_of_nonneg hx]; omega
  obtain ⟨y,hy,_⟩ := R.turning_exists (H:=height m x) (by omega) (by omega)
  have h' := onLayer_bounds.mp hy.layer
  have e : y = x := by
    by_contra hne
    have hyx : y < x := by omega
    have hr := hy.right_shape (x:=x) (onLayer_bounds.mpr (by omega)) hyx
    have hv := h.value
    unfold enter at hv; omega
  rwa [e] at hy

theorem Missing.compare (h : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (hl : -x ≤ z) (hr : z ≤ x) :
    remF m (R.p (R.time (height m x) z)) (z-1) = height m x-1 ∧
    remF m (R.p (R.time (height m x) z)) (z+1) = height m x ∧
    cnt (R.p (R.time (height m x) z)) z = 2 := by
  have hh : height m x = (m:ℤ)-x := by unfold height; rw [abs_of_nonneg hx]; omega
  have hl' : OnLayer m (height m x) z := onLayer_bounds.mpr (by omega)
  rcases hr.eq_or_lt with rfl|hlt
  · have he := (R.time_event hl').shape hl'
    have hv := h.value
    unfold enter at hv; omega
  · exact (h.turning hx hm).left_shape hl' hlt

theorem Missing.propagate (h : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (hL : AllLow (R.p (R.enter x)) t x) (hl : -x ≤ z) (hr : z ≤ x) :
    AllLow (R.p (R.time (height m x) z)) t z ∧
    below (R.p (R.enter x)) (low _ t) x =
      below (R.p (R.time (height m x) z)) (low _ t) z + (x-z) := by
  have hh : height m x = (m:ℤ)-x := by unfold height; rw [abs_of_nonneg hx]; omega
  induction z, hr using Int.leInductionDown with
  | base => exact ⟨hL, by simp [enter]⟩
  | pred z hz ih =>
    have ha := R.time_event (H:=height m x) (x:=z-1) (onLayer_bounds.mpr (by omega))
    have hb := R.time_event (H:=height m x) (x:=z-1+1) (onLayer_bounds.mpr (by omega))
    have hc := (h.turning hx hm).left (z-1) (by omega) (by omega)
    have hd := h.compare hx hm hl (by omega)
    have he := h.compare (z:=z-1+1) hx hm (by omega) (by omega)
    have hi := ih (by omega)
    have hf := along_right (t:=t) ha hb hc hd.2.1
      (by rw [sub_add_cancel,← he.1,sub_add_cancel]) hd.2.2 he.2.2
      (by rw [sub_add_cancel]; exact hi.1)
    rw [sub_add_cancel] at hf
    exact ⟨hf.1,by omega⟩

theorem Missing.carrier_general (h : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (ht : t ≤ 2*m+1) {j : Fin (2*m+1)} (hj : j ∈ low _ t)
    (ho : R.p (R.enter x+1) j = x+1) (hi : R.p (R.enter x) j = x) :
    tail (R.p (R.enter x)) (low _ t) x ≤
      (t:ℤ)-(2*x+2)-(m-x-1)+max 0 ((↑((2*m+1-t)/2):ℤ)-x) := by
  have hh : height m x = (m:ℤ)-x := by unfold height; rw [abs_of_nonneg hx]; omega
  have hc := h.compare (z:=x) hx hm (by omega) le_rfl
  have hL := allLow_of_right h.entry.step hc.2.2 hj hi ho
  have ha := h.propagate hx hm hL le_rfl (by omega)
  have he := R.time_event (H:=height m x) (x:=-x) (onLayer_bounds.mpr (by omega))
  have hq := h.compare hx hm le_rfl (by omega)
  have hd : height m (x+1) = height m x - 1 := by
    unfold height; rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)]; omega
  have hb := boundary_left (R.reach he.1.le) hx hm he.2.2 (hq.1.trans hd.symm) ht
  have hr := ha.1.below
  have ht' := tail_below (R.p (R.enter x)) (low _ t) x
  have hu := low_card_le (2*m+1) t
  omega

theorem Missing.carrier_even (h : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (hu : u ≤ m) {j : Fin (2*m+1)} (hj : j ∈ low _ (2*u))
    (ho : R.p (R.enter x+1) j = x+1) (hi : R.p (R.enter x) j = x) :
    tail (R.p (R.enter x)) (low _ (2*u)) x ≤
      (u:ℤ)-x-1-min x ((m:ℤ)-u) := by
  have hb := h.carrier_general hx hm (by omega : 2*u ≤ 2*m+1) hj ho hi
  omega

theorem Missing.return_bound (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) (t : ℕ) :
    tail (R.p (R.outlet x+1)) (low _ t) x ≤ max 0 ((↑(t/2):ℤ)-x) :=
  boundary_return (R.reach h.back.1) hx hm h.old_right h.old_left t

theorem Missing.charge (h : R.Missing x) :
    ∃ a b : Fin (2*m+1),
      R.p (R.enter x) a = x ∧ R.p (R.enter x+1) a = x+1 ∧
      R.p (R.outlet x) b = x+1 ∧ R.p (R.outlet x+1) b = x ∧
      ∀ t : ℕ, tail (R.p (R.outlet x+1)) (low _ t) x =
        tail (R.p (R.enter x)) (low _ t) x + (if a.val < t then 1 else 0) -
          (if b.val < t then 1 else 0) := by
  have h1 : remF m (R.p (R.enter x+1)) x = remF m (R.p (R.outlet x)) x := by
    have he := h.old_left
    have hb := h.old_right
    rw [h.back.step.rem,if_neg (by omega),sub_zero] at he
    rw [h.entry.after,he,←hb,h.back.after]
  have h2 : remF m (R.p (R.enter x+1)) (x+1) = remF m (R.p (R.outlet x)) (x+1) := by
    rw [h.entry.step.rem,if_neg (by omega),sub_zero,h.value,h.back.2.2]
  obtain ⟨i,a,hia,hi,ha,hl,hr,hrest⟩ := h.entry.step
  obtain ⟨b,j,hbj,hb,hj,hl',hr',hrest'⟩ := h.back.step
  refine ⟨a,b,ha,hr,hb,by rw [hl',add_sub_cancel_right],?_⟩
  intro t
  have e := R.fixed_cut (i:=R.enter x+1) h.first h.back.1.le h1 h2 (low _ t)
  have a' := below_step hia (hi.trans ha.symm) (hl.trans (by rw [hi])) (hr.trans (by rw [ha]))
    hrest (low _ t) x
  have b' := below_step hbj (hb.trans hj.symm) (hl'.trans (by rw [hb]))
    (hr'.trans (by rw [hj])) hrest' (low _ t) x
  simp only [hi,hb,mem_low,true_and] at a' b'
  have e1 := tail_below (R.p (R.enter x)) (low _ t) x
  have e2 := tail_below (R.p (R.outlet x+1)) (low _ t) x
  split_ifs at a' b' ⊢ <;> omega

theorem carrier_bound (R : Run (2*m+1)) : R.CarrierBound := by
  intro x u h hx hu hm j hj ho hi
  have hb := h.carrier_general (by omega) (by omega) (by omega : 2*u ≤ 2*m+1) hj ho hi
  change tail _ _ _ ≤ _
  omega

theorem RightMark.unique (h : R.RightMark s x) (h' : R.RightMark u z) : s = u :=
  h.unique_of_bound h' R.carrier_bound

end A282901.Run
end

/- Missing -/
section
/-! Right-missing layer: exact output formula and the two-port obstruction.
The mirrored obstruction is obtained without repeating the threshold calculation. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Holes Chain
variable {m t u : ℕ} {x H z h i : ℤ} {R : Run (2*m+1)}

noncomputable def missA (R : Run (2*m+1)) (x : ℤ) (t : ℕ) :=
  (m:ℤ)+x-t + 2*tail (R.p (R.enter x)) (low _ t) x

noncomputable def missB (R : Run (2*m+1)) (x : ℤ) (t : ℕ) :=
  (m:ℤ)+x+1-t + 2*tail (R.p (R.outlet x+1)) (low _ t) x

theorem Missing.pre_bound (b : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) (t : ℕ) :
    tail (R.p (R.enter x)) (low _ t) x ≤
      max 0 ((↑(t/2):ℤ)-x) + (if t%2=0 then 0 else 1) := by
  have hp := R.reach b.entry.1.le
  have hn : height m (x+1) = height m x-1 := by
    unfold height; rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)]; omega
  split
  · have he := boundary_even hp hx (by omega) b.entry.2.2 (by rw [b.value,hn]; omega) (t/2)
    rwa [show 2*(t/2) = t by omega,← add_zero (max _ _)] at he
  · have he := boundary_raw hp hx (by omega) b.entry.2.2 t
    rw [oldRem,b.value,hn] at he
    omega

theorem Missing.soft_A (b : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (ht : |(m:ℤ)+x-t| ≤ (m:ℤ)-x-1) :
    R.missA x t ≤ (m:ℤ)-x-1+2 ∧
    (R.missA x t = (m:ℤ)-x-1+2 → t%2=1 ∧ x < ↑(t/2) ∧
      tail (R.p (R.enter x)) (low _ t) x = (↑(t/2):ℤ)-x+1) := by
  have e := b.pre_bound hx hm t
  rw [abs_le] at ht
  unfold missA
  by_cases hs : (↑(t/2):ℤ) ≤ x
  · rw [tail_of_low_left (R.reach b.entry.1.le) _ hs]; omega
  split_ifs at e <;> omega

theorem Missing.soft_B (b : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (ht : |(m:ℤ)+x+1-t| ≤ (m:ℤ)-x-1) :
    R.missB x t ≤ (m:ℤ)-x-1+2 ∧
    (R.missB x t = (m:ℤ)-x-1+2 → t%2=0 ∧ x < ↑(t/2) ∧
      tail (R.p (R.outlet x+1)) (low _ t) x = (↑(t/2):ℤ)-x) := by
  have e := b.return_bound hx hm t
  rw [abs_le] at ht
  unfold missB
  omega

theorem Missing.soft (b : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) :
    Soft ((m:ℤ)-x-1) ((m:ℤ)+x) (R.missA x) (R.missB x) m := by
  refine ⟨fun _ _ _ ht => (b.soft_A hx hm ht).1,
    fun _ _ _ ht => (b.soft_B hx hm ht).1,?_⟩
  intro t u _ ht _ hu h1 h2 et eu
  obtain ⟨to',tx,ta⟩ := (b.soft_A hx hm h1).2 et
  obtain ⟨ue,ux,ub⟩ := (b.soft_B hx hm h2).2 eu
  obtain ⟨a,c,ha,ha',_,_,f⟩ := b.charge
  have na : ¬ a.val < t := by
    intro hay
    have hr := b.carrier_general hx (by omega) (by omega : t ≤ 2*m+1) (mem_low.mpr hay) ha' ha
    omega
  have hc : c.val < t := by
    have he := f t
    rw [if_neg na] at he
    have hv := b.return_bound hx hm t
    split_ifs at he <;> omega
  by_contra! hlt
  have e := f u
  rw [if_pos (show c.val < u by omega),ub] at e
  have hpre := b.pre_bound hx hm u
  rw [if_pos ue] at hpre
  have au : a.val < u := by split_ifs at e <;> omega
  rw [if_pos au] at e
  have hu' := b.carrier_even hx (by omega) (by omega : u/2 ≤ m)
    (mem_low.mpr (by omega : a.val < 2*(u/2))) ha' ha
  rw [show 2*(u/2) = u by omega] at hu'
  omega

theorem Missing.left_formula (b : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (ht : t ≤ 2*m+1) :
    R.layerM ((m:ℤ)-x-1) ((m:ℤ)+x) t =
      max (Lin R ((m:ℤ)-x-1) ((m:ℤ)+x) t) (R.missA x t) := by
  have h := b.turning hx hm
  have hh : height m x = (m:ℤ)-x := by unfold height; rw [abs_of_nonneg hx]; omega
  have hc := b.compare hx hm (by omega) le_rfl
  have he := h.compare_Q h.layer le_rfl hc.2.2 hc.1 t
  have hu := tail_below (R.p (R.time (height m x) x)) (low _ t) x
  rw [Terminal.low_exact ht] at hu
  unfold Lin missA enter layerM
  rw [← hh,sub_add_cancel,he]
  unfold capLeft leftM
  omega

theorem Missing.right_formula (b : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ))
    (ht : t ≤ 2*m+1) :
    R.layerM ((m:ℤ)-x-1) ((m:ℤ)+x+1) t = R.missB x t := by
  have hy : height m (x+1) = (m:ℤ)-x-1 := by
    unfold height; rw [abs_of_nonneg (show 0 ≤ x+1 by omega)]; omega
  have he := R.layerQ_eq (x:=x) (H:=(m:ℤ)-x-1) (k:=R.outlet x+1)
    (by unfold CutCross; omega) b.back.1 (b.old_left.trans hy) (b.old_right.trans hy) t
  have hu := tail_below (R.p (R.outlet x+1)) (low _ t) x
  rw [Terminal.low_exact ht] at hu
  unfold layerM missB
  rw [he]; omega

theorem Turning.reg_right (h : R.Turning H z)
    (he : z = (m:ℤ)-H → remF m (R.p (R.time H z)) (z+1) = H-1) :
    Reg R (H-1) := by
  have hb := onLayer_bounds.mp h.layer
  have h0 : 0 ≤ (m:ℤ)-H := by omega
  have ht : height m ((m:ℤ)-H) = H := by unfold height; rw [abs_of_nonneg h0]; omega
  have ht' : height m ((m:ℤ)-H+1) = H-1 := by
    unfold height; rw [abs_of_nonneg (by omega : 0 ≤ (m:ℤ)-H+1)]; omega
  unfold Reg
  dsimp only
  rw [show (m:ℤ)-(H-1)-1 = m-H by omega,enter,ht,ht']
  rcases hb.2.2.eq_or_lt with h0|h0
  · rw [←h0]; exact he h0
  · exact (h.right_shape (onLayer_bounds.mpr (by omega)) h0).2.1

theorem Turning.reg_left (h : R.Turning H z)
    (he : z = H-m → remF m (R.p (R.time H z)) (z-1) = H-1) :
    Reg R.reflect (H-1) := by
  apply h.reflect.reg_right
  intro h0
  rw [R.reflect_time h.layer,reflect_p,remF_mirror (R.reach (R.time_event h.layer).1.le),
      show -(-z+1)=z-1 by omega]
  exact he (by omega)

theorem Turning.is_missing (h : R.Turning H z) (hH : 1 < H)
    (hz : z = (m:ℤ)-H) (hy : remF m (R.p (R.time H z)) (z+1) = H) : R.Missing z := by
  have hb := onLayer_bounds.mp h.layer
  have hx : 0 ≤ z := by omega
  rcases R.enter_cases hx (by omega : z+1 < (m:ℤ)) with q|q
  · have e := q.value
    have ht : height m z = H := by unfold height; rw [abs_of_nonneg hx]; omega
    have ht' : height m (z+1) = H-1 := by
      unfold height; rw [abs_of_nonneg (by omega : 0 ≤ z+1)]; omega
    rw [enter,ht,ht',hy] at e; omega
  · exact q

theorem Turning.cases (h : R.Turning H z) :
    R.Peak H z ∨
    (1 < H ∧ z = (m:ℤ)-H ∧ R.Missing z) ∨
    (1 < H ∧ -z = (m:ℤ)-H ∧ R.reflect.Missing (-z)) := by
  rcases h.shape with e|e|e
  · exact Or.inl ⟨h,e.2.2⟩
  · exact Or.inr <| Or.inl ⟨e.1,e.2.1,h.is_missing e.1 e.2.1 e.2.2.2.1⟩
  · have he : -z = (m:ℤ)-H := by omega
    refine Or.inr <| Or.inr ⟨e.1,he,h.reflect.is_missing e.1 he ?_⟩
    rw [R.reflect_time h.layer,reflect_p,remF_mirror (R.reach (R.time_event h.layer).1.le),
      show -(-z+1)=z-1 by omega]
    exact e.2.2.1

theorem exactPeak_of_formula
    (he : ∀ t, t ≤ 2*m+1 → R.layerM (H-1) i t = R.formula H i t) :
    ExactPeak R (H-1) i := by
  intro t _ ht
  rw [he t (by omega)]
  unfold formula Lin Rin
  simp only [sub_add_cancel]
  split <;> omega

theorem Peak.good (h : R.Peak H z) : GoodPorts R (H-1) ((m:ℤ)+z) := by
  refine .triple (h.1.reg_left fun _ => h.shape.1) (h.1.reg_right fun _ => h.shape.2)
    (h.one_perfect.imp exactPeak_of_formula exactPeak_of_formula) ?_
  intro t _ _
  rw [abs_sub_comm,h.gap]

theorem Missing.reg_left (b : R.Missing x) (hx : 0 ≤ x) (hm : x < (m:ℤ)) :
    Reg R.reflect ((m:ℤ)-x-1) := by
  have h := (b.turning hx hm).reg_left (fun _ => (b.compare hx hm (by omega) le_rfl).1)
  rwa [show height m x = (m:ℤ)-x by unfold height; rw [abs_of_nonneg hx]; omega] at h

theorem Missing.good (b : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) :
    GoodPorts R ((m:ℤ)-x-1) ((m:ℤ)+x) :=
  .missingRight (b.reg_left hx (by omega)) (by omega) _ _ (b.soft hx hm)
    (fun _ _ ht => b.left_formula hx (by omega) (by omega))
    (fun _ _ ht => b.right_formula hx (by omega) (by omega))

theorem soft_flip {A B : ℕ → ℤ} (s : Soft h i A B m) :
    Soft h (2*(m:ℤ)-i) (fun t => B (2*m+1-t)) (fun t => A (2*m+1-t)) m := by
  refine ⟨?_,?_,?_⟩
  · intro t ht ht' hh
    apply s.right _ (by omega) (by omega)
    rw [abs_le] at *; omega
  · intro t ht ht' hh
    apply s.left _ (by omega) (by omega)
    rw [abs_le] at *; omega
  · intro t u ht ht' hu hu' h1 h2 e1 e2
    rw [abs_le] at h1 h2
    have ho := s.anti (2*m+1-u) (2*m+1-t) (by omega) (by omega) (by omega) (by omega)
      (by rw [abs_le]; omega) (by rw [abs_le]; omega) e2 e1
    omega

theorem missing_left_good (b : R.reflect.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) :
    GoodPorts R ((m:ℤ)-x-1) ((m:ℤ)-x) := by
  have hs := soft_flip (b.soft hx hm)
  rw [show 2*(m:ℤ)-(m+x)=m-x by omega] at hs
  have hr := b.reg_left hx (by omega)
  rw [reflect_reflect] at hr
  refine .missingLeft hr (by omega) _ _ hs ?_ ?_
  · intro t ht ht'
    have e := b.right_formula hx (by omega) (t:=2*m+1-t) (by omega)
    rw [show (m:ℤ)+x+1=2*(m:ℤ)+1-(m-x) by omega,
      R.layerM_reflect (by unfold Internal; omega) (by omega : t ≤ 2*m+1)] at e
    exact e
  · intro t ht ht'
    have e := b.left_formula hx (by omega) (t:=2*m+1-t) (by omega)
    rw [show (m:ℤ)+x=2*(m:ℤ)+1-(m-x+1) by omega,
      R.layerM_reflect (by unfold Internal; omega) (by omega : t ≤ 2*m+1)] at e
    rw [e]
    unfold Lin Rin rightM
    omega

theorem Turning.good (h : R.Turning H z) : GoodPorts R (H-1) ((m:ℤ)+z) := by
  have hb := onLayer_bounds.mp h.layer
  rcases h.cases with hp|⟨hh,hz,b⟩|⟨hh,hz,b⟩
  · exact hp.good
  · have h' := b.good (by omega) (by omega)
    rwa [show (m:ℤ)-z-1=H-1 by omega] at h'
  · have h' := missing_left_good b (by omega) (by omega)
    rwa [show (m:ℤ)- -z-1=H-1 by omega,show (m:ℤ)- -z=m+z by omega] at h'

end A282901.Run
end

/- Inlet -/
section
/-! Ordinary entry bounds and the portions of a layer on which they
give the strict one-unit saving. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Chain
open Holes
variable {m t u : ℕ} {R : Run (2*m+1)} {P : Pivot} {h i j : ℤ}

theorem Mark.pos (ha : Mark R h t) : 0 < h := by
  obtain ⟨s,_,hs⟩ := ha
  have := hs.lt
  have := hs.active
  omega

theorem rightM_value (hr : Reg R h) (hh : 0 ≤ h) (hm : h < (m:ℤ)) (ht : t ≤ 2*m+1) :
    R.rightM (h+1) t = 2*(m:ℤ)+1-h-t+
      2*tail (R.p (R.enter ((m:ℤ)-h-1))) (low _ t) ((m:ℤ)-h-1) := by
  let x := (m:ℤ)-h-1
  have hx : 0 ≤ x := by unfold x; omega
  have hb : x < (m:ℤ) := by unfold x; omega
  have he : height m x = h+1 := by unfold height x; rw [abs_of_nonneg (by omega)]; omega
  have he' : height m (x+1) = h := by
    unfold height; rw [abs_of_nonneg (by omega)]; unfold x; omega
  have ent : R.reflect.time (h+1) (h+1-m) = R.enter x := by
    have e := R.reflect_enter (x:=x) (by rw [abs_of_nonneg hx]; omega)
    unfold Run.enter at e
    rw [height_neg,he] at e
    rw [show h+1-m = -x by unfold x; omega,e]
    unfold Run.enter; rw [he]
  have e := R.entry_right hx hb
  change remF m (R.p (R.enter x)) (x+1) = _ at hr
  have hl := leftCount_remF (R.p (R.enter x)) (x:=x) (by rw [abs_of_nonneg hx]; omega)
  rw [e.2.2,hr,he,he'] at hl
  have ht' := tail_below (R.p (R.enter x)) (low _ t) x
  rw [Terminal.low_exact ht] at ht'
  unfold Run.rightM Run.leftM Run.leftQ Run.lowIn
  rw [ent,Run.reflect_p,show h+1-m-1 = -x-1 by unfold x; omega,below_complement _ ht]
  change _ = 2*(m:ℤ)+1-h-t+2*tail (R.p (R.enter x)) (low _ t) x
  have hx' : x = (m:ℤ)-h-1 := rfl
  omega

theorem Reg.bound (hr : Reg R h) (hh : 0 ≤ h) (hm : h < (m:ℤ)) (ht : t ≤ 2*m+1) :
    R.rightM (h+1) t ≤ max |2*(m:ℤ)+1-h-t| (h+3) ∧
    (¬ Mark R h t → R.rightM (h+1) t ≤ max |2*(m:ℤ)+1-h-t| (h+2)) := by
  let x := (m:ℤ)-h-1
  have hx : 0 ≤ x := by unfold x; omega
  have hb : x < (m:ℤ) := by unfold x; omega
  have e := R.entry_right hx hb
  have a := boundary_regular (R.reach e.1.le) hx hb e.2.2 hr t
  have z := rightM_value hr hh hm ht
  have hx' : x = (m:ℤ)-h-1 := rfl
  rw [←hx'] at z
  have hge := le_abs_self (2*(m:ℤ)+1-h-t)
  constructor
  · omega
  · intro hn
    by_contra! h'
    apply hn
    refine ⟨t/2,by omega,hx,hb,by omega,hr,?_⟩
    rw [show 2*(t/2) = t by omega,←hx']
    omega

theorem Reg.left_bound (hl : Reg R.reflect h) (hh : 0 ≤ h) (hm : h < (m:ℤ)) (ht : t ≤ 2*m+1) :
    R.leftM (h+1) t ≤ max |h-t| (h+3) ∧
    (¬ Mark R.reflect h (2*m+1-t) → R.leftM (h+1) t ≤ max |h-t| (h+2)) := by
  have a := hl.bound (t:=2*m+1-t) hh hm (by omega)
  rw [Run.rightM,Run.reflect_reflect,Nat.sub_sub_self ht,
    show 2*(m:ℤ)+1-h-↑(2*m+1-t) = -(h-t) by omega,abs_neg] at a
  exact a

theorem Reg.left_limit (hl : Reg R.reflect h) (hi : Internal m h i) (ht : t ≤ 2*m+1)
    (hd : |i-t| ≤ h+1) : Lin R h i t ≤ h+2 ∧
    (h+1 < i ∨ ¬ Mark R.reflect h (2*m+1-t) → Lin R h i t ≤ h+1) := by
  have a := hl.left_bound hi.1 (by unfold Internal at hi; omega) ht
  have e := abs_le.mp hd
  have b := hi.2.1
  unfold Lin
  rw [abs_eq_max_neg] at a
  constructor
  · omega
  · rintro (hx|hx)
    · omega
    · have := a.2 hx; omega

theorem Reg.right_limit (hr : Reg R h) (hi : Internal m h i) (ht : t ≤ 2*m+1)
    (hd : |i-t| ≤ h+1) : Rin R h i t ≤ h+2 ∧
    (i+1 < 2*(m:ℤ)+1-h ∨ ¬ Mark R h t → Rin R h i t ≤ h+1) := by
  have a := hr.bound hi.1 (by unfold Internal at hi; omega) ht
  have e := abs_le.mp hd
  have b := hi.2.2
  unfold Rin
  rw [abs_eq_max_neg] at a
  constructor
  · omega
  · rintro (hx|hx)
    · omega
    · have := a.2 hx; omega

theorem GoodPorts.reg_left (ha : GoodPorts R h j) (hi : h+1 < j) :
    Reg R.reflect h := by cases ha <;> first | assumption | omega

theorem GoodPorts.reg_right (ha : GoodPorts R h j) (hi : j+2 < 2*(m:ℤ)+1-h) :
    Reg R h := by cases ha <;> first | assumption | omega

/-- Geometric and rank-recurrence layer data, independent of colouring. -/
structure Geometry (R : Run (2*m+1)) (P : Pivot) : Prop where
  turn : ∀ h : ℕ, h < m → R.Turning ((h:ℤ)+1) (P h-m)
  ports : ∀ h : ℕ, h < m → GoodPorts R h (P h)

namespace Geometry
variable {n : ℕ} (B : Geometry R P)

include B in
theorem valid : Valid m P := by
  intro n hn
  have e := onLayer_bounds.mp (B.turn n hn).layer
  omega

include B in
theorem left_eq (hi : Internal m n i) (hj : i < P n) (t : ℕ) :
    R.layerM n i t = max (Lin R n i t) (R.layerM ((n:ℤ)+1) (i+1) t - 1) := by
  have a := (B.turn n (internal_bound hi)).left_sweep (x:=i-m)
    (by unfold Internal at hi; omega) (by omega) t
  rw [add_sub_cancel_right,show (m:ℤ)+(i-m) = i by omega] at a
  exact a

include B in
theorem right_eq (hi : Internal m n i) (hj : P n + 1 < i) (ht : t ≤ 2*m+1) :
    R.layerM n i t = max (Rin R n i t) (R.layerM ((n:ℤ)+1) (i-1) t - 1) := by
  have a := (B.turn n (internal_bound hi)).right_sweep (x:=i-1-m)
    (by omega) (by unfold Internal at hi; omega) ht
  rw [add_sub_cancel_right,show (m:ℤ)+(i-1-m) = i-1 by omega,sub_add_cancel] at a
  exact a

end Geometry
end A282901.Chain
end

/- Geometry -/
section
/-! Canonical pivot, its symmetry and its non-peak descendants. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Chain
variable {m : ℕ} {R S : Run (2*m+1)} {H h i z y : ℤ}

theorem Turning.unique (u : R.Turning H z) (v : R.Turning H y) : z = y := by
  by_contra e
  exact R.time_ne u.layer v.layer e <| le_antisymm (v.last _ u.layer) (u.last _ v.layer)

noncomputable def pivot (R : Run (2*m+1)) : Pivot := fun h =>
  if hv : 0 ≤ h ∧ h < (m:ℤ) then
    (m:ℤ) + Classical.choose (ExistsUnique.exists
      (R.turning_exists (H:=h+1) (by omega) (by omega)))
  else m

theorem pivot_turn (R : Run (2*m+1)) (hh : 0 ≤ h) (hm : h < (m:ℤ)) :
    R.Turning (h+1) (R.pivot h-m) := by
  rw [pivot,dif_pos ⟨hh,hm⟩,add_sub_cancel_left]
  exact Classical.choose_spec _

theorem Turning.pivot_eq (u : R.Turning H z) : R.pivot (H-1) = (m:ℤ)+z := by
  have hb := onLayer_bounds.mp u.layer
  have ht := R.pivot_turn (h:=H-1) (by omega) (by omega)
  rw [sub_add_cancel] at ht
  have := u.unique ht; omega

theorem geometry (R : Run (2*m+1)) : Geometry R R.pivot := by
  have turn (h : ℕ) (hm : h < m) := R.pivot_turn (h:=h) (by omega) (by omega)
  refine ⟨turn,?_⟩
  intro h hm
  have e := (turn h hm).good
  rwa [add_sub_cancel_right,show (m:ℤ)+(R.pivot h-m) = R.pivot h by omega] at e

theorem pivot_congr (h : ∀ H z, R.Turning H z → S.Turning H z) : R.pivot = S.pivot := by
  funext j
  by_cases hj : 0 ≤ j ∧ j < (m:ℤ)
  · have e := (h _ _ (R.pivot_turn hj.1 hj.2)).unique (S.pivot_turn hj.1 hj.2)
    omega
  simp [pivot,hj]

theorem pivot_reflect (R : Run (2*m+1)) (h : ℤ) :
    R.reflect.pivot h = 2*(m:ℤ) - R.pivot h := by
  by_cases hv : 0 ≤ h ∧ h < (m:ℤ)
  · have he := (R.pivot_turn hv.1 hv.2).reflect.pivot_eq
    rw [add_sub_cancel_right] at he; omega
  simp only [pivot,dif_neg hv]; omega

theorem slide_reflect (R : Run (2*m+1)) (h i : ℤ) :
    slide R.reflect.pivot h (2*(m:ℤ)+1-i) = 2*(m:ℤ)+1-slide R.pivot h i := by
  unfold slide
  rw [R.pivot_reflect]; split_ifs <;> omega

theorem finish_reflect (R : Run (2*m+1)) (h : ℕ) (i : ℤ) :
    finish R.reflect.pivot h (2*(m:ℤ)+1-i) = 2*(m:ℤ)+1-finish R.pivot h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [finish_succ,finish_succ,R.slide_reflect,ih]

theorem initial_pivot (R : Run (2*m+1)) (hm : 0 < m) :
    R.pivot ((m:ℤ)-1) = m := by
  have h := R.pivot_turn (h:=(m:ℤ)-1) (by omega) (by omega)
  have := onLayer_bounds.mp h.layer; omega

end A282901.Run
end

/- FirstC -/
section
/-! Initial missing peak: the odd candidate C and propagation towards the right. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m w u t : ℕ} {x y a : ℤ} {p q : Config N} {X Y : Finset (Fin N)}

theorem Holes.debt_spill (h : ∀ z, U q Y z = U p X z + max 0 (1-z))
    (small : (#X:ℤ) ≤ a)
    (spill : U p X 0 - parab (0-a) < debt p X a) :
    debt q Y a ≤ debt p X a := by
  obtain ⟨z,eq⟩ := debt_witness q Y a
  rw [h] at eq
  by_cases hz : 1 ≤ z
  · have := debt_cover p X a z
    omega
  have asc (k : ℤ) (hk : k ≤ 0) :
      U p X k + (1-k) - parab (k-a) ≤ U p X 0 + 1 - parab (0-a) := by
    induction k, hk using Int.leInductionDown with
    | base => omega
    | pred k hk ih =>
      have h' := U_step p X (k-1)
      rw [sub_add_cancel] at h'
      have := tail_bounds p X (k-1)
      have hh := parab_step (k-1-a)
      rw [show k-1-a+1=k-a by omega] at hh
      omega
  have := asc z (by omega)
  omega

theorem SubsetFire.larger {D : Set ℤ} (h : Relation.ReflTransGen (SubsetFire X D) p q)
    (sub : X ⊆ Y) : Relation.ReflTransGen (SubsetFire Y D) p q := by
  induction h with
  | refl => exact .refl
  | tail _ hf ih =>
    obtain ⟨i,hi,j,hj,hs⟩ := hf
    exact ih.tail ⟨i,sub hi,j,sub hj,hs⟩

theorem SubsetFire.center (h : Relation.ReflTransGen (SubsetFire X (Set.Ioi (0:ℤ))) p q) :
    U q X 0 = U p X 0 := by
  induction h with
  | refl => rfl
  | @tail b c _ hf ih =>
    obtain ⟨i,hi,j,hj,hij,hi0,he,hl,hr,rest⟩ := hf
    change 0 < b i at hi0
    have hc := sum_change hij rest X (fun z => max 0 (z-0))
    simp only [hi,hj,ite_true,hl,hr,←he] at hc
    unfold U at *
    omega

theorem debt_forced_spill
    (h : Relation.ReflTransGen (SubsetFire X (Set.Ioi (0:ℤ))) p q)
    (small : (#X:ℤ) ≤ a) (hit : ∃ i ∈ X, q i ≤ 0) :
    U p X 0 - parab (0-a) < debt p X a := by
  have hb : 1 ≤ below q X 0 := by
    obtain ⟨i,hi,he⟩ := hit
    have : 0 < #(X.filter fun i => q i ≤ 0) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
    unfold below; omega
  have h0 := tail_below q X 0
  have h1 := U_step q X 0
  rw [SubsetFire.center h] at h1
  have h2 := debt_cover q X a (0+1)
  rw [show (0:ℤ)+1-a=0-a+1 by omega,parab_step,debt,F_run h] at h2
  unfold debt
  omega

theorem stable_overflow (hp : Reach p) (sub : X ⊆ low N (2*w+1)) (many : w < #X)
    (st : ∀ z : ℤ, #(X.filter fun i => p i = z) ≤ 1) :
    ∃ i ∈ X, p i ≤ 0 := by
  by_contra! no
  have le : #X ≤ #(range w) := by
    refine card_le_card_of_injOn (fun i => (p i-1).toNat) ?_ ?_
    · intro i hi
      have h := low_bound hp (sub hi)
      have := no i hi
      exact mem_range.mpr (by omega : (p i-1).toNat < w)
    · intro i hi j hj he
      have h1 := no i hi
      have h2 := no j hj
      dsimp only at he
      exact card_le_one.mp (st (p i)) i (mem_filter.mpr ⟨hi,rfl⟩) j
        (mem_filter.mpr ⟨hj,by omega⟩)
  rw [card_range] at le
  omega

theorem SubsetFire.old {p q : Config (2*m+1)} {X : Finset (Fin (2*m+1))}
    (h : Relation.ReflTransGen (SubsetFire X (Set.Ioi x)) p q)
    (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x) :
    Relation.ReflTransGen (OldRight x) p q := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hf ih =>
    have hb : Reach b := Relation.ReflTransGen.trans hp (OldRight.reachable ih)
    obtain ⟨i,_,j,_,hij,hx',hj,hl,hr,rest⟩ := hf
    exact ih.tail (old_of_right hb hx ((OldRight.eq_of_le ih le_rfl).trans he) hx'
      ⟨i,j,hij,rfl,hj.symm,hl,by rw [hj];exact hr,rest⟩)

theorem OldRight.negative_tail {p q : Config (2*m+1)}
    (h : Relation.ReflTransGen (OldRight 0) p q) (t : ℕ) :
    tail q (low _ t) (-1) = tail p (low _ t) (-1) := by
  induction h with
  | refl => rfl
  | @tail b c _ hf ih =>
    obtain ⟨z,hz,_,i,j,hij,hi,hj,hl,hr,rest⟩ := hf
    have h1 := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
      (hr.trans (by rw [hj])) rest (low _ t) (-1)
    rw [hi,if_neg (by omega),if_neg (by omega)] at h1
    have := tail_below b (low _ t) (-1)
    have := tail_below c (low _ t) (-1)
    omega

theorem odd_cap_neg_one (hp : Reach p) (w : ℕ) :
    U p (low _ (2*w+1)) (-1) ≤ tri ((w:ℤ)+1) := by
  have h := U_low_cap hp (2*w+1) (-1)
  rw [tailCap_neg (2*w+1) (by decide : 0 ≤ (1:ℤ)),mul_one,show (2*w+1)/2=w by omega] at h
  have := tri_prev (w:ℤ)
  rw [tri_succ (by omega : 0 ≤ (w:ℤ))]
  omega

namespace Run
variable {R : Run (2*m+1)}

theorem Missing.odd_saturated (h : R.Missing 0) (hm : 1 < m)
    (act : tail (R.p (R.enter 0)) (low _ (2*w+1)) 0 = (w:ℤ)+1)
    {q : Config (2*m+1)} (hq : Reach q)
    (ho : Relation.ReflTransGen (OldRight 0) (R.p (R.enter 0)) q) :
    U q (low _ (2*w+1)) (-1) = tri ((w:ℤ)+1) := by
  let X := low (2*m+1) (2*w+1)
  obtain ⟨b,hb,ht,hs⟩ := complete_right hq le_rfl ((OldRight.eq_of_le ho le_rfl).trans h.entry.2.2)
  have weak := (OldRight.tail_range (ho.trans ht) X).2
  rw [h.value,hs _ (by omega)] at weak
  change tail _ X 0 = _ at act
  rw [act] at weak
  unfold height at weak
  have h1 := U_of_many_right b X (s:=w) (x:=0) (fun y hy => by
    rw [complete_right_count hb le_rfl (by omega) hs hy]; split <;> omega) (by
    simp only [zero_add,abs_zero,abs_of_nonneg (show (0:ℤ) ≤ 1 by omega)] at weak;omega)
  have h2 := OldRight.U_mono ht (2*w+1)
  have h3 := tail_mono (R.p (R.enter 0)) X (by omega : (-1:ℤ) ≤ 0)
  have h4 := OldRight.negative_tail ho (2*w+1)
  have h5 := U_step q X (-1)
  rw [show (-1:ℤ)+1=0 by decide] at h5
  refine le_antisymm (odd_cap_neg_one hq w) ?_
  rw [tri_succ (by omega : 0 ≤ (w:ℤ))]
  unfold X at *
  rw [sub_zero] at h1
  omega

theorem Missing.no_eta_odd (h : R.Missing 0) (hm : 1 < m)
    (act : tail (R.p (R.enter 0)) (low _ (2*w+1)) 0 = (w:ℤ)+1)
    (wu : w < u) : ¬ Eta (R.p (R.enter 0)) u 0 := by
  intro pos
  let p := R.p (R.enter 0)
  let X := exterior p (2*u) 0
  have hp := R.reach h.entry.1.le
  have heav : remF m p (0+1) ≤ height m (0+1)+1 := by
    rw [h.value]
    simp [height,abs_of_nonneg (show (0:ℤ) ≤ 1 by omega)]
    omega
  obtain ⟨q,hq,ht,st,-⟩ := subset_right_stable hp le_rfl h.entry.2.2 heav
    (X:=X) (fun i hi => (mem_exterior.mp hi).2)
  have pos' : 0 < debt q X ((u:ℤ)-1) := by
    unfold debt
    rw [F_run ht]
    exact pos
  obtain ⟨i,hi,e⟩ := (debt_stable st).mp pos'
  have sat := h.odd_saturated hm act hq (SubsetFire.old ht hp le_rfl h.entry.2.2)
  have hi' := exterior_le p (2*u) 0 hi
  have := same_side_odd (d:=u-w) hq (by omega) (offset_saturated hq sat)
    (show i ∈ low _ (2*(w+(u-w))) by rw [show w+(u-w)=u by omega]; exact hi')
  omega

theorem Missing.pull_one (h : R.Missing 0) (hm : 1 < m) (mark : R.RightMark u y) :
    1 < (u:ℤ) ∧ Eta (R.p (R.outlet 0+1)) u 1 := by
  have pos : 1 ≤ y := by
    have hy := mark.nonneg
    by_contra! hn
    have e := mark.value
    rw [show y=0 by omega,h.value] at e
    simp [height,abs_of_nonneg (show (0:ℤ) ≤ 1 by omega)] at e
    omega
  have hu := mark.active
  have later := eta_earlier R.carrier_bound (by omega) pos hu mark.lt (Or.inl le_rfl) mark.eta
  have en := R.entry_right (show (0:ℤ) ≤ 1 by omega) (show (1:ℤ) < (m:ℤ) by omega)
  have last := R.exterior_segment (i:=R.outlet 0+1) (j:=R.enter 1) (x:=1)
      h.last en.1.le (fun k hk hk' he => by
        have := h.unique k (by have := h.first; omega) hk' he
        omega) (2*u) ((u:ℤ)-1)
  exact ⟨by omega,lt_of_lt_of_le later last⟩

theorem Missing.pull_center (h : R.Missing 0) (hm : 1 < m) (mark : R.RightMark u y) :
    Eta (R.p (R.enter 0+1)) u 0 := by
  have e := (h.pull_one hm mark).2
  have first := R.exterior_segment (i:=R.enter 0+1) (j:=R.outlet 0+1) (x:=0)
    (by have := h.first; omega) h.back.1
    (fun k hk hk' => h.quiet k hk (by omega)) (2*u) ((u:ℤ)-1)
  have middle := debt_subset (R.p (R.outlet 0+1))
    (exterior_mono (R.p (R.outlet 0+1)) (le_refl (2*u)) (show (0:ℤ) ≤ 1 by omega)) ((u:ℤ)-1)
  exact lt_of_lt_of_le e (middle.trans first)

theorem Missing.C_right (h : R.Missing 0) (hm : 1 < m)
    (act : tail (R.p (R.enter 0)) (low _ (2*w+1)) 0 = (w:ℤ)+1)
    (mark : R.RightMark u y) : u ≤ w := by
  by_contra! wu
  have no := h.no_eta_odd hm act wu
  have pos := h.pull_center hm mark
  let p := R.p (R.enter 0)
  let q := R.p (R.enter 0+1)
  let X := exterior p (2*w+1) 0
  let Y := exterior p (2*u) 0
  have hstep : FiresAt p q 0 := h.entry.step
  obtain ⟨i,j,hij,hi,hj,hl,hr,rest⟩ := hstep
  have hlow : j ∈ low _ (2*u) := by
    by_contra hhigh
    have drop := exterior_cut (a:=u-1) (t:=2*u) h.entry.step (by
      intro k hk h1 h2
      by_cases kj : k = j
      · subst k; contradiction
      change q k = _ at h1
      change p k = _ at h2
      by_cases ki : k = i
      · subst k; omega
      rw [rest k ki kj] at h1;omega)
    exact no (lt_of_lt_of_le pos drop)
  have small : (#Y:ℤ) ≤ (u:ℤ)-1 := by
    change tail (R.p (R.enter 0)) (low _ (2*u)) 0 ≤ _
    have e := h.carrier_even le_rfl (by omega) mark.lt.le hlow hr hj
    have := mark.lt
    omega
  have hp : Reach p := R.reach h.entry.1.le
  have heav : remF m p (0+1) ≤ height m (0+1)+1 := by
    rw [h.value]
    simp [height,abs_of_nonneg (show (0:ℤ) ≤ 1 by omega)]
    omega
  obtain ⟨b,hb,ht,st,-⟩ := subset_right_stable hp le_rfl h.entry.2.2 heav
    (X:=X) (fun k hk => (mem_exterior.mp hk).2)
  have big : w < #X := by change (#X:ℤ) = (w:ℤ)+1 at act;omega
  obtain ⟨k,hk,he⟩ := stable_overflow hb (exterior_le p (2*w+1) 0) big st
  have sub : X ⊆ Y := exterior_mono p (by omega) le_rfl
  have spill := debt_forced_spill (SubsetFire.larger ht sub) small ⟨k,sub hk,he⟩
  have add : exterior q (2*u) 0 = insert j Y := by
    ext k
    simp only [Y,mem_exterior,mem_insert]
    by_cases ki : k = i
    · subst k; omega
    by_cases kj : k = j
    · subst k; have := mem_low.mp hlow; omega
    rw [rest k ki kj];omega
  apply no
  refine lt_of_lt_of_le pos (debt_spill ?_ small spill)
  intro z
  have same : U q Y z = U p Y z := by
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_exterior.mp hk).2
    rw [rest k (by rintro rfl;omega) (by rintro rfl;omega)]
  change U q (exterior q (2*u) 0) z = U p Y z + _
  rw [add,←same]
  unfold U
  rw [sum_insert (by simp [Y,hj]),hr,zero_add,add_comm]

end Run
end A282901
end

/- FirstLeft -/
section
/-! A package of consequences of a regular opposite entrance and of the
two adjacent sites whose clocks both have height m - 1. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m s v w t : ℕ} {x y : ℤ} {p q : Config (2*m+1)}

theorem hzero (m : ℕ) : height m 0 = m := by simp [height]
theorem hone (hm : 1 ≤ m) : height m 1 = (m:ℤ)-1 := by
  rw [height,abs_of_nonneg (by omega : (0:ℤ) ≤ 1)]
  omega

theorem OldRight.above_zero (h : Relation.ReflTransGen (OldRight 1) p q) (t : ℕ) :
    tail q (low _ t) 0 = tail p (low _ t) 0 := by
  induction h with
  | refl => rfl
  | @tail b c _ hf ih =>
    obtain ⟨z,hz,_,i,j,hij,hi,hj,hl,hr,rest⟩ := hf
    have h1 := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
      (hr.trans (by rw [hj])) rest (low _ t) 0
    rw [hi,if_neg (by omega),if_neg (by omega)] at h1
    have := tail_below b (low _ t) 0
    have := tail_below c (low _ t) 0
    omega

theorem g_after (hp : Reach p) (hm : 1 < m)
    (he : remF m p 0 = height m 1) (he' : remF m p 1 = height m 1)
    (hw : 1 ≤ w) (many : (w:ℤ) ≤ tail p (low _ (2*w)) 0) :
    g w p < (w:ℤ) := by
  obtain ⟨q,hq,ht,st⟩ := complete_right hp (show (0:ℤ) ≤ 1 by omega) he'
  have h := (OldRight.eq_of_le ht (show (0:ℤ) ≤ 1 by omega)).trans he
  have two := complete_right_double (show (0:ℤ) < 1 by omega)
    (show (1:ℤ) < m by omega) st (by simpa using h)
  have hmany := OldRight.above_zero ht (2*w)
  have drop := tail_drop q (low _ (2*w)) 0
  have rise := U_step q (low _ (2*w)) 0
  rw [zero_add] at drop rise
  have hfill := U_of_many_right q (low _ (2*w)) (s:=(w:ℤ)-1) (x:=1)
    (fun z hz => by rw [complete_right_count hq (by omega) (by omega) st hz]; split <;> omega)
    (by omega)
  rw [tri_sub (by omega : (0:ℤ) ≤ w-1)] at hfill
  have cov := debt_cover q (low _ (2*w)) (w-1) 0
  have eq : parab (0-((w:ℤ)-1)) = tri ((w:ℤ)-1) := by
    nlinarith [twice_parab (0-((w:ℤ)-1)),twice_tri (show 0 ≤ (w:ℤ)-1 by omega)]
  rw [eq] at cov
  have step := debt_step q (low _ (2*w)) w
  rw [debt_zero_of_subset hq le_rfl (Subset.refl _)] at step
  apply lt_of_le_of_lt (g_earlier hp (OldRight.reachable ht) w)
  unfold g
  omega

theorem tail_add_at_zero {a b : Config N} {i j : Fin N} (hij : i < j)
    (hi : a i = 0) (hj : a j = 0) (hl : b i = 0-1) (hr : b j = 0+1)
    (rest : ∀ k, k ≠ i → k ≠ j → b k = a k)
    (t : ℕ) :
    tail b (low _ t) 0 = tail a (low _ t) 0 + (if j.val < t then 1 else 0) := by
  have h := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
    (hr.trans (by rw [hj])) rest (low _ t) 0
  rw [hi,if_neg (by omega)] at h
  simp only [true_and,mem_low] at h
  have := tail_below b (low _ t) 0
  have := tail_below a (low _ t) 0
  omega

namespace Run
variable {R : Run (2*m+1)}

theorem Missing.left_clock (h : R.Missing 0) (hm : 1 < m) :
    remF m (R.p (R.enter 0)) (-1) = height m 1 := by
  have e := (h.compare le_rfl (by omega) (z:=0) (by omega) le_rfl).1
  rw [hzero,←hone (by omega : 1 ≤ m)] at e
  exact e

theorem Missing.left_eta (h : R.Missing 0) (hm : 1 < m) (mark : R.reflect.RightMark v y) :
    Eta (mirror (R.p (R.enter 0))) v 0 := by
  have e := R.reflect_enter (x:=0) (by rw [abs_zero];omega)
  rw [neg_zero] at e
  have old : remF m (R.reflect.p (R.reflect.enter 0)) (0+1) = height m (0+1) := by
    rw [e,reflect_p,remF_mirror (R.reach h.entry.1.le),zero_add,h.left_clock hm]
  have earlier := eta_earlier R.reflect.carrier_bound le_rfl mark.nonneg mark.active
    mark.lt (Or.inr old) mark.eta
  rw [e] at earlier
  exact earlier

theorem Missing.left_realize (h : R.Missing 0) (hm : 1 < m) (mark : R.reflect.RightMark v y) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (OldRight 0) (mirror (R.p (R.enter 0))) q ∧
      (∀ i, 0 < q i ↔ 0 < mirror (R.p (R.enter 0)) i) ∧
      ∃ i ∈ low (2*m+1) (2*v), q i = (v:ℤ) := by
  have hp := R.reach h.entry.1.le
  exact (h.left_eta hm mark).realize hp.mirror le_rfl
    (by rw [remF_mirror hp,neg_zero,h.entry.2.2])
    (by rw [remF_mirror hp,zero_add,h.left_clock hm])

theorem Missing.odd_no_center (h : R.Missing 0) (hm : 1 < m)
    (act : tail (R.p (R.enter 0)) (low _ (2*w+1)) 0 = (w:ℤ)+1) :
    tail (R.p (R.enter 0)) (low _ (2*w+1)) (-1) = (w:ℤ)+1 ∧
    ∀ i, R.p (R.enter 0) i = 0 → 2*w+1 ≤ i.val := by
  have hp := R.reach h.entry.1.le
  have sat := h.odd_saturated hm act hp .refl
  have e := U_step (R.p (R.enter 0)) (low _ (2*w+1)) (-1)
  rw [show (-1:ℤ)+1=0 by decide,sat,tri_succ (by omega : 0 ≤ (w:ℤ))] at e
  have cap := U_low_le_tri hp (2*w+1) (le_refl 0)
  rw [show (2*w+1)/2=w by omega,sub_zero] at cap
  have h0 := tail_mono (R.p (R.enter 0)) (low _ (2*w+1)) (by omega : (-1:ℤ) ≤ 0)
  obtain ⟨b,hb,ht,st⟩ := complete_right hp le_rfl h.entry.2.2
  have a := (OldRight.tail_range ht (low _ (2*w+1))).2
  rw [act,h.value,st _ (by omega),zero_add,hzero,hone (by omega)] at a
  have fill := U_of_many_right b (low _ (2*w+1)) (s:=w) (x:=0)
    (fun z hz => by rw [complete_right_count hb le_rfl (by omega) st hz];split <;>omega)
    (by omega)
  rw [sub_zero] at fill
  have := OldRight.U_mono ht (2*w+1)
  refine ⟨by omega,?_⟩
  intro i hi
  by_contra! lt
  have pos : 0 < #((low _ (2*w+1)).filter fun k => R.p (R.enter 0) k = 0) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_low.mpr lt,hi⟩⟩
  have lap := below_lap (R.p (R.enter 0)) (low _ (2*w+1)) 0
  rw [zero_sub] at lap
  have := tail_below (R.p (R.enter 0)) (low _ (2*w+1)) 0
  have := tail_below (R.p (R.enter 0)) (low _ (2*w+1)) (-1)
  omega

theorem Missing.C_left (h : R.Missing 0) (hm : 1 < m)
    (act : tail (R.p (R.enter 0)) (low _ (2*w+1)) 0 = (w:ℤ)+1)
    (mark : R.reflect.RightMark v y) : w+v ≤ m := by
  by_contra! hbig
  have hp := R.reach h.entry.1.le
  obtain ⟨i,j,hij,hi,hj,-⟩ := h.entry.step
  obtain ⟨hcount,hout⟩ := h.odd_no_center hm act
  have hil := hout i hi
  have hjl := hout j hj
  have hw : w < m := by omega
  have ht := mirror_tail (R.p (R.enter 0)) (show 2*w+1 ≤ 2*m+1 by omega) 0
  rw [neg_zero,zero_sub,leftCount_remF _ (by rw [show |(-1:ℤ)|=1 by decide];omega),
    h.left_clock hm,show (-1:ℤ)+1=0 by decide,h.entry.2.2,hzero,hone (by omega),
    show 2*m+1-(2*w+1)=2*(m-w) by omega] at ht
  have le := tail_below (R.p (R.enter 0)) (low _ (2*w+1)) (-1)
  rw [Terminal.low_exact (by omega)] at le
  obtain ⟨q,hq,ho,hs,k,hk,ke⟩ := h.left_realize hm mark
  have eh : exterior q (2*(m-w)) 0 =
      exterior (mirror (R.p (R.enter 0))) (2*(m-w)) 0 := exterior_eq_of_lt _ _ _ _ hs
  have tq : tail q (low _ (2*(m-w))) 0 = (m:ℤ)-w-1 := by
    change (#(exterior q (2*(m-w)) 0):ℤ) = _
    rw [eh]
    change tail _ _ _ = _
    omega
  have iq : q i.rev = 0 := (OldRight.fixed ho (i:=i.rev)
    (by simp [mirror,hi])).trans (by simp [mirror,hi])
  have jq : q j.rev = 0 := (OldRight.fixed ho (i:=j.rev)
    (by simp [mirror,hj])).trans (by simp [mirror,hj])
  have lt := Fin.rev_lt_rev.mpr hij
  let b := stepPair q j.rev i.rev
  have hl : b j.rev = 0-1 := by simp [b,stepPair,jq]
  have hr : b i.rev = 0+1 := by simp [b,stepPair,iq,ne_of_gt lt]
  have rest : ∀ l, l ≠ j.rev → l ≠ i.rev → b l = q l :=
    fun l l1 l2 => by simp [b,stepPair,l1,l2]
  have hb : FiresAt q b 0 := ⟨_,_,lt,jq,iq,hl,hr,rest⟩
  have fresh : remF m (mirror (R.p (R.enter 0))) 1 = height m 1 := by
    rw [remF_mirror hp,h.left_clock hm]
  have e0 : remF m b 0 = height m 1 := by
    rw [hb.rem,if_pos rfl,OldRight.eq_of_le ho le_rfl,remF_mirror hp,neg_zero,
      h.entry.2.2,hzero,hone (by omega)]
  have e1 : remF m b 1 = height m 1 := by
    rw [hb.rem,if_neg (by omega),sub_zero]
    exact (OldRight.separates ho fresh).1
  have hb' : Reach b := Relation.ReflTransGen.tail hq hb.fires
  have hh := tail_add_at_zero lt jq iq hl hr rest (2*(m-w))
  rw [if_pos (by rw [Fin.val_rev];omega)] at hh
  have hg := g_after (w:=m-w) hb' hm e0 e1 (by omega) (by omega)
  have less := same_side_even hb' (by omega : m-w < v) hg hk
  have hv : 0 < (v:ℤ) := lt_of_le_of_lt mark.nonneg mark.active
  rw [rest k (by rintro rfl;omega) (by rintro rfl;omega)] at less
  omega

end Run
end A282901
end

/- FirstD -/
section
/-! Projecting to sites strictly above a quiet cut. This is used while
realizing an extremal chip without disturbing the opposite half. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m w u : ℕ} {x y : ℤ} {p q a b : Config N}

def AgreeAbove (x : ℤ) (p q : Config N) : Prop :=
  ∀ i, p i = q i ∨ (p i ≤ x ∧ q i ≤ x)

def Above (x : ℤ) (p q : Config N) : Prop :=
  ∃ y, x < y ∧ FiresAt p q y

theorem AgreeAbove.tail (h : AgreeAbove x p q) (t : ℕ) (hy : x ≤ y) :
    Holes.tail p (low _ t) y = Holes.tail q (low _ t) y := by
  have e : exterior p t y = exterior q t y := exterior_eq_of_lt _ _ _ _ (by
    intro i; have := h i;omega)
  exact congrArg (fun s => (#s:ℤ)) e

theorem AgreeAbove.U (h : AgreeAbove x p q) (X : Finset (Fin N)) (hy : x ≤ y) :
    A282901.U p X y = A282901.U q X y := by
  apply sum_congr rfl
  intro i _
  have := h i
  omega

theorem AgreeAbove.rem {p q : Config (2*m+1)} (h : AgreeAbove x p q) (hy : x ≤ y) :
    remF m p y = remF m q y := by
  unfold remF fired; rw [h.U _ hy]

theorem AgreeAbove.eta (h : AgreeAbove x p q) (u : ℕ) : Eta p u x → Eta q u x := by
  intro pos
  have e : exterior p (2*u) x = exterior q (2*u) x := exterior_eq_of_lt _ _ _ _ (by
    intro i; have := h i;omega)
  unfold Eta debt at *
  rw [←e, F_congr (p:=p) (by
    intro z _
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_exterior.mp hi).2
    have ht := h i
    rw [show q i = p i by omega])]
  exact pos

theorem AgreeAbove.move (e : AgreeAbove x p a) (hf : FiresAt p q y) (ne : y ≠ x) :
    ∃ b, Relation.ReflTransGen (Above x) a b ∧ AgreeAbove x q b := by
  obtain ⟨i,j,hij,hi,hj,hl,hr,rest⟩ := hf
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine ⟨a,.refl,fun k => ?_⟩
    have := e k
    by_cases ki : k=i
    · subst k;omega
    by_cases kj : k=j
    · subst k;omega
    rw [rest k ki kj]
    exact this
  · have ei : a i = y := by have := e i;omega
    have ej : a j = y := by have := e j;omega
    let b := stepPair a i j
    have l : b i = y-1 := by simp [b,stepPair,ei]
    have r : b j = y+1 := by simp [b,stepPair,ej,ne_of_gt hij]
    have same : ∀ k, k ≠ i → k ≠ j → b k = a k := fun k ki kj => by simp [b,stepPair,ki,kj]
    refine ⟨b,.single ⟨y,gt,i,j,hij,ei,ej,l,r,same⟩,fun k => ?_⟩
    by_cases ki : k=i
    · subst k;omega
    by_cases kj : k=j
    · subst k;omega
    rw [rest k ki kj,same k ki kj]
    exact e k

theorem Above.fires (h : Relation.ReflTransGen (Above x) p q) :
    Relation.ReflTransGen Fires p q := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail hs.choose_spec.2.fires

theorem Above.fixed (h : Relation.ReflTransGen (Above x) p q)
    {i : Fin N} (hi : p i ≤ x) : q i = p i := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨z,hz,u,v,_,hu,hv,_,_,hr⟩ := hs
    exact (hr i (by rintro rfl;omega) (by rintro rfl;omega)).trans ih

theorem Above.old {p q : Config (2*m+1)} (h : Relation.ReflTransGen (Above x) p q)
    (hp : Reach p) (hx : 0 ≤ x) (he : remF m p x = height m x) :
    Relation.ReflTransGen (OldRight x) p q := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨y,hy,hf⟩ := hs
    exact ih.tail (old_of_right (Relation.ReflTransGen.trans hp (OldRight.reachable ih)) hx
      ((OldRight.eq_of_le ih le_rfl).trans he) hy hf)

namespace Run

theorem project_above (R : Run N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.T)
    (quiet : ∀ k, i ≤ k → k < j → R.site k ≠ x)
    (h : AgreeAbove x (R.p i) a) :
    ∃ b, Relation.ReflTransGen (Above x) a b ∧ AgreeAbove x (R.p j) b := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨a,.refl,h⟩
  | succ k hk ih =>
    obtain ⟨b,hab,e⟩ := ih (by omega) (fun l hl hl' => quiet l hl (by omega))
    obtain ⟨c,hbc,e'⟩ := e.move (R.move k hj) (quiet k hk (by omega))
    exact ⟨c,hab.trans hbc,e'⟩

variable {R : Run (2*m+1)}

theorem Missing.right_realize (h : R.Missing 0) (hm : 1 < m) (mark : R.RightMark u y) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (OldRight 1) (R.p (R.outlet 0+1)) q ∧
      ∃ i ∈ low (2*m+1) (2*u), q i = (u:ℤ) := by
  have pos : 1 ≤ y := by
    have hy := mark.nonneg
    by_contra! hn
    have e := mark.value
    rw [show y=0 by omega,h.value,zero_add,hzero,hone (by omega)] at e
    omega
  have later := eta_earlier R.carrier_bound (by omega) pos mark.active mark.lt (Or.inl le_rfl) mark.eta
  have en := R.entry_right (show (0:ℤ) ≤ 1 by omega) (show (1:ℤ) < (m:ℤ) by omega)
  obtain ⟨b,hb,e⟩ := R.project_above (i:=R.outlet 0+1) (j:=R.enter 1) (x:=1)
    (a:=R.p (R.outlet 0+1)) h.last en.1.le (fun k hk hk' he => by
      have := h.unique k (by have := h.first;omega) hk' he
      omega) (fun _ => Or.inl rfl)
  have hp := R.reach h.back.1
  have hbo := Above.old hb hp (by omega) h.old_right
  have hbr : Reach b := Relation.ReflTransGen.trans hp (Above.fires hb)
  have he := (OldRight.eq_of_le hbo le_rfl).trans h.old_right
  have hf : remF m b (1+1) ≤ height m (1+1)+1 := by
    rw [←e.rem (by omega)]
    have he' := R.right_at_entry (show (0:ℤ) ≤ 1 by omega) (show (1:ℤ) < (m:ℤ) by omega)
    have hd := height_neighbor (m:=m) (x:=1+1) (y:=1) (Or.inl (by omega))
    omega
  let X := exterior b (2*u) 1
  obtain ⟨q,hq,ht,st,-⟩ := subset_right_stable hbr (by omega) he hf
    (X:=X) (fun i hi => (mem_exterior.mp hi).2)
  have pos' : 0 < debt q X ((u:ℤ)-1) := by
    unfold debt
    rw [F_run ht]
    exact e.eta u later
  obtain ⟨i,hi,eq⟩ := (debt_stable st).mp pos'
  have hi' := exterior_le b (2*u) 1 hi
  have := low_bound hq hi'
  exact ⟨q,hq,hbo.trans (SubsetFire.old ht hbr (by omega) he),i,hi',by omega⟩

theorem Missing.D_right (h : R.Missing 0) (hm : 1 < m) (hw : 1 ≤ w)
    (act : tail (R.p (R.outlet 0+1)) (low _ (2*w)) 0 = (w:ℤ))
    (mark : R.RightMark u y) : u ≤ w := by
  by_contra! wu
  obtain ⟨q,hq,ho,i,hi,eq⟩ := h.right_realize hm mark
  have e0 := (OldRight.eq_of_le ho (show (0:ℤ) ≤ 1 by omega)).trans h.old_left
  have e1 := (OldRight.eq_of_le ho le_rfl).trans h.old_right
  have many := (OldRight.above_zero ho (2*w)).trans act
  exact (same_side_even hq wu (g_after hq hm e0 e1 hw many.ge) hi).ne eq

end Run
end A282901
end

/- LaterD -/
section
/-! A smaller witness at D is incompatible with a later larger right mark,
also when the missing layer is not the first one. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {m w u : ℕ} {x y : ℤ} {p q : Config (2*m+1)}

theorem OldRight.prev_tail (h : Relation.ReflTransGen (OldRight (x+1)) p q) (t : ℕ) :
    tail q (low _ t) x = tail p (low _ t) x := by
  induction h with
  | refl => rfl
  | @tail b c _ hf ih =>
    obtain ⟨z,hz,_,i,j,hij,hi,hj,hl,hr,rest⟩ := hf
    have h1 := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi]))
      (hr.trans (by rw [hj])) rest (low _ t) x
    rw [hi,if_neg (by omega),if_neg (by omega)] at h1
    have := tail_below b (low _ t) x
    have := tail_below c (low _ t) x
    omega

theorem g_later (hp : Reach p) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (he : remF m p x = height m (x+1)) (he' : remF m p (x+1) = height m (x+1))
    (hw : x < w) (many : (w:ℤ)-x ≤ tail p (low _ (2*w)) x) :
    g w p < (w:ℤ) := by
  obtain ⟨q,hq,ht,st⟩ := complete_right hp (show 0 ≤ x+1 by omega) he'
  have h := (OldRight.eq_of_le ht (show x ≤ x+1 by omega)).trans he
  have two := complete_right_double (show 0 < x+1 by omega) hm st (by
    rw [add_sub_cancel_right];exact h)
  have hmany := OldRight.prev_tail ht (2*w)
  have drop := tail_drop q (low _ (2*w)) x
  have rise := U_step q (low _ (2*w)) x
  have hfill := U_of_many_right q (low _ (2*w)) (s:=(w:ℤ)-1) (x:=x+1)
    (fun z hz => by rw [complete_right_count hq (by omega) hm st hz];split <;>omega)
    (by omega)
  rw [show (w:ℤ)-1-(x+1)=w-x-1-1 by omega,tri_sub (by omega : 0 ≤ (w:ℤ)-x-1)] at hfill
  have cov := debt_cover q (low _ (2*w)) (w-1) x
  have eq : parab (x-((w:ℤ)-1)) = tri ((w:ℤ)-x-1) := by
    nlinarith [twice_parab (x-((w:ℤ)-1)),twice_tri (show 0 ≤ (w:ℤ)-x-1 by omega)]
  rw [eq] at cov
  have step := debt_step q (low _ (2*w)) w
  rw [debt_zero_of_subset hq le_rfl (Subset.refl _)] at step
  apply lt_of_le_of_lt (g_earlier hp (OldRight.reachable ht) w)
  unfold g
  omega

namespace Run
variable {R : Run (2*m+1)}

theorem Missing.later_realize (h : R.Missing x) (hx : 0 ≤ x)
    (mark : R.RightMark u y) (hy : x < y) :
    ∃ q, Reach q ∧ Relation.ReflTransGen (OldRight (x+1)) (R.p (R.outlet x+1)) q ∧
      ∃ i ∈ low (2*m+1) (2*u), q i = (u:ℤ) := by
  have hm : x+1 < (m:ℤ) := by have := mark.bound;omega
  have later := eta_earlier R.carrier_bound (show 0 ≤ x+1 by omega) (by omega)
    mark.active mark.lt (Or.inl (by omega)) mark.eta
  have en := R.entry_right (show 0 ≤ x+1 by omega) hm
  obtain ⟨b,hb,e⟩ := R.project_above (i:=R.outlet x+1) (j:=R.enter (x+1)) (x:=x+1)
    (a:=R.p (R.outlet x+1)) h.last en.1.le (fun k hk hk' he => by
      have := h.unique k (by have := h.first;omega) hk' he
      omega) (fun _ => Or.inl rfl)
  have hp := R.reach h.back.1
  have hbo := Above.old hb hp (by omega) h.old_right
  have hbr : Reach b := Relation.ReflTransGen.trans hp (Above.fires hb)
  have he := (OldRight.eq_of_le hbo le_rfl).trans h.old_right
  have hf : remF m b (x+1+1) ≤ height m (x+1+1)+1 := by
    rw [←e.rem (by omega)]
    have he' := R.right_at_entry (show 0 ≤ x+1 by omega) hm
    have hd := height_neighbor (m:=m) (x:=x+1+1) (y:=x+1) (Or.inl (by omega))
    omega
  let X := exterior b (2*u) (x+1)
  obtain ⟨q,hq,ht,st,-⟩ := subset_right_stable hbr (by omega) he hf
    (X:=X) (fun i hi => (mem_exterior.mp hi).2)
  have pos' : 0 < debt q X ((u:ℤ)-1) := by
    unfold debt
    rw [F_run ht]
    exact e.eta u later
  obtain ⟨i,hi,eq⟩ := (debt_stable st).mp pos'
  have hi' := exterior_le b (2*u) (x+1) hi
  have := low_bound hq hi'
  exact ⟨q,hq,hbo.trans (SubsetFire.old ht hbr (by omega) he),i,hi',by omega⟩

theorem Missing.D_later (h : R.Missing x) (hx : 0 ≤ x) (hw : x < w)
    (act : tail (R.p (R.outlet x+1)) (low _ (2*w)) x = (w:ℤ)-x)
    (mark : R.RightMark u y) (hy : x < y) : u ≤ w := by
  by_contra! wu
  obtain ⟨q,hq,ho,i,hi,eq⟩ := h.later_realize hx mark hy
  have e0 := (OldRight.eq_of_le ho (show x ≤ x+1 by omega)).trans h.old_left
  have e1 := (OldRight.eq_of_le ho le_rfl).trans h.old_right
  have many := (OldRight.prev_tail ho (2*w)).trans act
  have hm : x+1 < (m:ℤ) := by have := mark.bound;omega
  exact (same_side_even hq wu (g_later hq hx hm e0 e1 hw many.ge) hi).ne eq

end Run
end A282901
end

/- Front -/
section
/-! Charged discrete maximum principle on a moving right half-line. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m u : ℕ} {x y z r : ℤ}

theorem FiresAt.rise {p q : Config N} (h : FiresAt p q x)
    (hU : U p (low N (2*u)) y < U q (low N (2*u)) y) :
    x = y ∧ U q (low N (2*u)) y = U p (low N (2*u)) y + 1 ∧
    2 ≤ U p (low N (2*u)) (y-1) + U p (low N (2*u)) (y+1) - 2*U p (low N (2*u)) y ∧
    ∃ j ∈ low N (2*u), q j = y+1 ∧ p j = y := by
  obtain ⟨i,j,hij,ei,ej,hi,hj,hs⟩ := h
  have he := sum_change hij hs (low N (2*u)) (fun z => max 0 (z-y))
  simp only [hi,hj,ei,ej,mem_low] at he
  unfold U at hU
  have hj' : j.val < 2*u := by
    by_contra h'
    rw [if_neg h'] at he
    split_ifs at he <;> omega
  have hi' : i.val < 2*u := by omega
  rw [if_pos hi',if_pos hj'] at he
  have eq : x = y := by omega
  subst y
  refine ⟨rfl,?_,?_,j,mem_low.mpr hj',hj,ej⟩
  · unfold U; omega
  · rw [U_lap]
    have ha : 1 < ((low N (2*u)).filter fun k => p k = x).card :=
      one_lt_card.mpr ⟨i, by simp [hi',ei],j,by simp [hj',ej],ne_of_lt hij⟩
    omega

namespace Run
variable {R : Run (2*m+1)} {w : ℕ → ℤ} {k : ℕ}

/-- The weight of a step can rise only when an actual left-moving low chip
decrements all the scores at positions ≤ r. -/
structure Flow (R : Run (2*m+1)) (u : ℕ) (r : ℤ) (w : ℕ → ℤ) : Prop where
  mark : R.RightMark u r
  bound : R.CarrierBound
  cap : ∀ k ≤ R.enter r, w k ≤ w (R.enter r)
  pay : ∀ k < R.enter r, w (k+1) = w k ∨
    (w (k+1) = w k+1 ∧ ∀ z ≤ r,
     U (R.p (k+1)) (low _ (2*u)) z = U (R.p k) (low _ (2*u)) z - 1)

def peak (R : Run (2*m+1)) (u : ℕ) (k : ℕ) (z : ℤ) : ℤ :=
  Dpos u (U (R.p k) (low _ (2*u))) z

def Guard (R : Run (2*m+1)) (u : ℕ) (r : ℤ) (w : ℕ → ℤ) (k : ℕ) (x : ℤ) : Prop :=
  ∀ z, x ≤ z → R.peak u k z + w k < (u:ℤ)-r+w (R.enter r)

def Dull (R : Run (2*m+1)) (u : ℕ) (r : ℤ) (w : ℕ → ℤ) : Prop :=
  ∀ k ≤ R.enter r, k ≤ R.enter 0+1 → R.peak u k 0 + w k < (u:ℤ)-r+w (R.enter r)

theorem Flow.limit (h : R.Flow u r w) : R.enter r < R.T :=
  (R.entry_right h.mark.nonneg h.mark.bound).1

theorem Flow.cap_far (h : R.Flow u r w) (hk : k ≤ R.enter r) (hz : r < z) :
    R.peak u k z + w k < (u:ℤ)-r+w (R.enter r) := by
  have hr := h.mark.active
  have h0 := h.mark.nonneg
  have hU := U_low_even_le (R.reach (hk.trans h.limit.le)) u (show 0 ≤ z by omega)
  have h1 := tri_prev ((u:ℤ)-z)
  have h2 := h.cap k hk
  unfold peak Dpos
  omega

theorem Flow.init (h : R.Flow u r w) : R.Guard u r w 0 0 := by
  intro z hz
  have hu : U (R.p 0) (low _ (2*u)) z = 0 := by
    rw [R.start]
    apply sum_eq_zero
    intro i _
    change max 0 ((0:ℤ)-z) = 0
    exact max_eq_left (by omega)
  unfold peak Dpos
  rw [hu]
  have := tri_nonneg ((u:ℤ)-z-1)
  have := h.mark.active
  have := h.cap 0 (Nat.zero_le _)
  omega

set_option maxHeartbeats 700000 in
theorem Flow.next (h : R.Flow u r w) (d : R.Dull u r w) (hk : k < R.enter r)
    (old : R.Guard u r w k x)
    (edge : R.site k ≠ x ∨ (x = 0 ∧ k ≤ R.enter 0) ∨
      (1 ≤ x ∧ x < r ∧ k = R.enter x ∧ R.Missing x)) :
    R.Guard u r w (k+1) x := by
  intro z hz
  by_cases hfar : r < z
  · exact h.cap_far hk hfar
  have base := old z hz
  rcases h.pay k hk with hw | ⟨hw,hdec⟩
  · rw [hw]
    by_cases hU : U (R.p (k+1)) (low _ (2*u)) z ≤ U (R.p k) (low _ (2*u)) z
    · unfold peak Dpos at base ⊢; omega
    obtain ⟨hs,he,ht,j,hj,hj',hj''⟩ :=
      (R.move k (lt_trans hk h.limit)).rise (lt_of_not_ge hU)
    have hd : R.peak u (k+1) z = R.peak u k z+1 := by
      unfold peak Dpos
      omega
    have hu := h.mark.active
    by_cases hx : x < z
    · have ha := old (z-1) (by omega)
      have hb := old (z+1) (by omega)
      rw [Dpos_lap _ (by omega : z < (u:ℤ))] at ht
      clear he hs hj hj' hj'' hz hx hk hw hU hfar hu h d edge
      unfold peak at ha hb base hd ⊢
      omega
    have xe : z = x := by omega
    rw [xe] at hs hd hj' hj'' base ⊢
    clear hfar ht hU he hz xe hx
    rcases edge with hne | ⟨rfl,hle⟩ | ⟨hx',hxr,hk',hm⟩
    · exact (hne hs).elim
    · rw [←hw]; exact d _ hk (by omega)
    · subst k
      have ha := old (x+1) (by omega)
      have he' : tail (R.p (R.enter x)) (low _ (2*u)) x ≤ (u:ℤ)-x-2 :=
        h.bound hm hx' (by omega) h.mark.lt j hj hj' hj''
      have ht' := U_step (R.p (R.enter x)) (low _ (2*u)) x
      have hd' := tri_sub (show 0 ≤ (u:ℤ)-x-1 by omega)
      rw [show (u:ℤ)-x-1-1=(u:ℤ)-(x+1)-1 by omega] at hd'
      clear hs hj hj' hj'' hxr hx' hk hm hu d h
      unfold peak Dpos at base ha hd ⊢
      omega
  · have := hdec z (by omega)
    unfold peak Dpos at base ⊢
    omega

end Run
end A282901
end

/- FrontShift -/
section
/-! March the charged half-line through regular and missing entrances. -/
namespace A282901.Run
variable {m u k i j : ℕ} {x y r : ℤ} {R : Run (2*m+1)} {w : ℕ → ℤ}

theorem Guard.shrink (h : R.Guard u r w i x) (e : x ≤ y) : R.Guard u r w i y :=
  fun z hz => h z (e.trans hz)

theorem Flow.until (h : R.Flow u r w) (d : R.Dull u r w) (hi : R.Guard u r w i x)
    (hij : i ≤ j) (hj : j ≤ R.enter r)
    (bound : ∀ k, i ≤ k → k < j → R.site k ≠ x ∨ (x = 0 ∧ k ≤ R.enter 0)) :
    R.Guard u r w j x := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    have old := ih (by omega) (fun k a b => bound k a (by omega))
    apply h.next d hj old
    exact (bound j hij (by omega)).imp_right Or.inl

theorem Flow.advance (h : R.Flow u r w) (d : R.Dull u r w) (hx : 0 ≤ x) (hr : x < r)
    (hold : R.Guard u r w (R.enter x) x) :
    R.Guard u r w (R.enter (x+1)) (x+1) := by
  have hm := h.mark.bound
  have endLe : R.enter (x+1) ≤ R.enter r := by
    rcases eq_or_lt_of_le (show x+1 ≤ r by omega) with e|e
    · rw [e]
    · exact (R.enter_lt (by omega) e hm).le
  rcases R.enter_cases hx (show x+1 < (m:ℤ) by omega) with reg | mis
  · exact h.until d (hold.shrink (by omega)) reg.ordered.le endLe
      (fun k h1 h2 => .inl (reg.quiet k h1 h2))
  · have first := mis.first
    have last := mis.last
    have step : R.Guard u r w (R.enter x+1) x := by
      apply h.next d (by omega) hold
      rcases eq_or_lt_of_le hx with e|e
      · exact .inr (.inl ⟨e.symm,by rw [e]⟩)
      · exact .inr (.inr ⟨by omega,hr,rfl,mis⟩)
    have reach : R.Guard u r w (R.outlet x+1) x :=
      h.until d step (by omega) (by omega) (fun k h1 h2 => .inl (mis.quiet k h1 (Nat.le_of_lt_succ h2)))
    exact h.until d (reach.shrink (by omega)) last endLe (fun k h1 h2 => .inl (by
      intro e
      have he := mis.unique k (by omega) h2 e
      omega))

theorem Flow.center (h : R.Flow u r w) :
    ∃ k ≤ R.enter r, k ≤ R.enter 0 + 1 ∧
      (u:ℤ)-r+w (R.enter r) ≤ R.peak u k 0 + w k := by
  by_contra! none
  have d : R.Dull u r w := none
  have base : R.Guard u r w (R.enter 0) 0 := by
    have bound : R.enter 0 ≤ R.enter r := by
      rcases eq_or_lt_of_le h.mark.nonneg with e|e
      · rw [e]
      · exact (R.enter_lt le_rfl e h.mark.bound).le
    exact h.until d h.init (Nat.zero_le _) bound (fun _ _ hk => .inr ⟨rfl,hk.le⟩)
  have all : ∀ x : ℤ, 0 ≤ x → x ≤ r → R.Guard u r w (R.enter x) x := by
    intro x hx
    induction x,hx using Int.leInduction with
    | base => exact fun _ => base
    | succ y hy ih =>
      intro he
      exact h.advance d hy he (ih (by omega))
  have hh := all r h.mark.nonneg le_rfl r le_rfl
  unfold peak Dpos at hh
  rw [h.mark.saturated,tri_sub (by have := h.mark.active; omega : 0 ≤ (u:ℤ)-r)] at hh
  omega

theorem fired_center_le (R : Run (2*m+1)) (hm : 0 < m) (hk : k ≤ R.enter 0+1) :
    fired (R.p k) 0 ≤ tri ((m:ℤ)-1)+1 := by
  have he := R.entry_right (le_refl 0) (by omega : (0:ℤ) < m)
  have ha := he.after
  have hb := R.antitone hk he.1 0
  unfold remF target height at ha hb
  simp only [abs_zero,sub_zero,max_eq_right (by omega : (0:ℤ) ≤ m)] at ha hb
  rw [tri_sub (by omega : (0:ℤ) ≤ m)]
  omega

theorem RightMark.center (h : R.RightMark u r) (b : R.CarrierBound) :
    ∃ k ≤ R.T, fired (R.p k) 0 ≤ tri ((m:ℤ)-1)+1 ∧ 1 ≤ R.peak u k 0 := by
  have fl : R.Flow u r (fun _ => 0) :=
    ⟨h,b,fun _ _ => le_rfl,fun _ _ => .inl rfl⟩
  obtain ⟨k,hr,hk,e⟩ := fl.center
  have hm := h.lt
  have hu := h.active
  exact ⟨k, hr.trans fl.limit.le,R.fired_center_le (by omega) hk, by omega⟩

end A282901.Run
end

/- Joint -/
section
/-! A stronger joint center-peak bound. At a BC firing at x>d, every
maximizer defining F_B(d-1) lies below x. Thus the potential pays one unit
for *each* such move, with no truncation. -/
open Finset OMA.S_oeis_a282901
namespace A282901
open Holes
variable {m : ℕ}

structure Cross (m : ℕ) where
  u : ℕ
  v : ℕ
  hu : u < m
  hv : v < m
  overlap : m < u+v

namespace Cross
variable (c : Cross m)

def a : ℕ := m-c.u
def b : ℕ := m-c.v
def d : ℕ := c.u+c.v-m
def P : Finset (Fin (2*m+1)) := low (2*m+1) (2*c.u)
def Q : Finset (Fin (2*m+1)) := high (2*m+1) (2*c.v)
def B : Finset (Fin (2*m+1)) := c.P ∩ c.Q
def C : Finset (Fin (2*m+1)) := univ \ c.P
def A : Finset (Fin (2*m+1)) := univ \ c.Q
def DP (p : Config (2*m+1)) (x : ℤ) : ℤ := Dpos c.u (U p c.P) x
def DQ (p : Config (2*m+1)) (x : ℤ) : ℤ := Dpos c.v (V p c.Q) x
def sumQ (p : Config (2*m+1)) : ℤ := ∑ i ∈ c.Q, p i
noncomputable def loss (p : Config (2*m+1)) : ℤ := c.sumQ p - debt p c.B ((c.d:ℤ)-1)

theorem num :
    1 ≤ c.a ∧ 1 ≤ c.b ∧ 1 ≤ c.d ∧ c.u = c.b+c.d ∧ c.v = c.a+c.d ∧
    m = c.a+c.b+c.d := by
  have := c.hu
  have := c.hv
  have := c.overlap
  unfold a b d; omega

theorem mem_P {i : Fin (2*m+1)} : i ∈ c.P ↔ i.val < 2*c.u := mem_low
theorem mem_Q {i : Fin (2*m+1)} : i ∈ c.Q ↔ 2*c.b+1 ≤ i.val := by
  rw [Q,mem_high,b]
  have := c.hv; omega

theorem mem_B {i : Fin (2*m+1)} : i ∈ c.B ↔ i.val < 2*c.u ∧ 2*c.b+1 ≤ i.val := by
  rw [B,mem_inter,mem_P,mem_Q]

theorem cover : c.P ∪ c.Q = univ := by
  ext i
  simp only [mem_union,mem_P,mem_Q,mem_univ,iff_true]
  have := c.num
  omega

theorem B_eq : c.B = oddBand (2*m+1) c.b c.d := by
  ext i
  rw [mem_B,mem_oddBand]
  have := c.num
  omega

theorem init_loss : c.loss (fun _ => 0) = 0 := by
  have hn := c.num
  have H : c.B.card ≤ 2*(c.d-1)+1 := by
    rw [B_eq]
    have := oddBand_card (2*m+1) c.b c.d
    omega
  have ha := debt_init_odd H (i:=(c.d:ℤ)-1)
  rw [show (↑(c.d-1):ℤ) = ↑c.d-1 by omega] at ha
  have hb := debt_nn (fun _ => 0) c.B ((c.d:ℤ)-1)
  simp only [sub_self,zero_mul,sup_idem] at ha
  simp only [loss,sumQ,sum_const_zero]
  omega

variable {p q : Config (2*m+1)} {i j : Fin (2*m+1)}

theorem sumQ_step (hij : i < j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → q k = p k) :
    c.sumQ q - c.sumQ p = (if j ∈ c.Q then 1 else 0) - if i ∈ c.Q then 1 else 0 := by
  have h := sum_change hij hr c.Q id
  simp only [id_eq,hi,hj] at h
  unfold sumQ
  split_ifs at * <;> omega

theorem loss_step (hf : Fires p q) : c.loss p ≤ c.loss q := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have hQ := c.sumQ_step hij hi hj hr
  unfold loss
  by_cases h : j ∈ c.B → i ∈ c.B
  · have h1 := (lower_of_pair hij he hi hj hr h).dec ((c.d:ℤ)-1)
    have h2 : i ∈ c.Q → j ∈ c.Q := by rw [mem_Q,mem_Q]; omega
    split_ifs at hQ <;> first | omega | tauto
  push Not at h
  obtain ⟨k,hc⟩ := rise_of_pair hij he hi hj hr h.2 h.1
  have h1 := hc.cost ((c.d:ℤ)-1)
  have hiQ : i ∉ c.Q := by
    rw [mem_Q]
    rw [mem_B,mem_B] at h
    omega
  rw [if_pos (mem_inter.mp h.1).2, if_neg hiQ] at hQ
  split_ifs at h1 <;> omega

theorem loss_far (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (hl : i ∈ c.P) (hh : j ∉ c.P) (hx : (c.d:ℤ) < p i) :
    c.loss p + 1 ≤ c.loss q := by
  have hjQ : j ∈ c.Q := by
    have h : j ∈ c.P ∪ c.Q := c.cover.symm ▸ mem_univ j
    exact (mem_union.mp h).resolve_left hh
  have hjB : j ∉ c.B := fun h => hh (mem_inter.mp h).1
  have hQ := c.sumQ_step hij hi hj hr
  rw [if_pos hjQ] at hQ
  unfold loss
  by_cases hiQ : i ∈ c.Q
  · rw [if_pos hiQ] at hQ
    have hiB : i ∈ c.B := mem_inter.mpr ⟨hl,hiQ⟩
    obtain ⟨k,hc⟩ := fall_of_pair hij he hi hj hr hiB hjB
    have h1 := hc.hi
    have h2 := hole_ub (d:=none) (i:=k+1) p c.B trivial
    have h3 := hc.cost ((c.d:ℤ)-1)
    rw [if_pos (by omega : (c.d:ℤ)-1 < k)] at h3
    omega
  rw [if_neg hiQ] at hQ
  have h1 := (lower_of_pair (X:=c.B) hij he hi hj hr (fun h => (hjB h).elim)).dec ((c.d:ℤ)-1)
  omega

theorem loss_nn (hp : Reach p) : 0 ≤ c.loss p := by
  induction hp with
  | refl => exact c.init_loss.ge
  | tail _ hf ih => exact ih.trans (c.loss_step hf)

theorem constants :
    tri ((c.d:ℤ)-1) - tri ((c.u:ℤ)-1) - tri ((c.v:ℤ)-1) =
      (c.a:ℤ)*c.b - tri ((m:ℤ)-1) := by
  have hn := c.num
  have ht : (m:ℤ) = ↑c.a + ↑c.b + ↑c.d := by omega
  have hu : (c.u:ℤ) = ↑c.b + ↑c.d := by omega
  have hv : (c.v:ℤ) = ↑c.a + ↑c.d := by omega
  have h1 := twice_tri (show 0 ≤ (c.d:ℤ)-1 by omega)
  have h2 := twice_tri (show 0 ≤ (c.u:ℤ)-1 by omega)
  have h3 := twice_tri (show 0 ≤ (c.v:ℤ)-1 by omega)
  have h4 := twice_tri (show 0 ≤ (m:ℤ)-1 by omega)
  rw [ht] at h4 ⊢
  rw [hu] at h2 ⊢
  rw [hv] at h3 ⊢
  linarith

theorem mass (p : Config (2*m+1)) :
    U p c.P 0 + V p c.Q 0 = fired p 0 + U p c.B 0 - c.sumQ p := by
  have e : U p c.Q 0 - V p c.Q 0 = c.sumQ p := by
    unfold U V sumQ
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by omega
  have e' : U p univ 0 + U p c.B 0 = U p c.P 0 + U p c.Q 0 := by
    unfold U B
    rw [←c.cover]
    apply sum_union_inter
  unfold fired
  rw [neg_zero,max_self,mul_zero,sub_zero]
  omega

theorem base_bound (p : Config (2*m+1)) :
    c.DP p 0 + c.DQ p 0 + c.loss p ≤
      (c.a:ℤ)*c.b + fired p 0 - tri ((m:ℤ)-1) := by
  have h := debt_cover p c.B ((c.d:ℤ)-1) 0
  have hn := c.num
  have ei : parab (0-((c.d:ℤ)-1)) = tri ((c.d:ℤ)-1) := by
    nlinarith [twice_parab (0-((c.d:ℤ)-1)),twice_tri (show 0 ≤ (c.d:ℤ)-1 by omega)]
  rw [ei] at h
  have e := c.mass p
  have hc := c.constants
  unfold DP DQ Dpos loss
  simp only [sub_zero]
  omega

theorem right_center (p : Config (2*m+1)) :
    c.DP p 0 = fired p 0 - U p c.C 0 - tri ((c.u:ℤ)-1) := by
  have h : U p c.C 0 + U p c.P 0 = U p univ 0 := sum_sdiff (subset_univ c.P)
  unfold DP Dpos fired
  simp only [neg_zero,max_self,mul_zero,sub_zero]
  omega

theorem left_center (hp : Reach p) :
    c.DQ p 0 = fired p 0 - V p c.A 0 - tri ((c.v:ℤ)-1) := by
  have h : V p c.A 0 + V p c.Q 0 = V p univ 0 := sum_sdiff (subset_univ c.Q)
  have ht : U p univ 0 - V p univ 0 = ∑ i, p i := by
    unfold U V
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by omega
  rw [sum_pos_eq_zero hp] at ht
  unfold DQ Dpos fired
  simp only [neg_zero,max_self,mul_zero,sub_zero]
  omega


theorem right_gain (hf : Fires p q) : U p c.C 0 ≤ U q c.C 0 := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have h := sum_change hij hr c.C (fun t => max 0 (t-0))
  have hm : ∀ k, k ∈ c.C ↔ 2*c.u ≤ k.val := by
    intro k; simp [C,c.mem_P]
  simp only [hi,hj,←he,hm] at h
  unfold U
  split_ifs at h <;> omega

theorem left_gain (hf : Fires p q) : V p c.A 0 ≤ V q c.A 0 := by
  obtain ⟨i,j,hij,he,hi,hj,hr⟩ := hf
  have h := sum_change hij hr c.A (fun t => max 0 (-t-0))
  have hm : ∀ k, k ∈ c.A ↔ k.val < 2*c.b+1 := by
    intro k; simp [A,c.mem_Q]
  simp only [hi,hj,←he,hm] at h
  unfold V
  split_ifs at h <;> omega

theorem right_gain_run (h : Relation.ReflTransGen Fires p q) : U p c.C 0 ≤ U q c.C 0 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hf ih => exact ih.trans (c.right_gain hf)

theorem left_gain_run (h : Relation.ReflTransGen Fires p q) : V p c.A 0 ≤ V q c.A 0 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hf ih => exact ih.trans (c.left_gain hf)

theorem async_paid (hp : Reach p) (hq : Reach q) {e K : ℤ}
    (fp : fired p 0 ≤ tri ((m:ℤ)-1) + e)
    (fq : fired q 0 ≤ tri ((m:ℤ)-1) + e)
    (ht : (Relation.ReflTransGen Fires p q ∧ K ≤ c.loss p) ∨
          (Relation.ReflTransGen Fires q p ∧ K ≤ c.loss q + (U p c.C 0 - U q c.C 0))) :
    c.DP p 0 + c.DQ q 0 + K ≤ (c.a:ℤ)*c.b + e := by
  rcases ht with ⟨ht,hk⟩|⟨ht,hk⟩
  · have a := c.base_bound p
    have b := c.left_gain_run ht
    have u := c.left_center hp
    have v := c.left_center hq
    omega
  · have a := c.base_bound q
    have u := c.right_center p
    have v := c.right_center q
    omega

theorem async_bound (hp : Reach p) (hq : Reach q) {e : ℤ}
    (fp : fired p 0 ≤ tri ((m:ℤ)-1) + e)
    (fq : fired q 0 ≤ tri ((m:ℤ)-1) + e)
    (ht : Relation.ReflTransGen Fires p q ∨ Relation.ReflTransGen Fires q p) :
    c.DP p 0 + c.DQ q 0 ≤ (c.a:ℤ)*c.b + e := by
  rw [← add_zero (c.DP p 0 + c.DQ q 0)]
  apply c.async_paid hp hq fp fq
  rcases ht with ht|ht
  · exact Or.inl ⟨ht,c.loss_nn hp⟩
  · exact Or.inr ⟨ht,add_nonneg (c.loss_nn hq) (sub_nonneg.mpr (c.right_gain_run ht))⟩

theorem center_bound (R : Run (2*m+1)) {i j : ℕ} (hi : i ≤ R.T) (hj : j ≤ R.T)
    {e : ℤ} (fi : fired (R.p i) 0 ≤ tri ((m:ℤ)-1) + e)
    (fj : fired (R.p j) 0 ≤ tri ((m:ℤ)-1) + e) :
    c.DP (R.p i) 0 + c.DQ (R.p j) 0 ≤ (c.a:ℤ)*c.b + e := by
  apply c.async_bound (R.reach hi) (R.reach hj) fi fj
  rcases le_total i j with h|h
  · exact Or.inl (R.segment h hj)
  · exact Or.inr (R.segment h hi)

end Cross
end A282901
end

/- Gate -/
section
/-! A restricted conjugate counts the part of the positive tail that forced
large mixed firings. The spatial cutoff is fixed at the right mark. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Cross
open Holes
variable {m : ℕ} (c : Cross m) {p q : Config (2*m+1)} {r : ℤ}

noncomputable def credit (r : ℤ) (p : Config (2*m+1)) : ℤ :=
  F (some r) p c.C ((c.v:ℤ)-1) - parab c.v

def Safe (r : ℤ) (p : Config (2*m+1)) : Prop :=
  (c.d:ℤ) ≤ hole (some r) p c.C ((c.v:ℤ)-1)

theorem credit_init (hr : 0 ≤ r) (hd : r < (c.d:ℤ)) :
    c.credit r (fun _ => 0) = 0 := by
  have hn := c.num
  obtain ⟨z,hz,e⟩ := attains (some r) (fun _ => 0) c.C ((c.v:ℤ)-1)
  have hi : Area (some r) ((c.v:ℤ)-1) := show r ≤ (c.v:ℤ)-1 by omega
  have hz' : r ≤ z := hz
  have l := score_le (fun _ => 0) c.C ((c.v:ℤ)-1) hi
  have hz0 : ∀ j : ℤ, r ≤ j → U (fun _ => 0) c.C j = 0 := by
    intro j hj
    apply sum_eq_zero
    intro i _
    change max 0 ((0:ℤ)-j) = 0
    rw [max_eq_left (by omega : (0:ℤ)-j ≤ 0)]
  unfold score at l e
  rw [hz0 _ hi] at l
  rw [hz0 _ hz'] at e
  have a := debt_identity ((c.v:ℤ)-1) z
  have b := debt_identity ((c.v:ℤ)-1) ((c.v:ℤ)-1)
  rw [sub_add_cancel] at a b
  rw [sub_self,show parab 0 = 0 by decide] at b
  have := parab_nonneg (z-((c.v:ℤ)-1))
  unfold credit
  omega

theorem C_pair_same {i j : Fin (2*m+1)} (hij : i < j) (he : p i = p j)
    (hi : q i = p i - 1) (hj : q j = p j + 1)
    (hr : ∀ k, k ≠ i → k ≠ j → q k = p k) (hC : i ∈ c.C) (hC' : j ∈ c.C)
    (h : r < (c.d:ℤ)) (hs : c.Safe r q) :
    c.Safe r p ∧ c.credit r q = c.credit r p := by
  have aux : ∀ l : ℤ, F (some r) p c.C l ≤ F (some r) q c.C l := by
    intro l
    obtain ⟨z,hz,heq⟩ := attains (some r) p c.C l
    have ht := score_le q c.C l hz
    have hc := sum_change hij hr c.C (fun u => max 0 (u-z))
    rw [if_pos hC,if_pos hC',hi,hj,←he] at hc
    unfold score U at ht heq
    omega
  have a : F (some r) q c.C ((c.v:ℤ)-1) ≤ F (some r) p c.C ((c.v:ℤ)-1) := by
    by_cases ht : r < p i
    · have hh : SubsetFire c.C (Set.Ioi r) p q := ⟨i,hC,j,hC',hij,ht,he,hi,hj,hr⟩
      exact (F_subset (d:=some r) hh (by
        intro x hx
        change r < x at hx
        show r ≤ x-1
        omega) _).le
    obtain ⟨z,hz,heq⟩ := attains (some r) q c.C ((c.v:ℤ)-1)
    have hb := (bracket hz heq).1
    have hp := score_le p c.C ((c.v:ℤ)-1) hz
    have hc := sum_change hij hr c.C (fun u => max 0 (u-z))
    rw [if_pos hC,if_pos hC',hi,hj,←he] at hc
    unfold Safe at hs
    unfold score U at hp heq
    omega
  have b := aux ((c.v:ℤ)-1)
  have g := aux ((c.v:ℤ)-1-1)
  unfold Safe hole at hs
  unfold Safe credit hole
  omega

/-- Step interface for the charged peak. A gain can occur only together with
a physical low-to-high exchange at a source strictly greater than d. -/
structure Paid (r : ℤ) (p q : Config (2*m+1)) : Prop where
  prior : c.Safe r p
  grow : c.credit r p ≤ c.credit r q
  cover : c.credit r q - c.credit r p ≤ c.loss q - c.loss p
  mass : c.credit r q - c.credit r p ≤ U q c.C 0 - U p c.C 0
  source : c.credit r q = c.credit r p ∨
    (c.credit r q = c.credit r p+1 ∧
      ∃ x : ℤ, (c.d:ℤ) < x ∧ ∀ z, U q c.P z = U p c.P z - if z < x then 1 else 0)

theorem paid_eq (h : c.Safe r p) (hf : Fires p q) (e : c.credit r q = c.credit r p) :
    c.Paid r p q := by
  have := c.loss_step hf
  have := c.right_gain hf
  exact ⟨h,e.ge,by omega,by omega,Or.inl e⟩

theorem paid_step (hr : 0 ≤ r) (hd : r < (c.d:ℤ)) (hf : Fires p q) (hs : c.Safe r q) :
    c.Paid r p q := by
  have h0 : (∀ i, F (some r) q c.C i = F (some r) p c.C i) → c.Paid r p q := by
    intro e
    refine c.paid_eq ?_ hf ?_
    · unfold Safe hole at hs ⊢
      rwa [e,e] at hs
    · unfold credit; rw [e]
  have hf' := hf
  obtain ⟨i,j,hij,he,hi,hj,rest⟩ := hf'
  have hm : ∀ k, k ∈ c.C ↔ 2*c.u ≤ k.val := by
    intro k; simp [C,c.mem_P]
  by_cases hci : i ∈ c.C
  · have hcj : j ∈ c.C := (hm j).mpr (le_trans ((hm i).mp hci) hij.le)
    obtain ⟨h,e⟩ := c.C_pair_same hij he hi hj rest hci hcj hd hs
    exact c.paid_eq h hf e
  by_cases hcj : j ∈ c.C
  · have hU : ∀ z, U q c.C z = U p c.C z + if z ≤ p i then 1 else 0 := by
      intro z
      have h := sum_change hij rest c.C (fun t => max 0 (t-z))
      rw [if_neg hci,if_pos hcj,hj,←he] at h
      unfold U
      split_ifs <;> omega
    by_cases hx : p i < r
    · apply h0
      apply F_congr
      intro z hz
      change r ≤ z at hz
      rw [hU,if_neg (by omega : ¬z ≤ p i),add_zero]
    have ho : 1 ≤ occ p c.C (p i) := by rw [he]; exact occ_pos _ hcj
    obtain ⟨k,hk,hk',_,eF,eh⟩ := right_exchange (d:=some r) (show r ≤ p i by omega) (fun _ => ho) hU
    have hp : c.Safe r p := by
      unfold Safe at hs ⊢
      rw [eh] at hs
      split_ifs at hs <;> omega
    by_cases hk0 : (c.v:ℤ)-1 < k
    · have heq : c.credit r q = c.credit r p+1 := by
        unfold credit
        rw [eF,if_pos hk0]
        omega
      have hy := hole_monotone (some r) p c.C (show (c.v:ℤ)-1 ≤ k-1 by omega)
      have hsrc : (c.d:ℤ) < p i := by
        unfold Safe at hp
        have hzz : Area (some r) (p i - 1) := show r ≤ p i-1 by omega
        have := hk' hzz
        omega
      have hiP : i ∈ c.P := by simp [C] at hci; exact hci
      have hjP : j ∉ c.P := (mem_sdiff.mp hcj).2
      have hloss := c.loss_far hij he hi hj rest hiP hjP hsrc
      have hmass := hU 0
      rw [if_pos (show 0 ≤ p i by omega)] at hmass
      refine ⟨hp,by omega,by omega,by omega,Or.inr ⟨heq,p i,hsrc,?_⟩⟩
      intro z
      have ht := sum_change hij rest c.P (fun t => max 0 (t-z))
      rw [if_pos hiP,if_neg hjP,hi] at ht
      unfold U
      split_ifs <;> omega
    exact c.paid_eq hp hf (by unfold credit; rw [eF,if_neg hk0,add_zero])
  apply h0
  apply F_congr
  intro z _
  have h := sum_change hij rest c.C (fun t => max 0 (t-z))
  rw [if_neg hci,if_neg hcj] at h
  unfold U
  omega

theorem paid_run (hr : 0 ≤ r) (hd : r < (c.d:ℤ))
    (hpq : Relation.ReflTransGen Fires p q) (hs : c.Safe r q) :
    c.Safe r p ∧ c.credit r p ≤ c.credit r q ∧
      c.credit r q - c.credit r p ≤ c.loss q - c.loss p ∧
      c.credit r q - c.credit r p ≤ U q c.C 0 - U p c.C 0 := by
  induction hpq with
  | refl => exact ⟨hs,le_rfl,by omega,by omega⟩
  | tail _ hf ih =>
    have h := c.paid_step hr hd hf hs
    obtain ⟨h0,h1,h2,h3⟩ := ih h.prior
    have := h.grow
    have := h.cover
    have := h.mass
    exact ⟨h0,by omega,by omega,by omega⟩

theorem paid_loss (hr : 0 ≤ r) (hd : r < (c.d:ℤ))
    (hp : Reach p) (hs : c.Safe r p) : c.credit r p ≤ c.loss p := by
  have h := (c.paid_run hr hd hp hs).2.2.1
  rw [c.init_loss,c.credit_init hr hd] at h
  omega

end A282901.Cross
end

/- TerminalGate -/
section
/-! The endpoint charge is a single evaluation at d of the restricted
conjugate. Only the marked cut's two moments are used, not stabilization. -/
open Finset OMA.S_oeis_a282901
namespace A282901.Cross
open Holes
variable {m : ℕ} (c : Cross m) {R : Run (2*m+1)} {r : ℤ}

theorem U_at_enter {p : Config (2*m+1)} (hr : 0 ≤ r) (hm : r ≤ (m:ℤ))
    (he : remF m p r = height m r) : U p univ r = tri ((m:ℤ)-r-1) := by
  unfold remF target fired height at he
  rw [abs_of_nonneg hr,max_eq_right (by omega : 0 ≤ (m:ℤ)-r),
      max_eq_left (by omega : -r ≤ 0),mul_zero] at he
  rw [tri_sub (by omega : 0 ≤ (m:ℤ)-r)]
  omega

theorem C_moments (h : R.RightMark c.u r) :
    U (R.p (R.enter r)) c.C r = tri ((m:ℤ)-r-1) - tri ((c.u:ℤ)-r) ∧
    tail (R.p (R.enter r)) c.C r = (c.a:ℤ)-1 := by
  let p := R.p (R.enter r)
  have hn := c.num
  have hr := h.nonneg
  have hm := h.bound
  have he := U_at_enter hr hm.le (R.entry_right hr hm).2.2
  have he' := U_at_enter (by omega : 0 ≤ r+1) (by omega : r+1 ≤ (m:ℤ)) h.value
  rw [show (m:ℤ)-(r+1)-1 = (m:ℤ)-r-1-1 by omega,
      tri_sub (by omega : 0 ≤ (m:ℤ)-r-1)] at he'
  have e : ∀ z, U p c.C z + U p c.P z = U p univ z := by
    intro z
    unfold U C
    exact sum_sdiff (subset_univ c.P)
  have hP : U p c.P r = tri ((c.u:ℤ)-r) := h.saturated
  have hP' : tail p c.P r = (c.u:ℤ)-r := h.many
  change U p univ r = _ at he
  change U p univ (r+1) = _ at he'
  change U p c.C r = _ ∧ tail p c.C r = _
  have a := e r
  have b := e (r+1)
  have c1 := U_step p c.C r
  have c2 := U_step p c.P r
  omega

theorem safe_of_mark (h : R.RightMark c.u r) :
    c.Safe r (R.p (R.enter r)) := by
  obtain ⟨z,hz,e⟩ := attains (some r) (R.p (R.enter r)) c.C ((c.v:ℤ)-1-1)
  have hh := peak_right hz e
  rw [sub_add_cancel] at hh
  have t := tail_mono (R.p (R.enter r)) c.C (show r ≤ z from hz)
  rw [(c.C_moments h).2] at t
  have hn := c.num
  unfold Safe
  omega

theorem charge_const (hd : r < (c.d:ℤ)) :
    tri ((m:ℤ)-r-1) - tri ((c.u:ℤ)-r) - ((c.d:ℤ)-r)*(c.a-1:ℤ)
    - parab c.d + ((c.v:ℤ)-1)*c.d - parab c.v = (c.b:ℤ)*(c.a-1:ℤ) := by
  have hn := c.num
  have ht : (m:ℤ) = ↑c.a + ↑c.b + ↑c.d := by omega
  have hu : (c.u:ℤ) = ↑c.b + ↑c.d := by omega
  have hv : (c.v:ℤ) = ↑c.a + ↑c.d := by omega
  have h1 := twice_tri (show 0 ≤ (m:ℤ)-r-1 by omega)
  have h2 := twice_tri (show 0 ≤ (c.u:ℤ)-r by omega)
  have h3 := twice_parab c.d
  have h4 := twice_parab c.v
  rw [ht] at h1 ⊢
  rw [hu] at h2 ⊢
  rw [hv] at h4 ⊢
  linarith

theorem charge_of_mark (h : R.RightMark c.u r) (hd : r < (c.d:ℤ)) :
    (c.b:ℤ)*(c.a-1:ℤ) ≤ c.credit r (R.p (R.enter r)) := by
  let p := R.p (R.enter r)
  have hu : ∀ x : ℤ, r ≤ x → U p c.C r - (x-r)*(c.a-1:ℤ) ≤ U p c.C x := by
    intro x hx
    induction x, hx using Int.leInduction with
    | base => simp
    | succ x h' ih =>
      have a := U_step p c.C x
      have b := tail_mono p c.C h'
      have e : tail p c.C r = (c.a:ℤ)-1 := (c.C_moments h).2
      rw [e] at b
      rw [show x+1-r=x-r+1 by omega,add_mul,one_mul]
      omega
  have h1 := hu c.d hd.le
  have h2 := score_le p c.C ((c.v:ℤ)-1) (z:=c.d) (d:=some r) hd.le
  have h3 : U p c.C r = _ := (c.C_moments h).1
  have h4 := c.charge_const hd
  unfold score at h2
  change _ ≤ F (some r) p c.C ((c.v:ℤ)-1)-parab c.v
  omega

/-- A long right mark and any opposite mark cannot both have center
witnesses. The witnesses can be at different times in either order. -/
theorem exclude_of_centers (h : R.RightMark c.u r) (hd : r < (c.d:ℤ))
    {i j : ℕ} (hi : i ≤ R.enter r) (hj : j ≤ R.T)
    (fp : fired (R.p i) 0 ≤ tri ((m:ℤ)-1)+1)
    (fq : fired (R.p j) 0 ≤ tri ((m:ℤ)-1)+1)
    (wp : (c.u:ℤ)-r + c.credit r (R.p (R.enter r)) ≤ c.DP (R.p i) 0 + c.credit r (R.p i))
    (wq : 1 ≤ c.DQ (R.p j) 0) : False := by
  have hr := h.nonneg
  have hm := (R.entry_right hr h.bound).1.le
  have hp := hi.trans hm
  have hs := (c.paid_run hr hd (R.segment hi hm) (c.safe_of_mark h)).1
  have key : c.DP (R.p i) 0 + c.DQ (R.p j) 0 + c.credit r (R.p i) ≤
      (c.a:ℤ)*c.b + 1 := by
    apply c.async_paid (R.reach hp) (R.reach hj) fp fq
    rcases le_total i j with le|le
    · exact .inl ⟨R.segment le hj,c.paid_loss hr hd (R.reach hp) hs⟩
    · have hh := R.segment le hp
      obtain ⟨hs',_,_,hC⟩ := c.paid_run hr hd hh hs
      have ht := c.paid_loss hr hd (R.reach hj) hs'
      exact .inr ⟨hh,by omega⟩
  have a := c.charge_of_mark h hd
  rw [mul_sub,mul_one,mul_comm] at a
  have hn := c.num
  omega

end A282901.Cross
end

/- JointClose -/
section
/-! End of part III. The long ordinary mark is impossible irrespective
of the order of the two marked layers. -/
open OMA.S_oeis_a282901
namespace A282901
variable {m u v : ℕ} {x y : ℤ} {R : Run (2*m+1)}

namespace Cross
variable (c : Cross m)

theorem flow_of_mark (h : R.RightMark c.u x) (hd : x < (c.d:ℤ)) :
    R.Flow c.u x (fun k => c.credit x (R.p k)) := by
  have hs := c.safe_of_mark h
  have hr := h.nonneg
  have ht := (R.entry_right h.nonneg h.bound).1
  refine ⟨h,R.carrier_bound,?_,?_⟩
  · intro k hk
    exact (c.paid_run hr hd (R.segment hk ht.le) hs).2.1
  · intro k hk
    have hp := (c.paid_run hr hd (R.segment hk ht.le) hs).1
    have hf := (R.move k (lt_trans hk ht)).fires
    rcases (c.paid_step hr hd hf hp).source with same | ⟨add,j,hj,step⟩
    · exact .inl same
    · refine .inr ⟨add,fun z hz => ?_⟩
      have he := step z
      rw [if_pos (by omega : z < j)] at he
      exact he

theorem forbid_long (h : R.RightMark c.u x) (left : R.reflect.RightMark c.v y)
    (hd : x < (c.d:ℤ)) : False := by
  obtain ⟨i,hi,ht,hp⟩ := (c.flow_of_mark h hd).center
  obtain ⟨j,hj,hf,hq⟩ := left.center R.reflect.carrier_bound
  rw [Run.reflect_T] at hj
  rw [Run.reflect_p,fired_mirror (R.reach hj),neg_zero] at hf
  unfold Run.peak at hq
  rw [Run.reflect_p,U_mirror] at hq
  apply c.exclude_of_centers h hd hi hj (R.fired_center_le (by have := c.hu; omega) ht) hf hp hq

end Cross

theorem Run.RightMark.lower_bound (h : R.RightMark u x) (left : R.reflect.RightMark v y) :
    (u:ℤ)+v-m ≤ x := by
  by_contra! lt
  have hs := h.nonneg
  let c : Cross m := ⟨u,v,h.lt,left.lt,by omega⟩
  exact c.forbid_long h left (by change x < (↑(u+v-m : ℕ):ℤ); omega)

end A282901
end

/- Ticket -/
section
/-! Each marked threshold is allowed to supply its own protecting cut at
the same or an older layer.  The descendant of that cut, rather than a
separately stored sequence of cuts, determines the protected region. -/
namespace A282901.Chain
variable {m t u b h : ℕ} {R : Run (2*m+1)} {P : Pivot} {c i j : ℤ}

def Fresh (P : Pivot) (h : ℕ) (i : ℤ) : Prop := i = P h ∨ i = P h + 1

/-- x is on the same weak side of z as the threshold t. -/
def Near (t : ℕ) (z x : ℤ) : Prop := (z < t → z ≤ x) ∧ ((t:ℤ) < z → x ≤ z)

/-- The only local burden at the birth of a barrier arises if the barrier
itself is one of the fresh cuts. In that case the other fresh cut, if
protected and read at its own descendant, must not be active at t. -/
structure Ticket (R : Run (2*m+1)) (P : Pivot) (t b : ℕ) (c : ℤ) : Prop where
  inner : Internal m b c
  ne : finish P b c ≠ t
  initial : Fresh P b c → ∀ i : ℤ, Fresh P b i → |i-t| ≤ (b:ℤ) →
    Near t (finish P b c) (finish P b i) →
    R.layerM b i t ≤ (b:ℤ)+2 ∧
    (finish P b i = t → R.layerM b i t ≠ (b:ℤ)+2)

structure Cover (R : Run (2*m+1)) (P : Pivot) : Prop where
  right : ∀ {h t : ℕ}, h < m → 1 ≤ t → t ≤ 2*m → Mark R h t →
    ∃ b c, h ≤ b ∧ Ticket R P t b c ∧ (t:ℤ) < finish P b c
  left : ∀ {h t : ℕ}, h < m → 1 ≤ t → t ≤ 2*m → Mark R.reflect h (2*m+1-t) →
    ∃ b c, h ≤ b ∧ Ticket R P t b c ∧ finish P b c < t

def Visible (R : Run (2*m+1)) (P : Pivot) (h : ℕ) (i : ℤ) (t : ℕ) : Prop :=
  ∀ b c, h ≤ b → Ticket R P t b c → Near t (finish P b c) (finish P h i)

def Launch (R : Run (2*m+1)) (P : Pivot) (h t : ℕ) : Prop :=
  ∃ c, Ticket R P t h c ∧ Fresh P h c

theorem fresh_inside (hv : Valid m P) (hh : h < m) (hf : Fresh P h i) :
    Internal m h i := by
  have := hv h hh
  unfold Fresh at hf; unfold Internal; omega

theorem near_diag (he : finish P h i = t) : Visible R P h i t := by
  intro b c _ _
  unfold Near; omega

theorem near_one (he : |finish P h i - t| ≤ 1) : Visible R P h i t := by
  intro b c _ _
  have := abs_le.mp he
  unfold Near; omega

theorem Visible.up (hv : Visible R P h i t) (he : finish P (h+1) j = finish P h i) :
    Visible R P (h+1) j t := by
  intro b c hh htk
  rw [he]
  exact hv b c (by omega) htk

theorem descend (P : Pivot) (hc : Internal m b c) (hh : h ≤ b) :
    ∃ k, Internal m h k ∧ finish P h k = finish P b c := by
  induction b, hh using Nat.le_induction generalizing c with
  | base => exact ⟨c,hc,rfl⟩
  | succ b hb ih =>
    rw [finish_succ]
    apply ih
    unfold Internal at *
    unfold slide; split <;> omega

theorem Visible.fresh_up (hv : Visible R P h i t)
    (hi : Fresh P h i) (hj : Fresh P h j) : Visible R P (h+1) j t := by
  intro b c hh htk
  obtain ⟨k,_,he⟩ := descend P htk.inner hh
  have a := hv b c (by omega) htk
  unfold Fresh at hi hj
  constructor
  · intro hz
    have ha := a.1 hz
    rw [← he,finish_succ] at ha
    have hq := (finish_mono P h).le_iff_le.mp ha
    rw [←he]
    apply (finish_mono P (h+1)).monotone
    unfold slide at hq; split at hq <;> omega
  · intro hz
    have ha := a.2 hz
    rw [← he,finish_succ] at ha
    have hq := (finish_mono P h).le_iff_le.mp ha
    rw [←he]
    apply (finish_mono P (h+1)).monotone
    unfold slide at hq; split at hq <;> omega

/-- Away from a launch, a marked boundary has distance at least two
from every visible new output, including its partner. -/
theorem Cover.fresh_left (hc : Cover R P) (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m)
    (hv : Visible R P h i t) (hi : Fresh P h i) (hj : Fresh P h j)
    (hn : ¬ Launch R P h t) :
    (h:ℤ)+1 < j ∨ ¬ Mark R.reflect h (2*m+1-t) := by
  by_cases ha : Mark R.reflect h (2*m+1-t)
  · left
    obtain ⟨b,c,hb,hk,hz⟩ := hc.left hh ht hu ha
    have hl := (hv b c hb hk).1 hz
    rcases hb.eq_or_lt with rfl|hle
    · have hx := (finish_mono P h).le_iff_le.mp hl
      have hz' := hk.inner.2.1
      have hy : ¬Fresh P h c := fun h' => hn ⟨c,hk,h'⟩
      unfold Fresh at hi hj hy; omega
    · obtain ⟨k,hk',he⟩ := descend P hk.inner (show h+1 ≤ b by omega)
      rw [← he,finish_succ] at hl
      have hq := (finish_mono P h).le_iff_le.mp hl
      have := hk'.2.1
      unfold Fresh at hi hj
      unfold slide at hq; split at hq <;> omega
  · exact .inr ha

theorem Cover.fresh_right (hc : Cover R P) (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m)
    (hv : Visible R P h i t) (hi : Fresh P h i) (hj : Fresh P h j)
    (hn : ¬ Launch R P h t) :
    j+1 < 2*(m:ℤ)+1-h ∨ ¬ Mark R h t := by
  by_cases ha : Mark R h t
  · left
    obtain ⟨b,c,hb,hk,hz⟩ := hc.right hh ht hu ha
    have hl := (hv b c hb hk).2 hz
    rcases hb.eq_or_lt with rfl|hle
    · have hx := (finish_mono P h).le_iff_le.mp hl
      have hz' := hk.inner.2.2
      have hy : ¬Fresh P h c := fun h' => hn ⟨c,hk,h'⟩
      unfold Fresh at hi hj hy; omega
    · obtain ⟨k,hk',he⟩ := descend P hk.inner (show h+1 ≤ b by omega)
      rw [← he,finish_succ] at hl
      have hq := (finish_mono P h).le_iff_le.mp hl
      have := hk'.2.2
      unfold Fresh at hi hj
      unfold slide at hq; split at hq <;> omega
  · exact .inr ha

theorem Cover.sweep_left (hc : Cover R P) (hi : Internal m h i)
    (ht : 1 ≤ t) (hu : t ≤ 2*m) (he : LNeed P h i t) :
    (h:ℤ)+1 < i ∨ ¬ Mark R.reflect h (2*m+1-t) := by
  by_cases ha : Mark R.reflect h (2*m+1-t)
  · left
    obtain ⟨b,c,hb,hk,hz⟩ := hc.left (internal_bound hi) ht hu ha
    obtain ⟨k,hl,hq⟩ := descend P hk.inner hb
    have he' : finish P h i = t := he.resolve_right (by have := ha.pos; omega)
    have hki := barrier_left he' (hq.trans_lt hz)
    have := hl.2.1; omega
  · exact .inr ha

theorem Cover.sweep_right (hc : Cover R P) (hi : Internal m h i)
    (ht : 1 ≤ t) (hu : t ≤ 2*m) (he : RNeed P h i t) :
    i+1 < 2*(m:ℤ)+1-h ∨ ¬ Mark R h t := by
  by_cases ha : Mark R h t
  · left
    obtain ⟨b,c,hb,hk,hz⟩ := hc.right (internal_bound hi) ht hu ha
    obtain ⟨k,hl,hq⟩ := descend P hk.inner hb
    have he' : finish P h i = t := he.resolve_right (by have := ha.pos; omega)
    have hki := barrier_right he' (hz.trans_eq hq.symm)
    have := hl.2.2; omega
  · exact .inr ha

end A282901.Chain
end

/- Compare -/
section
/-! One fixed adjacent comparator is applied to *every* frame of a run.
A step that compares these labels directly already puts them in order.
Every other step is unchanged or can be conjugated by their transposition. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
variable {N : ℕ} {p q : Config N} {a b i j : Fin N} {x : ℤ}

def comparePair (a b : Fin N) (p : Config N) : Config N :=
  if p b < p a then p ∘ Equiv.swap a b else p

def orderedAt (t : ℕ) (p : Config N) : Config N :=
  if h : 0 < t ∧ t < N then comparePair ⟨t-1,by omega⟩ ⟨t,h.2⟩ p else p

theorem compare_rev (h : p b ≤ p a) : comparePair a b p = p ∘ Equiv.swap a b := by
  rcases eq_or_lt_of_le h with he|hl
  · rw [comparePair,if_neg (not_lt_of_ge he.ge)]
    funext i
    rcases eq_or_ne i a with rfl|ha
    · simp [he]
    rcases eq_or_ne i b with rfl|hb
    · simp [he]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
  · rw [comparePair,if_pos hl]

theorem swap_lt (adj : a.val+1=b.val) (hij : i < j) (hne : ¬(i=a ∧ j=b)) :
    Equiv.swap a b i < Equiv.swap a b j := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem FiresAt.compare (f : FiresAt p q x) (adj : a.val+1=b.val) :
    FiresAt (comparePair a b p) (comparePair a b q) x := by
  by_cases h : p b < p a ∨ q b < q a
  · obtain ⟨i,j,hij,ei,ej,hi,hj,rest⟩ := f
    have move (k : Fin N) : q k = p k ∨ (p k = x ∧ (q k=x-1 ∨ q k=x+1)) := by
      by_cases hki : k=i
      · subst k; exact .inr ⟨ei,.inl hi⟩
      by_cases hkj : k=j
      · subst k; exact .inr ⟨ej,.inr hj⟩
      exact .inl (rest k hki hkj)
    have ha := move a
    have hb := move b
    rw [compare_rev (by omega : p b ≤ p a),compare_rev (by omega : q b ≤ q a)]
    have hne : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; omega
    refine ⟨_,_,swap_lt adj hij hne,?_,?_,?_,?_,?_⟩
    · simpa only [Function.comp_apply,Equiv.swap_apply_self] using ei
    · simpa only [Function.comp_apply,Equiv.swap_apply_self] using ej
    · simpa only [Function.comp_apply,Equiv.swap_apply_self] using hi
    · simpa only [Function.comp_apply,Equiv.swap_apply_self] using hj
    intro z hzi hzj
    apply rest
    · intro he; apply hzi; rw [←he,Equiv.swap_apply_self]
    · intro he; apply hzj; rw [←he,Equiv.swap_apply_self]
  rw [comparePair,comparePair,if_neg (fun a => h (.inl a)),if_neg (fun a => h (.inr a))]
  exact f

theorem FiresAt.ordered (f : FiresAt p q x) (t : ℕ) :
    FiresAt (orderedAt t p) (orderedAt t q) x := by
  unfold orderedAt
  split
  · exact f.compare (by simp; omega)
  · exact f

theorem compare_inv (p : Config N) (adj : a.val+1=b.val) :
    inversionCount p ≤ inversionCount (comparePair a b p) + 1 := by
  unfold comparePair
  split
  case isFalse => omega
  let bad (q : Config N) := (univ : Finset (Fin N × Fin N)).filter fun ij =>
    ij.1 < ij.2 ∧ q ij.2 < q ij.1
  have hcard : #((bad p).erase (a,b)) ≤ #(bad (p ∘ Equiv.swap a b)) := by
    refine card_le_card_of_injOn (fun ij => (Equiv.swap a b ij.1,Equiv.swap a b ij.2)) ?_ ?_
    · rintro ⟨i,j⟩ h
      change (i,j) ∈ (bad p).erase (a,b) at h
      simp only [bad,mem_erase,mem_filter,mem_univ,true_and] at h
      exact mem_filter.mpr ⟨mem_univ _,swap_lt adj h.2.1 (fun he => h.1 (Prod.ext he.1 he.2)),by
        simpa only [Function.comp_apply,Equiv.swap_apply_self] using h.2.2⟩
    · rintro ⟨i,j⟩ _ ⟨s,t⟩ _ h
      exact Prod.ext ((Equiv.swap a b).injective (congrArg Prod.fst h))
                     ((Equiv.swap a b).injective (congrArg Prod.snd h))
  rw [card_erase_of_mem (by
    exact mem_filter.mpr ⟨mem_univ _,show a < b by omega,by assumption⟩)] at hcard
  change #(bad p) ≤ #(bad (p ∘ Equiv.swap a b)) + 1
  omega

theorem compare_below (p : Config N) (adj : a.val+1=b.val) (s : ℕ) (x : ℤ) :
    below (comparePair a b p) (low N s) x = below p (low N s) x +
      if s=b.val ∧ p b ≤ x ∧ x < p a then 1 else 0 := by
  have e : ∀ i, i ≠ a → i ≠ b → comparePair a b p i = p i := by
    intro i ha hb
    unfold comparePair
    split <;> simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  have step := sum_change (show a < b by omega) e (low N s) (fun z => if z ≤ x then 1 else 0)
  unfold below
  rw [natCast_card_filter,natCast_card_filter]
  simp only [mem_low] at step
  by_cases h : p b < p a
  · rw [compare_rev h.le] at step ⊢
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at step ⊢
    split_ifs at step ⊢ <;> omega
  · rw [comparePair,if_neg h,if_neg (by omega)]
    omega

theorem orderedAt_inv (t : ℕ) (p : Config N) :
    inversionCount p ≤ inversionCount (orderedAt t p)+1 := by
  unfold orderedAt
  split
  · exact compare_inv _ (by simp;omega)
  · omega

theorem orderedAt_below (p : Config N) (t s : ℕ) (x : ℤ) :
    below p (low N s) x ≤ below (orderedAt t p) (low N s) x ∧
    (s ≠ t → below (orderedAt t p) (low N s) x = below p (low N s) x) := by
  unfold orderedAt
  split
  · rw [compare_below p (by simp; omega)]
    simp only
    split <;> omega
  · exact ⟨le_rfl,fun _ => rfl⟩

theorem orderedAt_adj (p : Config N) {t : ℕ} (ha : a.val+1=t) (hb : b.val=t) :
    orderedAt t p = comparePair a b p := by
  unfold orderedAt
  rw [dif_pos (by omega : 0 < t ∧ t < N)]
  congr 1 <;> apply Fin.ext <;> simp <;> omega

theorem orderedAt_le (p : Config N) {t : ℕ} (ha : a.val+1=t) (hb : b.val=t) :
    orderedAt t p a ≤ orderedAt t p b := by
  rw [orderedAt_adj p ha hb]
  unfold comparePair
  split
  · simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]; omega
  · omega

theorem orderedAt_inj (t : ℕ) (hp : Function.Injective p) : Function.Injective (orderedAt t p) := by
  unfold orderedAt
  split
  · unfold comparePair
    split
    · exact hp.comp (Equiv.swap _ _).injective
    · exact hp
  · exact hp

theorem orderedAt_zero (t : ℕ) : orderedAt (N:=N) t (fun _ => 0) = (fun _ => 0) := by
  unfold orderedAt
  split <;> simp [comparePair]

theorem compare_mirror (p : Config N) (a b : Fin N) :
    mirror (comparePair a b p) = comparePair b.rev a.rev (mirror p) := by
  have h : mirror p a.rev < mirror p b.rev ↔ p b < p a := by simp [mirror]
  unfold comparePair
  simp only [h]
  split
  · funext i
    rcases eq_or_ne i a.rev with rfl|ha
    · simp [mirror]
    rcases eq_or_ne i b.rev with rfl|hb
    · simp [mirror]
    have ha' : i.rev ≠ a := fun h' => ha (by rw [←h',Fin.rev_rev])
    have hb' : i.rev ≠ b := fun h' => hb (by rw [←h',Fin.rev_rev])
    simp [mirror,Equiv.swap_apply_of_ne_of_ne ha' hb',Equiv.swap_apply_of_ne_of_ne hb ha]
  · rfl

theorem orderedAt_mirror (p : Config N) (t : ℕ) :
    mirror (orderedAt t p) = orderedAt (N-t) (mirror p) := by
  by_cases ht : 0 < t ∧ t < N
  · let a : Fin N := ⟨t-1,by omega⟩
    let b : Fin N := ⟨t,ht.2⟩
    have ha : a.val+1=t := by dsimp [a]; omega
    have hb : b.val=t := rfl
    rw [orderedAt_adj p ha hb,compare_mirror,orderedAt_adj _ (a:=b.rev) (b:=a.rev)
      (by rw [Fin.val_rev];omega) (by rw [Fin.val_rev];omega)]
  · unfold orderedAt
    rw [dif_neg ht,dif_neg (by omega)]

end A282901
end

/- SortRun -/
section
/-! Sorting one chosen adjacent pair in all frames preserves the clocks,
the entire unlabelled geometry, and all other colour projections. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Holes
variable {N m u t s : ℕ} {H i x : ℤ}

def sort (R : Run N) (t : ℕ) : Run N where
  T := R.T
  p k := orderedAt t (R.p k)
  site := R.site
  start := by rw [R.start]; exact orderedAt_zero _
  move k hk := (R.move k hk).ordered t
  stable := orderedAt_inj t R.stable

@[simp] theorem sort_T (R : Run N) (t : ℕ) : (R.sort t).T = R.T := rfl

@[simp] theorem sort_site (R : Run N) (t k : ℕ) : (R.sort t).site k = R.site k := rfl

theorem sort_inv (R : Run N) (t : ℕ) :
    inversionCount (R.p R.T) ≤ inversionCount ((R.sort t).p (R.sort t).T)+1 :=
  orderedAt_inv t _

theorem sort_p_le (R : Run N) {a b : Fin N} (ha : a.val+1=t) (hb : b.val=t) (k : ℕ) :
    (R.sort t).p k a ≤ (R.sort t).p k b := orderedAt_le _ ha hb

theorem sort_below_le (R : Run N) (t k s : ℕ) (z : ℤ) :
    below (R.p k) (low N s) z ≤ below ((R.sort t).p k) (low N s) z :=
  (orderedAt_below _ _ _ _).1

theorem sort_below_eq (R : Run N) (ne : s ≠ t) (k : ℕ) (z : ℤ) :
    below ((R.sort t).p k) (low N s) z = below (R.p k) (low N s) z :=
  (orderedAt_below _ _ _ _).2 ne

theorem sort_tail_le (R : Run N) (t k s : ℕ) (z : ℤ) :
    tail ((R.sort t).p k) (low N s) z ≤ tail (R.p k) (low N s) z := by
  have a := tail_below (R.p k) (low N s) z
  have b := tail_below ((R.sort t).p k) (low N s) z
  have c := R.sort_below_le t k s z
  omega

theorem sort_tail_eq (R : Run N) (ne : s ≠ t) (k : ℕ) (z : ℤ) :
    tail ((R.sort t).p k) (low N s) z = tail (R.p k) (low N s) z := by
  have a := tail_below (R.p k) (low N s) z
  have b := tail_below ((R.sort t).p k) (low N s) z
  rw [R.sort_below_eq ne k z] at b
  omega

theorem reflect_sort (R : Run N) (t : ℕ) :
    (R.sort t).reflect = R.reflect.sort (N-t) := by
  unfold sort reflect
  congr 1
  funext k
  exact orderedAt_mirror (R.p k) t

variable (R : Run (2*m+1))

theorem sort_remF (t : ℕ) {k : ℕ} (hk : k ≤ R.T) (x : ℤ) :
    remF m ((R.sort t).p k) x = remF m (R.p k) x := by
  unfold remF
  rw [(R.sort t).count hk,R.count hk]
  rfl

@[simp] theorem sort_time (t : ℕ) (H x : ℤ) : (R.sort t).time H x = R.time H x := by
  by_cases he : 0 < H ∧ H ≤ target m x
  · have h := R.time_full he
    apply event_time
    exact ⟨h.1,h.2.1,(R.sort_remF t h.1.le x).trans h.2.2⟩
  · simp [time,he]

@[simp] theorem sort_enter (t : ℕ) (x : ℤ) : (R.sort t).enter x = R.enter x :=
  R.sort_time t _ _

@[simp] theorem sort_read (t : ℕ) (H x : ℤ) : (R.sort t).read H x = R.read H x := by
  simp [read]

@[simp] theorem sort_outlet (t : ℕ) (x : ℤ) : (R.sort t).outlet x = R.outlet x :=
  R.sort_time t _ _

@[simp] theorem sort_turning (t : ℕ) (H x : ℤ) :
    (R.sort t).Turning H x ↔ R.Turning H x := by
  constructor
  · intro h
    exact ⟨h.layer,by simpa only [sort_time] using h.last,
      by simpa only [sort_time] using h.left,by simpa only [sort_time] using h.right⟩
  · intro h
    exact ⟨h.layer,by simpa only [sort_time] using h.last,
      by simpa only [sort_time] using h.left,by simpa only [sort_time] using h.right⟩

theorem sort_layerM_le (t : ℕ) (H i : ℤ) (s : ℕ) :
    (R.sort t).layerM H i s ≤ R.layerM H i s := by
  unfold layerM layerQ
  rw [sort_read]
  have := R.sort_below_le t (R.read H (i-m-1)) s (i-m-1)
  omega

theorem sort_layerM_eq (ne : s ≠ t) (H i : ℤ) :
    (R.sort t).layerM H i s = R.layerM H i s := by
  unfold layerM layerQ
  rw [sort_read,R.sort_below_eq ne]

theorem no_right_after_sort (u : ℕ) (x : ℤ) : ¬ (R.sort (2*u)).RightMark u x := by
  intro h
  obtain ⟨a,ha,he⟩ := h.label
  have hm := h.lt
  let b : Fin (2*m+1) := ⟨2*u,by omega⟩
  have hx := h.active
  have hb : b.val=2*u := rfl
  have hy := h.next hb
  have hsort := R.sort_p_le ha hb ((R.sort (2*u)).enter x)
  omega

@[simp] theorem sort_right_iff (t u : ℕ) (x : ℤ) :
    (R.sort t).RightMark u x ↔ R.RightMark u x ∧ 2*u ≠ t := by
  constructor
  · intro h
    have ne : 2*u ≠ t := by
      rintro rfl
      exact R.no_right_after_sort _ _ h
    have ht := (R.entry_right h.nonneg h.bound).1.le
    refine ⟨⟨h.nonneg,h.bound,h.active,?_,?_⟩,ne⟩
    · simpa only [sort_enter, R.sort_remF t ht] using h.value
    · simpa only [sort_enter, R.sort_tail_eq ne] using h.many
  · rintro ⟨h,ne⟩
    have ht := (R.entry_right h.nonneg h.bound).1.le
    refine ⟨h.nonneg,h.bound,h.active,?_,?_⟩
    · rw [sort_enter,R.sort_remF t ht,h.value]
    · rw [sort_enter,R.sort_tail_eq ne,h.many]

end A282901.Run
end

/- SortTicket -/
section
/-! The frame-by-frame correction erases a mark at the chosen threshold
without changing any other mark or the pivot geometry. -/
namespace A282901
open Chain
variable {m : ℕ} {t s : ℕ}

namespace Run
variable (R : Run (2*m+1))

@[simp] theorem sort_pivot (t : ℕ) : (R.sort t).pivot = R.pivot :=
  pivot_congr (fun H z => (R.sort_turning t H z).mp)

theorem geometry_sort (t : ℕ) : Geometry (R.sort t) R.pivot := by
  simpa only [sort_pivot] using (R.sort t).geometry

theorem sort_leftM_le (t : ℕ) (H : ℤ) (s : ℕ) : (R.sort t).leftM H s ≤ R.leftM H s := by
  unfold leftM leftQ lowIn
  rw [sort_time]
  have := R.sort_below_le t (R.time H (H-m)) s (H-m-1)
  omega

theorem sort_leftM_eq (ne : s ≠ t) (H : ℤ) : (R.sort t).leftM H s = R.leftM H s := by
  unfold leftM leftQ lowIn
  rw [sort_time,R.sort_below_eq ne]

theorem sort_rightM_le (t : ℕ) (H : ℤ) (s : ℕ) : (R.sort t).rightM H s ≤ R.rightM H s := by
  unfold rightM
  rw [reflect_sort]
  exact R.reflect.sort_leftM_le _ _ _

theorem sort_rightM_eq (ne : s ≠ t) (hs : s ≤ 2*m) (H : ℤ) :
    (R.sort t).rightM H s = R.rightM H s := by
  unfold rightM
  rw [reflect_sort,R.reflect.sort_leftM_eq (by omega : 2*m+1-s ≠ 2*m+1-t)]

@[simp] theorem sort_mark (t : ℕ) (h : ℤ) (s : ℕ) :
    Mark (R.sort t) h s ↔ Mark R h s ∧ s ≠ t := by
  constructor
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨hr,ne⟩ := (R.sort_right_iff _ _ _).mp hu
    exact ⟨⟨u,rfl,hr⟩,ne⟩
  · rintro ⟨⟨u,rfl,hu⟩,ne⟩
    exact ⟨u,rfl,(R.sort_right_iff _ _ _).mpr ⟨hu,ne⟩⟩

@[simp] theorem sort_reflect_mark (t : ℕ) (h : ℤ) (s : ℕ) :
    Mark (R.sort t).reflect h s ↔ Mark R.reflect h s ∧ s ≠ 2*m+1-t := by
  rw [reflect_sort,sort_mark]

theorem sort_reg (t : ℕ) {h : ℤ} (hh : 0 ≤ h) (hm : h < (m:ℤ)) :
    Reg (R.sort t) h ↔ Reg R h := by
  unfold Reg
  dsimp only
  have he := R.entry_right (by omega : 0 ≤ (m:ℤ)-h-1) (by omega)
  rw [sort_enter,R.sort_remF t he.1.le]

end Run
end A282901
end

/- RightEdge -/
section
/-! The even threshold at the extreme right before its first exceptional port.
The induction runs forward in physical radius, down in output height. -/
namespace A282901.Run
open Chain Holes
variable {m u h : ℕ} {R : Run (2*m+1)} {H z j : ℤ}

/-- No hypothesis about which two of the three chips were selected. -/
theorem Peak.left_cap (g : R.Peak H z) (h : H-m < z) (t : ℕ) :
    R.layerM (H-1) ((m:ℤ)+z) t ≤ max (Lin R (H-1) ((m:ℤ)+z) t + 2)
      (R.layerM H ((m:ℤ)+z) t) := by
  have e := R.time_event g.1.layer
  have hb := onLayer_bounds.mp g.1.layer
  have hf := g.1.fed t hb.2.1 le_rfl
  have he := R.layerQ_at (k:=R.time H z+1) (H:=H-1) (i:=(m:ℤ)+z) (x:=z-1)
    (by unfold Internal; omega) e.1 (by omega)
    (by rw [e.step.rem,if_neg (by omega),sub_zero,g.shape.1])
    (by rw [sub_add_cancel,e.after]) t
  have hp : R.lowIn H z t ≤ R.layerQ (H-1) ((m:ℤ)+z) t := by
    obtain ⟨i,k,hik,hi,hk,hl,hr,hs⟩ := e.step
    rw [he,lowIn,below_step hik (hi.trans hk.symm) (hl.trans (by rw [hi])) (hr.trans
      (by rw [hk])) hs,hi,sub_add_cancel,if_neg (show ¬(z = z-1 ∧ _) by omega)]
    split_ifs <;> omega
  rw [hf.exactIn h,capLeft] at hp
  unfold Lin layerM
  rw [sub_add_cancel,leftM]; omega

/-- For an even right threshold 2u, active exceptions can start at an
ordinary mark or at the extreme returned cut of a missing layer. -/
def EdgeFault (R : Run (2*m+1)) (u h : ℕ) : Prop :=
  Mark R h (2*u) ∨
    (R.Missing ((m:ℤ)-h-1) ∧ R.layerM h (2*(m:ℤ)-h) (2*u) = (h:ℤ)+2)

/-- The edge is before or at a possible ordinary right mark. -/
structure Edge (m u h : ℕ) : Prop where
  height : h < m
  active : (m:ℤ)-h-1 < u
  proper : u < m

namespace Edge

theorem inner (a : Edge m u h) : Internal m h (2*(m:ℤ)-h) := by
  have := a.height; unfold Internal; omega

theorem band (a : Edge m u h) : |2*(m:ℤ)-h-↑(2*u)| ≤ (h:ℤ) := by
  have := a.proper; have := a.active; rw [abs_le]; omega

theorem edge_step (a : Edge m u h) (e : h+1 < m)
    (prev : R.layerM ((h:ℤ)+1) (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)+1) :
    R.layerM h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ)+2 ∧
    (¬ R.EdgeFault u h → R.layerM h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ)) ∧
    (R.pivot h = 2*(m:ℤ)-h-1 →
      R.layerM h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)+1) := by
  have hu := a.proper
  have hj := a.active
  have ht : 2*u ≤ 2*m+1 := by omega
  have hv := R.geometry.valid h a.height
  have parity : R.layerM h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ)+1 →
      R.layerM h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ) := by unfold layerM; omega
  have parity' : R.layerM h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)+2 →
      R.layerM h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)+1 := by unfold layerM; omega
  by_cases hc : R.pivot h = 2*(m:ℤ)-h-1
  · have g := R.geometry.turn h a.height
    rw [hc,show 2*(m:ℤ)-h-1-m = m-h-1 by omega] at g
    have ha : Internal m h (2*(m:ℤ)-h-1) := by unfold Internal; omega
    have hl : Reg R.reflect h :=
      (R.geometry.ports h a.height).reg_left (by omega)
    have hh := hl.left_bound (t:=2*u) (by omega) (by omega) ht
    have hnl : ¬ Mark R.reflect h (2*m+1-2*u) := by rintro ⟨v,hv,_⟩; omega
    have hleft := hh.2 hnl
    rw [abs_eq_max_neg] at hleft
    have hC : Lin R h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)-1 := by unfold Lin; omega
    have hD : Lin R h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ) := by unfold Lin; omega
    have hband : |2*(m:ℤ)-h-1-↑(2*u)| ≤ (h:ℤ) := by rw [abs_le]; omega
    rcases g.cases with p|⟨_,_,b⟩|⟨_,he,_⟩
    · have hu' := p.left_cap (by omega) (2*u)
      rw [add_sub_cancel_right,show (m:ℤ)+(m-h-1) = 2*(m:ℤ)-h-1 by omega] at hu'
      have hq : R.layerM h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ)+1 := by omega
      have gap := p.gap (2*u)
      rw [add_sub_cancel_right,show (m:ℤ)+(m-h-1) = 2*(m:ℤ)-h-1 by omega,
        sub_add_cancel] at gap
      have hd := abs_le.mp gap.le
      refine ⟨by omega,?_,fun _ => hq⟩
      intro hn
      have hnr : ¬ Mark R h (2*u) := fun hh => hn (.inl hh)
      have hr := p.1.reg_right (fun _ => p.shape.2)
      rw [add_sub_cancel_right] at hr
      have hr' := (hr.bound (by omega) (by omega) ht).2 hnr
      rw [abs_eq_max_neg] at hr'
      have hcr : Rin R h (2*(m:ℤ)-h-1) (2*u) ≤ (h:ℤ) := by unfold Rin; omega
      have hdr : Rin R h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ)+1 := by unfold Rin; omega
      have perf := p.one_perfect.imp exactPeak_of_formula exactPeak_of_formula
      rw [add_sub_cancel_right,show (m:ℤ)+(m-h-1) = 2*(m:ℤ)-h-1 by omega,
        sub_add_cancel] at perf
      apply parity
      rcases perf with hl|hr
      · have eq := hl (2*u) (by omega) (by omega)
        split_ifs at eq <;> omega
      · have eq := hr (2*u) (by omega) (by omega)
        rw [if_neg (by omega)] at eq; omega
    · have hs := b.soft (by omega) (by omega)
      have ha' := b.left_formula (by omega) (by omega) ht
      have hb' := b.right_formula (by omega) (by omega) ht
      rw [show (m:ℤ)-(m-h-1)-1=h by omega,show (m:ℤ)+(m-h-1) = 2*(m:ℤ)-h-1 by omega]
        at hs ha' hb'
      rw [sub_add_cancel] at hb'
      have aa := hs.left (2*u) (by omega) (by omega) hband
      have bb := hs.right (2*u) (by omega) (by omega) (by rw [sub_add_cancel]; exact a.band)
      refine ⟨by omega,?_,fun _ => parity' (by omega)⟩
      intro hn
      have hne : R.layerM h (2*(m:ℤ)-h) (2*u) ≠ (h:ℤ)+2 := fun h => hn (.inr ⟨b,h⟩)
      exact parity (by omega)
    · omega
  · have hr : Reg R h := (R.geometry.ports h a.height).reg_right (by omega)
    have hd := hr.right_limit a.inner ht (le_trans a.band (by omega))
    have eq := R.geometry.right_eq a.inner (by omega) ht
    refine ⟨by omega,?_,fun h => False.elim (hc h)⟩
    intro hn
    have hh := hd.2 (.inr (fun he => hn (.inl he)))
    exact parity (by omega)

theorem previous_bound (a : Edge m u h)
    (first : R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u) ≤ (m:ℤ)-1)
    (early : ∀ j : ℕ, h ≤ j → j+1 < m → ¬ R.EdgeFault u j) :
    R.layerM h (2*(m:ℤ)-h) (2*u) ≤ (h:ℤ) := by
  have hbase : h ≤ m-1 := by have := a.height; omega
  induction hbase using Nat.decreasingInduction with
  | self =>
    rw [show 2*(m:ℤ)-↑(m-1:ℕ)=m+1 by have := a.height; omega]
    omega
  | of_succ h hn ih =>
    have apr : Edge m u (h+1) := ⟨by omega,by have := a.active; omega,a.proper⟩
    have hp := ih apr (fun j hj => early j (by omega))
    rw [Nat.cast_succ,show 2*(m:ℤ)-(h+1)=2*(m:ℤ)-h-1 by omega] at hp
    exact (a.edge_step (by omega) hp).2.1 (early h le_rfl (by omega))

theorem ticket (a : Edge m u h) (e : h+1 < m)
    (first : R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u) ≤ (m:ℤ)-1)
    (early : ∀ j : ℕ, h < j → j+1 < m → ¬ R.EdgeFault u j)
    (he : finish R.pivot h (2*(m:ℤ)-h) ≠ ↑(2*u)) :
    Ticket R R.pivot (2*u) h (2*(m:ℤ)-h) := by
  have apr : Edge m u (h+1) := ⟨by omega,by have := a.active;omega,a.proper⟩
  have hp := apr.previous_bound first (fun j hj => early j hj)
  rw [Nat.cast_succ,show 2*(m:ℤ)-(h+1)=2*(m:ℤ)-h-1 by omega] at hp
  have hs := a.edge_step e hp
  refine ⟨a.inner,he,?_⟩
  intro hc i hi _ _
  have hv := R.geometry.valid h a.height
  unfold Fresh at hc hi
  have hslot : R.pivot h = 2*(m:ℤ)-h-1 := by omega
  have hleft := hs.2.2 hslot
  rcases hi with hi|hi
  · rw [hi,hslot]; omega
  · rw [hi,hslot,sub_add_cancel]
    exact ⟨hs.1,fun hh => False.elim (he hh)⟩

end Edge

/-- Highest output level (earliest physical radius) at which an ordinary
right mark or its missing-edge precursor is seen. -/
structure FirstEdge (R : Run (2*m+1)) (u h : ℕ) : Prop where
  edge : Edge m u h
  interior : h+1 < m
  fault : R.EdgeFault u h
  earliest : ∀ j : ℕ, h < j → j+1 < m → ¬ R.EdgeFault u j

theorem firstEdge_exists (mark : R.RightMark u j) (hj : 0 < j) :
    ∃ h, R.FirstEdge u h := by
  classical
  let D := (Finset.range m).filter fun k => k+1 < m ∧ R.EdgeFault u k
  let k := ((m:ℤ)-j-1).toNat
  have hb := mark.bound
  have hv : (k:ℤ) = (m:ℤ)-j-1 := by unfold k; omega
  have hk : k ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,
    .inl ⟨u,rfl,by rwa [show (m:ℤ)-k-1=j by omega]⟩⟩
  obtain ⟨b,hb',he⟩ := Finset.exists_max_image D id ⟨k,hk⟩
  have hkb : k ≤ b := he k hk
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hb'
  have hu := mark.active
  refine ⟨b,⟨by omega,by omega,mark.lt⟩,h1,h2,?_⟩
  intro y hy hy' hy''
  have hby : y ≤ b := he y (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hy',hy''⟩)
  omega

theorem FirstEdge.le_mark (a : R.FirstEdge u h) (mark : R.RightMark u z)
    (hz : 0 < z) : (m:ℤ)-h-1 ≤ z := by
  by_contra! hc
  let k := ((m:ℤ)-z-1).toNat
  have hb := mark.bound
  have hv : (k:ℤ) = (m:ℤ)-z-1 := by unfold k; omega
  exact a.earliest k (by omega) (by omega) (.inl ⟨u,rfl,by rwa [show (m:ℤ)-k-1=z by omega]⟩)
/-- If the returned edge is already active at an even threshold, no smaller
threshold can be an active diagonal witness at either of its two ports. -/
theorem Missing.no_earlier_port (b : R.Missing z) (hz : 1 ≤ z)
    (mark : R.RightMark u j) (hj : z < j)
    (act : R.layerM ((m:ℤ)-z-1) ((m:ℤ)+z+1) (2*u) = (m:ℤ)-z-1+2)
    {i : ℤ} {t : ℕ} (ht : 1 ≤ t) (ht' : t < 2*u) (hi : i = (m:ℤ)+z ∨ i = m+z+1)
    (hb : |i-t| ≤ (m:ℤ)-z-1) :
    R.layerM ((m:ℤ)-z-1) i t < (m:ℤ)-z-1+2 := by
  have hm : z+1 < (m:ℤ) := by have := mark.bound; omega
  have hu := mark.lt
  have ha := mark.active
  have ht'' : t ≤ 2*m := by omega
  have hba : |(m:ℤ)+z+1-↑(2*u)| ≤ (m:ℤ)-z-1 := by rw [abs_le]; omega
  have hf := b.soft (by omega) hm
  rw [b.right_formula (by omega) (by omega) (by omega)] at act
  rcases hi with rfl|rfl
  · rw [b.left_formula (by omega) (by omega) (by omega)]
    have he := b.reg_left (by omega) (by omega)
    have ha' := he.left_limit (i:=(m:ℤ)+z) (by unfold Internal; omega)
      (show t ≤ 2*m+1 by omega) (le_trans hb (by omega))
    have hsmall := ha'.2 (.inl (by omega))
    have hb' := hf.left t ht ht'' hb
    have hne : R.missA z t ≠ (m:ℤ)-z-1+2 :=
      fun heq => (not_le.mpr ht') (hf.anti t (2*u) ht ht'' (by omega) (by omega)
        hb hba heq act)
    omega
  · rw [b.right_formula (by omega) (by omega) (by omega)]
    have hs := b.soft_B (by omega) hm hb
    by_contra! hh
    obtain ⟨hp,hz',hact⟩ := hs.2 (by omega)
    have hact' := b.D_later (by omega) hz' (by rwa [show 2*(t/2) = t by omega]) mark hj
    omega

theorem FirstEdge.missing_lt (a : R.FirstEdge u h) (b : R.Missing ((m:ℤ)-h-1))
    (mark : R.RightMark u z) (hz : 0 < z) : (m:ℤ)-h-1 < z := by
  have hle := a.le_mark mark hz
  by_contra! he
  have hv := b.value
  rw [le_antisymm hle he,mark.value] at hv
  unfold height at hv
  rw [abs_of_nonneg hz.le,abs_of_nonneg (by omega : 0 ≤ z+1)] at hv
  have := mark.bound; omega

theorem FirstEdge.missing_diagonal (a : R.FirstEdge u h) (b : R.Missing ((m:ℤ)-h-1))
    (mark : R.RightMark u z) (hz : 0 < z)
    (act : R.layerM h (2*(m:ℤ)-h) (2*u) = (h:ℤ)+2)
    (hend : finish R.pivot h (2*(m:ℤ)-h) ≤ ↑(2*u))
    (corr : (R.sort (2*u)).layerM h (2*(m:ℤ)-h) (2*u) ≤ h) :
    ∀ i, Fresh R.pivot h i → ∀ t : ℕ, finish R.pivot h i = t →
      (R.sort (2*u)).layerM h i t < (h:ℤ)+2 := by
  let x := (m:ℤ)-h-1
  have hx : 1 ≤ x := by unfold x; have := a.interior; omega
  have he : x < z := a.missing_lt b mark hz
  have hm := mark.bound
  have hxt : (m:ℤ)-x-1 = h := by unfold x; omega
  have hxd : (m:ℤ)+x+1 = 2*m-h := by unfold x; omega
  have hp := (b.turning (by omega : 0 ≤ x) (by omega)).pivot_eq
  rw [show height m x = h+1 by unfold height; rw [abs_of_nonneg (by omega)]; omega,
    add_sub_cancel_right] at hp
  have ha : R.layerM ((m:ℤ)-x-1) ((m:ℤ)+x+1) (2*u) = (m:ℤ)-x-1+2 := by
    rwa [hxt,hxd]
  intro i hi t ht
  have hinner := fresh_inside R.geometry.valid a.edge.height hi
  have hh := trace_bounds hinner.2.1 hinner.2.2 ht
  unfold Fresh at hi
  have hi' : i = (m:ℤ)+x ∨ i = (m:ℤ)+x+1 := by omega
  by_cases hit : i = 2*(m:ℤ)-h ∧ t = 2*u
  · rw [hit.1,hit.2]; omega
  have htu : t < 2*u := by
    rcases hi' with hi'|hi'
    · have hgap := finish_mono R.pivot h (show i < 2*(m:ℤ)-h by omega)
      rw [ht] at hgap; omega
    · have hsame : i = 2*(m:ℤ)-h := by omega
      rw [←hsame,ht] at hend; omega
  have no := b.no_earlier_port hx mark he ha hh.1 htu hi' (by rw [hxt]; exact hh.2.2)
  rw [hxt] at no
  exact lt_of_le_of_lt (R.sort_layerM_le _ _ _ _) no

variable {v k : ℕ}

/-- A threshold and a later protected terminal descendant lie on opposite
sides of the two marked barriers. The geometric separation conflicts with
the lower bound for their physical birth radii. -/
theorem separated_short (hk : k ≤ h)
    (hr : Mark R h (2*u)) (hl : Mark R.reflect k (2*v))
    (her : finish R.pivot h (2*(m:ℤ)-h) ≤ ↑(2*u))
    (hel : finish R.reflect.pivot k (2*(m:ℤ)-k) ≤ ↑(2*v)) : False := by
  obtain ⟨u',eu,hr'⟩ := hr
  obtain ⟨v',ev,hl'⟩ := hl
  have he := hr'.lower_bound hl'
  have hx := hr'.nonneg
  have hd := finish_separation R.pivot hk (i:=(k:ℤ)+1) (j:=2*(m:ℤ)-h) (by omega)
  have hf := R.finish_reflect k ((k:ℤ)+1)
  rw [show 2*(m:ℤ)+1-(k+1) = 2*(m:ℤ)-k by omega] at hf
  omega

theorem separated (hr : Mark R h (2*u)) (hl : Mark R.reflect k (2*v))
    (her : finish R.pivot h (2*(m:ℤ)-h) ≤ ↑(2*u))
    (hel : finish R.reflect.pivot k (2*(m:ℤ)-k) ≤ ↑(2*v)) : False := by
  rcases le_total k h with e|e
  · exact separated_short e hr hl her hel
  · exact separated_short e hl (by rwa [reflect_reflect] : Mark R.reflect.reflect h (2*u))
      hel (by rwa [reflect_reflect])

end A282901.Run
end

/- Half -/
section
/-! Half-line dual estimates. The maximum over z ≥ 0 is unaffected by
an internal firing in one colour. At an injection at zero only the
z = 0 term needs a new bound. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m v w t : ℕ} {X : Finset (Fin N)} {p q : Config N} {k x : ℤ}

theorem half_init (X : Finset (Fin N)) (hk : 0 ≤ k) :
    F (some 0) (fun _ => 0) X k ≤ tri k := by
  obtain ⟨z,hz,e⟩ := attains (some 0) (fun _ => 0) X k
  change 0 ≤ z at hz
  simp only [score,U,zero_sub,max_eq_left (show -z ≤ 0 by omega),sum_const,nsmul_zero] at e
  have := peak_identity hk z
  have := parab_nonneg (z-k)
  omega


theorem half_next {i j : Fin N} (hij : i < j) (he : p i = p j)
    (hi : q i = p i-1) (hj : q j = p j+1)
    (hs : ∀ k, k ≠ i → k ≠ j → q k = p k)
    (X : Finset (Fin N)) (k d : ℤ) (hd : 0 ≤ d)
    (pay : 0 < p i ∧ i ∉ X ∧ j ∈ X → 1 ≤ d) :
    F (some 0) q X k ≤ max (U q X 0) (F (some 0) p X k + d) := by
  by_cases both : 0 < p i ∧ i ∈ X ∧ j ∈ X
  · have hsub : SubsetFire X (Set.Ioi (0:ℤ)) p q :=
      ⟨i,both.2.1,j,both.2.2,hij,both.1,he,hi,hj,hs⟩
    rw [F_subset hsub (by intro y hy;change 0 < y at hy;change 0 ≤ y-1;omega)]
    omega
  obtain ⟨z,hz,e⟩ := attains (some 0) q X k
  have h := score_le p X k hz
  change 0 ≤ z at hz
  by_cases hz' : z = 0
  · subst z
    rw [score,show parab 0=0 by decide,mul_zero,add_zero,sub_zero] at e
    omega
  have hu := sum_change hij hs X (fun y => max 0 (y-z))
  simp only [hi,hj,←he] at hu
  have udec : U q X z ≤ U p X z + d := by
    unfold U
    by_cases jX : j ∈ X
    · by_cases pos : 0 < p i
      · have ni : i ∉ X := fun h => both ⟨pos,h,jX⟩
        have := pay ⟨pos,ni,jX⟩
        rw [if_pos jX,if_neg ni] at hu
        omega
      split_ifs at hu <;> omega
    rw [if_neg jX] at hu
    split_ifs at hu <;> omega
  unfold score at e h
  omega

theorem half_low_next (hf : Fires p q) (t : ℕ) (k : ℤ) :
    F (some 0) q (low _ t) k ≤ max (U q (low _ t) 0) (F (some 0) p (low _ t) k) := by
  obtain ⟨i,j,hij,he,hi,hj,hs⟩ := hf
  have a := half_next hij he hi hj hs (low _ t) k 0 le_rfl (by
    simp only [mem_low];omega)
  rwa [add_zero] at a

theorem half_high (hp : Reach p) (hw : g w p ≤ 1) (hk : 0 ≤ k) :
    F (some 0) p (univ \ low _ (2*w)) k ≤
      max (U p (univ \ low _ (2*w)) 0) (tri k + g w p) := by
  induction hp with
  | refl =>
    have h : Reach (N:=N) (fun _ => 0) := .refl
    have h' := half_init (univ \ low N (2*w)) hk
    have := g_nonneg h w
    omega
  | @tail p q ht hf ih =>
    have h1 := g_mono ht hf w
    have h2 := ih (h1.trans hw)
    let H := univ \ low N (2*w)
    obtain ⟨i,j,hij,he,hi,hj,rest⟩ := hf
    let d : ℤ := if 0 < p i ∧ i.val < 2*w ∧ 2*w ≤ j.val then 1 else 0
    have a : 0 ≤ d := by unfold d;split <;> omega
    have b : g w p + d ≤ g w q := by
      unfold d
      split
      · next h =>
          have pay := g_pay ht hij he hi hj rest (mem_low.mpr h.2.1)
            (by rw [mem_low];omega) (by omega)
          omega
      omega
    have c : U p H 0 + d ≤ U q H 0 := by
      have h := sum_change hij rest H (fun z => max 0 (z-0))
      simp only [hi,hj,←he,H,mem_sdiff,mem_univ,true_and,mem_low] at h
      unfold d U H
      split_ifs at h ⊢ <;> omega
    have le := half_next hij he hi hj rest H k d a (by
      simp only [H,d,mem_sdiff,mem_univ,true_and,mem_low]
      split <;> omega)
    unfold H at le c
    omega

theorem half_mass (hp : Reach p) (hw : g w p ≤ 1) {a : ℤ}
    (ha : 0 ≤ a) (many : tail p (univ \ low _ (2*w)) 0 = a) :
    U p (univ \ low _ (2*w)) 0 ≤ tri a + a + g w p := by
  have h := half_high hp hw (show 0 ≤ a+1 by omega)
  rw [tri_succ ha] at h
  have e := score_le (d:=some 0) p (univ \ low _ (2*w)) (a+1)
    (z:=1) (show 0 ≤ (1:ℤ) by omega)
  rw [score,show parab 1 = 0 by decide,sub_zero,mul_one] at e
  have a0 := U_step p (univ \ low _ (2*w)) 0
  rw [zero_add,many] at a0
  omega

theorem g_deficit (hp : Reach p) (w : ℕ) :
    g w p ≤ tri w - U p (low _ (2*w)) 0 := by
  have e := score_le (d:=none) p (low _ (2*w)) (w-1) (z:=0) trivial
  rw [score,show parab 0=0 by decide,sub_zero,mul_zero,add_zero] at e
  unfold g hole
  rw [F_low hp le_rfl]
  omega

theorem half_peak {X : Finset (Fin N)} {i : Fin N} (hi : i ∈ X) (hx : p i = v)
    (hv : 0 < v) : tri ((v:ℤ)-1) < F (some 0) p X (v-1) := by
  have hv' : 0 ≤ (v:ℤ)-1 := by omega
  have h := score_le (d:=some 0) p X (v-1) (z:=v-1) hv'
  have u : max 0 (p i-((v:ℤ)-1)) ≤ U p X (v-1) :=
    single_le_sum (f:= fun j => max 0 (p j-((v:ℤ)-1))) (fun _ _ => le_max_left ..) hi
  have e := peak_identity hv' ((v:ℤ)-1)
  rw [sub_self,show parab 0 = 0 by decide] at e
  unfold score at h
  omega

theorem Run.half_root (R : Run N) {j : ℕ} (hj : j ≤ R.T) (t : ℕ) (hk : 0 ≤ k)
    (pos : tri k < F (some 0) (R.p j) (low _ t) k) :
    ∃ i ≤ j, tri k < U (R.p i) (low _ t) 0 := by
  induction j with
  | zero =>
    rw [R.start] at pos
    exact False.elim (not_lt_of_ge (half_init _ hk) pos)
  | succ j ih =>
    have hh := half_low_next (R.move j hj).fires t k
    by_cases h : tri k < U (R.p (j+1)) (low _ t) 0
    · exact ⟨_,le_rfl,h⟩
    obtain ⟨i,hi,e⟩ := ih (by omega) (by omega)
    exact ⟨i,by omega,e⟩

theorem OldRight.half_le {p q : Config (2*m+1)} (h : Relation.ReflTransGen (OldRight 0) p q)
    (t : ℕ) (k : ℤ) : F (some 0) q (low _ t) k ≤ F (some 0) p (low _ t) k := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ hs ih =>
    have a0 := score_le (d:=some 0) a (low _ t) k (z:=0) (le_refl 0)
    rw [score,show parab 0=0 by decide,sub_zero,mul_zero,add_zero] at a0
    have := OldRight.U_mono (Relation.ReflTransGen.single hs) t
    have := half_low_next hs.fires t k
    omega

namespace Run
variable {R : Run (2*m+1)} {y : ℤ}

theorem Missing.early_left_peak (h : R.Missing 0) (hm : 1 < m)
    (mark : R.reflect.RightMark v y) :
    ∃ k ≤ R.enter 0, tri ((v:ℤ)-1) < V (R.p k) (high _ (2*v)) 0 := by
  obtain ⟨q,hq,ho,hs,i,hi,e⟩ := h.left_realize hm mark
  have hv : 0 < v := by have := mark.active;have := mark.nonneg;omega
  have peak := lt_of_lt_of_le (half_peak hi e hv) (OldRight.half_le ho _ _)
  obtain ⟨k,hk,hp⟩ := R.reflect.half_root (j:=R.enter 0) h.entry.1.le (2*v)
    (show 0 ≤ (v:ℤ)-1 by omega) peak
  rw [reflect_p,U_mirror] at hp
  exact ⟨k,hk,hp⟩

theorem Missing.joint_peak (h : R.Missing 0) (hm : 1 < m)
    (mark : R.reflect.RightMark v y) (hw : w < m) (hoverlap : m < w+v)
    (sat : tri (w:ℤ) - 1 ≤ U (R.p (R.enter 0)) (low _ (2*w)) 0) :
    (w:ℤ) ≤ ((m:ℤ)-w) * ((m:ℤ)-v) := by
  let c : Cross m := ⟨w,v,hw,mark.lt,hoverlap⟩
  obtain ⟨k,hk,peak⟩ := h.early_left_peak hm mark
  have pre (i : ℕ) (hi : i ≤ R.enter 0) :
      fired (R.p i) 0 ≤ tri ((m:ℤ)-1)+0 := by
    have e := R.antitone hi h.entry.1.le 0
    rw [h.entry.2.2,hzero,remF,target_eq,abs_zero,sub_zero] at e
    rw [tri_sub (by omega : 0 ≤ (m:ℤ))]
    omega
  have bound := c.center_bound R h.entry.1.le (hk.trans h.entry.1.le)
    (pre _ le_rfl) (pre k hk)
  simp only [Cross.DP,Cross.DQ,Cross.a,Cross.b,Cross.P,Cross.Q,Dpos,c,sub_zero,add_zero] at bound
  rw [Nat.cast_sub hw.le,Nat.cast_sub mark.lt.le,tri_sub (by omega : 0 ≤ (w:ℤ))] at bound
  omega

end Run
end A282901
end

/- FirstHigh -/
section
/-! The double-high obstruction in the first missing layer. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m w v t : ℕ} {p : Config (2*m+1)}

theorem return_total (hm : 1 < m) (h : remF m p 0 = height m 1) :
    U p univ 0 = tri ((m:ℤ)-1)+1 := by
  rw [remF,target_eq,abs_zero,sub_zero,hone (by omega),fired] at h
  simp only [neg_zero,max_self,mul_zero,sub_zero] at h
  rw [tri_sub (by omega : 0 ≤ (m:ℤ))]
  omega

theorem return_high_count (hm : 1 < m) (h : remF m p 0 = height m 1)
    (h' : remF m p 1 = height m 1) (act : tail p (low _ (2*w)) 0 = (w:ℤ)) :
    tail p (univ \ low _ (2*w)) 0 = (m:ℤ)-w := by
  have e : tail p (univ \ low _ (2*w)) 0 + tail p (low _ (2*w)) 0 = tail p univ 0 := by
    unfold tail
    rw [natCast_card_filter,natCast_card_filter,natCast_card_filter,sum_sdiff (subset_univ _)]
  have h1 := tail_below p univ 0
  change tail p univ 0 + leftCount p 0 = _ at h1
  rw [leftCount_remF _ (by rw [abs_zero];omega),h,zero_add,h',card_univ,Fintype.card_fin] at h1
  omega

theorem high_mass_drop {a : Config N} {X : Finset (Fin N)} (hw : 1 ≤ w)
    (hit : ∃ i ∈ X, a i = 2) :
    U a X 0 ≤ U a univ (w+1) + tail a X 0 * (w+1) - (w-1 : ℤ) := by
  have sub : U a X (w+1) ≤ U a univ (w+1) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left ..)
  let f := fun i => max 0 (a i - ((w:ℤ)+1)) +
      (if 0 < a i then (1:ℤ) else 0) * (w+1) - max 0 (a i-0)
  have nn (i) (_hi : i ∈ X) : 0 ≤ f i := by
    unfold f; split <;> simp only [one_mul,zero_mul] <;> omega
  obtain ⟨i,hi,he⟩ := hit
  have h := single_le_sum (f:=f) nn hi
  have here : f i = (w:ℤ)-1 := by
    unfold f
    rw [he,if_pos (by omega),one_mul]
    omega
  rw [here] at h
  have eq : ∑ j ∈ X, f j = U a X (w+1) + tail a X 0 * (w+1) - U a X 0 := by
    unfold f U tail
    rw [sum_sub_distrib,sum_add_distrib,natCast_card_filter,sum_mul]
  omega

theorem high_delta (hp : Reach p) (hm : 1 < m) (hw : 1 ≤ w) (hw' : w < m)
    (h : remF m p 0 = height m 1) (h' : remF m p 1 = height m 1)
    (act : tail p (low _ (2*w)) 0 = (w:ℤ))
    (hit : ∃ i ∈ (univ \ low _ (2*w)), p i = 2) :
    tri (w:ℤ)-1 ≤ U p (low _ (2*w)) 0 := by
  have split : U p (univ \ low _ (2*w)) 0 + U p (low _ (2*w)) 0 = U p univ 0 :=
    sum_sdiff (subset_univ _)
  rw [return_total hm h] at split
  have less := high_mass_drop hw hit
  rw [return_high_count hm h h' act] at less
  have fresh := outer_fresh_right hp (show (0:ℤ) ≤ 1 by omega) h'.ge
    (show (1:ℤ) ≤ w+1 by omega)
  unfold remF fired target height at fresh
  rw [abs_of_nonneg (by omega : 0 ≤ (w:ℤ)+1),max_eq_right (by omega : 0 ≤ (m:ℤ)-(w+1)),
    max_eq_left (by omega : -((w:ℤ)+1) ≤ 0),mul_zero,sub_zero] at fresh
  nlinarith [twice_tri (show 0 ≤ (m:ℤ)-1 by omega),
    twice_tri (show 0 ≤ (m:ℤ)-(w+1) by omega),twice_tri (show 0 ≤ (w:ℤ) by omega)]

theorem high_product (hp : Reach p) (hm : 1 < m) (hw' : w < m)
    (h : remF m p 0 = height m 1) (h' : remF m p 1 = height m 1)
    (act : tail p (low _ (2*w)) 0 = (w:ℤ))
    (sat : tri (w:ℤ)-1 ≤ U p (low _ (2*w)) 0) :
    ((m:ℤ)-w-1)*w ≤ 2*((m:ℤ)-w)-1 := by
  have split : U p (univ \ low _ (2*w)) 0 + U p (low _ (2*w)) 0 = U p univ 0 :=
    sum_sdiff (subset_univ _)
  rw [return_total hm h] at split
  have g0 := g_deficit hp w
  have hmass := half_mass hp (by omega : g w p ≤ 1) (by omega : 0 ≤ (m:ℤ)-w)
    (return_high_count hm h h' act)
  nlinarith [twice_tri (show 0 ≤ (m:ℤ)-1 by omega),
    twice_tri (show 0 ≤ (m:ℤ)-w by omega),twice_tri (show 0 ≤ (w:ℤ) by omega)]

theorem high_impossible {a b u : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : b+2 ≤ u)
    (prod : (a-1)*u ≤ 2*a-1) (bound : u ≤ a*b) : False := by
  have h2 : 2 ≤ a := by
    by_contra! h
    rw [show a=1 by omega,one_mul] at bound
    omega
  have a2 : a = 2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ u-3 by omega)]
  subst a
  omega

namespace Run
variable {R : Run (2*m+1)} {y : ℤ}

theorem Missing.D_double_high (h : R.Missing 0) (hm : 1 < m) (hw : 1 ≤ w)
    (act : tail (R.p (R.outlet 0+1)) (low _ (2*w)) 0 = (w:ℤ))
    (mark : R.reflect.RightMark v y) (d : m+2 ≤ w+v)
    (high : ∀ i, R.p (R.enter 0) i = 0 → 2*w ≤ i.val) : False := by
  have hp := R.reach h.entry.1.le
  have hq := R.reach h.back.1
  obtain ⟨a,b,ha,ha',hb,hb',change⟩ := h.charge
  have wh : w < m := by
    obtain ⟨i,j,hij,hi,hj,-⟩ := h.entry.step
    have := high i hi
    omega
  have active := change (2*w)
  rw [act,if_neg (not_lt.mpr (high a ha))] at active
  have before := boundary_even hp le_rfl (by omega) h.entry.2.2
    (by rw [h.value,hzero,zero_add,hone (by omega)];omega) w
  have bh : 2*w ≤ b.val := by split_ifs at active <;> omega
  have hit : ∃ i ∈ (univ \ low _ (2*w)), R.p (R.outlet 0+1) i = 2 := by
    obtain ⟨i,j,hij,hi,hj,hl,hr,rest⟩ := h.back.step
    have e : b = i := by
      by_contra no
      by_cases bj : b = j
      · subst b;omega
      rw [rest _ no bj] at hb';omega
    rw [e] at bh
    exact ⟨j,by simp [mem_low];omega,by omega⟩
  have sat := high_delta hq hm hw wh h.old_left h.old_right act hit
  have prod := high_product hq hm wh h.old_left h.old_right act sat
  have root : U (R.p (R.enter 0+1)) (low _ (2*w)) 0 ≤
      U (R.p (R.enter 0)) (low _ (2*w)) 0 := by
    by_contra! lt
    obtain ⟨_,_,_,i,hi,_,he⟩ := h.entry.step.rise lt
    exact not_lt_of_ge (high i he) (mem_low.mp hi)
  have earlier (k : ℕ) (hl : R.enter 0+1 ≤ k) (hr : k ≤ R.outlet 0+1) :
      U (R.p k) (low _ (2*w)) 0 ≤ U (R.p (R.enter 0)) (low _ (2*w)) 0 := by
    induction k,hl using Nat.le_induction with
    | base => exact root
    | succ k hk ih =>
      have ne := h.quiet k hk (by omega)
      have prev := ih (by omega)
      by_contra! gt
      exact ne ((R.move k (by have := h.back.1;omega)).rise (prev.trans_lt gt)).1
  have bound := h.joint_peak hm mark wh (by omega)
    (sat.trans (earlier _ (by have := h.first;omega) le_rfl))
  have := mark.lt
  exact high_impossible (by omega) (by omega) (by omega) prod bound

end Run
end A282901
end

/- FirstOpposite -/
section
/-! Replaying the central comparison and the positive steps while keeping
the opposite extremal chip in place. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {N m t v w a : ℕ} {x y : ℤ} {p q : Config (2*m+1)}

theorem Above.clock (h : Relation.ReflTransGen (Above x) p q)
    (hy : y ≤ x) : remF m q y = remF m p y := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨z,hz,hf⟩ := hs
    rw [hf.rem,if_neg (by omega),sub_zero,ih]

theorem occupied_except {b : Config N} (X : Finset (Fin N))
    {i : Fin N} (hi : i ∉ X) (he : b i = x) :
    tail b X (x-1) - tail b X x + 1 ≤ cnt b x := by
  have h1 := tail_below b X (x-1)
  have h2 := tail_below b X x
  have h3 := below_lap b X x
  have h4 : insert i (X.filter fun j => b j = x) ⊆ univ.filter fun j => b j = x := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_filter.mpr ⟨mem_univ _,he⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have h5 := card_le_card h4
  rw [card_insert_of_notMem (by simp [hi])] at h5
  unfold cnt;omega

theorem filled_with_exception (hp : Reach p) (hm : 1 < m)
    (hneg : remF m p (-1) = height m 1)
    (h0 : remF m p 0 = height m 1) (h1 : remF m p 1 = height m 1)
    (many : tail p (low _ (2*a+1)) (-1) = (a:ℤ)+1)
    {i : Fin (2*m+1)} (hi : i ∉ low _ (2*a+1)) (he : p i = 1) :
    U p (low _ (2*a+1)) (-1) = tri ((a:ℤ)+1) := by
  let X := low (2*m+1) (2*a+1)
  have zero : cnt p 0 = 1 := by
    rw [cnt_remF (m:=m),abs_zero,if_pos (by omega),zero_sub,zero_add,hneg,h0,h1];omega
  have loss := tail_drop p X (-1)
  rw [show (-1:ℤ)+1=0 by decide,zero] at loss
  change tail p X (-1) = _ at many
  obtain ⟨q,hq,ho,st⟩ := complete_right hp (show (0:ℤ) ≤ 1 by omega) h1
  have oq := OldRight.fixed ho he.le
  have eq : cnt q 1 = 2 := complete_right_double (by omega) (by omega) st (by
    rw [show (1:ℤ)-1=0 by decide,OldRight.eq_of_le ho (by omega),h0])
  have h2 := occupied_except X hi (oq.trans he)
  rw [eq,show (1:ℤ)-1=0 by decide] at h2
  have h3 := OldRight.above_zero ho (2*a+1)
  have many0 : (a:ℤ) ≤ tail p X 0 := by omega
  have many1 : (a:ℤ)-1 ≤ tail q X 1 := by
    change tail q X 0 = tail p X 0 at h3
    omega
  have fill := U_of_many_right q X (s:=a) (x:=1)
    (fun z hz => by rw [complete_right_count hq (by omega) (by omega) st hz]; split <;> omega)
    many1
  have cap := OldRight.U_mono ho (2*a+1)
  have h4 := U_step p X (-1)
  have h5 := U_step p X 0
  rw [show (-1:ℤ)+1=0 by decide,many] at h4
  rw [zero_add] at h5
  rw [tri_sub (by omega : 0 ≤ (a:ℤ))] at fill
  apply le_antisymm (odd_cap_neg_one hp a)
  rw [tri_succ (by omega : 0 ≤ (a:ℤ))]
  unfold X at *
  omega

theorem terminal_odd_tail (hm : 1 < m) (hw : w ≤ m)
    (h0 : remF m p 0 = height m 1) (h1 : remF m p 1 = height m 1)
    (act : tail p (low _ (2*w)) 0 = (w:ℤ)) :
    tail (mirror p) (low _ (2*(m-w)+1)) (-1) = ((m-w:ℕ):ℤ)+1 := by
  have a := mirror_tail p (show 2*w ≤ 2*m+1 by omega) (-1)
  rw [show -(-1:ℤ)-1=0 by decide,leftCount_remF _ (by rw [abs_zero];omega),zero_add,h0,h1,
    show 2*m+1-2*w=2*(m-w)+1 by omega] at a
  have b := tail_below p (low _ (2*w)) 0
  rw [Terminal.low_exact (by omega)] at b
  omega

namespace Run
variable {R : Run (2*m+1)}

theorem Missing.D_one_low (h : R.Missing 0) (hm : 1 < m) (hw : w ≤ m)
    (act : tail (R.p (R.outlet 0+1)) (low _ (2*w)) 0 = (w:ℤ))
    (mark : R.reflect.RightMark v y) (hoverlap : m < w+v)
    (notHigh : ¬ ∀ i, R.p (R.enter 0) i = 0 → 2*w ≤ i.val) : False := by
  have hp := R.reach h.entry.1.le
  obtain ⟨i,j,hij,hi,hj,l,r,rest⟩ := h.entry.step
  have hlow : i.val < 2*w := by
    have count : cnt (R.p (R.enter 0)) 0 = 2 :=
      (h.compare le_rfl (by omega) (z:=0) (by omega) le_rfl).2.2
    push Not at notHigh
    obtain ⟨k,hk,hk'⟩ := notHigh
    rcases (pair_iff count hij hi hj k).mp hk with rfl|rfl <;> omega
  obtain ⟨q,hq,ho,hs,k,hk,ek⟩ := h.left_realize hm mark
  have hv : 0 < (v:ℤ) := lt_of_le_of_lt mark.nonneg mark.active
  let b := mirror q
  have hb : Reach b := hq.mirror
  have fixed (z) (hz : 0 ≤ R.p (R.enter 0) z) : b z = R.p (R.enter 0) z := by
    have x := OldRight.fixed ho (i:=z.rev) (by simp [mirror,hz])
    simp only [b,mirror,x,Fin.rev_rev,neg_neg]
  have same : AgreeAbove 0 (R.p (R.enter 0)) b := by
    intro z
    by_cases hz : 0 ≤ R.p (R.enter 0) z
    · exact Or.inl (fixed z hz).symm
    have ht := (hs z.rev).mpr (by simp [mirror];omega)
    change _ = -q z.rev ∨ (_ ∧ -q z.rev ≤ 0)
    omega
  have ii : b i = 0 := (fixed _ hi.ge).trans hi
  have jj : b j = 0 := (fixed _ hj.ge).trans hj
  let c := stepPair b i j
  have ll : c i = 0-1 := by simp [c,stepPair,ii]
  have rr : c j = 0+1 := by simp [c,stepPair,jj,ne_of_gt hij]
  have rc : ∀ z, z ≠ i → z ≠ j → c z = b z :=
    fun z zi zj => by simp [c,stepPair,zi,zj]
  have hf : FiresAt b c 0 := ⟨_,_,hij,ii,jj,ll,rr,rc⟩
  have e : AgreeAbove 0 (R.p (R.enter 0+1)) c := by
    intro z
    by_cases zi : z=i
    · subst z; omega
    by_cases zj : z=j
    · subst z; omega
    rw [rest _ zi zj,rc _ zi zj];exact same z
  obtain ⟨d,hd,eq⟩ := R.project_above (i:=R.enter 0+1) (j:=R.outlet 0+1)
    (by have := h.first;omega) h.back.1 (fun z hz hz' => h.quiet z hz (by omega)) e
  have hrd : Reach d := Relation.ReflTransGen.trans
    (show Reach c from Relation.ReflTransGen.tail hb hf.fires) (Above.fires hd)
  have e0 := (eq.rem le_rfl).symm.trans h.old_left
  have e1 := (eq.rem (show (0:ℤ) ≤ 1 by omega)).symm.trans h.old_right
  have en : remF m d (-1) = height m 1 := by
    have fresh : remF m (mirror (R.p (R.enter 0))) 1 = height m 1 := by
      rw [remF_mirror hp,h.left_clock hm]
    rw [Above.clock hd (by omega),hf.rem,if_neg (by omega),sub_zero,remF_mirror hq,neg_neg]
    exact (OldRight.separates ho fresh).1
  have many := terminal_odd_tail hm hw e0 e1
    ((eq.tail _ le_rfl).symm.trans act)
  have di := (Above.fixed hd (show c i ≤ 0 by omega))
  have im : i.rev ∉ low _ (2*(m-w)+1) := by rw [mem_low,Fin.val_rev];omega
  have ie : mirror d i.rev = 1 := by simp [mirror,di,ll]
  have filled := filled_with_exception hrd.mirror hm
    (by rw [remF_mirror hrd,neg_neg,e1,zero_add]) (by rw [remF_mirror hrd,neg_zero,e0,zero_add])
    (by rw [remF_mirror hrd,en]) many im ie
  have bk : b k.rev = -(v:ℤ) := by simp [b,mirror,ek]
  have kc : c k.rev = -(v:ℤ) := by
    rw [rc _ (by rintro e';rw [e',ii] at bk;omega) (by rintro e';rw [e',jj] at bk;omega),bk]
  have ke : mirror d k = (v:ℤ) := by
    rw [mirror,Above.fixed hd (show c k.rev ≤ 0 by omega),kc,neg_neg]
  have less := same_side_odd (d:=v-(m-w)) hrd.mirror (by omega) (offset_saturated hrd.mirror filled)
    (show k ∈ low _ (2*(m-w+(v-(m-w)))) by rw [show m-w+(v-(m-w))=v by omega];exact hk)
  omega

end Run

theorem tail_gap {a : Config N} {i : Fin N} (hi : i.val+1=t)
    (h : tail a (low _ (t-1)) x < tail a (low _ t) x) : x < a i := by
  by_contra! hn
  have e : exterior a (t-1) x = exterior a t x := by
    ext j
    have no : j.val = i.val → ¬x < a j := by
      intro eq;rw [Fin.ext eq];omega
    simp only [mem_exterior];omega
  change (#(exterior a (t-1) x):ℤ) < (#(exterior a t x):ℤ) at h
  rw [e] at h;omega

theorem tail_flat {a : Config N} {i : Fin N} (hi : i.val=t)
    (h : tail a (low _ (t+1)) x ≤ tail a (low _ t) x) : a i ≤ x := by
  by_contra! gt
  have e : exterior a (t+1) x = insert i (exterior a t x) := by
    ext j
    have h1 : j.val = i.val → x < a j := by
      intro eq;rw [Fin.ext eq];omega
    simp only [mem_exterior,mem_insert,Fin.ext_iff];omega
  change (#(exterior a (t+1) x):ℤ) ≤ (#(exterior a t x):ℤ) at h
  rw [e,card_insert_of_notMem (by simp [hi])] at h
  omega

namespace Run
variable {R : Run (2*m+1)}

theorem Missing.D_labels (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (hw : x < w) (act : tail (R.p (R.outlet x+1)) (low _ (2*w)) x = (w:ℤ)-x) :
    (∀ i : Fin (2*m+1), i.val+1=2*w → x < R.p (R.outlet x+1) i) ∧
    (∀ i : Fin (2*m+1), i.val=2*w → R.p (R.outlet x+1) i ≤ x) := by
  constructor
  · intro i hi
    exact tail_gap hi (by have := h.return_bound hx hm (2*w-1);omega)
  · intro i hi
    exact tail_flat hi (by have := h.return_bound hx hm (2*w+1);omega)

theorem Missing.D_left (h : R.Missing 0) (hm : 1 < m) (hw : 1 ≤ w) (hw' : w ≤ m)
    (act : tail (R.p (R.outlet 0+1)) (low _ (2*w)) 0 = (w:ℤ))
    (mark : R.reflect.RightMark v y) : w+v ≤ m := by
  by_contra! hoverlap
  have d : m+2 ≤ w+v := by
    by_contra! small
    have hp := R.reach h.entry.1.le
    obtain ⟨i,hi,he⟩ := (h.left_eta hm mark).label hp.mirror
      (by have := mark.nonneg;have := mark.active;omega)
    have hi' : i.rev.val+1=2*w := by rw [Fin.val_rev];omega
    have hr := (h.D_labels le_rfl (by omega) (by omega : (0:ℤ) < w)
      (by rw [sub_zero];exact act)).1 i.rev hi'
    have neg : R.p (R.enter 0) i.rev < 0 := by unfold mirror at he;omega
    have persist (k) (hl : R.enter 0+1 ≤ k) (hu : k ≤ R.outlet 0+1) :
        R.p k i.rev ≤ 0 := by
      induction k,hl using Nat.le_induction with
      | base =>
        obtain ⟨a,b,_,ha,hb,_,_,rest⟩ := h.entry.step
        rw [rest _ (by rintro rfl;omega) (by rintro rfl;omega)];omega
      | succ k hk ih =>
        have prev := ih (by omega)
        have site := h.quiet k hk (by omega)
        obtain ⟨a,b,_,ha,hb,la,lb,rest⟩ := R.move k (by have := h.back.1;omega)
        by_cases e : i.rev=a
        · rw [←e] at la ha;omega
        by_cases e' : i.rev=b
        · rw [←e'] at lb hb;omega
        rw [rest _ e e'];omega
    exact not_lt_of_ge (persist _ (by have := h.first;omega) le_rfl) hr
  by_cases high : ∀ i, R.p (R.enter 0) i = 0 → 2*w ≤ i.val
  · exact h.D_double_high hm hw act mark d high
  exact h.D_one_low hm hw' act mark hoverlap high

end Run
end A282901
end

/- CenterSign -/
section
/-! The outermost label of a later ordinary mark is already positive
immediately after the first central firing. This rules out the borderline
overlap of a single chip without any simultaneous stabilization. -/
open OMA.S_oeis_a282901
namespace A282901.Run
variable {m u v : ℕ} {x y : ℤ} {R : Run (2*m+1)}

theorem RightMark.pos (h : R.RightMark u x) : 1 ≤ u := by
  have := h.active
  have := h.nonneg
  omega

theorem RightMark.center_before (h : R.RightMark u x)
    (reg : remF m (R.p (R.enter 0)) (0+1) = height m (0+1)) :
    ∃ i, i.val+1 = 2*u ∧ 0 < R.p (R.enter 0) i := by
  have hp := R.reach (R.entry_right le_rfl (by have := h.lt; omega : (0:ℤ) < m)).1.le
  exact (eta_earlier R.carrier_bound le_rfl h.nonneg h.active h.lt (Or.inr reg) h.eta).label hp h.pos

theorem RightMark.center_after (h : R.RightMark u x) :
    ∃ i, i.val+1 = 2*u ∧ 0 < R.p (R.enter 0+1) i := by
  have hm : 1 < m := by have := h.lt; have := h.pos; omega
  rcases R.enter_cases le_rfl (by omega : (0:ℤ)+1 < m) with reg|mis
  · obtain ⟨i,hi,he⟩ := h.center_before reg.value
    obtain ⟨a,b,_,ea,eb,_,_,rest⟩ := reg.entry.step
    exact ⟨i,hi,by rw [rest _ (by rintro rfl;omega) (by rintro rfl;omega)]; exact he⟩
  · exact (mis.pull_center hm h).label (R.reach mis.entry.1) h.pos

theorem RightMark.ne_single (h : R.RightMark u x) (left : R.reflect.RightMark v y) :
    u + v ≠ m + 1 := by
  have hm := h.lt
  obtain ⟨i,hi,he⟩ := h.center_after
  obtain ⟨j,hj,hf⟩ := left.center_after
  have ht := R.reflect_enter (x:=0) (by rw [abs_zero]; omega)
  rw [neg_zero] at ht
  rw [ht,reflect_p] at hf
  change 0 < -R.p (R.enter 0+1) j.rev at hf
  intro eq
  have e : j.rev = i := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [e] at hf
  omega

end A282901.Run
end

/- Ordinary -/
section
/-! The first firing has three chips. Express the two new cuts in terms
of tail counts at -1 and 0, both before and just after the firing. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {m u t : ℕ} {x : ℤ} {p : Config (2*m+1)}

theorem regular_mass (hp : Reach p) (hm : 0 < m)
    (e : remF m p 0 = height m 0) (e' : remF m p (0+1) = height m (0+1))
    (t : ℕ) {k : ℤ} (h : k ≤ tail p (low _ t) 0) :
    tri k ≤ U p (low _ t) 0 := by
  obtain ⟨q,hq,hpq,hs⟩ := complete_right hp le_rfl e
  have ha := (OldRight.tail_range hpq (low _ t)).2
  rw [hs _ (by omega),e'] at ha
  apply le_trans _ (OldRight.U_mono hpq t)
  have hu := U_of_many_right q (low _ t) (s:=k) (x:=0) (fun y hy => by
    rw [complete_right_count hq le_rfl (by omega) hs hy]; split <;> omega) (by omega)
  rwa [sub_zero] at hu

theorem regular_even (hp : Reach p) (hm : 0 < m)
    (e : remF m p 0 = height m 0) (e' : remF m p (0+1) = height m (0+1))
    (h : (u:ℤ) ≤ tail p (low _ (2*u)) 0) : tail p (low _ (2*u)) (-1) ≤ u := by
  have lo := regular_mass hp hm e e' _ h
  have hi := U_low_cap hp (2*u) (-1)
  rw [tailCap_neg (2*u) (by decide : 0 ≤ (1:ℤ)),mul_one,show 2*u/2=u by omega,
      tri_sub (by omega : 0 ≤ (u:ℤ))] at hi
  have d := U_step p (low _ (2*u)) (-1)
  rw [neg_add_cancel] at d
  omega

theorem regular_odd (hp : Reach p) (hm : 0 < m)
    (e : remF m p 0 = height m 0) (e' : remF m p (0+1) = height m (0+1))
    (h : (u:ℤ) ≤ tail p (low _ (2*u+1)) 0) :
    tail p (low _ (2*u+1)) (-1) ≤ (u:ℤ)+1 ∧
    ((u:ℤ)+1 ≤ tail p (low _ (2*u+1)) (-1) →
      U p (low _ (2*u+1)) (-1) = tri ((u:ℤ)+1)) := by
  have lo := regular_mass hp hm e e' _ h
  have hi := odd_cap_neg_one hp u
  have d := U_step p (low _ (2*u+1)) (-1)
  rw [neg_add_cancel] at d
  rw [tri_succ (by omega : 0 ≤ (u:ℤ))] at hi ⊢
  omega

namespace Run
variable {R : Run (2*m+1)}

structure Ordinary (R : Run (2*m+1)) : Prop where
  pos : 0 < m
  right : remF m (R.p (R.enter 0)) (0+1) = height m (0+1)
  left : remF m (R.p (R.enter 0)) (-1) = height m (0+1)

noncomputable def mid (R : Run (2*m+1)) := R.p (R.enter 0)
noncomputable def post (R : Run (2*m+1)) := R.p (R.enter 0+1)

theorem Ordinary.entry (h : R.Ordinary) : R.Event 0 (height m 0) (R.enter 0) :=
  R.entry_right le_rfl (by have := h.pos; omega)

theorem Ordinary.center (h : R.Ordinary) : remF m R.mid 0 = height m 0 := h.entry.2.2
theorem Ordinary.reach (h : R.Ordinary) : Reach R.mid := R.reach h.entry.1.le
theorem Ordinary.reflect (h : R.Ordinary) : R.reflect.Ordinary := by
  have hm := h.pos
  have ee := R.reflect_enter (x:=0) (by rw [abs_zero];omega)
  rw [neg_zero] at ee
  refine ⟨hm,?_,?_⟩
  · rw [ee,reflect_p,remF_mirror (R.reach h.entry.1.le),zero_add]
    exact h.left
  · rw [ee,reflect_p,remF_mirror (R.reach h.entry.1.le),neg_neg]
    exact h.right

theorem Ordinary.sort (h : R.Ordinary) (s : ℕ) : (R.sort s).Ordinary := by
  refine ⟨h.pos,?_,?_⟩
  · rw [sort_enter,sort_remF _ _ h.entry.1.le,h.right]
  · rw [sort_enter,sort_remF _ _ h.entry.1.le,h.left]

theorem Ordinary.out (h : R.Ordinary) :
    remF m R.post (-1) = (m:ℤ)-1 ∧ remF m R.post 0 = (m:ℤ)-1 ∧
    remF m R.post 1 = (m:ℤ)-1 := by
  have a := h.entry.after
  rw [hzero] at a
  unfold post
  refine ⟨?_,a,?_⟩
  · rw [h.entry.step.rem,if_neg (by decide),sub_zero,h.left,zero_add,hone h.pos]
  · rw [h.entry.step.rem,if_neg (by decide),sub_zero]
    simpa only [zero_add,hone h.pos] using h.right

theorem Ordinary.cuts (h : R.Ordinary) (ht : t ≤ 2*m+1) :
    R.layerM ↑(m-1:ℕ) m t = (m:ℤ)-t+2*tail R.post (low _ t) (-1) ∧
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) t = (m:ℤ)+1-t+2*tail R.post (low _ t) 0 := by
  have hm := h.pos
  rw [show (↑(m-1:ℕ):ℤ)=(m:ℤ)-1 by omega]
  have a := tail_below R.post (low _ t) (-1)
  have b := tail_below R.post (low _ t) 0
  rw [Terminal.low_exact ht] at a b
  unfold layerM
  rw [R.layerQ_at (x:=-1) (by unfold Internal; omega) h.entry.1 (by omega) h.out.1
      (by rw [neg_add_cancel];exact h.out.2.1),
    R.layerQ_at (x:=0) (by unfold Internal;omega) h.entry.1 (by omega) h.out.2.1
      (by rw [zero_add];exact h.out.2.2)]
  unfold post at a b ⊢
  simp only [Nat.succ_eq_add_one] at a b ⊢
  omega

theorem Ordinary.outputs (h : R.Ordinary) (t : ℕ) :
    tail R.post (low _ t) (-1) ≤ tail R.mid (low _ t) (-1) ∧
    tail R.post (low _ t) 0 ≤ tail R.mid (low _ t) 0 + 1 ∧
    tail R.post (low _ t) 0 ≤ tail R.post (low _ t) (-1) ∧
    tail R.post (low _ t) (-1) ≤ tail R.post (low _ t) 0 + 1 ∧
    (tail R.post (low _ t) (-1) < tail R.mid (low _ t) (-1) ∨
     tail R.post (low _ t) 0 = tail R.mid (low _ t) 0) := by
  have hp := h.pos
  have hc := cnt_inside R.post (x:=0) (by rw [abs_zero];omega)
  simp only [zero_sub,zero_add,h.out.1,h.out.2.1,h.out.2.2] at hc
  have ha := tail_drop R.post (low _ t) (-1)
  rw [neg_add_cancel] at ha
  have hb := tail_mono R.post (low _ t) (show (-1:ℤ) ≤ 0 by decide)
  have hf : FiresAt R.mid R.post 0 := h.entry.step
  obtain ⟨i,j,hij,hi,hj,hl,hr,hs⟩ := hf
  have a := tail_add_at_zero hij hi hj hl hr hs t
  have b := below_step hij (hi.trans hj.symm) (hl.trans (by rw [hi])) (hr.trans (by rw [hj]))
    hs (low _ t) (-1)
  simp only [hi,neg_add_cancel,true_and,mem_low,if_neg (by omega : ¬((0:ℤ) = -1 ∧ j.val < t))] at b
  have e1 := tail_below R.mid (low _ t) (-1)
  have e2 := tail_below R.post (low _ t) (-1)
  split_ifs at a b <;> omega

theorem Ordinary.y (h : R.Ordinary) (t : ℕ) :
    tail R.mid (low _ t) 0 ≤ (↑(t/2):ℤ) := by
  have e := boundary_regular h.reach le_rfl (by have := h.pos; omega : (0:ℤ) < m)
    h.center h.right t
  omega

theorem Ordinary.balance (h : R.Ordinary) (ht : t ≤ 2*m+1) :
    tail R.mid (low _ t) (-1) = tail R.reflect.mid (low _ (2*m+1-t)) 0 + t - m + 1 := by
  have hm := h.pos
  have ht' := R.reflect_enter (x:=0) (by rw [abs_zero]; omega)
  rw [neg_zero] at ht'
  have he : R.reflect.mid = mirror R.mid := by rw [mid,ht',reflect_p]; rfl
  have hc := leftCount_remF R.mid (x:=-1) (by rw [abs_le];omega)
  have hl : remF m R.mid (-1) = height m (0+1) := h.left
  rw [neg_add_cancel,h.center,hl,zero_add,hzero,hone hm] at hc
  have e := mirror_tail R.mid ht 0
  rw [neg_zero,zero_sub] at e
  have a := tail_below R.mid (low _ t) (-1)
  rw [Terminal.low_exact ht] at a
  rw [he]
  omega

theorem Ordinary.even_bound (h : R.Ordinary) (hw : u ≤ m) :
    R.layerM ↑(m-1:ℕ) m (2*u) ≤ (m:ℤ) ∧
      R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u) ≤ (m:ℤ)+1 := by
  have hv := h.balance (by omega : 2*u ≤ 2*m+1)
  have he := h.reflect.y (2*m+1-2*u)
  have out := h.outputs (2*u)
  have cuts := h.cuts (by omega : 2*u ≤ 2*m+1)
  by_cases hs : (u:ℤ) ≤ tail R.mid (low _ (2*u)) 0
  · have := regular_even h.reach h.pos h.center h.right hs
    omega
  · omega

theorem Ordinary.odd_bound (h : R.Ordinary) (hw : u ≤ m) :
    R.layerM ↑(m-1:ℕ) m (2*u+1) ≤ (m:ℤ)+1 ∧
      R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u+1) ≤ (m:ℤ) := by
  have hm := h.pos
  have ht : 2*u+1 ≤ 2*m+1 := by omega
  obtain ⟨a,b⟩ := h.reflect.even_bound (u:=m-u) (by omega)
  rw [show 2*(m-u)=2*m+1-(2*u+1) by omega] at a
  rw [show 2*(m-u)=2*m+1-(2*u+1) by omega] at b
  have e := R.layerM_reflect (i:=m) (H:=↑(m-1:ℕ)) (by unfold Internal; omega) ht
  have f := R.layerM_reflect (i:=(m:ℤ)+1) (H:=↑(m-1:ℕ)) (by unfold Internal; omega) ht
  rw [show 2*(m:ℤ)+1-m = (m:ℤ)+1 by omega] at e
  rw [show 2*(m:ℤ)+1-((m:ℤ)+1) = (m:ℤ) by omega] at f
  rw [f] at a
  rw [e] at b
  exact ⟨b,a⟩

end Run
end A282901
end

/- FirstCases -/
section
/-! Classification of the initial layer and cross-threshold exclusions. -/
namespace A282901.Run
open Holes Chain
variable {m u v h t : ℕ} {R : Run (2*m+1)} {x y : ℤ}

def NoFirst (R : Run (2*m+1)) : Prop :=
  ∀ i, (i=(m:ℤ) ∨ i=m+1) → ∀ t : ℕ, 1 ≤ t → t≤2*m → R.layerM ↑(m-1:ℕ) i t ≤ m

theorem NoFirst.reflect (a : R.NoFirst) (hm : 0 < m) : R.reflect.NoFirst := by
  intro i hi t ht ht'
  have h := a (2*(m:ℤ)+1-i) (by omega) (2*m+1-t) (by omega) (by omega)
  have e := R.layerM_reflect (H:=↑(m-1:ℕ)) (i:=2*(m:ℤ)+1-i)
    (by unfold Internal;omega) (by omega : 2*m+1-t ≤ 2*m+1)
  rw [Nat.sub_sub_self (by omega : t ≤ 2*m+1),show 2*(m:ℤ)+1-(2*m+1-i)=i by omega] at e
  exact e.trans_le h

theorem NoFirst.top (a : R.NoFirst) (hu : 1 ≤ u) (hm : u ≤ m) :
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u) ≤ (m:ℤ)-1 := by
  have h := a _ (Or.inr rfl) (2*u) (by omega) (by omega)
  unfold layerM at *; omega

theorem first_cases (R : Run (2*m+1)) (hm : 0 < m) :
    R.Ordinary ∨ R.Missing 0 ∨ R.reflect.Missing 0 := by
  have hg := R.pivot_turn (h:=(m:ℤ)-1) (by omega) (by omega)
  rw [sub_add_cancel,R.initial_pivot hm,sub_self] at hg
  rcases hg.cases with hp|⟨_,_,h⟩|⟨_,_,h⟩
  · have he : height m 0 = m := by simp [height]
    have he' : height m (0+1) = (m:ℤ)-1 := by
      unfold height; rw [abs_of_pos (by omega)]; omega
    refine Or.inl ⟨hm,?_,?_⟩
    · rw [enter,he,he']; exact hp.shape.2
    · rw [enter,he,he']; simpa using hp.shape.1
  · exact Or.inr (.inl h)
  · rw [neg_zero] at h; exact Or.inr (.inr h)

theorem Missing.initial (b : R.Missing 0) (hm : 1 < m) (ht : 1 ≤ t) (ht' : t ≤ 2*m) :
    R.layerM ↑(m-1:ℕ) m t ≤ (m:ℤ)+1 ∧
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) t ≤ (m:ℤ)+1 ∧
    (R.layerM ↑(m-1:ℕ) m t = (m:ℤ)+1 →
      Mark R.reflect ↑(m-1:ℕ) (2*m+1-t) ∨ R.missA 0 t = (m:ℤ)+1) ∧
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) t = R.missB 0 t := by
  have he := b.left_formula le_rfl (by omega) (by omega : t ≤ 2*m+1)
  have hd := b.right_formula le_rfl (by omega) (by omega : t ≤ 2*m+1)
  have ht1 := b.reg_left le_rfl (by omega)
  have hr := ht1.left_limit (i:=m) (by unfold Internal;omega) (by omega : t ≤ 2*m+1)
    (by rw [abs_le]; omega)
  have h1 := b.pre_bound le_rfl (by omega) t
  have h2 := b.return_bound le_rfl (by omega) t
  have hA : R.missA 0 t ≤ (m:ℤ)+1 := by unfold missA; split at h1 <;> omega
  have hB : R.missB 0 t ≤ (m:ℤ)+1 := by unfold missB; omega
  rw [show (↑(m-1:ℕ):ℤ) = (m:ℤ)-0-1 by omega]
  rw [add_zero] at he hd
  refine ⟨by omega,by omega,?_,hd⟩
  intro h
  by_cases hn : Mark R.reflect ((m:ℤ)-0-1) (2*m+1-t)
  · exact .inl hn
  have hl := hr.2 (.inr hn)
  exact .inr (by omega)

theorem Missing.limits (b : R.Missing 0) (hm : 1 < m) (ht : 1 ≤ t) (ht' : t ≤ 2*m)
    (act : R.missA 0 t = (m:ℤ)+1 ∨ R.missB 0 t = (m:ℤ)+1) :
    (∀ {u x}, R.RightMark u x → 2*u ≤ t) ∧
    (∀ {v y}, R.reflect.RightMark v y → t ≤ 2*m+1-2*v) := by
  rcases act with act|act
  · have he := b.pre_bound le_rfl (by omega) t
    unfold missA at act
    have hy : 2*(t/2)+1=t := by split at he <;> omega
    have h1 : tail (R.p (R.enter 0)) (low _ (2*(t/2)+1)) 0 = (↑(t/2):ℤ)+1 := by
      rw [hy]; omega
    constructor
    · intro u x h; have := b.C_right hm h1 h; omega
    · intro v y h; have := b.C_left hm h1 h; omega
  · have he := b.return_bound le_rfl (by omega) t
    unfold missB at act
    have hy : 2*(t/2)=t := by omega
    have h1 : tail (R.p (R.outlet 0+1)) (low _ (2*(t/2))) 0 = (↑(t/2):ℤ) := by rw [hy]; omega
    constructor
    · intro u x h; have := b.D_right hm (by omega) h1 h; omega
    · intro v y h; have := b.D_left hm (by omega) (by omega) h1 h; omega

theorem Missing.cross (b : R.Missing 0) (hr : R.RightMark u x)
    (hl : R.reflect.RightMark v y) (hc : m+1 < u+v) : R.NoFirst := by
  have hu := hr.lt
  have hv := hl.lt
  have hm : 1 < m := by omega
  have nmark : ∀ t, ¬ Mark R.reflect ↑(m-1:ℕ) t := by
    rintro t ⟨w,_,h⟩
    have h' := h.unique hl
    have e := h.lower_bound (by rwa [reflect_reflect] : R.reflect.reflect.RightMark u x)
    omega
  intro i hi t ht ht'
  obtain ⟨a,d,eqA,eqB⟩ := b.initial hm ht ht'
  by_contra! hn
  have e : R.missA 0 t = (m:ℤ)+1 ∨ R.missB 0 t = (m:ℤ)+1 := by
    rcases hi with rfl|rfl
    · exact .inl ((eqA (by omega)).resolve_left (nmark _))
    · exact .inr (by omega)
  have h := b.limits hm ht ht' e
  have h1 := h.1 hr
  have h2 := h.2 hl
  omega

end A282901.Run
end

/- EraseMissing -/
section
/-! Sorting the witness threshold eliminates the corresponding contribution
at either of the two new cuts of a missing layer. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run
open Holes Chain
variable {m t w : ℕ} {x : ℤ} {R : Run (2*m+1)}

theorem Missing.sorted (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ)) (t : ℕ) :
    (R.sort t).Missing x := by
  rcases (R.sort t).enter_cases hx hm with reg|mis
  · have he := reg.value
    rw [sort_enter,R.sort_remF t h.entry.1.le,h.value] at he
    unfold height at he
    rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+1 by omega)] at he
    omega
  exact mis

theorem Missing.D_sorted (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (hw : x < w) (hw' : w ≤ m) :
    (R.sort (2*w)).layerM ((m:ℤ)-x-1) ((m:ℤ)+x+1) (2*w) ≤ (m:ℤ)-x-1 := by
  let S := R.sort (2*w)
  have hs := h.sorted hx hm (2*w)
  rw [hs.right_formula hx (by omega) (by omega)]
  unfold missB
  have lim := hs.return_bound hx hm (2*w)
  by_contra! lt
  have act : tail (S.p (S.outlet x+1)) (low _ (2*w)) x = (w:ℤ)-x := by
    unfold S;omega
  obtain ⟨ha,hb⟩ := hs.D_labels hx hm hw act
  let a : Fin (2*m+1) := ⟨2*w-1,by omega⟩
  let b : Fin (2*m+1) := ⟨2*w,by omega⟩
  have ca : a.val+1=2*w := by change 2*w-1+1=2*w;omega
  have cb : b.val=2*w := rfl
  exact (not_lt_of_ge ((R.sort_p_le ca cb _).trans (hb b cb))) (ha a ca)

theorem Missing.D_sort (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (hw : x < w) (hw' : w < m)
    (_act : tail (R.p (R.outlet x+1)) (low _ (2*w)) x = (w:ℤ)-x) :
    (R.sort (2*w)).layerM ((m:ℤ)-x-1) ((m:ℤ)+x+1) (2*w) ≤ (m:ℤ)-x-1 :=
  h.D_sorted hx hm hw hw'.le

theorem Missing.C_sorted (h : R.Missing x) (hx : 0 ≤ x) (hm : x+1 < (m:ℤ))
    (hw : x < w) (hw' : w < m) :
    (R.sort (2*w+1)).layerM ((m:ℤ)-x-1) ((m:ℤ)+x) (2*w+1) ≤ (m:ℤ)-x-1 := by
  let S := R.sort (2*w+1)
  have hs := h.sorted hx hm (2*w+1)
  rw [hs.left_formula hx (by omega) (by omega)]
  apply max_le
  · have reg := hs.reg_left hx (by omega)
    have nem : ¬ Mark S.reflect ((m:ℤ)-x-1) (2*m+1-(2*w+1)) := by
      unfold S
      rw [sort_reflect_mark]
      simp
    have internal : Internal m ((m:ℤ)-x-1) ((m:ℤ)+x) := by unfold Internal;omega
    have ld := (reg.left_limit internal (by omega : 2*w+1 ≤ 2*m+1)
      (by rw [abs_le];omega)).2 (Or.inr nem)
    unfold Lin leftM at *
    omega
  · unfold missA
    by_contra! lt
    have pre := hs.pre_bound hx hm (2*w)
    have next := hs.pre_bound hx hm (2*w+1+1)
    rw [if_pos (by omega)] at pre next
    let a : Fin (2*m+1) := ⟨2*w,by omega⟩
    let b : Fin (2*m+1) := ⟨2*w+1,by omega⟩
    have ca : a.val+1=2*w+1 := rfl
    have cb : b.val=2*w+1 := rfl
    have ha := tail_gap (a:=S.p (S.enter x)) (x:=x) ca (by
      rw [Nat.add_sub_cancel];unfold S;omega)
    have hb := tail_flat (a:=S.p (S.enter x)) (x:=x) cb (by unfold S;omega)
    exact (not_lt_of_ge ((R.sort_p_le ca cb _).trans hb)) ha

theorem Missing.C_sort (h : R.Missing 0) (hm : 1 < m) (hw : 1 ≤ w) (hw' : w < m) :
    (R.sort (2*w+1)).layerM ((m:ℤ)-1) m (2*w+1) ≤ (m:ℤ)-1 := by
  simpa using h.C_sorted le_rfl (by omega) (by omega : (0:ℤ) < w) hw'

end A282901.Run
end

/- Width -/
section
/-! I.7 and II.2: the common descent of all protected thresholds.
The proof uses all available tickets simultaneously. At a protected
threshold only the closed visible side is bounded. No special assumption
is made about sites or colours away from the specified barrier. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Chain
variable {m t u b h : ℕ} {R : Run (2*m+1)} {P : Pivot} {i j : ℤ}

def Upper (R : Run (2*m+1)) (P : Pivot) (h : ℕ) : Prop :=
  ∀ {i : ℤ} {t : ℕ}, Internal m h i → 1 ≤ t → t ≤ 2*m → |i-t| ≤ (h:ℤ) →
    Visible R P h i t → R.layerM h i t ≤ (h:ℤ)+2

theorem Fresh.close (hi : Fresh P h i) (hj : Fresh P h j) (hd : |i-t| ≤ (h:ℤ)) :
    |j-t| ≤ (h:ℤ)+1 := by
  have := abs_le.mp hd
  unfold Fresh at hi hj
  rw [abs_le]; omega

theorem Launch.bound (ha : Launch R P h t) (hi : Fresh P h i) (hd : |i-t| ≤ (h:ℤ))
    (hv : Visible R P h i t) :
    R.layerM h i t ≤ (h:ℤ)+2 ∧ (finish P h i = t → R.layerM h i t ≠ (h:ℤ)+2) := by
  obtain ⟨c,hk,hc⟩ := ha
  exact hk.initial hc i hi hd (hv h c le_rfl hk)

namespace Geometry
variable (B : Geometry R P) (C : Cover R P)
include B C

theorem lin_strict (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m) (hv : Visible R P h i t)
    (hi : Fresh P h i) (hj : Fresh P h j) (hn : ¬Launch R P h t)
    (hd : |j-t| ≤ (h:ℤ)+1) (hl : Reg R.reflect h) :
    Lin R h j t ≤ (h:ℤ)+1 :=
  (hl.left_limit (fresh_inside B.valid hh hj) (by omega) hd).2
    (C.fresh_left hh ht hu hv hi hj hn)

theorem rin_strict (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m) (hv : Visible R P h i t)
    (hi : Fresh P h i) (hj : Fresh P h j) (hn : ¬Launch R P h t)
    (hd : |j-t| ≤ (h:ℤ)+1) (hr : Reg R h) :
    Rin R h j t ≤ (h:ℤ)+1 :=
  (hr.right_limit (fresh_inside B.valid hh hj) (by omega) hd).2
    (C.fresh_right hh ht hu hv hi hj hn)

theorem exact_bound (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m)
    (hv : Visible R P h i t) (hi : Fresh P h i) (hj : Fresh P h j)
    (hn : ¬Launch R P h t) (hd : |i-t| ≤ (h:ℤ))
    (hl : Reg R.reflect h) (hr : Reg R h) (hex : ExactPeak R h j)
    (prev : Upper R P (h+1)) : R.layerM h j t ≤ (h:ℤ)+1 := by
  have hjd := hi.close hj hd
  have a := B.lin_strict C hh ht hu hv hi hj hn hjd hl
  have b := B.rin_strict C hh ht hu hv hi hj hn hjd hr
  rw [hex t ht hu]
  split
  · next hi' =>
    have h' := prev (i:=j) (t:=t) (by unfold Internal; omega) ht hu
      (by simpa using hjd) (hv.fresh_up hi hj)
    rw [Nat.cast_add,Nat.cast_one] at h'
    omega
  · omega

theorem fresh_bound (hh : h < m) (ht : 1 ≤ t) (hu : t ≤ 2*m)
    (hv : Visible R P h i t) (hi : Fresh P h i) (hd : |i-t| ≤ (h:ℤ))
    (prev : Upper R P (h+1)) : R.layerM h i t ≤ (h:ℤ)+2 := by
  by_cases hn : Launch R P h t
  · exact (hn.bound hi hd hv).1
  have hs := B.ports h hh
  cases hs with
  | triple hl hr hx hadj =>
    have adj := abs_le.mp (hadj t ht hu)
    rcases hx with hx|hx
    · have a := B.exact_bound C hh ht hu hv hi (.inl rfl) hn hd hl hr hx prev
      rcases hi with rfl|rfl <;> omega
    · have a := B.exact_bound C hh ht hu hv hi (.inr rfl) hn hd hl hr hx prev
      rcases hi with rfl|rfl <;> omega
  | missingRight hl _ A D hAD e₁ e₂ =>
    rcases hi with rfl|rfl
    · have a := B.lin_strict C hh ht hu hv (.inl rfl) (.inl rfl) hn (by omega) hl
      have d := hAD.left t ht hu hd
      rw [e₁ t ht hu]; omega
    · rw [e₂ t ht hu]; exact hAD.right t ht hu hd
  | missingLeft hr _ A D hAD e₁ e₂ =>
    rcases hi with rfl|rfl
    · rw [e₁ t ht hu]; exact hAD.left t ht hu hd
    · have a := B.rin_strict C hh ht hu hv (.inr rfl) (.inr rfl) hn (by omega) hr
      have d := hAD.right t ht hu hd
      rw [e₂ t ht hu]; omega

theorem upper_step (hh : h < m) (prev : Upper R P (h+1)) : Upper R P h := by
  intro i t hi ht hu hd hv
  by_cases hl : i < P h
  · have ha := B.valid.left_input hi hl
    have h' := prev (i:=i+1) (t:=t) (by simpa using ha) ht hu
      (by rw [abs_le] at hd ⊢; omega) (hv.up (finish_left hl))
    rw [Nat.cast_add,Nat.cast_one] at h'
    have reg := (B.ports h hh).reg_left (by have := hi.2.1; omega)
    have a := (reg.left_limit (t:=t) hi (by omega) (by omega)).1
    rw [B.left_eq hi hl t]; omega
  by_cases hr : P h + 1 < i
  · have ha := B.valid.right_input hi hr
    have h' := prev (i:=i-1) (t:=t) (by simpa using ha) ht hu
      (by rw [abs_le] at hd ⊢; omega) (hv.up (finish_right hr))
    rw [Nat.cast_add,Nat.cast_one] at h'
    have reg := (B.ports h hh).reg_right (by have := hi.2.2; omega)
    have a := (reg.right_limit (t:=t) hi (by omega) (by omega)).1
    rw [B.right_eq hi hr (show t ≤ 2*m+1 by omega)]; omega
  exact B.fresh_bound C hh ht hu hv (by unfold Fresh; omega) hd prev

theorem upper (h : ℕ) : Upper R P h := by
  by_cases hh : h ≤ m
  · refine Nat.decreasingInduction' (P:=Upper R P)
      (fun k hk _ => B.upper_step C hk) hh ?_
    intro i t hi
    exact False.elim (lt_irrefl _ (internal_bound hi))
  · intro hi
    exact False.elim (hh (internal_bound hi).le)

theorem no_pair (hh : h < m) (he : finish P h (P h) = t)
    (he' : finish P h (P h+1) = u)
    (ht' : R.layerM h (P h) t = (h:ℤ)+2)
    (hu' : R.layerM h (P h+1) u = (h:ℤ)+2) : False := by
  have hii := fresh_inside B.valid hh (i:=P h) (.inl rfl)
  have hjj := fresh_inside B.valid hh (i:=P h+1) (.inr rfl)
  obtain ⟨ht,htm,hd⟩ := trace_bounds hii.2.1 hii.2.2 he
  obtain ⟨hu,hum,hd'⟩ := trace_bounds hjj.2.1 hjj.2.2 he'
  have hv : Visible R P h (P h) t := near_diag he
  have hv' : Visible R P h (P h+1) u := near_diag he'
  have hlt : t < u := by
    have ha := finish_mono P h (show P h < P h+1 by omega)
    rw [he,he'] at ha; omega
  have hn : ¬Launch R P h t := fun a => (a.bound (.inl rfl) hd hv).2 he ht'
  have hn' : ¬Launch R P h u := fun a => (a.bound (.inr rfl) hd' hv').2 he' hu'
  cases B.ports h hh with
  | triple hl hr hx _ =>
    rcases hx with hx|hx
    · have a := B.exact_bound C hh ht htm hv (.inl rfl) (.inl rfl) hn hd hl hr hx
        (B.upper C _)
      omega
    · have a := B.exact_bound C hh hu hum hv' (.inr rfl) (.inr rfl) hn' hd' hl hr hx
        (B.upper C _)
      omega
  | missingRight hl _ A D hAD e₁ e₂ =>
    have a := B.lin_strict C hh ht htm hv (.inl rfl) (.inl rfl) hn (by omega) hl
    rw [e₁ t ht htm] at ht'
    rw [e₂ u hu hum] at hu'
    exact hlt.not_ge (hAD.anti t u ht htm hu hum hd hd' (by omega) hu')
  | missingLeft hr _ A D hAD e₁ e₂ =>
    have a := B.rin_strict C hh hu hum hv' (.inr rfl) (.inr rfl) hn' (by omega) hr
    rw [e₁ t ht htm] at ht'
    rw [e₂ u hu hum] at hu'
    exact hlt.not_ge (hAD.anti t u ht htm hu hum hd hd' ht' (by omega))

theorem control : Control R P := by
  refine ⟨B.valid,?_,?_,?_,fun hh h₁ h₂ => B.no_pair C hh h₁ h₂⟩
  · intro h i t hi hx
    rcases hx with he | ⟨rfl,rfl⟩
    · obtain ⟨a,b,d⟩ := trace_bounds hi.2.1 hi.2.2 he
      exact B.upper C h hi a b d (near_diag he)
    · have hv := near_one (R:=R) (P:=P) (h:=1) (i:=t) (t:=t) (by simpa using finish_band P 1 t)
      exact B.upper C 1 hi (by unfold Internal at hi; omega) (by unfold Internal at hi; omega)
        (by simp) hv
  · intro h i t hi hj he
    have ha := B.valid.left_input hi hj
    have hc : 1 ≤ t ∧ t ≤ 2*m ∧ |i-t| ≤ (h:ℤ)+1 := by
      rcases he with hx | ⟨h1,h2⟩
      · obtain ⟨a,b,c⟩ := trace_bounds hi.2.1 hi.2.2 hx
        exact ⟨a,b,by omega⟩
      · unfold Internal at ha; rw [abs_le]; omega
    obtain ⟨ht,hu,hd⟩ := hc
    have reg := (B.ports h (internal_bound hi)).reg_left (by have := hi.2.1; omega)
    have a := (reg.left_limit hi (by omega) hd).2 (C.sweep_left hi ht hu he)
    rw [B.left_eq hi hj]; omega
  · intro h i t hi hj he
    have ha := B.valid.right_input hi hj
    have hc : 1 ≤ t ∧ t ≤ 2*m ∧ |i-t| ≤ (h:ℤ)+1 := by
      rcases he with hx | ⟨h1,h2⟩
      · obtain ⟨a,b,c⟩ := trace_bounds hi.2.1 hi.2.2 hx
        exact ⟨a,b,by omega⟩
      · unfold Internal at ha; rw [abs_le]; omega
    obtain ⟨ht,hu,hd⟩ := hc
    have reg := (B.ports h (internal_bound hi)).reg_right (by have := hi.2.2; omega)
    have a := (reg.right_limit hi (by omega) hd).2 (C.sweep_right hi ht hu he)
    rw [B.right_eq hi hj (show t ≤ 2*m+1 by omega)]; omega

end Geometry

theorem of_cover (hc : Cover R R.pivot) :
    inversionCount (R.p R.T) ≤ m := (R.geometry.control hc).count_all

theorem no_marks (hR : ∀ h : ℕ, h < m → ∀ t : ℕ, 1 ≤ t → t ≤ 2*m → ¬ Mark R h t)
    (hL : ∀ h : ℕ, h < m → ∀ t : ℕ, 1 ≤ t → t ≤ 2*m →
      ¬ Mark R.reflect h (2*m+1-t)) : inversionCount (R.p R.T) ≤ m :=
  of_cover ⟨fun h ht hu hmark => False.elim (hR _ h _ ht hu hmark),
    fun h ht hu hmark => False.elim (hL _ h _ ht hu hmark)⟩

end A282901.Chain
end

/- Policy -/
section
/-! Global bookkeeping for deletion of one or two adjacent inversions.
A dead layer is strictly below its ceiling at both terminal tests. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Chain
variable {m t s u v h b : ℕ} {x y c i : ℤ} {R : Run (2*m+1)}

theorem Chain.Ticket.sort (a : Ticket R R.pivot t b c) (s : ℕ) :
    Ticket (R.sort s) (R.sort s).pivot t b c := by
  rw [Run.sort_pivot]
  refine ⟨a.inner,a.ne,?_⟩
  intro hc j hj hd hn
  obtain ⟨hu,hv⟩ := a.initial hc j hj hd hn
  have hw := R.sort_layerM_le s b j t
  exact ⟨hw.trans hu, fun he => by have := hv he; omega⟩

theorem Chain.Fresh.reflect (a : Fresh R.pivot h i) :
    Fresh R.reflect.pivot h (2*(m:ℤ)+1-i) := by
  unfold Fresh at *
  rw [R.pivot_reflect]; omega

theorem Chain.Ticket.reflect (a : Ticket R R.pivot t b c) (ht : t ≤ 2*m+1) :
    Ticket R.reflect R.reflect.pivot (2*m+1-t) b (2*(m:ℤ)+1-c) := by
  have hi := a.inner
  refine ⟨by unfold Internal at *; omega,?_,?_⟩
  · rw [R.finish_reflect]; have := a.ne; omega
  intro hc j hj hd hn
  have hb := internal_bound hi
  have hc' : Fresh R.pivot b c := by
    unfold Fresh at *; rw [R.pivot_reflect] at hc; omega
  have hj' : Fresh R.pivot b (2*(m:ℤ)+1-j) := by
    unfold Fresh at *; rw [R.pivot_reflect] at hj; omega
  have he : finish R.reflect.pivot b j = 2*(m:ℤ)+1-finish R.pivot b (2*(m:ℤ)+1-j) := by
    simpa only [sub_sub_cancel] using R.finish_reflect b (2*(m:ℤ)+1-j)
  have hq := R.layerM_reflect (fresh_inside R.geometry.valid hb hj') ht
  rw [sub_sub_cancel] at hq
  rw [hq,he]
  rw [R.finish_reflect,he] at hn
  obtain ⟨hu,hv⟩ := a.initial hc' _ hj'
    (by rw [abs_le] at hd ⊢; omega) (by unfold Near at *; omega)
  exact ⟨hu,fun hf => hv (by omega)⟩

namespace Run

def Dead (R : Run (2*m+1)) (h : ℕ) : Prop :=
  ∀ i, Fresh R.pivot h i → ∀ t : ℕ, finish R.pivot h i = t → R.layerM h i t < (h:ℤ)+2

theorem Dead.sort (hd : R.Dead h) (s : ℕ) : (R.sort s).Dead h := by
  unfold Dead; rw [sort_pivot]
  exact fun j hj t ht => lt_of_le_of_lt (R.sort_layerM_le s h j t) (hd j hj t ht)

theorem Dead.reflect (hd : R.Dead h) (hh : h < m) : R.reflect.Dead h := by
  intro i hi t ht
  have hj : Fresh R.pivot h (2*(m:ℤ)+1-i) := by
    unfold Fresh at *; rw [R.pivot_reflect] at hi; omega
  have hf := R.finish_reflect h (2*(m:ℤ)+1-i)
  rw [sub_sub_cancel,ht] at hf
  have hin := fresh_inside R.reflect.geometry.valid hh hi
  have hb := trace_bounds hin.2.1 hin.2.2 ht
  have he := R.layerM_reflect (fresh_inside R.geometry.valid hh hj)
    (t:=2*m+1-t) (by omega)
  rw [sub_sub_cancel,Nat.sub_sub_self (by omega : t ≤ 2*m+1)] at he
  rw [he]
  exact hd _ hj _ (by omega)

theorem initial_fresh (R : Run (2*m+1)) (hm : 0 < m) :
    Fresh R.pivot (m-1) i ↔ i=(m:ℤ) ∨ i=m+1 := by
  unfold Fresh
  rw [Nat.cast_sub hm,Nat.cast_one,R.initial_pivot hm]

theorem dead_of_initial (hm : 0 < m)
    (a : ∀ i, (i=(m:ℤ) ∨ i=m+1) → ∀ t : ℕ, 1 ≤ t → t ≤ 2*m →
      R.layerM ↑(m-1:ℕ) i t ≤ m) : R.Dead (m-1) := by
  intro i hi t ht
  have hin := fresh_inside R.geometry.valid (by omega) hi
  obtain ⟨hl,hu,_⟩ := trace_bounds hin.2.1 hin.2.2 ht
  have := a i ((R.initial_fresh hm).mp hi) t hl hu; omega

def Protected (R : Run (2*m+1)) : Prop :=
  ∀ u x, R.RightMark u x → ∃ (b : ℕ) (c : ℤ), (m:ℤ)-b-1 ≤ x ∧
    Ticket R R.pivot (2*u) b c ∧ ↑(2*u) < finish R.pivot b c

theorem Protected.sort (a : R.Protected) (s : ℕ) : (R.sort s).Protected := by
  intro u x hx
  obtain ⟨b,c,hb,hc,hf⟩ := a u x ((R.sort_right_iff s u x).mp hx).1
  exact ⟨b,c,hb,hc.sort s,by rwa [sort_pivot]⟩

theorem RightMark.correct (hr : R.RightMark u x) : (R.sort (2*u)).Protected := by
  intro w z hz
  obtain ⟨hw,hne⟩ := (R.sort_right_iff (2*u) w z).mp hz
  exact False.elim (hne (by rw [hr.unique hw]))

theorem Protected.cover (a : R.Protected) (d : R.reflect.Protected) : Cover R R.pivot := by
  constructor
  · rintro h t _ _ _ ⟨u,rfl,hr⟩
    obtain ⟨b,c,hb,hc,hf⟩ := a _ _ hr
    exact ⟨b,c,by omega,hc,hf⟩
  · rintro h t _ _ hu ⟨v,hv,hl⟩
    obtain ⟨b,c,hb,hc,hf⟩ := d _ _ hl
    have hk := hc.reflect (by omega)
    have he := R.reflect.finish_reflect b c
    rw [reflect_reflect,show 2*m+1-2*v=t by omega] at hk
    rw [reflect_reflect] at he
    exact ⟨b,_,by omega,hk,by omega⟩

theorem count_one_correct (hm : 0 < m) (hd : (R.sort t).Dead (m-1))
    (a : (R.sort t).Protected) (d : (R.sort t).reflect.Protected) :
    inversionCount (R.p R.T) ≤ m := by
  have g := (R.sort t).geometry.control (a.cover d)
  have k := g.count_except (S:={m-1}) (by simp; omega) (by
    intro h hh i hi u hu
    rw [mem_singleton] at hh
    subst h; exact (hd i hi u hu).ne)
  rw [card_singleton] at k
  have := R.sort_inv t; omega

theorem single_correct (hd : R.Dead (m-1)) (hr : R.RightMark u x)
    (hp : ∀ y, R.RightMark u y → (m:ℤ)-b-1 ≤ y)
    (hk : Ticket R R.pivot (2*u) b c) (hf : ↑(2*u) < finish R.pivot b c) :
    inversionCount (R.p R.T) ≤ m := by
  have a : R.Protected := by
    intro w z hz
    have hwu := hr.unique hz
    subst w
    exact ⟨b,c,hp z hz,hk,hf⟩
  by_cases e : ∃ v y, R.reflect.RightMark v y
  · obtain ⟨v,y,hl⟩ := e
    have hm := hl.lt
    apply count_one_correct (by omega) (hd.sort (2*m+1-2*v)) (a.sort _)
    rw [reflect_sort,Nat.sub_sub_self (by omega : 2*v ≤ 2*m+1)]
    exact hl.correct
  · exact of_cover (a.cover (fun v y h => False.elim (e ⟨v,y,h⟩)))

theorem double_correct (hd : R.Dead (m-1)) (hr : R.RightMark u x)
    (hl : R.reflect.RightMark v y) (hh : h < m-1)
    (hs : ((R.sort (2*u)).sort (2*m+1-2*v)).Dead h) :
    inversionCount (R.p R.T) ≤ m := by
  let S := (R.sort (2*u)).sort (2*m+1-2*v)
  have hp : S.reflect.Protected := by
    have hm := hl.lt
    unfold S
    rw [reflect_sort,reflect_sort,Nat.sub_sub_self (by omega : 2*v ≤ 2*m+1)]
    exact (show (R.reflect.sort (2*m+1-2*u)).RightMark v y from
      (R.reflect.sort_right_iff _ _ _).mpr ⟨hl,by have := hr.lt; omega⟩).correct
  have g := S.geometry.control ((hr.correct.sort _).cover hp)
  have hd' : S.Dead (m-1) := (hd.sort _).sort _
  have k := g.count_except (S:={h,m-1}) (by
    intro j hj; simp only [mem_insert,mem_singleton] at hj
    exact mem_range.mpr (by omega)) (by
      intro j hj i hi t ht
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (hs i hi t ht).ne
      · exact (hd' i hi t ht).ne)
  rw [card_insert_of_notMem (by simp; omega : h ∉ ({m-1} : Finset ℕ)),card_singleton] at k
  have := R.sort_inv (2*u)
  have := (R.sort (2*u)).sort_inv (2*m+1-2*v)
  unfold S at k; omega

end Run
end A282901
end

/- OrdinaryHit -/
section
/-! Equality cases for the two outputs of the ordinary first layer. -/
open OMA.S_oeis_a282901 Finset
namespace A282901
open Holes
variable {m w u N : ℕ} {x : ℤ} {p : Config (2*m+1)}

theorem sharp_even (hp : Reach p) (hm : 0 < m)
    (he : remF m p 0 = height m 0) (hy : remF m p (0+1) = height m (0+1))
    (h : (w:ℤ)-1 ≤ tail p (low _ (2*w)) 0)
    (h' : (w:ℤ)+1 ≤ tail p (low _ (2*w)) (-1)) : g w p < w := by
  have lo := regular_mass hp hm he hy _ h
  rw [tri_sub (by omega : 0 ≤ (w:ℤ))] at lo
  have hc := U_step p (low _ (2*w)) (-1)
  rw [neg_add_cancel] at hc
  have cov := debt_cover p (low _ (2*w)) (w-1) (-1)
  have eq : parab (-1-((w:ℤ)-1)) = tri w := by
    nlinarith [twice_parab (-1-((w:ℤ)-1)),twice_tri (show 0 ≤ (w:ℤ) by omega)]
  rw [eq] at cov
  have step := debt_step p (low _ (2*w)) w
  rw [debt_zero_of_subset hp le_rfl (Subset.refl _)] at step
  unfold g
  omega

theorem tail_succ_of_pos {a : Config N} {j : Fin N} (hj : j.val = w)
    (e : 0 < a j) (hz : x ≤ 0) :
    tail a (low N (w+1)) x = tail a (low N w) x + 1 := by
  have add : ((low N (w+1)).filter fun i => x < a i) =
      insert j ((low N w).filter fun i => x < a i) := by
    ext i
    simp only [mem_filter,mem_low,mem_insert]
    by_cases h : i=j
    · subst i; omega
    · omega
  have nmem : j ∉ ((low N w).filter fun i => x < a i) := by simp [hj]
  rw [tail,tail,add,card_insert_of_notMem nmem,Nat.cast_add,Nat.cast_one]

namespace Run.Ordinary
variable {R : Run (2*m+1)}

theorem realize (h : R.Ordinary) (hr : R.RightMark u x) :
    ∃ q : Config (2*m+1), Reach q ∧ remF m q 0 = height m 0 ∧
      remF m q (0+1) = height m (0+1) ∧
      (∀ t : ℕ, tail q (low _ t) 0 = tail R.mid (low _ t) 0) ∧
      (∀ t : ℕ, tail q (low _ t) (-1) = tail R.mid (low _ t) (-1)) ∧
      ∃ i ∈ low (2*m+1) (2*u), q i = (u:ℤ) := by
  have pos : Eta R.mid u 0 :=
    eta_earlier R.carrier_bound le_rfl hr.nonneg hr.active hr.lt (Or.inr h.right) hr.eta
  obtain ⟨q,hq,hp,he,ht⟩ := pos.realize h.reach le_rfl h.center h.right
  refine ⟨q,hq,(OldRight.eq_of_le hp le_rfl).trans h.center,(OldRight.separates hp h.right).1,
    ?_, OldRight.negative_tail hp,ht⟩
  intro t
  change (#(exterior q t 0):ℤ) = _
  rw [exterior_eq_of_lt _ _ _ _ he]
  rfl

theorem strict_odd (h : R.Ordinary) (hr : R.RightMark u x) (hw : w < u)
    (nL : ¬ R.reflect.RightMark (m-w) 0) :
    R.layerM ↑(m-1:ℕ) m (2*w+1) ≤ (m:ℤ) := by
  have hmu := hr.lt
  have ht : 2*w+1 ≤ 2*m+1 := by omega
  have hl : tail R.reflect.mid (low _ (2*(m-w))) 0 < (↑(m-w:ℕ):ℤ) := by
    by_contra! h'
    have e := h.reflect.y (2*(m-w))
    exact nL ⟨le_rfl,by omega,by omega,h.reflect.right,by change tail R.reflect.mid _ _ = _; omega⟩
  have bal := h.balance ht
  rw [show 2*m+1-(2*w+1)=2*(m-w) by omega] at bal
  have out := h.outputs (2*w+1)
  have cuts := (h.cuts ht).1
  by_contra! lt
  have hy : (w:ℤ) ≤ tail R.mid (low _ (2*w+1)) 0 := by omega
  have hb : (w:ℤ)+1 ≤ tail R.mid (low _ (2*w+1)) (-1) := by omega
  obtain ⟨q,hq,he,hq',hy',hb',i,hi,ei⟩ := h.realize hr
  rw [←hy'] at hy
  rw [←hb'] at hb
  have ee := (regular_odd hq h.pos he hq' hy).2 hb
  have bad := same_side_odd (d:=u-w) hq (by omega) (offset_saturated hq ee)
    (show i ∈ low _ (2*(w+(u-w))) by rw [show w+(u-w)=u by omega]; exact hi)
  omega

theorem even_failure (h : R.Ordinary) (hw : w ≤ m) (h0 : 1 ≤ w) (nR : ¬ R.RightMark w 0)
    (lt : (m:ℤ) < R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*w)) :
    (w:ℤ)-1 ≤ tail R.mid (low _ (2*w)) 0 ∧
      (w:ℤ)+1 ≤ tail R.mid (low _ (2*w)) (-1) := by
  have cuts := (h.cuts (by omega : 2*w ≤ 2*m+1)).2
  have out := h.outputs (2*w)
  have e := h.y (2*w)
  have pos := h.pos
  have small : tail R.mid (low _ (2*w)) 0 < (w:ℤ) := by
    by_contra! bg
    exact nR ⟨le_rfl,by omega,by omega,h.right,by change tail R.mid _ _ = _; omega⟩
  omega

theorem strict_even (h : R.Ordinary) (hr : R.RightMark u x) (hw : w < u) (h0 : 1 ≤ w)
    (nR : ¬ R.RightMark w 0) :
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*w) ≤ (m:ℤ) := by
  have hm := hr.lt
  by_contra! lt
  obtain ⟨hy,hb⟩ := h.even_failure (by omega) h0 nR lt
  obtain ⟨q,hq,he,hq',hy',hb',i,hi,ei⟩ := h.realize hr
  rw [←hy'] at hy
  rw [←hb'] at hb
  have g' := sharp_even hq h.pos he hq' hy hb
  exact (same_side_even hq hw g' hi).ne ei

theorem strict_self (h : R.Ordinary) (hr : R.RightMark u x) :
    (R.sort (2*u)).layerM ↑(m-1:ℕ) ((m:ℤ)+1) (2*u) ≤ (m:ℤ) := by
  have hm := hr.lt
  have g := h.sort (2*u)
  by_contra! lt
  obtain ⟨hy,hb⟩ := g.even_failure hm.le hr.pos (R.no_right_after_sort _ _) lt
  obtain ⟨a,ha,he⟩ := hr.center_before h.right
  let b : Fin (2*m+1) := ⟨2*u,by omega⟩
  have hpos : 0 < (R.sort (2*u)).mid b := by
    unfold mid
    rw [sort_enter]
    change 0 < orderedAt (2*u) (R.p (R.enter 0)) b
    rw [orderedAt_adj _ ha (show b.val=2*u by rfl)]
    unfold comparePair
    split
    · simpa only [Function.comp_apply,Equiv.swap_apply_right] using he
    · omega
  have h1 := tail_succ_of_pos (show b.val=2*u by rfl) hpos (le_refl 0)
  have h2 := tail_succ_of_pos (show b.val=2*u by rfl) hpos (show (-1:ℤ) ≤ 0 by decide)
  have h3 := (regular_odd g.reach g.pos g.center g.right
    (by omega : (u:ℤ) ≤ tail (R.sort (2*u)).mid (low _ (2*u+1)) 0)).1
  omega

end Run.Ordinary
end A282901
end

/- OrdinaryClose -/
section
/-! Discharge the first layer for a pair of crossing marks; for a single
unprotected mark, discharge all descendants below it after sorting. -/
open OMA.S_oeis_a282901 Finset
namespace A282901.Run.Ordinary
open Holes Chain
variable {m u v t s : ℕ} {x y : ℤ} {R : Run (2*m+1)}

theorem strict (h : R.Ordinary) (hr : R.RightMark u x)
    (hn : ∀ w, R.reflect.RightMark w 0 → 2*u < 2*m+1-2*w)
    (i : ℤ) (hi : i=(m:ℤ) ∨ i=(m:ℤ)+1) (t : ℕ) (ht : 1 ≤ t) (hlt : t<2*u) :
    R.layerM ↑(m-1:ℕ) i t ≤ m := by
  have hm := hr.lt
  rcases Nat.even_or_odd t with ⟨w,he⟩|⟨w,he⟩
  · rw [show t=2*w by omega]
    have hw : w < u := by omega
    rcases hi with rfl|rfl
    · exact (h.even_bound (by omega : w ≤ m)).1
    · exact h.strict_even hr hw (by omega) (fun e => hw.ne (e.unique hr))
  · rw [show t=2*w+1 by omega]
    rcases hi with rfl|rfl
    · apply h.strict_odd hr (by omega)
      intro hh
      have := hn _ hh
      omega
    · exact (h.odd_bound (by omega : w ≤ m)).2

theorem sorted (h : R.Ordinary) (hr : R.RightMark u x)
    (hn : ∀ w, R.reflect.RightMark w 0 → 2*u < 2*m+1-2*w) :
    ∀ i, (i=(m:ℤ) ∨ i=m+1) → ∀ t : ℕ, 1 ≤ t → t≤2*u →
      (R.sort (2*u)).layerM ↑(m-1:ℕ) i t ≤ m := by
  intro i hi t ht hle
  rcases hle.eq_or_lt with rfl|hlt
  · rcases hi with rfl|rfl
    · exact ((h.sort _).even_bound hr.lt.le).1
    · exact h.strict_self hr
  · exact (R.sort_layerM_le _ _ _ _).trans (h.strict hr hn i hi t ht hlt)

theorem cross (h : R.Ordinary) (hr : R.RightMark u x) (hl : R.reflect.RightMark v y)
    (hc : m+1 < u+v) :
    ∀ i, (i=(m:ℤ) ∨ i=m+1) → ∀ t : ℕ, 1 ≤ t → t≤2*m → R.layerM ↑(m-1:ℕ) i t ≤ m := by
  intro i hi t ht hu
  by_cases lt : t < 2*u
  · refine h.strict hr ?_ i hi t ht lt
    intro w hw
    have he := hw.unique hl
    rw [he] at hw
    have hb := hw.lower_bound (x:=0) (by rw [reflect_reflect];exact hr : R.reflect.reflect.RightMark u x)
    omega
  · have hm := h.pos
    have he := R.layerM_reflect (H:=↑(m-1:ℕ)) (i:=i) (t:=t)
      (by unfold Internal; omega) (by omega)
    rw [←he]
    refine h.reflect.strict hl ?_ _ (by omega) _ (by omega) (by omega)
    intro w hw
    rw [reflect_reflect] at hw
    have ha := hw.unique hr
    rw [ha] at hw
    have hb := hw.lower_bound hl
    omega

theorem right_ticket (h : R.Ordinary) (hu : u ≤ m)
    (hlt : (2:ℤ)*u < finish R.pivot (m-1) ((m:ℤ)+1)) :
    Ticket R R.pivot (2*u) (m-1) ((m:ℤ)+1) := by
  have hm := h.pos
  refine ⟨by unfold Internal; omega,by omega,?_⟩
  intro _ i hi _ _
  have hp : R.pivot ↑(m-1:ℕ) = m := by
    rw [show (↑(m-1:ℕ):ℤ)=(m:ℤ)-1 by omega, R.initial_pivot hm]
  unfold Fresh at hi
  rw [hp] at hi
  obtain ⟨a,b⟩ := h.even_bound hu
  rcases hi with rfl|rfl <;> omega

theorem left_ticket (h : R.Ordinary) (hu : u ≤ m)
    (hlt : finish R.pivot (m-1) m < (2:ℤ)*u+1) :
    Ticket R R.pivot (2*u+1) (m-1) m := by
  have hm := h.pos
  refine ⟨by unfold Internal; omega,by omega,?_⟩
  intro _ i hi _ _
  have hp : R.pivot ↑(m-1:ℕ) = m := by
    rw [show (↑(m-1:ℕ):ℤ)=(m:ℤ)-1 by omega, R.initial_pivot hm]
  unfold Fresh at hi
  rw [hp] at hi
  obtain ⟨a,b⟩ := h.odd_bound hu
  rcases hi with rfl|rfl <;> omega

end A282901.Run.Ordinary
end

/- Crossing -/
section
/-! Crossing marks: use the first exceptional right edge (ordinary or
missing) as a potential ticket.  The counting argument forces it to be
ordinary on both sides and too close to its reflected partner. -/
open OMA.S_oeis_a282901
namespace A282901.Run
open Chain
variable {m u v h : ℕ} {R : Run (2*m+1)} {x y : ℤ}

theorem initial_cross (hr : R.RightMark u x) (hl : R.reflect.RightMark v y)
    (hc : m+1 < u+v) : R.NoFirst := by
  have hm : 0 < m := by have := hr.lt; omega
  rcases R.first_cases hm with reg|mis|mis
  · exact reg.cross hr hl hc
  · exact mis.cross hr hl hc
  · have hs := mis.cross hl (by rwa [reflect_reflect] : R.reflect.reflect.RightMark u x)
      (by omega)
    simpa only [reflect_reflect] using hs.reflect hm

theorem first_blocked (hr : R.RightMark u x) (hl : R.reflect.RightMark v y)
    (hc : m+1 < u+v) (big : m < inversionCount (R.p R.T)) :
    ∃ h : ℕ, Mark R h (2*u) ∧ finish R.pivot h (2*(m:ℤ)-h) ≤ ↑(2*u) := by
  have hu := hr.lt
  have hv := hl.lt
  have hpos (z : ℤ) (hz : R.RightMark u z) : 0 < z := by
    have := hz.lower_bound hl; omega
  have fi := initial_cross hr hl hc
  have hd := dead_of_initial (R:=R) (by omega) fi
  obtain ⟨h,a⟩ := firstEdge_exists hr (hpos _ hr)
  have hh := a.interior
  have he : finish R.pivot h (2*(m:ℤ)-h) ≤ ↑(2*u) := by
    by_contra! he
    have tk := a.edge.ticket hh (fi.top hr.pos hu.le) a.earliest (ne_of_gt he)
    exact (not_le.mpr big)
      (single_correct hd hr (fun z hz => a.le_mark hz (hpos z hz)) tk he)
  rcases a.fault with mk|⟨mis,act⟩
  · exact ⟨h,mk,he⟩
  · exfalso
    have hx := a.edge.active
    have hh' : (m:ℤ)-h-1+1 < m := by omega
    have corr := mis.D_sorted (by omega) hh' hx hu.le
    rw [show (m:ℤ)-(m-h-1)-1=h by omega,show (m:ℤ)+(m-h-1)+1=2*(m:ℤ)-h by omega] at corr
    have hs : (R.sort (2*u)).Dead h := by
      unfold Dead; rw [sort_pivot]
      exact a.missing_diagonal mis hr (hpos _ hr) act he corr
    exact (not_le.mpr big) (double_correct hd hr hl (by omega : h < m-1)
      (hs.sort (2*m+1-2*v)))

theorem crossing (hr : R.RightMark u x) (hl : R.reflect.RightMark v y)
    (hc : m < u+v) : inversionCount (R.p R.T) ≤ m := by
  have hne := hr.ne_single hl
  by_contra! big
  obtain ⟨h,mr,er⟩ := first_blocked hr hl (by omega) big
  obtain ⟨k,ml,el⟩ := first_blocked hl (by rwa [reflect_reflect] : R.reflect.reflect.RightMark u x)
    (by omega) (by simpa only [reflect_T,reflect_p,mirror_inversions] using big)
  exact separated mr ml er el

end A282901.Run
end

/- OrdinaryPolicy -/
section
/-! The right and left first-layer barriers may be chosen independently.
If either side is not protected, its label bounds both descendants. -/
open OMA.S_oeis_a282901
namespace A282901.Run.Ordinary
open Chain
variable {m u v : ℕ} {x y : ℤ} {R : Run (2*m+1)}

theorem protect (h : R.Ordinary)
    (a : ∀ {u x}, R.RightMark u x → (2:ℤ)*u < finish R.pivot (m-1) ((m:ℤ)+1)) :
    R.Protected := by
  intro u x hr
  have hx := hr.nonneg
  have hm := h.pos
  exact ⟨m-1,(m:ℤ)+1,by omega,h.right_ticket hr.lt.le (a hr),by have := a hr;omega⟩

theorem unprotected (h : R.Ordinary) (notR : ¬ R.Protected)
    (hn : ∀ {u v : ℕ} {x y : ℤ}, R.RightMark u x → R.reflect.RightMark v y →
      2*u < 2*m+1-2*v) :
    inversionCount (R.p R.T) ≤ m := by
  have hm := h.pos
  have ex : ∃ u x, R.RightMark u x ∧ finish R.pivot (m-1) ((m:ℤ)+1) ≤ 2*u := by
    by_contra! no
    exact notR (h.protect (fun {_ _} hr => no _ _ hr))
  obtain ⟨u,x,hr,hb⟩ := ex
  have gap := finish_mono R.pivot (m-1) (show (m:ℤ) < m+1 by omega)
  have other : R.reflect.Protected := by
    apply h.reflect.protect
    intro v y hl
    have e := R.finish_reflect (m-1) m
    rw [show 2*(m:ℤ)+1-m = (m:ℤ)+1 by omega] at e
    have := hn hr hl
    omega
  have dead : (R.sort (2*u)).Dead (m-1) := by
    intro i hi t ht
    rw [sort_pivot] at hi ht
    have fresh := (R.initial_fresh hm).mp hi
    have hin := fresh_inside R.geometry.valid (by omega) hi
    have hpos := (trace_bounds hin.2.1 hin.2.2 ht).1
    have le : t ≤ 2*u := by rcases fresh with rfl|rfl <;> omega
    have hh := h.sorted hr (fun _ hl => hn hr hl) i fresh t hpos le
    omega
  apply count_one_correct hm dead hr.correct
  rw [reflect_sort]
  exact other.sort _

theorem non_cross (h : R.Ordinary) (_hm : 0 < m)
    (hn : ∀ {u v : ℕ} {x y : ℤ}, R.RightMark u x → R.reflect.RightMark v y →
      2*u < 2*m+1-2*v) :
    inversionCount (R.p R.T) ≤ m := by
  by_cases a : R.Protected
  · by_cases d : R.reflect.Protected
    · exact of_cover (a.cover d)
    · have h' : inversionCount (R.reflect.p R.reflect.T) ≤ m := by
        apply h.reflect.unprotected d
        intro u v x y hr hl
        rw [reflect_reflect] at hl
        have := hn hl hr
        have hv := hr.lt
        omega
      simpa only [reflect_T,reflect_p,mirror_inversions] using h'
  · exact h.unprotected a hn

theorem non_cross_sum (h : R.Ordinary)
    (hn : ∀ {u x v y}, R.RightMark u x → R.reflect.RightMark v y → u+v ≤ m) :
    inversionCount (R.p R.T) ≤ m := by
  apply h.non_cross h.pos
  intro u v x y hr hl
  have := hn hr hl
  omega

end A282901.Run.Ordinary
end

/- MissingPolicy -/
section
/-! Missing initial peak. A complementary pair of protecting cuts is used:
the right mark tests the right cut, the left mark tests the left cut.
At the other cut parity alone precludes activity. -/
open OMA.S_oeis_a282901
namespace A282901.Run
open Chain
variable {m u v t : ℕ} {x y : ℤ} {R : Run (2*m+1)}

def InitialCaps (R : Run (2*m+1)) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t≤2*m →
    R.layerM ↑(m-1:ℕ) m t ≤ (m:ℤ)+1 ∧
    R.layerM ↑(m-1:ℕ) ((m:ℤ)+1) t ≤ (m:ℤ)+1

theorem InitialCaps.reflect (a : R.InitialCaps) (hm : 0 < m) : R.reflect.InitialCaps := by
  intro t ht hu
  obtain ⟨l,r⟩ := a (2*m+1-t) (by omega) (by omega)
  have e := R.layerM_reflect (H:=↑(m-1:ℕ)) (i:=m)
    (by unfold Internal;omega) (by omega : 2*m+1-t ≤ 2*m+1)
  have f := R.layerM_reflect (H:=↑(m-1:ℕ)) (i:=(m:ℤ)+1)
    (by unfold Internal;omega) (by omega : 2*m+1-t ≤ 2*m+1)
  rw [Nat.sub_sub_self (by omega : t ≤ 2*m+1),show 2*(m:ℤ)+1-m=m+1 by omega] at e
  rw [Nat.sub_sub_self (by omega : t ≤ 2*m+1),show 2*(m:ℤ)+1-(m+1)=m by omega] at f
  exact ⟨f.trans_le r,e.trans_le l⟩

theorem InitialCaps.unprotected (a : R.InitialCaps) (notR : ¬ R.Protected) :
    ∃ u x, R.RightMark u x ∧ finish R.pivot (m-1) ((m:ℤ)+1) ≤ 2*u := by
  by_contra! no
  apply notR
  intro u x hr
  have hm := hr.lt
  have hx := hr.nonneg
  have hs := hr.active
  have hf := no u x hr
  refine ⟨m-1,(m:ℤ)+1,by omega,⟨by unfold Internal; omega,by omega,?_⟩,by omega⟩
  intro _ i hi _ _
  obtain ⟨l,r⟩ := a (2*u) (by omega) (by omega)
  rcases (R.initial_fresh (by omega)).mp hi with rfl|rfl
  · refine ⟨by omega,fun _ => ?_⟩
    unfold layerM; omega
  · exact ⟨by omega,fun he => by omega⟩

theorem Missing.caps (h : R.Missing 0) (hm : 1 < m) : R.InitialCaps := by
  intro t ht hu
  obtain ⟨l,r,_⟩ := h.initial hm ht hu
  exact ⟨l,r⟩

theorem Missing.before (h : R.Missing 0) (hm : 1 < m) (hr : R.RightMark u x)
    (hn : ∀ {v y}, R.reflect.RightMark v y → 2*u < 2*m+1-2*v)
    (ht : 1 ≤ t) (hu : t ≤ 2*u) :
    (R.sort (2*u)).layerM ↑(m-1:ℕ) m t ≤ m ∧
    (R.sort (2*u)).layerM ↑(m-1:ℕ) ((m:ℤ)+1) t ≤ m := by
  have hl := hr.lt
  have ht' : t ≤ 2*m := by omega
  obtain ⟨l,r,cl,cr⟩ := h.initial hm ht ht'
  have al := R.sort_layerM_le (2*u) ↑(m-1:ℕ) m t
  have ar := R.sort_layerM_le (2*u) ↑(m-1:ℕ) ((m:ℤ)+1) t
  by_cases e : t = 2*u
  · subst t
    have e' := h.D_sorted le_rfl (by omega) (by omega : (0:ℤ) < u) hl.le
    rw [add_zero,sub_zero,show (m:ℤ)-1 = ↑(m-1:ℕ) by omega] at e'
    refine ⟨?_,by omega⟩
    unfold layerM at l al ⊢; omega
  constructor
  · by_contra! hn'
    rcases cl (by omega) with ⟨v,e',hv⟩|a
    · have := hn hv; omega
    · have := (h.limits hm ht ht' (Or.inl a)).1 hr; omega
  · by_contra! hn'
    have := (h.limits hm ht ht' (Or.inr (by omega))).1 hr; omega

theorem Missing.after (h : R.Missing 0) (hm : 1 < m) (hl : R.reflect.RightMark v y)
    (ht : 2*m+1-2*v ≤ t) (hu : t ≤ 2*m) :
    (R.sort (2*m+1-2*v)).layerM ↑(m-1:ℕ) m t ≤ m ∧
    (R.sort (2*m+1-2*v)).layerM ↑(m-1:ℕ) ((m:ℤ)+1) t ≤ m := by
  have hv := hl.lt
  have ht' : 1 ≤ t := by omega
  obtain ⟨l,r,cl,cr⟩ := h.initial hm ht' hu
  have al := R.sort_layerM_le (2*m+1-2*v) ↑(m-1:ℕ) m t
  have ar := R.sort_layerM_le (2*m+1-2*v) ↑(m-1:ℕ) ((m:ℤ)+1) t
  by_cases e : t = 2*m+1-2*v
  · subst t
    have e' := h.C_sort hm (by omega : 1 ≤ m-v) (by omega)
    rw [show 2*(m-v)+1=2*m+1-2*v by omega,show (m:ℤ)-1 = ↑(m-1:ℕ) by omega] at e'
    refine ⟨by omega,?_⟩
    unfold layerM at r ar ⊢; omega
  constructor
  · by_contra! hn'
    rcases cl (by omega) with ⟨w,e',hw⟩|a
    · have := hw.unique hl; omega
    · have := (h.limits hm ht' hu (Or.inl a)).2 hl; omega
  · by_contra! hn'
    have := (h.limits hm ht' hu (Or.inr (by omega))).2 hl; omega

theorem Missing.non_cross (h : R.Missing 0) (hm : 1 < m)
    (hn : ∀ {u v : ℕ} {x y : ℤ}, R.RightMark u x → R.reflect.RightMark v y →
      2*u < 2*m+1-2*v) :
    inversionCount (R.p R.T) ≤ m := by
  have hm' : 0 < m := by omega
  have gap := finish_mono R.pivot (m-1) (show (m:ℤ) < m+1 by omega)
  have rev := R.finish_reflect (m-1) m
  rw [show 2*(m:ℤ)+1-m=(m:ℤ)+1 by omega] at rev
  have cap := h.caps hm
  by_cases a : R.Protected
  · by_cases d : R.reflect.Protected
    · exact of_cover (a.cover d)
    obtain ⟨v,y,hl,hb⟩ := (cap.reflect hm').unprotected d
    have hv := hl.lt
    refine count_one_correct hm' (t:=2*m+1-2*v) ?_ (a.sort _) ?_
    · intro i hi t ht
      rw [sort_pivot] at hi ht
      have hin := fresh_inside R.geometry.valid (by omega) hi
      have hu := (trace_bounds hin.2.1 hin.2.2 ht).2.1
      rcases (R.initial_fresh hm').mp hi with rfl|rfl
      · have := (h.after hm hl (by omega) hu).1; omega
      · have := (h.after hm hl (by omega) hu).2; omega
    · rw [reflect_sort,Nat.sub_sub_self (by omega : 2*v ≤ 2*m+1)]
      exact hl.correct
  · obtain ⟨u,x,hr,hb⟩ := cap.unprotected a
    have d : R.reflect.Protected := by
      by_contra nd
      obtain ⟨v,y,hl,hb'⟩ := (cap.reflect hm').unprotected nd
      have := hn hr hl; omega
    refine count_one_correct hm' (t:=2*u) ?_ hr.correct ?_
    · intro i hi t ht
      rw [sort_pivot] at hi ht
      have hin := fresh_inside R.geometry.valid (by omega) hi
      have hu := (trace_bounds hin.2.1 hin.2.2 ht).1
      rcases (R.initial_fresh hm').mp hi with rfl|rfl
      · have := (h.before hm hr (fun hv => hn hr hv) hu (by omega)).1; omega
      · have := (h.before hm hr (fun hv => hn hr hv) hu (by omega)).2; omega
    · rw [reflect_sort]
      exact d.sort _

theorem Missing.non_cross_sum (h : R.Missing 0) (hm : 1 < m)
    (hn : ∀ {u x v y}, R.RightMark u x → R.reflect.RightMark v y → u+v ≤ m) :
    inversionCount (R.p R.T) ≤ m := by
  apply h.non_cross hm
  intro u v x y hr hl
  have := hn hr hl
  omega

end A282901.Run
end

/- Solution -/
section
/-! The three cases cover all schedules: crossing marks, noncrossing with
ordinary first layer, and noncrossing with one missing endpoint. -/
open OMA.S_oeis_a282901
namespace A282901
open Chain

theorem Run.inversion_bound {m : ℕ} (R : Run (2*m+1)) :
    inversionCount (R.p R.T) ≤ m := by
  by_cases hm : 1 < m
  · by_cases hx : ∃ u v x y, R.RightMark u x ∧ R.reflect.RightMark v y ∧ m < u+v
    · obtain ⟨u,v,x,y,hr,hl,h⟩ := hx
      exact Run.crossing hr hl h
    have hn : ∀ {u v : ℕ} {x y : ℤ}, R.RightMark u x → R.reflect.RightMark v y →
        2*u < 2*m+1-2*v := by
      intro u v x y hr hl
      by_contra! h
      exact hx ⟨u,v,x,y,hr,hl,by omega⟩
    rcases R.first_cases (by omega) with h|h|h
    · exact h.non_cross (by omega) hn
    · exact h.non_cross hm hn
    · have h' : inversionCount (R.reflect.p R.reflect.T) ≤ m := by
        apply h.non_cross hm
        intro u v x y hr hl
        rw [Run.reflect_reflect] at hl
        have hu := hr.lt
        have hv := hl.lt
        have := hn hl hr
        omega
      simpa only [Run.reflect_T,Run.reflect_p,mirror_inversions] using h'
  · apply no_marks
    · rintro h _ t _ _ ⟨u,_,hu⟩
      have := hu.lt; have := hu.pos; omega
    · rintro h _ t _ _ ⟨u,_,hu⟩
      have := hu.lt; have := hu.pos; omega

theorem goal : Goal :=
  goal_iff_runs.mpr (fun _ => Run.inversion_bound)

end A282901
end

theorem OMA.solution : type_of% @OMA.S_oeis_a282901.main :=
  A282901.goal
