import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2
import Mathlib

-- Credit: @longvvy

/-!
The height-two case of the 1/3–2/3 conjecture (Trotter, Gehrlein and Fishburn,
Order 9 (1992), 43–53). We use a two-element insertion count. It bounds
the bias of a pair by the difference of their mean ranks, with an error
charged to the probability of occupying the first position.
-/

namespace HeightTwoBalance

open Finset OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

private def low (x : P) := ∀ z, ¬ z < x

private def Full (E : Finset (P →o ℕ)) :=
  ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P)

omit [Finite P] in
private lemma bounds {E : Finset (P →o ℕ)} (h : Full E) {σ} (hs : σ ∈ E) (x : P) :
    1 ≤ σ x ∧ σ x ≤ Nat.card P := linExt_mem_Icc ((h σ).mp hs) x

private lemma inj {E : Finset (P →o ℕ)} (h : Full E) {σ} (hs : σ ∈ E) :
    Function.Injective (σ : P → ℕ) := linExt_injective ((h σ).mp hs)

-- Delete two positions, or put them back using the zero-based slots i ≤ j.
private def cut (a b t : ℕ) := t - (if a < t then 1 else 0) - (if b < t then 1 else 0)
private def put (i j t : ℕ) := t + (if i < t then 1 else 0) + (if j < t then 1 else 0)

private lemma cut_swap (a b t : ℕ) : cut a b t = cut b a t := by
  unfold cut
  split_ifs <;> omega

private lemma cut_bounds {a b t n : ℕ} (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (ht : 1 ≤ t ∧ t ≤ n) (hne : a ≠ b) (h : t ≠ a) (h' : t ≠ b) :
    1 ≤ cut a b t ∧ cut a b t + 2 ≤ n := by
  unfold cut
  split_ifs <;> omega

private lemma cut_lt {a b s t : ℕ} (hab : a ≠ b) (hs : s ≠ a) (hs' : s ≠ b)
    (ht : t ≠ a) (ht' : t ≠ b) (hst : s < t) : cut a b s < cut a b t := by
  unfold cut
  split_ifs <;> omega

private lemma put_info {i j t : ℕ} (h : i ≤ j) :
    put i j t ≠ i+1 ∧ put i j t ≠ j+2 ∧ cut (i+1) (j+2) (put i j t) = t ∧
    (i+1 < put i j t ↔ i < t) ∧ (j+2 < put i j t ↔ j < t) := by
  unfold put cut
  split_ifs <;> omega

private lemma put_cut {i j t : ℕ} (h : i ≤ j) (ha : t ≠ i+1) (hb : t ≠ j+2) :
    put i j (cut (i+1) (j+2) t) = t := by
  unfold put cut
  split_ifs <;> omega

private noncomputable def rest (x y : P) (σ : P →o ℕ) (z : P) :=
  if z = x ∨ z = y then 0 else cut (σ x) (σ y) (σ z)

omit [Finite P] in
private lemma rest_swap (x y : P) : rest x y = rest y x := by
  funext σ z
  simp only [rest, or_comm (a := z = x), cut_swap (σ x) (σ y)]

private noncomputable def slots (g : P → ℕ) (x : P) : Finset ℕ :=
  (range (Nat.card P - 1)).filter fun i => ∀ z, x < z → i < g z

omit [Finite P] in
private lemma slots_range (g : P → ℕ) (x : P) :
    ∃ a ≤ Nat.card P - 1, slots g x = range a := by
  by_cases he : (slots g x).Nonempty
  · let b := (slots g x).max' he
    have hb : b ∈ slots g x := max'_mem _ _
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    have := mem_range.mp hb1
    refine ⟨b+1, by omega, ?_⟩
    ext i
    rw [mem_range]
    constructor
    · intro hi
      exact Nat.lt_succ_of_le (le_max' _ _ hi)
    · intro hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz =>
        lt_of_le_of_lt (by omega : i ≤ b) (hb2 z hz)⟩
  · exact ⟨0, Nat.zero_le _, by simp [not_nonempty_iff_eq_empty.mp he]⟩

private noncomputable def fill (x y : P) (g : P → ℕ) (i j : ℕ) (z : P) : ℕ :=
  if z = x then i+1 else if z = y then j+2 else put i j (g z)

private lemma recover {E : Finset (P →o ℕ)} (h : Full E) {σ} (hs : σ ∈ E)
    {x y : P} (hx : low x) (hy : low y) (hlt : σ x < σ y) :
    ∃ i ∈ slots (rest x y σ) x, ∃ j ∈ slots (rest x y σ) y,
      i ≤ j ∧ σ x = i+1 ∧ σ y = j+2 ∧ (σ : P → ℕ) = fill x y (rest x y σ) i j := by
  let i := σ x - 1
  let j := σ y - 2
  obtain ⟨hp,hq⟩ := bounds h hs x
  obtain ⟨hr,ht⟩ := bounds h hs y
  have hi : σ x = i+1 := by dsimp [i]; omega
  have hj : σ y = j+2 := by dsimp [j]; omega
  have hij : i ≤ j := by omega
  have hxy : y ≠ x := fun e => hlt.ne (congrArg σ e.symm)
  have hrank (z : P) (zx : z ≠ x) (zy : z ≠ y) :
      σ z = put i j (rest x y σ z) := by
    rw [rest, if_neg (not_or.mpr ⟨zx,zy⟩), hi, hj]
    exact (put_cut hij (hi ▸ (inj h hs).ne zx) (hj ▸ (inj h hs).ne zy)).symm
  refine ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩,
    j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, hij, hi, hj, ?_⟩
  · intro z hz
    have hz' := lt_of_le_of_ne (σ.monotone hz.le) ((inj h hs).ne hz.ne)
    rw [hi, hrank z hz.ne' (fun e => hy x (e ▸ hz))] at hz'
    exact (put_info hij).2.2.2.1.mp hz'
  · intro z hz
    have hz' := lt_of_le_of_ne (σ.monotone hz.le) ((inj h hs).ne hz.ne)
    rw [hj, hrank z (fun e => hx y (e ▸ hz)) hz.ne'] at hz'
    exact (put_info hij).2.2.2.2.mp hz'
  · funext z
    by_cases zx : z = x
    · simp [fill,zx,hi]
    by_cases zy : z = y
    · simp [fill,zy,hxy,hj]
    simpa only [fill, if_neg zx, if_neg zy] using hrank z zx zy

private lemma insert_pair {E : Finset (P →o ℕ)} (h : Full E)
    {x y : P} (hx : low x) (hy : low y) (hxy : x ≠ y)
    {g : P → ℕ} (hg : g ∈ E.image (rest x y))
    {i j : ℕ} (hi : i ∈ slots g x) (hj : j ∈ slots g y) (hij : i ≤ j) :
    ∃ τ ∈ E, rest x y τ = g ∧ τ x = i+1 ∧ τ y = j+2 := by
  obtain ⟨σ,hs,rfl⟩ := mem_image.mp hg
  let g := rest x y σ
  let f := fill x y g i j
  have fx : f x = i+1 := by simp [f,fill]
  have fy : f y = j+2 := by simp [f,fill,hxy.symm]
  have other (z : P) (zx : z ≠ x) (zy : z ≠ y) : f z = put i j (g z) := by
    simp [f, fill, zx, zy]
  have gb (z : P) (zx : z ≠ x) (zy : z ≠ y) : 1 ≤ g z ∧ g z + 2 ≤ Nat.card P := by
    dsimp only [g, rest]
    rw [if_neg (not_or.mpr ⟨zx,zy⟩)]
    exact cut_bounds (bounds h hs x) (bounds h hs y) (bounds h hs z)
      ((inj h hs).ne hxy) ((inj h hs).ne zx) ((inj h hs).ne zy)
  have pair (s t : P) (sx : s ≠ x) (sy : s ≠ y) (tx : t ≠ x) (ty : t ≠ y)
      (hlt : σ s < σ t) : f s < f t := by
    have hl : g s < g t := by
      simp only [g,rest,sx,sy,tx,ty,or_self,if_false]
      exact cut_lt ((inj h hs).ne hxy) ((inj h hs).ne sx) ((inj h hs).ne sy)
        ((inj h hs).ne tx) ((inj h hs).ne ty) hlt
    rw [other s sx sy, other t tx ty]
    unfold put
    split_ifs <;> omega
  have hf : StrictMono f := by
    intro s t st
    have tx : t ≠ x := fun e => hx s (e ▸ st)
    have ty : t ≠ y := fun e => hy s (e ▸ st)
    by_cases sx : s = x
    · subst s
      rw [fx, other t tx ty]
      exact (put_info hij).2.2.2.1.mpr ((mem_filter.mp hi).2 t st)
    by_cases sy : s = y
    · subst s
      rw [fy, other t tx ty]
      exact (put_info hij).2.2.2.2.mpr ((mem_filter.mp hj).2 t st)
    exact pair s t sx sy tx ty (lt_of_le_of_ne (σ.monotone st.le) ((inj h hs).ne st.ne))
  have hf' : Function.Injective f := by
    have sep (s : P) (sx : s ≠ x) (sy : s ≠ y) : f s ≠ f x ∧ f s ≠ f y := by
      rw [fx,fy,other s sx sy]
      exact ⟨(put_info hij).1,(put_info hij).2.1⟩
    have nxy : f x ≠ f y := by omega
    intro s t e
    by_cases sx : s = x
    · subst s
      by_cases tx : t = x
      · exact tx.symm
      exact absurd e.symm (sep t tx (fun ty => nxy (ty ▸ e))).1
    by_cases sy : s = y
    · subst s
      by_cases ty : t = y
      · exact ty.symm
      exact absurd e.symm (sep t (fun tx => nxy (tx ▸ e.symm)) ty).2
    have tx : t ≠ x := fun et => (sep s sx sy).1 (et ▸ e)
    have ty : t ≠ y := fun et => (sep s sx sy).2 (et ▸ e)
    rcases lt_trichotomy (σ s) (σ t) with l|l|l
    · exact absurd e (pair s t sx sy tx ty l).ne
    · exact inj h hs l
    · exact absurd e.symm (pair t s tx ty sx sy l).ne
  let τ : P →o ℕ := ⟨f,hf.monotone⟩
  refine ⟨τ, (h τ).mpr ?_, ?_, fx, fy⟩
  · change Set.range f = _
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨z,rfl⟩
      apply Set.mem_Icc.mpr
      have hlim := mem_range.mp (mem_filter.mp hj).1
      by_cases zx : z = x
      · rw [zx,fx]; omega
      by_cases zy : z = y
      · rw [zy,fy]; omega
      rw [other z zx zy]
      have := gb z zx zy
      unfold put
      split_ifs <;> omega
    · rw [Set.ncard_range_of_injective hf', ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
      omega
    · exact Set.finite_Icc _ _
  · funext z
    change (if z = x ∨ z = y then 0 else cut (f x) (f y) (f z)) = g z
    split
    · next hz => simp [g,rest,hz]
    · next hz =>
        obtain ⟨zx,zy⟩ := not_or.mp hz
        rw [fx,fy,other z zx zy]
        exact (put_info hij).2.2.1

private def tri (a b : ℕ) (w : ℕ → ℕ → ℤ) :=
  ∑ i ∈ range a, ∑ j ∈ Ico i b, w (i+1) (j+2)

private lemma ordered {E : Finset (P →o ℕ)} (h : Full E)
    {x y : P} (hx : low x) (hy : low y) (hxy : x ≠ y)
    {g : P → ℕ} (hg : g ∈ E.image (rest x y))
    {a b : ℕ} (ha : slots g x = range a) (hb : slots g y = range b) (w : ℕ → ℕ → ℤ) :
    ∑ σ ∈ (E.filter fun σ => rest x y σ = g).filter (fun σ => σ x < σ y),
      w (σ x) (σ y) = tri a b w := by
  unfold tri
  rw [Finset.sum_sigma' (σ := fun _ => ℕ)]
  refine Finset.sum_bij (fun σ _ => ⟨σ x - 1, σ y - 2⟩) ?_ ?_ ?_ ?_
  · intro σ hs
    simp only [mem_filter] at hs
    obtain ⟨i,hi,j,hj,hij,hi',hj',_⟩ := recover h hs.1.1 hx hy hs.2
    rw [hs.1.2,ha] at hi
    rw [hs.1.2,hb] at hj
    simp only [mem_sigma,mem_Ico,hi',hj',Nat.add_sub_cancel]
    exact ⟨hi,hij,mem_range.mp hj⟩
  · intro σ hs τ ht e
    simp only [mem_filter] at hs ht
    obtain ⟨i,_,j,_,_,hi,hj,hf⟩ := recover h hs.1.1 hx hy hs.2
    obtain ⟨k,_,l,_,_,hk,hl,hf'⟩ := recover h ht.1.1 hx hy ht.2
    have e1 := congrArg Sigma.fst e
    have e2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) e
    simp only [hi,hj,hk,hl,Nat.add_sub_cancel] at e1 e2
    apply DFunLike.coe_injective
    rw [hf,hf',hs.1.2,ht.1.2,e1,e2]
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_Ico] at hp
    obtain ⟨τ,ht,hr,hi,hj⟩ := insert_pair h hx hy hxy hg
      (ha.symm ▸ hp.1 : i ∈ slots g x)
      (hb.symm ▸ mem_range.mpr hp.2.2 : j ∈ slots g y) hp.2.1
    refine ⟨τ,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hr⟩,by omega⟩,?_⟩
    simp [hi,hj]
  · intro σ hs
    simp only [mem_filter] at hs
    obtain ⟨i,_,j,_,_,hi,hj,_⟩ := recover h hs.1.1 hx hy hs.2
    simp [hi,hj]

private lemma tri_tail {a b : ℕ} (h : a ≤ b) (w : ℕ → ℕ → ℤ) :
    tri b a w = tri a a w := by
  unfold tri
  apply (sum_subset (range_mono h) ?_).symm
  intro i _ hi
  simp only [mem_range,not_lt] at hi
  simp [Ico_eq_empty_of_le hi]

private lemma tri_step {a b : ℕ} (h : a ≤ b) (w : ℕ → ℕ → ℤ) :
    tri a (b+1) w = tri a b w + ∑ i ∈ range a, w (i+1) (b+2) := by
  unfold tri
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_Ico_eq_sub _ ((mem_range.mp hi).le.trans (h.trans (Nat.le_succ _))),
    sum_Ico_eq_sub _ ((mem_range.mp hi).le.trans h),sum_range_succ]
  ring

private lemma tri_one {a b : ℕ} (h : a ≤ b) :
    2 * tri a b (fun _ _ => 1) = a * (2*(b:ℤ)+1-a) := by
  induction b, h using Nat.le_induction with
  | base =>
    induction a with
    | zero => simp [tri]
    | succ a ih =>
      have t : tri (a+1) (a+1) (fun _ _ => 1) = tri a (a+1) (fun _ _ => 1) + 1 := by
        simp [tri,sum_range_succ]
      rw [t,tri_step (le_refl a)]
      simp only [sum_const,card_range,nsmul_eq_mul, mul_one,Nat.cast_add,Nat.cast_one]
      linarith
  | succ b h ih =>
    rw [tri_step h]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
    linarith

private def gap (i j : ℕ) : ℤ := 2 * ((j:ℤ) - i)

private lemma tri_gap {a b : ℕ} (h : a ≤ b) :
    tri a b gap - tri b a gap = ((b:ℤ)+2) * a * (b-a) := by
  rw [tri_tail h]
  induction b, h using Nat.le_induction with
  | base => ring
  | succ b h ih =>
    have s : 2 * (∑ i ∈ range a, (i:ℤ)) = (a:ℤ) * (a-1) := by
      clear ih h
      induction a with
      | zero => simp
      | succ k hk =>
        rw [sum_range_succ]
        push_cast
        linarith
    have t : (∑ i ∈ range a, gap (i+1) (b+2)) =
        2*((a:ℤ)*(b+1)) - (a:ℤ)*(a-1) := by
      simp only [gap,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat, ← mul_sum,
        sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      linarith
    rw [tri_step h, t]
    push_cast
    linarith

private lemma tri_first {a : ℕ} (ha : 0 < a) (b : ℕ) :
    tri a b (fun i _ => if i = 1 then 1 else 0) = b := by
  unfold tri
  rw [sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · simp
  · intro i _ hi
    simp [hi]

private def first (S : Finset (P →o ℕ)) (x : P) : ℤ :=
  ∑ σ ∈ S, if σ x = 1 then 1 else 0

private def height (S : Finset (P →o ℕ)) (x : P) : ℤ := ∑ σ ∈ S, 2 * (σ x : ℤ)

private def votes (S : Finset (P →o ℕ)) (x y : P) : ℤ :=
  ((S.filter fun σ => σ x < σ y).card : ℤ)

-- Fix the order left after deleting x and y. If their slot counts are a ≤ b,
-- the two orders cancel on the common triangle. The remaining a × (b-a)
-- rectangle accounts for the excess votes and the difference of rank sums.
private lemma count_pair {E : Finset (P →o ℕ)} (h : Full E)
    {x y : P} (hx : low x) (hy : low y) (hxy : x ≠ y)
    {g : P → ℕ} (hg : g ∈ E.image (rest x y))
    {a b : ℕ} (ha : slots g x = range a) (hb : slots g y = range b) (hab : a ≤ b) :
    let S := E.filter fun σ => rest x y σ = g
    (S.card : ℤ) = a * ((b:ℤ)+1) ∧ first S x = b ∧ first S y = a ∧
    votes S x y - votes S y x = (a:ℤ)*(b-a) ∧
    height S y - height S x = ((b:ℤ)+2)*a*(b-a) := by
  intro S
  let A := S.filter fun σ => σ x < σ y
  let B := S.filter fun σ => σ y < σ x
  have part (w : (P →o ℕ) → ℤ) :
      ∑ σ ∈ S, w σ = ∑ σ ∈ A, w σ + ∑ σ ∈ B, w σ := by
    have eq : B = S.filter (fun σ => ¬ σ x < σ y) := by
      refine filter_congr fun σ hs => ?_
      have := (inj h (mem_filter.mp hs).1).ne hxy
      omega
    rw [eq]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have ab (w : ℕ → ℕ → ℤ) : ∑ σ ∈ A, w (σ x) (σ y) = tri a b w :=
    ordered h hx hy hxy hg ha hb w
  have ba (w : ℕ → ℕ → ℤ) : ∑ σ ∈ B, w (σ y) (σ x) = tri b a w := by
    have hg' : g ∈ E.image (rest y x) := by rwa [rest_swap y x]
    have t := ordered h hy hx hxy.symm hg' hb ha w
    rw [rest_swap y x] at t
    exact t
  have ca := ab (fun _ _ => 1)
  have cb := ba (fun _ _ => 1)
  have ct := part (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at ca cb ct
  rw [tri_tail hab] at cb
  have ta := tri_one hab
  have tb := tri_one (le_refl a)
  have card : (S.card : ℤ) = a * ((b:ℤ)+1) := by linarith
  have apos : 0 < a := by
    obtain ⟨σ,hs,he⟩ := mem_image.mp hg
    have hp : 0 < S.card := card_pos.mpr ⟨σ,mem_filter.mpr ⟨hs,he⟩⟩
    by_contra! hz
    rw [show a = 0 by omega] at card
    rw [Nat.cast_zero,zero_mul] at card
    omega
  refine ⟨card,?_,?_,?_,?_⟩
  · unfold first
    rw [part]
    have z := ba (fun _ j => if j = 1 then 1 else 0)
    have e := ab (fun i _ => if i = 1 then 1 else 0)
    rw [tri_first apos] at e
    rw [e,z]
    simp [tri]
  · unfold first
    rw [part]
    have z := ab (fun _ j => if j = 1 then 1 else 0)
    have e := ba (fun i _ => if i = 1 then 1 else 0)
    rw [tri_first (apos.trans_le hab)] at e
    rw [z,e]
    simp [tri]
  · change (A.card : ℤ) - B.card = _
    linarith
  · have t := part (fun σ => gap (σ x) (σ y))
    have e : (∑ σ ∈ B, gap (σ x) (σ y)) = -(tri b a gap) := by
      rw [← ba, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by unfold gap; ring
    rw [ab,e,← sub_eq_add_neg,tri_gap hab] at t
    simpa only [gap,mul_sub,sum_sub_distrib,height] using t

-- The slack in the bias estimate is a sum of nonnegative terms.
private lemma nine (p q r : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    9*p*q*r ≤ (p+q+r)*(p+q)*(q+r) := by
  have he : (p+q+r)*(p+q)*(q+r) - 9*p*q*r =
      p*(q-r)^2 + q*(p-r)^2 + r*(p-q)^2 + q^2*(p+q+r) := by ring
  rw [← sub_nonneg, he]
  positivity

-- Here c counts extensions, f counts those starting with x, d is the net
-- vote for x before y, and e is twice the sum of the rank differences y-x.
-- All three inequalities are additive over the fibers of the deletion map.
private def estimate (n c f d e : ℤ) : Prop :=
  c ≤ n*f ∧ e ≤ (n-1)*c ∧ 9*(n+1)*d ≤ 9*e + n*(n*f-c)

private lemma algebra (a b n : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b+1 ≤ n) :
    let c := a*(b+1)
    let d := a*(b-a)
    let e := (b+2)*a*(b-a)
    estimate n c b d e ∧ estimate n c a (-d) (-e) := by
  intro c d e
  have bn : 0 ≤ b := ha.trans hab
  have nn : 0 ≤ n := by omega
  have ca : c ≤ n*a := by dsimp [c]; nlinarith
  have cb : c ≤ n*b := ca.trans (by gcongr)
  have cn : 0 ≤ c := by dsimp [c]; positivity
  have dn : 0 ≤ d := mul_nonneg ha (by omega)
  have en : 0 ≤ e := by dsimp [e]; exact mul_nonneg (by positivity) (by omega)
  have bd : b*(n-1-a) ≤ n*b-c := by dsimp [c]; linarith
  have h9 := nine a (b-a) (n-1-b) ha (by omega) (by omega)
  ring_nf at h9
  have h9' : 9*a*(b-a)*(n-1-b) ≤ (n-1)*(b*(n-1-a)) := by linarith
  have hle : (n-1)*(b*(n-1-a)) ≤ n*(n*b-c) :=
    mul_le_mul (by omega) bd (mul_nonneg bn (by omega)) nn
  refine ⟨⟨cb,?_,?_⟩,⟨ca,?_,?_⟩⟩
  · rcases ha.eq_or_lt with h0|h1
    · simp [e,c,← h0]
    have ht : 0 ≤ a*((a-1)*b+2*a) :=
      mul_nonneg ha (add_nonneg (mul_nonneg (by omega) bn) (by omega))
    have := mul_le_mul_of_nonneg_right (show b ≤ n-1 by omega) cn
    dsimp [c,e] at *
    linarith only [this,ht]
  · dsimp [e,d] at *
    linarith only [h9',hle]
  · exact (neg_nonpos.mpr en).trans (mul_nonneg (by omega) cn)
  · have t := mul_nonneg (show 0 ≤ n-1-b by omega) dn
    have u := mul_nonneg nn (sub_nonneg.mpr ca)
    dsimp [d,e] at *
    linarith only [t,u]

private lemma local_estimate {E : Finset (P →o ℕ)} (h : Full E)
    {x y : P} (hx : low x) (hy : low y) (hxy : x ≠ y)
    {g : P → ℕ} (hg : g ∈ E.image (rest x y)) :
    let S := E.filter fun σ => rest x y σ = g
    estimate (Nat.card P) S.card (first S x) (votes S x y - votes S y x)
      (height S y - height S x) := by
  intro S
  obtain ⟨a,an,ha⟩ := slots_range g x
  obtain ⟨b,bn,hb⟩ := slots_range g y
  have hn : 0 < Nat.card P := Nat.card_pos_iff.mpr ⟨⟨x⟩, inferInstance⟩
  rcases le_total a b with hab|hba
  · obtain ⟨c,f,_,d,e⟩ := count_pair h hx hy hxy hg ha hb hab
    dsimp only [S]
    rw [c,f,d,e]
    exact (algebra a b (Nat.card P) (by omega) (by omega) (by omega)).1
  · have hg' : g ∈ E.image (rest y x) := by rwa [rest_swap y x]
    have t := count_pair h hy hx hxy.symm hg' hb ha hba
    rw [rest_swap y x] at t
    obtain ⟨c,_,f,d,e⟩ := t
    dsimp only [S]
    rw [c,f, ← neg_sub (votes _ y x), ← neg_sub (height _ x), d,e]
    exact (algebra b a (Nat.card P) (by omega) (by omega) (by omega)).2

private lemma total_estimate {E : Finset (P →o ℕ)} (h : Full E)
    {x y : P} (hx : low x) (hy : low y) (hxy : x ≠ y) :
    estimate (Nat.card P) E.card (first E x) (votes E x y - votes E y x)
      (height E y - height E x) := by
  let R := E.image (rest x y)
  let S := fun g => E.filter fun σ => rest x y σ = g
  have add (w : (P →o ℕ) → ℤ) : ∑ g ∈ R, ∑ σ ∈ S g, w σ = ∑ σ ∈ E, w σ :=
    sum_fiberwise_of_maps_to (fun σ hs => mem_image_of_mem _ hs) w
  have c : ∑ g ∈ R, ((S g).card : ℤ) = E.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using add (fun _ => 1)
  have f : ∑ g ∈ R, first (S g) x = first E x := add (fun σ => if σ x = 1 then 1 else 0)
  have v (u w : P) : ∑ g ∈ R, votes (S g) u w = votes E u w := by
    simpa only [votes,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
      add (fun σ => if σ u < σ w then 1 else 0)
  have r (u : P) : ∑ g ∈ R, height (S g) u = height E u := add (fun σ => 2 * (σ u : ℤ))
  have t (g) (hg : g ∈ R) : estimate (Nat.card P) (S g).card (first (S g) x)
      (votes (S g) x y - votes (S g) y x) (height (S g) y - height (S g) x) :=
    local_estimate h hx hy hxy hg
  refine ⟨?_,?_,?_⟩
  · simpa only [← mul_sum,c,f] using sum_le_sum (fun g hg => (t g hg).1)
  · simpa only [sum_sub_distrib,← mul_sum,c,r] using sum_le_sum (fun g hg => (t g hg).2.1)
  · simpa only [sum_sub_distrib,sum_add_distrib,← mul_sum,c,f,v,r] using
      sum_le_sum (fun g hg => (t g hg).2.2)

-- Positive lengths attached to starting points H x are disjoint.
private lemma pack {α : Type} (S : Finset α) (H L : α → ℤ) (u m : ℤ)
    (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hr : ∀ x ∈ S, ∀ y ∈ S, H y - H x ≤ u)
    (hl : ∀ x ∈ S, L x ≤ m)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L x ≤ H y - H x ∨ L y ≤ H x - H y) :
    ∑ x ∈ S, L x ≤ u + m := by
  have aux (A : Finset α) (ha : A ⊆ S) (hp : ∀ x ∈ A, 0 < L x) (ne : A.Nonempty) :
      ∃ x ∈ A, ∃ y ∈ A, (∑ z ∈ A, L z) ≤ H y - H x + m := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      obtain ⟨x,hx,small⟩ := exists_min_image A H ne
      refine ⟨x,hx,?_⟩
      rw [← add_sum_erase _ _ hx]
      by_cases hne : (A.erase x).Nonempty
      · have sub := erase_subset x A
        obtain ⟨y,hy,z,hz,hs⟩ := ih (A.erase x) (erase_ssubset hx)
          (sub.trans ha) (fun t ht => hp t (sub ht)) hne
        refine ⟨z,sub hz,?_⟩
        have hxy := hd x (ha hx) y (ha (sub hy)) (mem_erase.mp hy).1.symm
        have := hp y (sub hy)
        have := small y (sub hy)
        omega
      · refine ⟨x,hx,?_⟩
        rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
        simpa using hl x (ha hx)
  let A := S.filter fun x => 0 < L x
  have le : ∑ x ∈ S, L x ≤ ∑ x ∈ A, L x := by
    rw [← sum_filter_add_sum_filter_not S (fun x => 0 < L x) L]
    exact add_le_of_nonpos_right (sum_nonpos fun x hx => le_of_not_gt (mem_filter.mp hx).2)
  apply le.trans
  have sub : A ⊆ S := filter_subset _ _
  by_cases ne : A.Nonempty
  · obtain ⟨x,hx,y,hy,h⟩ := aux A sub (fun _ ht => (mem_filter.mp ht).2) ne
    exact h.trans (by have := hr x (sub hx) y (sub hy); omega)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    omega

private def Balanced (E : Finset (P →o ℕ)) :=
  ∃ x y : P, (E.card : ℤ) ≤ 3 * votes E x y ∧ 3 * votes E x y ≤ 2 * (E.card : ℤ)

private lemma many_minima (E : Finset (P →o ℕ)) (h : Full E)
    (S : Finset P) (hs : ∀ x ∈ S, low x)
    (big : 5 ≤ S.card) (half : Nat.card P ≤ 2*S.card) (hn : 8 ≤ Nat.card P) :
    Balanced E := by
  let n : ℤ := Nat.card P
  let m : ℤ := S.card
  let c : ℤ := E.card
  have cn : 0 < c := by
    obtain ⟨σ,hσ⟩ := linExt_nonempty P
    have hp : 0 < E.card := card_pos.mpr ⟨σ,(h σ).mpr hσ⟩
    dsimp [c]; omega
  have nn : 8 ≤ n := by dsimp [n]; omega
  have mm : 5 ≤ m := by dsimp [m]; omega
  have nm : n ≤ 2*m := by dsimp [n,m]; omega
  -- A bias exceeding one third separates the two starting points by at
  -- least the length assigned to the winner. Only one element can be
  -- first in any extension, so the total discount on lengths is bounded.
  let H := fun x => 9 * height E x
  let L := fun x => 3*(n+1)*c - n*(n*first E x-c)
  have est (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      estimate n c (first E x) (votes E x y - votes E y x) (height E y - height E x) :=
    total_estimate h (hs x hx) (hs y hy) hne
  have hr (x) (hx : x ∈ S) (y) (hy : y ∈ S) : H y - H x ≤ 9*(n-1)*c := by
    by_cases e : x = y
    · rw [e,sub_self]
      exact mul_nonneg (by omega) cn.le
    dsimp [H]
    linarith only [(est x hx y hy e).2.1]
  have hl (x) (hx : x ∈ S) : L x ≤ 3*(n+1)*c := by
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < S.card by omega) x
    exact sub_le_self _ (mul_nonneg (by omega) (sub_nonneg.mpr (est x hx y hy ne.symm).1))
  by_contra hbad
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) :
      L x ≤ H y - H x ∨ L y ≤ H x - H y := by
    have tot : votes E x y + votes E y x = c := by
      have eq : E.filter (fun σ => σ y < σ x) = E.filter (fun σ => ¬ σ x < σ y) := by
        refine filter_congr fun σ hσ => ?_
        have := (inj h hσ).ne ne
        omega
      unfold votes
      rw [eq, ← Nat.cast_add,card_filter_add_card_filter_not]
    have dich : c < 3*(votes E x y - votes E y x) ∨ c < 3*(votes E y x - votes E x y) := by
      by_contra! h'
      apply hbad
      exact ⟨x,y,by change c ≤ _; omega,by change _ ≤ 2*c; omega⟩
    rcases dich with t|t
    · left
      have u := mul_le_mul_of_nonneg_left t.le (show 0 ≤ 3*(n+1) by omega)
      dsimp only [H,L]
      linarith only [u,(est x hx y hy ne).2.2]
    · right
      have u := mul_le_mul_of_nonneg_left t.le (show 0 ≤ 3*(n+1) by omega)
      dsimp only [H,L]
      linarith only [u,(est y hy x hx ne.symm).2.2]
  have bound := pack S H L (9*(n-1)*c) (3*(n+1)*c) (mul_nonneg (by omega) cn.le)
    (mul_nonneg (by omega) cn.le) hr hl hd
  have total : ∑ x ∈ S, first E x ≤ c := by
    unfold first
    rw [sum_comm]
    calc
      _ ≤ ∑ _σ ∈ E, (1:ℤ) := by
        refine sum_le_sum fun σ hσ => ?_
        rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
        have one : (S.filter fun x => σ x = 1).card ≤ 1 := by
          refine card_le_one.mpr fun x hx y hy => inj h hσ ?_
          exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        exact_mod_cast one
      _ = c := by simp [c]
  have ub : 3*(n+1)*(m*c) - n*(n*(∑ x ∈ S, first E x) - m*c) ≤
      9*(n-1)*c + 3*(n+1)*c := by
    simpa only [L,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,m] using bound
  have pos : 0 < (4*n+3)*m - n^2 - (12*n-6) := by
    by_cases small : n ≤ 9
    · nlinarith [mul_nonneg (show 0 ≤ n-8 by omega) (show 0 ≤ 9-n by omega),
        mul_nonneg (show 0 ≤ 4*n+3 by omega) (show 0 ≤ m-5 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 4*n+3 by omega) (show 0 ≤ 2*m-n by omega),
        mul_nonneg (show 0 ≤ n-10 by omega) (show 0 ≤ 2*n-1 by omega)]
  linarith only [mul_pos pos cn,ub,mul_le_mul_of_nonneg_left total (sq_nonneg n)]

-- Order reversal exchanges the minimal and maximal layers.
private noncomputable def revExt (σ : P →o ℕ) : Pᵒᵈ →o ℕ where
  toFun x := Nat.card P + 1 - σ (OrderDual.ofDual x)
  monotone' := fun _ _ h => Nat.sub_le_sub_left (σ.monotone (OrderDual.ofDual_le_ofDual.mpr h)) _

omit [Finite P] in
private lemma rev_range {σ : P →o ℕ} (h : Set.range σ = Set.Icc 1 (Nat.card P)) :
    Set.range (revExt σ) = Set.Icc 1 (Nat.card Pᵒᵈ) := by
  ext k
  change (∃ x : Pᵒᵈ, Nat.card P + 1 - σ (OrderDual.ofDual x) = k) ↔
    1 ≤ k ∧ k ≤ Nat.card P
  constructor
  · rintro ⟨x,rfl⟩
    have := linExt_mem_Icc h (OrderDual.ofDual x)
    rw [Set.mem_Icc] at this
    omega
  · intro hk
    have t : Nat.card P + 1 - k ∈ Set.range σ := by rw [h,Set.mem_Icc]; omega
    obtain ⟨x,hx⟩ := t
    refine ⟨OrderDual.toDual x,?_⟩
    rw [OrderDual.ofDual_toDual,hx]
    omega

omit [Finite P] in
private lemma twice {σ : P →o ℕ} (h : Set.range σ = Set.Icc 1 (Nat.card P)) :
    revExt (revExt σ) = σ := by
  ext x
  change Nat.card P + 1 - (Nat.card P + 1 - σ x) = σ x
  have := (linExt_mem_Icc h x).2
  omega

private lemma from_top {E : Finset (P →o ℕ)} (h : Full E)
    (T : Finset P) (ht : ∀ x ∈ T, ∀ z, ¬ x < z)
    (big : 5 ≤ T.card) (half : Nat.card P ≤ 2*T.card) (hn : 8 ≤ Nat.card P) :
    Balanced E := by
  let F := E.image revExt
  have hf : Full F := by
    intro τ
    constructor
    · intro hτ
      obtain ⟨σ,hs,rfl⟩ := mem_image.mp hτ
      exact rev_range ((h σ).mp hs)
    · intro hτ
      exact mem_image.mpr ⟨revExt τ,(h _).mpr (rev_range hτ),twice hτ⟩
  have hinj : Set.InjOn revExt (E : Set (P →o ℕ)) := by
    intro σ hs τ ht' he
    rw [← twice ((h σ).mp hs), ← twice ((h τ).mp ht'), he]
  obtain ⟨x,y,hx,hy⟩ := many_minima (P := Pᵒᵈ) F hf T ht big half hn
  have eq : F.card = E.card := card_image_of_injOn hinj
  have veq : votes F x y = votes E (OrderDual.ofDual y) (OrderDual.ofDual x) := by
    have he : F.filter (fun σ => σ x < σ y) =
        (E.filter fun σ => σ (OrderDual.ofDual y) < σ (OrderDual.ofDual x)).image revExt := by
      ext τ
      simp only [F,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨σ,hs,rfl⟩,hlt⟩
        refine ⟨σ,⟨hs,?_⟩,rfl⟩
        change Nat.card P + 1 - σ (OrderDual.ofDual x) <
          Nat.card P + 1 - σ (OrderDual.ofDual y) at hlt
        omega
      · rintro ⟨σ,⟨hs,hlt⟩,rfl⟩
        refine ⟨⟨σ,hs,rfl⟩,?_⟩
        change Nat.card P + 1 - σ (OrderDual.ofDual x) <
          Nat.card P + 1 - σ (OrderDual.ofDual y)
        have := bounds h hs (OrderDual.ofDual x)
        omega
    unfold votes
    rw [he, card_image_of_injOn (hinj.mono (fun _ hx => (mem_filter.mp hx).1))]
  rw [eq,veq] at hx hy
  exact ⟨_,_,hx,hy⟩

private lemma layers (E : Finset (P →o ℕ)) (h : Full E)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (hn : 8 ≤ Nat.card P) (chain : ∀ a b c : P, ¬ (a < b ∧ b < c)) : Balanced E := by
  let _ := Fintype.ofFinite P
  let S := univ.filter (low (P := P))
  let T := univ.filter (fun x : P => ∀ z, ¬ x < z)
  have union : S ∪ T = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : low x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    · unfold low at hx
      push Not at hx
      obtain ⟨a,ha⟩ := hx
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun z hz => chain a x z ⟨ha,hz⟩⟩)
  have sum := card_union_add_card_inter S T
  rw [union,card_univ,← Nat.card_eq_fintype_card] at sum
  -- At order eight the seven incomparable elements force an isolated point.
  have sz : 9 ≤ S.card + T.card := by
    by_cases h9 : 9 ≤ Nat.card P
    · omega
    obtain ⟨x,hx⟩ := fat
    have eq : {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} = (↑(univ.erase x) : Set P) := by
      apply Set.eq_of_subset_of_ncard_le
      · intro y hy
        exact mem_erase.mpr ⟨fun e => hy.1 (le_of_eq e.symm),mem_univ _⟩
      · rw [Set.ncard_coe_finset,card_erase_of_mem (mem_univ x),card_univ,
          ← Nat.card_eq_fintype_card]
        omega
      · exact Finset.finite_toSet _
    have nc (z : P) (hz : z ≠ x) : ¬ x ≤ z ∧ ¬ z ≤ x := by
      change z ∈ {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}
      rw [eq]
      exact mem_erase.mpr ⟨hz,mem_univ _⟩
    have hi : 0 < (S ∩ T).card := by
      refine card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
        mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
      · exact fun z hz => (nc z hz.ne).2 hz.le
      · exact fun z hz => (nc z hz.ne').1 hz.le
    omega
  rcases le_total T.card S.card with st|st
  · exact many_minima E h S (fun _ hx => (mem_filter.mp hx).2) (by omega) (by omega) hn
  · exact from_top h T (fun _ hx => (mem_filter.mp hx).2) (by omega) (by omega) hn

end HeightTwoBalance

open HeightTwoBalance OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R2.H1 := by
  intro P _ _ _ _ fat hn _ _ _ _ chain extSet he
  have hfin : extSet.Finite := by
    rw [show extSet = {σ : P →o ℕ | Set.range σ = Set.Icc 1 (Nat.card P)} from Set.ext he]
    exact linExt_finite
  let E := hfin.toFinset
  have h : Full E := fun σ => by simp only [E,Set.Finite.mem_toFinset,he]
  obtain ⟨x,y,hlo,hhi⟩ := layers E h fat hn chain
  have hc : extSet.ncard = E.card := Set.ncard_eq_toFinset_card _ hfin
  have hp : 0 < (E.card : ℚ) := by
    obtain ⟨σ,hσ⟩ := linExt_nonempty P
    exact_mod_cast (Finset.card_pos.mpr ⟨σ,(h σ).mpr hσ⟩ : 0 < E.card)
  have hv : {σ ∈ extSet | σ x < σ y}.ncard = (E.filter fun σ => σ x < σ y).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp [E]
  unfold votes at hlo hhi
  have l : (E.card : ℚ) ≤ 3 * ((E.filter fun σ => σ x < σ y).card : ℚ) := by
    exact_mod_cast hlo
  have u : 3 * ((E.filter fun σ => σ x < σ y).card : ℚ) ≤ 2 * (E.card : ℚ) := by
    exact_mod_cast hhi
  refine ⟨x,y,?_⟩
  rw [hc,hv,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith
